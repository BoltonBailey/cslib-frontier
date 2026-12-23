/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.ProblemBridge
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
import CslibFrontier.DataStructure.Online.KuhnAndYao
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Randomized Yao-Minimax and Two-Phase Lower Bounds for Online Bin Packing

Unifies the Yao-minimax lift from linear deterministic weighted lower bounds both to countably
supported mixed strategies (`Cslib.DataStructure.Online.RandStrategy`, i.e., `PMF (DetStrategy _)`)
and to general behavioural randomized strategies (`Cslib.DataStructure.Online.BehavioralStrategy`,
which may draw fresh independent coins at every step, via finite-horizon Kuhn realization
`exists_randStrategy_expectedCost_eq`), proves the sharp 2-phase `(1, C - 1)` deterministic,
mixed-strategy, and behavioural non-`1`-competitiveness for every bin capacity `C ≥ 3`, and derives
the parametric and concrete Sylvester / Brown–Liang / van Vliet randomized lower bounds.

## Main results

- `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_of_lt_sylvester`,
  `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_sylvester_of_ge_cap`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_of_lt_sylvester`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_sylvester_of_ge_cap`:
  parametric `k`-phase Sylvester lower bounds for mixed and behavioural strategies.
- `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_of_lt_twoPhase`,
  `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_one_of_ge_three`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_of_lt_twoPhase`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_one_of_ge_three`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.not_isCompetitive_one_of_ge_three`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.not_isCompetitive_one`: sharp 2-phase mixed,
  behavioural, and deterministic non-`1`-competitiveness for all `C ≥ 3`.
- `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_gt_1536`,
  `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_gt_15401`,
  `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_gt_15401474`,
  `Cslib.Algorithms.Lean.BinPacking.RandStrategy.not_isCompetitive_gt_15401_of_ge`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_gt_1536`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_gt_15401`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_gt_15401474`,
  `Cslib.Algorithms.Lean.BinPacking.BehavioralStrategy.not_isCompetitive_gt_15401_of_ge`: concrete
  mixed and behavioural Brown–Liang and van Vliet lower bounds.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinPacking

public section

open Cslib.DataStructure.Online

/-! ### 1. Generic Linear-Weighted Yao-Minimax Lower-Bound Lift -/

private theorem le_sum_mul_expectedCost_of_det {P : Problem} {ι : Type*} (s : Finset ι)
    (w : ι → ℕ) (s₀ : P.State) (reqs : ι → List P.Req) (N : ℕ)
    (hdet : ∀ S : DetStrategy P, N ≤ ∑ i ∈ s, w i * S.cost s₀ (reqs i))
    (μ : RandStrategy P) :
    (N : ENNReal) ≤ ∑ i ∈ s, (w i : ENNReal) * μ.expectedCost s₀ (reqs i) := by
  have htsum := tsum_le_tsum fun S : DetStrategy P =>
    calc
      μ S * (N : ENNReal)
          ≤ μ S * ∑ i ∈ s, (w i : ENNReal) * (S.cost s₀ (reqs i) : ENNReal) :=
            mul_le_mul_right (by
              simpa [Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ENNReal)).mpr (hdet S)) _
      _ = ∑ i ∈ s, (w i : ENNReal) * (μ S * (S.cost s₀ (reqs i) : ENNReal)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] at htsum
  exact le_trans htsum (le_of_eq (Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left))

private theorem BehavioralStrategy.le_sum_mul_expectedCost_of_det {P : Problem} {ι : Type*}
    (s : Finset ι) (w : ι → ℕ) {s₀ : P.State} (hs₀ : P.ValidInit s₀) (reqs : ι → List P.Req)
    (N : ℕ) (hdet : ∀ S : DetStrategy P, N ≤ ∑ i ∈ s, w i * S.cost s₀ (reqs i))
    (B : BehavioralStrategy P) :
    (N : ENNReal) ≤ ∑ i ∈ s, (w i : ENNReal) * B.expectedCost s₀ (reqs i) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_randStrategy_expectedCost_eq B hs₀ (s.image reqs)
  exact (BinPacking.le_sum_mul_expectedCost_of_det s w s₀ reqs N hdet μ).trans_eq
    (Finset.sum_congr rfl fun i hi => by rw [hμ (reqs i) (Finset.mem_image_of_mem reqs hi)])

private theorem not_le_div_mul_add_of_lt {N D a b W r : ℕ} {c_add : ENNReal}
    (hab : D * a < N * b) (hr : ((b * W : ℕ) : ENNReal) * c_add < (r : ENNReal))
    (hcomb : ((N * r : ℕ) : ENNReal) ≤
      ((a : ENNReal) / (b : ENNReal)) * ((D * r : ℕ) : ENNReal) + (W : ENNReal) * c_add) :
    False := by
  have hb_ne : (b : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun hb => by simp [hb] at hab
  have hmul := mul_le_mul_right hcomb (b : ENNReal)
  have hcancel : (b : ENNReal) * ((a : ENNReal) / (b : ENNReal)) = (a : ENNReal) :=
    ENNReal.mul_div_cancel hb_ne (ENNReal.natCast_ne_top b)
  have hnat : N * b * r < D * a * r + r := by
    have hstrict : ((D * a * r : ℕ) : ENNReal) + ((b * W : ℕ) : ENNReal) * c_add <
        ((D * a * r + r : ℕ) : ENNReal) := by
      rw [Nat.cast_add]
      exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top _) hr
    refine (Nat.cast_lt (α := ENNReal)).mp (lt_of_le_of_lt ?_ hstrict)
    calc
      ((N * b * r : ℕ) : ENNReal) = (b : ENNReal) * ((N * r : ℕ) : ENNReal) := by
        push_cast
        ring
      _ ≤ (b : ENNReal) * (((a : ENNReal) / (b : ENNReal)) * ((D * r : ℕ) : ENNReal) +
            (W : ENNReal) * c_add) := hmul
      _ = ((D * a * r : ℕ) : ENNReal) + ((b * W : ℕ) : ENNReal) * c_add := by
        rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc]
        push_cast
        ring
  have := Nat.mul_le_mul_right r (show D * a + 1 ≤ N * b from hab)
  linarith

private theorem not_forall_le_of_weighted_lb {P : Problem} {ι : Type*} (s : Finset ι)
    (w : ι → ℕ) {s₀ : P.State} (N D : ℕ)
    (reqs : ℕ → ι → List P.Req) (opt : ℕ → ι → ℕ)
    (hopt : ∀ r, ∀ i ∈ s, ∃ offStates,
      P.ValidSchedule s₀ (reqs r i) offStates ∧ P.scheduleCost s₀ (reqs r i) offStates ≤ opt r i)
    (hden : ∀ r, ∑ i ∈ s, w i * opt r i = D * r)
    (expectedCost : List P.Req → ENNReal)
    (hlb : ∀ r, ((N * r : ℕ) : ENNReal) ≤ ∑ i ∈ s, (w i : ENNReal) * expectedCost (reqs r i))
    {a b : ℕ} (hab : D * a < N * b) {c_add : ENNReal} (hc : c_add ≠ ⊤)
    (hcomp : ∀ reqs' offStates, P.ValidSchedule s₀ reqs' offStates →
      expectedCost reqs' ≤
        ((a : ENNReal) / (b : ENNReal)) * (P.scheduleCost s₀ reqs' offStates : ENNReal) + c_add) :
    False := by
  let W : ℕ := ∑ i ∈ s, w i
  obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (b * W)) hc)
  have hsum_ub :
      ∑ i ∈ s, (w i : ENNReal) * expectedCost (reqs r i) ≤
        ((a : ENNReal) / (b : ENNReal)) * ((D * r : ℕ) : ENNReal) + (W : ENNReal) * c_add := by
    calc
      ∑ i ∈ s, (w i : ENNReal) * expectedCost (reqs r i)
          ≤ ∑ i ∈ s, (w i : ENNReal) *
              (((a : ENNReal) / (b : ENNReal)) * (opt r i : ENNReal) + c_add) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_right (by
              rcases hopt r i hi with ⟨off, hv, hle⟩
              exact le_trans (hcomp _ off hv)
                (add_le_add_left (mul_le_mul_right ((Nat.cast_le (α := ENNReal)).mpr hle) _) _)) _
      _ = ((a : ENNReal) / (b : ENNReal)) *
            (∑ i ∈ s, (w i : ENNReal) * (opt r i : ENNReal)) + (W : ENNReal) * c_add := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [← Finset.sum_mul]
            simp [W]
      _ = ((a : ENNReal) / (b : ENNReal)) * ((D * r : ℕ) : ENNReal) + (W : ENNReal) * c_add := by
          congr 1
          congr 1
          rw [← hden r, Nat.cast_sum]
          exact Finset.sum_congr rfl fun _ _ => (Nat.cast_mul _ _).symm
  exact not_le_div_mul_add_of_lt hab hr (le_trans (hlb r) hsum_ub)

private theorem not_isCompetitive_of_weighted_lb {P : Problem} {ι : Type*} (s : Finset ι)
    (w : ι → ℕ) {s₀ : P.State} (hs₀ : P.ValidInit s₀) (N D : ℕ)
    (reqs : ℕ → ι → List P.Req) (opt : ℕ → ι → ℕ)
    (hopt : ∀ r, ∀ i ∈ s, ∃ offStates,
      P.ValidSchedule s₀ (reqs r i) offStates ∧ P.scheduleCost s₀ (reqs r i) offStates ≤ opt r i)
    (hden : ∀ r, ∑ i ∈ s, w i * opt r i = D * r)
    (hdet : ∀ r (S : DetStrategy P), N * r ≤ ∑ i ∈ s, w i * S.cost s₀ (reqs r i))
    {a b : ℕ} (hab : D * a < N * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    (∀ μ : RandStrategy P, ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) ∧
    (∀ B : BehavioralStrategy P, ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) :=
  ⟨fun μ hcomp => not_forall_le_of_weighted_lb s w N D reqs opt hopt hden
      (μ.expectedCost s₀)
      (fun r => le_sum_mul_expectedCost_of_det s w s₀ (reqs r) (N * r) (hdet r) μ)
      hab hc (hcomp s₀ hs₀),
   fun B hcomp => not_forall_le_of_weighted_lb s w N D reqs opt hopt hden
      (B.expectedCost s₀)
      (fun r => BehavioralStrategy.le_sum_mul_expectedCost_of_det s w hs₀ (reqs r) (N * r)
        (hdet r) B)
      hab hc (hcomp s₀ hs₀)⟩

/-! ### 2. Sylvester Randomized Lower Bounds -/

private theorem profile_not_isCompetitive {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz)
    {a b : ℕ} (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal}
    (hc : c_add ≠ ⊤) :
    (∀ μ : RandStrategy (binPackingProblem C),
      ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) ∧
    (∀ B : BehavioralStrategy (binPackingProblem C),
      ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) := by
  let reqs : ℕ → ℕ → List (binPackingProblem C).Req := fun r p =>
    (SylvesterProfile.prefix k sz r p).attach.map fun ⟨x, hx⟩ => ⟨x, P.le_cap_of_mem_prefix hx⟩
  have hmap : ∀ r p, (reqs r p).map Subtype.val = SylvesterProfile.prefix k sz r p :=
    fun _ _ => by simp [reqs]
  refine not_isCompetitive_of_weighted_lb (Finset.range k) (sylvesterPhaseMult k)
    (rfl : (binPackingProblem C).ValidInit []) (sylvesterNum k) (sylvesterDen k)
    reqs (fun r p => sylvesterOptCount k r p) ?_ (sum_sylvesterPhaseMult_mul_optCount k) ?_ hab hc
  · intro r p hp
    rcases exists_validSchedule_of_isPacking
        ((hmap r p).symm ▸ P.isPacking_optPacking (Finset.mem_range.mp hp)) with ⟨off, hv, hc'⟩
    exact ⟨off, hv, by simpa only [List.length_replicate] using hc'⟩
  · intro r S
    have hlin := P.sum_weight_le_run hk (DetStrategy.toOnlinePacker S) r
    have hnum : sylvesterNum k * r =
        sylvesterPred (k - 1) * r * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i := by
      unfold sylvesterNum
      ring
    rw [hnum]
    exact le_trans hlin (le_of_eq (Finset.sum_congr rfl fun p _ => by
      rw [← hmap r p, DetStrategy.toOnlinePacker_run_length S (reqs r p)]))

/-- Mixed-strategy Yao-minimax `k`-phase Sylvester lower bound at minimal capacity
`sylvesterCap k`: no countably supported mixed strategy
`μ : RandStrategy (binPackingProblem (sylvesterCap k))` (`PMF (DetStrategy _)`) is
`(a / b)`-competitive against an oblivious adversary for `a / b < sylvesterNum k / sylvesterDen k`
and finite additive constant `c_add ≠ ⊤`. See `BehavioralStrategy.not_isCompetitive_of_lt_sylvester`
for the general behavioural-strategy bound. -/
theorem RandStrategy.not_isCompetitive_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (μ : RandStrategy (binPackingProblem (sylvesterCap k))) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (profile_not_isCompetitive hk SylvesterProfile.minimal hab hc).1 μ

/-- Behavioural-strategy Yao-minimax `k`-phase Sylvester lower bound at minimal capacity
`sylvesterCap k`: no behavioural randomized strategy
`B : BehavioralStrategy (binPackingProblem (sylvesterCap k))` (including algorithms drawing fresh
independent coins at every step) is `(a / b)`-competitive against an oblivious adversary for
`a / b < sylvesterNum k / sylvesterDen k` and finite additive constant `c_add ≠ ⊤`. -/
theorem BehavioralStrategy.not_isCompetitive_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (B : BehavioralStrategy (binPackingProblem (sylvesterCap k))) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (profile_not_isCompetitive hk SylvesterProfile.minimal hab hc).2 B

/-- Mixed-strategy Yao-minimax `k`-phase Sylvester lower bound for arbitrary large capacity
`C ≥ k * sylvesterPred k` over countably supported mixed strategies `PMF (DetStrategy _)`. -/
theorem RandStrategy.not_isCompetitive_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (profile_not_isCompetitive hk (SylvesterProfile.largeCap hC) hab hc).1 μ

/-- Behavioural-strategy Yao-minimax `k`-phase Sylvester lower bound for arbitrary large capacity
`C ≥ k * sylvesterPred k`. -/
theorem BehavioralStrategy.not_isCompetitive_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (B : BehavioralStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (profile_not_isCompetitive hk (SylvesterProfile.largeCap hC) hab hc).2 B

/-! ### 3. Sharp Two-Phase `(1, C - 1)` Lower Bounds for Every `C ≥ 3` -/

private theorem sum_le_of_all_sub_one {C : ℕ} (hC : 3 ≤ C) {b : List ℕ}
    (hb : b.sum ≤ C) (hall : ∀ x ∈ b, x = 1 ∨ x = C - 1) :
    b.sum ≤ (C - 1) + if b.any (· == 1) then 1 else 0 := by
  by_cases h1 : b.any (· == 1) = true
  · simp only [h1, ↓reduceIte]
    omega
  · have hno1 : ∀ x ∈ b, x = C - 1 := fun x hx =>
      (hall x hx).resolve_left fun h => h1 (List.any_eq_true.mpr ⟨x, hx, by simp [h]⟩)
    have hsum_eq : b.sum = b.length * (C - 1) := by
      simpa only [List.map_id, Nat.cast_id] using List.sum_map_eq_length_mul (f := id) hno1
    have hC1 : (C - 1) + 1 = C := by omega
    have hlen : b.length ≤ 1 := by nlinarith
    have hfalse : b.any (· == 1) = false := Bool.eq_false_iff.mpr h1
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    nlinarith

private theorem sum_bins_le_add_countP {C : ℕ} (hC : 3 ≤ C) (bins : List (List ℕ))
    (hsum : ∀ b ∈ bins, b.sum ≤ C) (hall : ∀ b ∈ bins, ∀ x ∈ b, x = 1 ∨ x = C - 1) :
    (bins.map List.sum).sum ≤
      (C - 1) * bins.length + bins.countP (fun b => b.any (· == 1)) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have hb := sum_le_of_all_sub_one hC (hsum b List.mem_cons_self) (hall b List.mem_cons_self)
    have hbs := ih (fun _ hx => hsum _ (List.mem_cons_of_mem b hx))
      (fun _ hx => hall _ (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, Nat.mul_succ]
    cases h1 : b.any (· == 1) <;> simp [h1] at hb ⊢ <;> omega

private theorem twoPhase_weighted_bound {C : ℕ} (hC : 3 ≤ C) (A : OnlinePacker C) (r : ℕ) :
    C * C * r ≤
      (A.run (List.replicate (C * r) 1)).length +
      (C - 1) * (A.run (List.replicate (C * r) 1 ++ List.replicate (C * r) (C - 1))).length := by
  let l₁ : List ℕ := List.replicate (C * r) 1
  let l₂ : List ℕ := List.replicate (C * r) (C - 1)
  have hall_l : ∀ a ∈ l₁ ++ l₂, a = 1 ∨ a = C - 1 := fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · exact Or.inl (List.mem_replicate.mp h1).2
    · exact Or.inr (List.mem_replicate.mp h2).2
  have hpack := A.isPacking_run fun a ha => by
    rcases hall_l a ha with rfl | rfl <;> omega
  have htot : (l₁ ++ l₂).sum = C * C * r := by
    simp only [l₁, l₂, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    have hmul : C * r + C * r * (C - 1) = C * r * (1 + (C - 1)) := by ring
    rw [hmul, show 1 + (C - 1) = C by omega]
    ring
  have hsum_bd := sum_bins_le_add_countP hC (A.run (l₁ ++ l₂)) hpack.sum_le
    fun bin hbin x hx => hall_l x (hpack.perm.subset (List.mem_flatten.mpr ⟨bin, hbin, hx⟩))
  rw [← hpack.sum_eq, htot] at hsum_bd
  have hcount : (A.run (l₁ ++ l₂)).countP (fun bin => bin.any (· == 1)) ≤ (A.run l₁).length := by
    rw [A.run_append, A.countP_any_runFrom fun _ ha =>
      beq_false_of_ne (by
        have := (List.mem_replicate.mp ha).2
        omega)]
    exact List.countP_le_length
  dsimp only [l₁, l₂] at hsum_bd hcount
  omega

private theorem twoPhase_packings {C : ℕ} (hC : 3 ≤ C) (r : ℕ) :
    IsPacking C (List.replicate (C * r) 1) (List.replicate r (List.replicate C 1)) ∧
    IsPacking C (List.replicate (C * r) 1 ++ List.replicate (C * r) (C - 1))
      (List.replicate (C * r) [1, C - 1]) :=
  ⟨IsPacking.of_replicate (by simp) fun x => by
      simp only [List.count_replicate]
      split_ifs <;> ring,
    IsPacking.of_replicate (by
      simp only [List.sum_cons, List.sum_nil]
      omega) fun x => by
      simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
        beq_iff_eq]
      split_ifs <;> omega⟩

private theorem twoPhase_not_isCompetitive {C : ℕ} (hC : 3 ≤ C) {a b : ℕ}
    (hab : (C * (C - 1) + 1) * a < C * C * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    (∀ μ : RandStrategy (binPackingProblem C),
      ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) ∧
    (∀ B : BehavioralStrategy (binPackingProblem C),
      ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add) := by
  let stream : ℕ → Bool → List ℕ := fun r phase =>
    if phase then List.replicate (C * r) 1
    else List.replicate (C * r) 1 ++ List.replicate (C * r) (C - 1)
  have hle : ∀ r phase, ∀ x ∈ stream r phase, x ≤ C := fun r phase x hx => by
    rcases twoPhase_packings hC r with ⟨h1, h2⟩
    cases phase
    · exact h2.le_of_mem hx
    · exact h1.le_of_mem hx
  let reqs : ℕ → Bool → List (binPackingProblem C).Req := fun r phase =>
    (stream r phase).attach.map fun ⟨x, hx⟩ => ⟨x, hle r phase x hx⟩
  have hmap : ∀ r phase, (reqs r phase).map Subtype.val = stream r phase :=
    fun _ _ => by simp [reqs]
  refine not_isCompetitive_of_weighted_lb Finset.univ
    (fun phase : Bool => if phase then 1 else C - 1)
    (rfl : (binPackingProblem C).ValidInit []) (C * C) (C * (C - 1) + 1)
    reqs (fun r phase => if phase then r else C * r) ?_ ?_ ?_ hab hc
  · intro r phase _
    rcases twoPhase_packings hC r with ⟨hpack₁, hpack₂⟩
    cases phase
    · have hf : (reqs r false).map Subtype.val =
          List.replicate (C * r) 1 ++ List.replicate (C * r) (C - 1) := hmap r false
      rcases exists_validSchedule_of_isPacking (hf.symm ▸ hpack₂) with ⟨off, hv, hcost⟩
      exact ⟨off, hv, by
        simpa only [List.length_replicate, Bool.false_eq_true, ↓reduceIte] using hcost⟩
    · have ht : (reqs r true).map Subtype.val = List.replicate (C * r) 1 := hmap r true
      rcases exists_validSchedule_of_isPacking (ht.symm ▸ hpack₁) with ⟨off, hv, hcost⟩
      exact ⟨off, hv, by simpa only [List.length_replicate, ↓reduceIte] using hcost⟩
  · intro r
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro r S
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul]
    have hwt := twoPhase_weighted_bound hC (DetStrategy.toOnlinePacker S) r
    have h1 := DetStrategy.toOnlinePacker_run_length S (reqs r true)
    have h2 := DetStrategy.toOnlinePacker_run_length S (reqs r false)
    rw [hmap] at h1 h2
    simp only [stream, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [h1, h2] at hwt
    exact hwt

/-- Mixed-strategy 2-phase `(1, C - 1)` Yao-minimax lower bound for every bin capacity `C ≥ 3`:
no countably supported mixed strategy `μ : RandStrategy (binPackingProblem C)`
(`PMF (DetStrategy _)`) is `(a / b)`-competitive against an oblivious adversary for any
`a / b < C² / (C * (C - 1) + 1)` and finite additive constant `c_add ≠ ⊤`. -/
theorem RandStrategy.not_isCompetitive_of_lt_twoPhase {C : ℕ} (hC : 3 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : (C * (C - 1) + 1) * a < C * C * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (twoPhase_not_isCompetitive hC hab hc).1 μ

/-- Behavioural-strategy 2-phase `(1, C - 1)` Yao-minimax lower bound for every bin capacity
`C ≥ 3`: no behavioural randomized strategy `B : BehavioralStrategy (binPackingProblem C)` is
`(a / b)`-competitive against an oblivious adversary for any `a / b < C² / (C * (C - 1) + 1)` and
finite additive constant `c_add ≠ ⊤`. -/
theorem BehavioralStrategy.not_isCompetitive_of_lt_twoPhase {C : ℕ} (hC : 3 ≤ C)
    (B : BehavioralStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : (C * (C - 1) + 1) * a < C * C * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  (twoPhase_not_isCompetitive hC hab hc).2 B

/-- Sharp mixed-strategy non-1-competitiveness: for every bin capacity `C ≥ 3` and every finite
additive constant `c_add ≠ ⊤`, no countably supported mixed strategy
`μ : RandStrategy (binPackingProblem C)` (`PMF (DetStrategy _)`) is `1`-competitive against an
oblivious adversary. -/
theorem RandStrategy.not_isCompetitive_one_of_ge_three {C : ℕ} (hC : 3 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive 1 c_add := by
  have hlt : (C * (C - 1) + 1) * 1 < C * C * 1 := by
    have : (C - 1) + 1 = C := by omega
    nlinarith
  simpa using RandStrategy.not_isCompetitive_of_lt_twoPhase hC μ hlt hc

/-- Sharp behavioural-strategy non-1-competitiveness: for every bin capacity `C ≥ 3` and every
finite additive constant `c_add ≠ ⊤`, no behavioural randomized strategy
`B : BehavioralStrategy (binPackingProblem C)` is `1`-competitive against an oblivious adversary. -/
theorem BehavioralStrategy.not_isCompetitive_one_of_ge_three {C : ℕ} (hC : 3 ≤ C)
    (B : BehavioralStrategy (binPackingProblem C)) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive 1 c_add := by
  have hlt : (C * (C - 1) + 1) * 1 < C * C * 1 := by
    have : (C - 1) + 1 = C := by omega
    nlinarith
  simpa using BehavioralStrategy.not_isCompetitive_of_lt_twoPhase hC B hlt hc

/-- Sharp deterministic non-1-competitiveness: for every bin capacity `C ≥ 3` and every additive
constant `b`, no deterministic online bin-packing strategy `S : DetStrategy (binPackingProblem C)`
is `1`-competitive (sharp because capacities `C ≤ 2` admit exact `1`-competitive online packing). -/
theorem DetStrategy.not_isCompetitive_one_of_ge_three {C : ℕ} (hC : 3 ≤ C)
    (S : DetStrategy (binPackingProblem C)) (b : ℕ) :
    ¬ S.IsCompetitive 1 b := by
  rw [← RandStrategy.isCompetitive_pure_iff]
  simpa using RandStrategy.not_isCompetitive_one_of_ge_three hC (PMF.pure S)
    (ENNReal.natCast_ne_top b)

/-- Alias for `DetStrategy.not_isCompetitive_one_of_ge_three`. -/
theorem DetStrategy.not_isCompetitive_one {C : ℕ} (hC : 3 ≤ C)
    (S : DetStrategy (binPackingProblem C)) (b : ℕ) :
    ¬ S.IsCompetitive 1 b :=
  DetStrategy.not_isCompetitive_one_of_ge_three hC S b

/-! ### 4. Concrete Randomized Brown–Liang and van Vliet Lower Bounds -/

/-- Mixed-strategy Brown–Liang (`> 1.536`) lower bound at capacity `1805`: no countably supported
mixed strategy (`PMF (DetStrategy _)`) achieves competitive ratio `a / b ≤ 1.536` with any finite
additive constant. -/
theorem RandStrategy.not_isCompetitive_gt_1536
    (μ : RandStrategy (binPackingProblem 1805)) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine RandStrategy.not_isCompetitive_of_lt_sylvester (k := 4) (by decide) μ ?_ hc
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- Behavioural-strategy Brown–Liang (`> 1.536`) lower bound at capacity `1805`: no behavioural
randomized strategy achieves competitive ratio `a / b ≤ 1.536` with any finite additive
constant. -/
theorem BehavioralStrategy.not_isCompetitive_gt_1536
    (B : BehavioralStrategy (binPackingProblem 1805)) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine BehavioralStrategy.not_isCompetitive_of_lt_sylvester (k := 4) (by decide) B ?_ hc
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- Mixed-strategy van Vliet (`> 1.5401`) lower bound at capacity `3263441`: no countably
supported mixed strategy (`PMF (DetStrategy _)`) achieves competitive ratio `a / b ≤ 1.5401` with
any finite additive constant. -/
theorem RandStrategy.not_isCompetitive_gt_15401
    (μ : RandStrategy (binPackingProblem 3263441)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine RandStrategy.not_isCompetitive_of_lt_sylvester (k := 5) (by decide) μ ?_ hc
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- Behavioural-strategy van Vliet (`> 1.5401`) lower bound at capacity `3263441`: no behavioural
randomized strategy achieves competitive ratio `a / b ≤ 1.5401` with any finite additive
constant. -/
theorem BehavioralStrategy.not_isCompetitive_gt_15401
    (B : BehavioralStrategy (binPackingProblem 3263441)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine BehavioralStrategy.not_isCompetitive_of_lt_sylvester (k := 5) (by decide) B ?_ hc
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- Mixed-strategy six-phase van Vliet (`> 1.5401474`) lower bound at capacity `10650056950805`
over countably supported mixed strategies `PMF (DetStrategy _)`. -/
theorem RandStrategy.not_isCompetitive_gt_15401474
    (μ : RandStrategy (binPackingProblem 10650056950805)) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine (profile_not_isCompetitive (by decide)
    (sylvesterCap_six ▸ SylvesterProfile.minimal (k := 6)) ?_ hc).1 μ
  rw [sylvesterNum_six, sylvesterDen_six]
  omega

/-- Behavioural-strategy six-phase van Vliet (`> 1.5401474`) lower bound at capacity
`10650056950805`. -/
theorem BehavioralStrategy.not_isCompetitive_gt_15401474
    (B : BehavioralStrategy (binPackingProblem 10650056950805)) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine (profile_not_isCompetitive (by decide)
    (sylvesterCap_six ▸ SylvesterProfile.minimal (k := 6)) ?_ hc).2 B
  rw [sylvesterNum_six, sylvesterDen_six]
  omega

/-- Arbitrary-capacity mixed-strategy van Vliet (`> 1.5401`) lower bound for every
`C ≥ 16317210` over countably supported mixed strategies `PMF (DetStrategy _)`. -/
theorem RandStrategy.not_isCompetitive_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine RandStrategy.not_isCompetitive_sylvester_of_ge_cap (by decide : 1 ≤ 5) hC μ ?_ hc
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- Arbitrary-capacity behavioural-strategy van Vliet (`> 1.5401`) lower bound for every
`C ≥ 16317210`. -/
theorem BehavioralStrategy.not_isCompetitive_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (B : BehavioralStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ B.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine BehavioralStrategy.not_isCompetitive_sylvester_of_ge_cap (by decide : 1 ≤ 5) hC B ?_ hc
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

end

end Cslib.Algorithms.Lean.BinPacking
