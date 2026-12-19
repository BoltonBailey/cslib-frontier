/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Condition Truncated Walk for Read-Once Learners (Internal)

Internal Layer-A machinery for the 3-condition truncated walk of [GargRazTal2018, §4], shared by
the moment-martingale bound (`Internal.MomentMartingale`) and the four-way walk partition
(`L2Extractor`):

* `WalkConfig`: bundles the learner `prog`, concept matrix `matrix`, and truncation thresholds
  `(ℓ₀, ℓ₁, r')`.
* Layer-by-layer sub-probability mass recursion `WalkConfig.walkMass`, vertex probabilities
  `vProb`, posteriors `post`, stopping predicates (`isSigVert`, `isSigVal`, `isBadEdge`),
  truncated posteriors/masses (`truncPost`, `truncMass`), and edge weights (`edgeMass`,
  `edgeProb`).
* Exact probabilistic identification `WalkConfig.walkMass_eq_card_survives` linking `walkMass`
  to the uniform fraction of surviving walks (`survives`, `runPrefix`), yielding
  `WalkConfig.sum_vProb_le_one`.
* Condition 2 (`sum_sigVal_post_le`, `sum_truncPost_ge`) bounds.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
-/

public section

namespace Cslib.BranchingPrograms.Learning.Internal

open Finset Cslib.BitString

/-- Product-space factorization: when `P : (Fin m → A) → Prop` does not depend on coordinate `i₀`,
intersecting with `Q (samples i₀)` multiplies the count by `#{a | Q a} / |A|`. -/
theorem card_pi_split_pred {m : ℕ} {A : Type*} [Fintype A] (i₀ : Fin m)
    (P : (Fin m → A) → Prop) (Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ s₁ s₂ : Fin m → A, (∀ j : Fin m, j ≠ i₀ → s₁ j = s₂ j) → (P s₁ ↔ P s₂)) :
    (#{samples : Fin m → A | P samples ∧ Q (samples i₀)} : ℝ) =
      (#{samples : Fin m → A | P samples} : ℝ) * ((#{a : A | Q a} : ℝ) / Fintype.card A) := by
  by_cases hA : Nonempty A
  · let e := Equiv.funSplitAt i₀ A
    let P' : ({j : Fin m // j ≠ i₀} → A) → Prop :=
      fun rest => P (e.symm (Classical.arbitrary A, rest))
    have : DecidablePred P' := fun rest => inferInstanceAs (Decidable (P _))
    have hPe (a : A) (rest : {j : Fin m // j ≠ i₀} → A) : P (e.symm (a, rest)) ↔ P' rest :=
      hP _ _ fun j hj => by simp [e, hj]
    have hcard_gen (R : A → Prop) [DecidablePred R] :
        #{samples : Fin m → A | P samples ∧ R (samples i₀)} =
          #{a : A | R a} * #{rest : {j : Fin m // j ≠ i₀} → A | P' rest} := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← e.symm.sum_comp,
        Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun rest _ => ?_
      simp only [hPe a rest, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte]
      by_cases h1 : P' rest <;> by_cases h2 : R a <;> simp [h1, h2]
    have hcard2 : #{samples : Fin m → A | P samples} =
        Fintype.card A * #{rest : {j : Fin m // j ≠ i₀} → A | P' rest} := by
      simpa only [and_true, Finset.filter_true, Finset.card_univ] using hcard_gen (fun _ => True)
    have hApos : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hcard_gen Q, hcard2, Nat.cast_mul, Nat.cast_mul]
    field_simp [hApos]
  · have hEmptyA : IsEmpty A := not_nonempty_iff.mp hA
    have : IsEmpty (Fin m → A) := ⟨fun f => hEmptyA.false (f i₀)⟩
    simp

/-- Configuration bundling a read-once learner `prog`, concept matrix `matrix`, and the three
truncation exponent thresholds `(ℓ₀, ℓ₁, r')` for the [GargRazTal2018, §4] truncated walk. -/
structure WalkConfig (m : ℕ) (S A X : Type*) where
  /-- The read-once branching-program learner. -/
  prog : ReadOnceProgram m S (A × Bool)
  /-- The Boolean concept matrix `M : A → X → Bool`. -/
  matrix : A → X → Bool
  /-- Significant-vertex `L₂` threshold exponent `ℓ₀`. -/
  ℓ₀ : ℝ
  /-- Significant-value `L_∞` threshold exponent `ℓ₁`. -/
  ℓ₁ : ℝ
  /-- Bad-edge signed-bias threshold exponent `r'`. -/
  r' : ℝ

namespace WalkConfig

section Prefix

variable {m : ℕ} {S A X : Type*} (cfg : WalkConfig m S A X)

/-- State reached by `cfg.prog` after reading the first `t` labeled samples of `(x, samples)`. -/
@[expose] def runPrefix (x : X) (samples : Fin m → A) : ℕ → S
  | 0 => cfg.prog.start
  | t + 1 =>
    if h : t < m then
      cfg.prog.step ⟨t, h⟩ (runPrefix x samples t)
        (samples ⟨t, h⟩, cfg.matrix (samples ⟨t, h⟩) x)
    else
      runPrefix x samples t

/-- `runPrefix x samples t` depends only on sample coordinates strictly before `t`. -/
theorem runPrefix_congr_lt (x : X) {s₁ s₂ : Fin m → A} {t : ℕ}
    (heq : ∀ i : Fin m, i.val < t → s₁ i = s₂ i) :
    cfg.runPrefix x s₁ t = cfg.runPrefix x s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runPrefix]
    split_ifs with h
    · rw [ih fun i hi => heq i (Nat.lt_succ_of_lt hi), heq ⟨t, h⟩ (Nat.lt_succ_self t)]
    · exact ih fun i hi => heq i (Nat.lt_succ_of_lt hi)

/-- Combined per-edge truncation loss `δ = 2 ^ (-(ℓ₁ - ℓ₀)) + 2 ^ (-r')`. -/
@[expose] noncomputable def δ : ℝ :=
  (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) + (2 : ℝ) ^ (-cfg.r')

/-- The per-edge truncation loss `cfg.δ` is nonnegative. -/
theorem δ_nonneg : 0 ≤ cfg.δ :=
  add_nonneg (by positivity) (by positivity)

end Prefix

/-! ### Mass recursion and exposed truncated-walk functionals -/

section MassRecursion

variable {m : ℕ} {S A X : Type*} [Fintype S] [Fintype A] [Fintype X] (cfg : WalkConfig m S A X)

open Classical in
/-- Layer-by-layer sub-probability mass `cfg.walkMass t s x` of unstopped walks reaching `(t, s)`
with secret `x`, applying Conditions 1 (significant vertex), 2 (significant value), and 3
(bad edge). -/
noncomputable def walkMass : ℕ → S → X → ℝ
  | 0, s, _ => if s = cfg.prog.start then (1 : ℝ) / Fintype.card X else 0
  | t + 1, s', x =>
    if h : t < m then
      let prev := walkMass t
      let vp : S → ℝ := fun s => ∑ y : X, prev s y
      let po : S → X → ℝ := fun s y => if vp s = 0 then 0 else prev s y / vp s
      let sv : S → Prop := fun s => 0 < vp s ∧ (2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X < ∑ y, po s y ^ 2
      let sg : S → X → Prop := fun s y => (2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X < po s y
      let tp : S → X → ℝ := fun s y => if sg s y then 0 else po s y
      let tm : S → X → ℝ := fun s y => if sv s ∨ sg s y then 0 else prev s y
      let be : S → A → Prop := fun s a =>
        (2 : ℝ) ^ (-cfg.r') < |∑ y : X, tp s y * signVal (cfg.matrix a y)|
      ∑ s : S, tm s x *
        ((∑ a : A, if ¬ be s a ∧ cfg.prog.step ⟨t, h⟩ s (a, cfg.matrix a x) = s'
          then (1 : ℝ) else 0) / Fintype.card A)
    else
      walkMass t s' x

/-- Total unstopped walk probability reaching vertex `(t, s)`. -/
@[expose] noncomputable def vProb (t : ℕ) (s : S) : ℝ :=
  ∑ x : X, cfg.walkMass t s x

/-- Conditional posterior distribution `post t s x` over secrets `x` given arrival at `(t, s)`. -/
@[expose] noncomputable def post (t : ℕ) (s : S) (x : X) : ℝ :=
  if cfg.vProb t s = 0 then 0 else cfg.walkMass t s x / cfg.vProb t s

/-- Condition 1: vertex `(t, s)` has positive probability and `L₂` collision probability
exceeding `2 ^ ℓ₀ / |X|`. -/
@[expose] def isSigVert (t : ℕ) (s : S) : Prop :=
  0 < cfg.vProb t s ∧ (2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X < ∑ y : X, cfg.post t s y ^ 2

/-- Condition 2: secret `x` has posterior probability exceeding `2 ^ ℓ₁ / |X|` at `(t, s)`. -/
@[expose] def isSigVal (t : ℕ) (s : S) (x : X) : Prop :=
  (2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X < cfg.post t s x

open Classical in
/-- Posterior at `(t, s)` with significant values zeroed out. -/
@[expose] noncomputable def truncPost (t : ℕ) (s : S) (x : X) : ℝ :=
  if cfg.isSigVal t s x then 0 else cfg.post t s x

open Classical in
/-- Unstopped mass continuing out of `(t, s)` with secret `x` (zeroed on Conditions 1–2). -/
@[expose] noncomputable def truncMass (t : ℕ) (s : S) (x : X) : ℝ :=
  if cfg.isSigVert t s ∨ cfg.isSigVal t s x then 0 else cfg.walkMass t s x

/-- Condition 3: row `a` has signed bias `> 2 ^ (-r')` against `cfg.truncPost t s`. -/
@[expose] def isBadEdge (t : ℕ) (s : S) (a : A) : Prop :=
  (2 : ℝ) ^ (-cfg.r') < |∑ y : X, cfg.truncPost t s y * signVal (cfg.matrix a y)|

open Classical in
/-- Mass traversing edge `(a, b)` out of `(t, s)` with secret `x`. -/
@[expose] noncomputable def edgeMass (t : ℕ) (s : S) (a : A) (b : Bool) (x : X) : ℝ :=
  if ¬ cfg.isBadEdge t s a ∧ cfg.matrix a x = b then
    cfg.truncMass t s x / Fintype.card A else 0

/-- Total probability traversing edge `(a, b)` out of `(t, s)`. -/
@[expose] noncomputable def edgeProb (t : ℕ) (s : S) (a : A) (b : Bool) : ℝ :=
  ∑ x : X, cfg.edgeMass t s a b x

/-- Predicate that walk `(x, samples)` avoids Conditions 1, 2, and 3 at all layers `< t`. -/
@[expose] def survives : ℕ → X → (Fin m → A) → Prop
  | 0, _, _ => True
  | t + 1, x, samples =>
    survives t x samples ∧
      if h : t < m then
        let s := cfg.runPrefix x samples t
        ¬ cfg.isSigVert t s ∧ ¬ cfg.isSigVal t s x ∧ ¬ cfg.isBadEdge t s (samples ⟨t, h⟩)
      else True

/-! ### Basic positivity, transition, and layer-0 identities -/

open Classical in
private theorem walkMass_succ_eq {t : ℕ} (h : t < m) (s' : S) (x : X) :
    cfg.walkMass (t + 1) s' x =
      ∑ s : S, cfg.truncMass t s x *
        ((∑ a : A, if ¬ cfg.isBadEdge t s a ∧ cfg.prog.step ⟨t, h⟩ s (a, cfg.matrix a x) = s'
          then (1 : ℝ) else 0) / Fintype.card A) := by
  rw [walkMass, dite_eq_left h]
  simp only [truncMass, isBadEdge, isSigVert, isSigVal, truncPost, post, vProb]
  convert rfl <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

open Classical in
/-- Next-layer walk mass decomposed over incoming edges `(s, a, b)`. -/
theorem walkMass_succ_eq_sum_edgeMass {t : ℕ} (h : t < m) (s' : S) (x : X) :
    cfg.walkMass (t + 1) s' x =
      ∑ e : S × A × Bool, match e with
        | (s, a, b) =>
          if cfg.prog.step ⟨t, h⟩ s (a, b) = s' then cfg.edgeMass t s a b x else 0 := by
  rw [cfg.walkMass_succ_eq h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [edgeMass]
  cases hM : cfg.matrix a x <;> by_cases hbad : cfg.isBadEdge t s a <;>
    simp only [hbad, not_true_eq_false, not_false_eq_true, ↓reduceIte, true_and, false_and,
      Bool.false_eq_true, Bool.true_eq_false] <;>
    split_ifs <;> ring

open Classical in
/-- Linear functional of `walkMass (t + 1) s'` decomposed over incoming edges `(s, a, b)`. -/
theorem sum_walkMass_succ_mul {t : ℕ} (h : t < m) (s' : S) (f : X → ℝ) :
    ∑ x : X, cfg.walkMass (t + 1) s' x * f x =
      ∑ e : S × A × Bool, match e with
        | (s, a, b) =>
          if cfg.prog.step ⟨t, h⟩ s (a, b) = s' then ∑ x : X, cfg.edgeMass t s a b x * f x
          else 0 := by
  simp_rw [cfg.walkMass_succ_eq_sum_edgeMass h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨s, a, b⟩ _ => ?_
  split_ifs <;> simp

open Classical in
/-- Total incoming edge probabilities equal `vProb (t + 1) s'`. -/
theorem vProb_succ_eq_sum_edgeProb {t : ℕ} (h : t < m) (s' : S) :
    cfg.vProb (t + 1) s' =
      ∑ e : S × A × Bool, match e with
        | (s, a, b) => if cfg.prog.step ⟨t, h⟩ s (a, b) = s' then cfg.edgeProb t s a b else 0 := by
  simpa only [vProb, edgeProb, mul_one] using cfg.sum_walkMass_succ_mul h s' (fun _ => 1)

private theorem walkMass_nonneg (t : ℕ) (s : S) (x : X) : 0 ≤ cfg.walkMass t s x := by
  classical
  induction t generalizing s with
  | zero =>
    dsimp only [walkMass]
    split_ifs <;> positivity
  | succ t ih =>
    by_cases h : t < m
    · rw [cfg.walkMass_succ_eq h]
      refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ (div_nonneg ?_ (Nat.cast_nonneg _))
      · dsimp only [truncMass]
        split_ifs
        · exact le_rfl
        · exact ih u
      · exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
    · simp only [walkMass, h, ↓reduceDIte]
      exact ih s

/-- Vertex reach probability is nonnegative. -/
theorem vProb_nonneg (t : ℕ) (s : S) : 0 ≤ cfg.vProb t s :=
  Finset.sum_nonneg fun x _ => cfg.walkMass_nonneg t s x

/-- Posterior probability is nonnegative. -/
theorem post_nonneg (t : ℕ) (s : S) (x : X) : 0 ≤ cfg.post t s x := by
  dsimp only [post]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (cfg.walkMass_nonneg t s x) (cfg.vProb_nonneg t s)

/-- Conditional posterior sums to `1` at every vertex of positive probability. -/
theorem sum_post_eq_one (t : ℕ) (s : S) (hpos : 0 < cfg.vProb t s) :
    ∑ x : X, cfg.post t s x = 1 := by
  simp only [post, hpos.ne', ↓reduceIte, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Joint walk mass factors as vertex probability times posterior. -/
theorem walkMass_eq_vProb_mul_post (t : ℕ) (s : S) (x : X) :
    cfg.walkMass t s x = cfg.vProb t s * cfg.post t s x := by
  dsimp only [post]
  split_ifs with h0
  · rw [mul_zero]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => cfg.walkMass_nonneg t s y).mp h0 x
      (Finset.mem_univ x)
  · exact (mul_div_cancel₀ _ h0).symm

/-- Non-significant vertices satisfy the `L₂` posterior bound. -/
theorem post_l2_le_of_not_isSigVert {t : ℕ} {s : S} (hns : ¬ cfg.isSigVert t s) :
    ∑ x : X, cfg.post t s x ^ 2 ≤ (2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X := by
  by_cases h0 : cfg.vProb t s = 0
  · simp only [post, h0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  · have hpos : 0 < cfg.vProb t s := lt_of_le_of_ne (cfg.vProb_nonneg t s) (Ne.symm h0)
    exact not_lt.mp fun hlt => hns ⟨hpos, hlt⟩

private theorem truncMass_nonneg (t : ℕ) (s : S) (x : X) : 0 ≤ cfg.truncMass t s x := by
  classical
  dsimp only [truncMass]
  split_ifs
  · exact le_rfl
  · exact cfg.walkMass_nonneg t s x

/-- Truncated posterior is nonnegative. -/
theorem truncPost_nonneg (t : ℕ) (s : S) (x : X) : 0 ≤ cfg.truncPost t s x := by
  classical
  dsimp only [truncPost]
  split_ifs
  · exact le_rfl
  · exact cfg.post_nonneg t s x

/-- Truncated posterior is bounded above by the full posterior. -/
theorem truncPost_le_post (t : ℕ) (s : S) (x : X) : cfg.truncPost t s x ≤ cfg.post t s x := by
  classical
  dsimp only [truncPost]
  split_ifs
  · exact cfg.post_nonneg t s x
  · exact le_rfl

/-- Truncated posterior obeys the uniform `L_∞` cap `2 ^ ℓ₁ / |X|`. -/
theorem truncPost_le_bound (t : ℕ) (s : S) (x : X) :
    cfg.truncPost t s x ≤ (2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X := by
  classical
  dsimp only [truncPost]
  split_ifs with h
  · positivity
  · exact not_lt.mp h

/-- At a non-significant vertex, `truncMass` factors as `vProb * truncPost`. -/
theorem truncMass_eq_vProb_mul_truncPost (t : ℕ) (s : S) (x : X) (hns : ¬ cfg.isSigVert t s) :
    cfg.truncMass t s x = cfg.vProb t s * cfg.truncPost t s x := by
  classical
  simp only [truncMass, truncPost, hns, false_or]
  split_ifs
  · ring
  · exact cfg.walkMass_eq_vProb_mul_post t s x

/-- Edge mass is nonnegative. -/
theorem edgeMass_nonneg (t : ℕ) (s : S) (a : A) (b : Bool) (x : X) :
    0 ≤ cfg.edgeMass t s a b x := by
  classical
  dsimp only [edgeMass]
  split_ifs
  · exact div_nonneg (cfg.truncMass_nonneg t s x) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Edge probability is nonnegative. -/
theorem edgeProb_nonneg (t : ℕ) (s : S) (a : A) (b : Bool) : 0 ≤ cfg.edgeProb t s a b :=
  Finset.sum_nonneg fun x _ => cfg.edgeMass_nonneg t s a b x

/-- If an edge has zero total probability, its per-secret mass vanishes for every secret `x`. -/
theorem edgeMass_eq_zero_of_edgeProb_eq_zero {t : ℕ} {s : S} {a : A} {b : Bool}
    (h0 : cfg.edgeProb t s a b = 0) (x : X) : cfg.edgeMass t s a b x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun y _ => cfg.edgeMass_nonneg t s a b y).mp h0 x
    (Finset.mem_univ x)

/-- Edge mass vanishes whenever the edge is bad, the source vertex is significant, or its
reach probability is zero. -/
theorem edgeMass_eq_zero_of_stopped {t : ℕ} {s : S} {a : A} {b : Bool} {x : X}
    (h : cfg.isBadEdge t s a ∨ cfg.isSigVert t s ∨ cfg.vProb t s = 0) :
    cfg.edgeMass t s a b x = 0 := by
  classical
  rcases h with hbad | hsig | hvp0
  · simp [edgeMass, hbad]
  · simp [edgeMass, truncMass, hsig]
  · by_cases hsig : cfg.isSigVert t s
    · simp [edgeMass, truncMass, hsig]
    · simp [edgeMass, cfg.truncMass_eq_vProb_mul_truncPost t s x hsig, hvp0]

/-- Edge probability vanishes whenever the edge is bad, the source vertex is significant, or its
reach probability is zero. -/
theorem edgeProb_eq_zero_of_stopped {t : ℕ} {s : S} {a : A} {b : Bool}
    (h : cfg.isBadEdge t s a ∨ cfg.isSigVert t s ∨ cfg.vProb t s = 0) :
    cfg.edgeProb t s a b = 0 := by
  simp [edgeProb, cfg.edgeMass_eq_zero_of_stopped h]

open Classical in
/-- At layer `0`, `vProb 0` is the point mass at `cfg.prog.start`. -/
theorem vProb_zero_eq [Nonempty X] (s : S) :
    cfg.vProb 0 s = if s = cfg.prog.start then 1 else 0 := by
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  by_cases hs : s = cfg.prog.start
  · subst hs
    simp only [vProb, walkMass, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hXpos.ne'
  · simp [vProb, walkMass, hs]

/-- At layer `0`, the posterior at `cfg.prog.start` is uniform over `X`. -/
theorem post_zero_start (x : X) :
    cfg.post 0 cfg.prog.start x = (1 : ℝ) / Fintype.card X := by
  have : Nonempty X := ⟨x⟩
  have hvp : cfg.vProb 0 cfg.prog.start = 1 := by simp [cfg.vProb_zero_eq]
  rw [post, hvp]
  simp [walkMass]

/-- No layer-`0` vertex is significant whenever `0 ≤ cfg.ℓ₀`. -/
theorem not_isSigVert_zero (hℓ₀ : 0 ≤ cfg.ℓ₀) (s : S) : ¬ cfg.isSigVert 0 s := by
  rintro ⟨hpos, hgt⟩
  have : Nonempty X := by
    by_contra hX
    have := not_nonempty_iff.mp hX
    simp [vProb] at hpos
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  by_cases hs : s = cfg.prog.start
  · subst hs
    have hsum : ∑ y : X, cfg.post 0 cfg.prog.start y ^ 2 = (1 : ℝ) / Fintype.card X := by
      simp only [cfg.post_zero_start, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
        sq]
      field_simp [hXpos.ne']
    have hle : (1 : ℝ) / Fintype.card X ≤ (2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X :=
      div_le_div_of_nonneg_right (Real.one_le_rpow (by norm_num) hℓ₀) hXpos.le
    linarith
  · have hvp0 : cfg.vProb 0 s = 0 := by simp [cfg.vProb_zero_eq, hs]
    linarith

/-! ### Probabilistic identity linking `walkMass` to surviving walks -/

/-- Survival through layer `t` depends only on sample coordinates strictly before `t`. -/
theorem survives_congr_lt (x : X) {s₁ s₂ : Fin m → A} {t : ℕ}
    (heq : ∀ i : Fin m, i.val < t → s₁ i = s₂ i) :
    cfg.survives t x s₁ ↔ cfg.survives t x s₂ := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    simp only [survives]
    refine and_congr (ih fun i hi => heq i (Nat.lt_succ_of_lt hi)) ?_
    split_ifs with h
    · rw [cfg.runPrefix_congr_lt x fun i hi => heq i (Nat.lt_succ_of_lt hi),
        heq ⟨t, h⟩ (Nat.lt_succ_self t)]
    · exact Iff.rfl

open Classical in
private theorem card_survives_succ_eq_sum {t : ℕ} (hlt : t < m) (s' : S) (x : X) :
    (#{samples : Fin m → A |
      cfg.survives (t + 1) x samples ∧ cfg.runPrefix x samples (t + 1) = s'} : ℝ) =
    ∑ s : S,
      if cfg.isSigVert t s ∨ cfg.isSigVal t s x then 0 else
        (#{samples : Fin m → A |
          (cfg.survives t x samples ∧ cfg.runPrefix x samples t = s) ∧
          (¬ cfg.isBadEdge t s (samples ⟨t, hlt⟩) ∧
            cfg.prog.step ⟨t, hlt⟩ s (samples ⟨t, hlt⟩, cfg.matrix (samples ⟨t, hlt⟩) x) = s')} :
          ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun samples => cfg.runPrefix x samples t)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hstop
  · have hempty : #{samples : Fin m → A |
        (cfg.survives (t + 1) x samples ∧ cfg.runPrefix x samples (t + 1) = s') ∧
          cfg.runPrefix x samples t = s} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro samples _ ⟨⟨hsurv, _⟩, hst⟩
      simp only [survives, hlt, ↓reduceDIte, hst] at hsurv
      exact hstop.elim hsurv.2.1 hsurv.2.2.1
    simp [hempty]
  · push Not at hstop
    congr 2
    ext samples
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, survives, runPrefix, hlt, ↓reduceDIte]
    grind

open Classical in
/-- Exact probabilistic identity: `cfg.walkMass t s x` equals the uniform fraction of
`(x, samples)` in `X × (Fin m → A)` that survive layers `< t` and reach `(t, s)`. -/
theorem walkMass_eq_card_survives [Nonempty A] :
    ∀ (t : ℕ) (s : S) (x : X),
      cfg.walkMass t s x =
        (#{samples : Fin m → A |
          cfg.survives t x samples ∧ cfg.runPrefix x samples t = s} : ℝ) /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro s x
    simp only [walkMass, survives, true_and, runPrefix]
    have hAm : (Fintype.card (Fin m → A) : ℝ) ≠ 0 := by positivity
    split_ifs with hs
    · subst hs
      simp only [Finset.filter_true, Finset.card_univ]
      field_simp [hAm]
    · have hempty : #{samples : Fin m → A | cfg.prog.start = s} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun _ _ hEq => hs hEq.symm
      rw [hempty, Nat.cast_zero, zero_div]
  | succ t ih =>
    intro s' x
    by_cases hlt : t < m
    · rw [cfg.walkMass_succ_eq hlt, cfg.card_survives_succ_eq_sum hlt s' x, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hstop : cfg.isSigVert t s ∨ cfg.isSigVal t s x
      · rw [ite_eq_left hstop, truncMass, ite_eq_left hstop, zero_mul, zero_div]
      · rw [ite_eq_right hstop, truncMass, ite_eq_right hstop, ih s x]
        have hsplit := card_pi_split_pred ⟨t, hlt⟩
          (fun samples => cfg.survives t x samples ∧ cfg.runPrefix x samples t = s)
          (fun a => ¬ cfg.isBadEdge t s a ∧ cfg.prog.step ⟨t, hlt⟩ s (a, cfg.matrix a x) = s')
          (fun s₁ s₂ heq =>
            have hlt' : ∀ i : Fin m, i.val < t → s₁ i = s₂ i :=
              fun i hi => heq i (Fin.ne_of_val_ne (Nat.ne_of_lt hi))
            and_congr (cfg.survives_congr_lt x hlt') (by rw [cfg.runPrefix_congr_lt x hlt']))
        have hcard_a : (#{a : A | ¬ cfg.isBadEdge t s a ∧
            cfg.prog.step ⟨t, hlt⟩ s (a, cfg.matrix a x) = s'} : ℝ) =
            ∑ a : A, if ¬ cfg.isBadEdge t s a ∧
                cfg.prog.step ⟨t, hlt⟩ s (a, cfg.matrix a x) = s'
              then (1 : ℝ) else 0 := by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [show (#{samples : Fin m → A |
            (cfg.survives t x samples ∧ cfg.runPrefix x samples t = s) ∧
            (¬ cfg.isBadEdge t s (samples ⟨t, hlt⟩) ∧
              cfg.prog.step ⟨t, hlt⟩ s (samples ⟨t, hlt⟩, cfg.matrix (samples ⟨t, hlt⟩) x) = s')} :
            ℝ) = _ from by simpa only [Finset.filter_congr_decidable] using hsplit, hcard_a]
        ring
    · rw [walkMass, dite_eq_right hlt, ih s' x]
      congr 3
      ext samples
      simp [survives, runPrefix, hlt]

/-- Walk mass freezes once `t` reaches `m`: `walkMass t = walkMass (min t m)`. -/
theorem walkMass_eq_min (t : ℕ) (s : S) (x : X) :
    cfg.walkMass t s x = cfg.walkMass (min t m) s x := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t < m
    · rw [min_eq_left (Nat.succ_le_of_lt h)]
    · have hge : m ≤ t := not_lt.mp h
      rw [walkMass, dite_eq_right h, ih, min_eq_right hge, min_eq_right (Nat.le_succ_of_le hge)]

/-- Total unstopped vertex probabilities across any layer `t : ℕ` sum to at most `1`. -/
theorem sum_vProb_le_one (t : ℕ) : ∑ s : S, cfg.vProb t s ≤ 1 := by
  classical
  have hmin : ∑ s : S, cfg.vProb t s = ∑ s : S, cfg.vProb (min t m) s :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => cfg.walkMass_eq_min t s x
  rw [hmin]
  by_cases hX : Nonempty X
  · by_cases hA : Nonempty A
    · have hden : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
      simp only [vProb, cfg.walkMass_eq_card_survives (min t m)]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_div]
      rw [div_le_one hden]
      have hsum (x : X) :
          ∑ s : S, #{samples : Fin m → A |
            cfg.survives (min t m) x samples ∧ cfg.runPrefix x samples (min t m) = s} ≤
            Fintype.card (Fin m → A) := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (cfg.survives (min t m) x)) (t := Finset.univ)
          (f := fun samples => cfg.runPrefix x samples (min t m)) (fun _ _ => Finset.mem_univ _)
        simp only [Finset.filter_filter] at hfib
        exact hfib.symm.trans_le (Finset.card_le_univ _)
      have hnat : ∑ x : X, ∑ s : S,
          #{samples : Fin m → A |
            cfg.survives (min t m) x samples ∧ cfg.runPrefix x samples (min t m) = s} ≤
          Fintype.card X * Fintype.card (Fin m → A) :=
        (Finset.sum_le_sum fun x _ => hsum x).trans_eq (by simp)
      exact_mod_cast hnat
    · have := not_nonempty_iff.mp hA
      cases hk : min t m with
      | zero =>
        simp only [cfg.vProb_zero_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
      | succ k =>
        have hlt : k < m := by omega
        have hz (s : S) (x : X) : cfg.walkMass (k + 1) s x = 0 := by
          simp [cfg.walkMass_succ_eq hlt]
        simp [vProb, hz]
  · have := not_nonempty_iff.mp hX
    simp [vProb]

/-! ### Condition 2 (significant values) bounds -/

open Classical in
/-- At a non-significant vertex, the posterior mass on significant values is at most
`2 ^ (-(ℓ₁ - ℓ₀))`. -/
theorem sum_sigVal_post_le (t : ℕ) (s : S) (hns : ¬ cfg.isSigVert t s) :
    ∑ x : X, (if cfg.isSigVal t s x then cfg.post t s x else 0) ≤
      (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) := by
  by_cases hX : Nonempty X
  · have hthr_pos : (0 : ℝ) < (2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X := by positivity
    have hmul : ((2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X) *
        ∑ x : X, (if cfg.isSigVal t s x then cfg.post t s x else 0) ≤
        ∑ x : X, cfg.post t s x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · rw [sq]
        exact mul_le_mul_of_nonneg_right (le_of_lt hx) (cfg.post_nonneg t s x)
      · rw [mul_zero]
        exact sq_nonneg _
    have hdiv : ∑ x : X, (if cfg.isSigVal t s x then cfg.post t s x else 0) ≤
        ((2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X) / ((2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X) :=
      (le_div_iff₀' hthr_pos).mpr (hmul.trans (cfg.post_l2_le_of_not_isSigVert hns))
    exact hdiv.trans_eq (by real_log)
  · have := not_nonempty_iff.mp hX
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity

/-- At a non-significant vertex, the truncated posterior retains mass at least
`1 - 2 ^ (-(ℓ₁ - ℓ₀))`. -/
theorem sum_truncPost_ge (t : ℕ) (s : S)
    (hpos : 0 < cfg.vProb t s) (hns : ¬ cfg.isSigVert t s) :
    1 - (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) ≤ ∑ x : X, cfg.truncPost t s x := by
  classical
  have hsplit : ∑ x : X, cfg.truncPost t s x +
      ∑ x : X, (if cfg.isSigVal t s x then cfg.post t s x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← cfg.sum_post_eq_one t s hpos]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [truncPost]
    by_cases h : cfg.isSigVal t s x <;> simp [h]
  linarith [cfg.sum_sigVal_post_le t s hns]

end MassRecursion

end WalkConfig

end Cslib.BranchingPrograms.Learning.Internal
