/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Probability.Fooling
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Internal.MatrixTruncation
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-round Forbes–Kelley restriction error bound (internal)

Proves the single-round restriction error estimate `roundError_le` for width-`w` read-once
branching programs under a `k`-wise independent coordinate mask `T` and a `δ`-biased shift `X`,
together with reusable `PMF` triangle-inequality and `k`-wise indicator-product lemmas.
-/

public section

namespace Cslib.BranchingPrograms.ForbesKelleyPRG.Internal

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Reusable `PMF` expectation, subset-counting, and `k`-wise indicator helpers -/

private theorem expect_prod_pmf_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (f : α → β → ℝ) :
    (∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f a b) ^ 2 ≤
      ∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f a b ^ 2 := by
  have hp : (∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f a b) ^ 2 ≤
      ∑ a : α, (p a).toReal * (∑ b : β, (q b).toReal * f a b) ^ 2 := by
    simpa only [Probability.PMF.inner, mul_one, Probability.PMF.sum_toReal, sq] using
      Probability.PMF.inner_sq_le p (fun a => ∑ b : β, (q b).toReal * f a b) (fun _ => 1)
  refine hp.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  simpa only [Probability.PMF.inner, mul_one, Probability.PMF.sum_toReal, sq] using
    Probability.PMF.inner_sq_le q (f a) (fun _ => 1)

/-- Double-expectation triangle inequality under two independent finite `PMF`s. -/
theorem abs_sum_prod_pmf_le {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (Q : PMF β) {f g : α → β → ℝ} (hfg : ∀ a b, |f a b| ≤ g a b) :
    |∑ a, (P a).toReal * ∑ b, (Q b).toReal * f a b| ≤
      ∑ a, (P a).toReal * ∑ b, (Q b).toReal * g a b := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hfg a b) ENNReal.toReal_nonneg

private theorem card_powerset_filter_le_succ_pow (L r : ℕ) :
    #((Finset.range L).powerset.filter fun S => #S ≤ r) ≤ (L + 1) ^ r := by
  have hbi : (Finset.range L).powerset.filter (fun S => #S ≤ r) =
      (Finset.range (r + 1)).biUnion fun j => (Finset.range L).powersetCard j := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun ⟨hsub, hle⟩ => ⟨#S, Nat.lt_succ_of_le hle, hsub, rfl⟩,
      fun ⟨_, hj, hsub, hcard⟩ => ⟨hsub, hcard ▸ Nat.lt_succ_iff.1 hj⟩⟩
  calc #((Finset.range L).powerset.filter fun S => #S ≤ r)
      ≤ ∑ j ∈ Finset.range (r + 1), #((Finset.range L).powersetCard j) := hbi ▸ card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), L.choose j := by simp [card_powersetCard]
    _ ≤ ∑ j ∈ Finset.range (r + 1), L ^ j * 1 ^ (r - j) * r.choose j :=
        sum_le_sum fun j hj => by
          simp only [one_pow, mul_one]
          calc L.choose j = L.choose j * 1 := (mul_one _).symm
            _ ≤ L ^ j * r.choose j :=
              Nat.mul_le_mul (Nat.choose_le_pow L j)
                (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj)))
    _ = (L + 1) ^ r := (add_pow L 1 r).symm

/-- Under a `k`-wise independent distribution, the probability that `#U ≤ k` coordinates equal `b`
is `2⁻¹ ^ #U`. -/
theorem expect_prod_bit_eq_inv_two_pow {L k : ℕ} {T : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) {U : Finset (Fin L)} (hU : #U ≤ k) (b : Bool) :
    ∑ t : Fin L → Bool, (T t).toReal * (∏ i ∈ U, if t i = b then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ #U := by
  have hprod (t : Fin L → Bool) :
      (∏ i ∈ U, if t i = b then (1 : ℝ) else 0) =
        (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t := by
    calc ∏ i ∈ U, (if t i = b then (1 : ℝ) else 0)
        = ∏ i ∈ U, ((2 : ℝ)⁻¹ * (1 + signVal b * chi ℝ {i} t)) :=
          prod_congr rfl fun i _ => by
            rw [chi_singleton]
            cases b <;> cases t i <;> simp [signVal] <;> norm_num
      _ = (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, ∏ i ∈ V, (signVal b * chi ℝ {i} t) := by
          rw [prod_mul_distrib, prod_const, Finset.prod_one_add]
      _ = (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t := by
          congr 1
          refine sum_congr rfl fun V _ => ?_
          rw [prod_mul_distrib, prod_const, chi_eq_prod_signVal]
          congr 1
          exact prod_congr rfl fun i _ => chi_singleton i t
  calc ∑ t : Fin L → Bool, (T t).toReal * (∏ i ∈ U, if t i = b then (1 : ℝ) else 0)
      = (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, signVal b ^ #V * bias T V := by sum_ring [hprod, bias]
    _ = (2 : ℝ)⁻¹ ^ #U * (signVal b ^ #(∅ : Finset (Fin L)) * bias T ∅) := by
        congr 1
        refine sum_eq_single ∅ (fun V hV hVne => ?_) (fun h => absurd (empty_mem_powerset U) h)
        rw [abs_nonpos_iff.1 (hT V (ne_empty_iff_nonempty.1 hVne)
          ((card_le_card (mem_powerset.1 hV)).trans hU)), mul_zero]
    _ = (2 : ℝ)⁻¹ ^ #U := by simp

/-! ### Low-part and exact-hit error bounds -/

private noncomputable def maskInd {L : ℕ} (S : Finset ℕ) (t : Fin L → Bool) : ℝ :=
  ∏ i ∈ toFinSet L S, if !t i then (1 : ℝ) else 0

private theorem maskInd_mem_Icc {L : ℕ} (S : Finset ℕ) (t : Fin L → Bool) :
    0 ≤ maskInd S t ∧ maskInd S t ≤ 1 := by
  dsimp only [maskInd]
  induction toFinSet L S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    split_ifs
    · constructor <;> linarith [ih.1, ih.2]
    · constructor <;> norm_num

private theorem restrShift_prod_eq {L : ℕ} (T X : Fin L → Bool) {S : Finset ℕ}
    (hS : S ⊆ Finset.range L) :
    ∏ i ∈ S, restrShift T X i = maskInd S T * chi ℝ (toFinSet L S) X := by
  calc ∏ i ∈ S, restrShift T X i
      = ∏ i ∈ (toFinSet L S).map Fin.valEmbedding, restrShift T X i := by
        rw [map_valEmbedding_toFinSet hS]
    _ = ∏ i ∈ toFinSet L S, restrShift T X i.val := Finset.prod_map _ _ _
    _ = maskInd S T * chi ℝ (toFinSet L S) X := by
        rw [maskInd, chi_eq_prod_signVal, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        simp only [restrShift, Fin.is_lt, ↓reduceDIte, Fin.eta]
        cases T i <;> cases X i <;> simp [signVal]

private theorem choiceProd_vecMul_abs_le_one {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {S : Finset ℕ} {m : ℕ} (hm : m ≤ L) (hS : S ⊆ Finset.range m) (s : Fin w) :
    |Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s| ≤ 1 := by
  have hsq : Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 ≤ 1 :=
    ((Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ s)).trans
      (Finset.single_le_sum (f := fun A => ∑ s' : Fin w,
        Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 m) s' ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_powerset.2 hS))).trans_eq
      (sum_choiceProd_sq_eq_one P m hm)
  rw [abs_le]
  constructor <;> nlinarith

private theorem abs_sum_pmf_Icc_le_one {α : Type*} [Fintype α] (T : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : |∑ a, (T a).toReal * f a| ≤ 1 :=
  Probability.PMF.abs_sum_toReal_mul_le_of_support T fun a _ => by
    rw [abs_of_nonneg (hf a).1]
    exact (hf a).2

private theorem card_subset_powerset_le {L k : ℕ} {A : Finset (Finset ℕ)}
    (hA : A ⊆ (Finset.range L).powerset.filter fun S => #S ≤ k) : (#A : ℝ) ≤ (L + 1 : ℝ) ^ k := by
  exact_mod_cast (card_le_card hA).trans (card_powerset_filter_le_succ_pow L k)

private theorem rowL1LeOne_mulVec_abs_le_one {w : ℕ} {M : Matrix (Fin w) (Fin w) ℝ}
    (hM : rowL1LeOne M) {v : Fin w → ℝ} (hv : ∀ s, |v s| ≤ 1) (s : Fin w) :
    |Matrix.mulVec M v s| ≤ 1 :=
  calc |∑ s' : Fin w, M s s' * v s'|
      ≤ ∑ s' : Fin w, |M s s'| * |v s'| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ s' : Fin w, |M s s'| * 1 :=
        sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hv s') (abs_nonneg _)
    _ ≤ 1 := by simpa using hM s

private theorem abs_sum_mul_le_card {w : ℕ} {a b : Fin w → ℝ}
    (ha : ∀ s, |a s| ≤ 1) (hb : ∀ s, |b s| ≤ 1) :
    |∑ s : Fin w, a s * b s| ≤ w := by
  calc |∑ s : Fin w, a s * b s|
      ≤ ∑ s : Fin w, |a s| * |b s| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ _s : Fin w, (1 : ℝ) * 1 :=
        sum_le_sum fun s _ => mul_le_mul (ha s) (hb s) (abs_nonneg _) zero_le_one
    _ = w := by simp

private theorem lowPart_sub_stepMat₀_dot {L w k : ℕ} (hk : 1 ≤ k)
    (P : ReadOnceProgram L (Fin w) Bool) (t x : Fin L → Bool) :
    startVec P ⬝ᵥ Matrix.mulVec
        (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
          segProd (stepMat₀ P) 0 L) (accVec P) =
      ∑ S ∈ ((Finset.range L).powerset.filter fun S => #S < k).erase ∅,
        (∏ i ∈ S, restrShift t x i) *
          (startVec P ⬝ᵥ
            Matrix.mulVec (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) (accVec P)) := by
  have hempty : ∅ ∈ (Finset.range L).powerset.filter fun S => #S < k := by
    simpa only [mem_filter, mem_powerset, empty_subset, card_empty, true_and] using
      Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hlow : lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
        segProd (stepMat₀ P) 0 L =
      ∑ S ∈ ((Finset.range L).powerset.filter fun S => #S < k).erase ∅,
        (∏ i ∈ S, restrShift t x i) • choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L := by
    rw [lowPart, ← add_sum_erase _ _ hempty, choiceProd_smul_zero _ _ _ (empty_subset _),
      prod_empty, one_smul, show choiceProd (stepMat₀ P) (stepMat₁ P) ∅ 0 L =
        segProd (stepMat₀ P) 0 L by simp [choiceProd], add_sub_cancel_left]
    exact sum_congr rfl fun S hS =>
      choiceProd_smul_zero _ _ _ (mem_powerset.1 (mem_filter.1 (mem_of_mem_erase hS)).1)
  rw [hlow, Matrix.sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun _ _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem lowPart_error_le {L w k : ℕ} (hk : 1 ≤ k) (P : ReadOnceProgram L (Fin w) Bool)
    {T X : PMF (Fin L → Bool)} {δ : ℝ} (hδ : 0 ≤ δ) (hX : IsSmallBias δ X) :
    |∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
            segProd (stepMat₀ P) 0 L)
          (accVec P))| ≤
      w * (L + 1 : ℝ) ^ k * δ := by
  let P₀ : Finset (Finset ℕ) := ((Finset.range L).powerset.filter fun S => #S < k).erase ∅
  let c (S : Finset ℕ) : ℝ :=
    startVec P ⬝ᵥ Matrix.mulVec (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) (accVec P)
  have hswap :
      (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
            segProd (stepMat₀ P) 0 L) (accVec P))) =
      ∑ S ∈ P₀, ∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S) := by
    sum_ring [lowPart_sub_stepMat₀_dot hk P]
  rw [hswap]
  have hterm : ∀ S ∈ P₀,
      |∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S)| ≤ w * δ := by
    intro S hS
    have hSL : S ⊆ Finset.range L := mem_powerset.1 (mem_filter.1 (mem_of_mem_erase hS)).1
    have hUne : (toFinSet L S).Nonempty := by
      rw [← card_pos, card_toFinSet hSL]
      exact (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS)).card_pos
    have hsum_eq :
        (∑ t : Fin L → Bool, (T t).toReal *
          ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S)) =
        (∑ t : Fin L → Bool, (T t).toReal * maskInd S t) * (bias X (toFinSet L S) * c S) := by
      sum_ring [restrShift_prod_eq _ _ hSL, bias]
    rw [hsum_eq, abs_mul, abs_mul]
    have hT01 : |∑ t, (T t).toReal * maskInd S t| ≤ 1 :=
      abs_sum_pmf_Icc_le_one T (maskInd_mem_Icc S)
    have hc : |c S| ≤ w := by
      dsimp only [c]
      rw [Matrix.dotProduct_mulVec, dotProduct]
      exact abs_sum_mul_le_card (fun s => choiceProd_vecMul_abs_le_one P le_rfl hSL s) fun s => by
        dsimp only [accVec]
        cases P.accept s <;> norm_num
    calc _ ≤ 1 * (δ * w) := mul_le_mul hT01
          (mul_le_mul (hX _ hUne) hc (abs_nonneg _) hδ) (by positivity) zero_le_one
      _ = w * δ := by ring
  have hcardP : (#P₀ : ℝ) ≤ (L + 1 : ℝ) ^ k :=
    card_subset_powerset_le fun S hS => by
      dsimp only [P₀] at hS
      have hm := mem_filter.1 (mem_of_mem_erase hS)
      exact mem_filter.2 ⟨hm.1, hm.2.le⟩
  calc |∑ S ∈ P₀, _|
      ≤ ∑ _S ∈ P₀, (w * δ) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = (#P₀ : ℝ) * (w * δ) := by simp
    _ ≤ (L + 1 : ℝ) ^ k * (w * δ) := mul_le_mul_of_nonneg_right hcardP (by positivity)
    _ = w * (L + 1 : ℝ) ^ k * δ := by ring

private noncomputable def exactHitSets (j k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range j).powerset.filter fun S => #S = k - 1

private theorem notMem_of_mem_exactHitSets {j k : ℕ} {S : Finset ℕ} (hS : S ∈ exactHitSets j k) :
    j ∉ S := fun hm =>
  Nat.lt_irrefl j (mem_range.1 (mem_powerset.1 (mem_filter.1 hS).1 hm))

private theorem insert_subset_range_of_mem_exactHitSets {j k : ℕ} {S : Finset ℕ}
    (hS : S ∈ exactHitSets j k) : insert j S ⊆ Finset.range (j + 1) :=
  Finset.insert_subset_iff.2 ⟨mem_range.2 (Nat.lt_succ_self j),
    (mem_powerset.1 (mem_filter.1 hS).1).trans (Finset.range_mono (Nat.le_succ j))⟩

private noncomputable def exactHitTerm {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : PMF (Fin L → Bool)) (j : ℕ) (S S' : Finset ℕ) : ℝ :=
  let c (A : Finset ℕ) (s : Fin w) : ℝ :=
    Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j A) 0 (j + 1)) s
  (∑ t : Fin L → Bool, (T t).toReal * (maskInd (insert j S) t * maskInd (insert j S') t)) *
  bias X (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) *
  (∑ s : Fin w, c S s * c S' s)

private theorem exactHit_u_sq_expand {L w k j : ℕ} (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) (T X : PMF (Fin L → Bool)) :
    ∑ s : Fin w, ∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (Matrix.vecMul (startVec P)
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s) ^ 2 =
      ∑ S ∈ exactHitSets j k, ∑ S' ∈ exactHitSets j k, exactHitTerm P T X j S S' := by
  let c (A : Finset ℕ) (s : Fin w) : ℝ :=
    Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j A) 0 (j + 1)) s
  have hu_sq (t x : Fin L → Bool) (s : Fin w) :
      (Matrix.vecMul (startVec P)
        (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s) ^ 2 =
        ∑ S ∈ exactHitSets j k, ∑ S' ∈ exactHitSets j k,
          (maskInd (insert j S) t * maskInd (insert j S') t) *
            chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x *
            (c S s * c S' s) := by
    have hexact : exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k =
        ∑ S ∈ exactHitSets j k, (∏ i ∈ insert j S, restrShift t x i) •
          choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1) :=
      sum_congr rfl fun _ hS =>
        choiceProd_smul_zero _ _ _ (insert_subset_range_of_mem_exactHitSets hS)
    have hu : Matrix.vecMul (startVec P)
        (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s =
        ∑ S ∈ exactHitSets j k, (∏ i ∈ insert j S, restrShift t x i) * c S s := by
      rw [hexact, Matrix.vecMul_sum, Finset.sum_apply]
      exact sum_congr rfl fun _ _ => by rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu, sq, sum_mul_sum]
    refine sum_congr rfl fun S hS => sum_congr rfl fun S' hS' => ?_
    have hSL := (insert_subset_range_of_mem_exactHitSets hS).trans (Finset.range_mono hj)
    have hS'L := (insert_subset_range_of_mem_exactHitSets hS').trans (Finset.range_mono hj)
    rw [restrShift_prod_eq t x hSL, restrShift_prod_eq t x hS'L, ← chi_mul_chi]
    ring
  sum_ring [hu_sq, exactHitTerm, bias]

private theorem exactHit_diag_le {L w k j : ℕ} (hk : 1 ≤ k) (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) :
    ∑ S ∈ exactHitSets j k, exactHitTerm P T X j S S ≤ (2 : ℝ)⁻¹ ^ k := by
  have htermS : ∀ S ∈ exactHitSets j k, exactHitTerm P T X j S S =
      (2 : ℝ)⁻¹ ^ k * ∑ s : Fin w,
        Matrix.vecMul (startVec P)
          (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1)) s ^ 2 := by
    intro S hS
    have hSsubL := (insert_subset_range_of_mem_exactHitSets hS).trans (Finset.range_mono hj)
    have hScard : #(insert j S) = k := by
      rw [card_insert_of_notMem (notMem_of_mem_exactHitSets hS), (mem_filter.1 hS).2]
      omega
    have hsq (t : Fin L → Bool) :
        maskInd (insert j S) t * maskInd (insert j S) t =
          ∏ i ∈ toFinSet L (insert j S), if t i = false then (1 : ℝ) else 0 := by
      rw [maskInd, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun i _ => by cases t i <;> simp
    dsimp only [exactHitTerm]
    simp_rw [hsq]
    rw [symmDiff_self, Finset.bot_eq_empty, bias_empty, mul_one,
      expect_prod_bit_eq_inv_two_pow hT (by rw [card_toFinSet hSsubL, hScard]) false,
      card_toFinSet hSsubL, hScard]
    congr 1
    exact sum_congr rfl fun _ _ => (sq _).symm
  rw [sum_congr rfl htermS, ← Finset.mul_sum]
  have hsumc : ∑ S ∈ exactHitSets j k, ∑ s : Fin w,
      Matrix.vecMul (startVec P)
        (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1)) s ^ 2 ≤ 1 := by
    have hinj : ∀ S₁ ∈ exactHitSets j k, ∀ S₂ ∈ exactHitSets j k,
        insert j S₁ = insert j S₂ → S₁ = S₂ := fun _ h1 _ h2 h => by
      simpa [erase_insert (notMem_of_mem_exactHitSets h1),
        erase_insert (notMem_of_mem_exactHitSets h2)] using congrArg (·.erase j) h
    have hsub : (exactHitSets j k).image (insert j) ⊆ (Finset.range (j + 1)).powerset :=
      fun _ hA => by
        rcases mem_image.1 hA with ⟨_, hS, rfl⟩
        exact mem_powerset.2 (insert_subset_range_of_mem_exactHitSets hS)
    rw [← Finset.sum_image (s := exactHitSets j k) (g := insert j)
      (f := fun A => ∑ s : Fin w, Matrix.vecMul (startVec P)
        (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 (j + 1)) s ^ 2) hinj]
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _).trans_eq (sum_choiceProd_sq_eq_one P (j + 1) hj)
  exact (mul_le_mul_of_nonneg_left hsumc (by positivity)).trans_eq (mul_one _)

private theorem exactHit_offDiag_le {L w k j : ℕ} (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hX : IsSmallBias δ X) :
    ∑ S ∈ exactHitSets j k, ∑ S' ∈ (exactHitSets j k).erase S, exactHitTerm P T X j S S' ≤
      w * (L + 1 : ℝ) ^ (2 * k) * δ := by
  have hterm_le : ∀ S ∈ exactHitSets j k, ∀ S' ∈ (exactHitSets j k).erase S,
      |exactHitTerm P T X j S S'| ≤ w * δ := by
    intro S hS S' hS'
    have hS'm := mem_of_mem_erase hS'
    have hSsubJ := insert_subset_range_of_mem_exactHitSets hS
    have hS'subJ := insert_subset_range_of_mem_exactHitSets hS'm
    have hne_sym : (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h0
      have heq := toFinSet_injOn L (hSsubJ.trans (Finset.range_mono hj))
        (hS'subJ.trans (Finset.range_mono hj)) (symmDiff_eq_empty.1 h0)
      have her := congrArg (·.erase j) heq
      rw [erase_insert (notMem_of_mem_exactHitSets hS),
        erase_insert (notMem_of_mem_exactHitSets hS'm)] at her
      exact (ne_of_mem_erase hS').symm her
    have hT01 : |∑ t : Fin L → Bool, (T t).toReal *
        (maskInd (insert j S) t * maskInd (insert j S') t)| ≤ 1 :=
      abs_sum_pmf_Icc_le_one T fun t =>
        let h1 := maskInd_mem_Icc (insert j S) t
        let h2 := maskInd_mem_Icc (insert j S') t
        ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩
    have hcw := abs_sum_mul_le_card
      (fun s => choiceProd_vecMul_abs_le_one P hj hSsubJ s)
      (fun s => choiceProd_vecMul_abs_le_one P hj hS'subJ s)
    dsimp only [exactHitTerm]
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * δ * w := mul_le_mul (mul_le_mul hT01 (hX _ hne_sym) (abs_nonneg _) zero_le_one)
          hcw (abs_nonneg _) (by positivity)
      _ = w * δ := by ring
  have hcardPj : (#(exactHitSets j k) : ℝ) ≤ (L + 1 : ℝ) ^ k :=
    card_subset_powerset_le fun S hS => by
      dsimp only [exactHitSets] at hS
      have hm := mem_filter.1 hS
      exact mem_filter.2 ⟨Finset.powerset_mono.2 (Finset.range_mono hj.le) hm.1,
        hm.2.trans_le (Nat.sub_le k 1)⟩
  calc ∑ S ∈ exactHitSets j k, ∑ S' ∈ (exactHitSets j k).erase S, exactHitTerm P T X j S S'
      ≤ ∑ S ∈ exactHitSets j k, ∑ S' ∈ (exactHitSets j k).erase S, (w * δ) :=
        sum_le_sum fun S hS => sum_le_sum fun S' hS' => (le_abs_self _).trans (hterm_le S hS S' hS')
    _ ≤ ∑ _S ∈ exactHitSets j k, (#(exactHitSets j k) : ℝ) * (w * δ) := sum_le_sum fun _ _ => by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
    _ = (#(exactHitSets j k) : ℝ) ^ 2 * (w * δ) := by
        simp only [sum_const, nsmul_eq_mul, sq]
        ring
    _ ≤ ((L + 1 : ℝ) ^ k) ^ 2 * (w * δ) := by gcongr
    _ = w * (L + 1 : ℝ) ^ (2 * k) * δ := by
        rw [← pow_mul, mul_comm k 2]
        ring

private theorem exactHit_step_error_le {L w k j : ℕ} (hk : 1 ≤ k) (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hT : IsKWiseIndependent k T) (hX : IsSmallBias δ X) :
    |∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1)))
          (accVec P))| ≤
      Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) := by
  let u (t x : Fin L → Bool) : Fin w → ℝ := Matrix.vecMul (startVec P)
    (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k)
  let v (t x : Fin L → Bool) : Fin w → ℝ :=
    Matrix.mulVec (segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P)
  have hrewrite (t x : Fin L → Bool) :
      startVec P ⬝ᵥ Matrix.mulVec
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P) = u t x ⬝ᵥ v t x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have huv_sq (t x : Fin L → Bool) : (u t x ⬝ᵥ v t x) ^ 2 ≤ w * ∑ s : Fin w, u t x s ^ 2 := by
    have hvsq : ∑ s : Fin w, v t x s ^ 2 ≤ w := by
      refine (sum_le_sum fun s _ => ?_).trans_eq (by simp : ∑ _s : Fin w, (1 : ℝ) = w)
      have hv_le : -1 ≤ v t x s ∧ v t x s ≤ 1 := abs_le.1 (rowL1LeOne_mulVec_abs_le_one
        (rowL1LeOne_segProd _ (restrMat_rowL1LeOne P t x) (j + 1) (L - (j + 1)))
        (fun s' => by
          dsimp only [accVec]
          cases P.accept s' <;> norm_num) s)
      nlinarith
    calc (u t x ⬝ᵥ v t x) ^ 2
        ≤ (∑ s : Fin w, u t x s ^ 2) * (∑ s : Fin w, v t x s ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u t x) (v t x)
      _ ≤ (∑ s : Fin w, u t x s ^ 2) * w :=
          mul_le_mul_of_nonneg_left hvsq (sum_nonneg fun _ _ => sq_nonneg _)
      _ = w * ∑ s : Fin w, u t x s ^ 2 := by ring
  have husq : ∑ s : Fin w, ∑ t, (T t).toReal * ∑ x, (X x).toReal * u t x s ^ 2 ≤
      (2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ := by
    rw [exactHit_u_sq_expand hj P T X, show ∑ S ∈ exactHitSets j k, ∑ S' ∈ exactHitSets j k,
        exactHitTerm P T X j S S' = (∑ S ∈ exactHitSets j k, exactHitTerm P T X j S S) +
        ∑ S ∈ exactHitSets j k, ∑ S' ∈ (exactHitSets j k).erase S, exactHitTerm P T X j S S' by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun S hS => (add_sum_erase _ (exactHitTerm P T X j S) hS).symm]
    exact add_le_add (exactHit_diag_le hk hj P hT) (exactHit_offDiag_le hj P hδ hX)
  refine Real.le_sqrt_of_sq_le ?_
  simp_rw [hrewrite]
  calc |∑ t, (T t).toReal * ∑ x, (X x).toReal * (u t x ⬝ᵥ v t x)| ^ 2
      ≤ (∑ t, (T t).toReal * ∑ x, (X x).toReal * |u t x ⬝ᵥ v t x|) ^ 2 := by
        gcongr
        exact abs_sum_prod_pmf_le T X fun _ _ => le_rfl
    _ ≤ ∑ t, (T t).toReal * ∑ x, (X x).toReal * |u t x ⬝ᵥ v t x| ^ 2 :=
        expect_prod_pmf_sq_le T X fun t x => |u t x ⬝ᵥ v t x|
    _ ≤ ∑ t, (T t).toReal * ∑ x, (X x).toReal * (w * ∑ s : Fin w, u t x s ^ 2) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by simpa [sq_abs] using huv_sq t x) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = w * ∑ s : Fin w, ∑ t, (T t).toReal * ∑ x, (X x).toReal * u t x s ^ 2 := by sum_ring
    _ ≤ w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ) :=
        mul_le_mul_of_nonneg_left husq (by positivity)

/-- **Single-round Forbes–Kelley restriction error bound** for width-`w` read-once branching
programs under a `k`-wise independent coordinate mask `T` and a `δ`-biased shift `X`. -/
theorem roundError_le {L w k : ℕ} (hk : 1 ≤ k) (P : ReadOnceProgram L (Fin w) Bool)
    {T X : PMF (Fin L → Bool)} {δ : ℝ} (hδ : 0 ≤ δ) (hT : IsKWiseIndependent k T)
    (hX : IsSmallBias δ X) :
    |(∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i)))) -
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u))| ≤
      w * (L + 1 : ℝ) ^ k * δ +
        L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) := by
  let A (t x : Fin L → Bool) : ℝ := startVec P ⬝ᵥ Matrix.mulVec
    (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L - segProd (stepMat₀ P) 0 L)
    (accVec P)
  let B (j : ℕ) (t x : Fin L → Bool) : ℝ := startVec P ⬝ᵥ Matrix.mulVec
    (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
      segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P)
  have hdiff (t x : Fin L → Bool) :
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i))) -
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) = A t x + ∑ j ∈ Finset.range L, B j t x := by
    rw [expect_restr_eval_eq, expect_eval_eq_stepMat₀, ← dotProduct_sub, ← Matrix.sub_mulVec]
    have htr := truncProd_eq (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) hk L
    rw [show segProd (restrMat P t x) 0 L - segProd (stepMat₀ P) 0 L =
        (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
          segProd (stepMat₀ P) 0 L) + ∑ j ∈ Finset.range L,
          exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1)) by
        rw [show (fun i => stepMat₀ P i + restrShift t x i • stepMat₁ P i) = restrMat P t x from
          funext fun _ => rfl] at htr
        rw [htr]
        abel,
      Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  have hsplit : (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i)))) -
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
      (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal * A t x) +
      ∑ j ∈ Finset.range L, ∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * B j t x := by
    conv_lhs =>
      rw [show (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
        ∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
          (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) by
        simp only [Probability.PMF.sum_toReal_mul_const]]
    simp_rw [← sum_sub_distrib, ← mul_sub, ← sum_sub_distrib, ← mul_sub, hdiff]
    sum_ring [mul_add]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (lowPart_error_le hk P hδ hX) ?_)
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
    exactHit_step_error_le hk (mem_range.1 hj) P hδ hT hX)).trans_eq (by simp)

end Cslib.BranchingPrograms.ForbesKelleyPRG.Internal
