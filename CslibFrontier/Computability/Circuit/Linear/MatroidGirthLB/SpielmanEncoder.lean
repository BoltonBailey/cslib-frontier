/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ExpanderTwelveMaps
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit
import CslibFrontier.Tactic.LinarithCast

/-!
# Recursive Spielman Linear Encoder and Explicit Transpose Circuit

Proves Theorem 7.1 (`log_depth_linear_size_good_code_and_transpose`): for `m₀ = spielmanM0 = 544029`
and every `k : ℕ`, setting `m = 2^k * m₀`, there exists a systematic binary linear encoder
`E = [I_m; P] ∈ (ZMod 2)^{(2m) × m}` of relative minimum distance `≥ spielmanDelta0` such that:

* `E` is computed by a fan-in-2 XOR circuit of size `< 48 * m` and depth `≤ 10 * k`.
* `Eᵀ` is computed by a fan-in-2 XOR circuit of size `< 51 * m` and depth `≤ 10 * k + 1`.

The construction iterates the 12-map unique-neighbor expander from `ExpanderTwelveMaps`, factoring
both the encoder `E` and the adjoint `Pᵀ` into constant-depth stages assembled via wire-folding
composition (`XORCircuitToolkit`).

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.log_depth_linear_size_good_code_and_transpose`:
  Theorem 7.1, linear-size log-depth binary error-correcting encoder together with its explicit
  linear-size log-depth transpose circuit.

## References

* [M. Sipser and D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Block-Matrix and Block-Vector Algebra over `ZMod 2` -/

private def vpair {h c : ℕ} (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2)) :
    Matrix (Fin (2 * h)) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if hi : i.val < h then M₁ ⟨i.val, hi⟩ j else M₂ ⟨i.val - h, by omega⟩ j

private def hpair {r h : ℕ} (M₁ M₂ : Matrix (Fin r) (Fin h) (ZMod 2)) :
    Matrix (Fin r) (Fin (2 * h)) (ZMod 2) :=
  Matrix.of fun i j => if hj : j.val < h then M₁ i ⟨j.val, hj⟩ else M₂ i ⟨j.val - h, by omega⟩

private lemma hammingWeight_pos_of_ne_zero {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    1 ≤ hammingWeight v := by
  unfold hammingWeight
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (funext hno)
  rcases hex with ⟨i, hi⟩
  refine Finset.card_pos.mpr ⟨i, ?_⟩
  simp [hi]

private lemma fin_two_mul_univ_sum {h : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin (2 * h) → β) :
    ∑ i : Fin (2 * h), f i =
      (∑ i : Fin h, f ⟨i.val, by omega⟩) + (∑ i : Fin h, f ⟨h + i.val, by omega⟩) := by
  let e : Fin h ⊕ Fin h ≃ Fin (2 * h) := finSumFinEquiv.trans (finCongr (two_mul h).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => rfl) (Finset.sum_congr rfl fun _ _ => rfl)

private def vecPair {h : ℕ} (u v : Fin h → ZMod 2) : Fin (2 * h) → ZMod 2 :=
  fun i => if hi : i.val < h then u ⟨i.val, hi⟩ else v ⟨i.val - h, by omega⟩

private def vecPairL {h : ℕ} (w : Fin (2 * h) → ZMod 2) : Fin h → ZMod 2 :=
  fun i => w ⟨i.val, by omega⟩

private def vecPairR {h : ℕ} (w : Fin (2 * h) → ZMod 2) : Fin h → ZMod 2 :=
  fun i => w ⟨h + i.val, by omega⟩

private lemma vecPair_eta {h : ℕ} (w : Fin (2 * h) → ZMod 2) :
    vecPair (vecPairL w) (vecPairR w) = w := by
  ext i
  dsimp [vecPair, vecPairL, vecPairR]
  split_ifs with hi
  · rfl
  · exact congrArg w (Fin.ext (show h + (i.val - h) = i.val by omega))

private lemma vecPair_left {h : ℕ} (u v : Fin h → ZMod 2) (i : Fin h) :
    vecPair u v ⟨i.val, by omega⟩ = u i := by
  simp [vecPair, i.isLt]

private lemma vecPair_right {h : ℕ} (u v : Fin h → ZMod 2) (i : Fin h) :
    vecPair u v ⟨h + i.val, by omega⟩ = v i := by
  have hnot : ¬ (h + i.val < h) := by omega
  have hsub : h + i.val - h = i.val := by omega
  simp [vecPair, hnot, hsub]

private lemma hammingWeight_vecPair {h : ℕ} (u v : Fin h → ZMod 2) :
    hammingWeight (vecPair u v) = hammingWeight u + hammingWeight v := by
  simp only [hammingWeight_eq_card_filter, Finset.card_filter, fin_two_mul_univ_sum, vecPair_left,
    vecPair_right]

private lemma vpair_mulVec {h c : ℕ} (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2))
    (x : Fin c → ZMod 2) :
    (vpair M₁ M₂).mulVec x = vecPair (M₁.mulVec x) (M₂.mulVec x) := by
  ext i
  dsimp [vecPair, Matrix.mulVec, dotProduct, vpair]
  split_ifs <;> rfl

private lemma hammingWeight_vpair_mulVec {h c : ℕ}
    (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2)) (x : Fin c → ZMod 2) :
    hammingWeight ((vpair M₁ M₂).mulVec x) =
      hammingWeight (M₁.mulVec x) + hammingWeight (M₂.mulVec x) := by
  rw [vpair_mulVec, hammingWeight_vecPair]

private lemma dotProduct_vecPair {h : ℕ} (a b c d : Fin h → ZMod 2) :
    dotProduct (vecPair a b) (vecPair c d) = dotProduct a c + dotProduct b d := by
  simp only [dotProduct, fin_two_mul_univ_sum, vecPair_left, vecPair_right]

private lemma matrix_eq_of_mulVec {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : ∀ x : Fin n → ZMod 2, M₁.mulVec x = M₂.mulVec x) : M₁ = M₂ := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

private lemma matrix_eq_transpose_of_dotProduct {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (Q : Matrix (Fin n) (Fin m) (ZMod 2))
    (h : ∀ (u : Fin m → ZMod 2) (x : Fin n → ZMod 2),
      dotProduct u (P.mulVec x) = dotProduct (Q.mulVec u) x) :
    Q = P.transpose := by
  ext j i
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
  simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using h1.symm

private def vecAppend {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    Fin (a + b) → ZMod 2 :=
  fun i => if hi : i.val < a then u ⟨i.val, hi⟩ else v ⟨i.val - a, by omega⟩

private lemma vecAppend_left {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) (i : Fin a) :
    vecAppend u v ⟨i.val, by omega⟩ = u i := by
  simp [vecAppend, i.isLt]

private lemma vecAppend_right {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) (i : Fin b) :
    vecAppend u v ⟨a + i.val, by omega⟩ = v i := by
  have hnot : ¬ (a + i.val < a) := by omega
  have hsub : a + i.val - a = i.val := by omega
  simp [vecAppend, hnot, hsub]

private def vappend {a b c : ℕ} (M₁ : Matrix (Fin a) (Fin c) (ZMod 2))
    (M₂ : Matrix (Fin b) (Fin c) (ZMod 2)) : Matrix (Fin (a + b)) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if hi : i.val < a then M₁ ⟨i.val, hi⟩ j else M₂ ⟨i.val - a, by omega⟩ j

private lemma vappend_mulVec {a b c : ℕ} (M₁ : Matrix (Fin a) (Fin c) (ZMod 2))
    (M₂ : Matrix (Fin b) (Fin c) (ZMod 2)) (x : Fin c → ZMod 2) :
    (vappend M₁ M₂).mulVec x = vecAppend (M₁.mulVec x) (M₂.mulVec x) := by
  ext i
  dsimp [vecAppend, Matrix.mulVec, dotProduct, vappend]
  split_ifs <;> rfl

/-! ## Shared Block-Projection, Stacking, and Pair-Addition Circuit Helpers -/

private lemma computes_vpair {h c : ℕ} {C : XORCircuit c}
    {M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2)} (h₁ : C.Computes M₁) (h₂ : C.Computes M₂) :
    C.Computes (vpair M₁ M₂) := fun i => by
  by_cases hi : i.val < h
  · simpa only [show vpair M₁ M₂ i = M₁ ⟨i.val, hi⟩ from funext fun _ => by simp [vpair, hi]]
      using h₁ ⟨i.val, hi⟩
  · simpa only [show vpair M₁ M₂ i = M₂ ⟨i.val - h, by omega⟩ from
      funext fun _ => by simp [vpair, hi]] using h₂ ⟨i.val - h, by omega⟩

private lemma computes_vappend {a b c : ℕ} {C : XORCircuit c}
    {M₁ : Matrix (Fin a) (Fin c) (ZMod 2)} {M₂ : Matrix (Fin b) (Fin c) (ZMod 2)}
    (h₁ : C.Computes M₁) (h₂ : C.Computes M₂) :
    C.Computes (vappend M₁ M₂) := fun i => by
  by_cases hi : i.val < a
  · simpa only [show vappend M₁ M₂ i = M₁ ⟨i.val, hi⟩ from funext fun _ => by simp [vappend, hi]]
      using h₁ ⟨i.val, hi⟩
  · simpa only [show vappend M₁ M₂ i = M₂ ⟨i.val - a, by omega⟩ from
      funext fun _ => by simp [vappend, hi]] using h₂ ⟨i.val - a, by omega⟩

private def projSlice (a b c : ℕ) : Matrix (Fin b) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if j.val = a + i.val then 1 else 0

private lemma dotProduct_indicator_single {n : ℕ} (k : Fin n) (x : Fin n → ZMod 2) :
    dotProduct (fun j : Fin n => if j.val = k.val then (1 : ZMod 2) else 0) x = x k := by
  unfold dotProduct
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    simp [show j.val ≠ k.val from fun h => hne (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma projSlice_mulVec {a b c : ℕ} (hab : a + b ≤ c) (w : Fin c → ZMod 2) :
    (projSlice a b c).mulVec w = fun i : Fin b => w ⟨a + i.val, by omega⟩ := by
  ext i
  exact dotProduct_indicator_single ⟨a + i.val, by omega⟩ w

private lemma projSlice_zero_self (n : ℕ) :
    projSlice 0 n n = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext i j
  simp [projSlice, Matrix.one_apply, Fin.ext_iff, eq_comm]

private lemma projSlice_mulVec_append_left {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    (projSlice 0 a (a + b)).mulVec (vecAppend u v) = u := by
  rw [projSlice_mulVec (by omega)]
  exact funext fun i => by simpa only [Nat.zero_add] using vecAppend_left u v i

private lemma projSlice_mulVec_append {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    (projSlice a b (a + b)).mulVec (vecAppend u v) = v := by
  rw [projSlice_mulVec le_rfl]
  exact funext fun i => vecAppend_right u v i

private lemma projSlice_mulVec_pairL {h : ℕ} (u v : Fin h → ZMod 2) :
    (projSlice 0 h (2 * h)).mulVec (vecPair u v) = u := by
  rw [projSlice_mulVec (by omega)]
  exact funext fun i => by simpa only [Nat.zero_add] using vecPair_left u v i

private lemma projSlice_mulVec_pairR {h : ℕ} (u v : Fin h → ZMod 2) :
    (projSlice h h (2 * h)).mulVec (vecPair u v) = v := by
  rw [projSlice_mulVec (by omega)]
  exact funext fun i => vecPair_right u v i

private lemma projSlice_mulVec_append_pairL {a h : ℕ} (u : Fin a → ZMod 2)
    (v w : Fin h → ZMod 2) :
    (projSlice a h (a + 2 * h)).mulVec (vecAppend u (vecPair v w)) = v := by
  rw [projSlice_mulVec (by omega)]
  ext i
  exact (vecAppend_right u (vecPair v w) ⟨i.val, by omega⟩).trans (vecPair_left v w i)

private lemma projSlice_mulVec_append_pairR {a h : ℕ} (u : Fin a → ZMod 2)
    (v w : Fin h → ZMod 2) :
    (projSlice (a + h) h (a + 2 * h)).mulVec (vecAppend u (vecPair v w)) = w := by
  rw [projSlice_mulVec (by omega)]
  ext i
  have hfin : (⟨a + h + i.val, by omega⟩ : Fin (a + 2 * h)) =
      ⟨a + (⟨h + i.val, by omega⟩ : Fin (2 * h)).val, by omega⟩ :=
    Fin.ext (show a + h + i.val = a + (h + i.val) by omega)
  rw [hfin, vecAppend_right, vecPair_right]

private lemma computes_projSlice {a b c : ℕ} {C : XORCircuit c} (hab : a + b ≤ c) :
    C.Computes (projSlice a b c) := fun i =>
  Or.inr ⟨⟨a + i.val, by omega⟩, by
    rw [wireVec_input C ⟨a + i.val, by omega⟩ (show a + i.val < c by omega)]
    ext j
    simp [projSlice, Pi.single_apply, Fin.ext_iff]⟩

private lemma exists_compose_projSlice {q a b n : ℕ} (hab : a + b ≤ n)
    {F : Matrix (Fin q) (Fin b) (ZMod 2)} {CF : XORCircuit b} (hCF : CF.Computes F) :
    ∃ C : XORCircuit n,
      C.Computes (F * projSlice a b n) ∧ C.size ≤ CF.size ∧ C.depth ≤ CF.depth := by
  obtain ⟨C, hC_comp, hC_size, hC_dep⟩ :=
    exists_wireFoldingCompose (C₁ := emptyCircuit n) (computes_projSlice hab) hCF
  exact ⟨C, hC_comp, by simpa only [emptyCircuit, zero_add] using hC_size,
    by simpa only [emptyCircuit_depth, zero_add] using hC_dep⟩

private def applyRight {h : ℕ} (F : Matrix (Fin h) (Fin h) (ZMod 2)) :
    Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2) :=
  vpair (projSlice 0 h (2 * h)) (F * projSlice h h (2 * h))

private lemma applyRight_mulVec {h : ℕ} (F : Matrix (Fin h) (Fin h) (ZMod 2))
    (u v : Fin h → ZMod 2) :
    (applyRight F).mulVec (vecPair u v) = vecPair u (F.mulVec v) := by
  rw [applyRight, vpair_mulVec, ← Matrix.mulVec_mulVec, projSlice_mulVec_pairL,
    projSlice_mulVec_pairR]

private lemma exists_applyRight_circuit {h : ℕ}
    {F : Matrix (Fin h) (Fin h) (ZMod 2)} {CF : XORCircuit h} (hCF : CF.Computes F) :
    ∃ C : XORCircuit (2 * h),
      C.Computes (applyRight F) ∧ C.size ≤ CF.size ∧ C.depth ≤ CF.depth := by
  obtain ⟨C, hC_comp, hC_size, hC_dep⟩ :=
    exists_compose_projSlice (a := h) (n := 2 * h) (by omega) hCF
  exact ⟨C, computes_vpair (computes_projSlice (by omega)) hC_comp, hC_size, hC_dep⟩

private lemma exists_addPair_circuit (h : ℕ) :
    ∃ C : XORCircuit (2 * h),
      C.Computes (hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2))
        (1 : Matrix (Fin h) (Fin h) (ZMod 2))) ∧
      C.size ≤ h ∧ C.depth ≤ 1 := by
  let M := hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) (1 : Matrix (Fin h) (Fin h) (ZMod 2))
  have hrow : ∀ i : Fin h, hammingWeight (M i) ≤ 2 := by
    intro i
    refine le_trans (hammingWeight_of_supported {⟨i.val, by omega⟩, ⟨h + i.val, by omega⟩}
      (M i) fun j hj => ?_) Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
    simp only [M, hpair, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hjlt heq1 heq2
    · exact absurd (congrArg Fin.val heq1).symm hj.1
    · rfl
    · have hval := congrArg Fin.val heq2
      dsimp at hval
      exact absurd (by omega) hj.2
    · rfl
  obtain ⟨C, hcomp, hsize, hdep⟩ := exists_ofSparseMatrix M 1 (fun i => by simpa using hrow i)
  refine ⟨C, hcomp, ?_, hdep⟩
  calc C.size ≤ ∑ i : Fin h, (hammingWeight (M i) - 1) := hsize
    _ ≤ ∑ _i : Fin h, 1 := Finset.sum_le_sum fun i _ => by
          have := hrow i
          omega
    _ = h := by simp

private lemma addPair_mulVec {h : ℕ} (a b : Fin h → ZMod 2) :
    (hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2))
      (1 : Matrix (Fin h) (Fin h) (ZMod 2))).mulVec (vecPair a b) = a + b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, fin_two_mul_univ_sum, hpair, Matrix.of_apply,
    vecPair_left, vecPair_right, Pi.add_apply, Fin.isLt, ↓reduceDIte,
    show ∀ j : Fin h, ¬ (h + j.val < h) from fun _ => by omega,
    show ∀ j : Fin h, (⟨h + j.val - h, by omega⟩ : Fin h) = j from
      fun j => Fin.ext (show h + j.val - h = j.val by omega),
    Matrix.one_apply]
  simp

private lemma exists_transpose_expander_circuit {h : ℕ}
    (M : Matrix (Fin h) (Fin (2 * h)) (ZMod 2))
    (hcol : ∀ v : Fin (2 * h), hammingWeight (M.transpose v) ≤ 12) :
    ∃ C : XORCircuit h, C.Computes M.transpose ∧ C.size ≤ 12 * (2 * h) ∧ C.depth ≤ 4 := by
  have hnnz : matrixNNZ M.transpose ≤ 12 * (2 * h) := by
    rw [← sum_row_hammingWeight_eq_matrixNNZ M.transpose]
    simpa only [smul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm] using
      Finset.sum_le_card_nsmul Finset.univ (fun v => hammingWeight (M.transpose v)) 12
        fun v _ => hcol v
  obtain ⟨C, hcomp, hsize, hdep⟩ :=
    exists_ofSparseMatrix_nnz M.transpose 4 fun v => le_trans (hcol v) (by decide)
  exact ⟨C, hcomp, le_trans hsize hnnz, hdep⟩

private structure ExpanderMatrix (h : ℕ) where
  mat : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)
  row_wt : ∀ r : Fin h, hammingWeight (mat r) ≤ 24
  col_wt : ∀ v : Fin (2 * h), hammingWeight (mat.transpose v) ≤ 12
  nnz : matrixNNZ mat ≤ 12 * (2 * h)
  wt_le : ∀ x : Fin (2 * h) → ZMod 2, hammingWeight (mat.mulVec x) ≤ 12 * hammingWeight x
  exp : ∀ x : Fin (2 * h) → ZMod 2,
    1 ≤ hammingWeight x → (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
    6 * hammingWeight x < hammingWeight (mat.mulVec x)

private lemma exists_expander (h : ℕ) (hh : 1 ≤ h) : Nonempty (ExpanderMatrix h) := by
  obtain ⟨A, hrow, hcol, hrest⟩ := exists_expander_matrix h hh
  obtain ⟨hnnz, hwt, hexp⟩ := hrest
  exact ⟨⟨A, hrow, hcol, hnnz, hwt, hexp⟩⟩

/-! ## Recursive Spielman Construction and Headline Theorem 7.1 -/

private noncomputable def pow2m0 : ℕ → ℕ
  | 0 => spielmanM0
  | k + 1 => 2 * pow2m0 k

private lemma pow2m0_eq (k : ℕ) : pow2m0 k = 2 ^ k * spielmanM0 := by
  induction k with
  | zero => simp [pow2m0]
  | succ k ih =>
    simp only [pow2m0, ih, pow_succ]
    ring

private lemma pow2m0_pos (k : ℕ) : 1 ≤ pow2m0 k := by
  rw [pow2m0_eq, spielmanM0_eq]
  exact le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_right _ (by omega))

private structure RecursiveSpielman (k : ℕ) where
  P : Matrix (Fin (pow2m0 k)) (Fin (pow2m0 k)) (ZMod 2)
  dist : ∀ x : Fin (pow2m0 k) → ZMod 2, x ≠ 0 →
    spielmanDelta0 * (pow2m0 k : ℝ) ≤
      (hammingWeight
        ((vpair (1 : Matrix (Fin (pow2m0 k)) (Fin (pow2m0 k)) (ZMod 2)) P).mulVec x) : ℝ)
  enc : XORCircuit (pow2m0 k)
  enc_computes : enc.Computes (vpair (1 : Matrix (Fin (pow2m0 k)) (Fin (pow2m0 k)) (ZMod 2)) P)
  enc_size : enc.size < 48 * pow2m0 k
  enc_depth : enc.depth ≤ 10 * k
  tr : XORCircuit (pow2m0 k)
  tr_computes : tr.Computes P.transpose
  tr_size : tr.size < 50 * pow2m0 k
  tr_depth : tr.depth ≤ 10 * k

private lemma exists_recursive_spielman_code (k : ℕ) : Nonempty (RecursiveSpielman k) := by
  induction k with
  | zero =>
    have hm_pos : 1 ≤ pow2m0 0 := pow2m0_pos 0
    refine ⟨⟨0, ?_, emptyCircuit (pow2m0 0), ?_,
      by simpa [emptyCircuit] using Nat.mul_pos (by decide : 0 < 48) hm_pos,
      by rw [emptyCircuit_depth], emptyCircuit (pow2m0 0), fun _ => Or.inl rfl,
      by simpa [emptyCircuit] using Nat.mul_pos (by decide : 0 < 50) hm_pos,
      by rw [emptyCircuit_depth]⟩⟩
    · intro x hx
      have hwt : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
      rw [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        show hammingWeight (0 : Fin (pow2m0 0) → ZMod 2) = 0 by simp [hammingWeight], add_zero]
      have hle1 : spielmanDelta0 * (pow2m0 0 : ℝ) ≤ 1 := spielmanDelta0_mul_m0_le_one
      cast_linarith
    · exact computes_vpair (projSlice_zero_self _ ▸ computes_projSlice (by omega))
        fun _ => Or.inl rfl
  | succ k ih =>
    set h := pow2m0 k
    have hh : 1 ≤ h := pow2m0_pos k
    obtain ⟨rk⟩ := ih
    obtain ⟨A⟩ := exists_expander h hh
    obtain ⟨B⟩ := exists_expander h hh
    let P : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2) :=
      vpair (rk.P * A.mat) (B.mat * vpair A.mat (rk.P * A.mat))
    let E := vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) P
    have hdist : ∀ x : Fin (2 * h) → ZMod 2, x ≠ 0 →
        spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ) := by
      intro x hx
      let z := A.mat.mulVec x
      let p := rk.P.mulVec z
      let zp := (vpair A.mat (rk.P * A.mat)).mulVec x
      have hzp_wt : hammingWeight zp = hammingWeight z + hammingWeight p := by
        simp only [zp, p, z, hammingWeight_vpair_mulVec, ← Matrix.mulVec_mulVec]
      have hE_wt : hammingWeight (E.mulVec x) =
          hammingWeight x + (hammingWeight p + hammingWeight (B.mat.mulVec zp)) := by
        simp only [E, P, zp, p, z, hammingWeight_vpair_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [hE_wt]
      by_cases hx_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight x : ℝ)
      · cast_linarith
      push Not at hx_big
      have hx1 : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
      have hαm_pos : 0 < spielmanAlpha * ((2 * h : ℕ) : ℝ) :=
        mul_pos spielmanAlpha_pos (Nat.cast_pos.mpr (by omega))
      have hxα : (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
        unfold spielmanDelta0 at hx_big
        linarith
      have hz_gt : 6 * hammingWeight x < hammingWeight z := A.exp x hx1 hxα
      have hz_ne : z ≠ 0 := fun hz0 => by
        have : hammingWeight z = 0 := by simp [hz0, hammingWeight]
        omega
      have hzp_dist :
          spielmanDelta0 * (h : ℝ) ≤ (hammingWeight z : ℝ) + (hammingWeight p : ℝ) := by
        have hdk := rk.dist z hz_ne
        rwa [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Nat.cast_add] at hdk
      by_cases hp_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight p : ℝ)
      · cast_linarith
      push Not at hp_big
      have hzpα : (hammingWeight zp : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
        have := A.wt_le x
        unfold spielmanDelta0 at hx_big hp_big
        cast_linarith
      have hq_gt : 6 * hammingWeight zp < hammingWeight (B.mat.mulVec zp) :=
        B.exp zp (by omega) hzpα
      have hpos := mul_pos spielmanDelta0_pos (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < h))
      cast_linarith
    -- Circuit for `E = vpair 1 P` (size `< 48 * (2 * h)`, depth `≤ 10 * (k + 1)`)
    obtain ⟨CA, hCA_comp, hCA_size, hCA_dep⟩ :=
      exists_ofSparseMatrix_nnz A.mat 5 fun r => le_trans (A.row_wt r) (by decide)
    let M₁ := vappend (projSlice 0 (2 * h) (2 * h)) A.mat
    have hCA_M1 : CA.Computes M₁ := computes_vappend (computes_projSlice (by omega)) hCA_comp
    have hCk_Pk : rk.enc.Computes rk.P := computes_of_rows_in rk.enc_computes fun i =>
      Or.inr <| Or.inr ⟨⟨h + i.val, by omega⟩, funext fun j => by
        simp [vpair, show ¬ (h + i.val < pow2m0 k) by omega,
          show h + i.val - pow2m0 k = i.val by omega]⟩
    let M₂ := vappend (projSlice 0 (2 * h) (2 * h + h))
      (vpair (projSlice (2 * h) h (2 * h + h)) (rk.P * projSlice (2 * h) h (2 * h + h)))
    obtain ⟨C2, hC2_comp, hC2_size, hC2_dep⟩ := exists_compose_projSlice le_rfl hCk_Pk
    have hC2_M2 : C2.Computes M₂ := computes_vappend (computes_projSlice (by omega))
      (computes_vpair (computes_projSlice le_rfl) hC2_comp)
    obtain ⟨CB, hCB_comp, hCB_size, hCB_dep⟩ :=
      exists_ofSparseMatrix_nnz B.mat 5 fun r => le_trans (B.row_wt r) (by decide)
    let M₃ := vpair (projSlice 0 (2 * h) (2 * h + 2 * h))
      (vpair (projSlice (2 * h + h) h (2 * h + 2 * h))
        (B.mat * projSlice (2 * h) (2 * h) (2 * h + 2 * h)))
    obtain ⟨C3, hC3_comp, hC3_size, hC3_dep⟩ := exists_compose_projSlice le_rfl hCB_comp
    have hC3_M3 : C3.Computes M₃ := computes_vpair (computes_projSlice (by omega))
      (computes_vpair (computes_projSlice (by omega)) hC3_comp)
    have hprod_eq : M₃ * (M₂ * M₁) = E := matrix_eq_of_mulVec _ _ fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [M₁, M₂, M₃, E, P, vappend_mulVec, vpair_mulVec, projSlice_zero_self,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, projSlice_mulVec_append_left,
        projSlice_mulVec_append, projSlice_mulVec_append_pairR]
    obtain ⟨CE12, hCE12_comp, hCE12_size, hCE12_dep⟩ := exists_wireFoldingCompose hCA_M1 hC2_M2
    obtain ⟨CE, hCE_comp, hCE_size, hCE_dep⟩ := exists_wireFoldingCompose hCE12_comp hC3_M3
    rw [hprod_eq] at hCE_comp
    -- Circuit for `Pᵀ` (size `< 50 * (2 * h)`, depth `≤ 10 * (k + 1)`)
    obtain ⟨CBT, hCBT_comp, hCBT_size, hCBT_dep⟩ :=
      exists_transpose_expander_circuit B.mat B.col_wt
    let T₁ := vappend (projSlice 0 h (2 * h)) (B.mat.transpose * projSlice h h (2 * h))
    obtain ⟨CT1, hCT1_comp, hCT1_size, hCT1_dep⟩ :=
      exists_compose_projSlice (a := h) (n := 2 * h) (by omega) hCBT_comp
    have hCT1_T1 : CT1.Computes T₁ := computes_vappend (computes_projSlice (by omega)) hCT1_comp
    let T₄ := hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) (1 : Matrix (Fin h) (Fin h) (ZMod 2))
    obtain ⟨CT4, hCT4_comp, hCT4_size, hCT4_dep⟩ := exists_addPair_circuit h
    let T₂ := vpair (projSlice h h (h + 2 * h))
      (T₄ * vpair (projSlice 0 h (h + 2 * h)) (projSlice (h + h) h (h + 2 * h)))
    have hT2_in : (emptyCircuit (h + 2 * h)).Computes
        (vpair (projSlice 0 h (h + 2 * h)) (projSlice (h + h) h (h + 2 * h))) :=
      computes_vpair (computes_projSlice (by omega)) (computes_projSlice (by omega))
    obtain ⟨CT2, hCT2_bot, hCT2_size, hCT2_dep⟩ := exists_wireFoldingCompose hT2_in hCT4_comp
    have hCT2_T2 : CT2.Computes T₂ := computes_vpair (computes_projSlice (by omega)) hCT2_bot
    obtain ⟨CT3, hCT3_T3, hCT3_size, hCT3_dep⟩ := exists_applyRight_circuit rk.tr_computes
    obtain ⟨CT5, hCT5_comp, hCT5_size, hCT5_dep⟩ :=
      exists_transpose_expander_circuit A.mat A.col_wt
    have hT_eq : A.mat.transpose * (T₄ * (applyRight rk.P.transpose * (T₂ * T₁))) = P.transpose :=
      matrix_eq_transpose_of_dotProduct P _ fun u x => by
        let up := vecPairL u
        let uq := vecPairR u
        have hu : u = vecPair up uq := (vecPair_eta u).symm
        let wz := vecPairL (B.mat.transpose.mulVec uq)
        let wp := vecPairR (B.mat.transpose.mulVec uq)
        have hBw : B.mat.transpose.mulVec uq = vecPair wz wp := (vecPair_eta _).symm
        have hQ : (A.mat.transpose * (T₄ * (applyRight rk.P.transpose * (T₂ * T₁)))).mulVec u =
            A.mat.transpose.mulVec (wz + rk.P.transpose.mulVec (up + wp)) := by
          rw [hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
          simp only [T₁, T₂, T₄, vappend_mulVec, vpair_mulVec, ← Matrix.mulVec_mulVec,
            projSlice_mulVec_pairL, projSlice_mulVec_pairR, hBw, projSlice_mulVec_append_left,
            projSlice_mulVec_append_pairL, projSlice_mulVec_append_pairR, addPair_mulVec,
            applyRight_mulVec]
        rw [hQ, hu]
        let z := A.mat.mulVec x
        have hPx : P.mulVec x =
            vecPair (rk.P.mulVec z) (B.mat.mulVec (vecPair z (rk.P.mulVec z))) := by
          simp only [P, z, vpair_mulVec, ← Matrix.mulVec_mulVec]
        rw [hPx, dotProduct_vecPair, Matrix.dotProduct_mulVec uq B.mat,
          ← Matrix.mulVec_transpose, hBw, dotProduct_vecPair, Matrix.mulVec_transpose A.mat,
          ← Matrix.dotProduct_mulVec, add_dotProduct, Matrix.mulVec_transpose rk.P,
          ← Matrix.dotProduct_mulVec, add_dotProduct]
        ring
    obtain ⟨C12, h12c, h12s, h12d⟩ := exists_wireFoldingCompose hCT1_T1 hCT2_T2
    obtain ⟨C123, h123c, h123s, h123d⟩ := exists_wireFoldingCompose h12c hCT3_T3
    obtain ⟨C1234, h1234c, h1234s, h1234d⟩ := exists_wireFoldingCompose h123c hCT4_comp
    obtain ⟨C12345, h12345c, h12345s, h12345d⟩ := exists_wireFoldingCompose h1234c hCT5_comp
    rw [hT_eq] at h12345c
    have hAnnz := A.nnz
    have hBnnz := B.nnz
    have hEncS := rk.enc_size
    have hEncD := rk.enc_depth
    have hTrS := rk.tr_size
    have hTrD := rk.tr_depth
    have hE0S : (emptyCircuit (h + 2 * h)).size = 0 := rfl
    have hE0D : (emptyCircuit (h + 2 * h)).depth = 0 := emptyCircuit_depth _
    exact ⟨⟨P, hdist, CE, hCE_comp,
      show CE.size < 48 * (2 * h) by omega,
      show CE.depth ≤ 10 * (k + 1) by omega,
      C12345, h12345c,
      show C12345.size < 50 * (2 * h) by omega,
      show C12345.depth ≤ 10 * (k + 1) by omega⟩⟩

/-- **Theorem 7.1 (Log-Depth Linear-Size Good Binary Code and Explicit Recursive Transpose):**
With `m₀ = spielmanM0 = 544029` and `δ₀ = spielmanDelta0`, for every `k : ℕ` and `m = 2^k * m₀`,
there exists a linear encoder `E ∈ F_2^{(2m) × m}` of minimum distance `≥ δ₀ m` such that `E` has
a fan-in-2 XOR circuit of size `< 48 m` and depth `≤ 10 k`, and `Eᵀ` has a fan-in-2 XOR circuit of
size `< 51 m` and depth `≤ 10 k + 1`. -/
theorem log_depth_linear_size_good_code_and_transpose (k : ℕ) :
    let m := 2 ^ k * spielmanM0
    spielmanM0 = 544029 ∧
      ∃ E : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
        (∀ x : Fin m → ZMod 2, x ≠ 0 →
          spielmanDelta0 * (m : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ)) ∧
        (∃ C : XORCircuit m, C.Computes E ∧ C.size < 48 * m ∧ C.depth ≤ 10 * k) ∧
        (∃ CT : XORCircuit (2 * m),
          CT.Computes E.transpose ∧ CT.size < 51 * m ∧ CT.depth ≤ 10 * k + 1) := by
  dsimp only
  rw [← pow2m0_eq k]
  refine ⟨spielmanM0_eq, ?_⟩
  let m := pow2m0 k
  obtain ⟨r⟩ := exists_recursive_spielman_code k
  let E := vpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) r.P
  refine ⟨E, r.dist, ⟨r.enc, r.enc_computes, r.enc_size, r.enc_depth⟩, ?_⟩
  obtain ⟨CU1, hCU1_U1, hCU1_size, hCU1_dep⟩ := exists_applyRight_circuit r.tr_computes
  let U₂ := hpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (1 : Matrix (Fin m) (Fin m) (ZMod 2))
  obtain ⟨CU2, hCU2_comp, hCU2_size, hCU2_dep⟩ := exists_addPair_circuit m
  have hU_eq : U₂ * applyRight r.P.transpose = E.transpose := by
    refine matrix_eq_transpose_of_dotProduct E _ fun u x => ?_
    have hu : u = vecPair (vecPairL u) (vecPairR u) := (vecPair_eta u).symm
    rw [hu, ← Matrix.mulVec_mulVec, applyRight_mulVec, addPair_mulVec]
    dsimp only [E]
    rw [vpair_mulVec, Matrix.one_mulVec, dotProduct_vecPair, add_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  obtain ⟨CT, hCT_comp, hCT_size, hCT_dep⟩ := exists_wireFoldingCompose hCU1_U1 hCU2_comp
  rw [hU_eq] at hCT_comp
  have hTrS := r.tr_size
  have hTrD := r.tr_depth
  exact ⟨CT, hCT_comp, by omega, by omega⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
