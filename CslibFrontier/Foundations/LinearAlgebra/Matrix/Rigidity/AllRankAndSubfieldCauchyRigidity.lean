/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode
import CslibFrontier.Foundations.NumberTheory.FiniteField.QuadraticChar
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# All-rank totally regular, Galois-subfield Cauchy, and cross-characteristic Paley rigidity

This module proves four families of unconditional matrix rigidity lower bounds ([Valiant1977];
[Lokam2009], Definition 2.1):

1. **All-rank, all-field rigidity of totally regular matrices**
   (`Cslib.ForMathlib.Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity`): partitioning `n` columns
   into `n / (r + 1)` disjoint blocks of size `r + 1` shows that every `m × n` totally regular
   matrix over any field requires at least `(m - r) * (n / (r + 1))` entry changes to reduce its
   rank to at most `r` for every `r : ℕ` (with `n / (r + 1) = ⌈(n - r) / (r + 1)⌉` when `r < n`,
   and `0` when `min m n ≤ r`; cf. [Valiant1977]).
2. **Unconditional Kővári–Sós–Turán and `K_{2, 2}`-free rank-`1` rigidity bounds**
   (`Cslib.ForMathlib.Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran`,
   `Cslib.ForMathlib.Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le`): applying
   `Cslib.kovari_sos_turan` ([Bollobas1998], §IV.2, Theorem 10; [Lokam2009], Lemma 2.3) to the
   uncorrupted entries of a rank-`≤ r` approximation gives
   `((m * n - A.rigidity r - r * m) : ℝ) ^ (r + 1) ≤ r * m ^ r * (n - r) ^ (r + 1)` without rank
   upper-cutoff hypotheses, while double-counting ordered off-diagonal pairs of uncorrupted rows per
   column yields the sharp `K_{2, 2}`-free quadratic upper bound on `2 * (m * n - A.rigidity 1)`.
3. **Zero-rank-loss Galois subfield row expansion and fixed-`ZMod p` square Cauchy matrices**
   (`Cslib.ForMathlib.Matrix.galoisRowExpand`,
   `Cslib.ForMathlib.Matrix.rigidity_le_galoisRowExpand`,
   `Cslib.ForMathlib.Matrix.galoisCauchySquare`,
   `Cslib.ForMathlib.Matrix.mul_rigidity_cauchy_le_galoisCauchySquare`,
   `Cslib.ForMathlib.Matrix.galoisCauchySquare_rigidity_lb`): expanding each `E`-entry into `e` rows
   over `F` along a basis `b : Module.Basis (Fin e) F E` preserves or increases rigidity at every
   target rank `r`, and tiling `e` horizontal copies of an `M × M` Cauchy matrix
   (`Cslib.ForMathlib.Matrix.galoisCauchySquare b x y`) multiplies its rigidity by at least `e` via
   `Cslib.ForMathlib.Matrix.sum_submatrix_rigidity_le`. Instantiating over `GaloisField p e`
   (`M = p ^ e / 2`, `N = e * M`) establishes existence of `N × N` matrices over fixed `ZMod p`
   (including `ZMod 2`) satisfying both `e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r` and the
   scaled Friedman–Shokrollahi–Spielman–Stemann bound
   `(N ^ 2 / (4 * e * (r + 1))) * (log (M / r) / log 2) ≤ C.rigidity r` ([Friedman1993];
   [ShokrollahiSpielmanStemann1997]; [Lokam2009], Theorem 2.5; note `(log₂ (M / r)) / e < log₂ p`,
   so the `1 / e` factor cancels the extension degree `e` in `log₂ M` and gives `Θ_p(N ^ 2 / r)`).
4. **Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity**
   (`Cslib.ForMathlib.Matrix.paley_frobSq_and_bounded_rigidity`): for every finite field `F` of odd
   cardinality `q` and every `RCLike` scalar field `K` (`ℝ` or `ℂ`), projecting `P - L` onto the
   orthogonal complement of the row space of `L` and the all-ones vector and using
   `2 P u = Q u - u` on `(1)ᗮ` for the `quadraticChar F` Jacobsthal matrix `Q`
   (`‖Q u‖₂² = q ‖u‖₂²`) gives `((√q - 1) ^ 2 / 4) * (q - r - 1) ≤ ‖P - L‖_F ^ 2` and
   `(√q - 1) ^ 2 * (q - r - 1) ≤ 4 * (θ + 1) ^ 2 * diffCount P L` whenever `∀ x y, ‖L x y‖ ≤ θ`.

## Main definitions

* `Cslib.ForMathlib.Matrix.galoisRowExpand`: expands `A : Matrix α β E` into a `(Fin e × α) × β`
  matrix over a subfield `F` via coordinates in `b : Module.Basis (Fin e) F E`.
* `Cslib.ForMathlib.Matrix.galoisCauchySquare`: `(e * M) × (e * M)` matrix over `F` tiling `e`
  horizontal copies of `galoisRowExpand b (cauchy x y)` for a caller-supplied basis `b` and nodes
  `x, y : Fin M → E`.

## Main results

* `Cslib.ForMathlib.Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity`:
  `(m - r) * (n / (r + 1)) ≤ A.rigidity r` for every `r : ℕ`.
* `Cslib.ForMathlib.Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran`: unconditional
  Kővári–Sós–Turán power bound on `m * n - A.rigidity r - r * m`.
* `Cslib.ForMathlib.Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le`: `K_{2, 2}`-free quadratic
  upper bound on `2 * (m * n - A.rigidity 1)`.
* `Cslib.ForMathlib.Matrix.rigidity_le_galoisRowExpand`:
  `A.rigidity r ≤ (galoisRowExpand b A).rigidity r`.
* `Cslib.ForMathlib.Matrix.mul_rigidity_cauchy_le_galoisCauchySquare`:
  `e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r`.
* `Cslib.ForMathlib.Matrix.galoisCauchySquare_rigidity_lb`: existence of `N × N` matrices over
  fixed `ZMod p` with `N = e * (p ^ e / 2)` achieving `(M - r) * (M / (r + 1)) * e` and
  `Θ_p(N ^ 2 / r)` rigidity bounds (`(log₂ (M / r)) / e < log₂ p`).
* `Cslib.ForMathlib.Matrix.paley_frobSq_and_bounded_rigidity`: Frobenius-norm and `θ`-bounded-entry
  rigidity of the `{0, 1}` Paley quadratic-residue matrix over any `RCLike` field `K`.

## References

* [B. Bollobás, *Modern Graph Theory*][Bollobas1998], §IV.2, Theorem 10
* [J. Friedman, *A note on matrix rigidity*][Friedman1993]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Definition 2.1,
  Lemma 2.3, and Theorem 2.5
* [M. A. Shokrollahi, D. A. Spielman, V. Stemann,
  *A remark on matrix rigidity*][ShokrollahiSpielmanStemann1997]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

open Matrix
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

/-! ### 1. All-rank and Kővári–Sós–Turán / `K_{2, 2}`-free rigidity of totally regular matrices -/

/-- No `(r + 1) × (r + 1)` submatrix of a totally regular matrix `A` can agree entrywise with a
matrix `B` of rank at most `r`. -/
private theorem not_forall_eq_of_isTotallyRegular {α β K : Type*} [Finite β]
    [Field K] {A B : Matrix α β K} (hA : A.IsTotallyRegular) {r : ℕ} (hB : B.rank ≤ r)
    {I : Finset α} {J : Finset β} (hI : I.card = r + 1) (hJ : J.card = r + 1)
    (hagree : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j) : False := by
  have := Fintype.ofFinite β
  let f : Fin (r + 1) → α := Subtype.val ∘ (I.equivFinOfCardEq hI).symm
  let g : Fin (r + 1) → β := Subtype.val ∘ (J.equivFinOfCardEq hJ).symm
  have hsub : A.submatrix f g = B.submatrix f g := Matrix.ext fun a b =>
    hagree _ ((I.equivFinOfCardEq hI).symm a).property _
      ((J.equivFinOfCardEq hJ).symm b).property
  have hdet : (B.submatrix f g).det ≠ 0 :=
    hsub ▸ hA (r + 1) f g (Subtype.val_injective.comp (Equiv.injective _))
      (Subtype.val_injective.comp (Equiv.injective _))
  have hrank : (B.submatrix f g).rank = r + 1 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)),
      Fintype.card_fin]
  have := (rank_submatrix_le_of_finite_width B f g).trans hB
  omega

/-- **All-rank, all-field totally regular rigidity** (cf. [Valiant1977]): every `m × n` totally
regular matrix `A` over any field `K` satisfies `(m - r) * (n / (r + 1)) ≤ A.rigidity r` for every
`r : ℕ` (with `n / (r + 1) = ⌈(n - r) / (r + 1)⌉` when `r < n`, and `0` when `min m n ≤ r`; tight at
`r = 0` and at `m = n, r = n - 1`). -/
theorem IsTotallyRegular.mul_ceil_div_le_rigidity {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) (r : ℕ) :
    (m - r) * (n / (r + 1)) ≤ A.rigidity r := by
  classical
  have hk : n / (r + 1) * (r + 1) ≤ n := Nat.div_mul_le_self n (r + 1)
  let col (t : Fin (n / (r + 1))) (j : Fin (r + 1)) : Fin n :=
    (finProdFinEquiv (t, j)).castLE hk
  have hcol_inj (t : Fin (n / (r + 1))) : Function.Injective (col t) := fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective hk h))).2
  have hblk (t : Fin (n / (r + 1))) : m - r ≤ (A.submatrix id (col t)).rigidity r := by
    rw [le_rigidity_iff]
    intro B hB
    let clean : Finset (Fin m) := Finset.univ.filter fun i => ∀ j, A i (col t j) = B i j
    have hclean : clean.card ≤ r := by
      by_contra hlt
      obtain ⟨I, hI_sub, hI_card⟩ :=
        Finset.exists_subset_card_eq (s := clean) (n := r + 1) (by omega)
      have hAt : (A.submatrix id (col t)).IsTotallyRegular := fun k f g hf hg =>
        hA k f (col t ∘ g) hf ((hcol_inj t).comp hg)
      exact not_forall_eq_of_isTotallyRegular hAt hB hI_card (Finset.card_fin (r + 1))
        fun i hi j _ => (Finset.mem_filter.mp (hI_sub hi)).2 j
    have hdirty : cleanᶜ ⊆ (Finset.univ.filter fun p : Fin m × Fin (r + 1) =>
        A.submatrix id (col t) p.1 p.2 ≠ B p.1 p.2).image Prod.fst := fun i hi => by
      obtain ⟨j, hj⟩ : ∃ j, A i (col t j) ≠ B i j := by
        simpa [clean] using Finset.mem_compl.mp hi
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    rw [diffCount_eq_card_filter]
    have := (Finset.card_le_card hdirty).trans Finset.card_image_le
    rw [Finset.card_compl, Fintype.card_fin] at this
    omega
  calc (m - r) * (n / (r + 1))
      = ∑ _t : Fin (n / (r + 1)), (m - r) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ t, (A.submatrix id (col t)).rigidity r := Finset.sum_le_sum fun t _ => hblk t
    _ ≤ A.rigidity r := sum_submatrix_rigidity_le A (fun _ => id) col
        (fun t _ _ hp => Prod.ext (Prod.mk.inj hp).1 (hcol_inj t (Prod.mk.inj hp).2))
        (fun _ _ hne _ _ hp => hne (Prod.mk.inj (finProdFinEquiv.injective
          (Fin.castLE_injective hk (Prod.mk.inj hp).2))).1) r

/-- The uncorrupted entries of a rigidity-attaining approximation number `m * n - A.rigidity r`. -/
private theorem card_agree_eq_sub_rigidity {K : Type*} [Field K] [DecidableEq K] {m n r : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} (hAB : diffCount A B = A.rigidity r) :
    (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 = B p.1 p.2).card =
      m * n - A.rigidity r := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m × Fin n)))
    fun p => A p.1 p.2 = B p.1 p.2
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  rw [← hAB, diffCount_eq_card_filter]
  simp only [ne_eq]
  omega

/-- **Unconditional Kővári–Sós–Turán rigidity bound** (after [Bollobas1998], §IV.2, Theorem 10;
[Lokam2009], Lemma 2.3): for every `r : ℕ` and every `m × n` totally regular matrix `A` over a
field `K`,
`((m * n - A.rigidity r - r * m : ℕ) : ℝ) ^ (r + 1) ≤ r * m ^ r * ((n - r : ℕ) : ℝ) ^ (r + 1)`. -/
theorem IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran {K : Type*} [Field K] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    ((m * n - A.rigidity r - r * m : ℕ) : ℝ) ^ (r + 1) ≤
      (r : ℝ) * (m : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (r + 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_mul, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_pow (Nat.succ_ne_zero r)]
    positivity
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  let U : Finset (Fin n × Fin m) :=
    (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 = B p.1 p.2).map
      (Equiv.prodComm _ _).toEmbedding
  have hU_card : U.card = m * n - A.rigidity r := by
    rw [Finset.card_map, card_agree_eq_sub_rigidity hAB]
  have hKST := Cslib.kovari_sos_turan U (s := r + 1) fun J I hJ hI hsub =>
    not_forall_eq_of_isTotallyRegular hA hB hI hJ fun i hi j hj => by
      have hmem : (j, i) ∈ U := hsub (Finset.mem_product.mpr ⟨hj, hi⟩)
      simpa [U] using hmem
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.add_sub_add_right, hU_card] at hKST
  have hnat : (m * n - A.rigidity r - r * m) ^ (r + 1) ≤ r * m ^ r * (n - r) ^ (r + 1) :=
    Nat.le_of_mul_le_mul_left (hKST.trans_eq (by ring)) hm
  exact_mod_cast hnat

/-- **`K_{2, 2}`-free rank-`1` rigidity bound**: for every `m × n` totally regular matrix `A` over
a field `K`,
`2 * ((m * n - A.rigidity 1 : ℕ) : ℝ) ≤ n + √(n ^ 2 + 4 * n * m * (m - 1))`. -/
theorem IsTotallyRegular.two_mul_sub_rigidity_one_le {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    2 * ((m * n - A.rigidity 1 : ℕ) : ℝ) ≤
      (n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A 1
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 = B p.1 p.2
  have hS_card : S.card = m * n - A.rigidity 1 := card_agree_eq_sub_rigidity hAB
  let col (j : Fin n) : Finset (Fin m) := Finset.univ.filter fun i => A i j = B i j
  have hsum_col : ∑ j : Fin n, (col j).card = S.card := by
    simp only [col, S, Finset.card_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hdouble : ∑ j : Fin n, (col j).card * ((col j).card - 1) ≤ m * (m - 1) := by
    have hoff (s : Finset (Fin m)) : s.offDiag.card = s.card * (s.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hrewrite : ∑ j : Fin n, (col j).offDiag.card =
        ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
          (Finset.univ.filter fun j : Fin n => p.1 ∈ col j ∧ p.2 ∈ col j).card := by
      have hpt (j : Fin n) : (col j).offDiag.card =
          ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
            if p.1 ∈ col j ∧ p.2 ∈ col j then 1 else 0 := by
        rw [← Finset.card_filter]
        exact congrArg Finset.card (Finset.ext fun p => by
          simp [Finset.mem_offDiag, and_left_comm, and_comm])
      simp_rw [hpt, Finset.card_filter]
      exact Finset.sum_comm
    calc ∑ j : Fin n, (col j).card * ((col j).card - 1)
        = ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
            (Finset.univ.filter fun j : Fin n => p.1 ∈ col j ∧ p.2 ∈ col j).card := by
          simp_rw [← hoff, hrewrite]
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m)).offDiag, 1 := Finset.sum_le_sum fun p hp => by
          by_contra hlt
          obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq
            (s := Finset.univ.filter fun j : Fin n => p.1 ∈ col j ∧ p.2 ∈ col j)
            (n := 2) (by omega)
          exact not_forall_eq_of_isTotallyRegular hA hB
            (Finset.card_pair (Finset.mem_offDiag.mp hp).2.2) hJ_card fun i hi j hj => by
              have hcol := (Finset.mem_filter.mp (hJ_sub hj)).2
              rcases Finset.mem_insert.mp hi with rfl | hi₂
              · exact (Finset.mem_filter.mp hcol.1).2
              · rw [Finset.mem_singleton.mp hi₂]
                exact (Finset.mem_filter.mp hcol.2).2
      _ = m * (m - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one, hoff, Finset.card_fin]
  have hsq_sum_nat : ∑ j : Fin n, (col j).card ^ 2 ≤ m * (m - 1) + S.card := by
    have hsplit (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
      cases d with
      | zero => rfl
      | succ d =>
        simp only [Nat.add_sub_cancel]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_col]
    gcongr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => ((col j).card : ℝ)) (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hsum_r : (∑ j : Fin n, ((col j).card : ℝ)) = (S.card : ℝ) := by exact_mod_cast hsum_col
  have hsq_r : (∑ j : Fin n, ((col j).card : ℝ) ^ 2) ≤
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) + (S.card : ℝ) := by exact_mod_cast hsq_sum_nat
  have hquad : (2 * (S.card : ℝ) - (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq_r (Nat.cast_nonneg n)]
  have hsqrt := Real.le_sqrt_of_sq_le hquad
  rw [← hS_card]
  linarith

/-! ### 2. Galois subfield row expansion and fixed-`ZMod p` square Cauchy matrices -/

/-- Expands each entry of `A : Matrix α β E` into `e` rows over `F` using its coordinates with
respect to a basis `b : Module.Basis (Fin e) F E`. -/
@[expose] noncomputable def galoisRowExpand {F E α β : Type*} [Field F] [Field E] [Algebra F E]
    {e : ℕ} (b : Module.Basis (Fin e) F E) (A : Matrix α β E) : Matrix (Fin e × α) β F :=
  Matrix.of fun ki j => b.repr (A ki.2 j) ki.1

/-- **Zero-rank-loss Galois subfield row expansion**: expanding `A : Matrix α β E` over `F` along
any basis `b : Module.Basis (Fin e) F E` satisfies
`A.rigidity r ≤ (galoisRowExpand b A).rigidity r` for every target rank `r`. -/
theorem rigidity_le_galoisRowExpand {F E α β : Type*} [Field F] [Field E] [Algebra F E]
    [Finite α] [Finite β] {e : ℕ} (b : Module.Basis (Fin e) F E)
    (A : Matrix α β E) (r : ℕ) :
    A.rigidity r ≤ (galoisRowExpand b A).rigidity r := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [le_rigidity_iff]
  intro B hB
  let B_E : Matrix α β E := Matrix.of fun i j => ∑ k : Fin e, B (k, i) j • b k
  obtain ⟨U, V, hB_fac⟩ := B.exists_eq_mul_rank
  let U_E : Matrix α (Fin B.rank) E := Matrix.of fun i t => ∑ k : Fin e, U (k, i) t • b k
  let V_E : Matrix (Fin B.rank) β E := V.map (algebraMap F E)
  have hBE_fac : B_E = U_E * V_E := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]
    change (∑ k : Fin e, B (k, i) j • b k) =
      ∑ t : Fin B.rank, (∑ k : Fin e, U (k, i) t • b k) * algebraMap F E (V t j)
    have hij : ∀ k : Fin e, B (k, i) j = ∑ t : Fin B.rank, U (k, i) t * V t j := fun k => by
      simpa only [Matrix.mul_apply] using congr_fun₂ hB_fac (k, i) j
    sum_ring [hij, Algebra.smul_def, map_sum, map_mul]
  have hBE_rank : B_E.rank ≤ r := by
    rw [hBE_fac]
    exact (rank_mul_le_left U_E V_E).trans
      ((rank_le_card_width U_E).trans (by simp only [Fintype.card_fin, hB]))
  refine (rigidity_le hBE_rank).trans ?_
  rw [diffCount_eq_card_filter, diffCount_eq_card_filter]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun q : (Fin e × α) × β =>
      galoisRowExpand b A q.1 q.2 ≠ B q.1 q.2).image fun q => (q.1.2, q.2)) ?_).trans
    Finset.card_image_le
  rintro ⟨i, j⟩ hp
  by_contra hnot
  refine (Finset.mem_filter.mp hp).2 (Eq.symm ?_)
  calc B_E i j = ∑ k : Fin e, B (k, i) j • b k := rfl
    _ = ∑ k : Fin e, b.repr (A i j) k • b k := Finset.sum_congr rfl fun k _ => by
        have hk : galoisRowExpand b A (k, i) j = B (k, i) j := by
          by_contra hne
          exact hnot (Finset.mem_image.mpr ⟨((k, i), j),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        exact congrArg (· • b k) hk.symm
    _ = A i j := b.sum_repr (A i j)

/-- Square `(e * M) × (e * M)` matrix over `F` obtained by expanding `cauchy x y : Matrix (Fin M)
(Fin M) E` along `b : Module.Basis (Fin e) F E` and tiling `e` horizontal copies via
`finProdFinEquiv`. -/
@[expose] noncomputable def galoisCauchySquare {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e M : ℕ} (b : Module.Basis (Fin e) F E) (x y : Fin M → E) :
    Matrix (Fin (e * M)) (Fin (e * M)) F :=
  Matrix.of fun row col =>
    galoisRowExpand b (cauchy x y) (finProdFinEquiv.symm row) (finProdFinEquiv.symm col).2

/-- **Horizontal tiling rigidity amplification for `galoisCauchySquare`**: for any basis
`b : Module.Basis (Fin e) F E`, node tuples `x y : Fin M → E`, and target rank `r`,
`e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r`. -/
theorem mul_rigidity_cauchy_le_galoisCauchySquare {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e M : ℕ} (b : Module.Basis (Fin e) F E) (x y : Fin M → E) (r : ℕ) :
    e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r := by
  let G := galoisRowExpand b (cauchy x y)
  let eqvN : Fin (e * M) ≃ Fin e × Fin M := finProdFinEquiv.symm
  let row : Fin e → Fin e × Fin M → Fin (e * M) := fun _ => eqvN.symm
  let col : Fin e → Fin M → Fin (e * M) := fun t j => eqvN.symm (t, j)
  have hsub : ∀ t : Fin e, (galoisCauchySquare b x y).submatrix (row t) (col t) = G := fun t =>
    Matrix.ext fun ki j => by
      simp only [galoisCauchySquare, G, row, col, eqvN, submatrix_apply, of_apply,
        Equiv.apply_symm_apply]
  have hadd := sum_submatrix_rigidity_le (galoisCauchySquare b x y) row col
    (fun t _ _ hp => Prod.ext (eqvN.symm.injective (Prod.mk.inj hp).1)
      (Prod.mk.inj (eqvN.symm.injective (Prod.mk.inj hp).2)).2)
    (fun t₁ t₂ hne p₁ p₂ hp =>
      hne (Prod.mk.inj (eqvN.symm.injective (Prod.mk.inj hp).2)).1) r
  simp_rw [hsub] at hadd
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hadd
  exact (Nat.mul_le_mul_left e (rigidity_le_galoisRowExpand b (cauchy x y) r)).trans hadd

/-- **Existence of square Galois–Cauchy matrices over fixed `ZMod p`**: for every prime `p`
(including `p = 2`) and every extension degree `2 ≤ e`, with `M = p ^ e / 2` and `N = e * M`,
instantiating `galoisCauchySquare` over `GaloisField p e` yields an `N × N` matrix `C` over
`ZMod p` satisfying both `e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r` for every `r : ℕ` and
`(N ^ 2 / (4 * e * (r + 1))) * (log (M / r) / log 2) ≤ C.rigidity r` whenever `1 ≤ r`,
`2 * r ≤ M`, and `M ≤ 2 ^ r`.

Note: because `M = p ^ e / 2` and `1 ≤ r`, `(log (M / r) / log 2) / e < log p / log 2` (in
particular `< 1` for `p = 2`), so the `1 / e` factor cancels the extension degree `e` in `log₂ M`
and yields a `Θ_p(N ^ 2 / r)` lower bound rather than a super-constant logarithmic factor over
`N ^ 2 / r`. -/
theorem galoisCauchySquare_rigidity_lb (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) :
    let M := p ^ e / 2
    let N := e * M
    ∃ C : Matrix (Fin N) (Fin N) (ZMod p),
      (∀ r : ℕ, e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r) ∧
      (∀ r : ℕ, 1 ≤ r → 2 * r ≤ M → M ≤ 2 ^ r →
        ((N : ℝ) ^ 2 / (4 * (e : ℝ) * ((r + 1 : ℕ) : ℝ))) *
          (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2) ≤ (C.rigidity r : ℝ)) := by
  dsimp only
  set M := p ^ e / 2
  set N := e * M
  let E := GaloisField p e
  let _ : Fintype E := Fintype.ofFinite E
  have he0 : e ≠ 0 := by omega
  have hcardE : Fintype.card E = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he0]
  have hfinrank : Module.finrank (ZMod p) E = e := GaloisField.finrank p he0
  let b : Module.Basis (Fin e) (ZMod p) E :=
    (Module.finBasis (ZMod p) E).reindex (finCongr hfinrank)
  have h2M : 2 * M ≤ Fintype.card E := by
    rw [hcardE]
    exact Nat.mul_div_le (p ^ e) 2
  let eqvE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let x : Fin M → E := fun i => eqvE ⟨i.val, by omega⟩
  let y : Fin M → E := fun j => eqvE ⟨M + j.val, by omega⟩
  have hx : Function.Injective x := fun _ _ h =>
    Fin.ext (congrArg (Fin.val (n := Fintype.card E)) (eqvE.injective h))
  have hy : Function.Injective y := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (Fin.val (n := Fintype.card E)) (eqvE.injective h)))
  have hxy : ∀ i j, x i ≠ y j := fun i j h => by
    have : i.val = M + j.val := congrArg Fin.val (eqvE.injective h)
    omega
  have hA₀ : (cauchy x y).IsTotallyRegular := isTotallyRegular_cauchy hx hy hxy
  let C : Matrix (Fin N) (Fin N) (ZMod p) := galoisCauchySquare b x y
  have hC_lb : ∀ r : ℕ, e * (cauchy x y).rigidity r ≤ C.rigidity r :=
    mul_rigidity_cauchy_le_galoisCauchySquare b x y
  refine ⟨C, fun r => (Nat.mul_le_mul_left e <| IsTotallyRegular.mul_ceil_div_le_rigidity
      hA₀ r).trans (hC_lb r), fun r hr1 h2r hM2 => ?_⟩
  have hbase := IsTotallyRegular.le_rigidity_of_le_two_pow hA₀ (r := r) hr1
    (by simpa only [Fintype.card_fin] using hM2) (by simpa only [Fintype.card_fin] using h2r)
  simp only [Fintype.card_fin, Real.logb] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg e)
  have hrhs : (e : ℝ) * ((cauchy x y).rigidity r : ℝ) ≤ (C.rigidity r : ℝ) := by
    exact_mod_cast hC_lb r
  have hlhs : ((N : ℝ) ^ 2 / (4 * (e : ℝ) * ((r + 1 : ℕ) : ℝ))) *
      (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2) =
      (e : ℝ) * ((M : ℝ) ^ 2 / (4 * ((r : ℝ) + 1)) *
        (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2)) := by
    have he_ne : (e : ℝ) ≠ 0 := by positivity
    have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    push_cast [N]
    field_simp [he_ne, hr1_ne]
  linarith

/-! ### 3. Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity -/

/-- Coerces a sum of squared norms from `ℝ` to `K` as `∑ i ∈ s, star (f i) * f i`. -/
private theorem ofReal_sum_norm_sq {ι K : Type*} [RCLike K] (s : Finset ι) (f : ι → K) :
    (((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : K)) = ∑ i ∈ s, star (f i) * f i := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => (RCLike.conj_mul (f i)).symm

/-- Homogeneous Paley `ℓ₂` bound:
`((√q - 1) ^ 2 / 4) * ∑ y, ‖u y‖ ^ 2 ≤ ∑ x, ‖(P *ᵥ u) x‖ ^ 2` for every vector `u : F → K`
satisfying `∑ y : F, u y = 0`. -/
private theorem paley_mulVec_norm_sq_ge {F K : Type*} [Field F] [Fintype F] [RCLike K]
    (hodd : Fintype.card F % 2 = 1) (u : F → K) (hsum0 : ∑ y : F, u y = 0) :
    open Classical in
    let q := Fintype.card F
    let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
    ((Real.sqrt q - 1) ^ 2 / 4) * (∑ y : F, ‖u y‖ ^ 2) ≤ ∑ x : F, ‖(P *ᵥ u) x‖ ^ 2 := by
  classical
  dsimp only
  set q := Fintype.card F
  let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  let Q : Matrix F F K := Matrix.of fun x y => (quadraticChar F (y - x) : K)
  have hchar : ringChar F ≠ 2 := fun h2 => by
    have := FiniteField.even_card_of_char_two h2
    omega
  have h2P_entry (x y : F) : (2 : K) * P x y = Q x y + 1 - if y = x then 1 else 0 := by
    simp only [P, Q, of_apply]
    by_cases hyx : y = x
    · subst hyx
      simp
    · by_cases hsq : IsSquare (y - x)
      · simp only [hyx, ne_eq, not_false_eq_true, hsq, and_self, ↓reduceIte,
          (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hyx)).mpr hsq, Int.cast_one]
        norm_num
      · simp only [hyx, ne_eq, not_false_eq_true, hsq, and_false, ↓reduceIte,
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq, Int.cast_neg, Int.cast_one]
        norm_num
  have h2P_vec (x : F) : (2 : K) * (P *ᵥ u) x = (Q *ᵥ u) x - u x := by
    calc (2 : K) * (P *ᵥ u) x = ∑ y : F, (2 : K) * P x y * u y := by sum_ring [mulVec, dotProduct]
      _ = ∑ y : F, (Q x y + 1 - if y = x then 1 else 0) * u y := by simp_rw [h2P_entry]
      _ = (Q *ᵥ u) x - u x := by
          sum_ring [mulVec, dotProduct, add_mul, sub_mul, one_mul, hsum0, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hQ_norm : ∑ x : F, ‖(Q *ᵥ u) x‖ ^ 2 = (q : ℝ) * ∑ y : F, ‖u y‖ ^ 2 := by
    apply (RCLike.ofReal_inj (K := K)).mp
    rw [ofReal_sum_norm_sq, RCLike.ofReal_mul, RCLike.ofReal_natCast, ofReal_sum_norm_sq]
    simp_rw [RCLike.star_def]
    calc ∑ x : F, starRingEnd K ((Q *ᵥ u) x) * (Q *ᵥ u) x
        = ∑ y₁ : F, ∑ y₂ : F, starRingEnd K (u y₁) * u y₂ *
            ((∑ x : F, quadraticChar F (y₁ - x) * quadraticChar F (y₂ - x) : ℤ) : K) := by
          sum_ring [Q, mulVec, dotProduct, of_apply, map_sum, map_mul, map_intCast, Int.cast_mul,
            Int.cast_sum]
      _ = ∑ y₁ : F, ∑ y₂ : F, starRingEnd K (u y₁) * u y₂ *
            ((if y₂ = y₁ then (q : K) else 0) - 1) :=
          Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => congrArg _ <| by
            rw [Cslib.NumberTheory.FiniteField.sum_quadraticChar_sub_left_mul_sub_left hchar y₁ y₂]
            by_cases hy : y₁ = y₂
            · subst hy
              simp [q]
            · simp [hy, Ne.symm hy]
      _ = (q : K) * ∑ y₁ : F, starRingEnd K (u y₁) * u y₁ := by
          sum_ring [mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum0]
  set U_sq : ℝ := ∑ y : F, ‖u y‖ ^ 2
  have hU_nn : 0 ≤ U_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖ ≤ Real.sqrt q * U_sq := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : F => ‖(Q *ᵥ u) x‖) (fun x => ‖u x‖)
    rw [hQ_norm] at h1
    have hsq : (∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) ^ 2 ≤ (Real.sqrt q * U_sq) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      nlinarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_pt : ∑ x : F, (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 ≤ 4 * ∑ x : F, ‖(P *ᵥ u) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have htri := abs_norm_sub_norm_le ((Q *ᵥ u) x) (u x)
    rw [← h2P_vec x, norm_mul, show ‖(2 : K)‖ = 2 by simp] at htri
    nlinarith [sq_abs (‖(Q *ᵥ u) x‖ - ‖u x‖), abs_nonneg (‖(Q *ᵥ u) x‖ - ‖u x‖)]
  have hexp : ∑ x : F, (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 =
      (q : ℝ) * U_sq - 2 * (∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) + U_sq := by
    rw [← hQ_norm]
    sum_ring [sub_sq, U_sq]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), sub_sq (Real.sqrt q) 1]

open Classical in
/-- **Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity**:
for every finite field `F` of odd cardinality `q = Fintype.card F` and every `RCLike` scalar field
`K` (`ℝ` or `ℂ`), the `{0, 1}` Paley quadratic-residue matrix `P` satisfies
`((√q - 1) ^ 2 / 4) * (q - r - 1) ≤ ∑ x, ∑ y, ‖P x y - L x y‖ ^ 2` for every matrix `L` of rank
at most `r`, and `(√q - 1) ^ 2 * (q - r - 1) ≤ 4 * (θ + 1) ^ 2 * diffCount P L` whenever
`∀ x y, ‖L x y‖ ≤ θ`. -/
theorem paley_frobSq_and_bounded_rigidity {F K : Type*} [Field F] [Fintype F] [RCLike K]
    (hodd : Fintype.card F % 2 = 1) {r : ℕ}
    (L : Matrix F F K) (hL : L.rank ≤ r) :
    let q := Fintype.card F
    let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
    ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ) ≤
      ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 ∧
    ∀ θ : ℝ, (∀ x y, ‖L x y‖ ≤ θ) →
      (Real.sqrt q - 1) ^ 2 * ((q - r - 1 : ℕ) : ℝ) ≤
        4 * (θ + 1) ^ 2 * (diffCount P L : ℝ) := by
  dsimp only
  set q := Fintype.card F
  let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  let E := EuclideanSpace K F
  let toFun : E →ₗ[K] (F → K) := (WithLp.linearEquiv 2 K (F → K)).toLinearMap
  let sumL : (F → K) →ₗ[K] K :=
    { toFun := fun v => ∑ y : F, v y
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let S₁ : Submodule K E := LinearMap.ker (L.mulVecLin.comp toFun)
  let S₂ : Submodule K E := LinearMap.ker (sumL.comp toFun)
  let S : Submodule K E := S₁ ⊓ S₂
  have hS_dim : q - r - 1 ≤ Module.finrank K S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L.mulVecLin.comp toFun)
    have h1r : Module.finrank K (LinearMap.range (L.mulVecLin.comp toFun)) ≤ r := by
      have hle : LinearMap.range (L.mulVecLin.comp toFun) ≤ LinearMap.range L.mulVecLin := by
        rintro _ ⟨u, rfl⟩
        exact ⟨toFun u, rfl⟩
      exact ((Submodule.finrank_mono hle).trans_eq L.finrank_range_mulVecLin).trans hL
    have h2 := LinearMap.finrank_range_add_finrank_ker (sumL.comp toFun)
    have h2r : Module.finrank K (LinearMap.range (sumL.comp toFun)) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self K)
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hsup : Module.finrank K (S₁ ⊔ S₂ : Submodule K E) ≤ q := by
      simpa [E, finrank_euclideanSpace, q] using Submodule.finrank_le (S₁ ⊔ S₂)
    rw [finrank_euclideanSpace] at h1 h2
    dsimp only [S, S₁, S₂] at hinf hsup ⊢
    omega
  let b := stdOrthonormalBasis K S
  have hb : Orthonormal K (fun a => (b a : E)) := by
    rw [orthonormal_iff_ite]
    intro a₁ a₂
    simpa [Submodule.coe_inner] using (orthonormal_iff_ite.mp b.orthonormal) a₁ a₂
  have hfrob : ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ) ≤
      ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 := by
    calc ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ)
        ≤ ((Real.sqrt q - 1) ^ 2 / 4) * (Module.finrank K S : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hS_dim) (by positivity)
      _ = ∑ a : Fin (Module.finrank K S),
            ((Real.sqrt q - 1) ^ 2 / 4) * ∑ y : F, ‖(b a : E) y‖ ^ 2 := by
          have h1 (a : Fin (Module.finrank K S)) : ∑ y : F, ‖(b a : E) y‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq (b a : E), hb.1 a, one_pow]
          simp [h1, mul_comm]
      _ ≤ ∑ a : Fin (Module.finrank K S), ∑ x : F, ‖((P - L) *ᵥ (b a : E)) x‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => by
            have hL0 : L *ᵥ (b a : E) = 0 := (b a).property.1
            have hsum0 : ∑ y : F, (b a : E) y = 0 := (b a).property.2
            simpa only [sub_mulVec, hL0, sub_zero] using paley_mulVec_norm_sq_ge hodd _ hsum0
      _ = ∑ x : F, ∑ a : Fin (Module.finrank K S), ‖((P - L) *ᵥ (b a : E)) x‖ ^ 2 :=
          Finset.sum_comm
      _ ≤ ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          let mx : E := WithLp.toLp 2 fun y => star (P x y - L x y)
          have hinner (a : Fin (Module.finrank K S)) :
              ‖((P - L) *ᵥ (b a : E)) x‖ = ‖inner K (b a : E) mx‖ := by
            rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            congr 1
            simp [mx, mulVec, dotProduct]
          have hmx : ‖mx‖ ^ 2 = ∑ y : F, ‖P x y - L x y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun y _ => by
              change ‖star (P x y - L x y)‖ ^ 2 = _
              rw [norm_star]
          simpa only [hinner, hmx] using hb.sum_inner_products_le (s := Finset.univ) mx
  refine ⟨hfrob, fun θ hL_bd => ?_⟩
  have hdiff_ub : ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 ≤ (θ + 1) ^ 2 * (diffCount P L : ℝ) := by
    rw [← Fintype.sum_prod_type', diffCount_eq_card_filter]
    let D := Finset.univ.filter fun p : F × F => P p.1 p.2 ≠ L p.1 p.2
    have hsplit : ∑ p : F × F, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2 =
        ∑ p ∈ D, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ D) fun p _ hpD => by
        have heq : P p.1 p.2 = L p.1 p.2 := by_contra fun hne =>
          hpD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [heq]).symm
    rw [hsplit]
    calc ∑ p ∈ D, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2
        ≤ ∑ _p ∈ D, (θ + 1) ^ 2 := Finset.sum_le_sum fun p _ => by
          have hP : ‖P p.1 p.2‖ ≤ 1 := by
            simp only [P, of_apply]
            split_ifs <;> simp
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hL_bd p.1 p.2])) 2
      _ = (θ + 1) ^ 2 * (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

end Cslib.ForMathlib.Matrix

end
