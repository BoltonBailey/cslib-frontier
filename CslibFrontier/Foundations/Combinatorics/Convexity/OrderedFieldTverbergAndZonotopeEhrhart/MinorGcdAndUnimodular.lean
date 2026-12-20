/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.FourierMotzkin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zonotope Minor-GCDs, Generator Rank, and Unimodular Matrix Reduction

Purely algebraic, zero-`Real` (`assert_not_exists Real`) algebraic-combinatorial core for integer
zonotopes `V : Fin m → Fin d → ℤ`:

1. **Minor-GCD and Ehrhart polynomial definitions:** `minorGcd`, `zonotopeEhrhartPoly`, and
   `generatorRank`, together with the characterization `minorGcd V I ≠ 0 ↔ LinearIndependent ℚ V_I`
   and `generatorRank_spec`.
2. **Unimodular `GL(d, ℤ)` invariance:** left multiplication `applyMat U V` preserves `minorGcd`,
   `generatorRank`, `zonotopeEhrhartPoly`, and both closed and relative-interior lattice-point
   counts.
3. **2×2 Bézout unimodular reduction:** `exists_unimodular_vec_to_last` maps any nonzero integer
   vector `v ∈ ℤ^{d'+1}` by an invertible integer matrix to a positive multiple of the last basis
   vector `g · e_{d'}`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd`: greatest common divisor of all
  `|I| × |I|` minor determinants of `V` on row subset `I`.
* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly`: the Shephard–Stanley Ehrhart
  polynomial `∑_{I ⊆ Fin m} minorGcd(V_I) X^{|I|}`.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank`: computable `ℚ`-rank of `V`.
* `Cslib.Combinatorics.OrderedFieldConvexity.applyMat`: action of an integer matrix `U` on the
  generator family `V`.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_empty`: `minorGcd V ∅ = 1`.
* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_ne_zero_iff_linearIndependent`:
  `minorGcd V I ≠ 0` iff the rows indexed by `I` are `ℚ`-linearly independent.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_spec`: `generatorRank V` equals the
  maximum size of a `ℚ`-linearly independent row subset of `V`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_unimodular_vec_to_last`: every nonzero integer
  vector reduces by `GL(d' + 1, ℤ)` to `g · e_{d'}` with `g > 0`.

## Implementation notes

The inductive `GL(d' + 1, ℤ)` reduction factors out the block-diagonal lift `liftMatrix` and the
two-coordinate block `twoCoordMat` acting on `(0, Fin.last (d' + 1))`, unifying signed coordinate
swaps and `2 × 2` Bézout elimination through a single multiplication and `mulVec` algebra.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Minor-GCD, Zonotope Ehrhart Polynomial, and Generator Rank -/

section MinorGcdAndRank

/-- Exact greatest common divisor of all `|I| × |I|` minor determinants of `V` on row set `I`. -/
@[expose] def minorGcd {m d : ℕ} (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) : ℕ :=
  (univ.filter fun C : Finset (Fin d) => C.card = I.card).gcd fun C =>
    if h : C.card = I.card then
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin h c)).det.natAbs
    else 0

/-- Shephard–Stanley zonotope Ehrhart polynomial
`L_{Z(V)}(X) = ∑_{I ⊆ Fin m} minorGcd(V_I) X^{|I|}`. -/
@[expose] noncomputable def zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) : Polynomial ℤ :=
  ∑ I : Finset (Fin m), Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card

/-- Computable rank of `V : Fin m → Fin d → ℤ` over `ℚ`, uniquely pinned by
`generatorRank_spec`. -/
@[expose] def generatorRank {m d : ℕ} (V : Fin m → Fin d → ℤ) : ℕ :=
  ((univ : Finset (Finset (Fin m))).filter fun I => minorGcd V I ≠ 0).sup Finset.card

/-- The empty generator subset has `minorGcd V ∅ = 1`. -/
theorem minorGcd_empty {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    minorGcd V ∅ = 1 := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin d) =>
      C.card = (∅ : Finset (Fin m)).card) = {∅} := by
    ext C
    simp [Finset.card_eq_zero]
  rw [hfilt, Finset.gcd_singleton, normalize_eq,
    dite_eq_left (show (∅ : Finset (Fin d)).card = (∅ : Finset (Fin m)).card from rfl)]
  have hempty : IsEmpty (Fin (∅ : Finset (Fin m)).card) := ⟨fun x => by simpa using x.isLt⟩
  rw [@Matrix.det_isEmpty _ _ _ _ _ hempty]
  rfl

/-- `minorGcd V I` divides the absolute determinant of every `|I| × |I|` column submatrix. -/
theorem minorGcd_dvd_det {m d : ℕ} (V : Fin m → Fin d → ℤ) (I : Finset (Fin m))
    (C : Finset (Fin d)) (hC : C.card = I.card) :
    minorGcd V I ∣
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs := by
  unfold minorGcd
  have h1 := Finset.gcd_dvd
    (s := univ.filter fun D : Finset (Fin d) => D.card = I.card)
    (f := fun D : Finset (Fin d) =>
      if h : D.card = I.card then
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (D.orderEmbOfFin h c)).det.natAbs
      else 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)
  rwa [dite_eq_left hC] at h1

private theorem exists_col_minor_ne_zero {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℚ)
    (hMli : LinearIndependent ℚ M.row) :
    ∃ C : Finset (Fin d), ∃ hC : C.card = k,
      (Matrix.of fun (r c : Fin k) => M r (C.orderEmbOfFin hC c)).det ≠ 0 := by
  have hcol_rk : Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) = k := by
    rw [Matrix.finrank_span_range_col, ← Matrix.rank_transpose,
      ← Matrix.finrank_span_range_col, Matrix.col_transpose,
      finrank_span_eq_card hMli, Fintype.card_fin]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range M.col)
  let _ : Fintype b := ((Set.finite_range M.col).subset hb_sub).fintype
  have hb_card : Fintype.card b = k := by
    have h := finrank_span_eq_card hb_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hcol_rk] at h
    exact h.symm
  let pick : b → Fin d := fun v => Classical.choose (hb_sub v.property)
  have hpick : ∀ v : b, M.col (pick v) = v.val :=
    fun v => Classical.choose_spec (hb_sub v.property)
  let C : Finset (Fin d) := univ.image pick
  have hCcard : C.card = k := by
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h =>
      Subtype.ext (by rw [← hpick v₁, ← hpick v₂, h])), Finset.card_univ, hb_card]
  refine ⟨C, hCcard, fun hdet0 => ?_⟩
  let AQ : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun r c => M r (C.orderEmbOfFin hCcard c)
  let f : Fin k → b := fun c => (Finset.mem_image.mp (C.orderEmbOfFin_mem hCcard c)).choose
  have hf : ∀ c, pick (f c) = C.orderEmbOfFin hCcard c :=
    fun c => (Finset.mem_image.mp (C.orderEmbOfFin_mem hCcard c)).choose_spec.2
  have hAQ_col_li : LinearIndependent ℚ AQ.col := by
    convert hb_li.comp f (fun c₁ c₂ h =>
      (C.orderEmbOfFin hCcard).injective (by rw [← hf c₁, ← hf c₂, h])) using 1
    ext c r
    simpa [AQ, Matrix.col, hf c] using congrFun (hpick (f c)) r
  obtain ⟨w, hw_ne, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hAQ_col_li w (funext fun r => by
    simpa [AQ, Matrix.mulVec, dotProduct, mul_comm] using congrFun hAw r)))

/-- `minorGcd V I` is nonzero iff the rows indexed by `I` are `ℚ`-linearly independent. -/
theorem minorGcd_ne_zero_iff_linearIndependent {m d : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) :
    minorGcd V I ≠ 0 ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) := by
  let eI : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let M : Matrix (Fin I.card) (Fin d) ℚ :=
    Matrix.of fun r j => (V (I.orderEmbOfFin rfl r) j : ℚ)
  have hM_li_iff : LinearIndependent ℚ M.row ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) := by
    refine ⟨fun h => ?_, fun h => h.comp eI eI.injective⟩
    convert h.comp eI.symm eI.symm.injective using 1
    ext i j
    simp [M, show I.orderEmbOfFin rfl (eI.symm i) = i.val from
      congrArg Subtype.val (eI.apply_symm_apply i)]
  have hminor_det : ∀ (C : Finset (Fin d)) (hC : C.card = I.card),
      (Matrix.of fun (r c : Fin I.card) => M r (C.orderEmbOfFin hC c)).det =
        ((Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det : ℚ) := fun C hC =>
    (RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c))).symm
  rw [← hM_li_iff]
  constructor
  · intro hne
    have hex : ∃ C : Finset (Fin d), ∃ hC : C.card = I.card,
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.gcd_eq_zero_iff.mpr fun C hC => by
        have hCc := (Finset.mem_filter.mp hC).2
        simpa [dite_eq_left hCc] using hall C hCc)
    obtain ⟨C, hCcard, hCne⟩ := hex
    have hdetQ :
        (Matrix.of fun (r c : Fin I.card) => M r (C.orderEmbOfFin hCcard c)).det ≠ 0 := by
      rw [hminor_det C hCcard]
      exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hCne)
    exact (Matrix.linearIndependent_rows_of_det_ne_zero hdetQ).of_comp
      { toFun := fun v c => v (C.orderEmbOfFin hCcard c)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · intro hMli hg0
    obtain ⟨C, hCcard, hCdet⟩ := exists_col_minor_ne_zero M hMli
    have hzero := Finset.gcd_eq_zero_iff.mp hg0 C
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCcard⟩)
    rw [dite_eq_left hCcard] at hzero
    exact hCdet (by rw [hminor_det C hCcard, Int.natAbs_eq_zero.mp hzero, Int.cast_zero])

/-- Exact characterization of `generatorRank V` as the maximum size of a `ℚ`-linearly independent
row subset of `V`. -/
theorem generatorRank_spec {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V ≤ d ∧
      (∀ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) →
        I.card ≤ generatorRank V) ∧
      ∃ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) ∧
        I.card = generatorRank V := by
  let F : Finset (Finset (Fin m)) := univ.filter fun I => minorGcd V I ≠ 0
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [minorGcd_empty]
    exact one_ne_zero⟩⟩
  refine ⟨Finset.sup_le fun I hI => ?_, fun I hli => ?_, ?_⟩
  · have hcard := ((minorGcd_ne_zero_iff_linearIndependent V I).mp
      (Finset.mem_filter.mp hI).2).fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_fin_fun] at hcard
  · exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (minorGcd_ne_zero_iff_linearIndependent V I).mpr hli⟩)
  · obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
    exact ⟨I, (minorGcd_ne_zero_iff_linearIndependent V I).mp (Finset.mem_filter.mp hIF).2,
      le_antisymm (Finset.le_sup (f := Finset.card) hIF) (Finset.sup_le hImax)⟩

end MinorGcdAndRank

/-! ### Unimodular Matrix Action, Invariance, and `2 × 2` Bézout Reduction -/

section UnimodularAction

/-- Left action of a `d × d` integer matrix `U` on an integer generator family `V`. -/
@[expose] def applyMat {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (V : Fin m → Fin d → ℤ) :
    Fin m → Fin d → ℤ :=
  fun i => U.mulVec (V i)

private theorem minorGcd_applyMat_dvd {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd V I ∣ minorGcd (applyMat U V) I := by
  conv_rhs => unfold minorGcd
  rw [Finset.dvd_gcd_iff]
  intro C hCmem
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hCmem).2
  rw [dite_eq_left hCcard]
  let k := I.card
  let eI : Fin k ↪o Fin m := I.orderEmbOfFin rfl
  let eC : Fin k ↪o Fin d := C.orderEmbOfFin hCcard
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c => (applyMat U V) (eI r) (eC c)
  suffices hdvd : (minorGcd V I : ℤ) ∣ M.det by
    simpa [Int.natCast_dvd] using hdvd
  -- Expand `M.det` by multilinearity into a sum over column tuples `f : Fin k → Fin d`.
  have hdet_exp : M.det = ∑ f : Fin k → Fin d,
      (∏ c : Fin k, U (eC c) (f c)) * (Matrix.of fun r c => V (eI r) (f c)).det := by
    rw [Matrix.det_apply]
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        ∏ c : Fin k, M (σ c) c = ∑ f : Fin k → Fin d,
          (∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c)) := fun σ => by
      calc ∏ c : Fin k, M (σ c) c
          = ∏ c : Fin k, ∑ l : Fin d, U (eC c) l * V (eI (σ c)) l := rfl
        _ = ∑ f : Fin k → Fin d, ∏ c : Fin k, U (eC c) (f c) * V (eI (σ c)) (f c) :=
            Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
    have hstep2 : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ c : Fin k, M (σ c) c =
        ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin d, (Equiv.Perm.sign σ : ℤ) *
          ((∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c))) :=
      Finset.sum_congr rfl fun σ _ => by
        rw [hstep σ, Units.smul_def, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]
    rw [hstep2]
    sum_ring [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Int.cast_id]
  rw [hdet_exp]
  refine Finset.dvd_sum fun f _ => dvd_mul_of_dvd_right ?_ _
  by_cases hinj : Function.Injective f
  · let C' : Finset (Fin d) := univ.image f
    have hC'card : C'.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let eC' : Fin k ≃o C' := C'.orderIsoOfFin hC'card
    let τFun : Fin k → Fin k := fun c =>
      eC'.symm ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
    have hτSpec : ∀ c : Fin k, C'.orderEmbOfFin hC'card (τFun c) = f c := fun c =>
      congrArg Subtype.val (eC'.apply_symm_apply ⟨f c, _⟩)
    have hτInj : Function.Injective τFun := fun c₁ c₂ h =>
      hinj (by rw [← hτSpec c₁, ← hτSpec c₂, h])
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
    have hsub : (Matrix.of fun r c => V (eI r) (f c)) =
        (Matrix.of fun r c => V (eI r) (C'.orderEmbOfFin hC'card c)).submatrix id τ := by
      ext r c
      simp [τ, hτSpec c]
    rw [hsub, Matrix.det_permute']
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (minorGcd_dvd_det V I C' hC'card)) _
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨c₁, c₂, heq, hne⟩ := hinj
    rw [Matrix.det_zero_of_column_eq hne fun r => by simp [heq]]
    exact dvd_zero _

/-- Unimodular matrix action preserves every minor gcd `minorGcd V I`. -/
private theorem minorGcd_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd (applyMat U V) I = minorGcd V I := by
  have hback : applyMat Uinv (applyMat U V) = V :=
    funext fun i => by simp [applyMat, Matrix.mulVec_mulVec, hUinvU]
  have h1 := minorGcd_applyMat_dvd U V I
  have h2 := minorGcd_applyMat_dvd Uinv (applyMat U V) I
  rw [hback] at h2
  exact Nat.dvd_antisymm h2 h1

/-- Unimodular matrix action preserves `generatorRank V`. -/
theorem generatorRank_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    generatorRank (applyMat U V) = generatorRank V := by
  simp only [generatorRank, minorGcd_applyMat hUinvU V]

/-- Unimodular matrix action preserves the Shephard–Stanley Ehrhart polynomial. -/
theorem zonotopeEhrhartPoly_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    zonotopeEhrhartPoly (applyMat U V) = zonotopeEhrhartPoly V := by
  simp only [zonotopeEhrhartPoly, minorGcd_applyMat hUinvU V]

private theorem applyMat_linComb_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (z : Fin d → ℤ) (lam : Fin m → ℚ) :
    (∀ j : Fin d, ((U.mulVec z) j : ℚ) = ∑ i : Fin m, lam i * ((applyMat U V) i j : ℚ)) ↔
      (∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)) := by
  let UQ : Matrix (Fin d) (Fin d) ℚ := U.map (Int.castRingHom ℚ)
  let UinvQ : Matrix (Fin d) (Fin d) ℚ := Uinv.map (Int.castRingHom ℚ)
  have hUinvUQ : UinvQ * UQ = 1 := by
    rw [← Matrix.map_mul, hUinvU, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  have hmul : ∀ (w : Fin d → ℤ) (j : Fin d),
      ((U.mulVec w) j : ℚ) = (UQ.mulVec (fun k => (w k : ℚ))) j := fun w j => by
    simp [UQ, Matrix.mulVec, dotProduct]
  have hcomb : ∀ j : Fin d, ∑ i : Fin m, lam i * ((applyMat U V) i j : ℚ) =
      (UQ.mulVec (fun k => ∑ i : Fin m, lam i * (V i k : ℚ))) j := fun j => by
    simp only [applyMat, UQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    push_cast
    sum_ring
  simp_rw [hmul, hcomb, ← funext_iff]
  exact ⟨fun h => by simpa [Matrix.mulVec_mulVec, hUinvUQ] using congrArg UinvQ.mulVec h,
    fun h => congrArg UQ.mulVec h⟩

private theorem card_applyMat_eq_of_iff {d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (S₁ S₂ : Finset (Fin d → ℤ))
    (hiff : ∀ z : Fin d → ℤ, U.mulVec z ∈ S₁ ↔ z ∈ S₂) :
    S₁.card = S₂.card := by
  have hUUinv : U * Uinv = 1 := mul_eq_one_comm.mp hUinvU
  symm
  refine Finset.card_bij (fun z _ => U.mulVec z)
    (fun z hz => (hiff z).mpr hz)
    (fun z₁ _ z₂ _ heq => by simpa [Matrix.mulVec_mulVec, hUinvU] using congrArg Uinv.mulVec heq)
    (fun w hw => ⟨Uinv.mulVec w,
      (hiff _).mp (by simpa [Matrix.mulVec_mulVec, hUUinv] using hw),
      by simp [Matrix.mulVec_mulVec, hUUinv]⟩)

/-- Unimodular matrix action preserves the closed zonotope lattice-point count. -/
theorem card_zonotopeLatticePts_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeLatticePts (applyMat U V) t).card = (zonotopeLatticePts V t).card :=
  card_applyMat_eq_of_iff hUinvU _ _ fun z => by
    rw [(mem_zonotopeLatticePts_iff _ _ _).1, (mem_zonotopeLatticePts_iff _ _ _).1]
    exact exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

/-- Unimodular matrix action preserves the relative-interior zonotope lattice-point count. -/
theorem card_zonotopeRelIntLatticePts_applyMat {m d : ℕ}
    {U Uinv : Matrix (Fin d) (Fin d) ℤ} (hUinvU : Uinv * U = 1)
    (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeRelIntLatticePts (applyMat U V) t).card = (zonotopeRelIntLatticePts V t).card :=
  card_applyMat_eq_of_iff hUinvU _ _ fun z => by
    rw [(mem_zonotopeLatticePts_iff _ _ _).2, (mem_zonotopeLatticePts_iff _ _ _).2]
    exact exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

/-- Block-diagonal lift `1 ⊕ M` embedding a `(d' + 1) × (d' + 1)` matrix on tail coordinates. -/
private def liftMatrix {d' : ℕ} (M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) :
    Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem liftMatrix_mul {d' : ℕ} (A B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) :
    liftMatrix A * liftMatrix B = liftMatrix (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, liftMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp

private theorem liftMatrix_one {d' : ℕ} :
    liftMatrix (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [liftMatrix, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]

private theorem liftMatrix_mulVec {d' : ℕ} (M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ)
    (v : Fin (d' + 2) → ℤ) :
    (liftMatrix M).mulVec v = Fin.cons (v 0) (M.mulVec fun k => v k.succ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, liftMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases (by simp) (fun i' => by simp [Matrix.mulVec, dotProduct]) i

/-- Embedded `2 × 2` matrix acting as `!![a, b; c, e]` on coordinates `(0, Fin.last (d' + 1))`
and as the identity on all interior coordinates. -/
private def twoCoordMat {d' : ℕ} (a b c e : ℤ) : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then if j = 0 then a else if j = Fin.last (d' + 1) then b else 0
    else if i = Fin.last (d' + 1) then if j = 0 then c else if j = Fin.last (d' + 1) then e else 0
    else if i = j then 1 else 0

private theorem sign_mul_self_and_abs (a : ℤ) : ∃ s : ℤ, s * s = 1 ∧ s * a = (a.natAbs : ℤ) := by
  by_cases hp : 0 < a
  · exact ⟨1, one_mul 1, by rw [one_mul, Int.natAbs_of_nonneg hp.le]⟩
  · exact ⟨-1, by ring, by rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (not_lt.mp hp)]⟩

private theorem twoCoordMat_mul {d' : ℕ} (a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ : ℤ) :
    twoCoordMat (d' := d') a₁ b₁ c₁ e₁ * twoCoordMat a₂ b₂ c₂ e₂ =
      twoCoordMat (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * e₂)
        (c₁ * a₂ + e₁ * c₂) (c₁ * b₂ + e₁ * e₂) := by
  have h0neL : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := Fin.last_pos.ne
  ext i j
  simp only [Matrix.mul_apply, twoCoordMat, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Fintype.sum_eq_add (0 : Fin (d' + 2)) (Fin.last (d' + 1)) h0neL
      (fun k ⟨hk0, hkL⟩ => by simp [hk0, hkL])]
    by_cases hj0 : j = 0 <;> by_cases hjL : j = Fin.last (d' + 1) <;>
      simp [h0neL.symm, hj0, hjL]
  · by_cases hiL : i = Fin.last (d' + 1)
    · subst hiL
      rw [Fintype.sum_eq_add (0 : Fin (d' + 2)) (Fin.last (d' + 1)) h0neL
        (fun k ⟨hk0, hkL⟩ => by simp [h0neL.symm, hk0, hkL])]
      by_cases hj0 : j = 0 <;> by_cases hjL : j = Fin.last (d' + 1) <;>
        simp [h0neL.symm, hj0, hjL]
    · rw [Fintype.sum_eq_single i (fun k hk => by simp [hi0, hiL, hk.symm])]
      simp [hi0, hiL]

private theorem twoCoordMat_one {d' : ℕ} :
    twoCoordMat (d' := d') 1 0 0 1 = 1 := by
  have h0neL : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := Fin.last_pos.ne
  ext i j
  simp only [twoCoordMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0 <;> simp [hj0, Ne.symm]
  · by_cases hiL : i = Fin.last (d' + 1)
    · subst hiL
      by_cases hjL : j = Fin.last (d' + 1) <;> simp [hjL, h0neL.symm, Ne.symm]
    · simp [hi0, hiL]

private theorem twoCoordMat_mulVec {d' : ℕ} (a b c e : ℤ) (v : Fin (d' + 2) → ℤ) :
    (twoCoordMat a b c e).mulVec v = fun i =>
      if i = 0 then a * v 0 + b * v (Fin.last (d' + 1))
      else if i = Fin.last (d' + 1) then c * v 0 + e * v (Fin.last (d' + 1))
      else v i := by
  have h0neL : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := Fin.last_pos.ne
  funext i
  simp only [Matrix.mulVec, dotProduct, twoCoordMat, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Fintype.sum_eq_add (0 : Fin (d' + 2)) (Fin.last (d' + 1)) h0neL
      (fun k ⟨hk0, hkL⟩ => by simp [hk0, hkL])]
    simp [h0neL.symm]
  · by_cases hiL : i = Fin.last (d' + 1)
    · subst hiL
      rw [Fintype.sum_eq_add (0 : Fin (d' + 2)) (Fin.last (d' + 1)) h0neL
        (fun k ⟨hk0, hkL⟩ => by simp [h0neL.symm, hk0, hkL])]
      simp [h0neL.symm]
    · rw [Fintype.sum_eq_single i (fun k hk => by simp [hi0, hiL, hk.symm])]
      simp [hi0, hiL]

/-- Unimodular 2×2 Bézout elimination on coordinates `(0, Fin.last (d' + 1))` mapping
`(a, 0, …, g')` (`g' > 0`) to `(0, …, gcd a g')`. -/
private theorem unimodular_bezout_zero_last {d' : ℕ} (a : ℤ) {g' : ℕ} (hg'pos : 0 < g') :
    ∃ (E Einv : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ) (g : ℕ),
      E * Einv = 1 ∧ Einv * E = 1 ∧ 0 < g ∧
      E.mulVec (fun j : Fin (d' + 2) =>
          if j = 0 then a else if j = Fin.last (d' + 1) then (g' : ℤ) else 0) =
        fun j => if j = Fin.last (d' + 1) then (g : ℤ) else 0 := by
  let b : ℤ := (g' : ℤ)
  let g : ℕ := a.gcd b
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right a (Int.natCast_ne_zero.mpr hg'pos.ne')
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  let p : ℤ := a / (g : ℤ)
  let q : ℤ := b / (g : ℤ)
  have hp : p * (g : ℤ) = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hq : q * (g : ℤ) = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  let x : ℤ := Int.gcdA a b
  let y : ℤ := Int.gcdB a b
  have hbez : a * x + b * y = (g : ℤ) := (Int.gcd_eq_gcd_ab a b).symm
  have hpxqy : p * x + q * y = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (p * x + q * y) * (g : ℤ) = (p * (g : ℤ)) * x + (q * (g : ℤ)) * y := by ring
      _ = a * x + b * y := by rw [hp, hq]
      _ = 1 * (g : ℤ) := by rw [hbez, one_mul]
  have hEEinv : twoCoordMat (d' := d') q (-p) x y * twoCoordMat y p (-x) q = 1 := by
    rw [twoCoordMat_mul, ← twoCoordMat_one]
    congr 1 <;> linarith
  refine ⟨twoCoordMat q (-p) x y, twoCoordMat y p (-x) q, g, hEEinv, mul_eq_one_comm.mp hEEinv,
    hg_pos, ?_⟩
  rw [twoCoordMat_mulVec]
  funext i
  have h0neL : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := Fin.last_pos.ne
  by_cases hi0 : i = 0
  · subst hi0
    simp only [h0neL, h0neL.symm, ↓reduceIte]
    change q * a + -p * b = 0
    rw [← hp, ← hq]
    ring
  · by_cases hiL : i = Fin.last (d' + 1)
    · subst hiL
      simp only [h0neL.symm, ↓reduceIte]
      linarith [hbez]
    · simp [hi0, hiL]

/-- Every nonzero vector `v ∈ ℤ^{d'+1}` maps by a unimodular matrix `U ∈ GL(d'+1, ℤ)`
to `g · e_{d'}` for a positive natural number `g`. -/
theorem exists_unimodular_vec_to_last :
    ∀ {d' : ℕ} (v : Fin (d' + 1) → ℤ), v ≠ 0 →
      ∃ (U Uinv : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) (g : ℕ),
        U * Uinv = 1 ∧ Uinv * U = 1 ∧ 0 < g ∧
        U.mulVec v = fun j => if j = Fin.last d' then (g : ℤ) else 0
  | 0, v, hv => by
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun j => by
      fin_cases j
      exact h0)
    obtain ⟨s, hs2, hsv0⟩ := sign_mul_self_and_abs (v 0)
    have hU2 : (s • (1 : Matrix (Fin 1) (Fin 1) ℤ)) * (s • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hs2, one_smul]
    refine ⟨s • 1, s • 1, (v 0).natAbs, hU2, hU2, Int.natAbs_pos.mpr hv0, funext fun j => ?_⟩
    fin_cases j
    simp [hsv0]
  | d' + 1, v, hv => by
    by_cases hv' : (fun j : Fin (d' + 1) => v j.succ) = 0
    · have hv0 : v 0 ≠ 0 := fun h0 =>
        hv (funext fun j => Fin.cases h0 (fun j' => congrFun hv' j') j)
      obtain ⟨s, hs2, hsv0⟩ := sign_mul_self_and_abs (v 0)
      have hU2 : twoCoordMat (d' := d') 0 s s 0 * twoCoordMat 0 s s 0 = 1 := by
        rw [twoCoordMat_mul, ← twoCoordMat_one]
        simp [hs2]
      refine ⟨twoCoordMat 0 s s 0, twoCoordMat 0 s s 0, (v 0).natAbs, hU2, hU2,
        Int.natAbs_pos.mpr hv0, ?_⟩
      rw [twoCoordMat_mulVec]
      funext i
      have hv_ne0 : ∀ k : Fin (d' + 2), k ≠ 0 → v k = 0 := fun k hk =>
        Fin.cases (fun h => (h rfl).elim) (fun j _ => congrFun hv' j) k hk
      have h0neL : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := Fin.last_pos.ne
      by_cases hi0 : i = 0
      · subst hi0
        simp [h0neL, hv_ne0 _ h0neL.symm]
      · by_cases hiL : i = Fin.last (d' + 1)
        · subst hiL
          simp [h0neL.symm, hsv0]
        · simp [hi0, hiL, hv_ne0 i hi0]
    · obtain ⟨U', Uinv', g', hU'inv, hUinv'U, hg'pos, hU'v⟩ :=
        exists_unimodular_vec_to_last (fun j : Fin (d' + 1) => v j.succ) hv'
      let B := liftMatrix U'
      let Binv := liftMatrix Uinv'
      have hBBinv : B * Binv = 1 := by rw [liftMatrix_mul, hU'inv, liftMatrix_one]
      have hBinvB : Binv * B = 1 := by rw [liftMatrix_mul, hUinv'U, liftMatrix_one]
      have hBv : B.mulVec v = fun j : Fin (d' + 2) =>
          if j = 0 then v 0 else if j = Fin.last (d' + 1) then (g' : ℤ) else 0 := by
        rw [liftMatrix_mulVec, hU'v]
        funext j
        refine Fin.cases (by simp) (fun j' => ?_) j
        have hlast_eq : (j'.succ = Fin.last (d' + 1)) ↔ (j' = Fin.last d') := by
          simp [Fin.ext_iff]
        simp [Fin.succ_ne_zero, hlast_eq]
      obtain ⟨E, Einv, g, hEEinv, hEinvE, hg_pos, hEv⟩ :=
        unimodular_bezout_zero_last (d' := d') (v 0) hg'pos
      refine ⟨E * B, Binv * Einv, g, ?_, ?_, hg_pos, ?_⟩
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBBinv, Matrix.one_mul, hEEinv]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Einv, hEinvE, Matrix.one_mul, hBinvB]
      · rw [← Matrix.mulVec_mulVec, hBv]
        exact hEv

end UnimodularAction

end Cslib.Combinatorics.OrderedFieldConvexity
