/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian

import CslibFrontier.Foundations.GroupTheory.Perm.InvariantSign
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Chaiken's All-Minors Weighted Directed Matrix-Tree Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
all-`CommRing` formalization of Chaiken's (1982) all-minors weighted directed matrix-tree theorem
and its directed specializations over `Matrix.laplacian`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian`).

For single-root `W = U = {r}` on general vertex types, see
`CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree`
(`Cslib.ForMathlib.Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence`).

## Main definitions

* `finsetComplMinor`: square submatrix obtained by deleting equal-size row and column sets `W`, `U`.
* `IsRootedInForest`: `Prop`-valued structure characterizing spanning `W`-rooted directed
  in-forest parent functions on `Fin n`.
* `IsChaikenForest`: `Prop`-valued structure for Chaiken `(W, U)`-forests.
* `chaikenInversions`, `chaikenSign`, `forestArcWeight`: root-matching inversion count, exact
  Chaiken sign `∈ {-1, 1}`, and arc-weight monomial `∏_{i ∈ Wᶜ} w i (f i)`.
* `rootStepDist`: distance along parent pointers from a vertex to the root set `W`.

## Main results

* `chaiken_all_minors_matrix_tree`: **Chaiken's all-minors weighted directed matrix-tree theorem**
  over *every* commutative ring `R` (including `ℤ`, `ZMod 2`, `ZMod 4`, and `MvPolynomial`).
* `chaiken_principal_minor_inForest`: unsigned multi-root principal-minor specialization (`W = U`).
* `chaiken_single_cofactor`: Tutte single-root cofactor column-independence law.
* `chaiken_two_root_transfer_minor`: two-root electrical transfer-minor identity.

## Implementation notes

The proof expands `det (w.laplacian|_{Wᶜ × Uᶜ})` multilinearily by rows over all parent functions
`f` fixing `W`, separating each weight monomial `forestArcWeight w W f` from a pure integer
determinant `(basisDiffMinorInt W U hWU f).det` so the result holds over every `CommRing R` via
`Int.cast` without dividing by `2`. Non-rooted parent functions contain a directed cycle outside
`W`, giving a vanishing row combination. Rooted parent functions are bordered by an identity block
on `W × U` and right-multiplied by a unit-determinant reachability matrix `E` (whose determinant
is evaluated directly via `Matrix.det_eq_prod_diag_of_weight` using `n - rootStepDist W f i`),
collapsing the determinant to the root-matching permutation matrix times the bordering permutation
sign.

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators
open Cslib.ForMathlib.Equiv.Perm (sign_eq_prod_inversions)

universe u

/-- The `(n - W.card) × (n - W.card)` submatrix of `M` obtained by deleting row set `W` and
column set `U` (`W.card = U.card`), keeping `Wᶜ` and `Uᶜ` in canonical increasing `Fin n` order. -/
@[expose] def finsetComplMinor {R : Type u} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) R :=
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  M.submatrix (Wᶜ.orderEmbOfFin rfl) (Uᶜ.orderEmbOfFin hcompl)

/-- `f : Fin n → Fin n` is a spanning `W`-rooted in-forest: `f` fixes every `r ∈ W`, moves every
`i ∉ W` to a parent `f i ≠ i`, and reaches `W` within `n` steps from every vertex (`f^[n] i ∈ W`
is the unique root of `i`'s component). -/
structure IsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  /-- Every root `r ∈ W` is a fixed point of `f`. -/
  fixed_on_roots : ∀ r ∈ W, f r = r
  /-- Every non-root `i ∉ W` has a distinct parent `f i ≠ i`. -/
  ne_self_of_notMem : ∀ i : Fin n, i ∉ W → f i ≠ i
  /-- Iterating `f` `n` times sends every vertex into the root set `W`. -/
  iterate_mem : ∀ i : Fin n, f^[n] i ∈ W

/-- Computable decidability instance for `IsRootedInForest`. -/
instance instDecidableIsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsRootedInForest W f) :=
  decidable_of_iff
    ((∀ r ∈ W, f r = r) ∧ (∀ i : Fin n, i ∉ W → f i ≠ i) ∧ ∀ i : Fin n, f^[n] i ∈ W)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- `f : Fin n → Fin n` is a Chaiken `(W, U)`-forest: a spanning `W`-rooted in-forest for which
`f^[n]` maps `U` surjectively onto `W` (`U.image (f^[n]) = W`). When `W.card = U.card`, this
surjection is bijective, so every `W`-rooted tree component contains a unique vertex of `U`. -/
structure IsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  /-- `f` is a spanning `W`-rooted in-forest. -/
  isRootedInForest : IsRootedInForest W f
  /-- The root map `f^[n]` sends `U` onto `W`. -/
  image_iterate_eq : U.image (f^[n]) = W

/-- Computable decidability instance for `IsChaikenForest`. -/
instance instDecidableIsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsChaikenForest W U f) :=
  decidable_of_iff (IsRootedInForest W f ∧ U.image (f^[n]) = W)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Number of root-matching inversions `{(u₁, u₂) ∈ U × U | u₁ < u₂ ∧ f^[n] u₂ < f^[n] u₁}`. -/
@[expose] def chaikenInversions {n : ℕ} (U : Finset (Fin n)) (f : Fin n → Fin n) : ℕ :=
  ((U ×ˢ U).filter fun p : Fin n × Fin n => p.fst < p.snd ∧ f^[n] p.snd < f^[n] p.fst).card

/-- Exact Chaiken sign `(-1) ^ (∑_{w ∈ W} w + ∑_{u ∈ U} u + chaikenInversions U f) ∈ {-1, 1}`. -/
@[expose] def chaikenSign {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) : ℤ :=
  (-1 : ℤ) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val) + chaikenInversions U f)

/-- Arc-weight monomial `∏_{i ∈ Wᶜ} w i (f i)` of a `W`-rooted in-forest `f`. -/
@[expose] def forestArcWeight {R : Type u} [CommRing R] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) R) (W : Finset (Fin n)) (f : Fin n → Fin n) : R :=
  ∏ i ∈ Wᶜ, w i (f i)

/-- Number of initial steps `< n` along `f` from `i` that remain outside the root set `W`. For a
`W`-rooted in-forest `f`, this equals the exact distance from `i` to its unique root in `W`. -/
@[expose] def rootStepDist {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) : ℕ :=
  ((Finset.range n).filter fun s => f^[s] i ∉ W).card

/-- In a `W`-rooted in-forest, a vertex and its parent share the same root
`f^[n] (f i) = f^[n] i`. -/
theorem IsRootedInForest.iterate_step {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) (i : Fin n) :
    f^[n] (f i) = f^[n] i := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    hf.fixed_on_roots _ (hf.iterate_mem i)]

/-- Roots in `W` have distance `0` to `W`. -/
theorem rootStepDist_zero_of_mem {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {r : Fin n} (hr : r ∈ W) :
    rootStepDist W f r = 0 := by
  simp [rootStepDist, Function.iterate_fixed (hf.fixed_on_roots _ hr), hr]

private theorem sum_range_iterate_add {M : Type*} [AddCommMonoid M] {α : Type*}
    (f : α → α) (g : α → M) (n : ℕ) (i : α) :
    (∑ s ∈ Finset.range n, g (f^[s] i)) + g (f^[n] i) =
      (∑ s ∈ Finset.range n, g (f^[s] (f i))) + g i := by
  rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]

/-- Stepping from a non-root `i ∉ W` to its parent `f i` decreases `rootStepDist` by `1`. -/
theorem rootStepDist_step {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {i : Fin n} (hi : i ∉ W) :
    rootStepDist W f (f i) + 1 = rootStepDist W f i := by
  have h := sum_range_iterate_add f (fun x => if x ∉ W then 1 else 0) n i
  rw [ite_eq_right (not_not.mpr (hf.iterate_mem i)), ite_eq_left hi, add_zero] at h
  simpa only [rootStepDist, Finset.card_filter] using h.symm

/-! #### Private helpers for Chaiken's all-minors determinant theorem -/

private theorem orderEmbOfFin_symm_val {α : Type _} [LinearOrder α] (S : Finset α) {k : ℕ}
    (hk : S.card = k) {x : α} (hx : x ∈ S) :
    S.orderEmbOfFin hk ((S.orderIsoOfFin hk).symm ⟨x, hx⟩) = x := by
  change ((S.orderIsoOfFin hk) ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)).val = x
  rw [(S.orderIsoOfFin hk).apply_symm_apply]

private def basisDiffMinorInt {n : ℕ} (W U : Finset (Fin n)) (hWU : W.card = U.card)
    (f : Fin n → Fin n) : Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) ℤ :=
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  let rEmb := Wᶜ.orderEmbOfFin rfl
  let cEmb := Uᶜ.orderEmbOfFin hcompl
  Matrix.of fun a b =>
    (if rEmb a = cEmb b then 1 else 0) - (if f (rEmb a) = cEmb b then 1 else 0)

private theorem det_finsetComplMinor_eq_sum_validParent {R : Type u} [CommRing R] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) R) (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    (finsetComplMinor w.laplacian W U hWU).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => ∀ r ∈ W, f r = r),
        ((basisDiffMinorInt W U hWU f).det : R) * forestArcWeight w W f := by
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  set rEmb := Wᶜ.orderEmbOfFin rfl
  set cEmb := Uᶜ.orderEmbOfFin hcompl
  let rowTerm (a : Fin Wᶜ.card) (v : Fin n) : Fin Wᶜ.card → R :=
    w (rEmb a) v • fun b =>
      (if rEmb a = cEmb b then (1 : R) else 0) - (if v = cEmb b then 1 else 0)
  have hmat : finsetComplMinor w.laplacian W U hWU =
      Matrix.of fun a => ∑ v : Fin n, rowTerm a v := by
    ext a b
    simp only [finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply,
      Matrix.of_apply, Finset.sum_apply, rowTerm, Pi.smul_apply, smul_eq_mul,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rEmb, cEmb]
    split_ifs <;> simp
  let toParent (g : Fin Wᶜ.card → Fin n) (i : Fin n) : Fin n :=
    if hi : i ∈ Wᶜ then g ((Wᶜ.orderIsoOfFin rfl).symm ⟨i, hi⟩) else i
  have htoParent_rEmb (g : Fin Wᶜ.card → Fin n) (a : Fin Wᶜ.card) :
      toParent g (rEmb a) = g a := by
    have hmem : rEmb a ∈ Wᶜ := Finset.orderEmbOfFin_mem Wᶜ rfl a
    simp only [toParent, dite_eq_left hmem]
    exact congrArg g ((Wᶜ.orderIsoOfFin rfl).symm_apply_apply a)
  rw [hmat]
  refine ((Matrix.detRowAlternating :
      (Fin Wᶜ.card → R) [⋀^Fin Wᶜ.card]→ₗ[R] R).toMultilinearMap.map_sum rowTerm).trans ?_
  refine Finset.sum_nbij toParent ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => by simp [toParent, hr]⟩
  · intro g₁ _ g₂ _ hfg
    funext a
    simpa only [htoParent_rEmb] using congrFun hfg (rEmb a)
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf
    refine ⟨fun a => f (rEmb a), Finset.mem_coe.mpr (Finset.mem_univ _), funext fun i => ?_⟩
    by_cases hi : i ∈ W
    · simp [toParent, hi, hf.right i hi]
    · have hi' : i ∈ Wᶜ := Finset.mem_compl.mpr hi
      simp only [toParent, dite_eq_left hi', rEmb, orderEmbOfFin_symm_val Wᶜ rfl hi']
  · intro g _
    dsimp only [rowTerm]
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
    congr 1
    · change (Matrix.of fun a b : Fin Wᶜ.card =>
          (if rEmb a = cEmb b then (1 : R) else 0) - (if g a = cEmb b then 1 else 0)).det = _
      rw [Int.cast_det]
      congr 1
      ext a b
      simp only [basisDiffMinorInt, Matrix.map_apply, Matrix.of_apply,
        Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      rw [show Wᶜ.orderEmbOfFin rfl a = rEmb a from rfl, htoParent_rEmb]
    · have hmap := Finset.prod_map Finset.univ rEmb.toEmbedding fun i => w i (toParent g i)
      rw [show Finset.univ.map rEmb.toEmbedding = Wᶜ from
        Finset.map_orderEmbOfFin_univ Wᶜ rfl] at hmap
      rw [forestArcWeight, hmap]
      exact Finset.prod_congr rfl fun a _ => by
        simp only [RingHom.id_apply, RelEmbedding.coe_toEmbedding, htoParent_rEmb]

private theorem det_basisDiffMinorInt_of_not_rooted {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) {f : Fin n → Fin n} (hfix : ∀ r ∈ W, f r = r)
    (hnot : ¬ ∀ i : Fin n, f^[n] i ∈ W) :
    (basisDiffMinorInt W U hWU f).det = 0 := by
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (n + 1) => f^[t.val] i₀) (by simp)
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  set c := f^[t₁.val] i₀
  set L := t₂.val - t₁.val
  have hL : 1 ≤ L := by omega
  have hcL : f^[L] c = c := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt), ← heq]
  let Cval : Finset (Fin n) := (Finset.range L).image (f^[·] c)
  have hc_mem : c ∈ Cval := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, rfl⟩
  have hC_sub : Cval ⊆ Wᶜ := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_compl]
    intro hmem
    have h1 : f^[L - s] (f^[s] c) = c := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hs)),
        hcL]
    have hcW : c ∈ W := (Function.iterate_fixed (hfix _ hmem) (L - s) ▸ h1) ▸ hmem
    have h2 : f^[n - t₁.val] c = f^[n] i₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt_succ t₁.isLt)]
    exact hi₀ ((Function.iterate_fixed (hfix _ hcW) (n - t₁.val) ▸ h2) ▸ hcW)
  have hfL : ∀ v ∈ Cval, f^[L] v = v := by
    intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcL]
  have hf_maps : Cval.image f ⊆ Cval := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_range] at hs
    rw [← Function.iterate_succ_apply' f s c]
    by_cases hsL : s + 1 < L
    · exact Finset.mem_image.mpr ⟨s + 1, Finset.mem_range.mpr hsL, rfl⟩
    · rw [show s.succ = L by omega, hcL]
      exact hc_mem
  have hf_inj : Set.InjOn f Cval := fun u hu v hv h => by
    rw [← hfL u hu, ← hfL v hv, ← Nat.sub_add_cancel hL,
      Function.iterate_succ_apply, Function.iterate_succ_apply, h]
  have hf_img : Cval.image f = Cval :=
    Finset.eq_of_subset_of_card_le hf_maps (by rw [Finset.card_image_of_injOn hf_inj])
  let rEmb := Wᶜ.orderEmbOfFin rfl
  let a₀ : Fin Wᶜ.card := (Wᶜ.orderIsoOfFin rfl).symm ⟨c, hC_sub hc_mem⟩
  let coeff (idx : Fin Wᶜ.card) : ℤ := if rEmb idx ∈ Cval then 1 else 0
  have hrow_sum : (∑ idx : Fin Wᶜ.card, coeff idx • basisDiffMinorInt W U hWU f idx) = 0 := by
    have hsum_eq (g : Fin n → ℤ) :
        (∑ idx : Fin Wᶜ.card, coeff idx * g (rEmb idx)) = ∑ v ∈ Cval, g v := by
      rw [← Finset.sum_image (f := fun v => (if v ∈ Cval then (1 : ℤ) else 0) * g v) (g := rEmb)
        (fun _ _ _ _ h => rEmb.injective h), Finset.image_orderEmbOfFin_univ]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hC_sub]
    funext col
    simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      basisDiffMinorInt, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsum_eq (fun v => if v = _ then (1 : ℤ) else 0),
      hsum_eq (fun v => if f v = _ then (1 : ℤ) else 0),
      ← Finset.sum_image (f := fun v => if v = _ then (1 : ℤ) else 0) (g := f) hf_inj,
      hf_img, sub_self]
  have hupd := Matrix.det_updateRow_sum (basisDiffMinorInt W U hWU f) a₀ coeff
  have hca₀ : coeff a₀ = 1 := by simp [coeff, rEmb, a₀, orderEmbOfFin_symm_val, hc_mem]
  rw [hrow_sum, hca₀, one_smul] at hupd
  exact hupd.symm.trans (Matrix.det_eq_zero_of_row_eq_zero a₀ fun _ => by simp)

private def complSumEquiv {n : ℕ} (S : Finset (Fin n)) {m k : ℕ}
    (hm : Sᶜ.card = m) (hk : S.card = k) : Fin m ⊕ Fin k ≃ Fin n where
  toFun := Sum.elim (Sᶜ.orderEmbOfFin hm) (S.orderEmbOfFin hk)
  invFun x :=
    if hx : x ∈ S then Sum.inr ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)
    else Sum.inl ((Sᶜ.orderIsoOfFin hm).symm ⟨x, Finset.mem_compl.mpr hx⟩)
  left_inv x := by
    cases x with
    | inl a =>
      have hnot : Sᶜ.orderEmbOfFin hm a ∉ S :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hm a)
      dsimp only [Sum.elim_inl]
      rw [dite_eq_right hnot]
      exact congrArg Sum.inl ((Sᶜ.orderIsoOfFin hm).symm_apply_apply a)
    | inr t =>
      have hmem : S.orderEmbOfFin hk t ∈ S := Finset.orderEmbOfFin_mem S hk t
      dsimp only [Sum.elim_inr]
      rw [dite_eq_left hmem]
      exact congrArg Sum.inr ((S.orderIsoOfFin hk).symm_apply_apply t)
  right_inv x := by
    dsimp only
    by_cases hx : x ∈ S
    · rw [dite_eq_left hx, Sum.elim_inr]
      exact orderEmbOfFin_symm_val S hk hx
    · rw [dite_eq_right hx, Sum.elim_inl]
      exact orderEmbOfFin_symm_val Sᶜ hm (Finset.mem_compl.mpr hx)

private theorem perm_sign_eq_pow_inversions {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
          p.fst < p.snd ∧ σ p.snd < σ p.fst).card := by
  rw [sign_eq_prod_inversions, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.filter_filter, Finset.univ_product_univ]

private theorem card_filter_prod_orderEmbOfFin {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k)
    (P : Fin n → Fin n → Prop) [DecidableRel P] :
    ((S ×ˢ S).filter fun p : Fin n × Fin n => P p.fst p.snd).card =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
        P (S.orderEmbOfFin hk p.fst) (S.orderEmbOfFin hk p.snd)).card := by
  refine (Finset.card_nbij
    (fun p : Fin k × Fin k => (S.orderEmbOfFin hk p.1, S.orderEmbOfFin hk p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp ⊢
    exact ⟨⟨Finset.orderEmbOfFin_mem S hk p.1, Finset.orderEmbOfFin_mem S hk p.2⟩, hp⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext ((S.orderEmbOfFin hk).injective (Prod.mk.inj h).1)
      ((S.orderEmbOfFin hk).injective (Prod.mk.inj h).2)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxy
    refine ⟨((S.orderIsoOfFin hk).symm ⟨x, hxy.1.1⟩, (S.orderIsoOfFin hk).symm ⟨y, hxy.1.2⟩), ?_,
      Prod.ext (orderEmbOfFin_symm_val S hk hxy.1.1) (orderEmbOfFin_symm_val S hk hxy.1.2)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [orderEmbOfFin_symm_val S hk hxy.1.1, orderEmbOfFin_symm_val S hk hxy.1.2]
    exact hxy.2

private theorem compl_cross_inversions_identity {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k) :
    ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card +
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.fst < p.snd).card +
      (∑ s ∈ S, s.val) + k = k * n := by
  have hper (s : Fin n) :
      (Sᶜ.filter (s < ·)).card + (S.filter (s < ·)).card + s.val + 1 = n := by
    have hunion : Sᶜ.filter (s < ·) ∪ S.filter (s < ·) = Finset.Ioi s := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Ioi]
      tauto
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_left),
      hunion, Fin.card_Ioi]
    omega
  have hsum := Finset.sum_congr (s₁ := S) rfl fun s _ => hper s
  simp only [Finset.sum_add_distrib, Finset.sum_const, hk, smul_eq_mul, mul_one] at hsum
  have hcross : (∑ s ∈ S, (Sᶜ.filter (s < ·)).card) =
      ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card := by
    simp only [Finset.card_filter, Finset.sum_product_right]
  have hself : (∑ s ∈ S, (S.filter (s < ·)).card) =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.fst < p.snd).card := by
    have hprod : (∑ s ∈ S, (S.filter (s < ·)).card) =
        ((S ×ˢ S).filter fun p : Fin n × Fin n => p.fst < p.snd).card := by
      simp only [Finset.card_filter, Finset.sum_product]
    rw [hprod, card_filter_prod_orderEmbOfFin S hk (· < ·)]
    simp only [(S.orderEmbOfFin hk).lt_iff_lt]
  omega

private theorem sign_complSumEquiv_trans_symm {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) (hcompl : Uᶜ.card = Wᶜ.card) :
    (Equiv.Perm.sign ((complSumEquiv W rfl rfl).symm.trans
        (complSumEquiv U hcompl hWU.symm)) : ℤ) =
      (-1 : ℤ) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val)) := by
  have hmk : Wᶜ.card + W.card = n := by rw [Finset.card_compl_add_card, Fintype.card_fin]
  let e₀ : Fin Wᶜ.card ⊕ Fin W.card ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let σS (S : Finset (Fin n)) (hm : Sᶜ.card = Wᶜ.card) (hk : S.card = W.card) :
      Equiv.Perm (Fin n) :=
    e₀.symm.trans (complSumEquiv S hm hk)
  have he₀_val (z : Fin Wᶜ.card ⊕ Fin W.card) :
      (e₀ z).val = Sum.elim (fun a => a.val) (fun t => Wᶜ.card + t.val) z := by
    rcases z with a | t <;> simp [e₀]
  have hsign_σ (S : Finset (Fin n)) (hm : Sᶜ.card = Wᶜ.card) (hk : S.card = W.card) :
      (Equiv.Perm.sign (σS S hm hk) : ℤ) =
        (-1 : ℤ) ^ ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card := by
    rw [perm_sign_eq_pow_inversions]
    congr 1
    set σ := σS S hm hk
    refine Finset.card_nbij' (fun p => (σ p.1, σ p.2)) (fun q => (σ.symm q.1, σ.symm q.2))
      ?_ ?_ (fun p _ => by simp) (fun q _ => by simp)
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      obtain ⟨x, rfl⟩ := e₀.surjective i
      obtain ⟨y, rfl⟩ := e₀.surjective j
      have hlt := Fin.lt_def.mp hp.1
      rw [he₀_val, he₀_val] at hlt
      rcases x with a | t <;> rcases y with b | s
      · have hmono := (Sᶜ.orderEmbOfFin hm).strictMono (Fin.lt_def.mpr hlt)
        simp only [σ, σS, Equiv.trans_apply, Equiv.symm_apply_apply, complSumEquiv,
          Equiv.coe_fn_mk, Sum.elim_inl] at hp
        exact absurd hmono (not_lt.mpr hp.2.le)
      · exact ⟨⟨by simp [σ, σS, complSumEquiv], by simp [σ, σS, complSumEquiv]⟩, hp.2⟩
      · dsimp only [Sum.elim_inr, Sum.elim_inl] at hlt
        omega
      · dsimp only [Sum.elim_inr] at hlt
        have hts : t < s := Fin.lt_def.mpr (by omega)
        have hmono := (S.orderEmbOfFin hk).strictMono hts
        simp only [σ, σS, Equiv.trans_apply, Equiv.symm_apply_apply, complSumEquiv,
          Equiv.coe_fn_mk, Sum.elim_inr] at hp
        exact absurd hmono (not_lt.mpr hp.2.le)
    · rintro ⟨c, s⟩ hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Equiv.apply_symm_apply] at hq ⊢
      refine ⟨Fin.lt_def.mpr ?_, hq.2⟩
      have hc : c ∉ S := Finset.mem_compl.mp hq.1.1
      have h1 : (σ.symm c).val < Wᶜ.card := by
        simp [σ, σS, complSumEquiv, dite_eq_right hc, e₀]
      have h2 : Wᶜ.card ≤ (σ.symm s).val := by
        simp [σ, σS, complSumEquiv, dite_eq_left hq.1.2, e₀]
      omega
  have hrel : (complSumEquiv W rfl rfl).symm.trans (complSumEquiv U hcompl hWU.symm) =
      σS U hcompl hWU.symm * (σS W rfl rfl)⁻¹ := by
    ext x
    simp [σS, Equiv.Perm.inv_def]
  rw [hrel, map_mul, Equiv.Perm.sign_inv, Units.val_mul,
    hsign_σ U hcompl hWU.symm, hsign_σ W rfl rfl, ← pow_add]
  have hW_id := compl_cross_inversions_identity W rfl
  have hU_id := compl_cross_inversions_identity U hWU.symm
  rw [neg_one_pow_eq_pow_mod_two, eq_comm, neg_one_pow_eq_pow_mod_two, eq_comm]
  congr 1
  omega

private theorem det_basisDiffMinorInt_of_rooted {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) {f : Fin n → Fin n} (hf : IsRootedInForest W f) :
    (basisDiffMinorInt W U hWU f).det =
      if U.image (f^[n]) = W then chaikenSign W U f else 0 := by
  have hcompl : Uᶜ.card = Wᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hWU]
  set rEmb := Wᶜ.orderEmbOfFin rfl
  set wEmb := W.orderEmbOfFin rfl
  set uEmb := U.orderEmbOfFin hWU.symm with huEmb_def
  let eW := complSumEquiv W rfl rfl
  let eU := complSumEquiv U hcompl hWU.symm
  -- Phase 1: Prove `B * E = 1` and `B.det = 1`, hence `E.det = 1`.
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - if i ∉ W ∧ f i = j then 1 else 0
  let E : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j ∈ W then (if f^[n] i = j then 1 else 0)
    else ∑ s ∈ Finset.range n, if f^[s] i = j then 1 else 0
  have hB_det : B.det = 1 := by
    rw [Matrix.det_eq_prod_diag_of_weight B (fun i => n - rootStepDist W f i)]
    · exact Finset.prod_eq_one fun i _ => by
        by_cases hi : i ∈ W <;> simp [B, hi, hf.ne_self_of_notMem]
    · intro i j hij hBij
      have ⟨hi, hfj⟩ : i ∉ W ∧ f i = j := by simpa [B, hij] using hBij
      have hstep := hfj ▸ rootStepDist_step hf hi
      have hle : rootStepDist W f i ≤ n :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      omega
  have hBE : B * E = 1 := by
    ext i j
    by_cases hi : i ∈ W
    · rw [show (B * E) i j = E i j by simp [Matrix.mul_apply, B, hi], Matrix.one_apply]
      by_cases hj : j ∈ W
      · simp [E, hj, Function.iterate_fixed (hf.fixed_on_roots _ hi)]
      · simp [E, hj, Function.iterate_fixed (hf.fixed_on_roots _ hi),
          show i ≠ j from fun h => hj (h ▸ hi)]
    · rw [show (B * E) i j = E i j - E (f i) j by
        simp [Matrix.mul_apply, B, hi, sub_mul, Finset.sum_sub_distrib], Matrix.one_apply]
      by_cases hj : j ∈ W
      · simp [E, hj, hf.iterate_step, show i ≠ j from fun h => hi (h ▸ hj)]
      · have h := sum_range_iterate_add f (fun x => if x = j then (1 : ℤ) else 0) n i
        rw [ite_eq_right fun (heq : f^[n] i = j) => hj (heq ▸ hf.iterate_mem i), add_zero] at h
        simp only [E, Matrix.of_apply, ite_eq_right hj, h, add_sub_cancel_left]
  -- Phase 2: Border `basisDiffMinorInt` and multiply by `E.submatrix eU eW`.
  let φ (t : Fin W.card) : Fin W.card :=
    (W.orderIsoOfFin rfl).symm ⟨f^[n] (uEmb t), hf.iterate_mem (uEmb t)⟩
  have hwEmb_φ (t : Fin W.card) : wEmb (φ t) = f^[n] (uEmb t) :=
    orderEmbOfFin_symm_val W rfl (hf.iterate_mem (uEmb t))
  let Mblk : Matrix (Fin Wᶜ.card ⊕ Fin W.card) (Fin Wᶜ.card ⊕ Fin W.card) ℤ :=
    Matrix.fromBlocks (basisDiffMinorInt W U hWU f) (B.submatrix rEmb uEmb) 0 1
  have hmul : Mblk * E.submatrix eU eW =
      Matrix.fromBlocks 1 0 (E.submatrix uEmb rEmb)
        ((1 : Matrix (Fin W.card) (Fin W.card) ℤ).submatrix φ id) := by
    ext x y
    rcases x with a | t
    · have ha : rEmb a ∉ W := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl a)
      rw [Matrix.mul_apply, show ∑ z, Mblk (Sum.inl a) z * (E.submatrix eU eW) z y =
          (B * E) (eW (Sum.inl a)) (eW y) by
        rw [Matrix.mul_apply]
        refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_)
          (Equiv.sum_comp eU (fun j => B (rEmb a) j * E j (eW y)))
        rcases z with b | s <;>
          simp [Mblk, basisDiffMinorInt, B, ha, eU, complSumEquiv, rEmb, uEmb], hBE]
      rcases y with b | s <;> simp [Matrix.one_apply]
    · rw [show (Mblk * E.submatrix eU eW) (Sum.inr t) y = E (uEmb t) (eW y) by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [Mblk, Matrix.one_apply, eU, complSumEquiv, uEmb]]
      rcases y with b | s
      · rfl
      · simp [E, eW, complSumEquiv, wEmb, Finset.orderEmbOfFin_mem W rfl s, ← hwEmb_φ,
          Matrix.one_apply]
  have hdet_P : (basisDiffMinorInt W U hWU f).det =
      (Equiv.Perm.sign (eW.symm.trans eU) : ℤ) *
        ((1 : Matrix (Fin W.card) (Fin W.card) ℤ).submatrix φ id).det := by
    have hEd : E.det = 1 := by simpa [hB_det, Matrix.det_mul] using congrArg Matrix.det hBE
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, show (E.submatrix eU eW).det = (Equiv.Perm.sign (eW.symm.trans eU) : ℤ) by
        simpa [Matrix.reindex_apply, hEd] using Matrix.det_reindex eU.symm eW.symm E,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      mul_one, one_mul] at h1
    rw [← h1, mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  -- Phase 3: Evaluate the root-matching determinant via `φ`.
  have himg_iff : U.image (f^[n]) = W ↔ Function.Injective φ := by
    have himg : U.image (f^[n]) = Finset.univ.image (wEmb ∘ φ) := by
      rw [← Finset.image_orderEmbOfFin_univ U hWU.symm, Finset.image_image]
      exact Finset.image_congr fun t _ => (hwEmb_φ t).symm
    rw [himg, ← wEmb.injective.of_comp_iff φ, ← Set.injOn_univ, ← Finset.coe_univ,
      ← Finset.card_image_iff, Finset.card_univ, Fintype.card_fin]
    exact ⟨fun h => by rw [h], fun h => Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun t _ => Finset.orderEmbOfFin_mem W rfl (φ t)) h.ge⟩
  rw [hdet_P]
  split_ifs with himg
  · let π : Equiv.Perm (Fin W.card) :=
      Equiv.ofBijective φ (Finite.injective_iff_bijective.mp (himg_iff.mp himg))
    rw [sign_complSumEquiv_trans_symm W U hWU hcompl,
      show ((1 : Matrix (Fin W.card) (Fin W.card) ℤ).submatrix φ id).det =
          ((1 : Matrix (Fin W.card) (Fin W.card) ℤ).submatrix π id).det from rfl,
      Matrix.det_permute, Matrix.det_one, mul_one, Int.cast_id, perm_sign_eq_pow_inversions,
      chaikenSign, chaikenInversions, ← pow_add,
      card_filter_prod_orderEmbOfFin U hWU.symm (fun x y => x < y ∧ f^[n] y < f^[n] x)]
    refine congrArg (fun k => (-1 : ℤ) ^ (_ + k)) (congrArg Finset.card ?_)
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      π, Equiv.ofBijective_apply, ← huEmb_def, uEmb.lt_iff_lt, ← wEmb.lt_iff_lt, hwEmb_φ]
  · obtain ⟨t₁, t₂, hφ_eq, hne⟩ : ∃ t₁ t₂, φ t₁ = φ t₂ ∧ t₁ ≠ t₂ := by
      simpa [Function.Injective] using mt himg_iff.mpr himg
    rw [Matrix.det_zero_of_row_eq hne (funext fun s => by
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hφ_eq]), mul_zero]

private theorem neg_one_pow_mul_chaikenSign {R : Type u} [CommRing R] {n : ℕ}
    (W U : Finset (Fin n)) (f : Fin n → Fin n) :
    ((-1 : R) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val))) * (chaikenSign W U f : R) =
      (-1 : R) ^ chaikenInversions U f := by
  rw [chaikenSign, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, ← add_assoc,
    ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! #### Chaiken's all-minors theorem and directed specializations -/

section AllMinorsTheorems

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **Chaiken's All-Minors Weighted Directed Matrix-Tree Theorem (1982):** over *every*
commutative ring `R` (including `ℤ`, `ZMod 2`, `ZMod 4`, and `MvPolynomial`), for any
`W, U : Finset (Fin n)` with `W.card = U.card`, `det (w.laplacian|_{Wᶜ × Uᶜ})` equals the
Chaiken-signed weight sum over all `(W, U)`-forests. -/
theorem chaiken_all_minors_matrix_tree
    (w : Matrix (Fin n) (Fin n) R) (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    (finsetComplMinor w.laplacian W U hWU).det =
      ∑ f ∈ Finset.univ.filter (IsChaikenForest W U),
        (chaikenSign W U f : R) * forestArcWeight w W f := by
  rw [det_finsetComplMinor_eq_sum_validParent w W U hWU]
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => ∀ r ∈ W, f r = r),
      ((basisDiffMinorInt W U hWU f).det : R) * forestArcWeight w W f =
        if IsChaikenForest W U f then (chaikenSign W U f : R) * forestArcWeight w W f else 0 := by
    intro f hf
    have hfix : ∀ r ∈ W, f r = r := (Finset.mem_filter.mp hf).right
    by_cases hroot : ∀ i : Fin n, f^[n] i ∈ W
    · have hrf : IsRootedInForest W f :=
        ⟨hfix, fun i hi hfi => hi (Function.iterate_fixed hfi n ▸ hroot i), hroot⟩
      rw [det_basisDiffMinorInt_of_rooted W U hWU hrf]
      split_ifs with himg hcf hcf
      · rfl
      · exact absurd ⟨hrf, himg⟩ hcf
      · exact absurd hcf.image_iterate_eq himg
      · simp
    · have hncf : ¬ IsChaikenForest W U f := fun h => hroot h.isRootedInForest.iterate_mem
      rw [det_basisDiffMinorInt_of_not_rooted W U hWU hfix hroot, ite_eq_right hncf,
        Int.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hf => hf.isRootedInForest.fixed_on_roots

/-- **Chaiken's Principal-Minor `W`-Rooted Spanning In-Forest Theorem:** when `W = U`, every
`W`-rooted in-forest is a `(W, W)`-forest with `chaikenSign W W f = 1`, so
`det (w.laplacian|_{Wᶜ × Wᶜ})` is the unsigned weight sum over all spanning `W`-rooted
in-forests. -/
theorem chaiken_principal_minor_inForest
    (w : Matrix (Fin n) (Fin n) R) (W : Finset (Fin n)) :
    (finsetComplMinor w.laplacian W W rfl).det =
      ∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight w W f := by
  rw [chaiken_all_minors_matrix_tree w W W rfl]
  have hfilt : Finset.univ.filter (IsChaikenForest W W) =
      Finset.univ.filter (IsRootedInForest W) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.isRootedInForest, fun hf => ⟨hf, ?_⟩⟩
    exact (Finset.image_congr fun r hr =>
      Function.iterate_fixed (hf.fixed_on_roots _ hr) n).trans Finset.image_id
  rw [hfilt]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hrf := (Finset.mem_filter.mp hf).right
  have hinv : chaikenInversions W f = 0 := by
    rw [chaikenInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    rw [Function.iterate_fixed (hrf.fixed_on_roots _ hab.1) n,
      Function.iterate_fixed (hrf.fixed_on_roots _ hab.2) n]
    exact fun h => Nat.lt_asymm h.1 h.2
  have hsign : (chaikenSign W W f : R) = 1 := by
    simpa [← two_mul, pow_mul, hinv] using neg_one_pow_mul_chaikenSign (R := R) W W f
  rw [hsign, one_mul]

/-- **Cofactor column-independence (Tutte single-root cofactor law):** for any `r u : Fin n`,
`(-1) ^ (r + u) * det (w.laplacian|_{\{r\}ᶜ × \{u\}ᶜ})` equals the `{r}`-rooted in-arborescence
sum. -/
theorem chaiken_single_cofactor
    (w : Matrix (Fin n) (Fin n) R) (r u : Fin n) :
    ((-1 : R) ^ (r.val + u.val)) *
        (finsetComplMinor w.laplacian {r} {u}
          (by simp only [Finset.card_singleton])).det =
      ∑ f ∈ Finset.univ.filter (IsRootedInForest {r}), forestArcWeight w {r} f := by
  rw [chaiken_all_minors_matrix_tree w {r} {u} (by simp only [Finset.card_singleton]),
    Finset.mul_sum]
  have hfilt : Finset.univ.filter (IsChaikenForest {r} {u}) =
      Finset.univ.filter (IsRootedInForest {r}) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.isRootedInForest, fun hf => ⟨hf, by
      rw [Finset.image_singleton, Finset.mem_singleton.mp (hf.iterate_mem u)]⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hinv : chaikenInversions {u} f = 0 := by
    simp [chaikenInversions]
  have hsign := neg_one_pow_mul_chaikenSign (R := R) {r} {u} f
  simp only [Finset.sum_singleton, hinv, pow_zero] at hsign
  rw [← mul_assoc, hsign, one_mul]

/-- **Two-root electrical transfer-minor identity:** for `r₁ < r₂` and `u₁ < u₂` in `Fin n`,
`(-1) ^ (r₁ + r₂ + u₁ + u₂) * det (w.laplacian|_{\{r₁, r₂\}ᶜ × \{u₁, u₂\}ᶜ})` equals the weight
sum of `{r₁, r₂}`-rooted in-forests routing `(u₁ ↦ r₁, u₂ ↦ r₂)` minus those routing
`(u₁ ↦ r₂, u₂ ↦ r₁)`. -/
theorem chaiken_two_root_transfer_minor
    (w : Matrix (Fin n) (Fin n) R) {r₁ r₂ u₁ u₂ : Fin n} (hr : r₁ < r₂) (hu : u₁ < u₂) :
    ((-1 : R) ^ (r₁.val + r₂.val + u₁.val + u₂.val)) *
        (finsetComplMinor w.laplacian {r₁, r₂} {u₁, u₂}
          (by rw [Finset.card_pair hr.ne, Finset.card_pair hu.ne])).det =
      (∑ f ∈ Finset.univ.filter (fun f =>
          IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₁ ∧ f^[n] u₂ = r₂),
        forestArcWeight w {r₁, r₂} f) -
      (∑ f ∈ Finset.univ.filter (fun f =>
          IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₂ ∧ f^[n] u₂ = r₁),
        forestArcWeight w {r₁, r₂} f) := by
  rw [chaiken_all_minors_matrix_tree w {r₁, r₂} {u₁, u₂}
    (by rw [Finset.card_pair hr.ne, Finset.card_pair hu.ne]), Finset.mul_sum]
  set Fpos := Finset.univ.filter fun f : Fin n → Fin n =>
    IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₁ ∧ f^[n] u₂ = r₂
  set Fneg := Finset.univ.filter fun f : Fin n → Fin n =>
    IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₂ ∧ f^[n] u₂ = r₁
  have hdisj : Disjoint Fpos Fneg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hr.ne (h1.2.1.symm.trans h2.2.1)
  have hunion : Finset.univ.filter (IsChaikenForest {r₁, r₂} {u₁, u₂}) = Fpos ∪ Fneg := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fpos, Fneg]
    refine ⟨fun ⟨hrf, himg⟩ => ?_, ?_⟩
    · have h1 : r₁ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) :=
        himg.symm ▸ Finset.mem_insert_self r₁ {r₂}
      have h2 : r₂ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) :=
        himg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      grind
    · rintro (⟨hrf, h1, h2⟩ | ⟨hrf, h1, h2⟩) <;>
        exact ⟨hrf, by simp [Finset.image_insert, Finset.image_singleton, h1, h2, Finset.pair_comm]⟩
  have hterm (f : Fin n → Fin n) :
      ((-1 : R) ^ (r₁.val + r₂.val + u₁.val + u₂.val)) *
          ((chaikenSign {r₁, r₂} {u₁, u₂} f : R) * forestArcWeight w {r₁, r₂} f) =
        ((-1 : R) ^ chaikenInversions {u₁, u₂} f) * forestArcWeight w {r₁, r₂} f := by
    have hS : (∑ w ∈ ({r₁, r₂} : Finset (Fin n)), w.val) +
        (∑ u ∈ ({u₁, u₂} : Finset (Fin n)), u.val) = r₁.val + r₂.val + u₁.val + u₂.val := by
      rw [Finset.sum_pair hr.ne, Finset.sum_pair hu.ne]
      omega
    rw [← mul_assoc, ← hS, neg_one_pow_mul_chaikenSign]
  have hinv (f : Fin n → Fin n) :
      chaikenInversions {u₁, u₂} f = if f^[n] u₂ < f^[n] u₁ then 1 else 0 := by
    rw [chaikenInversions]
    split_ifs with hlt
    · rw [show (({u₁, u₂} : Finset (Fin n)) ×ˢ {u₁, u₂}).filter
          (fun p => p.1 < p.2 ∧ f^[n] p.2 < f^[n] p.1) = {(u₁, u₂)} by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        grind, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab
      grind
  rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f hf => ?_)
    (Finset.sum_congr rfl fun f hf => ?_)
  · simp only [Fpos, Finset.mem_filter] at hf
    rw [hterm, hinv, hf.2.2.1, hf.2.2.2, ite_eq_right hr.not_gt, pow_zero, one_mul]
  · simp only [Fneg, Finset.mem_filter] at hf
    rw [hterm, hinv, hf.2.2.1, hf.2.2.2, ite_eq_left hr, pow_one, neg_one_mul]

end AllMinorsTheorems

end Cslib.Combinatorics.ChaikenAndPrufer
