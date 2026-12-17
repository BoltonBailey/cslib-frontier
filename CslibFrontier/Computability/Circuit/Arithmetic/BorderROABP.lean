/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.AnyOrder
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABP
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Unrestricted-pole-order, unrestricted-layer-degree border ROABPs

This module proves **zero-blowup debordering**, **quasipolynomial black-box hitting sets**, and
**characteristic-free `2 ^ (n / 2)` (`2 ^ Ω(√N)`) any-order exponential lower bounds** for
unrestricted-pole-order, unrestricted-layer-degree border read-once oblivious algebraic branching
programs (`IsBorderROABPInOrder`, `IsBorderROABP`, `IsAnyOrderBorderROABP` over `K⸨X⸩`):

1. **Hankel-rank reconstruction and zero-blowup debordering (`roabpHankel`,
   `rank_roabpHankel_le_of_isBorderROABPInOrder`,
   `exists_exact_roabp_of_rank_roabpHankel_le`, `isBorderROABPInOrder_of_eq_roabpProd`,
   `exists_exact_roabp_of_isBorderROABPInOrder`, `isBorderROABP_iff_isROABP`,
   `isAnyOrderBorderROABP_iff_isAnyOrderROABP`):**
   Every polynomial `f : MvPolynomial (Fin n) K` with `∀ i, f.degreeOf i ≤ δ` approximated by a
   border `ROABP` of width `w` over `K⸨X⸩` (with **no** bound on Laurent pole order or `K⸨X⸩`-layer
   degrees) has split Hankel matrices `roabpHankel` of rank at most `w` over `K⸨X⸩` and therefore
   over `K` via `Approximates.exists_powerSeries_eq` and
   `Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries` (in `PowerSeriesHensel`).
   Transferring these Hankel matrices to `nisanMatrix` of a homogeneous degree-`l.length`
   non-commutative polynomial and applying `NoncommABP.exists_width_eq_rank` reconstructs an
   *exact* `ROABP` over `K` of width at most `w` in the same variable order `l` and layer degrees
   at most `δ` (`exists_exact_roabp_of_rank_roabpHankel_le`).
2. **Border hitting set (`isHittingSet_roabpHittingSet_border`):** Over any `[CharZero F]`,
   `roabpHittingSet F n w δ` hits every nonzero `f` with `∀ i, f.degreeOf i ≤ δ` and
   `IsBorderROABP w f`.
3. **Characteristic-free `2 ^ (n / 2)` any-order border lower bound
   (`two_pow_half_le_width_of_isBorderROABP`):** Any split of an exact `ROABP` whose specialization
   projects onto a `k`-edge matching polynomial `∏ r : Fin k, (1 + X (a r) * X (b r))` across the
   split forces width at least `2 ^ k`; in particular, for every field `K` (including
   `𝔽₂ = ZMod 2`) and every `n : ℕ`, the `N(n) = n + n * (n - 1) / 2`-variable polynomial
   `borderROABPHardPoly K n = ∏_{i < j} (1 + Y_{i, j} * X_i * X_j)` requires border `ROABP` width
   at least `2 ^ (n / 2)` in **every** variable order, **every** pole order, and **every**
   approximating layer degree.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative]
* [M. A. Forbes, A. Shpilka, *Quasipolynomial identity testing of non-commutative and read-once
  oblivious algebraic branching programs*][ForbesShpilka2013]
* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015]
-/

public section

open scoped LaurentSeries Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial FreeAlgebra

universe u

/-- `f : MvPolynomial (Fin n) K` is approximated in order `l` by a border `ROABP` of width `w`
over `K⸨X⸩` (with **unrestricted** pole order and **unrestricted** layer degrees). -/
@[expose] def IsBorderROABPInOrder {K : Type u} [Field K] {n : ℕ}
    (w : ℕ) (l : List (Fin n)) (f : MvPolynomial (Fin n) K) : Prop :=
  l.Nodup ∧ ∃ (M : Fin n → Matrix (Fin w) (Fin w) K⸨X⸩[X]) (s t : Fin w),
    Approximates (roabpProd M l s t) f

/-- `f` is approximated in some variable order by a border `ROABP` of width `w` (unrestricted pole
order and unrestricted layer degree). -/
@[expose] def IsBorderROABP {K : Type u} [Field K] {n : ℕ}
    (w : ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ l : List (Fin n), IsBorderROABPInOrder w l f

/-- `f` is approximated in **every** full variable order by a border `ROABP` of width `w`
(unrestricted pole order and unrestricted layer degree). -/
@[expose] def IsAnyOrderBorderROABP {K : Type u} [Field K] {n : ℕ}
    (w : ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ l : List (Fin n), l.Nodup → (∀ i, i ∈ l) → IsBorderROABPInOrder w l f

/-! ### Hankel matrix encoding along a variable list and zero-blowup debordering -/

private theorem sum_single_apply_eq {n m : ℕ} (g : Fin m → Fin n) (hg : Function.Injective g)
    (e : Fin m → ℕ) (r : Fin m) :
    (∑ s : Fin m, Finsupp.single (g s) (e s)) (g r) = e r := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hne
    rw [Finsupp.single_eq_of_ne (fun h => hne (hg h.symm))]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private theorem sum_single_apply_notMem {n m : ℕ} (g : Fin m → Fin n) (e : Fin m → ℕ)
    {i : Fin n} (hi : ∀ s : Fin m, g s ≠ i) :
    (∑ s : Fin m, Finsupp.single (g s) (e s)) i = 0 := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun s _ => Finsupp.single_eq_of_ne (hi s).symm

private noncomputable def tupleMonom {n δ : ℕ} (l : List (Fin n))
    (e : Fin l.length → Fin (δ + 1)) : Fin n →₀ ℕ :=
  ∑ r : Fin l.length, Finsupp.single (l.get r) (e r).val

private theorem tupleMonom_apply_get {n δ : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (e : Fin l.length → Fin (δ + 1)) (r : Fin l.length) :
    tupleMonom l e (l.get r) = (e r).val :=
  sum_single_apply_eq l.get (List.nodup_iff_injective_get.1 hl) (fun s => (e s).val) r

private theorem tupleMonom_apply_notMem {n δ : ℕ} {l : List (Fin n)}
    (e : Fin l.length → Fin (δ + 1)) {i : Fin n} (hi : i ∉ l) :
    tupleMonom l e i = 0 :=
  sum_single_apply_notMem l.get (fun s => (e s).val) fun s h => hi (h ▸ List.get_mem _ s)

private noncomputable def prefMonom {n δ : ℕ} (l : List (Fin n)) {k : ℕ} (hk : k ≤ l.length)
    (u : Fin k → Fin (δ + 1)) : Fin n →₀ ℕ :=
  ∑ r : Fin k, Finsupp.single (l.get (r.castLE hk)) (u r).val

private noncomputable def sufMonom {n δ : ℕ} (l : List (Fin n)) (k : ℕ)
    (v : Fin (l.length - k) → Fin (δ + 1)) : Fin n →₀ ℕ :=
  ∑ r : Fin (l.length - k), Finsupp.single (l.get ⟨k + r.val, by omega⟩) (v r).val

private def joinExps {L k δ : ℕ} (hk : k ≤ L) (u : Fin k → Fin (δ + 1))
    (v : Fin (L - k) → Fin (δ + 1)) : Fin L → Fin (δ + 1) :=
  fun r =>
    if h : r.val < k then u ⟨r.val, h⟩
    else v ⟨r.val - k, by omega⟩

private theorem prefMonom_add_sufMonom {n δ : ℕ} (l : List (Fin n)) {k : ℕ} (hk : k ≤ l.length)
    (u : Fin k → Fin (δ + 1)) (v : Fin (l.length - k) → Fin (δ + 1)) :
    prefMonom l hk u + sufMonom l k v = tupleMonom l (joinExps hk u v) := by
  classical
  have hsplit := Fin.sum_univ_add (a := k) (b := l.length - k)
    (fun r : Fin (k + (l.length - k)) =>
      Finsupp.single (l.get ⟨r.val, by omega⟩) (joinExps hk u v ⟨r.val, by omega⟩).val)
  have heqv : (∑ r : Fin l.length,
      Finsupp.single (l.get r) (joinExps hk u v r).val) =
      ∑ r : Fin (k + (l.length - k)),
        Finsupp.single (l.get ⟨r.val, by omega⟩) (joinExps hk u v ⟨r.val, by omega⟩).val :=
    Fintype.sum_equiv (finCongr (by omega : l.length = k + (l.length - k))) _ _ fun r => rfl
  rw [tupleMonom, heqv, hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [joinExps, r.isLt, Fin.castLE]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hge : ¬ (k + r.val < k) := by omega
    simp [joinExps, hge]

private theorem subMonom_mem_monomialsLE {n δ m : ℕ} {sub : List (Fin n)}
    (f : Fin m → Fin n) (hf : Function.Injective f) (hmem : ∀ s, f s ∈ sub)
    (w : Fin m → Fin (δ + 1)) :
    (∑ s : Fin m, Finsupp.single (f s) (w s).val) ∈ monomialsLE sub δ := by
  refine mem_monomialsLE.2 ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases h : ∃ r : Fin m, f r = i
    · obtain ⟨r, rfl⟩ := h
      rw [sum_single_apply_eq f hf (fun s => (w s).val) r]
      omega
    · rw [sum_single_apply_notMem f (fun s => (w s).val) (fun s heq => h ⟨s, heq⟩)]
      exact Nat.zero_le _
  · exact sum_single_apply_notMem f (fun s => (w s).val) fun s heq => hi (heq ▸ hmem s)

private theorem prefMonom_mem_monomialsLE {n δ : ℕ} {l : List (Fin n)} (hl : l.Nodup) {k : ℕ}
    (hk : k ≤ l.length) (u : Fin k → Fin (δ + 1)) :
    prefMonom l hk u ∈ monomialsLE (l.take k) δ :=
  subMonom_mem_monomialsLE (fun r : Fin k => l.get (r.castLE hk))
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.1 hl) h)))
    (fun s => List.mem_take_iff_getElem.2 ⟨s.val, by simp [hk], rfl⟩) u

private theorem sufMonom_mem_monomialsLE {n δ : ℕ} {l : List (Fin n)} (hl : l.Nodup) {k : ℕ}
    (hk : k ≤ l.length) (v : Fin (l.length - k) → Fin (δ + 1)) :
    sufMonom l k v ∈ monomialsLE (l.drop k) δ :=
  subMonom_mem_monomialsLE (fun r : Fin (l.length - k) => l.get ⟨k + r.val, by omega⟩)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.1 hl) h)))
    (fun s => List.mem_drop_iff_getElem.2 ⟨s.val, by have := s.isLt; omega, rfl⟩) v

/-- The split Hankel matrix of `g` along the variable list `l` at position `k ≤ l.length` for
individual degree cutoff `δ`, whose `(u, v)`-entry is the coefficient in `g` of the concatenated
exponent tuple on `l`. -/
noncomputable def roabpHankel {L : Type*} [CommSemiring L] {n : ℕ}
    (l : List (Fin n)) {k : ℕ} (hk : k ≤ l.length) (δ : ℕ) (g : MvPolynomial (Fin n) L) :
    Matrix (Fin k → Fin (δ + 1)) (Fin (l.length - k) → Fin (δ + 1)) L :=
  Matrix.of fun u v => g.coeff (tupleMonom l (joinExps hk u v))

private theorem rank_roabpHankel_roabpProd_le {L : Type*} [Field L] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) L[X]) {l : List (Fin n)} (hl : l.Nodup)
    {k : ℕ} (hk : k ≤ l.length) (δ : ℕ) (s t : Fin w) :
    (roabpHankel l hk δ (roabpProd M l s t)).rank ≤ w := by
  have hdisj : (l.take k).Disjoint (l.drop k) := by
    have hl' := hl
    rw [← List.take_append_drop k l] at hl'
    exact List.disjoint_iff_ne.2 (List.nodup_append.1 hl').2.2
  let P : Matrix (Fin k → Fin (δ + 1)) (Fin w) L :=
    Matrix.of fun u q => segmentCoeff M (l.take k) (prefMonom l hk u) s q
  let S : Matrix (Fin w) (Fin (l.length - k) → Fin (δ + 1)) L :=
    Matrix.of fun q v => segmentCoeff M (l.drop k) (sufMonom l k v) q t
  have hfac : roabpHankel l hk δ (roabpProd M l s t) = P * S := by
    ext u v
    rw [roabpHankel, Matrix.of_apply,
      coeff_roabpProd M hl _ (fun _ hi => tupleMonom_apply_notMem _ hi) s t,
      ← prefMonom_add_sufMonom l hk u v]
    change segmentCoeff M l (prefMonom l hk u + sufMonom l k v) s t = (P * S) u v
    conv_lhs => enter [2]; rw [← List.take_append_drop k l]
    rw [segmentCoeff_append_add M hdisj (prefMonom_mem_monomialsLE hl hk u)
      (sufMonom_mem_monomialsLE hl hk v), Matrix.mul_apply]
    rfl
  rw [hfac]
  exact (Matrix.rank_mul_le_left P S).trans
    ((Matrix.rank_le_card_width P).trans (Fintype.card_fin w).le)

private theorem rank_roabpHankel_le_of_approximates {K : Type u} [Field K] {n : ℕ}
    {l : List (Fin n)} {k : ℕ} (hk : k ≤ l.length) (δ : ℕ)
    {Q : MvPolynomial (Fin n) K⸨X⸩} {f : MvPolynomial (Fin n) K} (hQ : Approximates Q f) :
    (roabpHankel l hk δ f).rank ≤ (roabpHankel l hk δ Q).rank := by
  obtain ⟨Qps, hQps, hfps⟩ := hQ.exists_powerSeries_eq
  have hf_eq : (roabpHankel l hk δ Qps).map PowerSeries.constantCoeff = roabpHankel l hk δ f := by
    ext u v
    simp only [Matrix.map_apply, roabpHankel, Matrix.of_apply, ← hfps, MvPolynomial.coeff_map]
  have hQ_eq : (roabpHankel l hk δ Qps).map (HahnSeries.ofPowerSeries ℤ K) =
      roabpHankel l hk δ Q := by
    ext u v
    simp only [Matrix.map_apply, roabpHankel, Matrix.of_apply, ← hQps, MvPolynomial.coeff_map]
  rw [← hf_eq, ← hQ_eq]
  exact Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries (roabpHankel l hk δ Qps)

/-- Every split Hankel matrix of a polynomial `g` satisfying `IsBorderROABPInOrder w l g` has
rank at most `w` (for any individual degree cutoff `δ`). -/
theorem rank_roabpHankel_le_of_isBorderROABPInOrder {K : Type u} [Field K] {n w : ℕ}
    {l : List (Fin n)} {k : ℕ} (hk : k ≤ l.length) (δ : ℕ)
    {g : MvPolynomial (Fin n) K} (hborder : IsBorderROABPInOrder w l g) :
    (roabpHankel l hk δ g).rank ≤ w := by
  obtain ⟨hl, M, s, t, happrox⟩ := hborder
  exact (rank_roabpHankel_le_of_approximates hk δ happrox).trans
    (rank_roabpHankel_roabpProd_le M hl hk δ s t)

private theorem joinExps_ofFn {L k δ : ℕ} (hk : k ≤ L) (u : Fin k → Fin (δ + 1))
    (v : Fin (L - k) → Fin (δ + 1)) :
    FreeMonoid.ofFn u * FreeMonoid.ofFn v =
      FreeMonoid.ofFn (joinExps hk u v) := by
  apply FreeMonoid.ext
  rw [FreeMonoid.toList_mul]
  simp only [FreeMonoid.ofFn, FreeMonoid.toList_ofList]
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, joinExps]

private noncomputable def noncommLift {K : Type u} [Field K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) : FreeAlgebra K (Fin (δ + 1)) :=
  ∑ e : Fin l.length → Fin (δ + 1),
    f.coeff (tupleMonom l e) • FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofFn e)

private theorem coeff_noncommLift {K : Type u} [Field K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) (e : Fin l.length → Fin (δ + 1)) :
    coeff (FreeMonoid.ofFn e) (noncommLift (δ := δ) l f) = f.coeff (tupleMonom l e) := by
  classical
  simp only [noncommLift, map_sum, map_smul, coeff_lift_ι, smul_eq_mul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    have hne' : FreeMonoid.ofFn e' ≠ FreeMonoid.ofFn e := fun h =>
      hne (List.ofFn_injective (congrArg FreeMonoid.toList h))
    rw [Finsupp.single_eq_of_ne hne'.symm, mul_zero]
  · intro he
    exact absurd (Finset.mem_univ e) he

private theorem isHomogeneous_noncommLift {K : Type u} [Field K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) :
    (noncommLift (δ := δ) l f).IsHomogeneous l.length :=
  IsHomogeneous.sum _ _ fun e _ => IsHomogeneous.smul _ <| by
    simpa [FreeMonoid.length_ofFn] using isHomogeneous_lift_ι (R := K) (FreeMonoid.ofFn e)

private theorem noncommLift_ne_zero {K : Type u} [Field K] {n δ : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) {f : MvPolynomial (Fin n) K}
    (hf0 : f ≠ 0) (hsupp : f.support ⊆ monomialsLE l δ) :
    noncommLift (δ := δ) l f ≠ 0 := by
  classical
  obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.2 hf0
  obtain ⟨hμ_le, hzero⟩ := mem_monomialsLE.1 (hsupp hμ)
  let e : Fin l.length → Fin (δ + 1) :=
    fun r => ⟨μ (l.get r), Nat.lt_succ_of_le (hμ_le (l.get r))⟩
  have hmeq : tupleMonom l e = μ := by
    ext i
    by_cases hi : i ∈ l
    · obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hi
      rw [tupleMonom_apply_get hl]
    · rw [tupleMonom_apply_notMem _ hi, hzero i hi]
  intro h0
  have h := congrArg (coeff (FreeMonoid.ofFn e)) h0
  rw [coeff_noncommLift, hmeq, map_zero] at h
  exact MvPolynomial.mem_support_iff.1 hμ h

private noncomputable def roabpMatricesOfNoncommABP {K : Type u} [Field K] {n w δ : ℕ}
    (l : List (Fin n)) (A₀ : NoncommABP K (Fin (δ + 1)) l.length) :
    Fin n → Matrix (Fin w) (Fin w) K[X] :=
  let padW (k : ℕ) (e : Fin (δ + 1)) : Matrix (Fin w) (Fin w) K := Matrix.of fun r c =>
    if hr : r.val < A₀.width k then
      if hc : c.val < A₀.width (k + 1) then A₀.weight k e ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0
  Function.extend l.get
    (fun k : Fin l.length => Matrix.of fun r c =>
      ∑ e : Fin (δ + 1), Polynomial.C (padW k.val e r c) * Polynomial.X ^ e.val)
    (fun _ => 1)

private theorem natDegree_roabpMatricesOfNoncommABP_le {K : Type u} [Field K] {n w δ : ℕ}
    (l : List (Fin n)) (A₀ : NoncommABP K (Fin (δ + 1)) l.length)
    (i : Fin n) (r c : Fin w) :
    (roabpMatricesOfNoncommABP (w := w) l A₀ i r c).natDegree ≤ δ := by
  classical
  rw [roabpMatricesOfNoncommABP, Function.extend_def]
  split_ifs
  · rw [Matrix.of_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp only [Matrix.one_apply]
    split_ifs <;> simp

private theorem layerCoeff_roabpMatricesOfNoncommABP {K : Type u} [Field K] {n w δ : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) (A₀ : NoncommABP K (Fin (δ + 1)) l.length)
    (k : Fin l.length) (e : Fin (δ + 1)) (r c : Fin w) :
    layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) (l.get k) e.val r c =
      if hr : r.val < A₀.width k.val then
        if hc : c.val < A₀.width (k.val + 1) then A₀.weight k.val e ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else 0
      else 0 := by
  classical
  dsimp only [layerCoeff, Matrix.map_apply, roabpMatricesOfNoncommABP]
  rw [(List.nodup_iff_injective_get.1 hl).extend_apply, Matrix.of_apply,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single e]
  · simp only [ite_true, mul_one, Matrix.of_apply]
  · intro e' _ hne
    have hne' : e'.val ≠ e.val := fun h => hne (Fin.ext h)
    rw [ite_eq_right hne'.symm, mul_zero]
  · intro he
    exact absurd (Finset.mem_univ e) he

private theorem prefixProd_roabpMatricesOfNoncommABP {K : Type u} [Field K] {n w δ : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) (hw : 0 < w)
    (A₀ : NoncommABP K (Fin (δ + 1)) l.length)
    (hA₀_le : ∀ k : ℕ, k ≤ l.length → A₀.width k ≤ w) :
    ∀ (k : ℕ) (hk : k ≤ l.length) (u : Fin k → Fin (δ + 1)) (c : Fin w),
      ((l.take k).map fun i =>
        layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) i (prefMonom l hk u i)).prod
        ⟨0, hw⟩ c =
      if hc : c.val < A₀.width k then
        coeff (FreeMonoid.ofFn u) (A₀.pre k ⟨c.val, hc⟩)
      else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk u c
    have hwid : A₀.width 0 = 1 := A₀.width_zero
    simp only [List.take_zero, List.map_nil, List.prod_nil]
    by_cases hc0 : c = ⟨0, hw⟩
    · subst hc0
      rw [Matrix.one_apply_eq]
      have h0lt : (⟨0, hw⟩ : Fin w).val < A₀.width 0 := by rw [hwid]; exact Nat.zero_lt_one
      rw [dite_eq_left_of_eq_true (eq_true h0lt), A₀.pre_zero, FreeMonoid.ofFn_zero,
        FreeAlgebra.coeff_one, Finsupp.single_eq_same]
    · rw [Matrix.one_apply_ne (Ne.symm hc0)]
      have hnot : ¬ c.val < A₀.width 0 := fun hlt => by
        rw [hwid] at hlt
        exact hc0 (Fin.ext (by simp only; omega))
      exact (dite_eq_right_iff.2 fun h => absurd h hnot).symm
  | succ k ih =>
    intro hk u c
    have htake_eq : l.take (k + 1) = l.take k ++ [l.get ⟨k, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      rfl
    have hinj_take :
        Function.Injective (fun r : Fin k => l.get (r.castLE (by omega : k ≤ l.length))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.1 hl) h))
    have hinj_succ : Function.Injective (fun r : Fin (k + 1) => l.get (r.castLE hk)) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.1 hl) h))
    have hmap_pref :
        (l.take k).map
          (fun i => layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) i (prefMonom l hk u i)) =
        (l.take k).map (fun i =>
          layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) i
            (prefMonom l (by omega) (Fin.init u) i)) := by
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hi
      congr 1
      have heq1 : prefMonom l hk u (l.get ⟨j, by omega⟩) = (u ⟨j, by omega⟩).val :=
        sum_single_apply_eq _ hinj_succ (fun s => (u s).val) ⟨j, by omega⟩
      have heq2 : prefMonom l (by omega) (Fin.init u) (l.get ⟨j, by omega⟩) =
          (u ⟨j, by omega⟩).val :=
        sum_single_apply_eq _ hinj_take (fun s => (Fin.init u s).val) ⟨j, by omega⟩
      simpa only [List.get_eq_getElem] using heq1.trans heq2.symm
    have hlast_exp : prefMonom l hk u (l.get ⟨k, by omega⟩) = (u (Fin.last k)).val :=
      sum_single_apply_eq _ hinj_succ (fun s => (u s).val) (Fin.last k)
    rw [htake_eq, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Matrix.mul_apply, hmap_pref]
    simp_rw [ih (by omega) (Fin.init u), hlast_exp,
      layerCoeff_roabpMatricesOfNoncommABP hl A₀ ⟨k, by omega⟩ (u (Fin.last k))]
    split_ifs with hc
    · conv_rhs => rw [← Fin.snoc_init_self u, FreeMonoid.ofFn_snoc, A₀.coeff_pre_succ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin w => b.val < A₀.width k)]
      conv_lhs => arg 2; rw [Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_filter.1 hb).2]]
      rw [add_zero]
      refine (Finset.sum_bij (fun (i : Fin (A₀.width k)) _ =>
          Fin.castLE (hA₀_le k (by omega)) i)
        (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.castLE_injective _ h)
        (fun b hb => ⟨⟨b.val, (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [i.isLt])).symm
    · exact Finset.sum_eq_zero fun b _ => by by_cases hb : b.val < A₀.width k <;> simp [hb]

/-- **Hankel-rank-to-`ROABP` reconstruction along a nonempty variable list:** if
`f : MvPolynomial (Fin n) K` is supported on `monomialsLE l δ` for a nodup nonempty list `l`,
`0 < w`, and every split Hankel matrix `roabpHankel l hk δ f` has rank at most `w`, then `f` is
computed *exactly* over `K` in order `l` by an `ROABP` of width `w` and layer degrees at most
`δ`. -/
theorem exists_exact_roabp_of_rank_roabpHankel_le {K : Type u} [Field K] {n w δ : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) (hl_ne : l ≠ []) (hw : 0 < w)
    {f : MvPolynomial (Fin n) K} (hsupp : f.support ⊆ monomialsLE l δ)
    (hrank : ∀ (k : ℕ) (hk : k ≤ l.length), (roabpHankel l hk δ f).rank ≤ w) :
    ∃ (M₀ : Fin n → Matrix (Fin w) (Fin w) K[X]) (s₀ t₀ : Fin w),
      (∀ i s t, (M₀ i s t).natDegree ≤ δ) ∧ f = roabpProd M₀ l s₀ t₀ := by
  classical
  have hl_pos : 0 < l.length := List.length_pos_iff.2 hl_ne
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, ⟨0, hw⟩, ⟨0, hw⟩, fun _ _ _ => by simp, ?_⟩
    obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_length_pos hl_pos
    simp [roabpProd]
  · let fFA := noncommLift (δ := δ) l f
    obtain ⟨A₀, hA₀_poly, hA₀_w⟩ := NoncommABP.exists_width_eq_rank
      (isHomogeneous_noncommLift l f) (noncommLift_ne_zero hl hf0 hsupp) (Nat.ne_of_gt hl_pos)
    have hA₀_le : ∀ k : ℕ, k ≤ l.length → A₀.width k ≤ w := fun k hk => by
      rw [hA₀_w k (l.length - k) (by omega)]
      have hmat : nisanMatrix k (l.length - k) fFA = roabpHankel l hk δ f := by
        ext u v
        rw [nisanMatrix_apply, joinExps_ofFn hk u v, coeff_noncommLift, roabpHankel,
          Matrix.of_apply]
      rw [hmat]
      exact hrank k hk
    let M₀ := roabpMatricesOfNoncommABP (w := w) l A₀
    refine ⟨M₀, ⟨0, hw⟩, ⟨0, hw⟩, natDegree_roabpMatricesOfNoncommABP_le l A₀, ?_⟩
    apply MvPolynomial.ext
    intro μ
    by_cases hmem : μ ∈ monomialsLE l δ
    · obtain ⟨hμ_le, hnot⟩ := mem_monomialsLE.1 hmem
      let e : Fin l.length → Fin (δ + 1) := fun r => ⟨μ (l.get r), Nat.lt_succ_of_le (hμ_le _)⟩
      have hmeq : tupleMonom l e = μ := by
        ext i
        by_cases hi : i ∈ l
        · obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hi
          rw [tupleMonom_apply_get hl]
        · rw [tupleMonom_apply_notMem _ hi, hnot i hi]
      rw [← hmeq, coeff_roabpProd M₀ hl _ (fun _ hi => tupleMonom_apply_notMem _ hi)]
      have hfull := prefixProd_roabpMatricesOfNoncommABP hl hw A₀ hA₀_le l.length le_rfl e ⟨0, hw⟩
      rw [List.take_length, show prefMonom l le_rfl e = tupleMonom l e by
        simp [prefMonom, tupleMonom]] at hfull
      have h0_lt : (⟨0, hw⟩ : Fin w).val < A₀.width l.length := by
        rw [A₀.width_deg]; exact Nat.zero_lt_one
      change f.coeff (tupleMonom l e) =
        (l.map fun i => layerCoeff M₀ i (tupleMonom l e i)).prod ⟨0, hw⟩ ⟨0, hw⟩
      rw [hfull, dite_eq_left_of_eq_true (eq_true h0_lt)]
      have hpoly_eq : coeff (FreeMonoid.ofFn e) (A₀.pre l.length ⟨0, h0_lt⟩) =
          coeff (FreeMonoid.ofFn e) A₀.polynomial := by
        simp only [NoncommABP.polynomial]
        rw [Fintype.sum_eq_single (⟨0, h0_lt⟩ : Fin (A₀.width l.length))]
        intro j hj
        exact absurd (Fin.ext (by have := j.isLt; have := A₀.width_deg; omega)) hj
      rw [hpoly_eq, hA₀_poly, coeff_noncommLift]
    · rw [MvPolynomial.notMem_support_iff.1 fun h => hmem (hsupp h)]
      by_cases hnot : ∃ i ∉ l, μ i ≠ 0
      · obtain ⟨i, hi, hμ⟩ := hnot
        rw [coeff_roabpProd_eq_zero M₀ l hi hμ]
      · push Not at hnot
        have hbig : ∃ r : Fin l.length, δ < μ (l.get r) := by
          by_contra! hle
          refine hmem (mem_monomialsLE.2 ⟨fun i => ?_, hnot⟩)
          by_cases hi : i ∈ l
          · obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hi
            exact hle r
          · rw [hnot i hi]
            exact Nat.zero_le _
        obtain ⟨r, hr⟩ := hbig
        rw [coeff_roabpProd M₀ hl μ hnot ⟨0, hw⟩ ⟨0, hw⟩]
        have hzero_mat : layerCoeff M₀ (l.get r) (μ (l.get r)) = 0 := by
          ext a b
          simp only [layerCoeff, Matrix.map_apply, Matrix.zero_apply]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            ((natDegree_roabpMatricesOfNoncommABP_le l A₀ _ a b).trans_lt hr)
        rw [List.prod_eq_zero (List.mem_map.2 ⟨l.get r, List.get_mem l r, hzero_mat⟩),
          Matrix.zero_apply]

/-- **Zero-blowup fixed-order `ROABP` debordering:** if `f : MvPolynomial (Fin n) K` satisfies
`∀ i, f.degreeOf i ≤ δ` and `IsBorderROABPInOrder w l f` (arbitrary pole order and arbitrary layer
degrees over `K⸨X⸩`), then `f` is computed *exactly* over `K` in the **same** order `l` by an
`ROABP` of width at most `w` and layer degrees at most `δ`. -/
theorem exists_exact_roabp_of_isBorderROABPInOrder {K : Type u} [Field K] {n w δ : ℕ}
    {l : List (Fin n)} {f : MvPolynomial (Fin n) K} (hdeg : ∀ i, f.degreeOf i ≤ δ)
    (hborder : IsBorderROABPInOrder w l f) :
    ∃ (M₀ : Fin n → Matrix (Fin w) (Fin w) K[X]) (s₀ t₀ : Fin w),
      (∀ i s t, (M₀ i s t).natDegree ≤ δ) ∧ f = roabpProd M₀ l s₀ t₀ := by
  have ⟨hl, M, s, t, happrox⟩ := hborder
  by_cases hl_nil : l = []
  · subst hl_nil
    refine ⟨0, s, t, fun _ _ _ => by simp, ?_⟩
    apply MvPolynomial.ext
    intro μ
    by_cases hst : s = t
    · subst hst
      rw [roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply_eq]
      have hc := happrox μ 0 le_rfl
      simp only [roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply_eq, ite_true] at hc
      rw [← hc, MvPolynomial.coeff_one (R := K), MvPolynomial.coeff_one (R := K⸨X⸩)]
      split_ifs <;> simp
    · rw [roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply_ne hst]
      have hc := happrox μ 0 le_rfl
      simp only [roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply_ne hst, ite_true] at hc
      rw [← hc]
      simp
  · have hsupp : f.support ⊆ monomialsLE l δ := fun μ hμ => by
      refine mem_monomialsLE.2 ⟨fun i => (MvPolynomial.monomial_le_degreeOf i hμ).trans (hdeg i),
        fun i hi => ?_⟩
      by_contra hnz
      have hc := happrox μ 0 le_rfl
      simp only [ite_true] at hc
      rw [coeff_roabpProd_eq_zero M l hi hnz s t, HahnSeries.coeff_zero] at hc
      exact MvPolynomial.mem_support_iff.1 hμ hc.symm
    exact exists_exact_roabp_of_rank_roabpHankel_le hl hl_nil (Fin.pos s) hsupp
      fun _ hk => rank_roabpHankel_le_of_isBorderROABPInOrder hk δ hborder

private theorem roabpProd_map_C {K : Type u} [Field K] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) K[X]) (l : List (Fin n)) (s t : Fin w) :
    roabpProd (fun i => (M i).map (Polynomial.mapRingHom (HahnSeries.C : K →+* K⸨X⸩))) l s t =
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (roabpProd M l s t) := by
  let φ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K⸨X⸩ :=
    MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩)
  have hC : φ.comp (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) =
      (MvPolynomial.C : K⸨X⸩ →+* MvPolynomial (Fin n) K⸨X⸩).comp HahnSeries.C :=
    RingHom.ext fun a => MvPolynomial.map_C _ a
  have hmat : φ.mapMatrix (roabpProd M l) = roabpProd (fun i =>
        (M i).map (Polynomial.mapRingHom (HahnSeries.C : K →+* K⸨X⸩))) l := by
    rw [roabpProd, roabpProd, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    refine Matrix.ext fun r c => ?_
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Polynomial.aeval_def, Polynomial.hom_eval₂, hC, algebraMap_eq]
    rw [show φ (X i) = X i from MvPolynomial.map_X _ i, Polynomial.coe_mapRingHom,
      Polynomial.eval₂_map]
  exact (congrFun (congrFun hmat s) t).symm

/-- Every exact `ROABP` over `K` in order `l` embeds via constant Laurent series as a border
`ROABP` of the same width in order `l`. -/
theorem isBorderROABPInOrder_of_eq_roabpProd {K : Type u} [Field K] {n w : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) (M : Fin n → Matrix (Fin w) (Fin w) K[X])
    (s t : Fin w) {f : MvPolynomial (Fin n) K} (hf : f = roabpProd M l s t) :
    IsBorderROABPInOrder w l f := by
  subst hf
  refine ⟨hl, fun i => (M i).map (Polynomial.mapRingHom (HahnSeries.C : K →+* K⸨X⸩)), s, t, ?_⟩
  rw [roabpProd_map_C M l s t]
  exact approximates_map_C _

/-- Characterization: `IsBorderROABP w f ↔ IsROABP w δ f` whenever `∀ i, f.degreeOf i ≤ δ`. -/
theorem isBorderROABP_iff_isROABP {K : Type u} [Field K] {n w δ : ℕ}
    {f : MvPolynomial (Fin n) K} (hdeg : ∀ i, f.degreeOf i ≤ δ) :
    IsBorderROABP w f ↔ IsROABP w δ f := by
  constructor
  · rintro ⟨l, hborder⟩
    obtain ⟨M₀, s₀, t₀, hM₀, hf⟩ := exists_exact_roabp_of_isBorderROABPInOrder hdeg hborder
    exact ⟨l, M₀, s₀, t₀, hborder.1, hM₀, hf⟩
  · rintro ⟨l, M, s, t, hl, -, hf⟩
    exact ⟨l, isBorderROABPInOrder_of_eq_roabpProd hl M s t hf⟩

/-- **Zero-blowup any-order `ROABP` debordering:** `IsAnyOrderBorderROABP w f ↔ IsAnyOrderROABP w f`
over every field `K` (unrestricted pole order and unrestricted approximating layer degree). -/
theorem isAnyOrderBorderROABP_iff_isAnyOrderROABP {K : Type u} [Field K] {n w : ℕ}
    {f : MvPolynomial (Fin n) K} :
    IsAnyOrderBorderROABP w f ↔ IsAnyOrderROABP w f := by
  constructor
  · intro hf l hl hfull
    obtain ⟨M₀, s₀, t₀, -, hfeq⟩ := exists_exact_roabp_of_isBorderROABPInOrder
      (fun i => MvPolynomial.degreeOf_le_totalDegree f i) (hf l hl hfull)
    exact ⟨M₀, s₀, t₀, hfeq⟩
  · intro hf l hl hfull
    obtain ⟨M, s, t, hfeq⟩ := hf l hl hfull
    exact isBorderROABPInOrder_of_eq_roabpProd hl M s t hfeq

/-- **Quasipolynomial hitting set for unrestricted-pole-order, unrestricted-layer-degree border
`ROABP`:** in characteristic zero, `roabpHittingSet F n w δ` hits every nonzero `f` with
`∀ i, f.degreeOf i ≤ δ` and `IsBorderROABP w f`. -/
theorem isHittingSet_roabpHittingSet_border (F : Type u) [Field F] [CharZero F]
    (n w δ : ℕ) :
    IsHittingSet (roabpHittingSet F n w δ)
      {f : MvPolynomial (Fin n) F | (∀ i, f.degreeOf i ≤ δ) ∧ IsBorderROABP w f} := by
  intro f ⟨hdeg, hborder⟩ hf0
  exact isHittingSet_roabpHittingSet f ((isBorderROABP_iff_isROABP hdeg).1 hborder) hf0

/-- **Polynomial-size hitting set for multilinear any-order border `ROABP`:** in characteristic
zero, `anyOrderHittingSet F n w` hits every nonzero multilinear polynomial with
`IsAnyOrderBorderROABP w f`. -/
theorem isHittingSet_anyOrderHittingSet_border_roabp (F : Type u) [Field F] [CharZero F]
    (n w : ℕ) :
    IsHittingSet (anyOrderHittingSet F n w)
      {f : MvPolynomial (Fin n) F | (∀ i, f.degreeOf i ≤ 1) ∧ IsAnyOrderBorderROABP w f} :=
  fun f ⟨hdeg, hborder⟩ =>
    isHittingSet_anyOrderHittingSet_roabp f
      ⟨hdeg, isAnyOrderBorderROABP_iff_isAnyOrderROABP.1 hborder⟩

/-! ### Characteristic-free `2 ^ (n / 2)` (`2 ^ Ω(√N)`) any-order border lower bound -/

/-- Number of variables `N(n) = n + n * (n - 1) / 2` for `borderROABPHardPoly K n`. -/
@[expose] def borderROABPVarCount (n : ℕ) : ℕ := n + n * (n - 1) / 2

/-- The `i`-th `X`-variable index in `Fin (borderROABPVarCount n)`. -/
@[expose] def borderROABPXVar (n : ℕ) (i : Fin n) : Fin (borderROABPVarCount n) :=
  ⟨i.val, by dsimp [borderROABPVarCount]; omega⟩

private theorem pairIdx_lt {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    i + j * (j - 1) / 2 < n * (n - 1) / 2 := by
  have hj1 : 1 ≤ j := by omega
  have hmul_eq : (j + 1) * j = 2 * j + j * (j - 1) := by
    have hsub : (j - 1) + 1 = j := by omega
    nlinarith
  have hdiv_eq : j + j * (j - 1) / 2 = (j + 1) * j / 2 := by
    rw [hmul_eq, Nat.mul_add_div (by decide : 0 < 2)]
  have hle : (j + 1) * j / 2 ≤ n * (n - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  omega

/-- The `Y_{p.1, p.2}`-variable index in `Fin (borderROABPVarCount n)` for `p.1 < p.2`. -/
@[expose] def borderROABPYVar (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    Fin (borderROABPVarCount n) :=
  let pair := p.val
  let i := pair.1
  let j := pair.2
  ⟨n + (i.val + j.val * (j.val - 1) / 2), by
    exact Nat.add_lt_add_left (pairIdx_lt p.property j.isLt) n⟩

private theorem borderROABPXVar_injective (n : ℕ) :
    Function.Injective (borderROABPXVar n) := fun a b h =>
  Fin.ext (by simpa [borderROABPXVar] using congrArg Fin.val h)

private theorem borderROABPYVar_injective (n : ℕ) :
    Function.Injective (borderROABPYVar n) := by
  intro p q h
  have hv : p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 =
      q.val.1.val + q.val.2.val * (q.val.2.val - 1) / 2 := by
    have hv0 := congrArg Fin.val h
    simp only [borderROABPYVar] at hv0
    omega
  have hp2 : p.val.2 = q.val.2 := by
    by_contra hne
    have hlt_or : p.val.2.val < q.val.2.val ∨ q.val.2.val < p.val.2.val :=
      lt_or_gt_of_ne fun hval => hne (Fin.ext hval)
    rcases hlt_or with hlt | hlt
    · have h1 : p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 <
          q.val.2.val * (q.val.2.val - 1) / 2 :=
        pairIdx_lt p.property hlt
      omega
    · have h2 : q.val.1.val + q.val.2.val * (q.val.2.val - 1) / 2 <
          p.val.2.val * (p.val.2.val - 1) / 2 :=
        pairIdx_lt q.property hlt
      omega
  have hp1 : p.val.1 = q.val.1 := by
    apply Fin.ext
    rw [hp2] at hv
    omega
  exact Subtype.ext (Prod.ext hp1 hp2)

private theorem borderROABPXVar_ne_yVar (n : ℕ) (i : Fin n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    borderROABPXVar n i ≠ borderROABPYVar n p := fun h => by
  have hv := congrArg Fin.val h
  simp only [borderROABPXVar, borderROABPYVar] at hv
  omega

/-- The explicit `N(n)`-variable multilinear polynomial
`∏_{i < j} (1 + Y_{i, j} * X_i * X_j)` requiring any-order border `ROABP` width `≥ 2 ^ (n / 2)`
(`2 ^ Ω(√N)`) over every field `K` (including `ZMod 2`). -/
@[expose] noncomputable def borderROABPHardPoly (K : Type u) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (borderROABPVarCount n)) K :=
  ∏ p : {p : Fin n × Fin n // p.1 < p.2},
    let pair := p.val
    (1 + X (borderROABPYVar n p) * X (borderROABPXVar n pair.1) * X (borderROABPXVar n pair.2))

/-- Splitting `l.filterMap f` at `k ≤ (l.filterMap f).length` lifts to a split position
`m ≤ l.length` in `l` whose prefix and suffix map under `filterMap f` to `(l.filterMap f).take k`
and `(l.filterMap f).drop k`. -/
private theorem exists_take_drop_filterMap {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (k : ℕ), k ≤ (l.filterMap f).length →
      ∃ m ≤ l.length, (l.take m).filterMap f = (l.filterMap f).take k ∧
        (l.drop m).filterMap f = (l.filterMap f).drop k
  | [], k, hk => by
    have hk0 : k = 0 := Nat.le_zero.1
      (by simpa only [List.filterMap_nil, List.length_nil] using hk)
    subst hk0
    exact ⟨0, le_rfl, by simp, by simp⟩
  | x :: xs, 0, _ => ⟨0, Nat.zero_le _, by simp, by simp⟩
  | x :: xs, k + 1, hk => by
    cases hfx : f x with
    | none =>
      have hk' : k + 1 ≤ (xs.filterMap f).length := by
        simpa only [List.filterMap_cons, hfx] using hk
      obtain ⟨m, hm, ht, hd⟩ := exists_take_drop_filterMap f xs (k + 1) hk'
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_, ?_⟩
      · simp [List.take_succ_cons, hfx, ht]
      · simp [List.drop_succ_cons, hfx, hd]
    | some y =>
      have hk' : k ≤ (xs.filterMap f).length := Nat.le_of_succ_le_succ
        (by simpa only [List.filterMap_cons, hfx, List.length_cons] using hk)
      obtain ⟨m, hm, ht, hd⟩ := exists_take_drop_filterMap f xs k hk'
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_, ?_⟩
      · simp [List.take_succ_cons, hfx, ht]
      · simp [List.drop_succ_cons, hfx, hd]

private theorem coeff_mul_of_mem_supported {K : Type u} [Field K] {n : ℕ}
    {S : Set (Fin n)} {f g : MvPolynomial (Fin n) K}
    (hf : f ∈ supported K S) (hg : g ∈ supported K Sᶜ)
    {μ₁ μ₂ : Fin n →₀ ℕ} (hμ₁ : ∀ i ∉ S, μ₁ i = 0) (hμ₂ : ∀ i ∈ S, μ₂ i = 0) :
    (f * g).coeff (μ₁ + μ₂) = f.coeff μ₁ * g.coeff μ₂ := by
  have hsup_f : ∀ d : Fin n →₀ ℕ, f.coeff d ≠ 0 → ∀ i ∉ S, d i = 0 := fun d hd i hi => by
    classical
    by_contra hne
    exact hi (mem_supported.1 hf (mem_coe.2 ((mem_vars_iff_mem_support i).2
      ⟨d, mem_support_iff.2 hd, Finsupp.mem_support_iff.2 hne⟩)))
  have hsup_g : ∀ d : Fin n →₀ ℕ, g.coeff d ≠ 0 → ∀ i ∈ S, d i = 0 := fun d hd i hi => by
    classical
    by_contra hne
    exact (Set.notMem_compl_iff.2 hi) (mem_supported.1 hg (mem_coe.2
      ((mem_vars_iff_mem_support i).2 ⟨d, mem_support_iff.2 hd, Finsupp.mem_support_iff.2 hne⟩)))
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (μ₁, μ₂)]
  · intro b hb hne
    have hb1 := HasAntidiagonal.mem_antidiagonal.1 hb
    by_cases hf0 : f.coeff b.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff b.2 = 0
      · simp [hg0]
      · exfalso
        apply hne
        have heq1 : b.1 = μ₁ := Finsupp.ext fun i => by
          by_cases hi : i ∈ S
          · have hsum := congrArg (fun φ : Fin n →₀ ℕ => φ i) hb1
            simp only [FunLike.coe_add, Pi.add_apply] at hsum
            rw [hsup_g b.2 hg0 i hi, hμ₂ i hi, add_zero, add_zero] at hsum
            exact hsum
          · rw [hsup_f b.1 hf0 i hi, hμ₁ i hi]
        have heq2 : b.2 = μ₂ := Finsupp.ext fun i => by
          by_cases hi : i ∈ S
          · rw [hsup_g b.2 hg0 i hi, hμ₂ i hi]
          · have hsum := congrArg (fun φ : Fin n →₀ ℕ => φ i) hb1
            simp only [FunLike.coe_add, Pi.add_apply] at hsum
            rw [hsup_f b.1 hf0 i hi, hμ₁ i hi, zero_add, zero_add] at hsum
            exact hsum
        exact Prod.ext heq1 heq2
  · intro h
    rw [HasAntidiagonal.mem_antidiagonal] at h
    exact False.elim (h rfl)

private theorem finsupp_sum_single_apply_of_injective {n k : ℕ} {c : Fin k → Fin n}
    (hc : Function.Injective c) (S : Finset (Fin k)) (r₀ : Fin k) :
    (∑ r ∈ S, Finsupp.single (c r) (1 : ℕ)) (c r₀) = if r₀ ∈ S then 1 else 0 := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply]
  by_cases hr₀ : r₀ ∈ S
  · rw [ite_eq_left hr₀, Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne
      exact Finsupp.single_eq_of_ne fun h => hne (hc h.symm)
    · intro h; exact absurd hr₀ h
  · rw [ite_eq_right hr₀]
    refine Finset.sum_eq_zero fun r hr => ?_
    exact Finsupp.single_eq_of_ne fun h => hr₀ (hc h ▸ hr)

private theorem finsupp_sum_single_apply_eq_zero {n k : ℕ} (c : Fin k → Fin n)
    (S : Finset (Fin k)) {i : Fin n} (hi : ∀ r ∈ S, c r ≠ i) :
    (∑ r ∈ S, Finsupp.single (c r) (1 : ℕ)) i = 0 := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun r hr => Finsupp.single_eq_of_ne (hi r hr).symm

private theorem aeval_roabpProd_mem_supported {K : Type u} [Field K] {N n w : ℕ}
    (M : Fin N → Matrix (Fin w) (Fin w) K[X]) (sub : List (Fin N))
    (σ : Fin N → MvPolynomial (Fin n) K) (U : Set (Fin n))
    (hU : ∀ v ∈ sub, σ v ∈ supported K U) (s' t' : Fin w) :
    MvPolynomial.aeval σ (roabpProd M sub s' t') ∈ supported K U := by
  have hid : ∀ p ∈ supported K {v : Fin N | v ∈ sub}, MvPolynomial.aeval σ p ∈ supported K U := by
    intro p hp
    rw [MvPolynomial.supported] at hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      simpa only [MvPolynomial.aeval_X] using hU v hv
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact algebraMap_mem _ _
    | add p₁ p₂ _ _ hp₁ hp₂ =>
      rw [map_add]
      exact add_mem hp₁ hp₂
    | mul p₁ p₂ _ _ hp₁ hp₂ =>
      rw [map_mul]
      exact mul_mem hp₁ hp₂
  exact hid _ (roabpProd_mem_supported M sub (S := {v | v ∈ sub}) (fun _ h => h) s' t')

private theorem coeff_prod_one_add_mul_eq_ite {K : Type u} [Field K] {n k : ℕ}
    (SL : Set (Fin n)) (a b : Fin k → Fin n)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_SL : ∀ r : Fin k, a r ∈ SL) (hb_not_SL : ∀ r : Fin k, b r ∉ SL)
    (u v : Fin k → Bool) :
    (∏ r : Fin k, (1 + X (a r) * X (b r) : MvPolynomial (Fin n) K)).coeff
        ((∑ r ∈ Finset.univ.filter fun r => u r = true, Finsupp.single (a r) 1) +
         (∑ r ∈ Finset.univ.filter fun r => v r = true, Finsupp.single (b r) 1)) =
      if u = v then 1 else 0 := by
  classical
  have hab_ne : ∀ r₁ r₂ : Fin k, a r₁ ≠ b r₂ := fun r₁ r₂ h => hb_not_SL r₂ (h ▸ ha_SL r₁)
  let trueSet (w : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter fun r => w r = true
  let μL (w : Fin k → Bool) : Fin n →₀ ℕ := ∑ r ∈ trueSet w, Finsupp.single (a r) 1
  let μR (w : Fin k → Bool) : Fin n →₀ ℕ := ∑ r ∈ trueSet w, Finsupp.single (b r) 1
  have hμL_sup : ∀ w i, i ∉ SL → μL w i = 0 := fun w i hi =>
    finsupp_sum_single_apply_eq_zero a (trueSet w) fun r _ h => hi (h ▸ ha_SL r)
  have hμR_sup : ∀ w i, i ∈ SL → μR w i = 0 := fun w i hi =>
    finsupp_sum_single_apply_eq_zero b (trueSet w) fun r _ h => hb_not_SL r (h ▸ hi)
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  have hprod (S : Finset (Fin k)) :
      (∏ r ∈ S, (X (a r) * X (b r) : MvPolynomial (Fin n) K)) =
        monomial (∑ r ∈ S, (Finsupp.single (a r) (1 : ℕ) + Finsupp.single (b r) (1 : ℕ))) 1 := by
    induction S using Finset.induction with
    | empty => simp
    | insert r S hrs ih =>
      rw [Finset.prod_insert hrs, ih, Finset.sum_insert hrs, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  have hsupp_eq (S : Finset (Fin k)) :
      (∑ r ∈ S, (Finsupp.single (a r) (1 : ℕ) + Finsupp.single (b r) (1 : ℕ))) = μL u + μR v ↔
        S = trueSet u ∧ S = trueSet v := by
    rw [Finset.sum_add_distrib]
    refine ⟨fun heq => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by dsimp only [μL, μR]; rw [← h1, ← h2]⟩
    · ext r₀
      have hcongr := congrArg (fun φ : Fin n →₀ ℕ => φ (a r₀)) heq
      simp only [FunLike.coe_add, Pi.add_apply,
        finsupp_sum_single_apply_of_injective ha_inj S r₀,
        finsupp_sum_single_apply_eq_zero b S fun r _ => (hab_ne r₀ r).symm,
        hμR_sup v _ (ha_SL r₀), add_zero, μL,
        finsupp_sum_single_apply_of_injective ha_inj (trueSet u) r₀] at hcongr
      by_cases hS : r₀ ∈ S <;> by_cases hu : r₀ ∈ trueSet u <;> simp [hS, hu] at hcongr ⊢
    · ext r₀
      have hcongr := congrArg (fun φ : Fin n →₀ ℕ => φ (b r₀)) heq
      simp only [FunLike.coe_add, Pi.add_apply,
        finsupp_sum_single_apply_eq_zero a S fun r _ => hab_ne r r₀,
        finsupp_sum_single_apply_of_injective hb_inj S r₀,
        hμL_sup u _ (hb_not_SL r₀), zero_add, μR,
        finsupp_sum_single_apply_of_injective hb_inj (trueSet v) r₀] at hcongr
      by_cases hS : r₀ ∈ S <;> by_cases hv : r₀ ∈ trueSet v <;> simp [hS, hv] at hcongr ⊢
  simp_rw [hprod, MvPolynomial.coeff_monomial]
  simp_rw [show (∑ r ∈ Finset.univ.filter fun r => u r = true, Finsupp.single (a r) 1) +
      (∑ r ∈ Finset.univ.filter fun r => v r = true, Finsupp.single (b r) 1) =
      μL u + μR v from rfl, fun S => eq_comm.trans (hsupp_eq S)]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, Finset.sum_eq_single (trueSet u)]
    · simp
    · intro S _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_powerset.2 (Finset.subset_univ _)) h
  · rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun S _ => ite_eq_right fun ⟨h1, h2⟩ => huv (funext fun r => ?_)
    have hmem : r ∈ trueSet u ↔ r ∈ trueSet v := by rw [← h1, ← h2]
    simpa [trueSet] using hmem

/-- **Matching-projection rank bound for `roabpProd`:** if splitting `l` at `m` separates an
algebra specialization `σ : Fin N → MvPolynomial (Fin n) K` into `supported K SL` on `l.take m`
and `supported K SLᶜ` on `l.drop m`, while `aeval σ (roabpProd M l s₀ t₀)` equals the multilinear
`k`-edge matching polynomial `∏ r : Fin k, (1 + X (a r) * X (b r))` for injective
`a : Fin k → Fin n` in `SL` and injective `b : Fin k → Fin n` outside `SL`, then `2 ^ k ≤ w`. -/
private theorem two_pow_le_width_of_aeval_roabpProd_eq_prod_one_add_mul {K : Type u} [Field K]
    {N n w k : ℕ} (M : Fin N → Matrix (Fin w) (Fin w) K[X]) (l : List (Fin N)) (m : ℕ)
    (s₀ t₀ : Fin w) (σ : Fin N → MvPolynomial (Fin n) K) (SL : Set (Fin n))
    (a b : Fin k → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_SL : ∀ r : Fin k, a r ∈ SL) (hb_not_SL : ∀ r : Fin k, b r ∉ SL)
    (hσ_take : ∀ v ∈ l.take m, σ v ∈ supported K SL)
    (hσ_drop : ∀ v ∈ l.drop m, σ v ∈ supported K SLᶜ)
    (hspec : MvPolynomial.aeval σ (roabpProd M l s₀ t₀) =
      ∏ r : Fin k, (1 + X (a r) * X (b r))) :
    2 ^ k ≤ w := by
  classical
  have hRHS : MvPolynomial.aeval σ (roabpProd M l s₀ t₀) =
      ∑ q : Fin w,
        MvPolynomial.aeval σ (roabpProd M (l.take m) s₀ q) *
        MvPolynomial.aeval σ (roabpProd M (l.drop m) q t₀) := by
    have hsplit : roabpProd M l s₀ t₀ =
        ∑ q : Fin w, roabpProd M (l.take m) s₀ q * roabpProd M (l.drop m) q t₀ := by
      conv_lhs => rw [roabpProd, ← List.take_append_drop m l, List.map_append, List.prod_append,
        Matrix.mul_apply]
      rfl
    rw [hsplit, map_sum]
    exact Finset.sum_congr rfl fun q _ => map_mul _ _ _
  let μL (u : Fin k → Bool) : Fin n →₀ ℕ :=
    ∑ r ∈ Finset.univ.filter fun r => u r = true, Finsupp.single (a r) 1
  let μR (v : Fin k → Bool) : Fin n →₀ ℕ :=
    ∑ r ∈ Finset.univ.filter fun r => v r = true, Finsupp.single (b r) 1
  let H : Matrix (Fin k → Bool) (Fin k → Bool) K :=
    Matrix.of fun u v => (MvPolynomial.aeval σ (roabpProd M l s₀ t₀)).coeff (μL u + μR v)
  have hH_rank : H.rank ≤ w := by
    let P : Matrix (Fin k → Bool) (Fin w) K :=
      Matrix.of fun u q => (MvPolynomial.aeval σ (roabpProd M (l.take m) s₀ q)).coeff (μL u)
    let Q : Matrix (Fin w) (Fin k → Bool) K :=
      Matrix.of fun q v => (MvPolynomial.aeval σ (roabpProd M (l.drop m) q t₀)).coeff (μR v)
    have hfac : H = P * Q := by
      ext u v
      dsimp only [H, P, Q]
      rw [Matrix.of_apply, hRHS, MvPolynomial.coeff_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => coeff_mul_of_mem_supported
        (aeval_roabpProd_mem_supported M (l.take m) σ SL hσ_take s₀ q)
        (aeval_roabpProd_mem_supported M (l.drop m) σ SLᶜ hσ_drop q t₀)
        (fun i hi => finsupp_sum_single_apply_eq_zero a _ fun r _ h => hi (h ▸ ha_SL r))
        (fun i hi => finsupp_sum_single_apply_eq_zero b _ fun r _ h => hb_not_SL r (h ▸ hi))
    rw [hfac]
    exact (Matrix.rank_mul_le_left P Q).trans
      ((Matrix.rank_le_card_width P).trans (Fintype.card_fin w).le)
  have hH_id : H = 1 := by
    ext u v
    dsimp only [H]
    rw [Matrix.of_apply, hspec, coeff_prod_one_add_mul_eq_ite SL a b ha_inj hb_inj ha_SL hb_not_SL,
      Matrix.one_apply]
  rw [hH_id, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hH_rank
  exact hH_rank

private theorem borderROABPXVar_mem_of_eq_roabpProd {K : Type u} [Field K] {n w : ℕ}
    (hn : 2 ≤ n) (M₀ : Fin (borderROABPVarCount n) → Matrix (Fin w) (Fin w) K[X])
    (l : List (Fin (borderROABPVarCount n))) (s₀ t₀ : Fin w)
    (hP_eq : borderROABPHardPoly K n = roabpProd M₀ l s₀ t₀) (i : Fin n) :
    borderROABPXVar n i ∈ l := by
  classical
  by_contra hi_not
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := fun h => by
    by_cases hi0 : i.val = 0
    · dsimp only [j] at h
      rw [ite_eq_left hi0, Fin.ext_iff, Fin.val_mk] at h
      omega
    · dsimp only [j] at h
      rw [ite_eq_right hi0, Fin.ext_iff, Fin.val_mk] at h
      exact hi0 h.symm
  let p : {q : Fin n × Fin n // q.1 < q.2} :=
    if hlt : i < j then ⟨(i, j), hlt⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) hij⟩
  have hip : i = p.val.1 ∨ i = p.val.2 := by dsimp [p]; split_ifs <;> simp
  let killX : Fin (borderROABPVarCount n) → MvPolynomial (Fin (borderROABPVarCount n)) K :=
    fun v => if v = borderROABPXVar n i then 0 else X v
  have hkill_prod : MvPolynomial.aeval killX (roabpProd M₀ l s₀ t₀) = roabpProd M₀ l s₀ t₀ := by
    have hid : ∀ q ∈ supported K {v : Fin (borderROABPVarCount n) | v ∈ l},
        MvPolynomial.aeval killX q = q := by
      intro q hq
      rw [MvPolynomial.supported] at hq
      induction hq using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨v, hv, rfl⟩ := hx
        have hv_ne : v ≠ borderROABPXVar n i := fun h => hi_not (h ▸ hv)
        simp [killX, hv_ne]
      | algebraMap r => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    exact hid _ (roabpProd_mem_supported M₀ l (fun _ h => h) s₀ t₀)
  let σ : Fin (borderROABPVarCount n) → MvPolynomial (Fin 3) K := fun v =>
    if v = borderROABPXVar n p.val.1 then X 0
    else if v = borderROABPXVar n p.val.2 then X 1
    else if v = borderROABPYVar n p then X 2
    else 0
  have hσ_y_other (q : {q : Fin n × Fin n // q.1 < q.2}) (hq : q ≠ p) :
      σ (borderROABPYVar n q) = 0 := by
    have h1 := (borderROABPXVar_ne_yVar n p.val.1 q).symm
    have h2 := (borderROABPXVar_ne_yVar n p.val.2 q).symm
    have h3 : borderROABPYVar n q ≠ borderROABPYVar n p :=
      fun h => hq (borderROABPYVar_injective n h)
    simp [σ, h1, h2, h3]
  have hσ_P : MvPolynomial.aeval σ (borderROABPHardPoly K n) = 1 + X 2 * X 0 * X 1 := by
    rw [borderROABPHardPoly, map_prod, Finset.prod_eq_single p]
    · have hne21 : borderROABPXVar n p.val.2 ≠ borderROABPXVar n p.val.1 :=
        fun h => p.property.ne (borderROABPXVar_injective n h).symm
      have h1 := (borderROABPXVar_ne_yVar n p.val.1 p).symm
      have h2 := (borderROABPXVar_ne_yVar n p.val.2 p).symm
      simp [σ, hne21, h1, h2]
    · intro q _ hq
      simp [hσ_y_other q hq]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hσ_kill :
      MvPolynomial.aeval σ (MvPolynomial.aeval killX (borderROABPHardPoly K n)) = 1 := by
    rw [borderROABPHardPoly, map_prod, map_prod]
    refine Finset.prod_eq_one fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp
      rcases hip with h | h <;> dsimp only <;> rw [← h] <;> simp [killX]
    · have hne_kill : killX (borderROABPYVar n q) = X (borderROABPYVar n q) := by
        simp [killX, (borderROABPXVar_ne_yVar n i q).symm]
      simp [hne_kill, hσ_y_other q hqp]
  have hbad : (1 + X 2 * X 0 * X 1 : MvPolynomial (Fin 3) K) = 1 := by
    rw [← hσ_P, hP_eq, ← hkill_prod, ← hP_eq, hσ_kill]
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : K))) hbad
  simp only [map_add, map_one, map_mul, eval_X, mul_one] at hev
  exact one_ne_zero (add_left_cancel (hev.trans (add_zero (1 : K)).symm))

private theorem exists_balanced_matching_of_nodup_contains_X {n : ℕ}
    {l : List (Fin (borderROABPVarCount n))} (hl : l.Nodup)
    (hx_mem : ∀ i : Fin n, borderROABPXVar n i ∈ l) :
    ∃ (m : ℕ) (a b : Fin (n / 2) → Fin n),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ r₁ r₂, a r₁ ≠ b r₂) ∧
      (∀ r, borderROABPXVar n (a r) ∈ l.take m) ∧
      (∀ r, borderROABPXVar n (b r) ∈ l.drop m) := by
  let extractX : Fin (borderROABPVarCount n) → Option (Fin n) := fun v =>
    if hv : v.val < n then some ⟨v.val, hv⟩ else none
  let lX : List (Fin n) := l.filterMap extractX
  have hlX_nodup : lX.Nodup := by
    refine List.Nodup.filterMap (fun v₁ v₂ y hv₁ hv₂ => ?_) hl
    dsimp [extractX] at hv₁ hv₂
    split_ifs at hv₁ with h₁ <;> split_ifs at hv₂ with h₂
    · exact Fin.ext
        (congrArg (Fin.val : Fin n → ℕ) ((Option.some.inj hv₁).trans (Option.some.inj hv₂).symm))
    · simp at hv₂
    · simp at hv₁
    · simp at hv₁
  have hlX_mem (i : Fin n) : i ∈ lX :=
    List.mem_filterMap.2 ⟨borderROABPXVar n i, hx_mem i, by simp [extractX, borderROABPXVar]⟩
  have hlX_len : lX.length = n :=
    (hlX_nodup.length_eq_card_of_forall_mem hlX_mem).trans (Fintype.card_fin n)
  let k := n / 2
  have hk_le : k ≤ lX.length := hlX_len.symm ▸ Nat.div_le_self n 2
  have hlt_a (r : Fin k) : r.val < lX.length := lt_of_lt_of_le r.isLt hk_le
  have hlt_b (r : Fin k) : k + r.val < lX.length := hlX_len.symm ▸ (by omega : k + r.val < n)
  obtain ⟨m, _, hm_take, hm_drop⟩ := exists_take_drop_filterMap extractX l k hk_le
  let a : Fin k → Fin n := fun r => lX[r.val]'(hlt_a r)
  let b : Fin k → Fin n := fun r => lX[k + r.val]'(hlt_b r)
  have hmem_of_filterMap (sub : List (Fin (borderROABPVarCount n))) (x : Fin n)
      (hx : x ∈ sub.filterMap extractX) : borderROABPXVar n x ∈ sub := by
    obtain ⟨v, hv_sub, hv_eq⟩ := List.mem_filterMap.1 hx
    dsimp [extractX] at hv_eq
    split_ifs at hv_eq with hvlt
    simp only [Option.some.injEq] at hv_eq
    have hxv : borderROABPXVar n x = v :=
      Fin.ext (by simpa [borderROABPXVar] using (congrArg Fin.val hv_eq).symm)
    exact hxv ▸ hv_sub
  have hinj := List.nodup_iff_injective_get.1 hlX_nodup
  refine ⟨m, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ h
    have hget := hinj (show lX.get ⟨r₁.val, hlt_a r₁⟩ = lX.get ⟨r₂.val, hlt_a r₂⟩ by
      simpa [a, List.get_eq_getElem] using h)
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  · intro r₁ r₂ h
    have hget := hinj (show lX.get ⟨k + r₁.val, hlt_b r₁⟩ = lX.get ⟨k + r₂.val, hlt_b r₂⟩ by
      simpa [b, List.get_eq_getElem] using h)
    have hv := congrArg Fin.val hget
    simp only at hv
    exact Fin.ext (by omega)
  · intro r₁ r₂ h
    have hget := hinj (show lX.get ⟨r₁.val, hlt_a r₁⟩ = lX.get ⟨k + r₂.val, hlt_b r₂⟩ by
      simpa [a, b, List.get_eq_getElem] using h)
    have hv := congrArg Fin.val hget
    simp only at hv
    omega
  · intro r
    refine hmem_of_filterMap (l.take m) (a r) ?_
    rw [hm_take, List.mem_take_iff_getElem]
    exact ⟨r.val, lt_min r.isLt (hlt_a r), rfl⟩
  · intro r
    refine hmem_of_filterMap (l.drop m) (b r) ?_
    rw [hm_drop, List.mem_drop_iff_getElem]
    have h := hlt_b r
    change k + r.val < (l.filterMap extractX).length at h
    exact ⟨r.val, by omega, rfl⟩

private theorem exists_matching_specialization (K : Type u) [Field K] {n k : ℕ}
    (a b : Fin k → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ r₁ r₂ : Fin k, a r₁ ≠ b r₂) :
    ∃ σ : Fin (borderROABPVarCount n) → MvPolynomial (Fin n) K,
      (∀ (i : Fin n), σ (borderROABPXVar n i) = X i) ∧
      (∀ (v : Fin (borderROABPVarCount n)), ¬ v.val < n → σ v = 1 ∨ σ v = 0) ∧
      MvPolynomial.aeval σ (borderROABPHardPoly K n) = ∏ r : Fin k, (1 + X (a r) * X (b r)) := by
  classical
  let pairOf (r : Fin k) : {p : Fin n × Fin n // p.1 < p.2} :=
    if hlt : a r < b r then ⟨(a r, b r), hlt⟩
    else ⟨(b r, a r), lt_of_le_of_ne (le_of_not_gt hlt) (hab_ne r r).symm⟩
  have hpair_inj : Function.Injective pairOf := by
    intro r₁ r₂ h
    by_contra hne
    have hmem1 : (pairOf r₁).val.1 = a r₁ ∨ (pairOf r₁).val.1 = b r₁ := by
      dsimp [pairOf]; split_ifs <;> simp
    have hmem2 : (pairOf r₂).val.1 = a r₂ ∨ (pairOf r₂).val.1 = b r₂ := by
      dsimp [pairOf]; split_ifs <;> simp
    have hm12 : (pairOf r₁).val.1 = (pairOf r₂).val.1 := congrArg (fun q => q.val.1) h
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact hne (ha_inj (h1.symm.trans (hm12.trans h2)))
    · exact hab_ne r₁ r₂ (h1.symm.trans (hm12.trans h2))
    · exact (hab_ne r₂ r₁).symm (h1.symm.trans (hm12.trans h2))
    · exact hne (hb_inj (h1.symm.trans (hm12.trans h2)))
  let σ : Fin (borderROABPVarCount n) → MvPolynomial (Fin n) K := fun v =>
    if hv : v.val < n then X ⟨v.val, hv⟩
    else if ∃ r : Fin k, borderROABPYVar n (pairOf r) = v then 1 else 0
  have hσ_x (i : Fin n) : σ (borderROABPXVar n i) = X i := by simp [σ, borderROABPXVar]
  have hσ_y_hit (r : Fin k) : σ (borderROABPYVar n (pairOf r)) = 1 := by
    have hnot : ¬ (borderROABPYVar n (pairOf r)).val < n := by simp [borderROABPYVar]
    have hex : ∃ r' : Fin k, borderROABPYVar n (pairOf r') = borderROABPYVar n (pairOf r) :=
      ⟨r, rfl⟩
    simp [σ, hnot, hex]
  have hσ_y_miss (p : {p : Fin n × Fin n // p.1 < p.2}) (hp : ∀ r : Fin k, pairOf r ≠ p) :
      σ (borderROABPYVar n p) = 0 := by
    have hnot : ¬ (borderROABPYVar n p).val < n := by simp [borderROABPYVar]
    have hnex : ¬ ∃ r : Fin k, borderROABPYVar n (pairOf r) = borderROABPYVar n p :=
      fun ⟨r, hr⟩ => hp r (borderROABPYVar_injective n hr)
    simp [σ, hnot, hnex]
  refine ⟨σ, hσ_x, fun v hv => by
      dsimp only [σ]
      rw [dite_eq_right hv]
      split_ifs <;> simp, ?_⟩
  rw [borderROABPHardPoly, map_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : {p : Fin n × Fin n // p.1 < p.2} => ∃ r : Fin k, pairOf r = p)]
  have hmiss : (∏ p ∈ Finset.univ.filter
      (fun p : {p : Fin n × Fin n // p.1 < p.2} => ¬ ∃ r : Fin k, pairOf r = p),
      MvPolynomial.aeval (R := K) σ (1 + X (borderROABPYVar n p) *
        X (borderROABPXVar n p.val.1) * X (borderROABPXVar n p.val.2))) = 1 :=
    Finset.prod_eq_one fun p hp => by
      simp [hσ_y_miss p fun r hr => (Finset.mem_filter.1 hp).2 ⟨r, hr⟩]
  rw [hmiss, mul_one]
  refine (Finset.prod_bij (fun r _ => pairOf r)
    (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩)
    (fun _ _ _ _ h => hpair_inj h)
    (fun p hp => let ⟨r, hr⟩ := (Finset.mem_filter.1 hp).2; ⟨r, Finset.mem_univ _, hr⟩)
    (fun r _ => by
      simp only [map_add, map_one, map_mul, MvPolynomial.aeval_X, hσ_y_hit r, hσ_x]
      dsimp [pairOf]
      split_ifs
      · simp
      · simp [mul_comm])).symm

/-- **Characteristic-free `2 ^ (n / 2)` (`2 ^ Ω(√N)`) any-order border `ROABP` lower bound:**
over **every field `K`** (including `ZMod 2`), for every `n : ℕ` and every `w : ℕ`, any
unrestricted-pole-order, unrestricted-layer-degree border `ROABP` computing
`borderROABPHardPoly K n` must have width at least `2 ^ (n / 2)`. -/
theorem two_pow_half_le_width_of_isBorderROABP {K : Type u} [Field K] {n w : ℕ}
    (hborder : IsBorderROABP w (borderROABPHardPoly K n)) :
    2 ^ (n / 2) ≤ w := by
  classical
  by_cases hn : 2 ≤ n
  · obtain ⟨l, hl_border⟩ := hborder
    obtain ⟨M₀, s₀, t₀, -, hP_eq⟩ := exists_exact_roabp_of_isBorderROABPInOrder
      (fun i => MvPolynomial.degreeOf_le_totalDegree _ i) hl_border
    have hl : l.Nodup := hl_border.1
    have hx_mem : ∀ i : Fin n, borderROABPXVar n i ∈ l :=
      borderROABPXVar_mem_of_eq_roabpProd hn M₀ l s₀ t₀ hP_eq
    obtain ⟨m, a, b, ha_inj, hb_inj, hab_ne, ha_take, hb_drop⟩ :=
      exists_balanced_matching_of_nodup_contains_X hl hx_mem
    obtain ⟨σ, hσ_x, hσ_y, hspec_LHS⟩ :=
      exists_matching_specialization K a b ha_inj hb_inj hab_ne
    have hl_disj : (l.take m).Disjoint (l.drop m) := by
      have hl' := hl
      rw [← List.take_append_drop m l] at hl'
      exact List.disjoint_iff_ne.2 (List.nodup_append.1 hl').2.2
    let SL : Set (Fin n) := {i : Fin n | borderROABPXVar n i ∈ l.take m}
    have hσ_supp (sub : List (Fin (borderROABPVarCount n))) (U : Set (Fin n))
        (hU : ∀ i : Fin n, borderROABPXVar n i ∈ sub → i ∈ U) (v : Fin (borderROABPVarCount n))
        (hv : v ∈ sub) : σ v ∈ supported K U := by
      by_cases hvlt : v.val < n
      · have hveq : v = borderROABPXVar n ⟨v.val, hvlt⟩ := Fin.ext rfl
        rw [hveq, hσ_x]
        exact Algebra.subset_adjoin ⟨⟨v.val, hvlt⟩, hU ⟨v.val, hvlt⟩ (hveq ▸ hv), rfl⟩
      · rcases hσ_y v hvlt with h1 | h0
        · rw [h1]; exact one_mem _
        · rw [h0]; exact zero_mem _
    exact two_pow_le_width_of_aeval_roabpProd_eq_prod_one_add_mul M₀ l m s₀ t₀ σ SL a b
      ha_inj hb_inj ha_take (fun r hr => hl_disj hr (hb_drop r))
      (hσ_supp (l.take m) SL fun _ hi => hi)
      (hσ_supp (l.drop m) SLᶜ fun _ hi hmem => hl_disj hmem hi)
      (hP_eq ▸ hspec_LHS)
  · obtain ⟨_, _, _, s, _, _⟩ := hborder
    have hdiv : n / 2 = 0 := by omega
    rw [hdiv, pow_zero]
    exact s.pos

end Cslib.Circuits.Arithmetic
