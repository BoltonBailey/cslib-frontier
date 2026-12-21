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
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.Nat.PairIdx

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
   `Cslib.ForMathlib.Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries` (in
   `PowerSeriesHensel`).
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

private theorem sum_single_apply_of_injective {ι : Type*} [DecidableEq ι] {n : ℕ} {g : ι → Fin n}
    (hg : Function.Injective g) (S : Finset ι) (e : ι → ℕ) (r : ι) :
    (∑ s ∈ S, Finsupp.single (g s) (e s)) (g r) = if r ∈ S then e r else 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply, hg.eq_iff, Finset.sum_ite_eq]

private theorem sum_single_apply_eq_zero {ι : Type*} {n : ℕ} (g : ι → Fin n)
    (S : Finset ι) (e : ι → ℕ) {i : Fin n} (hi : ∀ s ∈ S, g s ≠ i) :
    (∑ s ∈ S, Finsupp.single (g s) (e s)) i = 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun s hs => Finsupp.single_eq_of_ne (hi s hs).symm

private noncomputable def tupleMonom {n δ : ℕ} (l : List (Fin n))
    (e : Fin l.length → Fin (δ + 1)) : Fin n →₀ ℕ :=
  ∑ r : Fin l.length, Finsupp.single (l.get r) (e r).val

private theorem tupleMonom_apply_get {n δ : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (e : Fin l.length → Fin (δ + 1)) (r : Fin l.length) :
    tupleMonom l e (l.get r) = (e r).val := by
  simpa only [tupleMonom, Finset.mem_univ, ↓reduceIte] using
    sum_single_apply_of_injective (List.nodup_iff_injective_get.1 hl) Finset.univ
      (fun s => (e s).val) r

private theorem tupleMonom_apply_notMem {n δ : ℕ} {l : List (Fin n)}
    (e : Fin l.length → Fin (δ + 1)) {i : Fin n} (hi : i ∉ l) :
    tupleMonom l e i = 0 :=
  sum_single_apply_eq_zero l.get Finset.univ (fun s => (e s).val)
    fun s _ h => hi (h ▸ List.get_mem _ s)

private theorem exists_tupleMonom_eq_of_mem_monomialsLE {n δ : ℕ} {l : List (Fin n)}
    (hl : l.Nodup) {μ : Fin n →₀ ℕ} (hμ : μ ∈ monomialsLE l δ) :
    ∃ e : Fin l.length → Fin (δ + 1), tupleMonom l e = μ := by
  obtain ⟨hμ_le, hzero⟩ := mem_monomialsLE.1 hμ
  refine ⟨fun r => ⟨μ (l.get r), Nat.lt_succ_of_le (hμ_le _)⟩, Finsupp.ext fun i => ?_⟩
  by_cases hi : i ∈ l
  · obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hi
    exact tupleMonom_apply_get hl _ r
  · rw [tupleMonom_apply_notMem _ hi, hzero i hi]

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
  have heqv : tupleMonom l (joinExps hk u v) =
      ∑ r : Fin (k + (l.length - k)),
        Finsupp.single (l.get ⟨r.val, by omega⟩) (joinExps hk u v ⟨r.val, by omega⟩).val :=
    Fintype.sum_equiv (finCongr (by omega : l.length = k + (l.length - k))) _ _ fun _ => rfl
  rw [heqv, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
  · simp [joinExps, r.isLt, Fin.castLE]
  · simp [joinExps, show ¬ (k + r.val < k) by omega]

private theorem subMonom_mem_monomialsLE {n δ m : ℕ} {sub : List (Fin n)}
    (f : Fin m → Fin n) (hf : Function.Injective f) (hmem : ∀ s, f s ∈ sub)
    (w : Fin m → Fin (δ + 1)) :
    (∑ s : Fin m, Finsupp.single (f s) (w s).val) ∈ monomialsLE sub δ := by
  refine mem_monomialsLE.2 ⟨fun i => ?_, fun i hi =>
    sum_single_apply_eq_zero f Finset.univ (fun s => (w s).val) fun s _ h => hi (h ▸ hmem s)⟩
  by_cases h : ∃ r : Fin m, f r = i
  · obtain ⟨r, rfl⟩ := h
    rw [sum_single_apply_of_injective hf Finset.univ (fun s => (w s).val) r,
      ite_eq_left (Finset.mem_univ r)]
    exact Nat.le_of_lt_succ (w r).isLt
  · rw [sum_single_apply_eq_zero f Finset.univ (fun s => (w s).val) fun s _ heq => h ⟨s, heq⟩]
    exact Nat.zero_le _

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
  have hdisj : (l.take k).Disjoint (l.drop k) := List.disjoint_iff_ne.2
    (List.nodup_append.1 (by simpa only [List.take_append_drop] using hl)).2.2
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
  have hmap {R : Type u} [CommSemiring R] (φ : PowerSeries K →+* R) {g : MvPolynomial (Fin n) R}
      (hg : MvPolynomial.map φ Qps = g) :
      (roabpHankel l hk δ Qps).map φ = roabpHankel l hk δ g := by
    ext u v
    simp only [Matrix.map_apply, roabpHankel, Matrix.of_apply, ← hg, MvPolynomial.coeff_map]
  rw [← hmap PowerSeries.constantCoeff hfps, ← hmap (HahnSeries.ofPowerSeries ℤ K) hQps]
  exact Cslib.ForMathlib.Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries _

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

private noncomputable def noncommLift {K : Type u} [CommSemiring K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) : FreeAlgebra K (Fin (δ + 1)) :=
  ∑ e : Fin l.length → Fin (δ + 1),
    f.coeff (tupleMonom l e) • FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofFn e)

private theorem coeff_noncommLift {K : Type u} [CommSemiring K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) (e : Fin l.length → Fin (δ + 1)) :
    coeff (FreeMonoid.ofFn e) (noncommLift (δ := δ) l f) = f.coeff (tupleMonom l e) := by
  classical
  simp only [noncommLift, map_sum, map_smul, coeff_lift_ι, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro e' _ hne
    exact ite_eq_right fun h => hne (List.ofFn_injective (congrArg FreeMonoid.toList h.symm))

private theorem isHomogeneous_noncommLift {K : Type u} [CommSemiring K] {n δ : ℕ}
    (l : List (Fin n)) (f : MvPolynomial (Fin n) K) :
    (noncommLift (δ := δ) l f).IsHomogeneous l.length :=
  IsHomogeneous.sum _ _ fun e _ => IsHomogeneous.smul _ <| by
    simpa [FreeMonoid.length_ofFn] using isHomogeneous_lift_ι (R := K) (FreeMonoid.ofFn e)

private theorem noncommLift_ne_zero {K : Type u} [CommSemiring K] {n δ : ℕ}
    {l : List (Fin n)} (hl : l.Nodup) {f : MvPolynomial (Fin n) K}
    (hf0 : f ≠ 0) (hsupp : f.support ⊆ monomialsLE l δ) :
    noncommLift (δ := δ) l f ≠ 0 := by
  obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.2 hf0
  obtain ⟨e, rfl⟩ := exists_tupleMonom_eq_of_mem_monomialsLE hl (hsupp hμ)
  intro h0
  have h := congrArg (coeff (FreeMonoid.ofFn e)) h0
  rw [coeff_noncommLift, map_zero] at h
  exact MvPolynomial.mem_support_iff.1 hμ h

private noncomputable def roabpMatricesOfNoncommABP {K : Type u} [CommSemiring K] {n w δ : ℕ}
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

private theorem natDegree_roabpMatricesOfNoncommABP_le {K : Type u} [CommSemiring K] {n w δ : ℕ}
    (l : List (Fin n)) (A₀ : NoncommABP K (Fin (δ + 1)) l.length)
    (i : Fin n) (r c : Fin w) :
    (roabpMatricesOfNoncommABP (w := w) l A₀ i r c).natDegree ≤ δ := by
  classical
  rw [roabpMatricesOfNoncommABP, Function.extend_def]
  split_ifs
  · rw [Matrix.of_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ e.isLt)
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
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj, mul_ite, mul_one,
    mul_zero, Fintype.sum_ite_eq, Matrix.of_apply]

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
  have hpref {m : ℕ} (hm : m ≤ l.length) (v : Fin m → Fin (δ + 1)) (r : Fin m) :
      prefMonom l hm v (l.get (r.castLE hm)) = (v r).val := by
    have hinj : Function.Injective (fun s : Fin m => l.get (s.castLE hm)) :=
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.1 hl) h))
    simpa only [prefMonom, Finset.mem_univ, ↓reduceIte] using
      sum_single_apply_of_injective hinj Finset.univ (fun s => (v s).val) r
  intro k
  induction k with
  | zero =>
    intro hk u c
    simp only [List.take_zero, List.map_nil, List.prod_nil, Matrix.one_apply, A₀.width_zero]
    by_cases hc0 : c = ⟨0, hw⟩
    · subst hc0
      simp only [↓reduceIte, Nat.zero_lt_one, ↓reduceDIte, A₀.pre_zero,
        FreeMonoid.ofFn_zero, FreeAlgebra.coeff_one, Finsupp.single_eq_same]
    · have hnot : ¬ c.val < 1 := fun h => hc0 (Fin.ext (by simp only; omega))
      rw [ite_eq_right (Ne.symm hc0), dite_eq_right hnot]
  | succ k ih =>
    intro hk u c
    have htake_eq : l.take (k + 1) = l.take k ++ [l.get ⟨k, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      rfl
    have hmap_pref :
        (l.take k).map
          (fun i => layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) i (prefMonom l hk u i)) =
        (l.take k).map (fun i =>
          layerCoeff (roabpMatricesOfNoncommABP (w := w) l A₀) i
            (prefMonom l (by omega) (Fin.init u) i)) := by
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hi
      congr 1
      have h1 := hpref hk u ⟨j, by omega⟩
      have h2 := hpref (by omega : k ≤ l.length) (Fin.init u) ⟨j, by omega⟩
      simpa only [List.get_eq_getElem, Fin.val_castLE, Fin.init] using h1.trans h2.symm
    have hlast_exp : prefMonom l hk u (l.get ⟨k, by omega⟩) = (u (Fin.last k)).val :=
      hpref hk u (Fin.last k)
    rw [htake_eq, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Matrix.mul_apply, hmap_pref]
    simp_rw [ih (by omega) (Fin.init u), hlast_exp,
      layerCoeff_roabpMatricesOfNoncommABP hl A₀ ⟨k, by omega⟩ (u (Fin.last k))]
    split_ifs with hc
    · conv_rhs => rw [← Fin.snoc_init_self u, FreeMonoid.ofFn_snoc, A₀.coeff_pre_succ]
      rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.image (Fin.castLE (hA₀_le k (by omega)))))]
      · rw [Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective _ h]
        exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
      · intro b _ hb
        have hge : ¬ b.val < A₀.width k := fun hlt =>
          hb (Finset.mem_image.2 ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    · exact Finset.sum_eq_zero fun b _ => by split_ifs <;> simp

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
    obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_length_pos hl_pos
    exact ⟨0, ⟨0, hw⟩, ⟨0, hw⟩, fun _ _ _ => by simp, by simp [roabpProd]⟩
  · let fFA := noncommLift (δ := δ) l f
    obtain ⟨A₀, hA₀_poly, hA₀_w⟩ := NoncommABP.exists_width_eq_rank
      (isHomogeneous_noncommLift l f) (noncommLift_ne_zero hl hf0 hsupp) (Nat.ne_of_gt hl_pos)
    have hA₀_le : ∀ k : ℕ, k ≤ l.length → A₀.width k ≤ w := fun k hk => by
      rw [hA₀_w k (l.length - k) (by omega)]
      have hmat : nisanMatrix k (l.length - k) fFA = roabpHankel l hk δ f := by
        ext u v
        rw [nisanMatrix_apply, joinExps_ofFn hk u v, coeff_noncommLift, roabpHankel,
          Matrix.of_apply]
      exact hmat.symm ▸ hrank k hk
    let M₀ := roabpMatricesOfNoncommABP (w := w) l A₀
    refine ⟨M₀, ⟨0, hw⟩, ⟨0, hw⟩, natDegree_roabpMatricesOfNoncommABP_le l A₀,
      MvPolynomial.ext _ _ fun μ => ?_⟩
    by_cases hmem : μ ∈ monomialsLE l δ
    · obtain ⟨e, rfl⟩ := exists_tupleMonom_eq_of_mem_monomialsLE hl hmem
      rw [coeff_roabpProd M₀ hl _ (fun _ hi => tupleMonom_apply_notMem _ hi)]
      have hfull := prefixProd_roabpMatricesOfNoncommABP hl hw A₀ hA₀_le l.length le_rfl e ⟨0, hw⟩
      rw [List.take_length,
        show prefMonom l le_rfl e = tupleMonom l e by simp [prefMonom, tupleMonom]] at hfull
      have h0_lt : (⟨0, hw⟩ : Fin w).val < A₀.width l.length := by
        rw [A₀.width_deg]; exact Nat.zero_lt_one
      change f.coeff (tupleMonom l e) =
        (l.map fun i => layerCoeff M₀ i (tupleMonom l e i)).prod ⟨0, hw⟩ ⟨0, hw⟩
      rw [hfull, dite_eq_left_of_eq_true (eq_true h0_lt), ← coeff_noncommLift l f e, ← hA₀_poly]
      exact congrArg (coeff (FreeMonoid.ofFn e))
        (Fintype.sum_eq_single (⟨0, h0_lt⟩ : Fin (A₀.width l.length)) fun j hj =>
          absurd (Fin.ext (by have := j.isLt; have := A₀.width_deg; omega)) hj)
    · rw [MvPolynomial.notMem_support_iff.1 fun h => hmem (hsupp h)]
      by_cases hnot : ∃ i ∉ l, μ i ≠ 0
      · obtain ⟨i, hi, hμ⟩ := hnot
        rw [coeff_roabpProd_eq_zero M₀ l hi hμ]
      · push Not at hnot
        obtain ⟨r, hr⟩ : ∃ r : Fin l.length, δ < μ (l.get r) := by
          by_contra! hle
          refine hmem (mem_monomialsLE.2 ⟨fun i => ?_, hnot⟩)
          exact if hi : i ∈ l then (List.mem_iff_get.1 hi).elim fun r hr => hr ▸ hle r
            else by rw [hnot i hi]; exact Nat.zero_le _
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
    refine ⟨0, s, t, fun _ _ _ => by simp, MvPolynomial.ext _ _ fun μ => ?_⟩
    have hc := happrox μ 0 le_rfl
    simp only [roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply, ite_true] at hc ⊢
    split_ifs at hc ⊢ with hst
    · rw [← hc, MvPolynomial.coeff_one (R := K), MvPolynomial.coeff_one (R := K⸨X⸩)]
      split_ifs <;> simp
    · simpa using hc.symm
  · have hsupp : f.support ⊆ monomialsLE l δ := fun μ hμ =>
      mem_monomialsLE.2 ⟨fun i => (MvPolynomial.monomial_le_degreeOf i hμ).trans (hdeg i),
        fun i hi => by
          by_contra hnz
          have hc := happrox μ 0 le_rfl
          simp only [ite_true] at hc
          rw [coeff_roabpProd_eq_zero M l hi hnz s t, HahnSeries.coeff_zero] at hc
          exact MvPolynomial.mem_support_iff.1 hμ hc.symm⟩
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
    refine congrArg List.prod (List.map_congr_left fun i _ => Matrix.ext fun r c => ?_)
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Polynomial.aeval_def, Polynomial.hom_eval₂, hC, algebraMap_eq, Polynomial.coe_mapRingHom,
      Polynomial.eval₂_map, φ, MvPolynomial.map_X]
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

/-- The `Y_{p.1, p.2}`-variable index in `Fin (borderROABPVarCount n)` for `p.1 < p.2`. -/
@[expose] def borderROABPYVar (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    Fin (borderROABPVarCount n) :=
  let pair := p.val
  let i := pair.1
  let j := pair.2
  ⟨n + (i.val + j.val * (j.val - 1) / 2),
    Nat.add_lt_add_left (by rw [Nat.add_comm]; exact Nat.pairIdx_lt p.property j.isLt) n⟩

private theorem borderROABPYVar_injective (n : ℕ) :
    Function.Injective (borderROABPYVar n) := fun p q h => by
  have hv : Nat.pairIdx p.val.1.val p.val.2.val = Nat.pairIdx q.val.1.val q.val.2.val := by
    have hv0 := congrArg Fin.val h
    simp only [borderROABPYVar, Nat.pairIdx] at hv0 ⊢
    omega
  obtain ⟨h1, h2⟩ := Nat.pairIdx_inj p.property q.property hv
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private theorem borderROABPXVar_ne_yVar (n : ℕ) (i : Fin n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    borderROABPXVar n i ≠ borderROABPYVar n p := fun h => by
  have hv := congrArg Fin.val h
  simp only [borderROABPXVar, borderROABPYVar] at hv
  omega

/-- The explicit `N(n)`-variable multilinear polynomial
`∏_{i < j} (1 + Y_{i, j} * X_i * X_j)` requiring any-order border `ROABP` width `≥ 2 ^ (n / 2)`
(`2 ^ Ω(√N)`) over every field `K` (including `ZMod 2`). -/
@[expose] noncomputable def borderROABPHardPoly (K : Type u) [CommSemiring K] (n : ℕ) :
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
  | _ :: _, 0, _ => ⟨0, Nat.zero_le _, by simp, by simp⟩
  | x :: xs, k + 1, hk => by
    cases hfx : f x with
    | none =>
      obtain ⟨m, hm, ht, hd⟩ := exists_take_drop_filterMap f xs (k + 1)
        (by simpa only [List.filterMap_cons, hfx] using hk)
      exact ⟨m + 1, Nat.succ_le_succ hm, by simp [List.take_succ_cons, hfx, ht],
        by simp [List.drop_succ_cons, hfx, hd]⟩
    | some y =>
      obtain ⟨m, hm, ht, hd⟩ := exists_take_drop_filterMap f xs k
        (Nat.le_of_succ_le_succ
          (by simpa only [List.filterMap_cons, hfx, List.length_cons] using hk))
      exact ⟨m + 1, Nat.succ_le_succ hm, by simp [List.take_succ_cons, hfx, ht],
        by simp [List.drop_succ_cons, hfx, hd]⟩

private theorem coeff_mul_of_mem_supported {K : Type u} [CommSemiring K] {n : ℕ}
    {S : Set (Fin n)} {f g : MvPolynomial (Fin n) K}
    (hf : f ∈ supported K S) (hg : g ∈ supported K Sᶜ)
    {μ₁ μ₂ : Fin n →₀ ℕ} (hμ₁ : ∀ i ∉ S, μ₁ i = 0) (hμ₂ : ∀ i ∈ S, μ₂ i = 0) :
    (f * g).coeff (μ₁ + μ₂) = f.coeff μ₁ * g.coeff μ₂ := by
  have hsup {U : Set (Fin n)} {p : MvPolynomial (Fin n) K} (hp : p ∈ supported K U)
      {d : Fin n →₀ ℕ} (hd : p.coeff d ≠ 0) {i : Fin n} (hi : i ∉ U) : d i = 0 := by
    classical
    by_contra hne
    exact hi (mem_supported.1 hp (mem_coe.2 ((mem_vars_iff_mem_support i).2
      ⟨d, mem_support_iff.2 hd, Finsupp.mem_support_iff.2 hne⟩)))
  rw [MvPolynomial.coeff_mul,
    Finset.sum_eq_single_of_mem (μ₁, μ₂) (HasAntidiagonal.mem_antidiagonal.2 rfl)]
  intro b hb hne
  by_cases hf0 : f.coeff b.1 = 0
  · simp [hf0]
  by_cases hg0 : g.coeff b.2 = 0
  · simp [hg0]
  have hb1 := HasAntidiagonal.mem_antidiagonal.1 hb
  refine absurd (Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)) hne
  · by_cases hi : i ∈ S
    · simpa [hsup hg hg0 (Set.notMem_compl_iff.2 hi), hμ₂ i hi] using
        congrArg (fun φ : Fin n →₀ ℕ => φ i) hb1
    · rw [hsup hf hf0 hi, hμ₁ i hi]
  · by_cases hi : i ∈ S
    · rw [hsup hg hg0 (Set.notMem_compl_iff.2 hi), hμ₂ i hi]
    · simpa [hsup hf hf0 hi, hμ₁ i hi] using congrArg (fun φ : Fin n →₀ ℕ => φ i) hb1

private theorem aeval_roabpProd_mem_supported {K : Type u} [Field K] {N n w : ℕ}
    (M : Fin N → Matrix (Fin w) (Fin w) K[X]) (sub : List (Fin N))
    (σ : Fin N → MvPolynomial (Fin n) K) (U : Set (Fin n))
    (hU : ∀ v ∈ sub, σ v ∈ supported K U) (s' t' : Fin w) :
    MvPolynomial.aeval σ (roabpProd M sub s' t') ∈ supported K U :=
  (Algebra.adjoin_le (s := X '' {v : Fin N | v ∈ sub})
    (S := (supported K U).comap (MvPolynomial.aeval σ)) fun _ ⟨v, hv, hx⟩ =>
      hx ▸ by
        simpa only [SetLike.mem_coe, Subalgebra.mem_comap, MvPolynomial.aeval_X] using hU v hv)
    (roabpProd_mem_supported M sub (S := {v | v ∈ sub}) (fun _ h => h) s' t')

private theorem coeff_prod_one_add_mul_eq_ite {K : Type u} [CommSemiring K] {n k : ℕ}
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
    refine ⟨fun heq => ⟨Finset.ext fun r₀ => ?_, Finset.ext fun r₀ => ?_⟩,
      fun ⟨h1, h2⟩ => by dsimp only [μL, μR]; rw [← h1, ← h2]⟩
    · have hcongr := congrArg (fun φ : Fin n →₀ ℕ => φ (a r₀)) heq
      simp only [FunLike.coe_add, Pi.add_apply,
        sum_single_apply_of_injective ha_inj S _ r₀,
        sum_single_apply_eq_zero b S _ fun r _ => (hab_ne r₀ r).symm,
        sum_single_apply_eq_zero b (trueSet v) _ fun r _ => (hab_ne r₀ r).symm, add_zero, μL,
        μR, sum_single_apply_of_injective ha_inj (trueSet u) _ r₀] at hcongr
      by_cases hS : r₀ ∈ S <;> by_cases hu : r₀ ∈ trueSet u <;> simp [hS, hu] at hcongr ⊢
    · have hcongr := congrArg (fun φ : Fin n →₀ ℕ => φ (b r₀)) heq
      simp only [FunLike.coe_add, Pi.add_apply,
        sum_single_apply_eq_zero a S _ fun r _ => hab_ne r r₀,
        sum_single_apply_of_injective hb_inj S _ r₀,
        sum_single_apply_eq_zero a (trueSet u) _ fun r _ => hab_ne r r₀, zero_add, μL, μR,
        sum_single_apply_of_injective hb_inj (trueSet v) _ r₀] at hcongr
      by_cases hS : r₀ ∈ S <;> by_cases hv : r₀ ∈ trueSet v <;> simp [hS, hv] at hcongr ⊢
  simp_rw [hprod, MvPolynomial.coeff_monomial,
    show (∑ r ∈ Finset.univ.filter fun r => u r = true, Finsupp.single (a r) 1) +
        (∑ r ∈ Finset.univ.filter fun r => v r = true, Finsupp.single (b r) 1) =
        μL u + μR v from rfl,
    fun S => eq_comm.trans (hsupp_eq S)]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (trueSet u)
      (Finset.mem_powerset.2 (Finset.subset_univ _))]
    · simp
    · intro S _ hne; simp [hne]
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
  let P : Matrix (Fin k → Bool) (Fin w) K :=
    Matrix.of fun u q => (MvPolynomial.aeval σ (roabpProd M (l.take m) s₀ q)).coeff (μL u)
  let Q : Matrix (Fin w) (Fin k → Bool) K :=
    Matrix.of fun q v => (MvPolynomial.aeval σ (roabpProd M (l.drop m) q t₀)).coeff (μR v)
  have hfac : (1 : Matrix (Fin k → Bool) (Fin k → Bool) K) = P * Q := by
    ext u v
    rw [Matrix.one_apply, ← coeff_prod_one_add_mul_eq_ite SL a b ha_inj hb_inj ha_SL hb_not_SL,
      ← hspec, hRHS, MvPolynomial.coeff_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ => coeff_mul_of_mem_supported
      (aeval_roabpProd_mem_supported M (l.take m) σ SL hσ_take s₀ q)
      (aeval_roabpProd_mem_supported M (l.drop m) σ SLᶜ hσ_drop q t₀)
      (fun i hi => sum_single_apply_eq_zero a _ _ fun r _ h => hi (h ▸ ha_SL r))
      (fun i hi => sum_single_apply_eq_zero b _ _ fun r _ h => hb_not_SL r (h ▸ hi))
  have hrank : (1 : Matrix (Fin k → Bool) (Fin k → Bool) K).rank ≤ w :=
    hfac ▸ (Matrix.rank_mul_le_left P Q).trans
      ((Matrix.rank_le_card_width P).trans (Fintype.card_fin w).le)
  simpa only [Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hrank

private theorem borderROABPXVar_mem_of_eq_roabpProd {K : Type u} [Field K] {n w : ℕ}
    (hn : 2 ≤ n) (M₀ : Fin (borderROABPVarCount n) → Matrix (Fin w) (Fin w) K[X])
    (l : List (Fin (borderROABPVarCount n))) (s₀ t₀ : Fin w)
    (hP_eq : borderROABPHardPoly K n = roabpProd M₀ l s₀ t₀) (i : Fin n) :
    borderROABPXVar n i ∈ l := by
  classical
  by_contra hi_not
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := fun h => by
    dsimp only [j] at h
    split_ifs at h with hi0 <;> (have := congrArg Fin.val h; simp only at this; omega)
  let p : {q : Fin n × Fin n // q.1 < q.2} :=
    if hlt : i < j then ⟨(i, j), hlt⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) hij⟩
  have hip : i = p.val.1 ∨ i = p.val.2 := by dsimp [p]; split_ifs <;> simp
  let τ : Fin (borderROABPVarCount n) → K := fun v =>
    if v = borderROABPXVar n p.val.1 ∨ v = borderROABPXVar n p.val.2 ∨ v = borderROABPYVar n p
    then 1 else 0
  let τ₀ : Fin (borderROABPVarCount n) → K := fun v => if v = borderROABPXVar n i then 0 else τ v
  have hτ_eq : MvPolynomial.aeval τ (roabpProd M₀ l s₀ t₀) =
      MvPolynomial.aeval τ₀ (roabpProd M₀ l s₀ t₀) :=
    (Algebra.adjoin_le (s := X '' {v : Fin (borderROABPVarCount n) | v ∈ l})
      (S := AlgHom.equalizer (MvPolynomial.aeval τ) (MvPolynomial.aeval τ₀))
      fun _ ⟨v, hv, hx⟩ => hx ▸ by
        have hv_ne : v ≠ borderROABPXVar n i := fun h => hi_not (h ▸ hv)
        simp [τ₀, hv_ne])
      (roabpProd_mem_supported M₀ l (S := {v | v ∈ l}) (fun _ h => h) s₀ t₀)
  have hτ_y_other (q : {q : Fin n × Fin n // q.1 < q.2}) (hq : q ≠ p) :
      τ (borderROABPYVar n q) = 0 :=
    ite_eq_right fun h => h.elim (borderROABPXVar_ne_yVar n p.val.1 q ·.symm)
      fun h => h.elim (borderROABPXVar_ne_yVar n p.val.2 q ·.symm)
        fun h => hq (borderROABPYVar_injective n h)
  have hτ_P : MvPolynomial.aeval τ (borderROABPHardPoly K n) = 1 + 1 := by
    rw [borderROABPHardPoly, map_prod, Finset.prod_eq_single_of_mem p (Finset.mem_univ p)]
    · simp [τ]
    · intro q _ hq
      simp [hτ_y_other q hq]
  have hτ₀_P : MvPolynomial.aeval τ₀ (borderROABPHardPoly K n) = 1 := by
    rw [borderROABPHardPoly, map_prod]
    refine Finset.prod_eq_one fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp
      rcases hip with h | h <;> dsimp only <;> rw [← h] <;> simp [τ₀]
    · simp [τ₀, (borderROABPXVar_ne_yVar n i q).symm, hτ_y_other q hqp]
  have hbad : (1 + 1 : K) = 1 := by rw [← hτ_P, hP_eq, hτ_eq, ← hP_eq, hτ₀_P]
  exact one_ne_zero (add_left_cancel (hbad.trans (add_zero (1 : K)).symm))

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
  have hlX_nodup : lX.Nodup :=
    List.Nodup.filterMap (fun v₁ v₂ y hv₁ hv₂ => by
      dsimp only [extractX] at hv₁ hv₂
      split_ifs at hv₁ hv₂ <;> simp_all [Fin.ext_iff]) hl
  have hlX_len : lX.length = n :=
    (hlX_nodup.length_eq_card_of_forall_mem fun i =>
      List.mem_filterMap.2
        ⟨borderROABPXVar n i, hx_mem i, by simp [extractX, borderROABPXVar]⟩).trans
      (Fintype.card_fin n)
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
    dsimp only [extractX] at hv_eq
    split_ifs at hv_eq with hvlt
    simp only [Option.some.injEq] at hv_eq
    exact (Fin.ext (by simpa [borderROABPXVar] using (congrArg Fin.val hv_eq).symm) :
      borderROABPXVar n x = v) ▸ hv_sub
  refine ⟨m, a, b,
    fun _ _ h => Fin.ext (hlX_nodup.getElem_inj_iff.1 h),
    fun _ _ h => Fin.ext (by have := hlX_nodup.getElem_inj_iff.1 h; omega),
    fun _ _ h => by have := hlX_nodup.getElem_inj_iff.1 h; omega,
    fun r => hmem_of_filterMap (l.take m) (a r)
      (hm_take ▸ List.mem_take_iff_getElem.2 ⟨r.val, lt_min r.isLt (hlt_a r), rfl⟩),
    fun r => hmem_of_filterMap (l.drop m) (b r)
      (hm_drop ▸ List.mem_drop_iff_getElem.2 ⟨r.val,
        by have h : k + r.val < (l.filterMap extractX).length := hlt_b r; omega, rfl⟩)⟩

private theorem exists_matching_specialization (K : Type u) [CommSemiring K] {n k : ℕ}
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
  have hpair_inj : Function.Injective pairOf := fun r₁ r₂ h => by
    have hm := congrArg (fun q => q.val.1) h
    dsimp only [pairOf] at hm
    split_ifs at hm
    · exact ha_inj hm
    · exact absurd hm (hab_ne r₁ r₂)
    · exact absurd hm.symm (hab_ne r₂ r₁)
    · exact hb_inj hm
  let σ : Fin (borderROABPVarCount n) → MvPolynomial (Fin n) K := fun v =>
    if hv : v.val < n then X ⟨v.val, hv⟩
    else if ∃ r : Fin k, borderROABPYVar n (pairOf r) = v then 1 else 0
  have hσ_x (i : Fin n) : σ (borderROABPXVar n i) = X i := by simp [σ, borderROABPXVar]
  have hσ_y_hit (r : Fin k) : σ (borderROABPYVar n (pairOf r)) = 1 := by
    have hnot : ¬ (borderROABPYVar n (pairOf r)).val < n := by simp [borderROABPYVar]
    simp [σ, hnot, show ∃ r' : Fin k, borderROABPYVar n (pairOf r') =
      borderROABPYVar n (pairOf r) from ⟨r, rfl⟩]
  have hσ_y_miss (p : {p : Fin n × Fin n // p.1 < p.2}) (hp : ∀ r : Fin k, pairOf r ≠ p) :
      σ (borderROABPYVar n p) = 0 := by
    have hnot : ¬ (borderROABPYVar n p).val < n := by simp [borderROABPYVar]
    have hnex : ¬ ∃ r : Fin k, borderROABPYVar n (pairOf r) = borderROABPYVar n p :=
      fun ⟨r, hr⟩ => hp r (borderROABPYVar_injective n hr)
    simp [σ, hnot, hnex]
  refine ⟨σ, hσ_x, fun v hv => ?_, ?_⟩
  · dsimp only [σ]
    rw [dite_eq_right hv]
    split_ifs <;> simp
  rw [borderROABPHardPoly, map_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : {p : Fin n × Fin n // p.1 < p.2} => ∃ r : Fin k, pairOf r = p)]
  rw [Finset.prod_eq_one (s := Finset.univ.filter fun p => ¬ ∃ r : Fin k, pairOf r = p)
    (fun p hp => by simp [hσ_y_miss p fun r hr => (Finset.mem_filter.1 hp).2 ⟨r, hr⟩]), mul_one]
  refine (Finset.prod_bij (fun r _ => pairOf r)
    (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩)
    (fun _ _ _ _ h => hpair_inj h)
    (fun p hp => let ⟨r, hr⟩ := (Finset.mem_filter.1 hp).2; ⟨r, Finset.mem_univ _, hr⟩)
    (fun r _ => by
      simp only [map_add, map_one, map_mul, MvPolynomial.aeval_X, hσ_y_hit r, hσ_x]
      dsimp only [pairOf]
      split_ifs <;> simp [mul_comm])).symm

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
    obtain ⟨m, a, b, ha_inj, hb_inj, hab_ne, ha_take, hb_drop⟩ :=
      exists_balanced_matching_of_nodup_contains_X hl_border.1
        (borderROABPXVar_mem_of_eq_roabpProd hn M₀ l s₀ t₀ hP_eq)
    obtain ⟨σ, hσ_x, hσ_y, hspec_LHS⟩ :=
      exists_matching_specialization K a b ha_inj hb_inj hab_ne
    have hl_disj : (l.take m).Disjoint (l.drop m) := List.disjoint_iff_ne.2
      (List.nodup_append.1 (by simpa only [List.take_append_drop] using hl_border.1)).2.2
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
    rw [show n / 2 = 0 by omega, pow_zero]
    exact s.pos

end Cslib.Circuits.Arithmetic
