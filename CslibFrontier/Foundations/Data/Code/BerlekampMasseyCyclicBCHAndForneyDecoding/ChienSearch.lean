/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BoundedBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding

/-!
# Chien search over selected coordinates

Search a fixed-width locator vector at any finite family of points. At reciprocal locators
this identifies exactly the corrupted coordinates in the selected family. The total error
count includes errors outside the selection. These are original applications of the
library's locator theorem. We use direct evaluation and make no complexity claim.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.chienSearch_ofFn_coeff` recovers the root indices.
* `Cslib.Code.BerlekampMasseyBCHForney.boundedBerlekampMassey_chienSearch` identifies
  errors at selected coordinates from any sequence with the required syndrome prefix.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Finset Polynomial

variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- Search for roots on the supplied points using coefficients in ascending order. -/
@[expose] def chienSearch {R : Type*} [Semiring R] [DecidableEq R]
    (points : ι → R) (a : Vector R (t + 1)) : Finset ι :=
  univ.filter fun i => (∑ j : Fin (t + 1), a[j.val] * points i ^ j.val) = 0

/-- The search finds precisely the indices at which the polynomial vanishes. -/
theorem chienSearch_ofFn_coeff {R : Type*} [Semiring R] [DecidableEq R]
    (points : ι → R) {p : R[X]} (hp : p.natDegree ≤ t) :
    chienSearch points (Vector.ofFn fun j : Fin (t + 1) => p.coeff j.val) =
      univ.filter fun i => p.eval (points i) = 0 := by
  unfold chienSearch
  refine filter_congr fun i _ => ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), sum_range]
  simp only [Vector.getElem_ofFn]

variable {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {loc : Fin n → F}

/-- A syndrome prefix suffices to recover the total error count and the corrupted
positions in any selection. The selection may omit, repeat or reorder positions. -/
theorem boundedBerlekampMassey_chienSearch (hne : ∀ i, loc i ≠ 0)
    (hinj : Function.Injective loc) (pos : ι → Fin n) {c rx : Fin n → F}
    (hc : IsAlternantBCHWord loc b t c) (he : cyclicWordWeight (rx - c) ≤ t)
    {syn : ℕ → F} (hsyn : ∀ j < 2 * t, syn j = ∑ i, rx i * loc i ^ (b + j)) :
    (boundedBerlekampMassey t syn (2 * t)).map
        (fun r => (r.len, chienSearch (fun i => (loc (pos i))⁻¹) r.conn)) =
      some (cyclicWordWeight (rx - c), univ.filter fun i => rx (pos i) ≠ c (pos i)) := by
  obtain ⟨hlen, hpoly, _⟩ :=
    berlekampMassey_eq_locator_evaluator loc hne hinj b t hc he (syn := syn)
      (fun j hj => by rw [add_sub_cancel, hsyn j hj])
  obtain ⟨_, hdeg, _, _, _, hroots, _⟩ :=
    bch_key_equation_and_forney_formula loc hne hinj b (2 * t) (c := c) (e := rx - c)
      (fun j hj => hc ⟨j, hj⟩)
  rw [boundedBerlekampMassey_eq, ite_eq_left (hlen.trans_le he), Option.map_some]
  simp only [hlen, ← LFSRConfig.coeff_connectionPoly, hpoly,
    chienSearch_ofFn_coeff _ (hdeg.trans_le he), hroots, Pi.sub_apply, sub_ne_zero]

end Cslib.Code.BerlekampMasseyBCHForney
