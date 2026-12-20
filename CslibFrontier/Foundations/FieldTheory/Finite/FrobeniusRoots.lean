/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import Mathlib.FieldTheory.Finite.Extension

/-!
# Frobenius powers of a root over a finite field

Let `p` be an irreducible polynomial over a finite field `F` with `q` elements, and let `x` be a
root of `p` in an extension. The degree of `p` is the period of `x` under the map `y ↦ y ^ q`:
`x ^ q ^ s = x` exactly when `deg p ∣ s` [Roth2006, Lemma 7.6]. So the iterates
`x, x ^ q, …, x ^ q ^ (deg p - 1)` are distinct [Roth2006, Proposition 7.2], and they are all the
roots of `p`. Roth takes `x` in a finite extension field, defines conjugacy by these powers and
the minimal polynomial `M_x` as the product of `X - y` over the conjugates `y` of `x`, and shows
that `M_x` is an irreducible polynomial over `F` dividing every polynomial with root `x`
[Roth2006, Propositions 7.2–7.5]; the root list is those statements read for an arbitrary
irreducible `p` with root `x`. Here `x` lies in any nontrivial ring (for the period and
distinctness) or domain (for the root list) that is an `F`-algebra, and conjugacy is Mathlib's
`IsConjRoot`, equality of minimal polynomials.

## Main results

* `Cslib.pow_card_pow_eq_self_iff`: `x ^ q ^ s = x ↔ deg p ∣ s`.
* `Cslib.injOn_pow_card_pow`: the first `deg p` iterates are distinct.
* `Cslib.aroots_eq_map_pow_card_pow`: they are the roots of `p`, each once.
* `Cslib.isConjRoot_iff_exists_pow_card_pow`: the conjugates of an integral element are its
  first `deg` iterates.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §7.1: Proposition 7.2 and the
  definition of the minimal polynomial (p. 219), Propositions 7.3–7.5 (pp. 220–221) and
  Lemma 7.6 (p. 221).
* `pow_card_pow_eq_self_iff` is ported and `aroots_eq_map_pow_card_pow` adapted from Tau Ceti's
  [Orbit.lean](https://github.com/TauCetiProject/TauCeti/blob/0e9d92a3853f25ee45d1b1d8c857c001e078f638/TauCeti/FieldTheory/Finite/Minpoly/Orbit.lean),
  by the Tau Ceti contributors and released under Apache 2.0. `injOn_pow_card_pow` restates
  `pow_card_pow_injOn_of_aeval_eq_zero` from the same file, with a different proof: distinctness
  comes from Mathlib's minimal period.
* That file records that its lemmas on the roots of an irreducible polynomial are in turn
  adapted from src/Lib/General/NumberTheory/FrobeniusOrbits.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Cslib

open Polynomial Function

variable {F E : Type*} [Field F] [Fintype F] {p : F[X]}

/-- **A root returns under Frobenius exactly at multiples of the degree**
[Roth2006, Lemma 7.6]: for a root `x` of an irreducible `p` over a finite field with `q` elements,
`x ^ q ^ s = x ↔ deg p ∣ s`. Roth takes `s` positive; `s = 0` is included. -/
theorem pow_card_pow_eq_self_iff [Ring E] [Nontrivial E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) {s : ℕ} :
    x ^ Fintype.card F ^ s = x ↔ p.natDegree ∣ s := by
  rw [hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← hp.dvd_iff_aeval_eq_zero hx]
  simp [sub_eq_zero, Nat.card_eq_fintype_card]

/-- **The Frobenius iterates of a root before its first return are distinct**
[Roth2006, Proposition 7.2]: for a root `x` of an irreducible `p` over a finite field with `q`
elements, `i ↦ x ^ q ^ i` is injective on `i < deg p`. -/
theorem injOn_pow_card_pow [Ring E] [Nontrivial E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) :
    Set.InjOn (fun i => x ^ Fintype.card F ^ i) (Set.Iio p.natDegree) := by
  let f : E → E := (· ^ Fintype.card F)
  have hperiod : minimalPeriod f x = p.natDegree := by
    apply Nat.dvd_right_iff_eq.mp
    intro i
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, ← pow_card_pow_eq_self_iff hp hx]
    simp only [IsPeriodicPt, IsFixedPt, f, pow_iterate]
  intro i hi j hj he
  rw [Set.mem_Iio, ← hperiod] at hi hj
  apply (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp
  simpa only [f, pow_iterate] using he

variable [CommRing E] [IsDomain E] [Algebra F E] {x y : E}

/-- **The roots of an irreducible polynomial are the Frobenius iterates of any one of them**
[Roth2006, Proposition 7.2 with the definition of the minimal polynomial and
Propositions 7.3–7.5]: in a domain, the roots of `p` are `x ^ q ^ i` for `i < deg p`, each
with multiplicity one. -/
theorem aroots_eq_map_pow_card_pow (hp : Irreducible p) (hx : aeval x p = 0) :
    p.aroots E = (Multiset.range p.natDegree).map fun i => x ^ Fintype.card F ^ i := by
  have hnodup : ((Multiset.range p.natDegree).map fun i => x ^ Fintype.card F ^ i).Nodup :=
    (Multiset.nodup_range p.natDegree).map_on fun i hi j hj he =>
      injOn_pow_card_pow hp hx (Multiset.mem_range.mp hi) (Multiset.mem_range.mp hj) he
  symm
  apply Multiset.eq_of_le_of_card_le
  · refine (Multiset.le_iff_subset hnodup).mpr ?_
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact mem_aroots.mpr ⟨hp.ne_zero,
      eval₂_pow_card_pow_eq_zero (algebraMap F E) ((aeval_def x p).symm.trans hx) i⟩
  · simpa using card_roots' (p.map (algebraMap F E))

/-- The conjugates of an integral element `x` over a finite field with `q` elements are
`x ^ q ^ i` for `i` below the degree of `x`. The domain may be infinite. -/
theorem isConjRoot_iff_exists_pow_card_pow (hx : IsIntegral F x) :
    IsConjRoot F x y ↔ ∃ i < (minpoly F x).natDegree, x ^ Fintype.card F ^ i = y := by
  rw [isConjRoot_iff_mem_minpoly_aroots hx,
    aroots_eq_map_pow_card_pow (minpoly.irreducible hx) (minpoly.aeval F x)]
  simp only [Multiset.mem_map, Multiset.mem_range]

end Cslib
