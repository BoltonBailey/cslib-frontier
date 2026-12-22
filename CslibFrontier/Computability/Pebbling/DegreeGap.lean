/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Clause
public import CslibFrontier.Computability.Pebbling.Reversible
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# A degree gap for reversible pebbling

A configuration `C` reachable with fewer than `d` pebbles contributes the monomial
`(-1)^|C| ∏_{j ∉ C} (1-zⱼ)`. The empty configuration contributes the full monomial.
If a propagation clause at `v` fails, only configurations containing every predecessor can
contribute. Inserting or removing `v` pairs off these contributions with opposite signs whenever
the larger configuration still fits in the budget. The unpaired terms lose one more variable
because `1-zᵥ = 1` on the violation. If the negative target clause fails every term vanishes.

## Main results

* `Cslib.Pebbling.exists_pebblingClause_degree_gap`: over any nontrivial commutative ring,
  a lower bound `d` on reversible visiting price yields a full-degree multilinear polynomial
  which agrees on the violation set of each clause with one missing at least `d` variables
  in every monomial. This original argument works directly in the complemented variables.
-/

public section

namespace Cslib.Pebbling

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Type*) [CommRing F]
  {G : Digraph V} {t : V} {d : ℕ}

private noncomputable def gapCoeff (G : Digraph V) (d : ℕ) (S : Finset V) : F :=
  open Classical in
  if (reversiblePebbleGame G (d - 1)).CanReach ∅ Sᶜ then (-1) ^ Sᶜ.card else 0

private theorem gapCoeff_add_insert {v : V} {S : Finset V} (hv : v ∉ S)
    (hlarge : Fintype.card V < S.card + d) (hp : ∀ u, G.Adj u v → u ∈ (insert v S)ᶜ) :
    gapCoeff F G d S + gapCoeff F G d (insert v S) = 0 := by
  have hv' : v ∉ (insert v S)ᶜ := fun h => mem_compl.mp h (mem_insert_self v S)
  have hsize : Sᶜ.card = (insert v S)ᶜ.card + 1 := by
    rw [← card_insert_of_notMem hv', insert_compl_insert hv]
  have hcard : Sᶜ.card ≤ d - 1 := by
    rw [card_compl]
    omega
  have reach : (reversiblePebbleGame G (d - 1)).CanReach ∅ Sᶜ ↔
      (reversiblePebbleGame G (d - 1)).CanReach ∅ (insert v S)ᶜ := by
    constructor
    · rintro ⟨ms, hms⟩
      have hstep : RevStep G Sᶜ (.remove v) (insert v S)ᶜ := by
        rw [compl_insert]
        apply RevStep.remove (mem_compl.mpr hv)
        exact fun u hu => mem_compl.mpr fun hm =>
          mem_compl.mp (hp u hu) (mem_insert_of_mem hm)
      exact ⟨_, LTS.MTr.stepR _ hms ⟨hstep, by omega⟩⟩
    · rintro ⟨ms, hms⟩
      have hstep : RevStep G (insert v S)ᶜ (.place v) Sᶜ := by
        simpa only [insert_compl_insert hv] using RevStep.place hv' hp
      exact ⟨_, LTS.MTr.stepR _ hms ⟨hstep, hcard⟩⟩
  by_cases h : (reversiblePebbleGame G (d - 1)).CanReach ∅ Sᶜ
  · simp only [gapCoeff, h, reach.mp h, ↓reduceIte, hsize, pow_succ, mul_neg_one, neg_add_cancel]
  · simp only [gapCoeff, h, mt reach.mpr h, ↓reduceIte, add_zero]

private theorem gapCoeff_at_rule {v : V} {z : V → Bool} (hz : z v = false)
    (hp : ∀ u, G.Adj u v → z u = true) (d : ℕ) :
    (∑ S : Finset V, gapCoeff F G d S * ∏ j ∈ S, (if z j then (0 : F) else 1)) =
      ∑ S : Finset V, (if v ∉ S ∧ S.card + d ≤ Fintype.card V then
        gapCoeff F G d S + gapCoeff F G d (insert v S) else 0) *
          ∏ j ∈ S, (if z j then (0 : F) else 1) := by
  have splitSum (f : Finset V → F) :
      (∑ S, f S) = ∑ S ∈ (univ.erase v).powerset, (f S + f (insert v S)) := by
    rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase v univ) f,
      insert_erase (mem_univ v), powerset_univ]
  rw [splitSum, splitSum]
  refine sum_congr rfl fun S hS => ?_
  have hv : v ∉ S := fun h => notMem_erase _ _ (mem_powerset.mp hS h)
  simp only [prod_insert hv, hz, Bool.false_eq_true, ↓reduceIte, one_mul,
    mem_insert_self, not_true_eq_false, false_and, zero_mul, add_zero, hv, not_false_eq_true,
    true_and, ← add_mul]
  split
  · rfl
  · rename_i hlarge
    by_cases hzero : (∏ j ∈ S, (if z j then (0 : F) else 1)) = 0
    · simp [hzero]
    have hparents (u : V) (hu : G.Adj u v) : u ∈ (insert v S)ᶜ := by
      apply mem_compl.mpr
      intro hm
      rcases mem_insert.mp hm with rfl | h
      · exact Bool.false_ne_true (hz.symm.trans (hp _ hu))
      · exact hzero (prod_eq_zero h (by simp [hp u hu]))
    rw [gapCoeff_add_insert F hv (Nat.lt_of_not_ge hlarge) hparents]

/-- A reversible pebbling obstruction gives a degree gap in the complemented variables.
The target need not be a sink. Configurations containing the target are excluded even as
intermediate states by the visiting convention in `ReversiblePebblable`. -/
theorem exists_pebblingClause_degree_gap [Nontrivial F]
    (hne : ¬ ReversiblePebblable G (d - 1) t) :
    ∃ (c : Finset V → F) (e : Option V → Finset V → F), c univ ≠ 0 ∧
      (∀ i S, Fintype.card V < S.card + d → e i S = 0) ∧
      ∀ (z : V → Bool) i, PebblingClause G t z i →
        (∑ S : Finset V, c S * ∏ j ∈ S, (if z j then (0 : F) else 1)) =
          ∑ S : Finset V, e i S * ∏ j ∈ S, (if z j then (0 : F) else 1) := by
  refine ⟨gapCoeff F G d, fun i S => match i with
    | none => 0
    | some v => if v ∉ S ∧ S.card + d ≤ Fintype.card V then
        gapCoeff F G d S + gapCoeff F G d (insert v S) else 0, ?_, ?_, ?_⟩
  · simp [gapCoeff, LTS.CanReach.refl]
  · intro i S hS
    cases i <;> simp [Nat.not_le_of_gt hS]
  · intro z i hi
    cases i with
    | some v => exact gapCoeff_at_rule F hi.1 hi.2 d
    | none =>
      change z t = true at hi
      refine sum_congr rfl fun S _ => ?_
      by_cases ht : t ∈ S
      · have hz : (∏ j ∈ S, (if z j then (0 : F) else 1)) = 0 :=
          prod_eq_zero ht (by simp [hi])
        simp [hz]
      · have hr : ¬ (reversiblePebbleGame G (d - 1)).CanReach ∅ Sᶜ := by
          rintro ⟨ms, hms⟩
          exact hne ⟨ms, Sᶜ, hms, mem_compl.mpr ht⟩
        simp [gapCoeff, hr]

end Cslib.Pebbling
