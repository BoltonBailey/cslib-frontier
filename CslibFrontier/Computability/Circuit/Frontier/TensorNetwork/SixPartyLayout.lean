/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Two absorptions of the six-party supply motif

For the demand wires `AB` and `CD`, the supply edges of the six-party motif are
`AC, AM, CM, DN` and `BC, BN, CN, DM`. The first layout puts `ACM`, `B`, and `DN`
at three sites. The second puts `BCN`, `A`, and `DM` at those sites. The four
absorbed strings can be summed at their sites, leaving exactly four shared
strings. Each edge has its own width, including width zero.

`contract_eq_absorb` gives the algebraic absorption step of the motif over any
commutative semiring, with the old exterior arguments still attached to their
local tables. The existence of the converting local tables and the quantitative
choice of layout are separate from this identity.

## Main definitions

* `site` assigns each `Party` to a `Site` in one of two layouts. The endpoints
  `supplySrc` and `supplyTgt` determine the `Incident` wires and their `SourceFields`.
* `firstGroup` partitions the `Supply` wires, and `supplyOrder` lists them in a row of eight
  columns with each group consecutive. The map `readFields` recovers local inputs from
  `Shared` strings and the `Private` strings at the party's site.
* `contract` sums over all assignments. The regrouped sum `absorb` first evaluates
  each site's private sum.

## Main results

* `internal_iff` characterizes the wires that a layout absorbs. The lemma `internal_at`
  locates such a wire at the site of either endpoint.
* `contract_eq_absorb` proves the contraction identity for both layouts.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  §12.1, Figure 6 (p. 61), and §13.3, “Exact contraction and size of a kernel” (pp. 66–67).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

/-- Party labels of the paired demand wires and the auxiliary terminals. -/
inductive Party
  | a | b | c | d | m | n
  deriving DecidableEq, Fintype

/-- The supply wires in the two groups of the six-party motif. -/
inductive Supply
  | ac | am | cm | dn | bc | bn | cn | dm
  deriving DecidableEq, Fintype

/-- The sites for the selected regrouping. -/
inductive Site
  | merged | opposite | remote
  deriving DecidableEq, Fintype

/-- The first endpoint of each supply wire. -/
def supplySrc : Supply → Party
  | .ac | .am => .a
  | .bc | .bn => .b
  | .cm | .cn => .c
  | .dn | .dm => .d

/-- The second endpoint of each supply wire. -/
def supplyTgt : Supply → Party
  | .ac | .bc => .c
  | .am | .cm | .dm => .m
  | .dn | .bn | .cn => .n

/-- The first absorbed group is `AC, AM, CM, DN`. The second is its complement. -/
def firstGroup : Supply → Bool
  | .ac | .am | .cm | .dn => true
  | .bc | .bn | .cn | .dm => false

/-- The row-major supply column order, with each of the two absorption groups consecutive. -/
def supplyOrder : Fin 8 ≃ Supply where
  toFun := ![.ac, .am, .cm, .dn, .bc, .bn, .cn, .dm]
  invFun
    | .ac => 0
    | .am => 1
    | .cm => 2
    | .dn => 3
    | .bc => 4
    | .bn => 5
    | .cn => 6
    | .dm => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- A sum over the supply wires, expanded in the column order `supplyOrder`. -/
theorem sum_supply {M : Type*} [AddCommMonoid M] (f : Supply → M) :
    (∑ e : Supply, f e) =
      f .ac + (f .am + (f .cm + (f .dn + (f .bc + (f .bn + (f .cn + f .dm)))))) := by
  rw [show (Finset.univ : Finset Supply) = {.ac, .am, .cm, .dn, .bc, .bn, .cn, .dm} by decide]
  simp [Finset.sum_insert]

/-- Under layout `true`, the three fibers are `ACM`, `B`, and `DN`. Under layout `false`,
they are `BCN`, `A`, and `DM`. -/
def site (first : Bool) : Party → Site
  | .a => if first then .merged else .opposite
  | .b => if first then .opposite else .merged
  | .c => .merged
  | .d => .remote
  | .m => if first then .merged else .remote
  | .n => if first then .remote else .merged

/-- A supply string is internal exactly in the layout assigned to its group. -/
theorem internal_iff (first : Bool) (e : Supply) :
    site first (supplySrc e) = site first (supplyTgt e) ↔ firstGroup e = first := by
  cases first <;> cases e <;> decide

/-- The incident supply indices of a local map. -/
abbrev Incident (v : Party) := {e : Supply // supplySrc e = v ∨ supplyTgt e = v}

/-- An assignment to the supply wires incident to `v`. -/
abbrev SourceFields (width : Supply → ℕ) (v : Party) :=
  (e : Incident v) → BitString (width e.val)

/-- Indices of the supply strings retained between sites. -/
abbrev Shared (first : Bool) := {e : Supply // firstGroup e ≠ first}

/-- Indices of the absorbed strings owned by one particular site. -/
abbrev Private (first : Bool) (v : Site) :=
  {e : Supply // firstGroup e = first ∧ site first (supplySrc e) = v}

/-- An absorbed wire incident to a party is private at that party’s new site. -/
theorem internal_at {first : Bool} {v : Party} (e : Incident v)
    (h : firstGroup e.val = first) : site first (supplySrc e.val) = site first v := by
  rcases e.property with he | he
  · exact congrArg (site first) he
  · exact ((internal_iff first e.val).mpr h).trans (congrArg (site first) he)

/-- Read the actual incident strings of an old party from the shared strings and the
private strings of the site to which that party moves. -/
def readFields (first : Bool) (width : Supply → ℕ) (v : Party) {q : Site}
    (hv : site first v = q) (shared : (e : Shared first) → BitString (width e.val))
    (privateFields : (e : Private first q) → BitString (width e.val)) :
    SourceFields width v :=
  fun e => if h : firstGroup e.val = first then privateFields ⟨e.val, h, (internal_at e h).trans hv⟩
    else shared ⟨e.val, h⟩

/-- Split a full width-dependent supply assignment into public strings and disjoint
private strings at each of the three sites. -/
private def splitFields (first : Bool) (width : Supply → ℕ) :
    ((e : Supply) → BitString (width e)) ≃
      (((e : Shared first) → BitString (width e.val)) ×
        ((v : Site) → (e : Private first v) → BitString (width e.val))) where
  toFun x := (fun e => x e.val, fun _ e => x e.val)
  invFun y e := if h : firstGroup e = first then y.2 _ ⟨e, h, rfl⟩ else y.1 ⟨e, h⟩
  left_inv x := by
    funext e
    by_cases h : firstGroup e = first <;> simp only [h, dite_true, dite_false]
  right_inv y := by
    apply Prod.ext
    · funext e
      simp only [e.property, dite_false]
    · funext v e
      rcases e with ⟨e, h, eq⟩
      subst v
      simp only [h, dite_true]

/-- Contract one converted supply motif, summing one string on each supply wire.
`F` may be a local map with fixed demand/exterior arguments. -/
def contract {R : Type*} [CommSemiring R] (width : Supply → ℕ)
    (F : (v : Party) → SourceFields width v → R) : R :=
  ∑ z : (e : Supply) → BitString (width e), ∏ v, F v (fun e => z e.val)

/-- Perform the four absorbed wire sums locally, while keeping the other four supply
strings shared between their actual sites. -/
def absorb {R : Type*} [CommSemiring R] (first : Bool) (width : Supply → ℕ)
    (F : (v : Party) → SourceFields width v → R) : R :=
  ∑ z : (e : Shared first) → BitString (width e.val),
    ∏ q : Site, ∑ y : (e : Private first q) → BitString (width e.val),
      ∏ v : {v : Party // site first v = q},
        F v.val (readFields first width v.val v.property z y)

/-- Both concrete layouts give exactly the same contraction as the unabsorbed source.
All original output arguments stay with the map that reads them. -/
theorem contract_eq_absorb {R : Type*} [CommSemiring R] (first : Bool) (width : Supply → ℕ)
    (F : (v : Party) → SourceFields width v → R) : contract width F = absorb first width F := by
  classical
  unfold contract absorb
  rw [Fintype.sum_equiv (splitFields first width) _
    (fun a => ∏ v, F v (fun e => ((splitFields first width).symm a) e.val))
    (fun z => by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Fintype.prod_fiberwise (site first)]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun v _ => ?_
  congr 1
  funext e
  by_cases h : firstGroup e.val = first
  · simp only [splitFields, Equiv.coe_fn_symm_mk, readFields, h, dite_true]
    have move (q : Site) (hq : site first (supplySrc e.val) = q) :
        y (site first (supplySrc e.val)) ⟨e.val, h, rfl⟩ = y q ⟨e.val, h, hq⟩ := by
      subst q
      rfl
    exact move _ ((internal_at e h).trans v.property)
  · simp only [splitFields, Equiv.coe_fn_symm_mk, readFields, h, dite_false]

end Cslib.Circuits.Frontier.SixPartyLayout

end
