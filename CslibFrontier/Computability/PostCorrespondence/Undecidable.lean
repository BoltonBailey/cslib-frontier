/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import CslibFrontier.Computability.PostCorrespondence.Modified
public import CslibFrontier.Computability.PostCorrespondence.OfTM0
public import CslibFrontier.Computability.PostCorrespondence.Substitution
public import Mathlib.Computability.Halting
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Undecidability of Post's correspondence problem

**Post's correspondence problem is undecidable** [Post1946]; [Sipser2013, Theorem 5.15]: no
computable predicate decides whether a list of dominoes over `Bool`, or over any alphabet with two
distinct letters, has a match (`not_computablePred_solvable_bool`, `not_computablePred_solvable`).
Separate-start MPCP (`MInstance.Solvable`, where `start` may recur only if it also appears in
`dominoes`) is undecidable via the halting reduction (`not_computablePred_mSolvable_bool`,
`not_computablePred_mSolvable`). As an independent consequence of PCP undecidability via computable
finite search over candidate start dominoes, the reusable-start MPCP subcase
(`I.start ∈ I.dominoes ∧ I.Solvable`, matching the definition in [Sipser2013, §5.2, p. 228]) is
undecidable as well (`not_computablePred_reusableStart_mSolvable_bool`,
`not_computablePred_reusableStart_mSolvable`).

The reduction is from the halting problem for Mathlib's partial recursive codes,
`ComputablePred.halting_problem`. We use the universal `TM0` machine `M₀'` with finitely many
states and symbols (`Turing.TM0.Universal.M₀'`). A code `c` halts on `0` iff `M₀'` halts on the
input tape `input (encode c)`, iff the MPCP instance `OfTM0.mInstance M₀' (input (encode c))` is
solvable. The binary code `boolCode` takes the instance to `Bool`, and `toPCP` from MPCP to PCP;
every step is primitive recursive.

**Scope.** Sipser reduces from the acceptance problem of Turing machines, building the instance
from the machine and its input. Here the machine is fixed: the instance is built from the input
of one universal `TM0` machine, which is how the reduction is computable for Mathlib's codes.
Moreover, `MInstance` separates `start` from `dominoes` (so `start` may recur only if
`I.start ∈ I.dominoes`), and `mReduction c` always satisfies
`(mReduction c).start ∉ (mReduction c).dominoes` (its start domino has empty top while every domino
in `dominoes` has nonempty top). Thus `halting_manyOneReducible_mSolvable` and
`not_computablePred_mSolvable*` address separate-start `MInstance`. Undecidability of the
reusable-start MPCP subcase (`I.start ∈ I.dominoes ∧ I.Solvable`, the definition in
[Sipser2013, §5.2, p. 228], where the designated start domino belongs to the input list) is proved
independently from `not_computablePred_solvable` by computable finite search testing each listed
domino as the start (`not_computablePred_reusableStart_mSolvable_bool`,
`not_computablePred_reusableStart_mSolvable`); this is a corollary of PCP undecidability rather than
a formalization of Sipser's Example 5.25 mapping reduction from acceptance to MPCP.

## Main definitions

* `Cslib.PostCorrespondence.mReduction`: the reduction from halting to separate-start MPCP over
  `Bool`.

## Main results

* `Cslib.PostCorrespondence.halting_manyOneReducible_mSolvable`,
  `Cslib.PostCorrespondence.halting_manyOneReducible_solvable`: the halting problem many-one
  reduces to separate-start MPCP and to PCP over `Bool`.
* `Cslib.PostCorrespondence.not_computablePred_solvable_bool`,
  `Cslib.PostCorrespondence.not_computablePred_solvable`: **PCP is undecidable**.
* `Cslib.PostCorrespondence.not_computablePred_mSolvable_bool`,
  `Cslib.PostCorrespondence.not_computablePred_mSolvable`: separate-start MPCP is undecidable.
* `Cslib.PostCorrespondence.not_computablePred_reusableStart_mSolvable_bool`,
  `Cslib.PostCorrespondence.not_computablePred_reusableStart_mSolvable`: undecidability of the
  reusable-start MPCP subcase (`I.start ∈ I.dominoes ∧ I.Solvable`), derived from PCP
  undecidability by computable finite search over listed dominoes.

## References

* [E. L. Post, *A variant of a recursively unsolvable problem*][Post1946]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.PostCorrespondence

open Relation Turing StateTransition TM0.Universal

/-- The many-one reduction from the halting problem to separate-start MPCP over `Bool`: simulate
`univ` on the code as an `MInstance` (whose start domino does not belong to `dominoes`), then code
the instance in binary. -/
noncomputable def mReduction (c : Nat.Partrec.Code) : MInstance Bool :=
  (OfTM0.mInstance M₀' (input (Encodable.encode c))).subst boolCode

theorem eval_dom_iff_mReduction_solvable (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ (mReduction c).Solvable := by
  rw [mReduction, MInstance.solvable_subst_iff flatMap_boolCode_injective,
    ← OfTM0.eval_dom_iff_solvable, dom_M₀', univ_spec, Denumerable.ofNat_encode]

theorem primrec_mReduction : Primrec mReduction :=
  ((MInstance.primrec_subst primrec_boolCode).comp
    ((OfTM0.primrec_mInstance M₀').comp (primrec_input.comp Primrec.encode))).of_eq fun _ => rfl

/-! ### Undecidability -/

/-- The halting problem reduces to separate-start MPCP (`MInstance.Solvable`) over `Bool` via
`mReduction` (whose start domino is not in `dominoes`). -/
theorem halting_manyOneReducible_mSolvable :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ (MInstance.Solvable : MInstance Bool → Prop) :=
  ⟨mReduction, primrec_mReduction.to_comp,
    eval_dom_iff_mReduction_solvable⟩

/-- Separate-start MPCP (`MInstance.Solvable`, where `start` need not belong to `dominoes`) is
undecidable over the binary alphabet. See `not_computablePred_reusableStart_mSolvable_bool` for
the reusable-start subcase `I.start ∈ I.dominoes`. -/
theorem not_computablePred_mSolvable_bool :
    ¬ComputablePred (MInstance.Solvable : MInstance Bool → Prop) := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_mSolvable h)

/-- Separate-start MPCP (`MInstance.Solvable`, where `start` need not belong to `dominoes`) is
undecidable over every alphabet with two distinct letters. See
`not_computablePred_reusableStart_mSolvable` for the reusable-start subcase
`I.start ∈ I.dominoes`. -/
theorem not_computablePred_mSolvable {α : Type*} [Primcodable α] {a b : α} (hab : a ≠ b) :
    ¬ComputablePred (MInstance.Solvable : MInstance α → Prop) := fun h =>
  not_computablePred_mSolvable_bool
    (ComputablePred.computable_of_manyOneReducible (mSolvable_bool_manyOneReducible hab) h)

/-- The halting problem reduces to PCP over `Bool`: through MPCP over `Bool`, Sipser's reduction
to PCP over `Marked Bool`, and the binary code. -/
theorem halting_manyOneReducible_solvable :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ (Solvable : List (Domino Bool) → Prop) :=
  halting_manyOneReducible_mSolvable.trans
    (mSolvable_manyOneReducible.trans solvable_manyOneReducible_bool)

/-- **Post's correspondence problem is undecidable** over the binary alphabet
[Sipser2013, Theorem 5.15]. -/
theorem not_computablePred_solvable_bool :
    ¬ComputablePred (Solvable : List (Domino Bool) → Prop) := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_solvable h)

/-- **Post's correspondence problem is undecidable** over every alphabet with two distinct
letters. -/
theorem not_computablePred_solvable {α : Type*} [Primcodable α] {a b : α} (hab : a ≠ b) :
    ¬ComputablePred (Solvable : List (Domino α) → Prop) := fun h =>
  not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible (solvable_bool_manyOneReducible hab) h)

private theorem solvable_iff_exists_mem_mSolvable {α : Type*} (P : List (Domino α)) :
    Solvable P ↔ ∃ d ∈ P, (MInstance.mk d P).start ∈ (MInstance.mk d P).dominoes ∧
      (MInstance.mk d P).Solvable := by
  constructor
  · rintro ⟨_ | ⟨d, ds⟩, hne, hmem, heq⟩
    · exact absurd rfl hne
    · obtain ⟨hd, hds⟩ := List.forall_mem_cons.mp hmem
      exact ⟨d, hd, hd, ds, hds, by simpa [tops_cons, bottoms_cons] using heq⟩
  · rintro ⟨d, hd, -, ds, hds, heq⟩
    exact ⟨d :: ds, List.cons_ne_nil d ds, List.forall_mem_cons.mpr ⟨hd, hds⟩,
      by simpa [tops_cons, bottoms_cons] using heq⟩

/-- Independent consequence of PCP undecidability (`not_computablePred_solvable`): over any alphabet
with two distinct letters, the reusable-start MPCP subcase `I.start ∈ I.dominoes ∧ I.Solvable`
(matching the definition in [Sipser2013, §5.2, p. 228], where the designated start domino belongs to
the input list) is not a computable predicate. Proved by computable finite search testing each
listed domino as the start, rather than by a mapping reduction from Turing-machine acceptance. -/
theorem not_computablePred_reusableStart_mSolvable {α : Type*} [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred (fun I : MInstance α => I.start ∈ I.dominoes ∧ I.Solvable) := by
  intro h
  have hbody : ComputablePred (Function.uncurry fun (P : List (Domino α)) (d : Domino α) =>
      (MInstance.mk d P).start ∈ (MInstance.mk d P).dominoes ∧ (MInstance.mk d P).Solvable) :=
    h.comp (MInstance.primrec₂_mk.to_comp.comp Computable.snd Computable.fst)
  have hsol : ComputablePred (Solvable : List (Domino α) → Prop) :=
    (ComputablePred.exists_mem_list hbody Computable.id).of_eq fun P =>
      (solvable_iff_exists_mem_mSolvable P).symm
  exact not_computablePred_solvable hab hsol

/-- Independent consequence of PCP undecidability over the binary alphabet: the reusable-start MPCP
subcase `I.start ∈ I.dominoes ∧ I.Solvable` (the definition in [Sipser2013, §5.2, p. 228]) is not a
computable predicate, obtained by specializing `not_computablePred_reusableStart_mSolvable`. -/
theorem not_computablePred_reusableStart_mSolvable_bool :
    ¬ComputablePred (fun I : MInstance Bool => I.start ∈ I.dominoes ∧ I.Solvable) :=
  not_computablePred_reusableStart_mSolvable (by decide : true ≠ false)

end Cslib.PostCorrespondence
