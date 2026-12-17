/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)
-- module: exempt (kernel decide reduction and #print axioms audits)

import CslibFrontier.Logics.Temporal.LTLToBuchiAndSatisfiability

/-!
# Tests for `LTLToBuchiAndSatisfiability`

Computable `decide` evaluations of `decideLTLSat`, `decideLTLValid`, and
`KripkeStructure.decideModels` (including `AP = Empty` and infinite `AP = ℕ`), concrete
non-vacuous witnesses for Fischer–Ladner closure, Vardi–Wolper compilation, Sistla–Clarke small
lassos, Lamport stuttering invariance, and Wolper's separation, `assert_not_exists Complex`
verification, and `#print axioms` audits for every public theorem in
`CslibFrontier.Logics.Temporal.LTLToBuchiAndSatisfiability`.
-/

assert_not_exists Complex

namespace CslibFrontierTests.LTLToBuchiAndSatisfiability

open Cslib Cslib.Logic.LTL

/-! ### Computable `decideLTLSat` and `decideLTLValid` checks (`by decide`) -/

/-- Atomic proposition `p` is computably satisfiable over `AP = Unit`. -/
example : decideLTLSat (Formula.atom () : Formula Unit) = true := by decide

/-- Contradiction `p ∧ ¬ p` is computably unsatisfiable over `AP = Unit`. -/
example : decideLTLSat (Formula.and (.atom ()) (.neg (.atom ())) : Formula Unit) = false := by
  decide

/-- Temporal next formula `X p` is computably satisfiable over `AP = Unit`. -/
example : decideLTLSat (Formula.next (.atom ()) : Formula Unit) = true := by decide

/-- Boundary `AP = Empty`: `⊤` is satisfiable and valid, while `⊥` is unsatisfiable. -/
example : decideLTLSat (Formula.top : Formula Empty) = true := by decide
example : decideLTLSat (Formula.bot : Formula Empty) = false := by decide
example : decideLTLValid (Formula.top : Formula Empty) = true := by decide
example : decideLTLValid (Formula.atom () : Formula Unit) = false := by decide

/-- Soundness transfer from computable `decideLTLSat` to semantic `Satisfiable`. -/
example : (Formula.next (.atom ()) : Formula Unit).Satisfiable :=
  (decideLTLSat_and_Valid_iff (Formula.next (.atom ()) : Formula Unit)).1.mp (by decide)

/-- Soundness transfer from computable `decideLTLValid` to semantic `Valid`. -/
example : (Formula.top : Formula Empty).Valid :=
  (decideLTLSat_and_Valid_iff (Formula.top : Formula Empty)).2.mp (by decide)

/-! ### Computable finite Kripke model checking (`KripkeStructure.decideModels`) -/

/-- Two-state toggling Kripke structure `false ↔ true` labeled by `p : Unit`. -/
private def toggleKripke : KripkeStructure Bool Unit where
  init := {s | s = false}
  step s := {s' | s' = !s}
  label s _ := s

private instance : DecidablePred (· ∈ toggleKripke.init) := fun s =>
  inferInstanceAs (Decidable (s = false))

private instance (s : Bool) : DecidablePred (· ∈ toggleKripke.step s) := fun s' =>
  inferInstanceAs (Decidable (s' = !s))

/-- `toggleKripke ⊨ X p` is computably verified by `decide`. -/
example : toggleKripke.decideModels (.next (.atom ())) = true := by decide

/-- `toggleKripke ⊭ p` (since initial state `false` has `label false () = false`). -/
example : toggleKripke.decideModels (.atom ()) = false := by decide

example : toggleKripke.decideModels (.eventually (.atom ())) = true := by
  apply (toggleKripke.decideModels_eq_true_iff _).mpr
  intro π h0 hstep
  refine ⟨1, Nat.zero_le _, ?_, fun _ _ _ => not_false⟩
  change π 1 = true
  exact (show π 1 = !π 0 from hstep 0).trans (by rw [show π 0 = false from h0]; rfl)

-- On the toggle, the right side first holds at time one. The left must hold at time zero.
example : toggleKripke.decideModels (.until (.neg (.atom ())) (.atom ())) = true := by
  apply (toggleKripke.decideModels_eq_true_iff _).mpr
  intro π h0 hstep
  refine ⟨1, Nat.zero_le _, ?_, ?_⟩
  · change π 1 = true
    exact (show π 1 = !π 0 from hstep 0).trans (by rw [show π 0 = false from h0]; rfl)
  · intro k _ hk
    change π k ≠ true
    rw [show k = 0 by omega, show π 0 = false from h0]
    decide

example : toggleKripke.decideModels (.until (.atom ()) (.atom ())) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  let π : ℕ → Bool := Nat.rec false (fun _ b => !b)
  obtain ⟨j, _, hp, hpre⟩ := (toggleKripke.decideModels_eq_true_iff _).mp h π rfl (fun _ => rfl)
  cases j with
  | zero => exact Bool.false_ne_true hp
  | succ j => exact Bool.false_ne_true (hpre 0 le_rfl (Nat.succ_pos j))

/-- Transfer to semantic `ModelsForall` via `decideModels_eq_true_iff`. -/
example : toggleKripke.ModelsForall (.next (.atom ())) :=
  (toggleKripke.decideModels_eq_true_iff (.next (.atom ()))).mp (by decide)

/-- Infinite proposition set `AP = ℕ`: `decideModels` needs only `[DecidableEq ℕ]`. -/
private def natLabelKripke : KripkeStructure Bool ℕ where
  init := {s | s = false}
  step s := {s' | s' = !s}
  label s n := decide (s = true ∧ n = 0)

private instance : DecidablePred (· ∈ natLabelKripke.init) := fun s =>
  inferInstanceAs (Decidable (s = false))

private instance (s : Bool) : DecidablePred (· ∈ natLabelKripke.step s) := fun s' =>
  inferInstanceAs (Decidable (s' = !s))

example : natLabelKripke.decideModels (.next (.atom 0)) = true := by decide
example : natLabelKripke.decideModels (.next (.atom 1)) = false := by decide

/-! ### Non-vacuous witnesses for Fischer–Ladner, Vardi–Wolper, lassos, stuttering, and Wolper -/

/-- Concrete Fischer–Ladner closure bounds on `F p`. -/
example :
    let φ : Formula Unit := Formula.eventually (.atom ())
    φ ∈ φ.flClosure ∧ φ.subformulaList.length ≤ φ.size ∧ φ.untilList.length ≤ φ.size ∧
    φ.flClosure.card ≤ 2 * φ.size := by
  have h := Formula.card_flClosure_le (Formula.eventually (.atom ()) : Formula Unit)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Concrete Sistla–Clarke small-lasso witness for `X p`. -/
example :
    let φ : Formula Unit := Formula.next (.atom ())
    ∃ (u v : List (Unit → Bool)) (hv : v ≠ []),
      u.length ≤ (φ.size + 1) * 2 ^ φ.size ∧
      v.length ≤ (φ.size + 1) * 2 ^ φ.size ∧
      u.length + v.length ≤ (φ.size + 2) * 2 ^ (2 * φ.size + 1) ∧
      φ.Models (u ++ω ωSequence.cycle v hv) 0 :=
  (satisfiable_iff_small_lasso (Formula.next (.atom ()) : Formula Unit)).mp
    ((decideLTLSat_and_Valid_iff (Formula.next (.atom ()) : Formula Unit)).1.mp (by decide))

/-- The first true position of this trace discharges the eventuality. -/
example : (Formula.eventually (.atom ()) : Formula Unit).Models
    ⟨fun k _ => decide (k = 1)⟩ 0 :=
  (Formula.models_derived_and_until_unfold ⟨fun k _ => decide (k = 1)⟩ 0 (.atom ()) .bot).1.mpr
    ⟨1, Nat.zero_le 1, rfl⟩

/-- Concrete witness for `Formula.models_derived_and_until_unfold` on `G p`. -/
example : (Formula.always (.atom ()) : Formula Unit).Models ⟨fun _ _ => true⟩ 0 :=
  (Formula.models_derived_and_until_unfold ⟨fun _ _ => true⟩ 0 (.atom ()) .bot).2.1.mpr
    (fun _ _ => rfl)

/-- Concrete witness for Lamport stuttering invariance on `F p`. -/
example :
    (Formula.eventually (.atom ()) : Formula Unit).Models ⟨fun k _ => decide (k = 1)⟩ 0 ↔
    (Formula.eventually (.atom ()) : Formula Unit).Models ⟨fun k _ => decide (k = 2)⟩ 0 := by
  have hst : StutterEquiv ⟨fun (k : ℕ) (_ : Unit) => decide (k = 1)⟩
      ⟨fun (k : ℕ) (_ : Unit) => decide (k = 2)⟩ := by
    refine ⟨id, fun m => if m = 0 then 0 else m + 1, strictMono_id, ?_, rfl, rfl,
      fun m k₁ k₂ h1a h1b h2a h2b => ?_⟩
    · intro a b hab
      dsimp only
      split_ifs <;> omega
    · funext _
      have hk₁ : k₁ = m := by dsimp only [id] at h1a h1b; omega
      rw [hk₁]
      dsimp only at h2a h2b
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h2a h2b
        have h1 : (0 : ℕ) ≠ 1 := by omega
        have h2 : k₂ ≠ 2 := by omega
        simp only [ωSequence.get_fun, decide_eq_false h1, decide_eq_false h2]
      · by_cases hm1 : m = 1
        · subst hm1
          simp only [one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, and_false] at h2a h2b
          have hk₂ : k₂ = 2 := by omega
          subst hk₂
          rfl
        · have hm_ne : m + 1 ≠ 0 := by omega
          simp only [hm0, hm_ne, ↓reduceIte] at h2a h2b
          have h2 : k₂ ≠ 2 := by omega
          simp only [ωSequence.get_fun, decide_eq_false hm1, decide_eq_false h2]
  exact Formula.models_iff_of_stutterEquiv rfl hst

/-- Concrete non-vacuous instantiation of `strictlyAlternating_separates_nextFree`. -/
example :
    ¬ ∃ φ : Formula Unit, φ.isNextFree = true ∧
      φ.omegaLang = ⟨{w | ∀ k : ℕ, w k () = decide (k % 2 = 0)}⟩ :=
  (strictlyAlternating_separates_nextFree ()).2

/-- Concrete non-vacuous instantiation of `models_puncturedWord_iff` on `X p` (`size = 2`). -/
example :
    (Formula.next (.atom ()) : Formula Unit).Models (puncturedWord () 2) 0 ↔
    (Formula.next (.atom ()) : Formula Unit).Models (puncturedWord () 3) 0 :=
  models_puncturedWord_iff () (Formula.next (.atom ())) (by decide)

/-- Concrete non-vacuous instantiation of Wolper's separation (`LTL ⊊ NBA`). -/
example :
    (evenPosTrue ()).IsRegular ∧ ¬ ∃ φ : Formula Unit, φ.omegaLang = evenPosTrue () :=
  ⟨(wolper_evenPosTrue_not_ltl_definable ()).2.1, (wolper_evenPosTrue_not_ltl_definable ()).2.2⟩

/-! ### Standard-axiom audits (`#print axioms`) on every public theorem -/

/--
info: 'Cslib.Logic.LTL.Formula.models_derived_and_until_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.Formula.models_derived_and_until_unfold

/--
info: 'Cslib.Logic.LTL.Formula.card_flClosure_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.Formula.card_flClosure_le

/--
info: 'Cslib.Logic.LTL.ltlToBuchi_omegaLang_and_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.ltlToBuchi_omegaLang_and_card

/--
info: 'Cslib.Logic.LTL.satisfiable_iff_small_lasso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.satisfiable_iff_small_lasso

/--
info: 'Cslib.Logic.LTL.decideLTLSat_and_Valid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.decideLTLSat_and_Valid_iff

/--
info: 'Cslib.Logic.LTL.KripkeStructure.decideModels_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.KripkeStructure.decideModels_eq_true_iff

/--
info: 'Cslib.Logic.LTL.Formula.models_iff_of_stutterEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.Formula.models_iff_of_stutterEquiv

/--
info: 'Cslib.Logic.LTL.strictlyAlternating_separates_nextFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.strictlyAlternating_separates_nextFree

/--
info: 'Cslib.Logic.LTL.models_puncturedWord_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.models_puncturedWord_iff

/--
info: 'Cslib.Logic.LTL.wolper_evenPosTrue_not_ltl_definable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.LTL.wolper_evenPosTrue_not_ltl_definable

end CslibFrontierTests.LTLToBuchiAndSatisfiability
