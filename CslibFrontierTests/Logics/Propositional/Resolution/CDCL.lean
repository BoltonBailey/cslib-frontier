/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.CDCL.Watched
import CslibFrontier.Logics.Propositional.CNF.LRATRat -- shake: keep
import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation
import CslibFrontier.Logics.Propositional.Resolution.FromLRUP
import CslibFrontierTests.Logics.Propositional.CNF.LRAT
meta import CslibFrontier.Logics.Propositional.Resolution.FromLRUP
meta import CslibFrontierTests.Logics.Propositional.CNF.LRAT

/-! # Tests for eager CDCL and Resolution refutations from LRUP certificates -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/Resolution/CDCL.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.CDCL

open Cslib.Logic.PL Cslib.Algorithms.Lean.CDCL

variable {P : Trail → CNF ℕ → Clause ℕ → Prop}

private abbrev unit : CNF ℕ := [[(0, true)], [(1, true), (1, false)]]

-- No decision while a unit propagation applies, in particular not `¬a`.
example (l : Literal ℕ) : ¬ EagerStep P (.run [] unit) (.run [⟨l, true⟩] unit) := fun h => by
  generalize hS : (State.run [] unit : State) = S at h
  cases h with
  | decide _ hprop _ _ =>
    cases hS
    exact absurd (hprop [(0, true)] (by simp) (0, true) ⟨by simp, by simp⟩) (by simp [Trail.vars])

private abbrev blocked : CNF ℕ := [[(0, false)], [(1, true), (1, false)]]

private abbrev decided : Trail := [⟨(0, true), true⟩]

private theorem conflict : ¬ NoConflict blocked decided := fun h =>
  h [(0, false)] (by simp) (by decide)

-- No decision after a clause is false.
example (l : Literal ℕ) :
    ¬ EagerStep P (.run decided blocked) (.run (⟨l, true⟩ :: decided) blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | decide hconf _ _ _ =>
    cases hS
    exact conflict hconf

-- No unit propagation after a clause is false.
example (l : Literal ℕ) :
    ¬ EagerStep P (.run decided blocked) (.run (⟨l, false⟩ :: decided) blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | unitPropagate hconf _ _ _ =>
    cases hS
    exact conflict hconf
  | learn => simp [blocked] at hS

-- No restart after a clause is false.
example : ¬ EagerStep P (.run decided blocked) (.run [] blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | restart hconf _ =>
    cases hS
    exact conflict hconf

-- No restart while a unit propagation applies.
example : ¬ EagerStep P (.run [] unit) (.run [] unit) := by
  suffices ∀ S, S = .run [] unit → ¬ EagerStep P S (.run [] unit) from this _ rfl
  intro S hS h
  cases h with
  | restart _ hprop =>
    cases hS
    exact absurd (hprop [(0, true)] (by simp) (0, true) ⟨by simp, by simp⟩) (by simp [Trail.vars])

-- Restart succeeds from a non-conflicting trail with no remaining unit propagations.
example : EagerStep P (.run [⟨(0, true), false⟩] unit) (.run [] unit) := by
  refine .restart (fun c hc hfalse => ?_) (fun r hr l hl => ?_)
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact absurd (hfalse (0, true) (by simp)) (by decide)
    · obtain rfl := List.mem_singleton.1 hc
      exact absurd (hfalse (1, true) (by simp)) (by decide)
  · rcases List.mem_cons.1 hr with rfl | hr
    · obtain rfl := List.mem_singleton.1 hl.1
      simp [Trail.vars]
    · obtain rfl := List.mem_singleton.1 hr
      rcases List.mem_cons.1 hl.1 with rfl | hl1
      · exact absurd (hl.2 (1, false) (by simp) (by decide)) (by decide)
      · obtain rfl := List.mem_singleton.1 hl1
        exact absurd (hl.2 (1, true) (by simp) (by decide)) (by decide)

private abbrev cascade : CNF ℕ :=
  [[(0, false), (1, true)], [(0, false), (1, false)],
   [(2, false), (0, true), (3, true)], [(2, false), (0, true), (3, false)],
   [(2, true), (4, true)], [(2, true), (4, false)]]

private abbrev cascadeConflict : Trail :=
  [⟨(3, true), false⟩, ⟨(0, false), true⟩, ⟨(2, true), true⟩]

-- After first-UIP backjumping on `cascade`, `NoConflict` holds while `(1, true)` is unit-implied,
-- so restarting before completing unit propagation is forbidden.
example :
    let F' := firstUIP cascadeConflict cascade :: cascade
    let M' : Trail := [⟨(0, true), false⟩, ⟨(2, true), true⟩]
    NoConflict F' M' ∧ ¬ EagerStep P (.run M' F') (.run [] F') := by
  intro F' M'
  refine ⟨fun c hc => ?_, fun h => ?_⟩
  · have hF' : ∀ c ∈ F', ¬ M'.Falsifies c := by decide
    exact hF' c hc
  · generalize hS : (State.run M' F' : State) = S at h
    cases h with
    | restart _ hprop =>
      cases hS
      exact absurd (hprop [(0, false), (1, true)] (by simp [F', cascade]) (1, true)
        ⟨by simp, by decide⟩) (by decide)

-- A literal falsified before the newest decision does not make a clause asserting.
example : ¬ IsAssertingClause blocked [⟨(1, true), true⟩, ⟨(0, true), true⟩] [(0, false)] :=
  fun h => by
    obtain ⟨u, hu, hnew, _⟩ := h.asserting.2
    obtain rfl := List.mem_singleton.1 hu
    exact hnew (by decide)

private abbrev square : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

private abbrev conflicting : Trail := [⟨(1, true), false⟩, ⟨(0, false), true⟩]

-- First-UIP analysis learns `a`, listed once for each of the two clauses resolved.
example : firstUIP conflicting square = [(0, true), (0, true)] := by decide

private theorem eager : EagerTrail square conflicting :=
  .implied (r := [(0, true), (1, true)])
    (.decision .nil (fun c hc hfalse => by
        have hne : ∀ c ∈ square, c ≠ [] := by decide
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hne c hc)
        simpa [Trail.lits] using hfalse x hx)
      (fun r hr l hl => by
        have hlen : ∀ r ∈ square, ∀ x ∈ r, ∃ y ∈ r, y ≠ x := by decide
        obtain ⟨y, hy, hne⟩ := hlen r hr l hl.1
        exact absurd (hl.2 y hy hne) (by simp [Trail.lits]))
      (by simp [Trail.vars]) (by decide))
    (by simp) ⟨by simp, by decide⟩ (by decide)

-- The learning step jumps back to level `0` and asserts `a`.
example : EagerStep (fun M F C => C = firstUIP M F) (.run conflicting square)
    (.run [⟨(0, true), false⟩] (firstUIP conflicting square :: square)) := by
  have hconf : ¬ NoConflict square conflicting := fun h =>
    h [(0, true), (1, false)] (by simp) (by decide)
  refine .learn (N := [⟨(1, true), false⟩]) (M₀ := []) (d := (0, false)) hconf rfl
    (isAssertingClause_firstUIP eager ⟨⟨(0, false), true⟩, by simp, rfl⟩ hconf) (by decide)
    (by decide) (by simp [Trail.vars]) fun N' d' M' h => by simp at h

-- From `¬a`, unit propagation derives both `b` and `¬b`.
example : OneProvable square [(0, true)] := by
  have ha : UnitDerives square [(0, false)] (0, false) := .assume (by simp)
  have hb (b : Bool) : UnitDerives square [(0, false)] (1, b) :=
    .propagate (r := [(0, true), (1, b)]) (by cases b <;> simp) (by simp) fun x hx hne => by
      obtain rfl : x = (0, true) := by simpa [hne] using hx
      exact ha
  exact .inr ⟨(1, true), hb true, hb false⟩

private theorem nothing_derived (l : Literal ℕ) : ¬ UnitDerives square [] l := fun h => by
  induction h with
  | assume h => simp at h
  | @propagate r l hr hl _ ih =>
    have hlen : ∀ r ∈ square, ∀ x ∈ r, ∃ y ∈ r, y ≠ x := by decide
    obtain ⟨y, hy, hne⟩ := hlen r hr l hl
    exact ih y hy hne

-- With nothing assumed there is no unit clause, so `a` is not absorbed at `a`.
example : ¬ AbsorbsAt square [(0, true)] (0, true) := by
  have h : negationsExcept [(0, true)] (0, true) = [] := by decide
  rw [AbsorbsAt, h]
  rintro ((⟨r, hr, h⟩ | ⟨l, h, _⟩) | h)
  · have hne : ∀ r ∈ square, r ≠ [] := by decide
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r (hne r hr)
    exact nothing_derived _ (h x hx)
  · exact nothing_derived _ h
  · exact nothing_derived _ h

end CslibFrontierTests.Logics.Propositional.Resolution.CDCL
end

/-! ## Logics/Propositional/Resolution/FromLRUP.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.FromLRUP

open Cslib.Logic.PL Cslib.Algorithms.Lean Std.Tactic.BVDecide

/-- A resolution-proof checker: every line, listed from last to first, is a clause of `φ` or the
resolvent of two lines below it on a variable occurring positively in the first and negatively in
the second. -/
private def checkProof (φ : CNF ℕ) : List (Clause ℕ) → Bool
  | [] => true
  | c :: ls => checkProof φ ls && (φ.contains c || ls.any fun c₁ => ls.any fun c₂ =>
      c₁.any fun l => l.2 && c₂.contains (l.1, false) && c == c₁.resolvent c₂ l.1)

/-- Every clause over two variables. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation: the unit clause `a`, then the empty clause. -/
private abbrev cert : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

example : φ.lrupToProof cert = some
    [[], [(0, false), (0, false)], [(0, true), (0, true)], [(0, true), (1, true)],
      [(0, true), (1, false)], [(0, false), (1, true)], [(0, false), (1, false)]] := by
  decide +kernel

-- The bound: 4 clauses and the smaller of 5 hints and 2 steps times 2 variables.
example : φ.RefutableInSize 8 :=
  (CNF.refutableInSize_of_checkLRUP (φ := φ) (cert := cert) (by decide)).mono (by decide)

/-- A full-LRAT refutation through a fresh variable `x` using RAT steps: accepted by
`CNF.checkLRATRat`, rejected by `CNF.checkLRUP` and `CNF.lrupToProof`. -/
private abbrev certRat : Array LRAT.IntAction :=
  #[.addRat 5 #[3] (3, true) #[] #[], .addRat 6 #[-3, 1] (3, false) #[] #[(5, #[1, 2])],
    .addRup 7 #[1] #[6, 5], .addEmpty 8 #[7, 3, 4]]

example : φ.checkLRATRat certRat = true ∧ φ.checkLRUP certRat = false ∧
    φ.lrupToProof certRat = none := by
  decide +kernel

/-- PHP(3, 2), the library's pigeonhole formula with pigeon `i` in hole `j` as `2 * i + j`. -/
private abbrev php : CNF ℕ := (CNF.pigeonhole 3 2).relabel fun x => 2 * x.1.val + x.2.val

/-- The translation of the solver's certificate for PHP(3, 2) is a refutation of 19 lines. -/
example : (match CDCL.solve php with
    | .unsat c => match php.lrupToProof c with
      | some ls => checkProof php ls && ls.contains [] && ls.length == 19 &&
          (php.length, CNF.lrupHintCount c.toList, c.size) == (9, 12, 2)
      | none => false
    | .sat _ => false) = true := by
  decide +kernel

-- CaDiCaL's RUP-only certificate for PHP(5, 4): 45 clauses, 380 hints and 55 steps.
/-- info: true -/
#guard_msgs in
#eval match CNF.LRAT.php.lrupToProof CNF.LRAT.phpCert with
  | some ls => checkProof CNF.LRAT.php ls && ls.contains [] && ls.length == 377
  | none => false

end CslibFrontierTests.Logics.Propositional.Resolution.FromLRUP
end
