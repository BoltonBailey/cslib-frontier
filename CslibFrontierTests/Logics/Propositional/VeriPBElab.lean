/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.PropagateSound
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Spec
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.PropagateSound

/-! # Tests for VeriPB elaborator, engine, version 2.0, and CaDiCaL proofs -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBAugValid.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBAugValid

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Elab

/-- The unsatisfiable formula `x₁`, `¬x₁`. -/
def contra : List PBConstr := [⟨[(1, (0, true))], 1⟩, ⟨[(1, (0, false))], 1⟩]

/-- `f 2; rup >= 1; output NONE; conclusion UNSAT;`. -/
def contraProof : AProof := ⟨some 2, [.rup ⟨[], 1⟩ none], none, .unsat none⟩

/-- The proof is valid: propagating `x₁` and then `¬x₁` meets a conflict. -/
example : AugValid contra none none contraProof .unsat :=
  ⟨rfl, rfl, _,
    .cons (.rup [.id 1, .id 2] trivial (fun h _ => by cases h <;> trivial) (by decide)) .nil,
    .unsat (j := 3) trivial (by decide)⟩

/-- A proof of `UNSAT` without rules is not valid for the satisfiable formula `x₁`. -/
example : ¬ AugValid [⟨[(1, (0, true))], 1⟩] none none ⟨none, [], none, .unsat none⟩ .unsat :=
  fun h => not_satisfiable_of_augValid h (fun _ => true) (by decide)

/-- `x1`, `-x1` in DIMACS. -/
def contraCNF : String := "p cnf 1 2
1 0
-1 0
"

#guard (checkAugmentedDIMACS contraCNF "pseudo-Boolean proof version 3.0
f 2;
ea 1 x1 >= 1 : 1;
pol 3 2 +;
output NONE;
conclusion UNSAT : -1;
end pseudo-Boolean proof;
").any (· matches .unsat _)

#guard (checkAugmentedDIMACS contraCNF "pseudo-Boolean proof version 3.0
f 2;
ea 1 ~x1 >= 1 : 1;
pol 3 2 +;
output NONE;
conclusion UNSAT : -1;
end pseudo-Boolean proof;
").isNone

#guard (checkAugmentedDIMACS contraCNF "pseudo-Boolean proof version 3.0
f 2;
start_time").isNone

end CslibFrontierTests.Logics.Propositional.VeriPBAugValid
end

/-! ## Logics/Propositional/VeriPBEngine.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBEngine

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Elab

/-- The constraint `x₁ ≥ 1`. -/
def pos : PBConstr := ⟨[(1, (1, true))], 1⟩

/-- The constraint `¬x₁ ≥ 1`. -/
def neg : PBConstr := ⟨[(1, (1, false))], 1⟩

/-- The contradiction `0 ≥ 1`. -/
def falsum : PBConstr := ⟨[], 1⟩

/-- The engine holding `x₁`, named by the kernel hint `1`. -/
def e₁ : Engine := (Engine.new.add pos (.id 1)).1

/-- The engine holding `x₁` and `¬x₁`, named by the kernel hints `1` and `2`. -/
def e₂ : Engine := (e₁.add neg (.id 2)).1

/-- The kernel database with `x₁` as `1` and `¬x₁` as `2`. -/
def db : List (ℕ × PBConstr) := [(1, pos), (2, neg)]

-- The engine finds a conflict for the negation of `0 ≥ 1` from `x₁` and `¬x₁`, and none from `x₁`.
#guard (e₂.rupHints falsum.negate).2.isSome
#guard !(e₁.rupHints falsum.negate).2.isSome

/-- The hints and constraints of the engine `e₂`, by engine index. -/
def D₂ : ℕ → Option (Hint × PBConstr) :=
  Function.update (Function.update (fun _ => none) (Engine.new.add pos (.id 1)).2
    (some (.id 1, pos))) (e₁.add neg (.id 2)).2 (some (.id 2, neg))

/-- The engine is built by its operations, holding `x₁` and `¬x₁` under their hints. -/
theorem e₂_built : Engine.Built e₂ D₂ := .add _ _ (.add _ _ .new)

/-- The database holds each constraint of the engine under its hint. -/
theorem db_holds : ∀ i h c, D₂ i = some (h, c) → resolve db falsum.negate h = some c := by
  intro i h c hD
  simp only [D₂, Function.update_apply] at hD
  split_ifs at hD <;> cases hD <;> rfl

/-- **The engine's verdict is a RUP proof**: given the conflict the engine reports (checked
above by `#guard`), `0 ≥ 1` follows from the database by the kernel's `rup`. -/
example (hr : (e₂.rupHints falsum.negate).2.isSome = true) : ∃ hs, rup db falsum hs = true :=
  e₂_built.rup_of_rupHints db_holds hr

end CslibFrontierTests.Logics.Propositional.VeriPBEngine
end

/-! ## Logics/Propositional/VeriPBElab.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBElab

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Elab

/-- PHP(3, 2): three pigeons `xᵢ` in two holes. -/
def php32 : String := "* #variable= 6 #constraint= 5
1 x1 1 x2 >= 1 ;
1 x3 1 x4 >= 1 ;
1 x5 1 x6 >= 1 ;
1 ~x1 1 ~x3 1 ~x5 >= 2 ;
1 ~x2 1 ~x4 1 ~x6 >= 2 ;
"

/-- An augmented proof of PHP(3, 2). The constraints derived at level `1` are wiped before the
final sum, which needs none of them. -/
def php32Proof : String := "pseudo-Boolean proof version 3.0
f 5;
setlvl 1;
rup 1 ~x1 1 ~x3 >= 1 ;
@a rup 1 x2 1 x4 >= 1 ;
ia 1 x2 1 x4 1 x6 >= 1 : @a ;
e 1 x2 1 x4 1 x6 >= 1 : -1 ;
del spec 1 x2 1 x4 1 x6 >= 1 ;
pol -2 -3 + ;
wiplvl 1;
pol 1 2 + 3 + 4 + 5 + ;
output NONE;
conclusion UNSAT;
end pseudo-Boolean proof;
"

-- The kernel proof is trimmed to the final sum, the constraint `6`.
#guard checkAugmented php32 php32Proof == some (.unsat 6)

-- A derived constraint that nothing uses is trimmed.
#guard (elaborate [] none none "pseudo-Boolean proof version 3.0\nrup >= 0 ;\noutput NONE;
conclusion NONE;\nend pseudo-Boolean proof;").toOption.map (·.proof.steps.length) == some 0

-- A step that is not RUP is rejected.
#guard (checkAugmented php32
  (php32Proof.replace "rup 1 ~x1 1 ~x3 >= 1" "rup 1 x1 1 x2 >= 2")).isNone
-- So is a wrong `e` check, and a premise that does not imply the `ia` constraint.
#guard (checkAugmented php32 (php32Proof.replace "1 x6 >= 1 : -1" "1 x6 >= 2 : -1")).isNone
#guard (checkAugmented php32 (php32Proof.replace "1 x6 >= 1 : @a" "1 x6 >= 1 : 1")).isNone
-- After `wiplvl 1`, the constraints of level `1` are gone.
#guard (checkAugmented php32 (php32Proof.replace "pol 1 2 + 3 + 4 + 5 +" "pol -1 1 +")).isNone

-- The count of an `ENUMERATION` conclusion must be a number.
#guard match elaborate [] none none "pseudo-Boolean proof version 3.0\noutput NONE;
conclusion ENUMERATION_PARTIAL x1 ;\nend pseudo-Boolean proof;" with
  | .ok _ => false
  | .error e => (e.splitOn "expected a number, found `x1`").length == 2

/-- A formula for the `pol` operations of the augmented format. -/
def cuts : String := "* #variable= 4 #constraint= 3
3 x1 2 x2 2 x3 1 x4 >= 4 ;
1 ~x1 1 ~x2 >= 1 ;
3 ~x1 2 x2 >= 3 ;
"

/-- Mixed-integer-rounding cuts `n` and `m`, division in variable form `c`, and `-`. -/
def cutsProof : String := "pseudo-Boolean proof version 3.0
f 3;
pol 1 3 n 2 + ;
e 1 x3 1 x4 >= 1 : -1 ;
pol 3 2 c ;
e 1 ~x1 1 x2 >= 1 : -1 ;
pol 3 2 d ;
e 2 ~x1 1 x2 >= 2 : -1 ;
pol 1 x4 w 1 - ;
e 3 x1 2 x2 2 x3 >= 2 : -1 ;
pol 1 3 m ;
e 1 x1 1 x2 1 x3 1 x4 >= 2 : -1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented cuts cutsProof == some .noClaim
#guard (checkAugmented cuts (cutsProof.replace "1 x3 1 x4 >= 1 : -1" "1 x3 1 x4 >= 2 : -1")).isNone

/-- `red` with its goal autoproven by RUP, `pbc` without a subproof, `core range` and
`del range`. -/
def redProof : String := "pseudo-Boolean proof version 3.0
f 5;
red 1 ~x1 1 ~x2 >= 1 : x1 -> 0 ;
pbc 1 ~x1 1 ~x2 >= 1 ;
core range 6 8 ;
del range 6 8 ;
pol 1 2 + 3 + 4 + 5 + ;
output NONE;
conclusion UNSAT : -1;
end pseudo-Boolean proof;
"

#guard checkAugmented php32 redProof == some (.unsat 11)

/-- `pbc` without a subproof: `C` takes the next number, `6`, and `¬C` takes none, so the next
step is `7`. VeriPB 3.0.2 numbers them so; it rejects the references `7` and `8` below as out of
bounds. -/
def pbcNumbering (c d : String) : String := s!"pseudo-Boolean proof version 3.0
f 5;
pbc 1 ~x1 1 ~x3 >= 1 ;
e 1 ~x1 1 ~x3 >= 1 : {c} ;
rup 1 ~x2 1 ~x4 >= 1 ;
e 1 ~x2 1 ~x4 >= 1 : {d} ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented php32 (pbcNumbering "6" "7") == some .noClaim
-- With `¬C` numbered `6`, as before, `C` would be `7` and the `rup` step `8`.
#guard checkAugmented php32 (pbcNumbering "7" "8") == none
#guard checkAugmented php32 (pbcNumbering "6" "8") == none

/-! Goals autoproven by syntactic implication (§5.5.2), as VeriPB 3.0.2 autoproves them
(`Proofgoal::autoprove`): by the additional premise `¬C`, by `D` for the goal `D|ω`, by another
constraint of the database, and by a constraint of the database once the assignment propagated at
the root is substituted. None of these goals follows by RUP, and the kernel format autoproves
none of them. Each rejected variant is rejected by VeriPB too. -/

/-- A red step without a subproof. -/
def redOnly (f : ℕ) (red : String) : String := s!"pseudo-Boolean proof version 3.0
f {f};
{red}
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The goal `D|ω` of the first constraint is `y₁ + ⋯ + y₅ ≥ 2`, which the second implies. -/
def implOther : String := "* #variable= 6 #constraint= 2
1 x1 1 y1 1 y2 1 y3 1 y4 1 y5 >= 2 ;
1 y1 1 y2 1 y3 1 y4 >= 2 ;
"

#guard checkAugmented implOther (redOnly 2 "red 1 ~x1 >= 1 : x1 -> 0 ;") == some .noClaim
-- With `y₆` in the second constraint, nothing implies the goal.
#guard checkAugmented (implOther.replace "1 y4 >= 2" "1 y4 1 y6 >= 2")
  (redOnly 2 "red 1 ~x1 >= 1 : x1 -> 0 ;") == none

/-- The goal `D|ω` is `2 y₁ + y₂ + ⋯ + y₅ ≥ 2`, which `¬C` implies by saturation, but not
weakly. -/
def implPremise : String := "* #variable= 7 #constraint= 1
1 x2 2 y1 1 y2 1 y3 1 y4 1 y5 >= 2 ;
"

#guard checkAugmented implPremise
  (redOnly 1 "red 5 ~y1 1 ~y2 1 ~y3 1 ~y5 7 ~x1 7 ~x2 >= 7 : x2 -> 0 ;") == some .noClaim
#guard checkAugmented implPremise
  (redOnly 1 "red 3 ~y1 1 ~y2 1 ~y3 1 ~y5 7 ~x1 7 ~x2 >= 7 : x2 -> 0 ;") == none

/-- With `x₁ ↦ ¬y₁`, the goal `D|ω` is `3 y₁ + y₂ + y₃ + y₅ ≥ 2`, which `D` implies by saturation,
but not weakly. -/
def implSelf : String := "* #variable= 7 #constraint= 1
2 x1 5 y1 1 y2 1 y3 1 y5 >= 4 ;
"

#guard checkAugmented implSelf (redOnly 1 "red 1 z1 >= 1 : z1 -> 1 x1 -> ~y1 ;") == some .noClaim
-- With `x₁ ↦ y₂`, the goal `5 y₁ + 3 y₂ + y₃ + y₅ ≥ 4` is not implied.
#guard checkAugmented implSelf (redOnly 1 "red 1 z1 >= 1 : z1 -> 1 x1 -> y2 ;") == none

/-- VeriPB's instance `tests/instances/correct/version3/autoproving.opb`: `¬C` propagates
`a₃ = a₄ = 0`, and with these values substituted the first constraint implies its goal
`a₁ + a₂ + x₁ + ⋯ + x₄ ≥ 3`. -/
def implSubst : String := "* #variable= 2 #constraint= 10
1 a1 1 a2 1 a3 1 x1 1 x2 1 x3 1 x4 >= 3 ;
1 a1 1 z1 1 z2 >= 1 ;
1 z1 1 z2 1 z3 >= 1 ;
1 z1 1 z2 1 ~z3 >= 1 ;
1 a1 1 y1 1 y2 1 y3 1 y4 1 y5 >= 3 ;
1 a2 1 y1 1 y2 1 y3 1 y4 1 y5 >= 3 ;
"

/-- VeriPB's proof `autoproving.pbp`. -/
def implSubstProof : String := "pseudo-Boolean proof version 3.0
red 1 a3 1 a4 >= 1 : a1 a2 a2 a1 a3 0 a4 1;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented implSubst implSubstProof == some .noClaim
-- The unit `¬a₃`, the propagated value on the variables of the constraint and the goal, is
-- derived by a hinted `rup` before the implication.
#guard match elaborate (((Text.parseOPB implSubst).map (·.constraints)).getD []) none none
    implSubstProof (Text.opbNames implSubst) with
  | .ok ⟨⟨[.red _ _ (some items) _], _⟩, _, N⟩ =>
    items.any fun
      | .goal _ (.rup c _ :: _) _ => c.degree == 1 &&
        c.terms.map (fun t => (N.name (PBConstr.termVar t), PBConstr.termPos t)) == [("a3", false)]
      | _ => false
  | _ => false
-- With `¬a₄` in place of `a₃`, the substituted constraint `a₁ + a₂ + x₁ + ⋯ + x₄ ≥ 2` is too
-- weak.
#guard checkAugmented (implSubst.replace "1 a2 1 a3 1 x1" "1 a2 1 ~a4 1 x1") implSubstProof ==
  none

/-- The goal `C₃|ω` of a checked deletion of the first constraint with `x₁ ↦ 1` is
`y₁ + ⋯ + y₄ ≥ 2`. `C₂` and `¬C₁` propagate `a₁ = x₁ = 0`, and with these values substituted
`¬C₁` becomes `y₁ + y₂ + y₃ ≥ 2`, which implies the goal. -/
def implCore : String := "* #variable= 6 #constraint= 3
3 x1 1 ~a1 1 ~y1 1 ~y2 1 ~y3 >= 3 ;
1 ~a1 >= 1 ;
1 ~x1 1 y1 1 y2 1 y3 1 y4 >= 2 ;
"

/-- A checked deletion of the first constraint with `x₁ ↦ 1`, ending with `e`. -/
def delcX1 (e : String) : String := s!"pseudo-Boolean proof version 3.0
f 3;
delc 1 : x1 -> 1 {e}
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

-- In a core-only subproof, `¬C₁` is a core constraint (VeriPB 3.0.2, `checker.rs`), so it is a
-- candidate.
#guard checkAugmented implCore (delcX1 ": subproof qed;") == some .noClaim
-- Without a subproof, `¬C₁` is not in VeriPB's database and is no candidate (VeriPB 3.0.2
-- rejects it with `--force-checked-deletion`, and otherwise falls back to unchecked deletion).
#guard checkAugmented implCore (delcX1 ";") == none

/-- The checked deletion of `delcX1`, between a derived constraint `D = x₁ + ¬y₁ + ¬y₂ ≥ 1` (RUP
from `C₁`) and a hintless `rup` that needs `D`. The goals of the deletion are derived by a
propagation engine holding only the core set, which lacks `D`; the last `rup` succeeds only if the
main engine, which holds `D`, is back in place after the deletion. -/
def delcLive (d : String) : String := s!"pseudo-Boolean proof version 3.0
f 3;
{d}
delc 1 : x1 -> 1 : subproof qed;
rup 1 x1 1 ~y1 1 ~y2 1 ~y3 >= 1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented implCore (delcLive "rup 1 x1 1 ~y1 1 ~y2 >= 1 ;") == some .noClaim
-- Without `D`, the last `rup` fails: `C₂` and `C₃` alone do not refute its negation.
#guard checkAugmented implCore (delcLive "") == none

/-- A DIMACS formula, PHP(3, 2) as clauses, with a hintless proof that deletes by
specification. -/
def php32cnf : String := "p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
"

/-- A resolution-style proof of PHP(3, 2), as a CDCL solver would log it. -/
def php32cnfProof : String := "pseudo-Boolean proof version 3.0
f 9;
rup 1 ~x1 >= 1 ;
rup 1 ~x3 >= 1 ;
del spec 1 ~x1 1 ~x3 >= 1 ;
rup >= 1 ;
output NONE;
conclusion UNSAT : -1;
end pseudo-Boolean proof;
"

#guard checkAugmentedDIMACS php32cnf php32cnfProof == some (.unsat 12)

/-! Names are read with the names of the instance (`Cslib.Logic.PL.VeriPB.Text.opbNames`). A
standard name from the base of the instance on, here `x1099511627777` for an instance without
variables, is a name of the proof like `$a`: both are new variables, numbered in order of first
appearance, and each prints as its own name. -/

/-- A proof with the standard name `x1099511627777` and the auxiliary name `$a`. -/
def bigNameProof : String := "pseudo-Boolean proof version 3.0
red 1 x1099511627777 1 $a >= 1 : $a -> 1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard match elaborate [] none none bigNameProof with
  | .ok r =>
    r.names == ⟨["x1099511627777", "$a"], 0⟩ &&
      (match r.proof.steps with
        | [.red c _ _ _] => c.terms.map fun t => r.names.name (PBConstr.termVar t)
        | _ => []) == ["x1099511627777", "$a"]
  | .error _ => false

/-- An instance with names of its own. -/
def named : String := "* #variable= 2 #constraint= 1
1 ab 1 cd >= 1 ;
"

-- The names of the proof are those of the instance.
#guard checkAugmented named "pseudo-Boolean proof version 3.0
f 1;
rup 1 cd 1 ab >= 1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim

/-- An instance over the variable `x1`. -/
def x1Only : String := "* #variable= 1 #constraint= 1
1 x1 >= 1 ;
"

-- `x01` is not `x1`, as in VeriPB: it is a new variable, so `rup 1 x01 >= 1` is not RUP.
#guard checkAugmented x1Only "pseudo-Boolean proof version 3.0
f 1;
rup 1 x01 >= 1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == none

#guard checkAugmented x1Only "pseudo-Boolean proof version 3.0
f 1;
rup 1 x1 >= 1 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim

/-- An instance over the variable `2 ^ 40`, which it sets to `1`. -/
def bigName : String := "* #variable= 1 #constraint= 1
1 x1099511627777 >= 1 ;
"

-- Setting `$a` to `0` by redundance is sound only if `$a` is not the variable of the instance.
#guard checkAugmented bigName "pseudo-Boolean proof version 3.0
f 1;
red 1 ~$a >= 1 : $a -> 0 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim

end CslibFrontierTests.Logics.Propositional.VeriPBElab
end

/-! ## Logics/Propositional/VeriPBVersion2.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBVersion2

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Elab

/-- The instance of #9658. -/
def tiny : String := "* #variable= 4 #constraint= 3 #equal= 0 intsize= 2
min: +3 x1 +2 x2 +2 x3 +1 x4 ;
+1 x1 +1 x2 >= 1 ;
+1 x2 +1 x3 +1 x4 >= 2 ;
+1 ~x1 +1 ~x2 >= 1 ;
"

/-- RoundingSat's log for `tiny` (`roundingsat --proof-log=tiny.pbp tiny.opb`). -/
def tinyLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
soli ~x1 x2 ~x3 x4
rup +1 ~x1 >= 1 ; 5
rup +1 x2 >= 1 ; 6 1
rup +1 ~x3 >= 1 ; 7 5
rup +1 ~x4 >= 1 ; 7 5
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 8 9
p 2 10 +
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4
end pseudo-Boolean proof
"

/-- `tinyLog` rewritten to version 3.0 by hand, following VeriPB's migration guide. -/
def tinyLog3 : String := "pseudo-Boolean proof version 3.0
f 3;
rup >= 0 ;
soli ~x1 x2 ~x3 x4;
rup +1 ~x1 >= 1 : 5;
rup +1 x2 >= 1 : 6 1;
rup +1 ~x3 >= 1 : 7 5;
rup +1 ~x4 >= 1 : 7 5;
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 : 8 9;
pol 2 10 +;
output NONE;
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4;
end pseudo-Boolean proof;
"

/-- Whether the conclusion is `BOUNDS lb … ub …`. -/
def isBounds (lb ub : ℤ) : Option Conclusion → Bool
  | some (.bounds (some l) _ (some u) _) => l == lb && u == ub
  | _ => false

#guard isBounds 3 3 (checkAugmented tiny tinyLog)
#guard isBounds 3 3 (checkAugmented tiny (tinyLog.replace "p 2 10 +\n" "p 2 10 + \n"))
-- With the bound `4`, which the proof does not derive, the log is rejected.
#guard checkAugmented tiny (tinyLog.replace "BOUNDS 3 3" "BOUNDS 4 4") == none
-- The log and its rewriting by hand have the same kernel proof.
#guard match Text.parseOPB tiny with
  | some I =>
    let k (pbp : String) := (elaborateAnyVersion I.constraints I.objective I.preserved pbp
      (Text.opbNames tiny)).toOption.map fun r => reprStr r.proof
    (k tinyLog).isSome && k tinyLog == k tinyLog3
  | none => false
-- A proof of version 3.0 is left unchanged.
#guard (toVersion3 tinyLog3).toOption == some tinyLog3

/-- RoundingSat's core-guided log for `tiny` (`--opt-mode=coreguided`): two `red` steps with
subproofs, which define the variables `x5` and `x6` of the cores. -/
def coreLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
red +1 ~x1 +1 ~x2 +1 x5 >= 1 ; x5 -> 1 ;
red +1 x1 +1 x2 +1 ~x5 >= 2 ; x5 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1
end
p 4 9 2 * +
p 4 9 2 * +
ia +1 x1 +2 x3 +1 x4 +2 x5 >= 0 ; 4
p 12 11 +
del id 12
p 13 s
p 2 ~x2 +
red +1 ~x3 +1 ~x4 +1 x6 >= 1 ; x6 -> 1 ;
red +1 x3 +1 x4 +1 ~x6 >= 2 ; x6 -> 0 ; begin
proofgoal #1
pol -1 15 +
end -1
end
p 10 20 +
p 11 20 +
ia +1 x1 +1 x3 +2 x5 +1 x6 >= 0 ; 4
p 23 22 +
del id 10 11 23
soli ~x1 x2 ~x3 x4 ~x5 ~x6
rup +1 ~x1 >= 1 ; 25
rup +1 x2 >= 1 ; 26 1
rup +1 ~x5 >= 1 ; 26 9
rup +1 ~x3 >= 1 ; 27 25
rup +1 ~x4 >= 1 ; 27 25
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 29 30
p 2 31 +
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4 ~x5 ~x6
end pseudo-Boolean proof
"

#guard isBounds 3 3 (checkAugmented tiny coreLog)
-- Without the step that closes the first proof goal, or with `x5 ↦ 1` in the second `red`, the
-- goal is not closed by its hint.
#guard checkAugmented tiny (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1\n") ==
  none
#guard checkAugmented tiny (coreLog.replace "x5 -> 0 ; begin" "x5 -> 1 ; begin") == none

/-- RoundingSat's log for `tiny` with `--log-debug=1`: comments and `e` checks. -/
def debugLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
* 1 Attach
e +1 x1 +1 x2 >= 1 ; 1
* 1 Attach
e +1 x2 +1 x3 +1 x4 >= 2 ; 2
* 1 Attach
e +1 ~x1 +1 ~x2 >= 1 ; 3
soli ~x1 x2 ~x3 x4
e +3 ~x1 +2 ~x2 +2 ~x3 +1 ~x4 >= 6 ; 5
* 15 Attach
e +3 ~x1 +2 ~x2 +2 ~x3 +1 ~x4 >= 6 ; 5
rup +1 ~x1 >= 1 ; 5
rup +1 x2 >= 1 ; 6 1
rup +1 ~x3 >= 1 ; 7 5
rup +1 ~x4 >= 1 ; 7 5
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 8 9
* 28 Inconsistency
p 2 10 +
e >= 1 ; 11
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4
end pseudo-Boolean proof
"

#guard isBounds 3 3 (checkAugmented tiny debugLog)
-- A wrong `e` check is rejected.
#guard checkAugmented tiny (debugLog.replace "e >= 1 ; 11" "e >= 1 ; 10") == none

/-- PHP(3, 2), with RoundingSat's header. -/
def php32 : String := "* #variable= 6 #constraint= 5 #equal= 0 intsize= 1
1 x1 1 x2 >= 1 ;
1 x3 1 x4 >= 1 ;
1 x5 1 x6 >= 1 ;
1 ~x1 1 ~x3 1 ~x5 >= 2 ;
1 ~x2 1 ~x4 1 ~x6 >= 2 ;
"

/-- RoundingSat's log for `php32`. -/
def php32Log : String := "pseudo-Boolean proof version 2.0
f 5
rup >= 0 ;
p 4 3 + 2 + 5 +
rup +1 ~x1 >= 1 ; 7
rup +1 ~x2 >= 1 ; 7
rup +1 ~x1 +1 ~x2 >= 2 ; 8 9
p 1 10 +
output NONE
conclusion UNSAT : 11
end pseudo-Boolean proof
"

#guard match checkAugmented php32 php32Log with | some (.unsat _) => true | _ => false

/-- PHP(3, 2) as clauses. -/
def php32cnf : String := "p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
"

/-- RoundingSat's log for `php32cnf`. -/
def php32cnfLog : String := "pseudo-Boolean proof version 2.0
f 9
rup >= 0 ;
p 6 3 + 2 + 8 + 7 + s
rup +1 x1 >= 1 ; 11 1
rup +1 ~x3 >= 1 ; 12 4
rup +1 ~x5 >= 1 ; 12 5
rup +1 x4 >= 1 ; 13 2
rup +1 x6 >= 1 ; 14 3
rup +1 x4 +1 x6 >= 2 ; 15 16
p 9 17 +
output NONE
conclusion UNSAT : 18
end pseudo-Boolean proof
"

#guard match checkAugmentedDIMACS php32cnf php32cnfLog with | some (.unsat _) => true | _ => false

/-- RoundingSat's log for a satisfiable instance. -/
def satLog : String := "pseudo-Boolean proof version 2.0
f 1
rup >= 0 ;
output NONE
conclusion SAT : ~x1 x2
end pseudo-Boolean proof
"

#guard checkAugmented "* #variable= 2 #constraint= 1 #equal= 0 intsize= 1
1 x1 1 x2 >= 1 ;
" satLog == some (.sat (some [(0, false), (1, true)]))

/-! The short rules of version 2.0 are not read, with an error naming the rule and its line. -/

/-- The error of the front end on `pbp`, if any. -/
def frontEndError (pbp : String) : Option String :=
  match toVersion3 pbp with
  | .ok _ => none
  | .error e => some e

#guard frontEndError (tinyLog.replace "rup +1 ~x1 >= 1 ; 5" "u +1 ~x1 >= 1 ; 5") == some
  "line 5: the rule `u` of version 2.0 is not supported (supported: f, p, pol, rup, ia, e, soli, \
  del id, red, proofgoal, end, output, conclusion)"
#guard checkAugmented tiny (tinyLog.replace "rup +1 ~x1 >= 1 ; 5" "u +1 ~x1 >= 1 ; 5") == none
#guard (frontEndError (php32Log.replace "f 5\n" "f 5\n# 1\n")).any
  (·.startsWith "line 3: the rule `#` of version 2.0 is not supported")
#guard (frontEndError (php32Log.replace "output NONE" "w 1\noutput NONE")).any
  (·.startsWith "line 9: the rule `w` of version 2.0 is not supported")
-- So is an operation of `pol` that version 2.0 does not have, also when written without a space
-- before or after it, as the reader of version 3.0 reads it.
#guard frontEndError (php32Log.replace "p 1 10 +" "p 1 2 c") ==
  some "line 8: the operation `c` of `pol` is not in version 2.0"
#guard [("p 1 2c", "c"), ("p 1 2m", "m"), ("p 1 2n", "n"), ("p 1 2-", "-"), ("p 1 2 c+", "c"),
    ("p 1 2 -+", "-"), ("pol 1 2m +", "m")].all fun (l, o) =>
  frontEndError (php32Log.replace "p 1 10 +" l) ==
    some s!"line 8: the operation `{o}` of `pol` is not in version 2.0"
#guard ["p 1 2c", "p 1 2m", "p 1 2n", "p 1 2-", "p 1 2 c+", "p 1 2 -+"].all fun l =>
  checkAugmented php32 (php32Log.replace "p 1 10 +" l) == none
-- A relative reference `-1` and a name with `-` in it are not the operation `-`.
#guard (toVersion3 (php32Log.replace "p 1 10 +" "p 1 -1 + x-1 +")).toOption.isSome
-- A variable name has at least two characters, so in `2 c1` the token after the number `2` is
-- the variable `c1`, not the operation `c`; likewise `m1` and `n1`. The step is rewritten
-- unchanged, and the reader of version 3.0 and the kernel checker accept the proof.
/-- `php32Log` with a step that adds the variables `c1`, `m1` and `n1`. -/
def php32NamesLog : String :=
  php32Log.replace "p 1 10 +\n" "p 1 10 +\np 2 c1 + 3 + m1 + n1 2 * +\n"

#guard (toVersion3 php32NamesLog).toOption.any
  fun t => (t.splitOn "\n").contains "pol 2 c1 + 3 + m1 + n1 2 * +;"
#guard match checkAugmented php32 php32NamesLog with
  | some (.unsat _) => true
  | _ => false
-- An operation of version 3.0 is rejected also when a later token is not read by the reader of
-- version 3.0 (`c` is not a variable name), and whatever names the elaborator is given.
#guard [("p 1 2 c c +", "c"), ("p 1 2 c 0", "c"), ("p 1 2 m + x +", "m"),
    ("p 1 2n + c +", "n"), ("p 1 2 - 3 +", "-")].all fun (l, o) =>
  frontEndError (php32Log.replace "p 1 10 +" l) ==
    some s!"line 8: the operation `{o}` of `pol` is not in version 2.0"
#guard match elaborateAnyVersion [] none none
    "pseudo-Boolean proof version 2.0\np 1 2 c c +\n" ⟨["c"], 0⟩ with
  | .error e => e == "line 2: the operation `c` of `pol` is not in version 2.0"
  | .ok _ => false

/-! A proof goal is a line of its own, `proofgoal g`; the rule that proves it is on the next
lines, as in VeriPB's parser of version 2.0, which reads one rule per line. A `;` that would end
a rule of version 3.0 early is rejected after `proofgoal` and `end`, and so is a subproof left
open at a `conclusion` or at the end of the text. -/

#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +;\n") ==
  some "line 6: unexpected `;` after `proofgoal`"
#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal\n#1 pol -1 1 +\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard checkAugmented tiny
  (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +;\n") == none
-- The goal is one token as the reader of version 3.0 splits them: `#1extra` is `#1` and `extra`.
#guard frontEndError (coreLog.replace "proofgoal #1\n" "proofgoal #1extra\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard checkAugmented tiny (coreLog.replace "proofgoal #1\n" "proofgoal #1extra\n") == none
-- Non-ASCII bytes outside comments are rejected cleanly (no UTF-8 panic or truncation).
#guard match Parse.tokens "1 é 2 c" with | .error _ => true | .ok _ => false
#guard frontEndError (coreLog.replace "proofgoal #1\n" "proofgoal #1 é bogus\n") ==
  some "line 6: unexpected non-ASCII byte 0xc3"
#guard checkAugmented tiny (coreLog.replace "proofgoal #1\n" "proofgoal #1 é bogus\n") == none
#guard frontEndError (php32Log.replace "p 1 10 +" "p 1 é 2 c") ==
  some "line 8: unexpected non-ASCII byte 0xc3"
#guard match elaborate [] none none "pseudo-Boolean proof version 3.0\npol 1 é 2 c;\n" ⟨[], 0⟩ with
  | .error e => e == "line 2: unexpected non-ASCII byte 0xc3"
  | .ok _ => false
-- Non-ASCII characters inside v3 `%` comments and v2 `*` comments remain accepted.
#guard Parse.tokens "1 % é comment\n2" == .ok ["1", "2"]
#guard isBounds 3 3 (checkAugmented tiny (tinyLog3.replace "f 3;\n" "f 3; % é comment\n"))
#guard isBounds 3 3 (checkAugmented tiny (debugLog.replace "* 1 Attach\n" "* 1 é Attach\n"))
#guard frontEndError (coreLog.replace "end -1\nend\np 4 9" "end -1;load_order\nend\np 4 9") ==
  some "line 8: unexpected `;` after `end`"
#guard frontEndError (coreLog.replace "end -1\nend\np 4 9" "end -1;qed\np 4 9") ==
  some "line 8: unexpected `;` after `end`"
#guard frontEndError (tinyLog.replace "output NONE" "red +1 ~x1 >= 1 ; x1 -> 0 ; begin") ==
  some "line 12: `conclusion` inside a subproof"
#guard frontEndError "pseudo-Boolean proof version 2.0
f 3
red +1 ~x1 >= 1 ; x1 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1" == some "line 6: the proof ends inside a subproof"
#guard checkAugmented tiny "pseudo-Boolean proof version 2.0
f 3
red +1 ~x1 >= 1 ; x1 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1" == none

/-! A variable named `begin` in the witness of a `red` that ends with `;`, and a `begin` without
the `;` before it. -/

#guard (toVersion3 "pseudo-Boolean proof version 2.0\nred +1 begin >= 1 ; begin -> 1 ;").toOption ==
  some "pseudo-Boolean proof version 3.0\nred +1 begin >= 1 : begin -> 1 ;"
#guard frontEndError "pseudo-Boolean proof version 2.0\nred +1 x5 >= 1 ; x5 -> 1 begin" ==
  some "line 2: expected `;` before `begin`"

/-! A `red` with an empty witness is a proof by contradiction, `pbc` in version 3.0. RoundingSat
writes one for each cut of its LP solver (`src/LpSolver.cpp`; only in a build with SoPlex): the
derivation of a contradiction from the negation of the cut directly in the subproof, closed by
`end -1`. The log below is written by hand in that spelling, as RoundingSat was not built with
SoPlex; VeriPB 3.0.2 accepts it and its rewriting, and rejects it with the multiplier `2` left
out. -/

/-- An instance in which `2 x1 + 2 x2 ≥ 1` is cut to `x1 + x2 ≥ 1`. -/
def cut : String := "* #variable= 2 #constraint= 2 #equal= 0 intsize= 1
+2 x1 +2 x2 >= 1 ;
+1 ~x1 >= 1 ;
"

/-- The cut, as RoundingSat logs it: the negation is constraint `3`, the cut `5`. -/
def cutLog : String := "pseudo-Boolean proof version 2.0
f 2
* Cut Generation
red +1 x1 +1 x2 >= 1 ; ; begin
pol 1 3 2 * +
end -1
p 5 2 +
output NONE
conclusion NONE
end pseudo-Boolean proof
"

#guard (toVersion3 cutLog).toOption == some "pseudo-Boolean proof version 3.0
f 2;

pbc +1 x1 +1 x2 >= 1 : subproof
pol 1 3 2 * +;
qed : -1;
pol 5 2 +;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;"
#guard checkAugmented cut cutLog == some .noClaim
#guard checkAugmented cut (cutLog.replace "pol 1 3 2 * +" "pol 1 3 +") == none
-- Without a subproof, the rule is `pbc C;`.
#guard (toVersion3 "pseudo-Boolean proof version 2.0\nred +1 x1 +1 x2 >= 1 ; ;").toOption ==
  some "pseudo-Boolean proof version 3.0\npbc +1 x1 +1 x2 >= 1 ;"

/-- `red C ; ;` without a subproof, its goal found by RUP, then `C` checked by its number `id`. -/
def pbcLog (id : ℕ) : String := s!"pseudo-Boolean proof version 2.0
f 2
red +1 x1 +1 x2 >= 1 ; ;
e +1 x1 +1 x2 >= 1 ; {id}
output NONE
conclusion NONE
end pseudo-Boolean proof
"

-- `C` is constraint `3`, the negation taking no number, as VeriPB 3.0.2 numbers it: it accepts
-- `pbcLog 3` and rejects `pbcLog 4`, which is out of its range.
#guard checkAugmented cut (pbcLog 3) == some .noClaim
#guard checkAugmented cut (pbcLog 4) == none
-- A proof goal in its subproof, which `pbc` does not have, is rejected at its line.
#guard frontEndError
    (cutLog.replace "pol 1 3 2 * +\nend -1" "proofgoal #1\npol 1 -1 2 * +\nend -1\nend") ==
  some "line 5: `proofgoal` in the subproof of a `red` with an empty witness is not supported"

end CslibFrontierTests.Logics.Propositional.VeriPBVersion2
end

/-! ## Logics/Propositional/VeriPBCaDiCaL.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBCaDiCaL

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text Cslib.Logic.PL.VeriPB.Elab

/-- PHP(4, 3) in DIMACS: pigeon `i` in hole `j` is the variable `3 i + j + 1`. -/
def php43 : String := "p cnf 12 22
1 2 3 0
4 5 6 0
7 8 9 0
10 11 12 0
-1 -4 0
-1 -7 0
-1 -10 0
-4 -7 0
-4 -10 0
-7 -10 0
-2 -5 0
-2 -8 0
-2 -11 0
-5 -8 0
-5 -11 0
-8 -11 0
-3 -6 0
-3 -9 0
-3 -12 0
-6 -9 0
-6 -12 0
-9 -12 0
"

/-- CaDiCaL's `--veripb=1` proof of `php43`: `pol` derivations checked by `e`. -/
def php43V1 : String := "pseudo-Boolean proof version 3.0
f 22;
pol 6 3 + s 1 + s 16 + s 13 + s 19 + s 22 + s;
e 1 ~x11 1 ~x12 >= 1 : 23;
pol 11 2 + s 1 + s 8 + s 6 + s 19 + s 21 + s;
e 1 ~x7 1 ~x12 >= 1 : 24;
pol 5 2 + s 1 + s 14 + s 12 + s 3 + s 24 + s 22 + s 21 + s 19 + s;
e 1 ~x12 >= 1 : 25;
pol 17 2 + s 1 + s 9 + s 7 + s 4 + s 16 + s 14 + s 12 + s 25 + s;
e 1 ~x8 >= 1 : 26;
pol 17 2 + s 1 + s 15 + s 13 + s 4 + s 10 + s 8 + s 6 + s 25 + s;
e 1 ~x7 >= 1 : 27;
pol 3 26 + s 27 + s;
e 1 x9 >= 1 : 28;
pol 18 28 + s;
e 1 ~x3 >= 1 : 29;
pol 20 28 + s;
e 1 ~x6 >= 1 : 30;
pol 15 4 + s 2 + s 7 + s 5 + s 25 + s 30 + s;
e 1 ~x1 >= 1 : 31;
pol 1 29 + s 31 + s;
e 1 x2 >= 1 : 32;
pol 11 32 + s;
e 1 ~x5 >= 1 : 33;
pol 13 32 + s;
e 1 ~x11 >= 1 : 34;
pol 2 30 + s 33 + s;
e 1 x4 >= 1 : 35;
pol 4 25 + s 34 + s;
e 1 x10 >= 1 : 36;
pol 9 36 + s 35 + s;
e >= 1 : 37;
output NONE;
conclusion UNSAT : 37;
end pseudo-Boolean proof;
"

/-- CaDiCaL's `--veripb=2` proof of `php43`: `pol` derivations checked by `e`, and
`core id`. -/
def php43V2 : String := "pseudo-Boolean proof version 3.0
f 22;
pol 6 3 + s 1 + s 16 + s 13 + s 19 + s 22 + s;
e 1 ~x11 1 ~x12 >= 1 : 23;
pol 11 2 + s 1 + s 8 + s 6 + s 19 + s 21 + s;
e 1 ~x7 1 ~x12 >= 1 : 24;
pol 5 2 + s 1 + s 14 + s 12 + s 3 + s 24 + s 22 + s 21 + s 19 + s;
e 1 ~x12 >= 1 : 25;
core id 25;
pol 17 2 + s 1 + s 9 + s 7 + s 4 + s 16 + s 14 + s 12 + s 25 + s;
e 1 ~x8 >= 1 : 26;
core id 26;
pol 17 2 + s 1 + s 15 + s 13 + s 4 + s 10 + s 8 + s 6 + s 25 + s;
e 1 ~x7 >= 1 : 27;
core id 27;
pol 3 26 + s 27 + s;
e 1 x9 >= 1 : 28;
core id 28;
pol 18 28 + s;
e 1 ~x3 >= 1 : 29;
core id 29;
pol 20 28 + s;
e 1 ~x6 >= 1 : 30;
core id 30;
pol 15 4 + s 2 + s 7 + s 5 + s 25 + s 30 + s;
e 1 ~x1 >= 1 : 31;
core id 31;
pol 1 29 + s 31 + s;
e 1 x2 >= 1 : 32;
core id 32;
pol 11 32 + s;
e 1 ~x5 >= 1 : 33;
core id 33;
pol 13 32 + s;
e 1 ~x11 >= 1 : 34;
core id 34;
pol 2 30 + s 33 + s;
e 1 x4 >= 1 : 35;
core id 35;
pol 4 25 + s 34 + s;
e 1 x10 >= 1 : 36;
core id 36;
pol 9 36 + s 35 + s;
e >= 1 : 37;
core id 37;
output NONE;
conclusion UNSAT : 37;
end pseudo-Boolean proof;
"

/-- CaDiCaL's `--veripb=3` proof of `php43`: `rup` without hints. -/
def php43V3 : String := "pseudo-Boolean proof version 3.0
f 22;
rup 1 ~x11 1 ~x12 >= 1;
rup 1 ~x7 1 ~x12 >= 1;
rup 1 ~x12 >= 1;
rup 1 ~x8 >= 1;
rup 1 ~x7 >= 1;
rup 1 x9 >= 1;
rup 1 ~x3 >= 1;
rup 1 ~x6 >= 1;
rup 1 ~x1 >= 1;
rup 1 x2 >= 1;
rup 1 ~x5 >= 1;
rup 1 ~x11 >= 1;
rup 1 x4 >= 1;
rup 1 x10 >= 1;
rup >= 1;
output NONE;
conclusion UNSAT : 37;
end pseudo-Boolean proof;
"

/-- CaDiCaL's `--veripb=4` proof of `php43`: `rup` without hints, and `core id`. -/
def php43V4 : String := "pseudo-Boolean proof version 3.0
f 22;
rup 1 ~x11 1 ~x12 >= 1;
rup 1 ~x7 1 ~x12 >= 1;
rup 1 ~x12 >= 1;
core id 25;
rup 1 ~x8 >= 1;
core id 26;
rup 1 ~x7 >= 1;
core id 27;
rup 1 x9 >= 1;
core id 28;
rup 1 ~x3 >= 1;
core id 29;
rup 1 ~x6 >= 1;
core id 30;
rup 1 ~x1 >= 1;
core id 31;
rup 1 x2 >= 1;
core id 32;
rup 1 ~x5 >= 1;
core id 33;
rup 1 ~x11 >= 1;
core id 34;
rup 1 x4 >= 1;
core id 35;
rup 1 x10 >= 1;
core id 36;
rup >= 1;
core id 37;
output NONE;
conclusion UNSAT : 37;
end pseudo-Boolean proof;
"

#guard checkDIMACS php43 php43V1 == some (.unsat 37)

#guard checkDIMACS php43 php43V2 == some (.unsat 37)

theorem php43V3_accepted : checkDIMACS php43 php43V3 = some (.unsat 37) := by decide +kernel

theorem php43V4_accepted : checkDIMACS php43 php43V4 = some (.unsat 37) := by decide +kernel

-- So PHP(4, 3) has no solution.
example : ∃ φ, parseDIMACS php43 = some φ ∧ ¬ φ.Satisfiable :=
  not_satisfiable_of_checkDIMACS php43V4_accepted

-- The elaborator accepts the four proofs too, with the contradiction renumbered.
#guard [php43V1, php43V2, php43V3, php43V4].all fun p =>
  (checkAugmentedDIMACS php43 p).any (· matches .unsat _)

-- An `e` check naming the wrong constraint, or a constraint that is not there, is rejected.
#guard (checkDIMACS php43 (php43V1.replace "e 1 ~x12 >= 1 : 25;" "e 1 ~x12 >= 1 : 24;")).isNone
#guard (checkDIMACS php43 (php43V1.replace "e 1 ~x12 >= 1 : 25;" "e 1 ~x12 >= 1 : 99;")).isNone
#guard (checkDIMACS php43 (php43V1.replace "e 1 ~x12 >= 1 : 25;" "e 1 ~x12 >= 2 : 25;")).isNone

/-- PHP(5, 4) in DIMACS: pigeon `i` in hole `j` is the variable `4 i + j + 1`. -/
def php54 : String := "p cnf 20 45
1 2 3 4 0
5 6 7 8 0
9 10 11 12 0
13 14 15 16 0
17 18 19 20 0
-1 -5 0
-1 -9 0
-1 -13 0
-1 -17 0
-5 -9 0
-5 -13 0
-5 -17 0
-9 -13 0
-9 -17 0
-13 -17 0
-2 -6 0
-2 -10 0
-2 -14 0
-2 -18 0
-6 -10 0
-6 -14 0
-6 -18 0
-10 -14 0
-10 -18 0
-14 -18 0
-3 -7 0
-3 -11 0
-3 -15 0
-3 -19 0
-7 -11 0
-7 -15 0
-7 -19 0
-11 -15 0
-11 -19 0
-15 -19 0
-4 -8 0
-4 -12 0
-4 -16 0
-4 -20 0
-8 -12 0
-8 -16 0
-8 -20 0
-12 -16 0
-12 -20 0
-16 -20 0
"

/-- CaDiCaL's `cadical -P1 --veripb=2` proof of `php54`: an initial round of preprocessing
eliminates five variables, so the proof deletes input clauses by `delc` and resolvents by
`del id`. -/
def php54P1V2 : String := "pseudo-Boolean proof version 3.0
f 45;
pol 6 1 + s;
e 1 ~x5 1 x2 1 x3 1 x4 >= 1 : 46;
core id 46;
pol 7 1 + s;
e 1 ~x9 1 x2 1 x3 1 x4 >= 1 : 47;
core id 47;
pol 8 1 + s;
e 1 ~x13 1 x2 1 x3 1 x4 >= 1 : 48;
core id 48;
pol 9 1 + s;
e 1 ~x17 1 x2 1 x3 1 x4 >= 1 : 49;
core id 49;
pol 10 2 + s;
e 1 ~x9 1 x6 1 x7 1 x8 >= 1 : 50;
core id 50;
pol 11 2 + s;
e 1 ~x13 1 x6 1 x7 1 x8 >= 1 : 51;
core id 51;
pol 12 2 + s;
e 1 ~x17 1 x6 1 x7 1 x8 >= 1 : 52;
core id 52;
pol 2 46 + s;
e 1 x6 1 x7 1 x8 1 x2 1 x3 1 x4 >= 1 : 53;
core id 53;
pol 13 3 + s;
e 1 ~x13 1 x10 1 x11 1 x12 >= 1 : 54;
core id 54;
pol 14 3 + s;
e 1 ~x17 1 x10 1 x11 1 x12 >= 1 : 55;
core id 55;
pol 3 47 + s;
e 1 x10 1 x11 1 x12 1 x2 1 x3 1 x4 >= 1 : 56;
core id 56;
pol 3 50 + s;
e 1 x10 1 x11 1 x12 1 x6 1 x7 1 x8 >= 1 : 57;
core id 57;
pol 15 4 + s;
e 1 ~x17 1 x14 1 x15 1 x16 >= 1 : 58;
core id 58;
pol 4 48 + s;
e 1 x14 1 x15 1 x16 1 x2 1 x3 1 x4 >= 1 : 59;
core id 59;
pol 4 51 + s;
e 1 x14 1 x15 1 x16 1 x6 1 x7 1 x8 >= 1 : 60;
core id 60;
pol 4 54 + s;
e 1 x14 1 x15 1 x16 1 x10 1 x11 1 x12 >= 1 : 61;
core id 61;
pol 5 49 + s;
e 1 x18 1 x19 1 x20 1 x2 1 x3 1 x4 >= 1 : 62;
core id 62;
pol 5 52 + s;
e 1 x18 1 x19 1 x20 1 x6 1 x7 1 x8 >= 1 : 63;
core id 63;
pol 5 55 + s;
e 1 x18 1 x19 1 x20 1 x10 1 x11 1 x12 >= 1 : 64;
core id 64;
pol 5 58 + s;
e 1 x18 1 x19 1 x20 1 x14 1 x15 1 x16 >= 1 : 65;
core id 65;
pol 53 22 + s 19 + s 39 + s 42 + s 29 + s 32 + s;
e 1 ~x18 1 ~x19 1 ~x20 >= 1 : 66;
pol 23 60 + s 57 + s 42 + s 44 + s 45 + s 32 + s 34 + s 35 + s;
e 1 x6 1 ~x19 1 ~x20 >= 1 : 67;
pol 59 21 + s 16 + s 67 + s 35 + s 29 + s 39 + s 45 + s;
e 1 ~x19 1 ~x20 >= 1 : 68;
del id 67;
del id 66;
pol 27 61 + s 59 + s 39 + s 44 + s 45 + s 16 + s 20 + s 21 + s;
e 1 x15 1 ~x6 1 ~x20 >= 1 : 69;
pol 56 33 + s 28 + s 69 + s 20 + s 16 + s 39 + s 44 + s;
e 1 ~x6 1 ~x20 >= 1 : 70;
del id 69;
pol 17 57 + s 53 + s 33 + s 31 + s 28 + s 39 + s 42 + s 44 + s 70 + s;
e 1 ~x15 1 ~x20 >= 1 : 71;
pol 30 61 + s 60 + s 18 + s 17 + s 42 + s 44 + s 45 + s 70 + s 71 + s;
e 1 ~x2 1 ~x20 >= 1 : 72;
pol 56 23 + s 30 + s 59 + s 53 + s 39 + s 42 + s 44 + s 45 + s 70 + s 71 + s 72 + s;
e 1 x3 1 ~x20 >= 1 : 73;
pol 23 57 + s 60 + s 27 + s 26 + s 73 + s 71 + s 70 + s 45 + s 44 + s 42 + s;
e 1 ~x20 >= 1 : 74;
core id 74;
pol 53 29 + s 38 + s 63 + s 60 + s 23 + s 24 + s 74 + s;
e 1 x7 1 x8 1 ~x10 1 x2 1 x15 1 x6 >= 1 : 75;
pol 38 65 + s 62 + s 32 + s 26 + s 23 + s 24 + s 74 + s;
e 1 ~x7 1 ~x10 1 x2 1 x15 >= 1 : 76;
pol 29 59 + s 65 + s 41 + s 36 + s 75 + s 76 + s 24 + s 23 + s 74 + s;
e 1 ~x10 1 x2 1 x15 1 x6 >= 1 : 77;
del id 75;
pol 64 25 + s 29 + s 61 + s 56 + s 41 + s 36 + s 74 + s;
e 1 ~x8 1 x11 1 x12 1 x10 1 x2 1 x15 >= 1 : 78;
pol 61 25 + s 38 + s 64 + s 56 + s 32 + s 26 + s 57 + s 78 + s 77 + s 74 + s;
e 1 x11 1 x12 1 x2 1 x15 1 x6 >= 1 : 79;
pol 60 25 + s 38 + s 63 + s 53 + s 27 + s 30 + s 34 + s 74 + s;
e 1 x8 1 ~x11 1 x2 1 x15 1 x6 >= 1 : 80;
pol 25 59 + s 62 + s 41 + s 36 + s 80 + s 34 + s 27 + s 74 + s;
e 1 ~x11 1 x2 1 x15 1 x6 >= 1 : 81;
del id 80;
pol 32 62 + s 53 + s 74 + s;
e 1 x3 1 x18 1 x8 1 x4 1 x2 1 x6 >= 1 : 82;
pol 63 29 + s 26 + s 82 + s 74 + s;
e 1 x18 1 x8 1 x6 1 x4 1 x2 >= 1 : 83;
del id 82;
pol 26 59 + s 60 + s 25 + s 83 + s 43 + s 40 + s 37 + s 79 + s;
e 1 x11 1 x2 1 x6 1 x15 >= 1 : 84;
del id 79;
pol 84 81 + s;
e 1 x2 1 x15 1 x6 >= 1 : 85;
del id 81;
del id 84;
pol 63 29 + s 26 + s 74 + s;
e 1 ~x3 1 x8 1 x18 1 x6 >= 1 : 86;
pol 43 60 + s 57 + s 17 + s 18 + s 85 + s;
e 1 x7 1 x8 1 x11 1 x15 1 x6 >= 1 : 87;
pol 43 65 + s 64 + s 74 + s;
e 1 x19 1 x11 1 x18 1 x14 1 x10 1 x15 >= 1 : 88;
pol 61 41 + s 40 + s 87 + s 32 + s 88 + s 17 + s 18 + s 19 + s 85 + s;
e 1 x11 1 x15 1 x6 >= 1 : 89;
del id 87;
pol 41 65 + s 63 + s 34 + s 30 + s 89 + s 19 + s 18 + s 85 + s 74 + s;
e 1 x15 1 x6 >= 1 : 90;
del id 85;
pol 24 57 + s 63 + s 43 + s 41 + s 31 + s 33 + s 35 + s 90 + s 74 + s;
e 1 ~x16 1 x6 >= 1 : 91;
pol 37 57 + s 53 + s 28 + s 31 + s 33 + s 90 + s 19 + s 24 + s;
e 1 x8 1 ~x18 1 x6 >= 1 : 92;
pol 56 40 + s 36 + s 92 + s 24 + s 19 + s 28 + s 33 + s 90 + s;
e 1 ~x18 1 x6 >= 1 : 93;
del id 92;
pol 17 64 + s 62 + s 40 + s 36 + s 63 + s 93 + s 35 + s 33 + s 31 + s 28 + s 90 + s 74 + s;
e 1 x6 >= 1 : 94;
core id 94;
pol 16 94 + s;
e 1 ~x2 >= 1 : 95;
core id 95;
pol 20 94 + s;
e 1 ~x10 >= 1 : 96;
core id 96;
pol 21 94 + s;
e 1 ~x14 >= 1 : 97;
core id 97;
pol 22 94 + s;
e 1 ~x18 >= 1 : 98;
core id 98;
pol 35 64 + s 78 + s 95 + s 96 + s 74 + s 98 + s;
e 1 x12 1 ~x8 1 x11 >= 1 : 99;
del id 78;
pol 99 40 + s;
e 1 ~x8 1 x11 >= 1 : 100;
del id 99;
pol 38 61 + s 56 + s 35 + s 29 + s 64 + s 74 + s 98 + s 95 + s 96 + s 97 + s;
e 1 x12 1 x11 >= 1 : 101;
core id 101;
delc 64;
pol 59 35 + s 29 + s 37 + s 43 + s 97 + s 95 + s;
e 1 ~x19 1 ~x12 >= 1 : 102;
pol 28 62 + s 88 + s 102 + s 37 + s 101 + s 74 + s 95 + s 98 + s 97 + s 96 + s;
e 1 x11 >= 1 : 103;
core id 103;
pol 27 103 + s;
e 1 ~x3 >= 1 : 104;
core id 104;
pol 30 103 + s;
e 1 ~x7 >= 1 : 105;
core id 105;
pol 33 103 + s;
e 1 ~x15 >= 1 : 106;
core id 106;
pol 34 103 + s;
e 1 ~x19 >= 1 : 107;
core id 107;
pol 62 98 + s 104 + s 95 + s 74 + s 107 + s;
e 1 x4 >= 1 : 108;
core id 108;
pol 65 106 + s 98 + s 74 + s 97 + s 107 + s;
e 1 x16 >= 1 : 109;
core id 109;
pol 36 108 + s;
e 1 ~x8 >= 1 : 110;
core id 110;
pol 37 108 + s;
e 1 ~x12 >= 1 : 111;
core id 111;
pol 38 109 + s 108 + s;
e >= 1 : 112;
core id 112;
output NONE;
conclusion UNSAT : 112;
end pseudo-Boolean proof;
"

#guard checkDIMACS php54 php54P1V2 == some (.unsat 112)

#guard (checkAugmentedDIMACS php54 php54P1V2).any (· matches .unsat _)

end CslibFrontierTests.Logics.Propositional.VeriPBCaDiCaL
end
