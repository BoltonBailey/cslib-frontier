/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Comparison

/-!
# A cubic-time word-RAM program for dynamic controllability

The program of `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Checker`, without its proofs. The
input is the one of `Instance.encode`. Distances have the codes of `Signed.encode`, and `1` stands
for `⊤`. So a code is odd and not `1` exactly for a negative number, and among those the larger code
is the smaller number.

Every time-point has a pointer to its next start: its links in order, and then its negative ordinary
edges, which count as start `m`. A stack holds the time-points under way. Each round looks at the
top of the stack and does one of these:

* it moves the pointer over a link of another time-point;
* it searches from the next start, and either saves the distances or pushes the time-point that the
  search has to wait for;
* it finishes the time-point, if no start is left.

If the search has to wait for a time-point under way, the network has a semi-reducible negative
loop, and the program answers `0`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.WordRAM.Signed

namespace Reg

/-- Constant `0`. -/
abbrev cZero : Fin (27 + 9) := ⟨9, by decide⟩
/-- Constant `1`, which also stands for `⊤`. -/
abbrev cOne : Fin (27 + 9) := ⟨10, by decide⟩
/-- Constant `2`. -/
abbrev cTwo : Fin (27 + 9) := ⟨11, by decide⟩
/-- Constant `3`, the address of the requirements. -/
abbrev cThree : Fin (27 + 9) := ⟨12, by decide⟩
/-- The number of time-points. -/
abbrev rn : Fin (27 + 9) := ⟨13, by decide⟩
/-- The number of links. -/
abbrev rm : Fin (27 + 9) := ⟨14, by decide⟩
/-- The address of the activations. -/
abbrev bAct : Fin (27 + 9) := ⟨15, by decide⟩
/-- The address of the contingent time-points. -/
abbrev bTgt : Fin (27 + 9) := ⟨16, by decide⟩
/-- The address of the least durations. -/
abbrev bLow : Fin (27 + 9) := ⟨17, by decide⟩
/-- The address of the greatest durations. -/
abbrev bUpp : Fin (27 + 9) := ⟨18, by decide⟩
/-- The address of the distances. -/
abbrev bDist : Fin (27 + 9) := ⟨19, by decide⟩
/-- The address of the marks for time-points that the search has gone through. -/
abbrev bSeen : Fin (27 + 9) := ⟨20, by decide⟩
/-- The address of the states of the time-points: `0` new, `1` under way, `2` finished. -/
abbrev bStat : Fin (27 + 9) := ⟨21, by decide⟩
/-- The address of the next start for each time-point. -/
abbrev bNext : Fin (27 + 9) := ⟨22, by decide⟩
/-- The address of the stack of time-points under way. -/
abbrev bStack : Fin (27 + 9) := ⟨23, by decide⟩
/-- The address of the table of links by contingent time-point, one more than their number. -/
abbrev bLink : Fin (27 + 9) := ⟨24, by decide⟩
/-- The answer. -/
abbrev ans : Fin (27 + 9) := ⟨25, by decide⟩
/-- The number of time-points finished by the outer loop. -/
abbrev root : Fin (27 + 9) := ⟨26, by decide⟩
/-- The height of the stack. -/
abbrev top : Fin (27 + 9) := ⟨27, by decide⟩
/-- The time-point that is searched from. -/
abbrev x : Fin (27 + 9) := ⟨28, by decide⟩
/-- The start of the search: a link, or the number of links for the ordinary edges. -/
abbrev p : Fin (27 + 9) := ⟨29, by decide⟩
/-- Whether the search goes on. -/
abbrev go : Fin (27 + 9) := ⟨30, by decide⟩
/-- The nearest time-point. -/
abbrev u : Fin (27 + 9) := ⟨31, by decide⟩
/-- The code of its distance. -/
abbrev best : Fin (27 + 9) := ⟨32, by decide⟩
/-- A loop index. -/
abbrev i : Fin (27 + 9) := ⟨33, by decide⟩
/-- An address. -/
abbrev addr : Fin (27 + 9) := ⟨34, by decide⟩
/-- A value. -/
abbrev val : Fin (27 + 9) := ⟨35, by decide⟩

end Reg

open Reg

/-- Replace the code at `addr` by that in `left` if this is a smaller number. -/
@[expose] def minCode : Code .standard (27 + 9) := ram[
  right ← *addr;
  if right = cOne then [ *addr ← left ]
  else [ ⟪Signed.less⟫; if result = cOne then [ *addr ← left ] else [ val ← cZero ] ] ]

/-- Add the negative number with code `best` and the nonnegative one with code `val`. -/
@[expose] def addCode : Code .standard (27 + 9) := ram[
  left ← val + cOne;
  if left < best then [ left ← best - val ] else [ left ← left - best ] ]

/-- Constants and addresses. -/
@[expose] def setupCode : Code .standard (27 + 9) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3;
  rn ← *cOne; rm ← *cTwo;
  bAct ← rn * rn; bAct ← bAct + cThree;
  bTgt ← bAct + rm; bLow ← bTgt + rm; bUpp ← bLow + rm; bDist ← bUpp + rm;
  bSeen ← bDist + rn; bStat ← bSeen + rn; bNext ← bStat + rn; bStack ← bNext + rn;
  bLink ← bStack + rn;
  ans ← #1; root ← #0; top ← #0 ]

/-- Fill the table of links. -/
@[expose] def linkCode : Code .standard (27 + 9) :=
  .seq (ram[ i ← #0 ]) (.loop (.lt i rm) (ram[
    addr ← bTgt + i; val ← *addr; addr ← bLink + val; i ← i + cOne; *addr ← i ]))

/-- If a search starts from the upper-case edge of link `p`, write its length. -/
@[expose] def seedUpperCode : Code .standard (27 + 9) := ram[
  if p = rm then [ val ← cZero ]
  else [
    addr ← bUpp + p; val ← *addr; val ← val + cOne;
    addr ← bTgt + p; addr ← *addr; addr ← bDist + addr; *addr ← val ] ]

/-- The distances at the start of a search. -/
@[expose] def seedCode : Code .standard (27 + 9) :=
  .seq (ram[ i ← #0 ]) <| .seq (.loop (.lt i rn) (ram[
    addr ← bSeen + i; *addr ← cZero;
    val ← cOne;
    if p = rm then [
      addr ← i * rn; addr ← addr + x; addr ← addr + cThree; left ← *addr;
      right ← left % cTwo;
      if right = cOne then [ val ← left ] else [ val ← cOne ] ]
    else [ val ← cOne ];
    addr ← bDist + i; *addr ← val; i ← i + cOne ])) seedUpperCode

/-- Find the nearest time-point that the search has not gone through, among those at a negative
distance. -/
@[expose] def nearestCode : Code .standard (27 + 9) :=
  .seq (ram[ best ← cOne; i ← #0 ]) (.loop (.lt i rn) (ram[
    addr ← bSeen + i; val ← *addr;
    if val = cZero then [
      addr ← bDist + i; val ← *addr; addr ← val % cTwo;
      if addr = cOne then [ if best < val then [ best ← val; u ← i ] else [ val ← cZero ] ]
      else [ val ← cZero ] ]
    else [ val ← cZero ];
    i ← i + cOne ]))

/-- Go backwards from `u` over the nonnegative ordinary edges. -/
@[expose] def extendCode : Code .standard (27 + 9) :=
  .seq (ram[ i ← #0 ]) (.loop (.lt i rn) (ram[
    addr ← i * rn; addr ← addr + u; addr ← addr + cThree; val ← *addr;
    right ← val % cTwo;
    if right = cZero then [ ⟪addCode⟫; addr ← bDist + i; ⟪minCode⟫ ] else [ val ← cZero ];
    i ← i + cOne ]))

/-- Go backwards from `u` over the lower-case edge, unless the search started from its link. -/
@[expose] def lowerCode : Code .standard (27 + 9) := ram[
  addr ← bLink + u; i ← *addr;
  if i = cZero then [ val ← cZero ]
  else [
    i ← i - cOne;
    if i = p then [ val ← cZero ]
    else [
      addr ← bLow + i; val ← *addr; ⟪addCode⟫;
      addr ← bAct + i; addr ← *addr; addr ← bDist + addr; ⟪minCode⟫ ] ] ]

/-- Go on through one time-point, or stop. The search is over if `u` is the number of time-points at
the end, and otherwise it must wait for `u`. -/
@[expose] def stepCode : Code .standard (27 + 9) :=
  .seq nearestCode <| ram[
  if best = cOne then [ u ← rn; go ← cZero ]
  else [
    addr ← bStat + u; val ← *addr;
    if val = cTwo then [
      addr ← bSeen + u; *addr ← cOne; ⟪extendCode⟫; ⟪lowerCode⟫ ]
    else [ go ← cZero ] ] ]

/-- Save the nonnegative distances as ordinary edges. -/
@[expose] def saveCode : Code .standard (27 + 9) :=
  .seq (ram[ i ← #0 ]) (.loop (.lt i rn) (ram[
    addr ← bDist + i; left ← *addr; right ← left % cTwo;
    if right = cZero then [
      addr ← i * rn; addr ← addr + x; addr ← addr + cThree; ⟪minCode⟫ ] else [ val ← cZero ];
    i ← i + cOne ]))

/-- One search. -/
@[expose] def searchCode : Code .standard (27 + 9) :=
  .seq seedCode (.seq (ram[ go ← cOne ]) (.loop (.eq go cOne) stepCode))

/-- Search from the start `p` of `x`. Then save the distances and go on to the next start, or push
the time-point that the search must wait for, unless it is under way already. -/
@[expose] def visitCode : Code .standard (27 + 9) := ram[
  ⟪searchCode⟫;
  if u = rn then [ ⟪saveCode⟫; addr ← bNext + x; p ← p + cOne; *addr ← p ]
  else [
    addr ← bStat + u; val ← *addr;
    if val = cOne then [ ans ← cZero; root ← rn ]
    else [ *addr ← cOne; addr ← bStack + top; *addr ← u; top ← top + cOne ] ] ]

/-- One round: start with a new time-point, or search from the one on top of the stack. -/
@[expose] def roundCode : Code .standard (27 + 9) := ram[
  if top = cZero then [
    addr ← bStat + root; val ← *addr;
    if val = cTwo then [ root ← root + cOne ]
    else [ *addr ← cOne; *bStack ← root; top ← cOne ] ]
  else [
    addr ← bStack + top; addr ← addr - cOne; x ← *addr;
    addr ← bNext + x; p ← *addr;
    if rm < p then [ addr ← bStat + x; *addr ← cTwo; top ← top - cOne ]
    else [
      addr ← bAct + p; val ← *addr;
      if p = rm then [ val ← x ] else [ val ← val ];
      if val = x then [
        ⟪visitCode⟫ ]
      else [ addr ← bNext + x; p ← p + cOne; *addr ← p ] ] ] ]

/-- The structured program. -/
@[expose] def solver : Code .standard (27 + 9) :=
  .seq setupCode (.seq linkCode (.loop (.lt root rn) roundCode))

/-- **The program**, which returns `1` or `0`. -/
@[expose] def program : Program .standard (27 + 9) := solver.program ans

end Cslib.Algorithms.WordRAM.TemporalNetworks
