/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Digital.MPoly
public meta import CslibFrontier.Languages.Digital.AnfPoly
public meta import CslibFrontier.Languages.Digital.BoolExpr
public meta import CslibFrontier.Languages.Digital.MPoly

/-! # Runtime and normal-form regression tests for `AnfPoly` and `MPoly` sorted merges

Tests for `Cslib.Digital.Anf` (`mmul`, `pxor`, `pmul`, `subst`, `Cslib.Digital.BoolExpr.toAnf`) and
`Cslib.Digital.MPoly` (`add`, `mul`, `substVar`), covering:

* normal-form deduplication, cancellation, and prefix ordering in the kernel (`decide +kernel`);
* large-polynomial `#eval` merges (`n = 14`, `500`, `1000` terms and 300-variable bitmasks) that
  exercise the tail-recursive `@[csimp]` implementations (`mmulImpl`, `pxorImpl`, `MPoly.addImpl`)
  as well as direct `mmulAux`, `pxorAux`, and `MPoly.addAux` calls without exponential blowup.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalAnfMPoly

open Cslib.Digital

/-- Kernel check: `Anf.mmul` deduplicates shared variables and preserves strict order. -/
theorem mmul_interleaved_overlap :
    Anf.mmul [0, 2, 4, 7] [1, 2, 5, 7, 9] = [0, 1, 2, 4, 5, 7, 9] := by
  decide +kernel

/-- Kernel check: `Anf.pxor` cancels identical monomials and orders prefix monomials first. -/
theorem pxor_cancel_and_prefix :
    Anf.pxor [[0, 1], [0, 1, 2], [3]] [[0, 1, 2], [1], [3, 4]] =
      [[0, 1], [1], [3], [3, 4]] := by
  decide +kernel

/-- Kernel check: `MPoly.add` cancels matching bitmasks and merges disjoint masks in order. -/
theorem mpoly_add_cancel_and_merge :
    MPoly.add [1, 3, 8, 15] [2, 3, 7, 15, 31] = [1, 2, 7, 8, 31] := by
  decide +kernel

/-- Negative witness: cancelled monomials do not survive in `Anf.pxor` or `MPoly.add`. -/
theorem cancelled_terms_absent :
    [0, 1, 2] ∉ Anf.pxor [[0, 1], [0, 1, 2]] [[0, 1, 2], [3]] ∧
      3 ∉ MPoly.add [1, 3, 8] [2, 3, 7] := by
  decide +kernel

-- Runtime regression check (`n = 14` previously timed out under `List.rec`, plus `n = 500`):
-- disjoint, cancelling, and direct `Anf.pxorAux` merges (bypassing `@[csimp]`) run fast.
/-- info: (28, 1000, 0, true, true) -/
#guard_msgs in
#eval
  let p14 : Anf.Poly := (List.range 14).map fun i => [i]
  let q14 : Anf.Poly := (List.range 14).map fun i => [i + 14]
  let p20 : Anf.Poly := (List.range 20).map fun i => [2 * i]
  let q20 : Anf.Poly := (List.range 20).map fun i => [i + 10]
  let p500 : Anf.Poly := (List.range 500).map fun i => [2 * i]
  let q500 : Anf.Poly := (List.range 500).map fun i => [2 * i + 1]
  ((Anf.pxor p14 q14).length,
   (Anf.pxor p500 q500).length,
   (Anf.pxor p500 p500).length,
   decide (p14.foldr Anf.pxorAux id q14 = Anf.pxor p14 q14),
   decide (p20.foldr Anf.pxorAux id q20 = Anf.pxor p20 q20))

-- Runtime regression check: `Anf.mmul` and genuinely recursive depth-2000 `.gt` / composed
-- `Anf.mmulAux` and `Anf.pxorAux` calls finish in linear time without eager tail recursion.
/-- info: (750, 2001, 2001, true, true) -/
#guard_msgs in
#eval
  let a : Anf.Mono := (List.range 500).map (· * 2)
  let b : Anf.Mono := (List.range 500).map (· + 250)
  let a14 : Anf.Mono := List.range 14
  let b14 : Anf.Mono := (List.range 14).map (· + 14)
  let a20 : Anf.Mono := (List.range 20).map (· * 2)
  let b20 : Anf.Mono := (List.range 20).map (· + 10)
  let q2000 : Anf.Poly := (List.range 2000).map fun i => [i]
  ((Anf.mmul a b).length,
   (Anf.mmulAux 2000 id (List.range 2000)).length,
   (Anf.pxorAux [2000] id q2000).length,
   decide (a14.foldr Anf.mmulAux id b14 = Anf.mmul a14 b14),
   decide (a20.foldr Anf.mmulAux id b20 = Anf.mmul a20 b20))

-- Runtime regression check: `BoolExpr.toAnf` and `Anf.pmul` over 64-variable expressions.
/-- info: (130, 0, 256) -/
#guard_msgs in
#eval
  let e1 := (List.range 64).foldr (fun i acc => BoolExpr.xor (.var i) acc) (.var 64)
  let e2 := (List.range 64).foldr (fun i acc => BoolExpr.xor (.var (i + 65)) acc) (.var 129)
  let p16 : Anf.Poly := (List.range 16).map fun i => [i]
  let q16 : Anf.Poly := (List.range 16).map fun i => [i + 16]
  ((BoolExpr.xor e1 e2).toAnf.length,
   (BoolExpr.xor e1 e1).toAnf.length,
   (Anf.pmul p16 q16).length)

-- Runtime regression check (`n = 14` previously timed out under `List.rec`, plus `n = 1000`,
-- depth-2000 `.gt` `MPoly.addAux`, and 300-variable bitmasks): linear-time execution.
/-- info: (28, 2000, 0, 2001, 52, true, true) -/
#guard_msgs in
#eval
  let p14 : MPoly := (List.range 14).map (· + 1)
  let q14 : MPoly := (List.range 14).map (· + 15)
  let p20 : MPoly := (List.range 20).map fun i => 2 * i + 1
  let q20 : MPoly := (List.range 20).map (· + 10)
  let p1000 : MPoly := (List.range 1000).map fun i => 2 * i + 1
  let q1000 : MPoly := (List.range 1000).map fun i => 2 * i + 2
  let evens2000 : MPoly := (List.range 2000).map (· * 2)
  let hiMask : MPoly := (List.range 50).map fun i => (1 <<< 250) + 2 * i + 1
  let gMask : MPoly := (List.range 50).map fun i => (1 <<< 280) + 2 * (i + 1)
  ((MPoly.add p14 q14).length,
   (MPoly.add p1000 q1000).length,
   (MPoly.add p1000 p1000).length,
   (MPoly.addAux 4000 id evens2000).length,
   (MPoly.substVar 0 gMask hiMask).length,
   decide (p14.foldr MPoly.addAux id q14 = MPoly.add p14 q14),
   decide (p20.foldr MPoly.addAux id q20 = MPoly.add p20 q20))

end CslibFrontierTests.DigitalAnfMPoly
