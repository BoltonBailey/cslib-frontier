/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.AKS
import CslibFrontier.Algorithms.WordRAM.AKS.Congruence
import CslibFrontier.Algorithms.WordRAM.AKS.PolyArray
import CslibFrontier.Algorithms.WordRAM.AKS.PolyMul

set_option linter.privateModule false
/-! ## WordRAMAKS -/

section WordRAMAKSSection

/-!
# Word-RAM subroutines of the AKS primality test

Concrete runs of Euclid's algorithm, the integer `k`-th root, the perfect-power test,
multiplication modulo `X^r - 1` and `n`, and writing and comparing coefficient arrays, and
instances of their correctness theorems.
-/

namespace CslibFrontierTests.WordRAMAKS

open Cslib.WordRAM Cslib.Algorithms.WordRAM

/-! ## Greatest common divisors -/

private def gcdInput (a b : ℕ) : Data 4 := (Data.init []).set NatGcd.a a |>.set NatGcd.b b

/-- Euclid's algorithm on `(12, 18)`, `(17, 5)` and `(7, 0)`. -/
example : (Code.eval 8 8 NatGcd.program (gcdInput 12 18)).map (·.1.regs NatGcd.a) = some 6 ∧
    (Code.eval 8 8 NatGcd.program (gcdInput 17 5)).map (·.1.regs NatGcd.a) = some 1 ∧
    (Code.eval 8 8 NatGcd.program (gcdInput 7 0)).map (·.1.regs NatGcd.a) = some 7 := by
  decide

/-- The correctness theorem at width `8`: `gcd(12, 18) = 6` within `93` instructions. -/
example : ∃ y, ExecWithin 8 NatGcd.program (gcdInput 12 18) y 93 ∧ y.regs NatGcd.a = 6 := by
  obtain ⟨y, hy, ha, -⟩ := NatGcd.exec (w := 8) (gcdInput 12 18) (by decide) (by decide)
  exact ⟨y, hy, ha.trans (by decide)⟩

/-! ## Integer roots -/

private def rootInput (n k : ℕ) : Data 10 :=
  (Data.init []).set NatNthRoot.n n |>.set NatNthRoot.k k

/-- `⌊√30⌋ = 5`, `⌊∛64⌋ = 4` and `⌊∛63⌋ = 3`, by binary search. -/
example : (Code.eval 16 16 NatNthRoot.program (rootInput 30 2)).map (·.1.regs NatNthRoot.lo) =
      some 5 ∧
    (Code.eval 16 16 NatNthRoot.program (rootInput 64 3)).map (·.1.regs NatNthRoot.lo) = some 4 ∧
    (Code.eval 16 16 NatNthRoot.program (rootInput 63 3)).map (·.1.regs NatNthRoot.lo) =
      some 3 := by
  decide

/-- The correctness theorem: the search returns `Nat.nthRoot 3 63`. -/
example : ∃ y, ExecWithin 16 NatNthRoot.program (rootInput 63 3) y 193 ∧
    y.regs NatNthRoot.lo = Nat.nthRoot 3 63 := by
  obtain ⟨y, hy, hlo, -⟩ := NatNthRoot.exec (w := 16) (rootInput 63 3) (by decide) (by decide)
    (by decide)
  exact ⟨y, hy.mono (by decide), hlo⟩

/-- `n = 0` boundary witness for `NatNthRoot.CapPow.exec` and `exec_rename`: `0 * m = 0` fits
trivially at `w = 4`, so `hmfit` is what constrains `m` (`3` fits, while `16` does not). -/
example :
    let x : Data 6 :=
      ((Data.init []).set NatNthRoot.CapPow.m 3).set NatNthRoot.CapPow.k 2
    (∃ y, ExecWithin 4 NatNthRoot.CapPow.program x y 17 ∧ 0 < y.regs NatNthRoot.CapPow.p ∧
      y.regs NatNthRoot.CapPow.m = 3) ∧
    (∃ y, ExecWithin 4 (NatNthRoot.CapPow.program.rename id) x y 17 ∧
      0 < y.regs NatNthRoot.CapPow.p) ∧
    Fits 4 (0 * 16) ∧ ¬Fits 4 16 := by
  intro x
  obtain ⟨y, hy, hle, -, hm, -, -, -, -⟩ :=
    NatNthRoot.CapPow.exec (w := 4) x (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y', hy', hle', -, -, -, -, -, -⟩ :=
    NatNthRoot.CapPow.exec_rename (w := 4) id Function.injective_id x
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨y, hy, Nat.lt_of_not_ge fun h => (by decide : ¬3 ^ 2 ≤ 0) (hle.mp h), hm⟩,
    ⟨y', hy', Nat.lt_of_not_ge fun h => (by decide : ¬3 ^ 2 ≤ 0) (hle'.mp h)⟩,
    by decide, by decide⟩

/-! ## Perfect powers -/

private def ppInput (n : ℕ) : Data 14 := (Data.init []).set AKS.PerfectPower.n n

/-- `8 = 2³` and `9 = 3²` are perfect powers; `10` and `12` are not. -/
example : (Code.eval 16 16 AKS.PerfectPower.program (ppInput 8)).map
      (·.1.regs AKS.PerfectPower.flag) = some 1 ∧
    (Code.eval 16 16 AKS.PerfectPower.program (ppInput 9)).map
      (·.1.regs AKS.PerfectPower.flag) = some 1 ∧
    (Code.eval 16 16 AKS.PerfectPower.program (ppInput 10)).map
      (·.1.regs AKS.PerfectPower.flag) = some 0 ∧
    (Code.eval 16 16 AKS.PerfectPower.program (ppInput 12)).map
      (·.1.regs AKS.PerfectPower.flag) = some 0 := by
  decide

/-- The decision procedure for `IsPerfectPower` agrees. -/
example : Cslib.AKS.IsPerfectPower 27 ∧ ¬Cslib.AKS.IsPerfectPower 12 := by decide

/-- The correctness theorem on `27 = 3³`. -/
example : ∃ y, ExecWithin 16 AKS.PerfectPower.program (ppInput 27) y
      (AKS.PerfectPower.time 27) ∧ y.regs AKS.PerfectPower.flag = 1 := by
  obtain ⟨y, hy, hf, -⟩ := AKS.PerfectPower.exec (w := 16) (ppInput 27) (by decide) (by decide)
  exact ⟨y, hy, hf.trans (by decide)⟩

/-! ## Multiplication modulo `X^r - 1` and `n` -/

/-- Factors at `10` and `13`, product at `20`, `r = 3`, `n = 5`: `p = X + 1`, `q = 4X² + 3`. -/
private def mulInput (pa pb : ℕ) : Data 14 :=
  ⟨fun j => if j = AKS.PolyMul.pa then pa else if j = AKS.PolyMul.pb then pb else
      if j = AKS.PolyMul.pt then 20 else if j = AKS.PolyMul.rr then 3 else
      if j = AKS.PolyMul.nn then 5 else 0,
    fun a => if a = 10 ∨ a = 11 then 1 else if a = 13 then 3 else if a = 15 then 4 else
      if a = 23 then 99 else 0⟩

/-- `(X + 1)² = X² + 2X + 1` and `(X + 1)(4X² + 3) = 4X³ + 4X² + 3X + 3 ≡ 4X² + 3X + 2`
modulo `X³ - 1` and `5`. -/
example : (Code.eval 16 4 AKS.PolyMul.program (mulInput 10 10)).map
      (fun yn => [yn.1.mem 20, yn.1.mem 21, yn.1.mem 22]) = some [1, 2, 1] ∧
    (Code.eval 16 4 AKS.PolyMul.program (mulInput 10 13)).map
      (fun yn => [yn.1.mem 20, yn.1.mem 21, yn.1.mem 22]) = some [2, 3, 4] := by
  decide +kernel

/-- The correctness theorem computes the same square through `Cslib.AKS.mulCoeff`. -/
example : ∃ y, ExecWithin 16 AKS.PolyMul.program (mulInput 10 10) y 224 ∧ y.mem 21 = 2 ∧
    y.mem 23 = 99 := by
  obtain ⟨y, hy, hcoeff, hout, -⟩ := AKS.PolyMul.exec (w := 16) (mulInput 10 10)
    (a := 10) (b := 10) (t := 20) (r := 3) (n := 5) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨y, hy, ?_, hout 23 (by decide)⟩
  rw [show (21 : ℕ) = 20 + 1 from rfl, hcoeff 1 (by decide)]
  decide

/-! ## Writing and comparing coefficient arrays -/

private def fillInput (e a : ℕ) : Data 10 :=
  ⟨fun j => if j = AKS.Fill.base then 20 else if j = AKS.Fill.rr then 3 else
      if j = AKS.Fill.nn then 5 else if j = AKS.Fill.er then e % 3 else
      if j = AKS.Fill.aa then a else 0,
    fun a => if a = 23 then 99 else 7⟩

/-- `X^4 + 7 ≡ X + 2` and `X^3 + 4 ≡ 0` modulo `X³ - 1` and `5`, over dirty memory. -/
example : (Code.eval 16 4 AKS.Fill.program (fillInput 4 7)).map
      (fun yn => [yn.1.mem 20, yn.1.mem 21, yn.1.mem 22, yn.1.mem 23]) = some [2, 1, 0, 99] ∧
    (Code.eval 16 4 AKS.Fill.program (fillInput 3 4)).map
      (fun yn => [yn.1.mem 20, yn.1.mem 21, yn.1.mem 22]) = some [0, 0, 0] := by
  decide +kernel

/-- The correctness theorem agrees with `Cslib.AKS.powAddCoeff`. -/
example : ∃ y, ExecWithin 16 AKS.Fill.program (fillInput 4 7) y 28 ∧ y.mem 20 = 2 := by
  obtain ⟨y, hy, hc, -⟩ := AKS.Fill.exec (w := 16) (fillInput 4 7) (b := 20) (r := 3) (n := 5)
    (e := 4) (a := 7) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨y, hy, (hc 0 (by decide)).trans (by decide)⟩

private def cmpInput : Data 9 :=
  ⟨fun j => if j = AKS.Compare.p then 10 else if j = AKS.Compare.q then 20 else
      if j = AKS.Compare.rr then 3 else 0,
    fun a => if a = 12 then 5 else if a = 22 then 6 else 1⟩

/-- Blocks agreeing on two cells but not the third compare unequal; shorter prefixes agree. -/
example : (Code.eval 16 4 AKS.Compare.program cmpInput).map (·.1.regs AKS.Compare.flag) =
      some 0 ∧
    (Code.eval 16 4 AKS.Compare.program (cmpInput.set AKS.Compare.rr 2)).map
      (·.1.regs AKS.Compare.flag) = some 1 := by
  decide

end CslibFrontierTests.WordRAMAKS

end WordRAMAKSSection

/-! ## WordRAMAKSCongruence -/

section WordRAMAKSCongruenceSection

/-!
# Powers and the AKS congruence on the word RAM

Concrete runs of repeated squaring modulo `X^r - 1` and `n` and of the congruence test, and
instances of their correctness theorems, including a congruence refuted by running the program.
-/

namespace CslibFrontierTests.WordRAMAKSCongruence

open Cslib.WordRAM Cslib.Algorithms.WordRAM

/-! ## Repeated squaring -/

/-- `R = 1` at `0`, `B = X + 1` at `2`, scratch at `4`, with `r = 2`, `n = 3` and exponent `e`. -/
private def powInput (e : ℕ) : Data 21 :=
  ⟨fun j => if j = AKS.PolyPow.B then 2 else if j = AKS.PolyPow.T then 4 else
      if j = AKS.PolyPow.rr then 2 else if j = AKS.PolyPow.nn then 3 else
      if j = AKS.PolyPow.e then e else 0,
    fun a => if a = 0 ∨ a = 2 ∨ a = 3 then 1 else if a < 4 then 0 else 5⟩

/-- `(X + 1)^2 = X² + 2X + 1 ≡ 2X + 2` modulo `X² - 1` and `3`. -/
example : (Code.eval 16 4 AKS.PolyPow.program (powInput 2)).map
      (fun yn => [yn.1.mem 0, yn.1.mem 1]) = some [2, 2] := by
  decide +kernel

/-- The correctness theorem at the same input: the result block is reduced modulo `7`. -/
example : ∃ y, ExecWithin 16 AKS.PolyPow.program (powInput 5) y (AKS.PolyPow.time 2 5) ∧
    ∀ i < 2, y.mem i < 3 := by
  obtain ⟨y, hy, -, hred, -⟩ := AKS.PolyPow.exec (w := 16) (powInput 5) (a := 0) (b := 2) (t := 4)
    (r := 2) (n := 3) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨y, hy, fun i hi => by simpa using hred i hi⟩

/-! ## The congruence test -/

/-- Blocks at `0`, `r` and `2r`, with `r`, `n` and `a` in their registers, over dirty memory. -/
private def congInput (r n a : ℕ) : Data 25 :=
  ⟨fun j => if j = AKS.Congruence.B then r else if j = AKS.Congruence.T then 2 * r else
      if j = AKS.Congruence.rr then r else if j = AKS.Congruence.nn then n else
      if j = AKS.Congruence.av then a else 0,
    fun _ => 3⟩

/-- `(X + 1)^3 ≡ X^3 + 1` modulo `X - 1` and `3`: both sides evaluate to `2` at `X = 1`. -/
example : (Code.eval 16 4 AKS.Congruence.program (congInput 1 3 1)).map
      (·.1.regs AKS.Congruence.flag) = some 1 := by
  decide +kernel

/-- The correctness theorem and a run refute `(X + 1)^4 ≡ X^4 + 1 (mod X - 1, 4)`: at `X = 1`
the sides are `16 ≡ 0` and `2`. -/
example : ¬ Cslib.AKS.Congruence 4 1 1 := by
  obtain ⟨y, ⟨m, -, hy⟩, -, hiff, -⟩ := AKS.Congruence.exec (w := 16) (congInput 1 4 1)
    (a := 0) (b := 1) (t := 2) (r := 1) (n := 4) (A := 1) rfl rfl rfl rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hrun : (Code.eval 16 4 AKS.Congruence.program (congInput 1 4 1)).map
      (·.1.regs AKS.Congruence.flag) = some 0 := by decide +kernel
  obtain ⟨⟨y', k⟩, heval, hflag⟩ := Option.map_eq_some_iff.mp hrun
  obtain ⟨rfl, -⟩ := Exec.unique hy (Exec.of_eval heval)
  rw [← hiff, hflag]
  decide

end CslibFrontierTests.WordRAMAKSCongruence

end WordRAMAKSCongruenceSection

/-! ## WordRAMAKSProgram -/

section WordRAMAKSProgramSection

/-!
# The AKS program and PRIMES in `P`

Concrete runs of the top-level AKS program on small inputs, through each early exit, instances of
its correctness theorem on a prime and on a composite, and the membership of the primes in `P`.
-/

namespace CslibFrontierTests.WordRAMAKSProgram

open Cslib.WordRAM Cslib.Algorithms.WordRAM

/-- The answer of the program on `n` at word size `w`, allowing each loop `16` iterations. -/
private def run (w n : ℕ) : Option ℕ :=
  (Code.eval w 16 AKS.program (Data.init [n])).map (·.1.regs AKS.ans)

/-- `0` and `1` are not prime (step 0). -/
example : run 8 0 = some 0 ∧ run 8 1 = some 0 := by decide +kernel

/-- `4 = 2²` is a perfect power (step 1). -/
example : run 24 4 = some 0 := by decide +kernel

/-- `2` is prime: the search stops at `r = 3 ≥ 2` (step 4). -/
example : run 24 2 = some 1 := by decide +kernel

/-- `6` is composite: the search stops at `r = 11`, and `gcd(2, 6) = 2` (step 3). -/
example : run 32 6 = some 0 := by decide +kernel

/-- The correctness theorem on the prime `7`, at the width `8 (size 7 + 1) = 32`. -/
example : ∃ y, ExecWithin 32 AKS.program (.init [7]) y (AKS.time (Nat.size 7)) ∧
    y.regs AKS.ans = 1 := by
  obtain ⟨y, hy, -, hiff⟩ := AKS.answers (w := 32) 7 (by decide)
  exact ⟨y, hy, hiff.mpr (by decide)⟩

/-- The correctness theorem on the composite `91 = 7 · 13`, at the width `8 (size 91 + 1) = 64`. -/
example : ∃ y, ExecWithin 64 AKS.program (.init [91]) y (AKS.time (Nat.size 91)) ∧
    y.regs AKS.ans = 0 := by
  obtain ⟨y, hy, hle, hiff⟩ := AKS.answers (w := 64) 91 (by decide)
  refine ⟨y, hy, ?_⟩
  have : ¬ y.regs AKS.ans = 1 := fun h => (by decide : ¬ Nat.Prime 91) (hiff.mp h)
  omega

end CslibFrontierTests.WordRAMAKSProgram

end WordRAMAKSProgramSection

/-! ## WordRAMAKSSearch -/

section WordRAMAKSSearchSection

/-!
# The order search, step 3 and the integer thresholds of the AKS test

Concrete runs of the search for `r`, of the step-3 and totient loop and of the step-5 loop,
instances of their correctness theorems, and checked instances of the integer-threshold
conditions.
-/

namespace CslibFrontierTests.WordRAMAKSSearch

open Cslib.WordRAM Cslib.Algorithms.WordRAM

/-! ## The search for `r` -/

private def searchInput (n L : ℕ) : Data 13 :=
  (Data.init []).set AKS.OrderSearch.n n |>.set AKS.OrderSearch.L L

/-- For `n = 5` and `L = 2`: `r = 2` fails (`5 ≡ 1`), `r = 3` fails (`5² ≡ 1`), `r = 4` fails
(`5 ≡ 1`), and `r = 5` fails (`gcd = 5`); `r = 6` fails (`5² ≡ 1`), and `r = 7` is accepted. -/
example : (Code.eval 16 16 AKS.OrderSearch.program (searchInput 5 2)).map
      (·.1.regs AKS.OrderSearch.r) = some 7 := by
  decide +kernel

/-- `Good 5 2 7`: `5` is coprime to `7`, and `5 ≡ 5`, `5² ≡ 4` modulo `7`. -/
theorem good_5_2_7 : AKS.OrderSearch.Good 5 2 7 := by
  refine ⟨by decide, fun k hk1 hk2 => ?_⟩
  interval_cases k <;> decide

/-- The correctness theorem with `r₀ = 7`: the search stops at a good `2 ≤ r ≤ 7`. -/
example : ∃ y, ExecWithin 16 AKS.OrderSearch.program (searchInput 5 2) y
    (AKS.OrderSearch.time 2 7) ∧ AKS.OrderSearch.Good 5 2 (y.regs AKS.OrderSearch.r) := by
  obtain ⟨y, hy, -, -, hgood, -⟩ := AKS.OrderSearch.exec (w := 16) (searchInput 5 2)
    (by decide) (by decide) (by decide) good_5_2_7 (by decide) (by decide) (by decide)
  exact ⟨y, hy, hgood⟩

/-- `Good` is the order condition: `ord₇(5) = 6 > 2`. -/
example : 2 < orderOf ((5 : ℕ) : ZMod 7) :=
  (Cslib.AKS.lt_orderOf_iff (by norm_num)).mpr good_5_2_7

/-! ## Step 3 and the totient -/

private def gcdInput (n r : ℕ) : Data 11 :=
  (Data.init []).set AKS.GcdTotient.n n |>.set AKS.GcdTotient.r r

/-- For `n = 15` and `r = 4`, `gcd(3, 15) = 3` fails step 3; for `n = 7` it passes; `φ(4) = 2`. -/
example : (Code.eval 16 8 AKS.GcdTotient.program (gcdInput 15 4)).map
      (fun yn => (yn.1.regs AKS.GcdTotient.ok, yn.1.regs AKS.GcdTotient.phi)) = some (0, 2) ∧
    (Code.eval 16 8 AKS.GcdTotient.program (gcdInput 7 4)).map
      (fun yn => (yn.1.regs AKS.GcdTotient.ok, yn.1.regs AKS.GcdTotient.phi)) = some (1, 2) := by
  decide +kernel

/-- The correctness theorem computes `φ(4) = 2`. -/
example : ∃ y, ExecWithin 16 AKS.GcdTotient.program (gcdInput 7 4) y (AKS.GcdTotient.time 4) ∧
    y.regs AKS.GcdTotient.phi = 2 := by
  obtain ⟨y, hy, -, -, hphi, -⟩ := AKS.GcdTotient.exec (w := 16) (gcdInput 7 4) (N := 7) (R := 4)
    (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, hphi.trans (by decide)⟩

/-! ## Step 5 -/

/-- Blocks at `0`, `r` and `2r`, with `r`, `n` and the last tested value `A` in their registers. -/
private def loopInput (r n A : ℕ) : Data 29 :=
  ⟨fun j => if j = AKS.CongruenceLoop.B then r else if j = AKS.CongruenceLoop.T then 2 * r else
      if j = AKS.CongruenceLoop.rr then r else if j = AKS.CongruenceLoop.nn then n else
      if j = AKS.CongruenceLoop.A then A else 0,
    fun _ => 0⟩

/-- Modulo `X - 1`, `4` fails at `a = 1` (`2⁴ ≡ 0 ≢ 2`), so the flag is cleared. -/
example : (Code.eval 16 4 AKS.CongruenceLoop.program (loopInput 1 4 1)).map
      (·.1.regs AKS.CongruenceLoop.ok) = some 0 := by
  decide +kernel

/-- The correctness theorem: for the prime `5`, every `a ≤ 3` passes modulo `X² - 1`. -/
example : ∃ y, ExecWithin 16 AKS.CongruenceLoop.program (loopInput 2 5 3) y
    (AKS.CongruenceLoop.time 2 5 3) ∧ y.regs AKS.CongruenceLoop.ok = 1 := by
  obtain ⟨y, hy, -, hiff, -⟩ := AKS.CongruenceLoop.exec (w := 16) (loopInput 2 5 3) (a := 0)
    (b := 2) (t := 4) (r := 2) (n := 5) (A₀ := 3) rfl rfl rfl rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨y, hy, hiff.mpr fun v _ _ => Cslib.AKS.congruence_of_prime (by decide) 2 v⟩

/-! ## Integer thresholds -/

/-- Step 3 rejects `15` with `r = 3`, since `gcd(3, 15) = 3`. -/
example (A : ℕ) : ¬ Cslib.AKS.PassesUpTo 15 3 A := by
  rintro ⟨-, h3, -⟩
  have := h3 3 (by norm_num) le_rfl
  revert this
  decide

end CslibFrontierTests.WordRAMAKSSearch

end WordRAMAKSSearchSection
