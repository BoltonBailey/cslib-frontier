/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC.GateKit
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

import CslibFrontier.Computability.Circuit.Boolean.Encoding.LogSpace
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Space

/-!
# Core 4-stage De Morgan compiler, well-formedness, stage getters, and space certificate

Defines `ExtGateMode`, power-of-2 block geometry (`stagePow`, `totalGates`, `mapWirePow`), the
unified gate generator (`blockGatePow`, `compileGates`), the well-formed compiled circuit
(`compiledCircuit`, `code_compiledCircuit`), its linear-workspace certificate
(`blockGatePow_inSpace`), and shared stage-indexing getters used by `Compiler.Eval` and
`Compiler.Depth`.
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Extended gate mode and power-of-2 block geometry -/

/-- Extended gate family supported by the uniform De Morgan compilers (`MAJ` or `MOD_q`). -/
inductive ExtGateMode where
  /-- Majority gates (`TCⁱ`). -/
  | maj
  /-- Modular counting gates (`ACⁱ[q]`). -/
  | mod (q : ℕ)
  deriving DecidableEq, Repr

/-- Boolean gate family associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.gateFn : ExtGateMode → (m : ℕ) → BitString m → Bool
  | .maj => majority
  | .mod q => modGate q

/-- Extended unbounded interpretation associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.interp (mode : ExtGateMode) :
    Interpretation Unbounded.extSignature Bool :=
  Unbounded.extInterpretation mode.gateFn

/-- Bit width of Stage-3 local gate index `gloc < 2 ^ mode.qPad`. -/
@[expose] def ExtGateMode.qPad : ExtGateMode → ℕ
  | .maj => 4
  | .mod q => Nat.size (8 * q * q + 16)

/-- Per-stage gate stride as a cubic polynomial in `powR = 2 ^ r`:
`stagePow mode (2 ^ r) = 2 ^ (3 * r + 7 + mode.qPad)`. -/
@[expose] def stagePow (mode : ExtGateMode) (powR : ℕ) : ℕ :=
  powR * powR * powR * 2 ^ (7 + mode.qPad)

/-- Total gate count of the compiled De Morgan circuit (`2 ^ r * (4 * stagePow mode (2 ^ r))`). -/
@[expose] def totalGates (mode : ExtGateMode) (r : ℕ) : ℕ :=
  2 ^ r * (4 * stagePow mode (2 ^ r))

/-- Maps a source wire `v` to its compiled wire (`v` for inputs, Stage-3 output gate for source
gates), parameterized by `powR = 2 ^ r`. -/
@[expose] def mapWirePow (mode : ExtGateMode) (n r powR v : ℕ) : ℕ :=
  let stPow := stagePow mode powR
  if v < n then v
  else n + (v - n) * (4 * stPow) + (3 * stPow + ((2 * r + 1) * 2 ^ mode.qPad + 3))

/-! ### Part 2: Internal wire layout and stage-gate definitions -/

namespace Internal

/-- Binary word width `2 * r + 1` sufficient to represent counts up to `2 ^ (2 * r)`. -/
abbrev wordWidth (r : ℕ) : ℕ := 2 * r + 1

/-- Starting wire index of compiled block `g` (`n + g * (4 * stagePow mode (2 ^ r))`). -/
abbrev blockBase (mode : ExtGateMode) (n r g : ℕ) : ℕ :=
  n + g * (4 * stagePow mode (2 ^ r))

/-- Stage-0 `false` constant wire in a block at `base`. -/
@[expose] def falseWire (base powR : ℕ) : ℕ := base + 2 * (powR * powR)

/-- Stage-0 `true` constant wire in a block at `base`. -/
@[expose] def trueWire (base powR : ℕ) : ℕ := falseWire base powR + 1

/-- Stage-0 leaf wire for `side ∈ {0, 1}` and leaf index `idx < powR * powR`. -/
@[expose] def leafWire (base powR side idx : ℕ) : ℕ := base + side * (powR * powR) + idx

/-- Stage-1 carry-save tree wire at internal node `k`, `side`, `bit`, and local `gate < 32`. -/
@[expose] def stage1Wire (mode : ExtGateMode) (base powR k side bit gate : ℕ) : ℕ :=
  base + stagePow mode powR + (((k * 2 + side) * powR + bit) * 32 + gate)

/-- Stage-2 ripple-carry adder wire at `bit`, `side`, and local `gate < 16`. -/
@[expose] def stage2Wire (mode : ExtGateMode) (base powR bit side gate : ℕ) : ℕ :=
  base + 2 * stagePow mode powR + ((bit * 2 + side) * 16 + gate)

/-- Stage-3 evaluator/selector wire at `step` and local offset `gloc < 2 ^ mode.qPad`. -/
@[expose] def stage3Wire (mode : ExtGateMode) (base powR step gloc : ℕ) : ℕ :=
  base + 3 * stagePow mode powR + (step * 2 ^ mode.qPad + gloc)

/-- Block-local Stage-1 wire notation `stage1Wire m (blockBase m n r g) (2 ^ r) k s b gl`. -/
scoped macro "blkS1" ppSpace m:term:arg ppSpace n:term:arg ppSpace r:term:arg ppSpace g:term:arg
    ppSpace k:term:arg ppSpace s:term:arg ppSpace b:term:arg ppSpace gl:term:arg : term =>
  `(stage1Wire $m (blockBase $m $n $r $g) (2 ^ $r) $k $s $b $gl)

/-- Block-local Stage-2 wire notation `stage2Wire m (blockBase m n r g) (2 ^ r) b s gl`. -/
scoped macro "blkS2" ppSpace m:term:arg ppSpace n:term:arg ppSpace r:term:arg ppSpace g:term:arg
    ppSpace b:term:arg ppSpace s:term:arg ppSpace gl:term:arg : term =>
  `(stage2Wire $m (blockBase $m $n $r $g) (2 ^ $r) $b $s $gl)

/-- Block-local Stage-3 wire notation `stage3Wire m (blockBase m n r g) (2 ^ r) st gl`. -/
scoped macro "blkS3" ppSpace m:term:arg ppSpace n:term:arg ppSpace r:term:arg ppSpace g:term:arg
    ppSpace st:term:arg ppSpace gl:term:arg : term =>
  `(stage3Wire $m (blockBase $m $n $r $g) (2 ^ $r) $st $gl)

/-- Block-local Stage-3 `MOD_{q'+2}` DFA cell wire notation `(t, s, u, c)`. -/
scoped macro "modCell" ppSpace q':term:arg ppSpace n:term:arg ppSpace r:term:arg ppSpace g:term:arg
    ppSpace t:term:arg ppSpace s:term:arg ppSpace u:term:arg ppSpace c:term:arg : term =>
  `(stage3Wire (ExtGateMode.mod ($q' + 2)) (blockBase (ExtGateMode.mod ($q' + 2)) $n $r $g)
    (2 ^ $r) $t (8 + 4 * ($s * ($q' + 2) + $u) + $c))

/-- Output wire of CSA tree node `nodeIdx` (`word = 0` sum, `word = 1` shifted carry) at `bit`. -/
@[expose] def csaNodeWire (mode : ExtGateMode) (base powR side nodeIdx word bit : ℕ) : ℕ :=
  let p2 := powR * powR
  if nodeIdx < p2 then
    if word = 0 ∧ bit = 0 then leafWire base powR side nodeIdx else falseWire base powR
  else
    let k := nodeIdx - p2
    if word = 0 then stage1Wire mode base powR k side bit 24
    else if bit = 0 then falseWire base powR
    else stage1Wire mode base powR k side (bit - 1) 29

/-- Previous-step state wire for the Stage-3 `MOD_q` residue automaton at `step` and state `u`. -/
@[expose] def modPrevWire (mode : ExtGateMode) (base powR q step u : ℕ) : ℕ :=
  if step = 0 then
    if u = 0 then trueWire base powR else falseWire base powR
  else
    stage3Wire mode base powR (step - 1) (8 + 4 * (u * q + (q - 1)) + 3)

/-- Block-local `MOD_{q'+2}` previous-step state wire notation `(t, u)`. -/
scoped macro "blkModPrev" ppSpace q':term:arg ppSpace n:term:arg ppSpace r:term:arg
    ppSpace g:term:arg ppSpace t:term:arg ppSpace u:term:arg : term =>
  `(modPrevWire (ExtGateMode.mod ($q' + 2)) (blockBase (ExtGateMode.mod ($q' + 2)) $n $r $g)
    (2 ^ $r) ($q' + 2) $t $u)

/-- Closed-form `c`-th gate (`c < 4`) inside the `MOD_{q'+2}` Stage-3 transition cell `(t, s, u)`.
-/
@[expose] def modSubGate (q' base powR r t s u c : ℕ) : Op × List ℕ :=
  let q := q' + 2
  let su := s * q + u
  let gBase := stage3Wire (.mod q) base powR t (8 + 4 * su)
  let pW := modPrevWire (.mod q) base powR q t u
  if c = 0 then
    if (2 * u) % q = s then (.and, [pW, stage3Wire (.mod q) base powR t 7])
    else (.const false, [])
  else if c = 1 then
    if (2 * u + 1) % q = s then
      (.and, [pW, stage2Wire (.mod q) base powR (wordWidth r - 1 - t) 0 9])
    else (.const false, [])
  else if c = 2 then (.or, [gBase, gBase + 1])
  else
    (.or, [if u = 0 then falseWire base powR
      else stage3Wire (.mod q) base powR t (8 + 4 * (s * q + (u - 1)) + 3), gBase + 2])

/-- Stage-3 body gate (`step < wordWidth r`) for `anyT`, `anyF`, `F ≤ T`, and `MOD_q` DFA. -/
@[expose] def stage3BodyGate (mode : ExtGateMode) (base r powR step gloc : ℕ) : Op × List ℕ :=
  if gloc = 0 then
    (.or, [stage2Wire mode base powR step 0 9,
      if step = 0 then falseWire base powR else stage3Wire mode base powR (step - 1) 0])
  else if gloc = 1 then
    (.or, [stage2Wire mode base powR step 1 9,
      if step = 0 then falseWire base powR else stage3Wire mode base powR (step - 1) 1])
  else if gloc = 2 then (.not, [stage2Wire mode base powR step 1 9])
  else if gloc = 3 then
    (.and, [stage2Wire mode base powR step 0 9, stage3Wire mode base powR step 2])
  else if gloc = 4 then
    (.or, [stage2Wire mode base powR step 0 9, stage3Wire mode base powR step 2])
  else if gloc = 5 then
    (.and, [stage3Wire mode base powR step 4,
      if step = 0 then trueWire base powR else stage3Wire mode base powR (step - 1) 6])
  else if gloc = 6 then
    (.or, [stage3Wire mode base powR step 3, stage3Wire mode base powR step 5])
  else
    match mode with
    | .mod (q' + 2) =>
      let q := q' + 2
      if gloc = 7 then (.not, [stage2Wire (.mod q) base powR (wordWidth r - 1 - step) 0 9])
      else if gloc < 8 + 4 * q * q then
        let rem := gloc - 8
        let su := rem / 4
        modSubGate q' base powR r step (su / q) (su % q) (rem % 4)
      else (.const false, [])
    | _ => (.const false, [])

/-- Stage-3 final row (`step = wordWidth r`) negations, mode readout, and kind selector. -/
@[expose] def stage3RowWGate (mode : ExtGateMode) (base r powR kind gloc : ℕ) : Op × List ℕ :=
  let W := wordWidth r
  if gloc = 0 then (.not, [stage3Wire mode base powR (W - 1) 0])
  else if gloc = 1 then (.not, [stage3Wire mode base powR (W - 1) 1])
  else if gloc = 2 then
    match mode with
    | .maj => (.or, [stage3Wire .maj base powR (W - 1) 6,
        stage3Wire .maj base powR (W - 1) 6])
    | .mod 0 => (.or, [stage3Wire (.mod 0) base powR (W - 1) 0,
        stage3Wire (.mod 0) base powR (W - 1) 0])
    | .mod 1 => (.const false, [])
    | .mod (q' + 2) => (.not, [stage3Wire (.mod (q' + 2)) base powR (W - 1)
        (8 + 4 * (q' + 1) + 3)])
  else if gloc = 3 then
    let selW :=
      if kind = 0 then stage3Wire mode base powR W 0
      else if kind = 1 then stage3Wire mode base powR W 1
      else if kind = 2 then stage3Wire mode base powR (W - 1) 0
      else stage3Wire mode base powR W 2
    (.and, [selW, selW])
  else (.const false, [])

/-- Every extended gate mode has `16 ≤ 2 ^ mode.qPad`. -/
theorem qPad_two_pow_ge_16 (mode : ExtGateMode) : 16 ≤ 2 ^ mode.qPad := by
  cases mode with
  | maj => decide
  | mod q =>
    have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
    dsimp only [ExtGateMode.qPad]
    omega

/-- Stage-3 `MOD_q` local offsets `8 + 4 * q * q` fit strictly below `2 ^ (ExtGateMode.mod q).qPad`.
-/
theorem mod_gloc_bound (q : ℕ) : 8 + 4 * q * q < 2 ^ (ExtGateMode.mod q).qPad := by
  have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
  dsimp only [ExtGateMode.qPad]
  have : 4 * q * q ≤ 8 * q * q := by
    rw [Nat.mul_assoc 4, Nat.mul_assoc 8]
    exact Nat.mul_le_mul_right (q * q) (by decide)
  omega

private theorem two_pow_mul_self (r : ℕ) : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
  rw [← pow_add, two_mul]

/-- Local offset addition on `stage1Wire`. -/
theorem stage1Wire_add (mode : ExtGateMode) (base powR k side bit a b : ℕ) :
    stage1Wire mode base powR k side bit a + b = stage1Wire mode base powR k side bit (a + b) := by
  dsimp only [stage1Wire]
  omega

/-- Local offset addition on `stage2Wire`. -/
theorem stage2Wire_add (mode : ExtGateMode) (base powR bit side a b : ℕ) :
    stage2Wire mode base powR bit side a + b = stage2Wire mode base powR bit side (a + b) := by
  dsimp only [stage2Wire]
  omega

/-- Local offset addition on `stage3Wire`. -/
theorem stage3Wire_add (mode : ExtGateMode) (base powR step a b : ℕ) :
    stage3Wire mode base powR step a + b = stage3Wire mode base powR step (a + b) := by
  dsimp only [stage3Wire]
  omega

/-- Every Stage-1 wire inside block `g` is at least `n`. -/
theorem stage1Wire_ge (mode : ExtGateMode) (n r g k side bit gate : ℕ) :
    n ≤ blkS1 mode n r g k side bit gate := by
  dsimp only [stage1Wire, blockBase]
  omega

/-- Every Stage-2 wire inside block `g` is at least `n`. -/
theorem stage2Wire_ge (mode : ExtGateMode) (n r g bit side gate : ℕ) :
    n ≤ blkS2 mode n r g bit side gate := by
  dsimp only [stage2Wire, blockBase]
  omega

/-- Every Stage-3 wire inside block `g` is at least `n`. -/
theorem stage3Wire_ge (mode : ExtGateMode) (n r g step gloc : ℕ) :
    n ≤ blkS3 mode n r g step gloc := by
  dsimp only [stage3Wire, blockBase]
  omega

/-- Compiled gate wire `mapWirePow mode n r (2 ^ r) (n + g)` is Stage-3 output `(wordWidth r, 3)`.
-/
theorem mapWirePow_gate_eq (mode : ExtGateMode) (n r g : ℕ) :
    mapWirePow mode n r (2 ^ r) (n + g) = blkS3 mode n r g (wordWidth r) 3 := by
  dsimp only [mapWirePow, stage3Wire, blockBase, wordWidth]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  omega

/-- `csaNodeWire` at a leaf index `nodeIdx < 2 ^ (2 * r)`. -/
theorem csaNodeWire_leaf (mode : ExtGateMode) {base r side nodeIdx word bit : ℕ}
    (hlt : nodeIdx < 2 ^ (2 * r)) :
    csaNodeWire mode base (2 ^ r) side nodeIdx word bit =
      if word = 0 ∧ bit = 0 then leafWire base (2 ^ r) side nodeIdx
      else falseWire base (2 ^ r) := by
  dsimp only [csaNodeWire]
  rw [two_pow_mul_self, ite_eq_left hlt]

/-- `csaNodeWire` sum word (`word = 0`) at an internal node `2 ^ (2 * r) ≤ nodeIdx`. -/
theorem csaNodeWire_internal_zero (mode : ExtGateMode) {base r side nodeIdx bit : ℕ}
    (hge : 2 ^ (2 * r) ≤ nodeIdx) :
    csaNodeWire mode base (2 ^ r) side nodeIdx 0 bit =
      stage1Wire mode base (2 ^ r) (nodeIdx - 2 ^ (2 * r)) side bit 24 := by
  dsimp only [csaNodeWire]
  rw [two_pow_mul_self, ite_eq_right (Nat.not_lt.mpr hge), ite_eq_left rfl]

/-- `csaNodeWire` carry word (`word = 1`) at an internal node `2 ^ (2 * r) ≤ nodeIdx`. -/
theorem csaNodeWire_internal_one (mode : ExtGateMode) {base r side nodeIdx bit : ℕ}
    (hge : 2 ^ (2 * r) ≤ nodeIdx) :
    csaNodeWire mode base (2 ^ r) side nodeIdx 1 bit =
      if bit = 0 then falseWire base (2 ^ r)
      else stage1Wire mode base (2 ^ r) (nodeIdx - 2 ^ (2 * r)) side (bit - 1) 29 := by
  dsimp only [csaNodeWire]
  rw [two_pow_mul_self, ite_eq_right (Nat.not_lt.mpr hge), ite_eq_right one_ne_zero]

end Internal

open Internal

private theorem two_mul_two_pow_sq (r : ℕ) : 2 * (2 ^ r * 2 ^ r) = 2 ^ (2 * r + 1) := by
  rw [two_pow_mul_self, pow_succ']

private theorem stagePow_two_pow (mode : ExtGateMode) (r : ℕ) :
    stagePow mode (2 ^ r) = 2 ^ (3 * r + 7 + mode.qPad) := by
  dsimp only [stagePow]
  rw [← pow_add, ← pow_add, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

private theorem wordWidth_lt_two_pow {r : ℕ} (hr : 3 ≤ r) : wordWidth r < 2 ^ r := by
  dsimp only [wordWidth]
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ']
    omega

private theorem stage1_sub_lt (mode : ExtGateMode) (r : ℕ) {k side bit gate : ℕ}
    (hk : k < 2 ^ (2 * r)) (hside : side < 2) (hbit : bit < 2 ^ r) (hgate : gate < 32) :
    ((k * 2 + side) * 2 ^ r + bit) * 32 + gate < stagePow mode (2 ^ r) := by
  have h1 := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hk hside) hbit) hgate
  rw [stagePow_two_pow]
  rw [← pow_succ, show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, ← pow_add] at h1
  exact h1.trans_le (Nat.pow_le_pow_right two_pos (by omega))

private theorem stage2_sub_lt (mode : ExtGateMode) (r : ℕ) {bit side gate : ℕ}
    (hbit : bit < 2 ^ r) (hside : side < 2) (hgate : gate < 16) :
    (bit * 2 + side) * 16 + gate < stagePow mode (2 ^ r) := by
  have h1 := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hbit hside) hgate
  rw [stagePow_two_pow]
  rw [← pow_succ, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add] at h1
  exact h1.trans_le (Nat.pow_le_pow_right two_pos (by omega))

private theorem stage3_sub_lt (mode : ExtGateMode) (r : ℕ) {step gloc : ℕ}
    (hstep : step < 2 ^ r) (hgloc : gloc < 2 ^ mode.qPad) :
    step * 2 ^ mode.qPad + gloc < stagePow mode (2 ^ r) := by
  have h1 := Nat.mul_comm (2 ^ mode.qPad) step ▸ Nat.mul_add_lt_mul_of_lt_of_lt hstep hgloc
  rw [← pow_add] at h1
  rw [stagePow_two_pow]
  exact h1.trans_le (Nat.pow_le_pow_right two_pos (by omega))

private theorem stage0_true_lt (mode : ExtGateMode) (r : ℕ) :
    2 ^ (2 * r + 1) + 1 < stagePow mode (2 ^ r) := by
  rw [stagePow_two_pow]
  have hle : 2 * 2 ^ (2 * r + 1) ≤ 2 ^ (3 * r + 7 + mode.qPad) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  have : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_two_pow
  omega

private theorem mapWirePow_lt_block_base (mode : ExtGateMode) {n r g v : ℕ}
    (hr : 3 ≤ r) (hv : v < n + g) :
    mapWirePow mode n r (2 ^ r) v < blockBase mode n r g := by
  dsimp only [mapWirePow, blockBase]
  split_ifs with hlt
  · omega
  · have hq4 := qPad_two_pow_ge_16 mode
    have hmul : (v - n) * (4 * stagePow mode (2 ^ r)) +
        (3 * stagePow mode (2 ^ r) + (wordWidth r * 2 ^ mode.qPad + 3)) <
        g * (4 * stagePow mode (2 ^ r)) :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show v - n < g by omega)
        (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show 3 < 4 by decide)
          (stage3_sub_lt mode r (wordWidth_lt_two_pow hr) (by omega : 3 < 2 ^ mode.qPad)))
    dsimp only [wordWidth] at hmul
    omega

/-! ### Part 3: Unified `powR`-parameterized 4-stage gate generator and compiled circuit -/

private def stage3Gate (mode : ExtGateMode) (base r powR kind step gloc : ℕ) : Op × List ℕ :=
  if step < wordWidth r then stage3BodyGate mode base r powR step gloc
  else if step = wordWidth r then stage3RowWGate mode base r powR kind gloc
  else (.const false, [])

/-- Closed-form De Morgan gate at local offset `loc < 4 * stagePow mode powR` inside block `g`,
parameterized by `powR = 2 ^ r`, source gate kind `kind`, and Stage-0 edge bit `edge`. -/
def blockGatePow (mode : ExtGateMode) (n r powR g kind : ℕ) (edge : Bool) (loc : ℕ) :
    Op × List ℕ :=
  let p2 := powR * powR
  let stPow := stagePow mode powR
  let base := n + g * (4 * stPow)
  let st := loc / stPow
  let sub := loc % stPow
  if st = 0 then
    if sub < 2 * p2 then
      let side := sub / p2
      let v := sub % p2 % powR
      let mv := mapWirePow mode n r powR v
      if edge then
        if side = 0 then (.and, [mv, mv]) else (.not, [mv])
      else (.const false, [])
    else if sub = 2 * p2 + 1 then (.const true, [])
    else (.const false, [])
  else if st = 1 then
    let gate := sub % 32
    let q0 := sub / 32
    let bit := q0 % powR
    let q1 := q0 / powR
    let side := q1 % 2
    let k := q1 / 2
    if k < p2 - 1 ∧ bit < wordWidth r ∧ gate < 30 then
      if gate < 15 then
        fullAdderGate (stage1Wire mode base powR k side bit 0)
          (csaNodeWire mode base powR side (2 * k) 0 bit)
          (csaNodeWire mode base powR side (2 * k) 1 bit)
          (csaNodeWire mode base powR side (2 * k + 1) 0 bit) gate
      else
        fullAdderGate (stage1Wire mode base powR k side bit 15)
          (stage1Wire mode base powR k side bit 9)
          (if bit = 0 then falseWire base powR
            else stage1Wire mode base powR k side (bit - 1) 14)
          (csaNodeWire mode base powR side (2 * k + 1) 1 bit) (gate - 15)
    else (.const false, [])
  else if st = 2 then
    let gate := sub % 16
    let q0 := sub / 16
    let side := q0 % 2
    let bit := q0 / 2
    if bit < wordWidth r ∧ gate < 15 then
      let rootK := p2 - 2
      fullAdderGate (stage2Wire mode base powR bit side 0)
        (stage1Wire mode base powR rootK side bit 24)
        (if bit = 0 then falseWire base powR
          else stage1Wire mode base powR rootK side (bit - 1) 29)
        (if bit = 0 then falseWire base powR
          else stage2Wire mode base powR (bit - 1) side 14) gate
    else (.const false, [])
  else if st = 3 then
    stage3Gate mode base r powR kind (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad)
  else (.const false, [])

/-- Edge predicate of a source circuit `C`: `true` iff gate `g < C.size` reads wire `v` at slot `j`.
-/
@[expose] def sourceHasEdge {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g j v : ℕ) : Bool :=
  if hg : g < C.size then
    let line := C.program.lines ⟨g, hg⟩
    if hj : j < line.op.arity then
      decide ((line.wires ⟨j, hj⟩).toNat = v)
    else false
  else false

/-- Gate-kind code of a source circuit `C` (`0..3` for `g < C.size`, `0` for padded blocks). -/
@[expose] def sourceKind {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) : ℕ :=
  if hg : g < C.size then
    (TC0GateKind.ofExtOp (C.program.lines ⟨g, hg⟩).op).toNat
  else 0

/-- Complete compiled gate list of length `totalGates mode r`. -/
@[expose] def compileGates (mode : ExtGateMode) (n r : ℕ)
    (C : Circuit Unbounded.extSignature n 1) : List (Op × List ℕ) :=
  let powR := 2 ^ r
  let p2 := powR * powR
  let stPow := stagePow mode powR
  let stride := 4 * stPow
  (List.range (totalGates mode r)).map fun idx =>
    let g := idx / stride
    let loc := idx % stride
    let idx0 := loc % stPow % p2
    blockGatePow mode n r powR g (sourceKind C g)
      (sourceHasEdge C g (idx0 / powR) (idx0 % powR)) loc

private theorem getElem?_compileGates (mode : ExtGateMode) {n r g loc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hloc : loc < 4 * stagePow mode (2 ^ r)) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) + loc]? =
      some (blockGatePow mode n r (2 ^ r) g (sourceKind C g)
        (sourceHasEdge C g (loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) / 2 ^ r)
          (loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) % 2 ^ r)) loc) := by
  have hlt : g * (4 * stagePow mode (2 ^ r)) + loc < totalGates mode r :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hg hloc
  simp only [compileGates, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Nat.mul_add_div_of_lt _ hloc, Nat.mul_add_mod_of_lt hloc]

/-! ### Part 4: Well-formedness of `compileGates` and `compiledCircuit` -/

private def GateWf (bound : ℕ) (g : Op × List ℕ) : Prop :=
  g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < bound

@[local simp] private theorem gateWf_const {bound : ℕ} {b : Bool} :
    GateWf bound (.const b, []) ↔ True :=
  iff_true_intro ⟨rfl, fun _ h => by cases h⟩

@[local simp] private theorem gateWf_not {bound a : ℕ} :
    GateWf bound (.not, [a]) ↔ a < bound :=
  ⟨fun h => h.2 a (List.mem_singleton.mpr rfl),
   fun ha => ⟨rfl, fun _ h => List.mem_singleton.mp h ▸ ha⟩⟩

private theorem gateWf_bin {op : Op} (hop : signature.Arity op = 2) {bound a b : ℕ} :
    GateWf bound (op, [a, b]) ↔ a < bound ∧ b < bound :=
  ⟨fun h => ⟨h.2 a (by simp), h.2 b (by simp)⟩,
   fun ⟨ha, hb⟩ => ⟨hop.symm, fun _ h => by
     simp only [List.mem_cons, List.not_mem_nil, or_false] at h
     rcases h with rfl | rfl <;> assumption⟩⟩

@[local simp] private theorem gateWf_and {bound a b : ℕ} :
    GateWf bound (.and, [a, b]) ↔ a < bound ∧ b < bound :=
  gateWf_bin rfl

@[local simp] private theorem gateWf_or {bound a b : ℕ} :
    GateWf bound (.or, [a, b]) ↔ a < bound ∧ b < bound :=
  gateWf_bin rfl

private theorem trueWire_lt_stage1 (mode : ExtGateMode) (base r : ℕ) :
    trueWire base (2 ^ r) < base + stagePow mode (2 ^ r) := by
  dsimp only [trueWire, falseWire]
  rw [two_mul_two_pow_sq]
  have := stage0_true_lt mode r
  omega

private theorem stage2Wire_lt_stage3 (mode : ExtGateMode) {base r b s g' step gloc : ℕ}
    (hb : b < 2 ^ r) (hs : s < 2) (hg' : g' < 16) :
    stage2Wire mode base (2 ^ r) b s g' < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage2Wire, stage3Wire]
  have := stage2_sub_lt mode r hb hs hg'
  omega

private theorem stage3Wire_lt_of_step_lt (mode : ExtGateMode) {base r s1 g1 step gloc : ℕ}
    (hs1 : s1 < step) (hg1 : g1 < 2 ^ mode.qPad) :
    stage3Wire mode base (2 ^ r) s1 g1 < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage3Wire]
  have := Nat.mul_comm (2 ^ mode.qPad) s1 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hs1 hg1
  omega

private theorem csaNodeWire_lt (mode : ExtGateMode) {base r side nodeIdx word bit k : ℕ}
    (hr : 3 ≤ r) (hside : side < 2) (hbit : bit < wordWidth r)
    (hnode : nodeIdx < 2 ^ (2 * r) + k) :
    csaNodeWire mode base (2 ^ r) side nodeIdx word bit <
      stage1Wire mode base (2 ^ r) k side bit 0 := by
  have hbit_r : bit < 2 ^ r := lt_trans hbit (wordWidth_lt_two_pow hr)
  have htW := trueWire_lt_stage1 mode base r
  dsimp only [trueWire] at htW
  by_cases hlt : nodeIdx < 2 ^ (2 * r)
  · rw [csaNodeWire_leaf mode hlt]
    split_ifs
    · have h1 : side * 2 ^ (2 * r) + nodeIdx < 2 ^ (2 * r + 1) := by
        rw [pow_succ']
        exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hside hlt
      dsimp only [leafWire, stage1Wire]
      rw [two_pow_mul_self]
      have := stage0_true_lt mode r
      omega
    · dsimp only [stage1Wire]
      omega
  · have hm : ((nodeIdx - 2 ^ (2 * r)) * 2 + side) * 2 ^ r + bit < (k * 2 + side) * 2 ^ r :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (by omega) hbit_r
    dsimp only [csaNodeWire]
    rw [two_pow_mul_self, ite_eq_right hlt]
    split_ifs <;>
      · dsimp only [stage1Wire]
        omega

private theorem stage3Wire_lt_of_gloc_lt {mode : ExtGateMode} {base powR step g1 g2 : ℕ}
    (h : g1 < g2) : stage3Wire mode base powR step g1 < stage3Wire mode base powR step g2 := by
  dsimp only [stage3Wire]
  omega

private theorem stage3BodyGate_wf (mode : ExtGateMode) (base r step gloc : ℕ)
    (hr : 3 ≤ r) (hstep : step < wordWidth r) :
    GateWf (stage3Wire mode base (2 ^ r) step gloc)
      (stage3BodyGate mode base r (2 ^ r) step gloc) := by
  have hW_lt := wordWidth_lt_two_pow hr
  have hq4 := qPad_two_pow_ge_16 mode
  have ht3 : trueWire base (2 ^ r) < stage3Wire mode base (2 ^ r) step gloc :=
    lt_of_lt_of_le (trueWire_lt_stage1 mode base r) (by dsimp only [stage3Wire]; omega)
  have hf3 : falseWire base (2 ^ r) < stage3Wire mode base (2 ^ r) step gloc :=
    lt_trans (Nat.lt_succ_self _) ht3
  have h2s0 := stage2Wire_lt_stage3 mode (base := base) (step := step) (gloc := gloc)
    (by omega : step < 2 ^ r) (by decide : 0 < 2) (by decide : 9 < 16)
  have h2s1 := stage2Wire_lt_stage3 mode (base := base) (step := step) (gloc := gloc)
    (by omega : step < 2 ^ r) (by decide : 1 < 2) (by decide : 9 < 16)
  have hprev {s1 g1 : ℕ} (hs1 : s1 < step) (hg1 : g1 < 2 ^ mode.qPad) :=
    stage3Wire_lt_of_step_lt mode (base := base) (r := r) (gloc := gloc) hs1 hg1
  dsimp only [stage3BodyGate]
  rcases lt_or_ge gloc 7 with hlt7 | hge7
  · interval_cases gloc <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, gateWf_not, gateWf_and, gateWf_or,
        h2s0, h2s1, true_and] <;>
      try first
        | exact stage3Wire_lt_of_gloc_lt (by omega)
        | exact ⟨stage3Wire_lt_of_gloc_lt (by omega), stage3Wire_lt_of_gloc_lt (by omega)⟩
    all_goals
      try refine ⟨stage3Wire_lt_of_gloc_lt (by omega), ?_⟩
      split_ifs <;> first | exact hf3 | exact ht3 | exact hprev (by omega) (by omega)
  · simp only [show gloc ≠ 0 by omega, show gloc ≠ 1 by omega, show gloc ≠ 2 by omega,
      show gloc ≠ 3 by omega, show gloc ≠ 4 by omega, show gloc ≠ 5 by omega,
      show gloc ≠ 6 by omega, ↓reduceIte]
    match mode with
    | .maj | .mod 0 | .mod 1 => exact gateWf_const.mpr trivial
    | .mod (q' + 2) =>
      have h2b := stage2Wire_lt_stage3 (.mod (q' + 2)) (base := base) (step := step)
        (gloc := gloc) (by omega : wordWidth r - 1 - step < 2 ^ r) (by decide : 0 < 2)
        (by decide : 9 < 16)
      dsimp only
      split_ifs
      · exact gateWf_not.mpr h2b
      · dsimp only [modSubGate]
        set su := (gloc - 8) / 4
        have hsu : su / (q' + 2) * (q' + 2) + su % (q' + 2) = su := Nat.div_add_mod' su (q' + 2)
        have hprev_lt : modPrevWire (.mod (q' + 2)) base (2 ^ r) (q' + 2) step (su % (q' + 2)) <
            stage3Wire (.mod (q' + 2)) base (2 ^ r) step gloc := by
          dsimp only [modPrevWire]
          split_ifs
          · exact ht3
          · exact hf3
          · have hq2 := Nat.mul_comm (q' + 2) (su % (q' + 2)) ▸
              Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mod_lt su (by omega : 0 < q' + 2))
                (show q' + 1 < q' + 2 by omega)
            have hb := mod_gloc_bound (q' + 2)
            rw [Nat.mul_assoc 4] at hb
            exact hprev (by omega) (by omega)
        split_ifs <;>
          simp only [gateWf_const, gateWf_and, gateWf_or, hprev_lt, hf3, h2b, stage3Wire_add,
            true_and] <;>
          first
            | exact stage3Wire_lt_of_gloc_lt (by omega)
            | exact ⟨stage3Wire_lt_of_gloc_lt (by omega), stage3Wire_lt_of_gloc_lt (by omega)⟩
      · exact gateWf_const.mpr trivial

private theorem stage3RowWGate_wf (mode : ExtGateMode) (base r kind gloc : ℕ) :
    GateWf (stage3Wire mode base (2 ^ r) (wordWidth r) gloc)
      (stage3RowWGate mode base r (2 ^ r) kind gloc) := by
  have hq4 := qPad_two_pow_ge_16 mode
  have hstep {g1 : ℕ} (hg1 : g1 < 2 ^ mode.qPad) :=
    stage3Wire_lt_of_step_lt mode (base := base) (r := r) (s1 := wordWidth r - 1)
      (step := wordWidth r) (gloc := gloc) (by dsimp only [wordWidth]; omega) hg1
  dsimp only [stage3RowWGate]
  rcases lt_or_ge gloc 4 with hlt4 | hge4
  · interval_cases gloc
    · exact gateWf_not.mpr (hstep (by omega))
    · exact gateWf_not.mpr (hstep (by omega))
    · match mode with
      | .maj | .mod 0 => exact gateWf_or.mpr ⟨hstep (by decide), hstep (by decide)⟩
      | .mod 1 => exact gateWf_const.mpr trivial
      | .mod (q' + 2) =>
        have hb := mod_gloc_bound (q' + 2)
        have h4q : 4 * (q' + 2) ≤ 4 * (q' + 2) * (q' + 2) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 4 (Nat.le_mul_self _)
        exact gateWf_not.mpr (hstep (by omega))
    · simp only [Nat.reduceEqDiff, ↓reduceIte, gateWf_and, and_self]
      split_ifs <;> first | exact stage3Wire_lt_of_gloc_lt (by omega) | exact hstep (by omega)
  · simp only [show gloc ≠ 0 by omega, show gloc ≠ 1 by omega, show gloc ≠ 2 by omega,
      show gloc ≠ 3 by omega, ↓reduceIte, gateWf_const]

private theorem stage1Wire_lt_of_gloc_lt {mode : ExtGateMode} {base powR k side b g1 g2 : ℕ}
    (h : g1 < g2) :
    stage1Wire mode base powR k side b g1 < stage1Wire mode base powR k side b g2 := by
  dsimp only [stage1Wire]
  omega

private theorem stage1Wire_lt_stage2Wire (mode : ExtGateMode) {base r b' g' b s g2 : ℕ}
    (hs : s < 2) (hb' : b' < 2 ^ r) (hg' : g' < 32) :
    stage1Wire mode base (2 ^ r) (2 ^ (2 * r) - 2) s b' g' <
      stage2Wire mode base (2 ^ r) b s g2 := by
  have := stage1_sub_lt mode r (Nat.sub_lt (Nat.two_pow_pos (2 * r)) (by decide : 0 < 2)) hs hb' hg'
  dsimp only [stage1Wire, stage2Wire]
  omega

private theorem div_mod_stage1 (s p : ℕ) :
    ((s / 32 / p / 2 * 2 + s / 32 / p % 2) * p + s / 32 % p) * 32 + s % 32 = s := by
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

private theorem div_mod_stage2 (s : ℕ) : (s / 16 / 2 * 2 + s / 16 % 2) * 16 + s % 16 = s := by
  rw [Nat.div_add_mod', Nat.div_add_mod']

private theorem blockGatePow_wf (mode : ExtGateMode) {n r g kind loc : ℕ} {edge : Bool}
    (hr : 3 ≤ r)
    (hEdge : edge = true → loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) % 2 ^ r < n + g) :
    GateWf (blockBase mode n r g + loc) (blockGatePow mode n r (2 ^ r) g kind edge loc) := by
  dsimp only [blockGatePow, blockBase]
  set base := n + g * (4 * stagePow mode (2 ^ r))
  set sub := loc % stagePow mode (2 ^ r)
  have hW_lt := wordWidth_lt_two_pow hr
  have hf1 := lt_trans (Nat.lt_succ_self (falseWire base (2 ^ r))) (trueWire_lt_stage1 mode base r)
  have hloc_eq := (Nat.div_add_mod' loc (stagePow mode (2 ^ r))).symm
  generalize loc / stagePow mode (2 ^ r) = st at hloc_eq ⊢
  match st with
  | 0 =>
    simp only [↓reduceIte]
    split_ifs with _ hedge _ <;> simp only [gateWf_const, gateWf_and, gateWf_not, and_self] <;>
      exact (mapWirePow_lt_block_base mode hr (hEdge hedge)).trans_le (Nat.le_add_right _ loc)
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte, two_pow_mul_self]
    have h1 := div_mod_stage1 sub (2 ^ r)
    have hs : sub / 32 / 2 ^ r % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize sub / 32 / 2 ^ r / 2 = k, sub / 32 / 2 ^ r % 2 = s, sub / 32 % 2 ^ r = b,
      sub % 32 = g0 at h1 hs ⊢
    by_cases hcond : k < 2 ^ (2 * r) - 1 ∧ b < wordWidth r ∧ g0 < 30
    · have hloc1 {c : ℕ} (hc : c ≤ g0) :
          base + loc = stage1Wire mode base (2 ^ r) k s b c + (g0 - c) := by
        dsimp only [stage1Wire, base] at hloc_eq ⊢; omega
      have hcsa (node word : ℕ) :=
        csaNodeWire_lt mode hr (base := base) (nodeIdx := node) (word := word) (k := k) hs hcond.2.1
      by_cases hfa : g0 < 15
      · rw [ite_eq_left hcond, ite_eq_left hfa, hloc1 (Nat.zero_le _), Nat.sub_zero]
        exact fullAdderGate_wf (hcsa (2 * k) 0 (by omega)) (hcsa (2 * k) 1 (by omega))
          (hcsa (2 * k + 1) 0 (by omega))
      · rw [ite_eq_left hcond, ite_eq_right hfa, hloc1 (by omega : 15 ≤ g0)]
        refine fullAdderGate_wf (stage1Wire_lt_of_gloc_lt (by decide))
          (by split_ifs <;> (dsimp only [stage1Wire]; omega))
          ((hcsa (2 * k + 1) 1 (by omega)).trans (stage1Wire_lt_of_gloc_lt (by decide)))
    · simp only [ite_eq_right hcond, gateWf_const]
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, two_pow_mul_self]
    have h2 := div_mod_stage2 sub
    have hs : sub / 16 % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize sub / 16 / 2 = b, sub / 16 % 2 = s, sub % 16 = g0 at h2 hs ⊢
    by_cases hcond : b < wordWidth r ∧ g0 < 15
    · rw [ite_eq_left hcond, show base + loc = stage2Wire mode base (2 ^ r) b s 0 + g0 by
        dsimp only [stage2Wire, base] at hloc_eq ⊢; omega]
      refine fullAdderGate_wf (stage1Wire_lt_stage2Wire mode hs (by omega) (by decide))
        (by split_ifs <;> first
          | (dsimp only [stage2Wire]; omega)
          | exact stage1Wire_lt_stage2Wire mode hs (by omega) (by decide))
        (by split_ifs <;> (dsimp only [stage2Wire]; omega))
    · simp only [ite_eq_right hcond, gateWf_const]
  | 3 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, stage3Gate]
    have hdiv := Nat.div_add_mod' sub (2 ^ mode.qPad)
    rw [show base + loc = stage3Wire mode base (2 ^ r) (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad)
      from by dsimp only [stage3Wire]; omega]
    split_ifs with hlt heq
    · exact stage3BodyGate_wf mode base r _ _ hr hlt
    · exact heq ▸ stage3RowWGate_wf mode base r kind _
    · exact gateWf_const.mpr trivial
  | st' + 4 =>
    simp only [↓reduceIte, show st' + 4 ≠ 0 by omega, show st' + 4 ≠ 1 by omega,
      show st' + 4 ≠ 2 by omega, show st' + 4 ≠ 3 by omega, gateWf_const]

/-- `compileGates` forms a valid De Morgan program code from offset `0` on `n` inputs. -/
theorem Internal.isCodeFrom_compileGates (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) :
    Program.IsCodeFrom signature n 0 (compileGates mode n r C) := by
  refine Program.isCodeFrom_of_getElem fun idx hidx => ?_
  simp only [compileGates, List.length_map, List.length_range] at hidx
  set S := 4 * stagePow mode (2 ^ r)
  have hS : 0 < S := by
    rw [show S = 4 * 2 ^ (3 * r + 7 + mode.qPad) by rw [← stagePow_two_pow]]
    positivity
  have hget := getElem?_compileGates mode C
    ((Nat.div_lt_iff_lt_mul hS).mpr hidx) (Nat.mod_lt idx hS)
  have hidx_eq : idx = idx / S * S + idx % S := (Nat.div_add_mod' idx S).symm
  rw [← hidx_eq,
    List.getElem?_eq_getElem
      (by simp only [compileGates, List.length_map, List.length_range]; exact hidx),
    Option.some.injEq] at hget
  rw [hget, show n + 0 + idx = blockBase mode n r (idx / S) + idx % S by
    dsimp only [blockBase, S] at hidx_eq ⊢
    omega]
  refine blockGatePow_wf mode hr fun hv => ?_
  dsimp only [sourceHasEdge] at hv
  split_ifs at hv with hcg hja
  rw [decide_eq_true_eq] at hv
  rw [← hv]
  cases hw : (C.program.lines ⟨idx / S, hcg⟩).wires ⟨_, hja⟩ with
  | input i =>
    rw [Wire.toNat_input]
    exact lt_of_lt_of_le i.isLt (Nat.le_add_right n _)
  | gate g' =>
    rw [Wire.toNat_gate]
    exact Nat.add_lt_add_left
      (Program.lt_of_lines_wires_eq_gate C.program ⟨idx / S, hcg⟩ ⟨_, hja⟩ g' hw) n

private theorem isSome_ofCode_compiled (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (Circuit.ofCode n 1 (compileGates mode n r C,
      [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat]) :
        Option (Circuit signature n 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_compileGates mode C hr, rfl, fun i hi => ?_⟩
  simp only [List.mem_singleton] at hi
  subst hi
  simp only [compileGates, List.length_map, List.length_range]
  exact mapWirePow_lt_block_base mode hr
    ((C.outputs 0).toNat_lt.trans_le (Nat.add_le_add_left hC_sz n))

/-- The compiled power-of-2-aligned fan-in-2 De Morgan circuit for `C`. -/
def compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (compileGates mode n r C,
    [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat])).get
    (isSome_ofCode_compiled mode C hr hC_sz)

/-- Exact raw code `(compileGates, [mapWirePow ...])` of `compiledCircuit`. -/
theorem code_compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (compiledCircuit mode C hr hC_sz).code =
      (compileGates mode n r C, [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-! ### Part 5: Shared stage-getter and generic evaluation lemmas for `Eval` and `Depth` -/

namespace Internal

variable {n r g : ℕ}

/-- Single-gate lookup evaluation for `compileGates` under any interpretation `I`. -/
theorem getD_evalCode_compiled {U : Type*} (I : Interpretation signature U) (d : U)
    {mode : ExtGateMode} {w : ℕ} {gate : Op × List ℕ}
    {C : Circuit Unbounded.extSignature n 1} {init : List U}
    (hr : 3 ≤ r) (hinit : init.length = n) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some gate) :
    (evalCode I d init (compileGates mode n r C)).getD w d =
      I gate.1 fun a => gate.2[a.val]?.elim d
        ((evalCode I d init (compileGates mode n r C)).getD · d) := by
  have hwf : Program.IsCodeFrom signature init.length 0 (compileGates mode n r C) := by
    rw [hinit]
    exact isCodeFrom_compileGates mode C hr
  simpa only [hinit, Nat.add_sub_of_le hw] using getD_evalCode I d init hwf hget

private theorem getElem?_compileGates_of_eq (mode : ExtGateMode) {st sub w : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hst : st < 4) (hsub : sub < stagePow mode (2 ^ r))
    (hw : w = blockBase mode n r g + (st * stagePow mode (2 ^ r) + sub)) :
    (compileGates mode n r C)[w - n]? =
      some (blockGatePow mode n r (2 ^ r) g (sourceKind C g)
        (sourceHasEdge C g (sub % (2 ^ r * 2 ^ r) / 2 ^ r) (sub % (2 ^ r * 2 ^ r) % 2 ^ r))
        (st * stagePow mode (2 ^ r) + sub)) := by
  rw [hw]
  have h := getElem?_compileGates mode C hg
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hst hsub)
  simpa only [blockBase, Nat.add_assoc, Nat.add_sub_cancel_left,
    Nat.mul_add_mod_of_lt hsub] using h

/-- Lookup of the Stage-0 `false` constant wire in `compileGates`. -/
theorem getElem?_compiled_falseWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r) :
    (compileGates mode n r C)[falseWire (blockBase mode n r g) (2 ^ r) - n]? =
      some (.const false, []) := by
  have hlt0 : 2 ^ (2 * r + 1) < stagePow mode (2 ^ r) :=
    lt_trans (Nat.lt_succ_self _) (stage0_true_lt mode r)
  have hsq := two_mul_two_pow_sq r
  rw [getElem?_compileGates_of_eq mode C hg (st := 0) (by decide) hlt0
    (by dsimp only [falseWire]; omega), blockGatePow]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt0, hsq,
    ↓reduceIte, lt_self_iff_false, show 2 ^ (2 * r + 1) ≠ 2 ^ (2 * r + 1) + 1 by omega]

/-- Lookup of the Stage-0 `true` constant wire in `compileGates`. -/
theorem getElem?_compiled_trueWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r) :
    (compileGates mode n r C)[trueWire (blockBase mode n r g) (2 ^ r) - n]? =
      some (.const true, []) := by
  have hlt := stage0_true_lt mode r
  have hsq := two_mul_two_pow_sq r
  rw [getElem?_compileGates_of_eq mode C hg (st := 0) (by decide) hlt
    (by dsimp only [trueWire, falseWire]; omega), blockGatePow]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, hsq,
    ↓reduceIte, show ¬ 2 ^ (2 * r + 1) + 1 < 2 ^ (2 * r + 1) by omega]

/-- Lookup of a Stage-0 leaf wire in `compileGates`. -/
theorem getElem?_compiled_stage0_leaf (mode : ExtGateMode) {side j v : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
    (compileGates mode n r C)[leafWire (blockBase mode n r g) (2 ^ r) side (j * 2 ^ r + v) - n]? =
      some (if sourceHasEdge C g j v then
          if side = 0 then (.and, [mapWirePow mode n r (2 ^ r) v, mapWirePow mode n r (2 ^ r) v])
          else (.not, [mapWirePow mode n r (2 ^ r) v])
        else (.const false, [])) := by
  have hidx : j * 2 ^ r + v < 2 ^ (2 * r) := by
    simpa [two_pow_mul_self, Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hj hv
  have hsub : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ (2 * r + 1) := by
    rw [pow_succ']
    exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hside hidx
  have hsh : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < stagePow mode (2 ^ r) :=
    lt_trans hsub (lt_trans (Nat.lt_succ_self _) (stage0_true_lt mode r))
  have hsq := two_pow_mul_self r
  rw [getElem?_compileGates_of_eq mode C hg (st := 0) (by decide) hsh (by
    dsimp only [leafWire]
    rw [hsq]
    omega), blockGatePow]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hsh, Nat.mod_eq_of_lt hsh, hsq,
    ← pow_succ', hsub, ↓reduceIte, Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

private theorem getElem?_compiled_stage1_raw (mode : ExtGateMode) {k side j gate : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) (hgate : gate < 30) :
    (compileGates mode n r C)[blkS1 mode n r g k side j gate - n]? =
      some (if gate < 15 then
          fullAdderGate (blkS1 mode n r g k side j 0)
            (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k) 0 j)
            (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k) 1 j)
            (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k + 1) 0 j) gate
        else
          fullAdderGate (blkS1 mode n r g k side j 15) (blkS1 mode n r g k side j 9)
            (if j = 0 then falseWire (blockBase mode n r g) (2 ^ r)
              else blkS1 mode n r g k side (j - 1) 14)
            (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k + 1) 1 j)
            (gate - 15)) := by
  have hj_r : j < 2 ^ r := lt_trans hj (wordWidth_lt_two_pow hr)
  have hsub := stage1_sub_lt mode r (k := k) (side := side) (bit := j) (gate := gate)
    (by omega) hside hj_r (by omega)
  rw [getElem?_compileGates_of_eq mode C hg (st := 1) (by decide) hsub
    (by dsimp only [stage1Wire]; omega), blockGatePow]
  simp only [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_mod_of_lt (by omega : gate < 32), Nat.mul_add_div_of_lt _ (by omega : gate < 32),
    Nat.mul_add_mod_of_lt hj_r, Nat.mul_add_div_of_lt _ hj_r,
    Nat.mul_add_mod_of_lt hside, Nat.mul_add_div_of_lt _ hside, two_pow_mul_self,
    Nat.one_ne_zero, ↓reduceIte, hk, hj, hgate, and_self]

/-- Lookup of the first Stage-1 15-gate full adder at `(k, side, j)`. -/
theorem getElem?_compiled_stage1_fa0 (mode : ExtGateMode) {k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    ∀ off < 15, (compileGates mode n r C)[blkS1 mode n r g k side j 0 - n + off]? =
      some (fullAdderGate (blkS1 mode n r g k side j 0)
        (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k) 0 j)
        (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k) 1 j)
        (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k + 1) 0 j) off) := by
  intro off hoff
  have h := getElem?_compiled_stage1_raw mode C hr hg hk hside hj (by omega : off < 30)
  rw [ite_eq_left hoff] at h
  rwa [← Nat.sub_add_comm (stage1Wire_ge ..), stage1Wire_add, Nat.zero_add]

/-- Lookup of the second Stage-1 15-gate full adder at `(k, side, j)`. -/
theorem getElem?_compiled_stage1_fa1 (mode : ExtGateMode) {k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    ∀ off < 15, (compileGates mode n r C)[blkS1 mode n r g k side j 15 - n + off]? =
      some (fullAdderGate (blkS1 mode n r g k side j 15) (blkS1 mode n r g k side j 9)
        (if j = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS1 mode n r g k side (j - 1) 14)
        (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (2 * k + 1) 1 j) off) := by
  intro off hoff
  have h := getElem?_compiled_stage1_raw mode C hr hg hk hside hj (by omega : 15 + off < 30)
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
  rwa [← Nat.sub_add_comm (stage1Wire_ge ..), stage1Wire_add]

/-- Lookup of the Stage-2 ripple-carry 15-gate full adder at `(side, k)`. -/
theorem getElem?_compiled_stage2_fa (mode : ExtGateMode) {side k : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hside : side < 2) (hk : k < wordWidth r) :
    ∀ off < 15, (compileGates mode n r C)[blkS2 mode n r g k side 0 - n + off]? =
      some (fullAdderGate (blkS2 mode n r g k side 0)
        (blkS1 mode n r g (2 ^ (2 * r) - 2) side k 24)
        (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS1 mode n r g (2 ^ (2 * r) - 2) side (k - 1) 29)
        (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS2 mode n r g (k - 1) side 14) off) := by
  intro off hoff
  have hk_r : k < 2 ^ r := lt_trans hk (wordWidth_lt_two_pow hr)
  have hsub := stage2_sub_lt mode r (bit := k) (side := side) (gate := off) hk_r hside (by omega)
  have h := getElem?_compileGates_of_eq mode C hg (st := 2) (by decide) hsub
    (w := blkS2 mode n r g k side off) (by dsimp only [stage2Wire]; omega)
  rw [← Nat.sub_add_comm (stage2Wire_ge ..), stage2Wire_add, Nat.zero_add, h, blockGatePow]
  simp only [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_mod_of_lt (by omega : off < 16), Nat.mul_add_div_of_lt _ (by omega : off < 16),
    Nat.mul_add_mod_of_lt hside, Nat.mul_add_div_of_lt _ hside, two_pow_mul_self,
    Nat.reduceEqDiff, ↓reduceIte, hk, hoff, and_self]

private theorem getElem?_compiled_stage3 (mode : ExtGateMode) {step gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[blkS3 mode n r g step gloc - n]? =
      some (stage3Gate mode (blockBase mode n r g) r (2 ^ r) (sourceKind C g) step gloc) := by
  have hsub := stage3_sub_lt mode r hs hg3
  rw [getElem?_compileGates_of_eq mode C hg (st := 3) (by decide) hsub
    (by dsimp only [stage3Wire]; omega), blockGatePow]
  simp only [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_div_of_lt _ hg3, Nat.mul_add_mod_of_lt hg3, Nat.reduceEqDiff, ↓reduceIte]

/-- Lookup of a Stage-3 body gate (`step < wordWidth r`) in `compileGates`. -/
theorem getElem?_compiled_stage3_body (mode : ExtGateMode) {step gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hstep : step < wordWidth r) (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[blkS3 mode n r g step gloc - n]? =
      some (stage3BodyGate mode (blockBase mode n r g) r (2 ^ r) step gloc) := by
  have h := getElem?_compiled_stage3 mode C hg (hstep.trans (wordWidth_lt_two_pow hr)) hg3
  dsimp only [stage3Gate] at h
  rwa [ite_eq_left hstep] at h

/-- Lookup of a Stage-3 final-row gate (`step = wordWidth r`) in `compileGates`. -/
theorem getElem?_compiled_stage3_rowW (mode : ExtGateMode) {gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[blkS3 mode n r g (wordWidth r) gloc - n]? =
      some (stage3RowWGate mode (blockBase mode n r g) r (2 ^ r) (sourceKind C g) gloc) := by
  have h := getElem?_compiled_stage3 mode C hg (wordWidth_lt_two_pow hr) hg3
  dsimp only [stage3Gate] at h
  rwa [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h

/-- Lookup of the `c`-th gate (`c < 4`) of a Stage-3 `MOD_{q'+2}` DFA cell `(t, s, u)`. -/
theorem getElem?_compiled_stage3_mod_sub {q' t s u : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hg : g < 2 ^ r) (ht : t < wordWidth r) (hs : s < q' + 2) (hu : u < q' + 2)
    (c : ℕ) (hc : c < 4) :
    (compileGates (.mod (q' + 2)) n r C)[modCell q' n r g t s u c - n]? =
      some (modSubGate q' (blockBase (.mod (q' + 2)) n r g) (2 ^ r) r t s u c) := by
  set su := s * (q' + 2) + u
  have hqb := mod_gloc_bound (q' + 2)
  have hsu_lt : su < (q' + 2) * (q' + 2) := by
    simpa only [su, Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hs hu
  have hgl_lt : 8 + 4 * su + c < 8 + 4 * (q' + 2) * (q' + 2) := by
    rw [Nat.mul_assoc 4]
    omega
  rw [getElem?_compiled_stage3_body (.mod (q' + 2)) C hr hg ht (by omega)]
  congr 1
  dsimp only [stage3BodyGate]
  split_ifs
  all_goals try omega
  rw [show 8 + 4 * su + c - 8 = su * 4 + c by omega,
    Nat.mul_add_div_of_lt su hc, Nat.mul_add_mod_of_lt hc,
    Nat.mul_add_div_of_lt s hu, Nat.mul_add_mod_of_lt hu]

end Internal

/-! ### Part 6: Linear-workspace certificate for `blockGatePow` -/

section GateInSpace

attribute [local fun_prop] budget_decideAnd
  Boolean.unaryGate_inSpace Boolean.binaryGate_inSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

local macro "InNat" f:term : term => `(ComputableInSpaceWithOutput $f encIn encNat Bs)
local macro "InGate" f:term : term => `(ComputableInSpaceWithOutput $f encIn encGate Bs)

@[local fun_prop]
private theorem fullAdderGate_inSpace {baseA a b c off : α → ℕ}
    (hbaseA : InNat baseA) (ha : InNat a) (hb : InNat b) (hc : InNat c) (hoff : InNat off) :
    InGate (fun x => fullAdderGate (baseA x) (a x) (b x) (c x) (off x)) := by
  unfold fullAdderGate
  refine budget_iteProp ?_ ?_ ?_ <;> space

@[local fun_prop]
private theorem csaNodeWire_inSpace (mode : ExtGateMode) {base powR side nodeIdx word bit : α → ℕ}
    (hb : InNat base) (hp : InNat powR) (hsi : InNat side) (hni : InNat nodeIdx) (hwo : InNat word)
    (hbi : InNat bit) :
    InNat (fun x => csaNodeWire mode (base x) (powR x) (side x) (nodeIdx x) (word x) (bit x)) := by
  space [csaNodeWire, stage1Wire, stagePow, leafWire, falseWire]

@[local fun_prop]
private theorem modSubGate_inSpace (q' : ℕ) {base powR r t s u c : α → ℕ}
    (hb : InNat base) (hp : InNat powR) (hr : InNat r) (ht : InNat t) (hs : InNat s)
    (hu : InNat u) (hc : InNat c) :
    InGate (fun x => modSubGate q' (base x) (powR x) (r x) (t x) (s x) (u x) (c x)) := by
  space [modSubGate, modPrevWire, stage2Wire, stage3Wire, stagePow, trueWire, falseWire]

@[local fun_prop]
private theorem stage3BodyGate_inSpace (mode : ExtGateMode) {base r powR step gloc : α → ℕ}
    (hb : InNat base) (hr : InNat r) (hp : InNat powR) (hsp : InNat step) (hgl : InNat gloc) :
    InGate (fun x => stage3BodyGate mode (base x) (r x) (powR x) (step x) (gloc x)) := by
  rcases mode with _ | (_ | _ | _) <;>
    space [stage3BodyGate, stage2Wire, stage3Wire, stagePow, trueWire, falseWire]

@[local fun_prop]
private theorem stage3RowWGate_inSpace (mode : ExtGateMode) {base r powR kind gloc : α → ℕ}
    (hb : InNat base) (hr : InNat r) (hp : InNat powR) (hk : InNat kind) (hgl : InNat gloc) :
    InGate (fun x => stage3RowWGate mode (base x) (r x) (powR x) (kind x) (gloc x)) := by
  rcases mode with _ | (_ | _ | _) <;> space [stage3RowWGate, stage3Wire, stagePow]

/-- **Linear-workspace certificate for `blockGatePow`**: given inputs computable within workspace
budget `Bs`, `blockGatePow` is computable within budget `Bs`. -/
theorem blockGatePow_inSpace (mode : ExtGateMode) {n r powR g kind loc : α → ℕ} {edge : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hpowR : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs)
    (hkind : ComputableInSpaceWithOutput kind encIn encNat Bs)
    (hedge : ComputableInSpaceWithOutput edge encIn encBool Bs)
    (hloc : ComputableInSpaceWithOutput loc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => blockGatePow mode (n x) (r x) (powR x) (g x) (kind x) (edge x) (loc x))
      encIn encGate Bs := by
  space [blockGatePow, stage3Gate, stage1Wire, stage2Wire, mapWirePow, stagePow, falseWire]

end GateInSpace

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
