/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space

/-!
# Shared 22-layer `TC⁰` builder for `MAX` and `BoundedMaxInstance`

Constructs the 22-layer `TC⁰` circuit family `maxTC` (`LayeredTCSpec 22`) for shape,
unique-maximum indicator parameters, and bounded-entry parameter queries.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 5: Shared 22-layer `TC⁰` builder for `MAX` and `BoundedMaxInstance` -/

/-- Packed 5-tuple `(N, a, b, c, d)` passed to `GateLayer` space-bounded workers. -/
abbrev U5 := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)

/-- Product binary encoding for `U5`. -/
abbrev encU5 : U5 ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd (encProd encNat encNat) encNat)

/-- Pack four layer coordinates `(a, b, c, d)` in radix `N + 4`. -/
@[expose] def pack4 (N a b c d : ℕ) : ℕ :=
  a + (N + 4) * (b + (N + 4) * (c + (N + 4) * d))

/-- Layer stride `(N + 4) ^ 4`. -/
@[expose] def stride4 (N : ℕ) : ℕ := (N + 4) ^ 4

/-- Positivity of `stride4 N`. -/
theorem stride4_pos (N : ℕ) : 0 < stride4 N := by
  dsimp [stride4]
  positivity

/-- Global wire number for layer `l` and coordinates `(a, b, c, d)`. -/
@[expose] def wire4 (N l a b c d : ℕ) : ℕ :=
  N + l * stride4 N + pack4 N a b c d

/-- Wire index of the constant `true` gate in layer `0`. -/
@[expose] def constTrueW (N : ℕ) : ℕ := wire4 N 0 0 0 0 0

/-- Wire index of the constant `false` gate in layer `0`. -/
@[expose] def constFalseW (N : ℕ) : ℕ := wire4 N 0 1 0 0 0

/-- Wire index of the negated input bit `x_i` in layer `0`. -/
@[expose] def negInputW (N i : ℕ) : ℕ := wire4 N 0 2 i 0 0

/-- Bit index pattern used by delimited rational constants `2` and `3`. -/
@[expose] def delimit2BitNat (r : ℕ) : ℕ :=
  if r = 3 then 0 else if r = 7 then 0 else if r = 13 then 0 else if r = 16 then 0 else 1

/-- `pack4 N a b c d < stride4 N` when all four coordinates are `< N + 4`. -/
theorem pack4_lt_stride4 {N a b c d : ℕ} (ha : a < N + 4) (hb : b < N + 4)
    (hc : c < N + 4) (hd : d < N + 4) : pack4 N a b c d < stride4 N := by
  have step {M x y k : ℕ} (hx : x < M) (hy : y < k) : x + M * y < M * k := by
    have hmul : M * (y + 1) ≤ M * k := Nat.mul_le_mul_left M hy
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  dsimp only [pack4, stride4]
  simpa [pow_succ, Nat.mul_assoc] using step ha (step hb (step hc hd))

private theorem mod_div_radix {M a b : ℕ} (ha : a < M) :
    (a + M * b) % M = a ∧ (a + M * b) / M = b :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]⟩

/-- Coordinate recovery from `pack4 N a b c d`. -/
theorem unpack4_pack4 {N a b c d : ℕ} (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) :
    let idx := pack4 N a b c d
    idx % (N + 4) = a ∧ (idx / (N + 4)) % (N + 4) = b ∧
    (idx / ((N + 4) * (N + 4))) % (N + 4) = c ∧
    idx / ((N + 4) * (N + 4) * (N + 4)) = d := by
  obtain ⟨hm1, hd1⟩ := mod_div_radix (b := b + (N + 4) * (c + (N + 4) * d)) ha
  obtain ⟨hm2, hd2⟩ := mod_div_radix (b := c + (N + 4) * d) hb
  obtain ⟨hm3, hd3⟩ := mod_div_radix (b := d) hc
  have hdiv2 : pack4 N a b c d / ((N + 4) * (N + 4)) = c + (N + 4) * d := by
    rw [pack4, ← Nat.div_div_eq_div_mul, hd1, hd2]
  have hdiv3 : pack4 N a b c d / ((N + 4) * (N + 4) * (N + 4)) = d := by
    rw [← Nat.div_div_eq_div_mul, hdiv2, hd3]
  exact ⟨hm1, by rw [pack4, hd1, hm2], by rw [hdiv2, hm3], hdiv3⟩

/-- Operation code for unary negation. -/
abbrev opNot : ℕ := 0

/-- Operation code for `m`-ary conjunction. -/
abbrev opAnd (m : ℕ) : ℕ := 3 * m + 1

/-- Operation code for `m`-ary disjunction. -/
abbrev opOr (m : ℕ) : ℕ := 3 * m + 2

/-- Operation code for `m`-ary majority gate. -/
abbrev opGate (m : ℕ) : ℕ := 3 * m + 3

/-- Decode a numeric gate-operation code into `Unbounded.ExtOp`. -/
@[expose] def extOpOfCode (c : ℕ) : Unbounded.ExtOp :=
  if c = 0 then .ac .not
  else if c % 3 = 1 then .ac (.and (c / 3))
  else if c % 3 = 2 then .ac (.or (c / 3))
  else .gate (c / 3 - 1)

/-- Arity of the gate operation encoded by `c`. -/
@[expose] def extArityOfCode (c : ℕ) : ℕ :=
  if decide (c = 0) then 1
  else if decide (c % 3 = 0) then c / 3 - 1
  else c / 3

private theorem extOpOfCode_toNat (c : ℕ) : (extOpOfCode c).toNat = c := by
  dsimp only [extOpOfCode]
  split_ifs <;> simp [Unbounded.ExtOp.toNat] <;> omega

private theorem extOpOfCode_arity (c : ℕ) : (extOpOfCode c).arity = extArityOfCode c := by
  simp only [extOpOfCode, extArityOfCode, decide_eq_true_eq]
  split_ifs <;> simp [Unbounded.ExtOp.arity, Unbounded.Op.arity] <;> omega

/-- Decoding operation code `0` gives negation. -/
@[simp] theorem extOpOfCode_zero : extOpOfCode 0 = .ac .not := rfl

/-- Decoding `opAnd m` gives `m`-ary conjunction. -/
@[simp] theorem extOpOfCode_and (m : ℕ) : extOpOfCode (3 * m + 1) = .ac (.and m) := by
  simp [extOpOfCode, show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 1) / 3 = m by omega]

/-- Decoding `opOr m` gives `m`-ary disjunction. -/
@[simp] theorem extOpOfCode_or (m : ℕ) : extOpOfCode (3 * m + 2) = .ac (.or m) := by
  simp [extOpOfCode, show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 2) / 3 = m by omega]

/-- Decoding `opGate m` gives an `m`-ary majority gate. -/
@[simp] theorem extOpOfCode_gate (m : ℕ) : extOpOfCode (3 * m + 3) = .gate m := by
  simp [extOpOfCode, show (3 * m + 3) % 3 = 0 by omega, show (3 * m + 3) / 3 = m + 1 by omega]

private theorem extArityOfCode_zero : extArityOfCode 0 = 1 := rfl

private theorem extArityOfCode_and (m : ℕ) : extArityOfCode (3 * m + 1) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_and]

private theorem extArityOfCode_or (m : ℕ) : extArityOfCode (3 * m + 2) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_or]

private theorem extArityOfCode_gate (m : ℕ) : extArityOfCode (3 * m + 3) = m := by
  rw [← extOpOfCode_arity, extOpOfCode_gate]

private theorem extArityOfCode_inSpace :
    ComputableInSpaceWithOutput extArityOfCode encNat encNat (fun n => (encNat n).length) := by
  space [extArityOfCode]

private theorem extOpOfCode_arity_le {c M : ℕ} (hM : 1 ≤ M) (hc : c ≤ 3 * M + 3) :
    (extOpOfCode c).arity ≤ M := by
  rw [extOpOfCode_arity]
  simp only [extArityOfCode, decide_eq_true_eq]
  split_ifs <;> omega

/-- Description of a single topological gate layer at depth `selfL`. -/
structure GateLayer (selfL : ℕ) where
  /-- Operation code at `(N, a, b, c, d)`. -/
  opCode : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Input wire index `j` for gate `(N, a, b, c, d)`. -/
  wire : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform bound on operation codes. -/
  hop_bound : ∀ N a b c d, opCode N a b c d ≤ 3 * (2 * N + 5) + 3
  /-- Wires either read inputs `< N` or earlier layers `< selfL`. -/
  hwires : ∀ N a b c d j, a < N + 4 → b < N + 4 → c < N + 4 → d < N + 4 →
    j < extArityOfCode (opCode N a b c d) →
    wire N a b c d j < N ∨
      ∃ l' a' b' c' d', l' < selfL ∧ a' < N + 4 ∧ b' < N + 4 ∧ c' < N + 4 ∧ d' < N + 4 ∧
        wire N a b c d j = wire4 N l' a' b' c' d'
  /-- Space-bounded computability of `opCode`. -/
  hop : ComputableInSpaceWithOutput (fun u : U5 => opCode u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    encU5 encNat fun u => (encU5 u).length
  /-- Space-bounded computability of `wire`. -/
  hwire : ComputableInSpaceWithOutput
    (fun u : U5 × ℕ => wire u.1.1.1 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2)
    (encProd encU5 encNat) encNat fun u => (encProd encU5 encNat u).length

/-- Decoded `Unbounded.ExtOp` operation of a `GateLayer` at `(N, a, b, c, d)`. -/
@[expose] def GateLayer.op {selfL : ℕ} (L : GateLayer selfL) (N a b c d : ℕ) : Unbounded.ExtOp :=
  extOpOfCode (L.opCode N a b c d)

/-- Query variant handled by the shared 22-layer `TC⁰` builder `maxTC`. -/
inductive MaxTCQuery where
  /-- Shape query for unbounded `MaxInstance`. -/
  | shape
  /-- Shape query for `BoundedMaxInstance B`. -/
  | shapeB (B : ℕ)
  /-- Parameter length query for `maxIndicatorParams`. -/
  | indicatorLen
  /-- Parameter bit query for `maxIndicatorParams`. -/
  | indicatorBit
  /-- Parameter length query for `BoundedMaxInstance B`. -/
  | boundedLen (B : ℕ)
  /-- Parameter bit query for `BoundedMaxInstance B`. -/
  | boundedBit (B : ℕ)
  /-- Initialization length query for unbounded `MaxInstance`. -/
  | initLen
  /-- Initialization bit query for unbounded `MaxInstance`. -/
  | initBit
  /-- Initialization length query for `BoundedMaxInstance B`. -/
  | boundedInitLen (B : ℕ)
  /-- Initialization bit query for `BoundedMaxInstance B`. -/
  | boundedInitBit (B : ℕ)

/-- Optional entry bound carried by bounded-entry `MaxTCQuery` variants. -/
@[expose] def MaxTCQuery.bound? : MaxTCQuery → Option ℕ
  | .shapeB B | .boundedLen B | .boundedBit B | .boundedInitLen B | .boundedInitBit B => some B
  | _ => none

@[local fun_prop]
private theorem budget_wire4 {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {fN fl fa fb fc fd : α → ℕ}
    (hN : ComputableInSpaceWithOutput fN enc encNat S)
    (hl : ComputableInSpaceWithOutput fl enc encNat S)
    (ha : ComputableInSpaceWithOutput fa enc encNat S)
    (hb : ComputableInSpaceWithOutput fb enc encNat S)
    (hc : ComputableInSpaceWithOutput fc enc encNat S)
    (hd : ComputableInSpaceWithOutput fd enc encNat S) :
    ComputableInSpaceWithOutput (fun x => wire4 (fN x) (fl x) (fa x) (fb x) (fc x) (fd x))
      enc encNat S := by
  space [wire4, pack4, stride4]

@[local fun_prop]
private theorem budget_constTrueW {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {fN : α → ℕ}
    (hN : ComputableInSpaceWithOutput fN enc encNat S) :
    ComputableInSpaceWithOutput (fun x => constTrueW (fN x)) enc encNat S := by
  space [constTrueW]

@[local fun_prop]
private theorem budget_constFalseW {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {fN : α → ℕ}
    (hN : ComputableInSpaceWithOutput fN enc encNat S) :
    ComputableInSpaceWithOutput (fun x => constFalseW (fN x)) enc encNat S := by
  space [constFalseW]

@[local fun_prop]
private theorem budget_negInputW {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {fN fi : α → ℕ}
    (hN : ComputableInSpaceWithOutput fN enc encNat S)
    (hi : ComputableInSpaceWithOutput fi enc encNat S) :
    ComputableInSpaceWithOutput (fun x => negInputW (fN x) (fi x)) enc encNat S := by
  space [negInputW]

private theorem hwires_wire4 {N selfL l' a' b' c' d' : ℕ}
    (hl : l' < selfL) (ha : a' < N + 4) (hb : b' < N + 4) (hc : c' < N + 4) (hd : d' < N + 4) :
    wire4 N l' a' b' c' d' < N ∨
      ∃ l a b c d, l < selfL ∧ a < N + 4 ∧ b < N + 4 ∧ c < N + 4 ∧ d < N + 4 ∧
        wire4 N l' a' b' c' d' = wire4 N l a b c d :=
  Or.inr ⟨l', a', b', c', d', hl, ha, hb, hc, hd, rfl⟩

local macro "gate_hop_bound" : tactic => `(tactic| (
  dsimp only [opNot, opAnd, opOr, opGate]
  repeat (any_goals split)
  all_goals try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at *
  all_goals omega))

local macro "gate_hwires" h:ident : tactic => `(tactic| (
  simp only [apply_ite extArityOfCode, apply_ite (LT.lt _),
    extArityOfCode_zero, extArityOfCode_and, extArityOfCode_or, extArityOfCode_gate,
    Nat.not_lt_zero, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at $h:ident
  repeat (any_goals split at $h:ident)
  all_goals try exact False.elim $h:ident
  all_goals try simp only [*, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  all_goals try dsimp only [constTrueW, constFalseW, negInputW]
  all_goals repeat (any_goals split)
  all_goals try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at *
  all_goals first
    | (apply hwires_wire4 <;> omega)
    | exact Or.inl (by omega)
    | exact Or.inl trivial))

/-- Gate-layer specification for layer `0` of `maxTC`. -/
@[expose] def layer0 : GateLayer 0 where
  opCode N a b _ _ :=
    if decide (a = 0) then opAnd 0 else if decide (a = 1) then opOr 0
    else if decide (a = 2) && decide (b < N) then opNot else opOr 0
  wire _ _ b _ _ _ := b
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `1` of `maxTC`. -/
@[expose] def layer1 : GateLayer 1 where
  opCode N a b c d :=
    if decide (a = 0) then (if decide (b < N) then opAnd (b + 1) else opOr 0)
    else if decide (a = 1) then
      if decide (b < c) && decide (c < N) && decide ((c - b) % 2 = 1) then opAnd (c - b + 1)
      else opOr 0
    else if (decide (a = 2) || decide (a = 3)) && decide (b < N) && decide (c < N) &&
        decide (b + d < N) && decide (c + d < N) then opAnd 2
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then (if decide (j < b) then j else negInputW N b)
    else if decide (a = 1) then
      if decide (j = 0) then negInputW N b
      else if decide (j < c - b) then b + j else negInputW N c
    else if decide (a = 2) then (if decide (j = 0) then b + d else c + d)
    else if decide (j = 0) then negInputW N (b + d) else negInputW N (c + d)
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `2` of `maxTC`. -/
@[expose] def layer2 : GateLayer 2 where
  opCode N a b c d :=
    if decide (a = 0) then (if decide (b < N) then opOr b else opOr 0)
    else if decide (a = 1) then
      if decide (b < N) && decide (c < N) && decide (d < N) then opOr 2 else opOr 0
    else if decide (a = 2) then opOr N else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 1 1 j b 0
    else if decide (a = 1) then (if decide (j = 0) then wire4 N 1 2 b c d else wire4 N 1 3 b c d)
    else if decide (2 * j + 1 < N) then wire4 N 1 0 (2 * j) 0 0 else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `3` of `maxTC`. -/
@[expose] def layer3 : GateLayer 3 where
  opCode N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then opNot else opOr 0)
    else if decide (a = 1) then (if decide (0 < b) && decide (b < N) then opOr 2 else opOr 0)
    else if decide (a = 2) then opOr (N - 1)
    else if decide (a = 3) then
      if decide (b < N + 1) && decide (c < N + 1) then opGate (2 * N) else opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 2 0 b 0 0
    else if decide (a = 1) then
      if decide (j = 0) then wire4 N 1 0 (b - 1) 0 0 else wire4 N 2 0 (b - 1) 0 0
    else if decide (a = 2) then wire4 N 2 0 j 0 0
    else if decide (j < b) then wire4 N 2 0 j 0 0
    else if decide (j < b + (N - c)) then constTrueW N else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `4` of `maxTC`. -/
@[expose] def layer4 : GateLayer 4 where
  opCode N a b c _ :=
    if decide (a = 0) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opAnd (c - b + 2) else opOr 0
    else if decide (a = 1) then
      if decide (b < N + 1) && decide (c < N + 1) then opNot else opOr 0
    else if decide (a = 2) then
      if decide (0 < b) && decide (b + 3 < c) && decide (c < N) && decide ((c - b) % 2 = 0) then
        opAnd 2
      else opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then
      if decide (j = 0) then wire4 N 3 1 b 0 0
      else if decide (j = 1) then wire4 N 2 0 c 0 0
      else wire4 N 3 0 (b + (j - 2)) 0 0
    else if decide (a = 1) then wire4 N 3 3 b c 0
    else if decide (j = 0) then negInputW N (b + 1) else c - 1
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `5` of `maxTC`. -/
@[expose] def layer5 : GateLayer 5 where
  opCode N a b c d :=
    if decide (a < N) && decide (0 < b) && decide (b < c) && decide (c < N) &&
        decide (2 < d) && decide (d < c - b) && decide (d % 2 = 1) &&
        decide (a + (c - b) < N) then
      opAnd ((c - b - d) + 2)
    else opOr 0
  wire N a b c d j :=
    if decide (j = 0) then negInputW N (a + d)
    else if decide (j = 1) then b + d
    else if decide (d + (j - 1) < c - b) && decide ((d + (j - 1)) % 2 = 1) then
      wire4 N 2 1 a b (d + (j - 1))
    else constTrueW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `6` of `maxTC`. -/
@[expose] def layer6 : GateLayer 6 where
  opCode N a b c d :=
    if decide (a = 0) then
      if decide (b < N) && decide (0 < c) && decide (c < d) && decide (d < N) &&
          !decide (b = c) && decide (b + (d - c) < N) then
        opOr (d - c)
      else opOr 0
    else if decide (a = 1) || decide (a = 2) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opNot else opOr 0
    else if decide (a = 3) then (if decide (b < N) then opOr N else opOr 0)
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then
      if decide (2 < j) && decide (j % 2 = 1) then wire4 N 5 b c d j else constFalseW N
    else if decide (a = 1) then wire4 N 4 0 b c 0
    else if decide (a = 2) then wire4 N 4 2 b c 0
    else if decide (0 < j) && decide (j + b < N) then wire4 N 4 0 j (j + b) 0 else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `7` of `maxTC`. -/
@[expose] def layer7 : GateLayer 7 where
  opCode N a b c d :=
    if decide (a = 0) then
      if decide (0 < b) && decide (b < c + 1) && decide (c < N) then opAnd 2 else opOr 0
    else if decide (a = 1) then (if decide (b < N + 1) then opOr N else opOr 0)
    else if decide (a = 2) then
      if decide (b < N) && decide (0 < c) && decide (c < d) && decide (d < N) then opOr 2
      else opOr 0
    else if decide (a = 3) then
      if decide (b < N + 1) && decide (c < N) then opAnd 2 else opOr 0
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then
      if decide (b < c) then (if decide (j = 0) then wire4 N 4 0 b c 0 else wire4 N 6 2 b c 0)
      else if decide (j = 0) then wire4 N 3 1 b 0 0 else wire4 N 2 0 b 0 0
    else if decide (a = 1) then
      if decide (b < j + 1) then wire4 N 6 3 j 0 0 else constFalseW N
    else if decide (a = 2) then
      if decide (b = c) || decide (b = 0) then constTrueW N
      else if decide (j = 0) then
        if decide (b + (d - c) < N) then wire4 N 6 1 b (b + (d - c)) 0 else constTrueW N
      else if decide (b + (d - c) < N) then wire4 N 6 0 b c d else constFalseW N
    else if decide (j = 0) then wire4 N 3 3 b c 0 else wire4 N 4 1 b (c + 1) 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `8` of `maxTC`. -/
@[expose] def layer8 (bound? : Option ℕ) : GateLayer 8 where
  opCode N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 1) then (if decide (b < N + 1) then opNot else opOr 0)
    else if decide (a = 2) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opAnd N else opOr 0
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) && decide (b < c) && decide (c < N) &&
            decide (c - b = 2 * (B.size + 1)) then
          opAnd B.size
        else opOr 0
      | none => opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 7 0 b j 0
    else if decide (a = 1) then wire4 N 7 1 b 0 0
    else if decide (a = 2) then wire4 N 7 2 j b c
    else match bound? with
      | some B =>
        if B.testBit j then b + 3 + 2 * j else negInputW N (b + 3 + 2 * j)
      | none => 0
  hop_bound _ _ _ _ _ := by cases bound? <;> dsimp only <;> gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by cases bound? <;> dsimp only at hj ⊢ <;> gate_hwires hj
  hop := by cases bound? <;> dsimp only <;> space
  hwire := by cases bound? <;> dsimp only <;> space

/-- Gate-layer specification for layer `9` of `maxTC`. -/
@[expose] def layer9 (bound? : Option ℕ) : GateLayer 9 where
  opCode N a b c d :=
    if decide (a = 0) then opOr N
    else if decide (a = 1) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opAnd 3 else opOr 0
    else if decide (a = 2) then
      match bound? with
      | some B =>
        if decide (0 < b) && decide (b < c) && decide (c < N) &&
            decide (c - b = 2 * (B.size + 1)) && decide (d < B.size) && B.testBit d then
          opAnd (B.size - d)
        else opOr 0
      | none => opOr 0
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 8 0 j 0 0
    else if decide (a = 1) then
      if decide (j = 0) then wire4 N 4 0 b c 0
      else if decide (j = 1) then wire4 N 8 1 (c - b + 1) 0 0 else wire4 N 8 2 b c 0
    else match bound? with
      | some B =>
        if decide (j = 0) then negInputW N (b + 3 + 2 * d)
        else if B.testBit (d + j) then b + 3 + 2 * (d + j)
        else negInputW N (b + 3 + 2 * (d + j))
      | none => 0
  hop_bound _ _ _ _ _ := by cases bound? <;> dsimp only <;> gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by cases bound? <;> dsimp only at hj ⊢ <;> gate_hwires hj
  hop := by cases bound? <;> dsimp only <;> space
  hwire := by cases bound? <;> dsimp only <;> space

/-- Gate-layer specification for layer `10` of `maxTC`. -/
@[expose] def layer10 (bound? : Option ℕ) : GateLayer 10 where
  opCode N a b c _ :=
    if decide (a = 0) then opNot
    else if decide (a = 1) then (if decide (0 < b) && decide (b < N) then opOr N else opOr 0)
    else if decide (a = 2) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 3) then
      match bound? with
      | some B =>
        if decide (0 < b) && decide (b < c) && decide (c < N) then
          if decide (c - b < 2 * (B.size + 1)) then opAnd 0
          else if decide (c - b = 2 * (B.size + 1)) then opOr (B.size + 1) else opOr 0
        else opOr 0
      | none => opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 9 0 0 0 0
    else if decide (a = 1) then wire4 N 9 1 b j 0
    else if decide (a = 2) then wire4 N 9 1 j b 0
    else match bound? with
      | some B => if decide (j = B.size) then wire4 N 8 3 b c 0 else wire4 N 9 2 b c j
      | none => 0
  hop_bound _ _ _ _ _ := by cases bound? <;> dsimp only <;> gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by cases bound? <;> dsimp only at hj ⊢ <;> gate_hwires hj
  hop := by cases bound? <;> dsimp only <;> space
  hwire := by cases bound? <;> dsimp only <;> space

/-- Gate-layer specification for layer `11` of `maxTC`. -/
@[expose] def layer11 : GateLayer 11 where
  opCode N a b c _ :=
    if decide (a = 0) then opOr N
    else if decide (a = 1) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opNot else opOr 0
    else if decide (a = 2) then
      if decide (b < N) && decide (c < N) then opAnd 2 else opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 10 1 j 0 0
    else if decide (a = 1) then wire4 N 10 3 b c 0
    else if decide (j = 0) then wire4 N 10 2 b 0 0 else wire4 N 7 3 b c 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `12` of `maxTC`. -/
@[expose] def layer12 : GateLayer 12 where
  opCode N a b c _ :=
    if decide (a = 0) then opAnd 5
    else if decide (a = 1) then
      if decide (0 < b) && decide (b < c) && decide (c < N) then opAnd 2 else opOr 0
    else if decide (a = 2) then (if decide (b < N) then opOr N else opOr 0)
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then
      if decide (j = 0) then wire4 N 2 2 0 0 0
      else if decide (j = 1) then
        if decide (0 < N) then wire4 N 2 0 (N - 1) 0 0 else constFalseW N
      else if decide (j = 2) then wire4 N 3 2 0 0 0
      else if decide (j = 3) then wire4 N 10 0 0 0 0
      else wire4 N 11 0 0 0 0
    else if decide (a = 1) then
      if decide (j = 0) then wire4 N 4 0 b c 0 else wire4 N 11 1 b c 0
    else wire4 N 11 2 j b 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `13` of `maxTC`. -/
@[expose] def layer13 : GateLayer 13 where
  opCode N a b _ _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 1) || decide (a = 2) then
      if decide (2 * b + 1 < N) then opAnd 2 else opOr 0
    else if decide (a = 3) then (if decide (2 * b + 1 < N) then opAnd 3 else opOr 0)
    else opOr 0
  wire N a b _ _ j :=
    if decide (a = 0) then wire4 N 12 1 b j 0
    else if decide (a = 1) then
      if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 3 3 N (b + 1) 0
    else if decide (a = 2) then
      if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 3 3 N (b / 17 + 1) 0
    else if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
    else if decide (j = 1) then wire4 N 3 3 N (b / 17 + 1) 0
    else if decide (b % 17 = 7) then wire4 N 12 2 (b / 17) 0 0
    else if decide (delimit2BitNat (b % 17) = 1) then constTrueW N else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space [delimit2BitNat]

/-- Gate-layer specification for layer `14` of `maxTC`. -/
@[expose] def layer14 : GateLayer 14 where
  opCode N a b c d :=
    if decide (2 * a < b) && decide (b < c) && decide (c < N) && decide (d < N) &&
        decide (2 * (b - (2 * a + 1)) + 3 * d < a + 1) &&
        decide (a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) then
      opAnd 3
    else opOr 0
  wire N a b c d j :=
    if decide (j = 0) then wire4 N 4 0 b c 0
    else if decide (j = 1) then wire4 N 7 3 b d 0
    else
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if decide (off < 2 * (c - b + 1)) then
        if decide (off % 2 = 1) then b + off / 2 else constTrueW N
      else if decide (off < 2 * (c - b + 1) + 2) then constTrueW N
      else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `15` of `maxTC`. -/
@[expose] def layer15 : GateLayer 15 where
  opCode N a _ _ _ := if decide (a < 4) then opOr N else opOr 0
  wire N a _ _ _ j :=
    if decide (a = 0) then wire4 N 13 0 j 0 0
    else if decide (a = 1) then wire4 N 13 1 j 0 0
    else if decide (a = 2) then wire4 N 13 2 j 0 0
    else wire4 N 13 3 j 0 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `16` of `maxTC`. -/
@[expose] def layer16 : GateLayer 16 where
  opCode N a b c d :=
    if decide (a = 0) then opNot
    else if decide (a = 1) then
      if decide (b < N) && decide (c < N) && decide (d < N) then opOr N else opOr 0
    else if decide (a = 2) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else opOr 0
  wire N a b c d j :=
    if decide (a = 0) then wire4 N 15 0 0 0 0
    else if decide (a = 1) then wire4 N 14 b c d j
    else if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
    else
      let pref := 2 * (N - (2 * b + 1))
      if decide (b < pref) then constTrueW N
      else if decide ((b - pref) / 3 + 1 < N + 1) then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
      else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `17` of `maxTC`. -/
@[expose] def layer17 : GateLayer 17 where
  opCode N a b c _ :=
    if decide (a = 0) then opAnd 2
    else if decide (a = 1) then (if decide (b < N) && decide (c < N) then opOr N else opOr 0)
    else if decide (a = 2) then opOr N
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then (if decide (j = 0) then wire4 N 12 0 0 0 0 else wire4 N 16 0 0 0 0)
    else if decide (a = 1) then wire4 N 16 1 b c j
    else if decide (2 * j + 1 < N) then wire4 N 16 2 j 0 0 else constFalseW N
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `18` of `maxTC`. -/
@[expose] def layer18 : GateLayer 18 where
  opCode N a b c _ :=
    if decide (a = 0) then (if decide (b < N) then opOr N else opOr 0)
    else if decide (a = 1) then
      if decide (2 * b + 1 < N) && decide (0 < c) && decide (c < N) &&
          decide (b < c * (2 * c.size + 11)) && invRatBit c (b % (2 * c.size + 11)) then
        opAnd 2
      else opOr 0
    else if decide (a = 2) then
      if decide (2 * b + 1 < N) && decide (0 < c) && decide (c < N) &&
          decide (b < c * (2 * c.size + 11)) then
        opAnd 2
      else opOr 0
    else opOr 0
  wire N a b c _ j :=
    if decide (a = 0) then wire4 N 17 1 b j 0
    else if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0
    else wire4 N 7 3 N c 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space [invRatBit]
  hwire := by space

/-- Gate-layer specification for layer `19` of `maxTC`. -/
@[expose] def layer19 : GateLayer 19 where
  opCode N a b _ _ :=
    if decide (a = 0) then (if decide (2 * b + 1 < N) then opAnd 2 else opOr 0)
    else if decide (a = 1) || decide (a = 2) then (if decide (b < N) then opOr N else opOr 0)
    else opOr 0
  wire N a b _ _ j :=
    if decide (a = 0) then
      if decide (j = 0) then wire4 N 1 0 (2 * b) 0 0 else wire4 N 18 0 b 0 0
    else if decide (a = 1) then wire4 N 18 1 b j 0
    else wire4 N 18 2 b j 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `20` of `maxTC`. -/
@[expose] def layer20 : GateLayer 20 where
  opCode N a _ _ _ := if decide (a < 3) then opOr N else opOr 0
  wire N a _ _ _ j :=
    if decide (a = 0) then
      if decide (2 * j + 1 < N) then wire4 N 19 0 j 0 0 else constFalseW N
    else if decide (a = 1) then wire4 N 19 1 j 0 0
    else wire4 N 19 2 j 0 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by gate_hwires hj
  hop := by space
  hwire := by space

/-- Gate-layer specification for layer `21` of `maxTC`. -/
@[expose] def layer21 (q : MaxTCQuery) : GateLayer 21 where
  opCode _ a _ _ _ := if decide (a = 0) then opAnd 2 else opOr 0
  wire N _ _ _ _ j :=
    if decide (j = 0) then
      match q.bound? with
      | some _ => wire4 N 17 0 0 0 0
      | none => wire4 N 12 0 0 0 0
    else match q with
      | .shape | .shapeB _ => wire4 N 15 1 0 0 0
      | .indicatorLen => wire4 N 15 2 0 0 0
      | .indicatorBit => wire4 N 15 3 0 0 0
      | .boundedLen _ => wire4 N 17 2 0 0 0
      | .boundedBit _ => wire4 N 20 0 0 0 0
      | .initBit | .boundedInitBit _ => wire4 N 20 1 0 0 0
      | .initLen | .boundedInitLen _ => wire4 N 20 2 0 0 0
  hop_bound _ _ _ _ _ := by gate_hop_bound
  hwires _ _ _ _ _ _ _ _ _ _ hj := by cases q <;> dsimp only [MaxTCQuery.bound?] <;> gate_hwires hj
  hop := by space
  hwire := by cases q <;> dsimp only [MaxTCQuery.bound?] <;> space

/-- Dispatch table mapping layer index `l` to its `GateLayer`. -/
def getLayer (q : MaxTCQuery) (l : ℕ) : Σ k, GateLayer k :=
  match l with
  | 0 => ⟨0, layer0⟩ | 1 => ⟨1, layer1⟩ | 2 => ⟨2, layer2⟩ | 3 => ⟨3, layer3⟩
  | 4 => ⟨4, layer4⟩ | 5 => ⟨5, layer5⟩ | 6 => ⟨6, layer6⟩ | 7 => ⟨7, layer7⟩
  | 8 => ⟨8, layer8 q.bound?⟩ | 9 => ⟨9, layer9 q.bound?⟩ | 10 => ⟨10, layer10 q.bound?⟩
  | 11 => ⟨11, layer11⟩ | 12 => ⟨12, layer12⟩ | 13 => ⟨13, layer13⟩
  | 14 => ⟨14, layer14⟩ | 15 => ⟨15, layer15⟩ | 16 => ⟨16, layer16⟩
  | 17 => ⟨17, layer17⟩ | 18 => ⟨18, layer18⟩ | 19 => ⟨19, layer19⟩
  | 20 => ⟨20, layer20⟩ | _ => ⟨21, layer21 q⟩

/-- Equation lemma for `getLayer q 0`. -/
theorem getLayer_0 (q : MaxTCQuery) : getLayer q 0 = ⟨0, layer0⟩ := by rfl
/-- Equation lemma for `getLayer q 1`. -/
theorem getLayer_1 (q : MaxTCQuery) : getLayer q 1 = ⟨1, layer1⟩ := by rfl
/-- Equation lemma for `getLayer q 2`. -/
theorem getLayer_2 (q : MaxTCQuery) : getLayer q 2 = ⟨2, layer2⟩ := by rfl
/-- Equation lemma for `getLayer q 3`. -/
theorem getLayer_3 (q : MaxTCQuery) : getLayer q 3 = ⟨3, layer3⟩ := by rfl
/-- Equation lemma for `getLayer q 4`. -/
theorem getLayer_4 (q : MaxTCQuery) : getLayer q 4 = ⟨4, layer4⟩ := by rfl
/-- Equation lemma for `getLayer q 5`. -/
theorem getLayer_5 (q : MaxTCQuery) : getLayer q 5 = ⟨5, layer5⟩ := by rfl
/-- Equation lemma for `getLayer q 6`. -/
theorem getLayer_6 (q : MaxTCQuery) : getLayer q 6 = ⟨6, layer6⟩ := by rfl
/-- Equation lemma for `getLayer q 7`. -/
theorem getLayer_7 (q : MaxTCQuery) : getLayer q 7 = ⟨7, layer7⟩ := by rfl
/-- Equation lemma for `getLayer q 8`. -/
theorem getLayer_8 (q : MaxTCQuery) : getLayer q 8 = ⟨8, layer8 q.bound?⟩ := by rfl
/-- Equation lemma for `getLayer q 9`. -/
theorem getLayer_9 (q : MaxTCQuery) : getLayer q 9 = ⟨9, layer9 q.bound?⟩ := by rfl
/-- Equation lemma for `getLayer q 10`. -/
theorem getLayer_10 (q : MaxTCQuery) : getLayer q 10 = ⟨10, layer10 q.bound?⟩ := by rfl
/-- Equation lemma for `getLayer q 11`. -/
theorem getLayer_11 (q : MaxTCQuery) : getLayer q 11 = ⟨11, layer11⟩ := by rfl
/-- Equation lemma for `getLayer q 12`. -/
theorem getLayer_12 (q : MaxTCQuery) : getLayer q 12 = ⟨12, layer12⟩ := by rfl
/-- Equation lemma for `getLayer q 13`. -/
theorem getLayer_13 (q : MaxTCQuery) : getLayer q 13 = ⟨13, layer13⟩ := by rfl
/-- Equation lemma for `getLayer q 14`. -/
theorem getLayer_14 (q : MaxTCQuery) : getLayer q 14 = ⟨14, layer14⟩ := by rfl
/-- Equation lemma for `getLayer q 15`. -/
theorem getLayer_15 (q : MaxTCQuery) : getLayer q 15 = ⟨15, layer15⟩ := by rfl
/-- Equation lemma for `getLayer q 16`. -/
theorem getLayer_16 (q : MaxTCQuery) : getLayer q 16 = ⟨16, layer16⟩ := by rfl
/-- Equation lemma for `getLayer q 17`. -/
theorem getLayer_17 (q : MaxTCQuery) : getLayer q 17 = ⟨17, layer17⟩ := by rfl
/-- Equation lemma for `getLayer q 18`. -/
theorem getLayer_18 (q : MaxTCQuery) : getLayer q 18 = ⟨18, layer18⟩ := by rfl
/-- Equation lemma for `getLayer q 19`. -/
theorem getLayer_19 (q : MaxTCQuery) : getLayer q 19 = ⟨19, layer19⟩ := by rfl
/-- Equation lemma for `getLayer q 20`. -/
theorem getLayer_20 (q : MaxTCQuery) : getLayer q 20 = ⟨20, layer20⟩ := by rfl
/-- Equation lemma for `getLayer q 21`. -/
theorem getLayer_21 (q : MaxTCQuery) : getLayer q 21 = ⟨21, layer21 q⟩ := by rfl

private theorem getLayer_fst_eq (q : MaxTCQuery) {l : ℕ} (hl : l < 22) :
    (getLayer q l).1 = l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | l <;> first | omega | rfl

private theorem getLayer_ge_21 (q : MaxTCQuery) {l : ℕ} (hl : 21 ≤ l) :
    getLayer q l = ⟨21, layer21 q⟩ := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | l <;> first | omega | rfl

private theorem getLayer_min (q : MaxTCQuery) (l : ℕ) : getLayer q (min l 21) = getLayer q l := by
  by_cases hl : l ≤ 21
  · rw [Nat.min_eq_left hl]
  · rw [Nat.min_eq_right (by omega), getLayer_21, getLayer_ge_21 q (by omega)]

/-- Layer index decoded from gate index `g`. -/
@[expose] def layerIdx (g N : ℕ) : ℕ := g / stride4 N

/-- First gate coordinate `a` decoded from gate index `g`. -/
@[expose] def coordA (g N : ℕ) : ℕ := (g % stride4 N) % (N + 4)

/-- Second gate coordinate `b` decoded from gate index `g`. -/
@[expose] def coordB (g N : ℕ) : ℕ := ((g % stride4 N) / (N + 4)) % (N + 4)

/-- Third gate coordinate `c` decoded from gate index `g`. -/
@[expose] def coordC (g N : ℕ) : ℕ := ((g % stride4 N) / ((N + 4) * (N + 4))) % (N + 4)

/-- Fourth gate coordinate `d` decoded from gate index `g`. -/
@[expose] def coordD (g N : ℕ) : ℕ := (g % stride4 N) / ((N + 4) * (N + 4) * (N + 4))

/-- Gate operation at `(N, g)` in `maxTC q`. -/
@[expose] def maxTCOp (q : MaxTCQuery) (N g : ℕ) : Unbounded.ExtOp :=
  (getLayer q (layerIdx g N)).2.op N (coordA g N) (coordB g N) (coordC g N) (coordD g N)

/-- Input wire `j` at `(N, g)` in `maxTC q`. -/
@[expose] def maxTCWireAt (q : MaxTCQuery) (N g j : ℕ) : ℕ :=
  (getLayer q (layerIdx g N)).2.wire N (coordA g N) (coordB g N) (coordC g N) (coordD g N) j

/-- Every decoded gate coordinate `(a, b, c, d)` is strictly less than `N + 4`. -/
theorem coord_lt (g N : ℕ) :
    coordA g N < N + 4 ∧ coordB g N < N + 4 ∧ coordC g N < N + 4 ∧ coordD g N < N + 4 := by
  have hmod : g % stride4 N < (N + 4) * (N + 4) * (N + 4) * (N + 4) := by
    simpa [stride4, pow_succ, Nat.mul_assoc] using Nat.mod_lt g (stride4_pos N)
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  dsimp [coordD]
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  simpa [Nat.mul_assoc] using hmod

private theorem maxTC_wire_bounds (q : MaxTCQuery) (N g : ℕ) (hg : g < 22 * stride4 N)
    (j : ℕ) (hj : j < (maxTCOp q N g).arity) :
    maxTCWireAt q N g j < N + g ∧
      (N ≤ maxTCWireAt q N g j → layerIdx (maxTCWireAt q N g j - N) N < layerIdx g N) := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hl : layerIdx g N < 22 :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by simpa [Nat.mul_comm] using hg)
  obtain ⟨ha, hb, hc, hd⟩ := coord_lt g N
  dsimp [maxTCOp, GateLayer.op] at hj
  rw [extOpOfCode_arity] at hj
  have hw := (getLayer q (layerIdx g N)).2.hwires N (coordA g N) (coordB g N) (coordC g N)
    (coordD g N) j ha hb hc hd hj
  rcases hw with hwN | ⟨l', a', b', c', d', hll', ha', hb', hc', hd', hweq⟩
  · exact ⟨by simpa [maxTCWireAt] using Nat.lt_of_lt_of_le hwN (Nat.le_add_right N g),
      fun h => absurd hwN (not_lt_of_ge (by simpa [maxTCWireAt] using h))⟩
  · rw [getLayer_fst_eq q hl] at hll'
    have hg_ge : layerIdx g N * stride4 N ≤ g := Nat.div_mul_le_self g (stride4 N)
    have hp' := pack4_lt_stride4 ha' hb' hc' hd'
    have hmul : (l' + 1) * stride4 N ≤ layerIdx g N * stride4 N := Nat.mul_le_mul_right _ hll'
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only [maxTCWireAt]
    rw [hweq]
    refine ⟨by dsimp [wire4]; omega, fun _ => ?_⟩
    dsimp [layerIdx, wire4]
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos,
      Nat.div_eq_of_lt hp', Nat.zero_add]
    exact hll'

private theorem maxTC_slot_le (q : MaxTCQuery) (N g : ℕ) :
    (maxTCOp q N g).toNat + (maxTCOp q N g).arity + 2 ≤ 8 * N + 25 := by
  have hc := (getLayer q (layerIdx g N)).2.hop_bound N (coordA g N) (coordB g N)
    (coordC g N) (coordD g N)
  dsimp [maxTCOp, GateLayer.op]
  rw [extOpOfCode_toNat]
  have har := extOpOfCode_arity_le (by omega : 1 ≤ 2 * N + 5) hc
  omega

private theorem extractU5_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => ((p.1, coordA p.2 p.1),
      ((coordB p.2 p.1, coordC p.2 p.1), coordD p.2 p.1)))
      (encProd encNat encNat) encU5 (fun p => (encProd encNat encNat p).length) := by
  space [coordA, coordB, coordC, coordD, stride4]

private theorem dispatchLayer {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (extract : β → α × ℕ)
    (hext : ComputableInSpaceWithOutput extract encB (encProd encA encNat)
      fun p => (encB p).length)
    (layer : ℕ → α → ℕ)
    (hlayer : ∀ l ≤ 21, ComputableInSpaceWithOutput (layer l) encA encNat
      fun v => (encA v).length)
    (f : β → ℕ) (hf : ∀ p, f p = layer (min (extract p).2 21) (extract p).1) :
    ComputableInSpaceWithOutput f encB encNat fun p => (encB p).length := by
  have hdisp : ComputableInSpaceWithOutput (fun v : α × ℕ => layer (min v.2 21) v.1)
      (encProd encA encNat) encNat fun v => (encProd encA encNat v).length := by
    let fs : List (α → ℕ) := (List.range 21).map layer
    refine (ComputableInSpaceWithOutput.dispatch (encIn := encProd encA encNat) (encB := encNat)
      fs (layer 21) (fun (g : α → ℕ) (v : α × ℕ) => g v.1) (fun g hg => ?_)
      (ComputableInSpaceWithOutput.snd encA encNat)).of_enc_eq fun v => ?_
    · rcases List.mem_cons.mp hg with rfl | hmem
      · have h21 := hlayer 21 le_rfl
        space
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
        have hl' := hlayer l (List.mem_range.mp hl).le
        space
    · apply congrArg encNat
      dsimp only [fs]
      by_cases hl : v.2 < 21
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl,
          Option.map_some, Option.getD_some, Nat.min_eq_left hl.le]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hl),
          Option.map_none, Option.getD_none, Nat.min_eq_right (Nat.le_of_not_lt hl)]
  exact (ComputableInSpaceWithOutput.budget_comp_linear hdisp hext).of_enc_eq fun p =>
    congrArg encNat (hf p)

private theorem maxTC_hopCode (q : MaxTCQuery) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (getLayer q (layerIdx p.2 p.1)).2.opCode
        p.1 (coordA p.2 p.1) (coordB p.2 p.1) (coordC p.2 p.1) (coordD p.2 p.1))
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  dispatchLayer
    (fun p : ℕ × ℕ => (((p.1, coordA p.2 p.1), ((coordB p.2 p.1, coordC p.2 p.1),
      coordD p.2 p.1)), layerIdx p.2 p.1))
    (ComputableInSpaceWithOutput.budget_prod extractU5_inSpace (by space [layerIdx, stride4]))
    (fun l u => (getLayer q l).2.opCode u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2)
    (fun l _ => (getLayer q l).2.hop) _ fun p => by dsimp only; rw [getLayer_min]

private theorem maxTC_hopNum (q : MaxTCQuery) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).toNat)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  (maxTC_hopCode q).of_enc_eq fun p => by
    dsimp only [maxTCOp, GateLayer.op]
    exact congrArg encNat (extOpOfCode_toNat _)

private theorem maxTC_harity (q : MaxTCQuery) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (maxTCOp q p.1 p.2).arity)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  (ComputableInSpaceWithOutput.budget_comp_linear extArityOfCode_inSpace
    (maxTC_hopCode q)).of_enc_eq
    fun p => by
      dsimp only [maxTCOp, GateLayer.op]
      exact congrArg encNat (extOpOfCode_arity _)

private theorem maxTC_hwireAt (q : MaxTCQuery) :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => maxTCWireAt q p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length :=
  dispatchLayer
    (fun p : (ℕ × ℕ) × ℕ => (((((p.1.1, coordA p.1.2 p.1.1), ((coordB p.1.2 p.1.1,
      coordC p.1.2 p.1.1), coordD p.1.2 p.1.1)), p.2)), layerIdx p.1.2 p.1.1))
    (by
      have h1 := ComputableInSpaceWithOutput.budget_comp_linear extractU5_inSpace
        (by space : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => p.1)
          (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)
          fun p => (encProd (encProd encNat encNat) encNat p).length)
      space [layerIdx, stride4])
    (fun l v => (getLayer q l).2.wire v.1.1.1 v.1.1.2 v.1.2.1.1 v.1.2.1.2 v.1.2.2 v.2)
    (fun l _ => (getLayer q l).2.hwire) _ fun p => by dsimp only [maxTCWireAt]; rw [getLayer_min]

/-- Shared 22-layer `TC⁰` specification for `MaxTCQuery`, exposing layer `l` (default `21`). -/
def maxTC (q : MaxTCQuery) (l : ℕ := 21) : LayeredTCSpec 22 where
  numG N := 22 * stride4 N
  maxSlot N := 8 * N + 25
  outW N := wire4 N (min l 21) 0 0 0 0
  op := maxTCOp q
  wireAt := maxTCWireAt q
  layer N g := layerIdx g N + 1
  polyG := by dsimp [stride4]; fun_prop
  polyS := by fun_prop
  outW_lt N := by
    have hp : pack4 N 0 0 0 0 < stride4 N :=
      pack4_lt_stride4 (by omega) (by omega) (by omega) (by omega)
    have hmul : min l 21 * stride4 N ≤ 21 * stride4 N :=
      Nat.mul_le_mul_right _ (Nat.min_le_right l 21)
    dsimp [wire4]
    omega
  wireAt_lt N g j := (maxTC_wire_bounds q N g.val g.isLt j.val j.isLt).1
  slot_le N g _ := maxTC_slot_le q N g
  layer_pos N g _ := Nat.le_add_left 1 _
  layer_le N g hg := by
    exact (Nat.div_lt_iff_lt_mul (stride4_pos N)).mpr (by simpa [Nat.mul_comm] using hg)
  wire_layer_lt N g j hge :=
    Nat.add_lt_add_right ((maxTC_wire_bounds q N g.val g.isLt j.val j.isLt).2 hge) 1
  hnumG := by space [stride4]
  hmaxSlot := by space
  houtW := by space
  hopNum := maxTC_hopNum q
  harity := maxTC_harity q
  hwireAt := maxTC_hwireAt q

/-- Gate-count accessor for `maxTC q l`. -/
theorem maxTC_numG (q : MaxTCQuery) (l N : ℕ) : (maxTC q l).numG N = 22 * stride4 N := by rfl

/-- Output-wire accessor for `maxTC q l` when `l ≤ 21`. -/
theorem maxTC_outW (q : MaxTCQuery) {l : ℕ} (hl : l ≤ 21) (N : ℕ) :
    (maxTC q l).outW N = wire4 N l 0 0 0 0 := by
  dsimp [maxTC]
  rw [Nat.min_eq_left hl]

/-- Gate-operation accessor for `maxTC q l`. -/
theorem maxTC_op (q : MaxTCQuery) (l N g : ℕ) : (maxTC q l).op N g = maxTCOp q N g := by rfl

/-- Input-wire accessor for `maxTC q l`. -/
theorem maxTC_wireAt (q : MaxTCQuery) (l N g j : ℕ) :
    (maxTC q l).wireAt N g j = maxTCWireAt q N g j := by rfl

end Cslib.Complexity.ContinuousTime
