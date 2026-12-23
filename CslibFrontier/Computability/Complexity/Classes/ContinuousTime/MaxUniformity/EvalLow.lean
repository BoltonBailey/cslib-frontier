/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder

/-!
# Semantic specification and lower-layer evaluation (`evalL_0`–`evalL_7`) for `maxTC`

Defines the target Boolean predicate hierarchy (`pFirstFalse` through `pBoundedLenQ`), the
semantic evaluator `evalL`, wire valuation `maxVal`, gate-level evaluation helpers `evalGate_*`,
and correctness of layers `0`–`7`.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 5b: Semantic evaluation of `maxTC` -/

/-- Safe bit lookup `x[i]` for `x : BitString N`, returning `false` out of bounds. -/
@[expose] def xBit {N : ℕ} (x : BitString N) (i : ℕ) : Bool :=
  if h : i < N then x ⟨i, h⟩ else false

/-- Predicate holding when `b` is the first `false` bit of `x`. -/
@[expose] def pFirstFalse {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && !xBit x b && decide (∀ r < b, xBit x r = true)

/-- Predicate checking that `x[b..c]` is an odd-length delimited frame span. -/
@[expose] def pTermSpan {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < c ∧ c < N ∧ (c - b) % 2 = 1) && !xBit x b && !xBit x c &&
    decide (∀ r < c, b < r → xBit x r = true)

/-- Predicate marking a frame terminator at index `b` in `x`. -/
@[expose] def pIsTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ q < b, pTermSpan x q b = true)

/-- Bitwise equality test between `x[b + d]` and `x[c + d]`. -/
@[expose] def pEqBit {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ c < N ∧ d < N ∧ b + d < N ∧ c + d < N) &&
    decide (xBit x (b + d) = xBit x (c + d))

/-- Predicate checking that `x` begins with an even-length unary prefix `1^{2j} 0`. -/
@[expose] def pValidPrefix {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N, 2 * j + 1 < N ∧ pFirstFalse x (2 * j) = true)

/-- Predicate marking a frame-start index `b` in `x`. -/
@[expose] def pIsStart {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && (pFirstFalse x (b - 1) || pIsTerm x (b - 1))

/-- Predicate checking that at least one frame terminator occurs before `N - 1`. -/
@[expose] def pTwoOrMore {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N - 1, pIsTerm x j = true)

/-- Threshold predicate checking `c ≤ ∑_{j < b} (pIsTerm x j).toNat`. -/
@[expose] def pCountGe {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c ≤ N) && decide (c ≤ ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

/-- Predicate checking that `(b, c)` bounds a minimal frame in `x`. -/
@[expose] def pIsFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsStart x b && pIsTerm x c &&
    decide (∀ r, b ≤ r → r < c → pIsTerm x r = false)

/-- Predicate checking positive-integer payload invariants on frame `(b, c)`. -/
@[expose] def pGoodData {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0) &&
    !xBit x (b + 1) && xBit x (c - 1)

/-- Predicate checking that frame `(b, c)` strictly beats frame starting at `a` at bit `d`. -/
@[expose] def pWinsAt {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧
    a + (c - b) < N) &&
    !xBit x (a + d) && xBit x (b + d) &&
    decide (∀ δ' < c - b, d < δ' → δ' % 2 = 1 → xBit x (a + δ') = xBit x (b + δ'))

/-- Predicate checking that equal-length frame `(c, d)` strictly beats frame starting at `b`. -/
@[expose] def pSameLenBeats {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N) &&
    decide (∃ δ < d - c, 3 ≤ δ ∧ δ % 2 = 1 ∧ pWinsAt x b c d δ = true)

/-- Predicate checking whether some frame in `x` has length `b`. -/
@[expose] def pLenExists {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, 1 ≤ s ∧ s + b < N ∧ pIsFrame x s (s + b) = true)

/-- Predicate detecting malformed frames `(b, c)` in `x`. -/
@[expose] def pBadFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  if b = c then decide (1 ≤ b ∧ b < N) && pIsStart x b && pIsTerm x b
  else decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pGoodData x b c

/-- Predicate checking whether some frame in `x` has length at least `b`. -/
@[expose] def pLenGe {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b ≤ N) && decide (∃ d < N, b ≤ d ∧ pLenExists x d = true)

/-- Predicate checking that start `b` is either `c`, `0`, not a matching frame, or beaten by
`(c, d)`. -/
@[expose] def pBeatsOrNotFrame {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N) &&
    (decide (b = c) || decide (b = 0) ||
      (if b + (d - c) < N then !pIsFrame x b (b + (d - c)) || pSameLenBeats x b c d else true))

/-- Equality test `c = ∑_{j < b} (pIsTerm x j).toNat`. -/
@[expose] def pCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c < N) && decide (c = ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

/-- Predicate detecting any malformed frame starting at `b`. -/
@[expose] def pBadAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrame x b p = true)

/-- Predicate checking that frame `(b, c)` beats all other equal-length frames. -/
@[expose] def pAllSameLenBeats {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && decide (∀ s' < N, pBeatsOrNotFrame x s' b c = true)

/-- Predicate checking equality of frame `(b, c)`'s integer magnitude with `B`. -/
@[expose] def pEqB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)) &&
    decide (∀ j < B.size, xBit x (b + 3 + 2 * j) = B.testBit j)

/-- Predicate detecting any malformed frame anywhere in `x`. -/
@[expose] def pAnyBad {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadAtS x s = true)

/-- Predicate checking that `(b, c)` is the unique strictly maximum frame in `x`. -/
@[expose] def pStrictMax {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLenGe x (c - b + 1) &&
    pAllSameLenBeats x b c

/-- Predicate checking that frame `(b, c)` is strictly less than `B` at bit `d`. -/
@[expose] def pLtBAt (B : ℕ) {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧ d < B.size ∧
    B.testBit d = true) &&
    !xBit x (b + 3 + 2 * d) &&
    decide (∀ j < B.size - d, 1 ≤ j → xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))

/-- Predicate checking whether `b` starts the strictly maximum frame. -/
@[expose] def pStrictMaxAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && decide (∃ p < N, pStrictMax x b p = true)

/-- Predicate checking whether `b` ends the strictly maximum frame. -/
@[expose] def pMaxTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, pStrictMax x s b = true)

/-- Predicate checking whether frame `(b, c)` encodes an integer `≤ B`. -/
@[expose] def pLeB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) &&
    (decide (c - b < 2 * (B.size + 1)) ||
      (decide (c - b = 2 * (B.size + 1)) &&
        (pEqB B x b c || decide (∃ i < B.size, pLtBAt B x b c i = true))))

/-- Predicate checking existence of a strictly maximum frame in `x`. -/
@[expose] def pUniqueMax {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pStrictMaxAtS x s = true)

/-- Core validity predicate for `encProd encUnary encIntList` inputs. -/
@[expose] def pValidCore {N : ℕ} (x : BitString N) : Bool :=
  pValidPrefix x && (decide (0 < N) && pIsTerm x (N - 1)) && pTwoOrMore x && !pAnyBad x &&
    pUniqueMax x

/-- Predicate detecting a frame `(b, c)` violating the upper bound `B`. -/
@[expose] def pBadFrameB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLeB B x b c

/-- Predicate checking that `b` ends the unique maximum frame and has `c` terminators before it. -/
@[expose] def pMaxTermCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < N ∧ c < N) && pMaxTerm x b && pCountEq x b c

/-- Predicate checking whether entry index `b` holds the unique maximum. -/
@[expose] def pIndicatorMaxHit {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pMaxTermCountEq x p b = true)

/-- Predicate detecting a bound violation starting at `b`. -/
@[expose] def pBadBAtS (B : ℕ) {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrameB B x b p = true)

/-- Payload predicate for `MaxTCQuery.shape` and `MaxTCQuery.shapeB`. -/
@[expose] def pShapeQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b + 1)

/-- Payload predicate for `MaxTCQuery.indicatorLen`. -/
@[expose] def pIndicatorLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1)

/-- Payload predicate for `MaxTCQuery.indicatorBit`. -/
@[expose] def pIndicatorBitQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1) &&
    if b % 17 = 7 then pIndicatorMaxHit x (b / 17) else decide (delimit2BitNat (b % 17) = 1)

/-- Cell predicate for bounded-entry parameter bit queries. -/
@[expose] def pBoundedBitCell {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
    2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
    a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) &&
    pIsFrame x b c && pCountEq x b d &&
    let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
    if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
    else if off < 2 * (c - b + 1) + 2 then true else false

/-- Predicate detecting any entry exceeding `B` in `x`. -/
@[expose] def pAnyBadB (B : ℕ) {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadBAtS B x s = true)

/-- Payload predicate for `MaxTCQuery.boundedLen`. -/
@[expose] def pBoundedLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) &&
    decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat)

/-- Cell predicate for simplex barycenter initialization bit queries at query index `k` and
entry count `m`. -/
@[expose] def pInitBitCell {N : ℕ} (x : BitString N) (k m : ℕ) : Bool :=
  decide (2 * k + 1 < N ∧ 0 < m ∧ m < N ∧ k < m * (2 * m.size + 11) ∧
    invRatBit m (k % (2 * m.size + 11)) = true) && pFirstFalse x (2 * k) && pCountEq x N m

/-- Cell predicate for simplex barycenter initialization length queries at query index `k` and
entry count `m`. -/
@[expose] def pInitLenCell {N : ℕ} (x : BitString N) (k m : ℕ) : Bool :=
  decide (2 * k + 1 < N ∧ 0 < m ∧ m < N ∧ k < m * (2 * m.size + 11)) &&
    pFirstFalse x (2 * k) && pCountEq x N m

/-- Semantic value of gate `(l, a, b, c, d)` in `maxTC q` on input `x`. -/
@[expose] def evalL (q : MaxTCQuery) (l N : ℕ) (x : BitString N) (a b c d : ℕ) : Bool :=
  match l with
  | 0 => if a = 0 then true else if a = 1 then false
    else if a = 2 ∧ b < N then !xBit x b else false
  | 1 =>
    if a = 0 ∧ b < N then pFirstFalse x b
    else if a = 1 ∧ b < c ∧ c < N ∧ (c - b) % 2 = 1 then pTermSpan x b c
    else if a = 2 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      xBit x (b + d) && xBit x (c + d)
    else if a = 3 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      !xBit x (b + d) && !xBit x (c + d)
    else false
  | 2 => if a = 0 ∧ b < N then pIsTerm x b else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      pEqBit x b c d else if a = 2 then pValidPrefix x else false
  | 3 =>
    if a = 0 ∧ b < N then !pIsTerm x b else if a = 1 ∧ 1 ≤ b ∧ b < N then pIsStart x b
    else if a = 2 then pTwoOrMore x
    else if a = 3 ∧ b ≤ N ∧ c ≤ N then pCountGe x b c else false
  | 4 =>
    if a = 0 ∧ 1 ≤ b ∧ b < c ∧ c < N then pIsFrame x b c
    else if a = 1 ∧ b ≤ N ∧ c ≤ N then !pCountGe x b c
    else if a = 2 ∧ 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0 then pGoodData x b c
    else false
  | 5 => pWinsAt x a b c d
  | 6 =>
    if a = 0 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N then
      pSameLenBeats x b c d
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pIsFrame x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pGoodData x b c
    else if a = 3 ∧ b < N then pLenExists x b else false
  | 7 =>
    if a = 0 ∧ 1 ≤ b ∧ b ≤ c ∧ c < N then pBadFrame x b c
    else if a = 1 ∧ b ≤ N then pLenGe x b
    else if a = 2 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N then pBeatsOrNotFrame x b c d
    else if a = 3 ∧ b ≤ N ∧ c < N then pCountEq x b c else false
  | 8 =>
    if a = 0 ∧ b < N then pBadAtS x b else if a = 1 ∧ b ≤ N then !pLenGe x b
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then pAllSameLenBeats x b c
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pEqB B x b c | none => false
    else false
  | 9 =>
    if a = 0 then pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then pStrictMax x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLtBAt B x b c d | none => false
    else false
  | 10 =>
    if a = 0 then !pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < N then pStrictMaxAtS x b
    else if a = 2 ∧ b < N then pMaxTerm x b
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLeB B x b c | none => false
    else false
  | 11 =>
    if a = 0 then pUniqueMax x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => !pLeB B x b c | none => true
    else if a = 2 ∧ b < N ∧ c < N then pMaxTermCountEq x b c else false
  | 12 =>
    if a = 0 then pValidCore x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pBadFrameB B x b c | none => pIsFrame x b c
    else if a = 2 ∧ b < N then pIndicatorMaxHit x b else false
  | 13 =>
    if a = 0 ∧ b < N then
      match q.bound? with
      | some B => pBadBAtS B x b
      | none => decide (∃ p < N, pIsFrame x b p = true)
    else if a = 1 ∧ 2 * b + 1 < N then pShapeQ x b
    else if a = 2 ∧ 2 * b + 1 < N then pIndicatorLenQ x b
    else if a = 3 ∧ 2 * b + 1 < N then pIndicatorBitQ x b else false
  | 14 => pBoundedBitCell x a b c d
  | 15 =>
    if a = 0 then
      match q.bound? with
      | some B => pAnyBadB B x
      | none => decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 then decide (∃ k < N, pShapeQ x k = true)
    else if a = 2 then decide (∃ k < N, pIndicatorLenQ x k = true)
    else if a = 3 then decide (∃ k < N, pIndicatorBitQ x k = true) else false
  | 16 =>
    if a = 0 then
      match q.bound? with
      | some B => !pAnyBadB B x
      | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      decide (∃ t < N, pBoundedBitCell x b c d t = true)
    else if a = 2 ∧ 2 * b + 1 < N then pBoundedLenQ x b else false
  | 17 =>
    if a = 0 then
      pValidCore x &&
        match q.bound? with
        | some B => !pAnyBadB B x
        | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N then
      decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b c p t = true) = true)
    else if a = 2 then decide (∃ k < N, pBoundedLenQ x k = true) else false
  | 18 =>
    if a = 0 ∧ b < N then
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else if a = 1 then pInitBitCell x b c
    else if a = 2 then pInitLenCell x b c
    else false
  | 19 =>
    if a = 0 ∧ 2 * b + 1 < N then
      pFirstFalse x (2 * b) &&
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else if a = 1 ∧ b < N then decide (∃ m < N, pInitBitCell x b m = true)
    else if a = 2 ∧ b < N then decide (∃ m < N, pInitLenCell x b m = true)
    else false
  | 20 =>
    if a = 0 then
      decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
    else if a = 1 then decide (∃ k < N, decide (∃ m < N, pInitBitCell x k m = true) = true)
    else if a = 2 then decide (∃ k < N, decide (∃ m < N, pInitLenCell x k m = true) = true)
    else false
  | _ =>
    if a = 0 then
      let validOk :=
        match q.bound? with
        | some B => pValidCore x && !pAnyBadB B x
        | none => pValidCore x
      let payOk :=
        match q with
        | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
        | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
        | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
        | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
        | .boundedBit _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
            decide (∃ s < N, decide (∃ p < N,
              decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
        | .initBit | .boundedInitBit _ =>
          decide (∃ k < N, decide (∃ m < N, pInitBitCell x k m = true) = true)
        | .initLen | .boundedInitLen _ =>
          decide (∃ k < N, decide (∃ m < N, pInitLenCell x k m = true) = true)
      validOk && payOk
    else false

/-- Semantic wire valuation for `maxTC q` on input `x`. -/
@[expose] def maxVal (q : MaxTCQuery) (N : ℕ) (x : BitString N) (w : ℕ) : Bool :=
  if h : w < N then x ⟨w, h⟩
  else
    let g := w - N
    evalL q (layerIdx g N) N x (coordA g N) (coordB g N) (coordC g N) (coordD g N)

/-- Wire valuation on an input wire `i < N`. -/
theorem maxVal_lt {q : MaxTCQuery} {N : ℕ} {x : BitString N} {i : ℕ} (hi : i < N) :
    maxVal q N x i = xBit x i := by
  simp [maxVal, xBit, hi]

/-- Wire valuation on a packed gate wire `wire4 N l a b c d`. -/
theorem maxVal_wire4 (q : MaxTCQuery) {N l a b c d : ℕ} (x : BitString N)
    (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    maxVal q N x (wire4 N l a b c d) = evalL q l N x a b c d := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hp : pack4 N a b c d < stride4 N := pack4_lt_stride4 ha hb hc hd
  have hu := unpack4_pack4 (d := d) ha hb hc
  have hge : ¬ wire4 N l a b c d < N := by dsimp [wire4]; omega
  have hsub : wire4 N l a b c d - N = l * stride4 N + pack4 N a b c d := by dsimp [wire4]; omega
  have hdiv : (l * stride4 N + pack4 N a b c d) / stride4 N = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod : (l * stride4 N + pack4 N a b c d) % stride4 N = pack4 N a b c d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [maxVal, hge, ↓reduceDIte, hsub, layerIdx, coordA, coordB, coordC, coordD,
    hdiv, hmod, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-- Valuation of the constant `true` wire. -/
theorem maxVal_constTrue (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constTrueW N) = true := by
  rw [constTrueW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  rfl

/-- Valuation of the constant `false` wire. -/
theorem maxVal_constFalse (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constFalseW N) = false := by
  rw [constFalseW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  rfl

/-- Valuation of the negated input wire `negInputW N i`. -/
theorem maxVal_negInput (q : MaxTCQuery) {N i : ℕ} (x : BitString N) (hi : i < N) :
    maxVal q N x (negInputW N i) = !xBit x i := by
  rw [negInputW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp only [evalL, Nat.reduceEqDiff, true_and, hi, ↓reduceIte]

private theorem weight_countGe_split {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N)
    (f : ℕ → Bool) :
    BitString.weight (fun j : Fin (2 * N) =>
      if j.val < b then f j.val else if j.val < b + (N - c) then true else false) =
      (∑ j ∈ Finset.range b, (f j).toNat) + (N - c) := by
  rw [BitString.weight_eq_sum_toNat,
    Fin.sum_univ_eq_sum_range (fun k =>
      (if k < b then f k else if k < b + (N - c) then true else false).toNat)]
  have hsplit : 2 * N = b + (N - c) + (2 * N - (b + (N - c))) := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range b,
      (if j < b then f j else if j < b + (N - c) then true else false).toNat =
      ∑ j ∈ Finset.range b, (f j).toNat :=
    Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
  have h2 : ∑ j ∈ Finset.range (N - c),
      (if b + j < b then f (b + j) else if b + j < b + (N - c) then true else false).toNat =
      N - c := by
    calc ∑ j ∈ Finset.range (N - c), _ = ∑ _ ∈ Finset.range (N - c), 1 :=
          Finset.sum_congr rfl fun j hj => by
            have hj' := Finset.mem_range.mp hj
            simp [show ¬ b + j < b by omega, show b + j < b + (N - c) by omega]
      _ = N - c := by simp
  have h3 : ∑ j ∈ Finset.range (2 * N - (b + (N - c))),
      (if b + (N - c) + j < b then f (b + (N - c) + j) else
        if b + (N - c) + j < b + (N - c) then true else false).toNat = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [show ¬ b + (N - c) + j < b by omega, show ¬ b + (N - c) + j < b + (N - c) by omega]
  rw [h1, h2, h3, Nat.add_zero]

private theorem evalGate_op {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) {c' : ℕ} (hc : L.opCode N a b c d = c') :
    Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) =
      Unbounded.extInterpretation majority (extOpOfCode c')
        (fun j => maxVal q N x (L.wire N a b c d j.val)) := by
  change Unbounded.extInterpretation majority (extOpOfCode (L.opCode N a b c d))
      (fun j => maxVal q N x (L.wire N a b c d j.val)) = _
  rw [hc]

/-- Evaluation helper for a `0`-ary disjunction gate. -/
theorem evalGate_or0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 0) :
    false = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or]
  exact (decide_eq_false fun ⟨j, _⟩ => Nat.not_lt_zero _ j.isLt).symm

/-- Evaluation helper for a `0`-ary conjunction gate. -/
theorem evalGate_and0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 0) :
    true = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and]
  exact (decide_eq_true fun j => absurd j.isLt (Nat.not_lt_zero _)).symm

/-- Evaluation helper for a unary negation gate. -/
theorem evalGate_not {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opNot) :
    (!maxVal q N x (L.wire N a b c d 0)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_zero, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_not]
  rfl

/-- Evaluation helper for a `2`-ary conjunction gate. -/
theorem evalGate_and2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 2) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp [Fin.forall_fin_two]

private theorem evalGate_or2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 2) :
    (maxVal q N x (L.wire N a b c d 0) || maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp [Fin.exists_fin_two]

/-- Evaluation helper for a `3`-ary conjunction gate. -/
theorem evalGate_and3 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 3) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

/-- Evaluation helper for a `5`-ary conjunction gate. -/
theorem evalGate_and5 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 5) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2) && maxVal q N x (L.wire N a b c d 3) &&
      maxVal q N x (L.wire N a b c d 4)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩⟩

/-- Evaluation helper for an `M`-ary existential disjunction gate. -/
theorem evalGate_or_exists {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opOr M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∃ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, hp⟩ => ⟨⟨j, hj⟩, (hw j hj).trans hp⟩,
    fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hw j.val j.isLt).symm.trans hj⟩⟩

/-- Evaluation helper for an `M`-ary universal conjunction gate. -/
theorem evalGate_and_forall {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opAnd M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∀ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h j => (hw j.val j.isLt).trans (h j.val j.isLt),
    fun h j hj => (hw j hj).symm.trans (h ⟨j, hj⟩)⟩

/-- Shared evaluation helper when `evalL` is `false` and `L.opCode` is `opOr 0`. -/
theorem evalGate_false {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (heval : evalL q l N x a b c d = false)
    (hop : L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) :=
  heval.trans (evalGate_or0 L x q hop)

/-- Guarded gate-evaluation helper for a branch where `evalL` reduces to `if P then v else false`
and `L.opCode` reduces to `if P then c' else opOr 0`. -/
theorem evalGate_ite {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hl : getLayer q l = ⟨l, L⟩)
    (P : Prop) [Decidable P] (v : Bool) (c' : ℕ)
    (heval : evalL q l N x a b c d = if P then v else false)
    (hop : L.opCode N a b c d = if P then c' else opOr 0)
    (hpos : P → L.opCode N a b c d = c' →
      v = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ k, GateLayer k).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ k, GateLayer k).2.wire N a b c d j.val))) :
    evalL q l N x a b c d =
      Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rw [hl, heval]
  by_cases hP : P
  · rw [ite_eq_left hP]
    exact hpos hP (hop.trans (ite_eq_left hP))
  · rw [ite_eq_right hP]
    exact evalGate_or0 L x q (hop.trans (ite_eq_right hP))

/-- Three-branch coordinate-`a` dispatch helper for `evalL`. -/
theorem evalL_cases3 {l : ℕ} (L : GateLayer l) (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hl : getLayer q l = ⟨l, L⟩)
    (h0 : evalL q l N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 0 b c d j.val)))
    (h1 : evalL q l N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 1 b c d j.val)))
    (h2 : evalL q l N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 2 b c d j.val)))
    (heval : a ≠ 0 → a ≠ 1 → a ≠ 2 → evalL q l N x a b c d = false)
    (hop : a ≠ 0 → a ≠ 1 → a ≠ 2 → L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h0
  rcases eq_or_ne a 1 with rfl | ha1
  · exact h1
  rcases eq_or_ne a 2 with rfl | ha2
  · exact h2
  rw [hl]
  exact evalGate_false L x q (heval ha0 ha1 ha2) (hop ha0 ha1 ha2)

/-- Four-branch coordinate-`a` dispatch helper for `evalL`. -/
theorem evalL_cases4 {l : ℕ} (L : GateLayer l) (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hl : getLayer q l = ⟨l, L⟩)
    (h0 : evalL q l N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 0 b c d j.val)))
    (h1 : evalL q l N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 1 b c d j.val)))
    (h2 : evalL q l N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 2 b c d j.val)))
    (h3 : evalL q l N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 3 b c d j.val)))
    (heval : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → evalL q l N x a b c d = false)
    (hop : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h0
  rcases eq_or_ne a 1 with rfl | ha1
  · exact h1
  rcases eq_or_ne a 2 with rfl | ha2
  · exact h2
  rcases eq_or_ne a 3 with rfl | ha3
  · exact h3
  rw [hl]
  exact evalGate_false L x q (heval ha0 ha1 ha2 ha3) (hop ha0 ha1 ha2 ha3)

/-- Layer `0` semantic gate evaluation. -/
theorem evalL_0 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 0 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 0).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 0).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [getLayer_0, ← evalGate_and0 layer0 x q (by simp [layer0])]
    simp only [evalL, ↓reduceIte]
  rcases eq_or_ne a 1 with rfl | h1
  · rw [getLayer_0, ← evalGate_or0 layer0 x q (by simp [layer0])]
    simp only [evalL, Nat.reduceEqDiff, ↓reduceIte]
  exact evalGate_ite layer0 x q (getLayer_0 q) (a = 2 ∧ b < N) (!xBit x b) opNot
    (by simp only [evalL, h0, h1, ↓reduceIte])
    (by simp only [layer0, h0, h1, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])
    fun ⟨_, hb⟩ hop => by
      rw [← evalGate_not layer0 x q hop]
      simp only [layer0, maxVal_lt hb]

private theorem pTermSpan_iff_forall {N b c : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N) (hpar : (c - b) % 2 = 1) :
    pTermSpan x b c = decide (∀ j < c - b + 1,
      (if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pTermSpan, hbc, hcN, hpar, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_,
    fun h => ⟨⟨by simpa using h 0 (by omega), ?_⟩, ?_⟩⟩
  · by_cases h0 : j = 0
    · simpa [h0] using h1
    · by_cases hjc : j < c - b
      · simpa [h0, hjc] using h3 (b + j) (by omega) (by omega)
      · simpa [h0, hjc] using h2
  · simpa [show c - b ≠ 0 by omega] using h (c - b) (by omega)
  · exact fun r hbr hrc => by
      simpa [show r - b ≠ 0 by omega, show r - b < c - b by omega,
        show b + (r - b) = r by omega] using h (r - b) (by omega)

private theorem evalL_1_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer1 x q (getLayer_1 q) (b < N) (pFirstFalse x b) (opAnd (b + 1))
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer1, decide_eq_true_eq, ↓reduceIte]) fun hb hop => by
      rw [← evalGate_and_forall layer1 x q (b + 1) hop
          (fun j => if j < b then xBit x j else !xBit x b)
          fun j _ => by
            dsimp only [layer1]
            by_cases hjb : j < b
            · simp only [decide_eq_true_eq, hjb, ↓reduceIte]
              exact maxVal_lt (hjb.trans hb)
            · simp only [decide_eq_true_eq, hjb, ↓reduceIte]
              exact maxVal_negInput q x hb,
        Bool.eq_iff_iff]
      simp only [pFirstFalse, hb, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      refine ⟨fun ⟨hx, hr⟩ j hj => ?_, fun h => ⟨by simpa using h b (by omega),
        fun r hr => by simpa [hr] using h r (by omega)⟩⟩
      by_cases hjb : j < b
      · simpa [hjb] using hr j hjb
      · simp [hjb, hx]

private theorem evalL_1_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer1 x q (getLayer_1 q) (b < c ∧ c < N ∧ (c - b) % 2 = 1) (pTermSpan x b c)
    (opAnd (c - b + 1))
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer1, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
      ↓reduceIte])
    fun ⟨hbc, hcN, hpar⟩ hop => by
      rw [← evalGate_and_forall layer1 x q (c - b + 1) hop
          (fun j => if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c)
          fun j _ => by
            dsimp only [layer1]
            by_cases hj0 : j = 0
            · simp only [Nat.reduceEqDiff, decide_eq_true_eq, hj0, ↓reduceIte]
              exact maxVal_negInput q x (hbc.trans hcN)
            · by_cases hjc : j < c - b
              · simp only [Nat.reduceEqDiff, decide_eq_true_eq, hj0, hjc, ↓reduceIte]
                exact maxVal_lt (by omega)
              · simp only [Nat.reduceEqDiff, decide_eq_true_eq, hj0, hjc, ↓reduceIte]
                exact maxVal_negInput q x hcN]
      exact pTermSpan_iff_forall x hbc hcN hpar

private theorem evalL_1_a23 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (h0 : a ≠ 0) (h1 : a ≠ 1) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) :=
  evalGate_ite layer1 x q (getLayer_1 q)
    ((a = 2 ∨ a = 3) ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N)
    (if a = 2 then xBit x (b + d) && xBit x (c + d) else !xBit x (b + d) && !xBit x (c + d))
    (opAnd 2)
    (by
      simp only [evalL, h0, h1, false_and, ↓reduceIte]
      by_cases ha2 : a = 2
      · subst ha2
        simp only [Nat.reduceEqDiff, false_and, true_and, true_or, ↓reduceIte]
      · by_cases ha3 : a = 3
        · subst ha3
          simp only [Nat.reduceEqDiff, false_and, true_and, or_true, ↓reduceIte]
        · simp only [ha2, ha3, false_and, or_self, ↓reduceIte])
    (by simp only [layer1, h0, h1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      and_assoc, ↓reduceIte])
    fun ⟨ha, _, _, hbd, hcd⟩ hop => by
      rw [← evalGate_and2 layer1 x q hop]
      rcases ha with rfl | rfl <;>
        simp [layer1, maxVal_lt hbd, maxVal_lt hcd, maxVal_negInput q x hbd,
          maxVal_negInput q x hcd]

/-- Layer `1` semantic gate evaluation. -/
theorem evalL_1 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_1_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_1_a1 q x
  exact evalL_1_a23 q x h0 h1

private theorem evalL_2_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer2 x q (getLayer_2 q) (b < N) (pIsTerm x b) (opOr b)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer2, decide_eq_true_eq, ↓reduceIte]) fun hb hop => by
      rw [← evalGate_or_exists layer2 x q b hop (fun r => pTermSpan x r b) fun r hr => by
            dsimp only [layer2]
            rw [ite_eq_left (by decide),
              maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
            simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hr, hb, ↓reduceIte, pTermSpan,
              Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            tauto]
      simp only [pIsTerm, hb, decide_true, Bool.true_and]

private theorem evalL_2_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer2 x q (getLayer_2 q) (b < N ∧ c < N ∧ d < N) (pEqBit x b c d) (opOr 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer2, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
      ↓reduceIte])
    fun ⟨hb, hc, hd⟩ hop => by
      rw [← evalGate_or2 layer2 x q hop]
      simp only [layer2, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      by_cases hbd : b + d < N <;> by_cases hcd : c + d < N <;>
        simp [evalL, pEqBit, hb, hc, hd, hbd, hcd]
      cases xBit x (b + d) <;> cases xBit x (c + d) <;> rfl

private theorem evalL_2_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 2 b c d j.val)) := by
  rw [getLayer_2, ← evalGate_or_exists layer2 x q N (by simp [layer2])
      (fun j => decide (2 * j + 1 < N) && pFirstFalse x (2 * j))
      fun j _ => by
        dsimp only [layer2]
        by_cases h2j : 2 * j + 1 < N
        · simp only [Nat.reduceEqDiff, decide_eq_true_eq, h2j, ↓reduceIte, decide_true,
            Bool.true_and]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp only [evalL, true_and, show 2 * j < N by omega, ↓reduceIte]
        · simp only [Nat.reduceEqDiff, h2j, decide_false, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, maxVal_constFalse]]
  simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, pValidPrefix,
    Bool.and_eq_true, decide_eq_true_eq]

/-- Layer `2` semantic gate evaluation. -/
theorem evalL_2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 2 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N a b c d j.val)) :=
  evalL_cases3 layer2 q x (getLayer_2 q) (evalL_2_a0 q x) (evalL_2_a1 q x) (evalL_2_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer2, h0, h1, h2])

private theorem evalL_3_a3_wire (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b ≤ N) :
    (fun j : Fin (2 * N) => maxVal q N x (layer3.wire N 3 b c d j.val)) =
      fun j : Fin (2 * N) =>
        if j.val < b then pIsTerm x j.val else if j.val < b + (N - c) then true else false :=
  funext fun j => by
    simp only [layer3, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
    by_cases hj1 : j.val < b
    · simp only [hj1, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, true_and, hj1.trans_le hb, ↓reduceIte]
    · by_cases hj2 : j.val < b + (N - c)
      · simp only [hj1, hj2, ↓reduceIte, maxVal_constTrue]
      · simp only [hj1, hj2, ↓reduceIte, maxVal_constFalse]

private theorem evalL_3_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 3 b c d j.val)) :=
  evalGate_ite layer3 x q (getLayer_3 q) (b ≤ N ∧ c ≤ N) (pCountGe x b c) (opGate (2 * N))
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer3, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff,
      ↓reduceIte])
    fun ⟨hb, hc⟩ hop => by
      rw [Bool.eq_iff_iff, evalGate_op layer3 x q hop, extOpOfCode_gate,
        Unbounded.extInterpretation_gate, majority_eq_true_iff,
        evalL_3_a3_wire q x hb, weight_countGe_split hb hc]
      simp only [pCountGe, hb, hc, and_self, decide_true, Bool.true_and,
        decide_eq_true_eq, show (2 * N + 1) / 2 = N by omega]
      omega

private theorem evalL_3_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 2 b c d j.val)) := by
  rw [getLayer_3, ← evalGate_or_exists layer3 x q (N - 1) (by simp [layer3]) (fun j => pIsTerm x j)
      fun j hj => by
        simp only [layer3, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, true_and, show j < N by omega, ↓reduceIte]]
  simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, pTwoOrMore]

private theorem evalL_3_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer3 x q (getLayer_3 q) (b < N) (!pIsTerm x b) opNot
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer3, decide_eq_true_eq, ↓reduceIte]) fun hb hop => by
      rw [← evalGate_not layer3 x q hop]
      dsimp only [layer3]
      rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, true_and, hb, ↓reduceIte]

private theorem evalL_3_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer3 x q (getLayer_3 q) (1 ≤ b ∧ b < N) (pIsStart x b) (opOr 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer3, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, ↓reduceIte])
    fun ⟨hb0, hbN⟩ hop => by
      rw [← evalGate_or2 layer3 x q hop]
      simp only [layer3, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, hb0, hbN, show b - 1 < N by omega, and_self, ↓reduceIte,
        pIsStart, decide_true, Bool.true_and]

/-- Layer `3` semantic gate evaluation. -/
theorem evalL_3 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 3 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N a b c d j.val)) :=
  evalL_cases4 layer3 q x (getLayer_3 q) (evalL_3_a0 q x) (evalL_3_a1 q x)
    (evalL_3_a2 q x) (evalL_3_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer3, h0, h1, h2, h3])

private theorem pIsFrame_iff_forall {N b c : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) :
    pIsFrame x b c = decide (∀ j < c - b + 2,
      (if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
       else !pIsTerm x (b + (j - 2))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pIsFrame, hb0, hbc, hcN, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨hs, ht⟩, hnone⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun r hbr hrc => ?_⟩⟩
  · by_cases hj0 : j = 0
    · simpa [hj0] using hs
    · by_cases hj1 : j = 1
      · simpa [hj0, hj1] using ht
      · simpa [hj0, hj1] using hnone (b + (j - 2)) (by omega) (by omega)
  · simpa [show r - b + 2 ≠ 0 by omega, show r - b + 2 ≠ 1 by omega,
      show b + (r - b) = r by omega] using h (r - b + 2) (by omega)

private theorem evalL_4_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer4 x q (getLayer_4 q) (1 ≤ b ∧ b < c ∧ c < N) (pIsFrame x b c)
    (opAnd (c - b + 2))
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer4, Bool.and_eq_true, decide_eq_true_eq, Nat.pos_iff_ne_zero,
      ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_and_forall layer4 x q (c - b + 2) hop
          (fun j => if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
            else !pIsTerm x (b + (j - 2)))
          fun j hj => by
            dsimp only [layer4]
            by_cases hj0 : j = 0
            · simp only [hj0, decide_eq_true_eq, ↓reduceIte]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
              simp only [evalL, Nat.reduceEqDiff, false_and, hb0, hbc.trans hcN,
                and_self, ↓reduceIte]
            · by_cases hj1 : j = 1
              · simp only [hj1, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
                rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
                simp only [evalL, true_and, hcN, ↓reduceIte]
              · simp only [hj0, hj1, decide_eq_true_eq, ↓reduceIte]
                rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
                simp only [evalL, true_and, show b + (j - 2) < N by omega, ↓reduceIte]]
      exact pIsFrame_iff_forall x hb0 hbc hcN

private theorem evalL_4_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer4 x q (getLayer_4 q) (b ≤ N ∧ c ≤ N) (!pCountGe x b c) opNot
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer4, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff,
      ↓reduceIte])
    fun ⟨hb, hc⟩ hop => by
      rw [← evalGate_not layer4 x q hop]
      simp only [layer4, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, hb, hc, and_self, ↓reduceIte]

private theorem evalL_4_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 2 b c d j.val)) :=
  evalGate_ite layer4 x q (getLayer_4 q) (1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0)
    (pGoodData x b c) (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by
      simp only [layer4, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
      exact if_congr (by omega) rfl rfl)
    fun ⟨hb0, hbc, hcN, hpar⟩ hop => by
      rw [← evalGate_and2 layer4 x q hop]
      simp only [layer4, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_negInput q x (by omega), maxVal_lt (by omega)]
      simp only [pGoodData, hb0, hbc, hcN, hpar, and_self, decide_true, Bool.true_and]

/-- Layer `4` semantic gate evaluation. -/
theorem evalL_4 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 4 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N a b c d j.val)) :=
  evalL_cases3 layer4 q x (getLayer_4 q) (evalL_4_a0 q x) (evalL_4_a1 q x) (evalL_4_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer4, h0, h1, h2])

private theorem pWinsAt_iff_forall {N a b c d : ℕ} (x : BitString N)
    (ha : a < N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hd3 : 3 ≤ d) (hdc : d < c - b) (hpar : d % 2 = 1) (hac : a + (c - b) < N) :
    pWinsAt x a b c d = decide (∀ j < c - b - d + 2,
      (if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
       else if d + (j - 1) < c - b ∧ (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1))
       else true) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pWinsAt, ha, hb0, hbc, hcN, hd3, hdc, hpar, hac, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun δ' h1 h2 h3 => ?_⟩⟩
  · by_cases hj0 : j = 0
    · simpa [hj0] using h1
    · by_cases hj1 : j = 1
      · simpa [hj0, hj1] using h2
      · by_cases hd' : d + (j - 1) < c - b ∧ (d + (j - 1)) % 2 = 1
        · simp only [hj0, hj1, hd', ↓reduceIte, pEqBit, ha, hbc.trans hcN,
            show d + (j - 1) < N by omega, show a + (d + (j - 1)) < N by omega,
            show b + (d + (j - 1)) < N by omega, and_self, decide_true, Bool.true_and,
            decide_eq_true_eq]
          exact h3 _ hd'.1 (by omega) hd'.2
        · simp [hj0, hj1, hd']
  · have hj := h (δ' - d + 1) (by omega)
    simp only [show δ' - d + 1 ≠ 0 by omega, ↓reduceIte, show δ' - d + 1 ≠ 1 by omega,
      show δ' - d + 1 - 1 = δ' - d by omega, show d + (δ' - d) = δ' by omega, h1, h3, and_self,
      pEqBit, ha, hbc.trans hcN, show δ' < N by omega, show a + δ' < N by omega,
      show b + δ' < N by omega, decide_true, Bool.true_and, decide_eq_true_eq] at hj
    exact hj

/-- Layer `5` semantic gate evaluation. -/
theorem evalL_5 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 5).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) :=
  evalGate_ite layer5 x q (getLayer_5 q)
    (a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N)
    (pWinsAt x a b c d) (opAnd ((c - b - d) + 2))
    (by
      rw [Bool.eq_iff_iff]
      simp only [evalL, pWinsAt, Bool.ite_false_right_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto)
    (by
      simp only [layer5, Bool.and_eq_true, decide_eq_true_eq]
      exact if_congr (by omega) rfl rfl)
    fun ⟨ha, hb0, hbc, hcN, hd3, hdc, hpar, hac⟩ hop => by
      rw [← evalGate_and_forall layer5 x q (c - b - d + 2) hop
          (fun j => if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
            else if d + (j - 1) < c - b ∧ (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1))
            else true)
          fun j hj => by
            dsimp only [layer5]
            by_cases hj0 : j = 0
            · simp only [hj0, decide_eq_true_eq, ↓reduceIte]
              exact maxVal_negInput q x (by omega)
            · by_cases hj1 : j = 1
              · simp only [hj1, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
                exact maxVal_lt (by omega)
              · by_cases hd' : d + (j - 1) < c - b ∧ (d + (j - 1)) % 2 = 1
                · simp only [hj0, hj1, hd', decide_eq_true_eq, Bool.and_eq_true, and_self,
                    ↓reduceIte]
                  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
                  simp only [evalL, Nat.reduceEqDiff, false_and, ha, hbc.trans hcN,
                    show d + (j - 1) < N by omega, and_self, ↓reduceIte]
                · simp only [hj0, hj1, Bool.and_eq_true, decide_eq_true_eq, hd', ↓reduceIte,
                    maxVal_constTrue]]
      exact pWinsAt_iff_forall x ha hb0 hbc hcN hd3 hdc hpar hac

private theorem evalL_6_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer6 x q (getLayer_6 q)
    (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N)
    (pSameLenBeats x b c d) (opOr (d - c))
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer6, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hbN, hc0, hcd, hdN, hbc, hbd⟩ hop => by
      rw [← evalGate_or_exists layer6 x q (d - c) hop
          (fun δ => decide (3 ≤ δ ∧ δ % 2 = 1) && pWinsAt x b c d δ) fun δ hdl => by
            dsimp only [layer6]
            by_cases hδ : 3 ≤ δ ∧ δ % 2 = 1
            · simp only [show 2 < δ by omega, hδ.2, hδ.1, and_self, ↓reduceIte, decide_true,
                Bool.true_and]
              exact maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)
            · simp only [decide_eq_true_eq, Bool.and_eq_true,
                show ¬ (2 < δ ∧ δ % 2 = 1) by omega, hδ, decide_false, ↓reduceIte,
                Bool.false_and, maxVal_constFalse]]
      simp only [pSameLenBeats, hbN, hc0, hcd, hdN, hbc, hbd, ne_eq, not_false_eq_true,
        and_self, decide_true, Bool.true_and]
      congr 1
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem evalL_6_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 3 b c d j.val)) :=
  evalGate_ite layer6 x q (getLayer_6 q) (b < N) (pLenExists x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer6, Nat.reduceEqDiff, Bool.or_eq_true, decide_eq_true_eq, or_self,
      ↓reduceIte])
    fun hbN hop => by
      rw [← evalGate_or_exists layer6 x q N hop
          (fun s => decide (1 ≤ s ∧ s + b < N) && pIsFrame x s (s + b)) fun s hs => by
            dsimp only [layer6]
            by_cases hs' : 1 ≤ s ∧ s + b < N
            · simp only [Nat.reduceEqDiff, decide_eq_true_eq, Nat.pos_iff_ne_zero,
                ← Nat.one_le_iff_ne_zero, hs', and_self, decide_true, Bool.true_and, ↓reduceIte]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
              simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pIsFrame,
                Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              tauto
            · simp only [Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
                Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, hs', decide_false,
                Bool.false_eq_true, ↓reduceIte, Bool.false_and, maxVal_constFalse]]
      simp only [pLenExists, hbN, decide_true, Bool.true_and]
      congr 1
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem evalL_6_a12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 6 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N a b c d j.val)) :=
  evalGate_ite layer6 x q (getLayer_6 q) (1 ≤ b ∧ b < c ∧ c < N)
    (if a = 1 then !pIsFrame x b c else !pGoodData x b c) opNot
    (by rcases ha with rfl | rfl <;>
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by rcases ha with rfl | rfl <;>
      simp only [layer6, Nat.reduceEqDiff, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, true_or, or_true, Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero,
        and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_not layer6 x q hop]
      rcases ha with rfl | rfl <;>
        (simp only [layer6, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
         rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
         simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hb0, hbc, hcN, and_self,
           ↓reduceIte])
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [pGoodData, Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      tauto

/-- Layer `6` semantic gate evaluation. -/
theorem evalL_6 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 6 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N a b c d j.val)) :=
  evalL_cases4 layer6 q x (getLayer_6 q) (evalL_6_a0 q x) (evalL_6_a12 q x (Or.inl rfl))
    (evalL_6_a12 q x (Or.inr rfl)) (evalL_6_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer6, h0, h1, h2, h3])

private theorem evalL_7_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer7 x q (getLayer_7 q) (1 ≤ b ∧ b ≤ c ∧ c < N) (pBadFrame x b c) (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer7, Bool.and_eq_true, decide_eq_true_eq, Nat.pos_iff_ne_zero,
      ← Nat.one_le_iff_ne_zero, Nat.lt_succ_iff, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_and2 layer7 x q hop]
      dsimp only [layer7]
      by_cases hlt : b < c
      · simp only [hlt, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hb0, hlt, hcN, and_self,
          ↓reduceIte, pBadFrame, hlt.ne, decide_true, Bool.true_and]
      · obtain rfl : b = c := by omega
        simp only [lt_irrefl, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hb0, hcN, and_self,
          ↓reduceIte, pBadFrame, decide_true, Bool.true_and]

private theorem evalL_7_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer7 x q (getLayer_7 q) (b ≤ N) (pLenGe x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer7, Nat.reduceEqDiff, decide_eq_true_eq, Nat.lt_succ_iff, ↓reduceIte])
    fun hb hop => by
      rw [← evalGate_or_exists layer7 x q N hop
          (fun d' => decide (b ≤ d') && pLenExists x d') fun d' hd' => by
            dsimp only [layer7]
            by_cases hbd : b ≤ d'
            · simp only [Nat.reduceEqDiff, decide_eq_true_eq, Nat.lt_succ_iff, hbd, ↓reduceIte,
                decide_true, Bool.true_and]
              rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
              simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hd', ↓reduceIte]
            · simp only [Nat.reduceEqDiff, decide_eq_true_eq, Nat.lt_succ_iff,
                hbd, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
                maxVal_constFalse]]
      simp only [pLenGe, hb, decide_true, Bool.true_and]
      congr 1
      simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem evalL_7_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) :=
  evalGate_ite layer7 x q (getLayer_7 q) (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N)
    (pBeatsOrNotFrame x b c d) (opOr 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer7, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hbN, hc0, hcd, hdN⟩ hop => by
      rw [← evalGate_or2 layer7 x q hop]
      dsimp only [layer7]
      by_cases hbeq : b = c
      · subst hbeq
        simp [pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
      by_cases hb0 : b = 0
      · subst hb0
        simp [pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
      by_cases hbd : b + (d - c) < N
      · simp only [Nat.reduceEqDiff, hbeq, hb0, hbd, Bool.or_eq_true, decide_eq_true_eq,
          or_self, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hc0, hcd, hdN, hbeq, hb0,
          ne_eq, not_false_eq_true, hbd, show 1 ≤ b by omega, show b < b + (d - c) by omega,
          and_self, ↓reduceIte, pBeatsOrNotFrame, decide_true, decide_false, Bool.true_and,
          Bool.false_or]
      · simp [pBeatsOrNotFrame, hbN, hc0, hcd, hdN, hbeq, hb0, hbd,
          maxVal_constTrue, maxVal_constFalse]

private theorem evalL_7_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 3 b c d j.val)) :=
  evalGate_ite layer7 x q (getLayer_7 q) (b ≤ N ∧ c < N) (pCountEq x b c) (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer7, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff,
      ↓reduceIte])
    fun ⟨hb, hcN⟩ hop => by
      rw [← evalGate_and2 layer7 x q hop]
      simp only [layer7, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      rw [Bool.eq_iff_iff]
      simp only [evalL, Nat.reduceEqDiff, false_and, hb, hcN, hcN.le,
        show c + 1 ≤ N by omega, and_self, ↓reduceIte, pCountEq, pCountGe,
        decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      omega

/-- Layer `7` semantic gate evaluation. -/
theorem evalL_7 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 7 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N a b c d j.val)) :=
  evalL_cases4 layer7 q x (getLayer_7 q) (evalL_7_a0 q x) (evalL_7_a1 q x)
    (evalL_7_a2 q x) (evalL_7_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer7, h0, h1, h2, h3])


end Cslib.Complexity.ContinuousTime
