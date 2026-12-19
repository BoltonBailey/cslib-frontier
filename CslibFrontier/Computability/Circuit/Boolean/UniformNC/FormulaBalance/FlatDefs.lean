/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.HeavyPath

/-!
# Flat Boolean specification definitions (Layers 0–8)

Exposed flat Boolean definitions operating directly on raw `n`-bit words `w : BitString n`
(with tree recursion confined exclusively to `nodeEvalB`), deciding outer/inner framing, prefix
token syntax, variable bounds, monotonicity, heavy-path dyadic coordinates, and bottom-up `T₂`
complete-binary-tree evaluation for `FormulaValue` and `MonotoneFormulaValue`.

## Main definitions

* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.inputPatLen`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.inputPatBit`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.patConst0`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.patConst1`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.patNot`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.patAnd`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.patOr`: framed token bit patterns.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.validSyntax`: exposed flat Boolean predicate
  checking outer/inner framing, token validity, variable bounds, and prefix-arity balance.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.nodeEvalB`,
  `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec`: bottom-up `T₂` evaluator and full flat
  Boolean specification for `FormulaValue` and `MonotoneFormulaValue`.
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### Framed token bit patterns -/

/-- Exact framed bit length of `encFormulaToken (.input i)`. -/
@[expose] def inputPatLen (i : ℕ) : ℕ := 5 + 2 * Nat.size i

/-- Bit `k` of `delimit (encFormulaToken (.input i))` for `k < inputPatLen i`. -/
@[expose] def inputPatBit (i k : ℕ) : Bool :=
  if k = 0 then true
  else if k = 1 then false
  else if k = 2 then true
  else if k = 3 then true
  else if k < 4 + 2 * Nat.size i then
    if k % 2 = 0 then true else i.testBit ((k - 4) / 2)
  else false

/-- Fixed framed bit pattern for `.const false`. -/
@[expose] def patConst0 : List Bool := [true, false, true, false, true, false, false]
/-- Fixed framed bit pattern for `.const true`. -/
@[expose] def patConst1 : List Bool := [true, false, true, false, true, true, false]
/-- Fixed framed bit pattern for `.not`. -/
@[expose] def patNot : List Bool := [true, true, true, false, false]
/-- Fixed framed bit pattern for `.and`. -/
@[expose] def patAnd : List Bool := [true, true, true, true, true, false, false]
/-- Fixed framed bit pattern for `.or`. -/
@[expose] def patOr : List Bool := [true, true, true, true, true, true, false]

/-! ### Layer 0: Outer unframing -/

/-- Input bit lookup `w[k]` with default `false` out of range. -/
@[expose] def wBit {n : ℕ} (w : BitString n) (k : ℕ) : Bool :=
  (List.ofFn w).getD k false

/-- Layer 0: all outer frame mark bits `w[2 * j]` for `j < t` are `true`. -/
@[expose] def allMarks {n : ℕ} (w : BitString n) (t : ℕ) : Bool :=
  (List.range t).all fun j => decide (2 * j < n) && wBit w (2 * j)

/-- Layer 0: `t` is the exact inner-frame length `Tlen` (first `false` mark at `2 * t`). -/
@[expose] def isTlen {n : ℕ} (w : BitString n) (t : ℕ) : Bool :=
  decide (2 * t < n) && allMarks w t && !(wBit w (2 * t))

/-- Layer 0: `w` begins with a validly terminated outer `delimit` prefix. -/
@[expose] def validOuter {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).any (isTlen w)

/-- Layer 0: inner-frame position `j` lies strictly before `Tlen`. -/
@[expose] def inT {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  validOuter w && decide (2 * j + 1 < n) && allMarks w (j + 1)

/-- Layer 0: inner-frame bit `T[j]` (zeroed when `¬ inT w j`). -/
@[expose] def tBit {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && wBit w (2 * j + 1)

/-- Layer 0: variable index `i` is strictly less than the input assignment arity. -/
@[expose] def ltArity {n : ℕ} (w : BitString n) (i : ℕ) : Bool :=
  (List.range (innerLen n)).any fun t => isTlen w t && decide (2 * t + 1 + i < n)

/-- Layer 0: input assignment bit `v[i]` (zeroed when `¬ ltArity w i`). -/
@[expose] def vBit {n : ℕ} (w : BitString n) (i : ℕ) : Bool :=
  (List.range (innerLen n)).any fun t =>
    isTlen w t && decide (2 * t + 1 + i < n) && wBit w (2 * t + 1 + i)

/-! ### Layer 1: Inner-frame 2-state DFA and token recognition -/

/-- Layer 1: `AC⁰` parity-of-leading-ones inner-frame DFA state at position `j`. -/
@[expose] def dfaState {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && (List.range j).any fun r =>
    decide ((j - r) % 2 = 1) && (decide (r = 0) || !(tBit w (r - 1))) &&
      (List.range (j - r)).all fun d => tBit w (r + d)

/-- Layer 1: position `j` is a token frame terminator. -/
@[expose] def isTokEnd {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && !(dfaState w j) && !(tBit w j)

/-- Layer 1: the inner bitstring `T` is nonempty and ends cleanly on a token terminator. -/
@[expose] def validInner {n : ℕ} (w : BitString n) : Bool :=
  validOuter w && (List.range (innerLen n)).any fun t =>
    isTlen w t && decide (0 < t) && isTokEnd w (t - 1)

/-- Layer 1: position `j` is the first bit of a framed token in `T`. -/
@[expose] def isTokStart {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  inT w j && (decide (j = 0) || isTokEnd w (j - 1))

/-- Layer 1: token starting at `j` matches a fixed framed pattern `pat`. -/
@[expose] def matchPatAt {n : ℕ} (w : BitString n) (j : ℕ) (pat : List Bool) : Bool :=
  isTokStart w j && decide (j + pat.length ≤ innerLen n) && inT w (j + pat.length - 1) &&
    (List.range pat.length).all fun k => tBit w (j + k) == pat.getD k false

/-- Layer 1: token starting at `j` encodes `.const false`. -/
@[expose] def isConst0At {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patConst0
/-- Layer 1: token starting at `j` encodes `.const true`. -/
@[expose] def isConst1At {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patConst1
/-- Layer 1: token starting at `j` encodes `.not`. -/
@[expose] def isNotAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patNot
/-- Layer 1: token starting at `j` encodes `.and`. -/
@[expose] def isAndAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patAnd
/-- Layer 1: token starting at `j` encodes `.or`. -/
@[expose] def isOrAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool := matchPatAt w j patOr

/-- Layer 1: token starting at `j` validly encodes `.input i` with `i < arity`. -/
@[expose] def isInputAt {n : ℕ} (w : BitString n) (j i : ℕ) : Bool :=
  isTokStart w j && ltArity w i && decide (j + inputPatLen i ≤ innerLen n) &&
    inT w (j + inputPatLen i - 1) &&
    (List.range (inputPatLen i)).all fun k => tBit w (j + k) == inputPatBit i k

/-- Layer 1: token starting at `j` validly encodes some in-range `.input i`. -/
@[expose] def isAnyInputAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  (List.range n).any (isInputAt w j)

/-- Layer 1: token starting at `j` encodes a leaf (`.const b` or valid `.input i`). -/
@[expose] def isLeafAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  isConst0At w j || isConst1At w j || isAnyInputAt w j

/-- Layer 1: Boolean value of a leaf token starting at `j` (reading `vBit` for `.input i`). -/
@[expose] def leafValAt {n : ℕ} (w : BitString n) (j : ℕ) : Bool :=
  isConst1At w j || (List.range n).any fun i => isInputAt w j i && vBit w i

/-- Layer 1: every framed token in `T` is a valid `FormulaToken` with in-range variable index. -/
@[expose] def allToksValid {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).all fun j =>
    !(isTokStart w j) || isLeafAt w j || isNotAt w j || isAndAt w j || isOrAt w j

/-- Layer 1: no `.not` token appears in `T`. -/
@[expose] def noNotTok {n : ℕ} (w : BitString n) : Bool :=
  (List.range (innerLen n)).all fun j => !(isNotAt w j)

/-! ### Layer 2: Token stream compaction -/

/-- Layer 2: number of token starts strictly before `j`. -/
@[expose] def tokIdx {n : ℕ} (w : BitString n) (j : ℕ) : ℕ :=
  (List.range j).countP (isTokStart w)

/-- Layer 2: total number of framed tokens in `T`. -/
@[expose] def totalToks {n : ℕ} (w : BitString n) : ℕ :=
  (List.range (innerLen n)).countP (isTokStart w)

/-- Layer 2: token index `u` starts at inner-frame offset `j`. -/
@[expose] def atTok {n : ℕ} (w : BitString n) (u j : ℕ) : Bool :=
  isTokStart w j && decide (tokIdx w j = u)

/-- Layer 2: token index `u` is present in the framed token stream. -/
@[expose] def tokActive {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any (atTok w u)

/-- Layer 2: token index `u` is a leaf token. -/
@[expose] def tokLeaf {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isLeafAt w j

/-- Layer 2: Boolean value of leaf token index `u`. -/
@[expose] def tokLeafVal {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && leafValAt w j

/-- Layer 2: token index `u` is a `.not` gate. -/
@[expose] def tokNot {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isNotAt w j

/-- Layer 2: token index `u` is an `.and` gate. -/
@[expose] def tokAnd {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isAndAt w j

/-- Layer 2: token index `u` is an `.or` gate. -/
@[expose] def tokOr {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  (List.range (innerLen n)).any fun j => atTok w u j && isOrAt w j

/-- Layer 2: token index `u` is a binary gate (`.and` or `.or`). -/
@[expose] def tokBin {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  tokAnd w u || tokOr w u

/-! ### Layer 3: Prefix balance, syntax validity, and heavy/light tree structure -/

/-- Layer 3: non-negative shifted balance sum on token slice `[u, v)`. -/
@[expose] def balSum {n : ℕ} (w : BitString n) (u v : ℕ) : ℕ :=
  (List.range (v - u)).foldl
    (fun acc d => acc + (tokBin w (u + d)).toNat + (!(tokLeaf w (u + d))).toNat) 0

/-- Layer 3: shifted arity-balance sum on `[u, v)` is at least `v - u`. -/
@[expose] def balGe {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  decide (v - u ≤ balSum w u v)

/-- Layer 3: shifted arity-balance sum on `[u, v)` equals `(v - u) - 1` (subtree boundary). -/
@[expose] def balDropOne {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  decide (balSum w u v + 1 = v - u)

/-- Layer 3: compacted token stream is a nonempty balanced prefix formula of size `< maxToks n`. -/
@[expose] def validPrefix {n : ℕ} (w : BitString n) : Bool :=
  (List.range (maxToks n)).any fun m' =>
    let m := m' + 1
    decide (totalToks w = m) && balDropOne w 0 m &&
      (List.range m').all fun u' => balGe w 0 (u' + 1)

/-- Full syntactic validity predicate deciding `List.ofFn w ∈ Set.range encFormulaValue`. -/
@[expose] def validSyntax {n : ℕ} (w : BitString n) : Bool :=
  validOuter w && validInner w && allToksValid w && validPrefix w

/-- Layer 3: `e` is the exclusive token end offset of subformula `u`. -/
@[expose] def isEndTok {n : ℕ} (w : BitString n) (u e : ℕ) : Bool :=
  tokActive w u && decide (u < e ∧ e ≤ maxToks n) && balDropOne w u e &&
    (List.range (e - u - 1)).all fun d => balGe w u (u + 1 + d)

/-- Layer 3: token `u` is an ancestor of token `v` (`u ≤ v < endTok u`). -/
@[expose] def isAnc {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  tokActive w u && tokActive w v && decide (u ≤ v ∧ v < maxToks n) &&
    (List.range (v - u)).all fun d => balGe w u (u + 1 + d)

/-- Layer 3: `Nat.log 2 (size u) = r`. -/
@[expose] def rEq {n : ℕ} (w : BitString n) (u r : ℕ) : Bool :=
  (List.range (maxToks n + 1)).any fun e => isEndTok w u e && decide (Nat.log 2 (e - u) = r)

/-- Layer 3: binary node `u` has left child at least as large as its right child. -/
@[expose] def leftHeavier {n : ℕ} (w : BitString n) (u : ℕ) : Bool :=
  tokBin w u && (List.range (maxToks n + 1)).any fun e1 =>
    isEndTok w (u + 1) e1 && (List.range (maxToks n + 1)).any fun e2 =>
      isEndTok w u e2 && decide (e1 < e2 ∧ e2 - u ≤ 2 * (e1 - (u + 1)) + 1)

/-- Layer 3: `v` is the light child of binary node `u`. -/
@[expose] def isLightChild {n : ℕ} (w : BitString n) (u v : ℕ) : Bool :=
  tokBin w u && decide (u < v ∧ v < maxToks n) &&
    ((leftHeavier w u && isEndTok w (u + 1) v) || (!(leftHeavier w u) && decide (v = u + 1)))

/-- Layer 3: `h` is a heavy-chain head (`h = 0` or `h` is the light child of its parent). -/
@[expose] def isHead {n : ℕ} (w : BitString n) (h : ℕ) : Bool :=
  tokActive w h && (decide (h = 0) || (List.range h).any fun u => isLightChild w u h)

/-- Layer 3: weight exponent `q(x) = Nat.log 2 (size (light x))` (`0` for unary/leaf). -/
@[expose] def qEq {n : ℕ} (w : BitString n) (x q : ℕ) : Bool :=
  (!(tokBin w x) && tokActive w x && decide (q = 0)) ||
    (tokBin w x && (List.range (maxToks n)).any fun v => isLightChild w x v && rEq w v q)

/-! ### Layers 4–8: Flat dyadic path coordinates, node tags, and tree evaluation -/

/-- Layer 4: `h` is a heavy-chain-head ancestor of `u`. -/
@[expose] def headAnc {n : ℕ} (w : BitString n) (h u : ℕ) : Bool :=
  isHead w h && isAnc w h u

/-- Layer 4: number of proper heavy-chain-head ancestors strictly above `h`. -/
@[expose] def headDepth {n : ℕ} (w : BitString n) (h : ℕ) : ℕ :=
  (List.range h).countP fun h0 => headAnc w h0 h

/-- Layer 4: `h` is the unique heavy-chain head of node `x`. -/
@[expose] def isChainHead {n : ℕ} (w : BitString n) (x h : ℕ) : Bool :=
  headAnc w h x && (List.range (x - h)).all fun d => !(headAnc w (h + 1 + d) x)

/-- Layer 4: telescoping bit-offset `off(h) = r(0) - r(h) + 3 * headDepth h` equals `o`. -/
@[expose] def offEq {n : ℕ} (w : BitString n) (h o : ℕ) : Bool :=
  isHead w h && (List.range (logMaxToks n + 1)).any fun r0 =>
    rEq w 0 r0 && (List.range (r0 + 1)).any fun rh =>
      rEq w h rh && decide (r0 - rh ≤ o ∧ (o - (r0 - rh)) % 3 = 0 ∧
        headDepth w h = (o - (r0 - rh)) / 3)

/-- Layer 4: bit-offset of `x`'s own chain-head equals `o`. -/
@[expose] def xOffEq {n : ℕ} (w : BitString n) (x o : ℕ) : Bool :=
  (List.range (x + 1)).any fun h => isChainHead w x h && offEq w h o

/-- Layer 4: relative bit `δ` inside node `x`'s own heavy-chain dyadic segment. -/
@[expose] def relBit {n : ℕ} (w : BitString n) (x δ : ℕ) : Bool :=
  (List.range (x + 1)).any fun h => isChainHead w x h &&
    (List.range (maxToks n + 1)).any fun eh => isEndTok w h eh &&
      (List.range (maxToks n + 1)).any fun ex => isEndTok w x ex &&
        (List.range (logMaxToks n + 1)).any fun q => qEq w x q &&
          decide (δ < Nat.log 2 (eh - h) + 2 - q) &&
          (dyadicK ((eh - h) - (ex - x)) q).testBit (Nat.log 2 (eh - h) + 1 - q - δ)

/-- Layer 4: bit `t` of node `x`'s shifted segment in `π`. -/
@[expose] def segBitAt {n : ℕ} (w : BitString n) (x t : ℕ) : Bool :=
  (List.range (t + 1)).any fun o =>
    xOffEq w x o && decide (t - o < logMaxToks n + 2) && relBit w x (t - o)

/-- Layer 4: total bit-length of `π(u)` equals `d`. -/
@[expose] def pathLenEq {n : ℕ} (w : BitString n) (u d : ℕ) : Bool :=
  (List.range (treeHeight n + 1)).any fun o => xOffEq w u o &&
    (List.range (u + 1)).any fun h => isChainHead w u h &&
      (List.range (logMaxToks n + 1)).any fun rh => rEq w h rh &&
        (List.range (logMaxToks n + 1)).any fun q => qEq w u q &&
          decide (o + (rh + 2 - q) = d)

/-- Layer 5: node `x` contributes a chain segment to `π(u)`. -/
@[expose] def inPathSeg {n : ℕ} (w : BitString n) (u x : ℕ) : Bool :=
  tokActive w u && decide (x ≤ u) &&
    (decide (x = u) || (tokBin w x && (List.range (u + 1)).any fun h' =>
      isLightChild w x h' && isAnc w h' u))

/-- Layer 5: bit `t` of node `u`'s path `π(u)`. -/
@[expose] def pathBit {n : ℕ} (w : BitString n) (u t : ℕ) : Bool :=
  (List.range (u + 1)).any fun x => inPathSeg w u x && segBitAt w x t

/-- Layer 6: token `u` lands at complete-binary-tree node `(d, q)` (`q < 2 ^ d`). -/
@[expose] def matchesNode {n : ℕ} (w : BitString n) (d q u : ℕ) : Bool :=
  pathLenEq w u d && (List.range d).all fun t => pathBit w u t == q.testBit (d - 1 - t)

/-- Layer 6: tree node `(d, q)` is tagged with a `false`-evaluating leaf. -/
@[expose] def tagConst0 {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokLeaf w u && !(tokLeafVal w u)

/-- Layer 6: tree node `(d, q)` is tagged with a `true`-evaluating leaf. -/
@[expose] def tagConst1 {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokLeaf w u && tokLeafVal w u

/-- Layer 6: tree node `(d, q)` is tagged with a `.not` gate. -/
@[expose] def tagNot {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokNot w u

/-- Layer 6: tree node `(d, q)` is tagged with an `.and` gate. -/
@[expose] def tagAnd {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokAnd w u

/-- Layer 6: tree node `(d, q)` is tagged with an `.or` gate. -/
@[expose] def tagOr {n : ℕ} (w : BitString n) (d q : ℕ) : Bool :=
  (List.range (maxToks n)).any fun u => matchesNode w d q u && tokOr w u

/-- Layer 7: bottom-up `T₂` evaluation on the fixed height-`treeHeight n` complete binary tree,
matching the 6-depth De Morgan node gadget gate-for-gate. -/
@[expose] def nodeEvalB {n : ℕ} (w : BitString n) : (lvl q : ℕ) → Bool × Bool
  | 0, q =>
      let d := treeHeight n
      let c0 := tagConst0 w d q
      let c1 := tagConst1 w d q
      let nt := tagNot w d q
      (c1 || nt, c1 || (!c0 && !nt))
  | lvl + 1, q =>
      let d := treeHeight n - (lvl + 1)
      let L := nodeEvalB w lvl (2 * q)
      let R := nodeEvalB w lvl (2 * q + 1)
      let c0 := tagConst0 w d q
      let c1 := tagConst1 w d q
      let nt := tagNot w d q
      let ad := tagAnd w d q
      let or_ := tagOr w d q
      let comp0 := (!R.1 && L.1) || (R.1 && L.2)
      let comp1 := (!R.2 && L.1) || (R.2 && L.2)
      let hasTag := c0 || c1 || nt || ad || or_
      ((c1 || nt || (or_ && L.1)) || (!hasTag && comp0),
       (c1 || or_ || (ad && L.1)) || (!hasTag && comp1))

/-- Layer 8: full flat specification output (monotone when `monotone = true`). -/
@[expose] def evalSpec (monotone : Bool) {n : ℕ} (w : BitString n) : Bool :=
  validSyntax w && (!monotone || noNotTok w) && (nodeEvalB w (treeHeight n) 0).1

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
