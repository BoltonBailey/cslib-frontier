/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen

/-!
# Stackless logarithmic-space Boolean formula evaluation (Lynch 1977)

This module proves that evaluating an arbitrary (possibly deeply unbalanced, linear-depth) De
Morgan Boolean formula is computable in deterministic logarithmic space
(`Cslib.Complexity.computableInLogSpace_evalFormula`), yielding
`Cslib.Complexity.formulaValue_mem_L` (`FormulaValue ∈ L encFormulaValue`) [Lynch1977].

Following [Lynch1977], a 7-register deterministic counter program (`Turing.CounterProgram`) with
registers bounded by `(|w| + 1) ^ 2` evaluates any prefix-token-encoded formula without a
recursion stack:

* Subtree boundaries `endPos(p)` are recomputed on the fly by scanning prefix tokens from `p` with
  a single arity-balance counter `bal`.
* The immediate parent of any non-root node at offset `pos` is found on the fly as the largest
  token offset `q < pos` satisfying `pos < endPos(q)`.
* Short-circuiting eliminates the value stack: descending into the right child of an `and` (resp.
  `or`) gate forces the left child's value to be `true` (resp. `false`), so returning from the
  right child yields the parent's value directly.

## Main results

* `Cslib.Complexity.computableInLogSpace_evalFormula`: evaluating an arbitrary De Morgan formula
  is computable in deterministic logarithmic space.
* `Cslib.Complexity.formulaValue_mem_L`: `FormulaValue ∈ L encFormulaValue` [Lynch1977].

## References

* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

open Cslib.Circuits Cslib.Circuits.Boolean

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

namespace FormulaValue

open CounterProgram CounterProgram.Instr CounterProgram.Expr

/-! ### Counter-program building blocks -/

/-- Advance register `ptrReg` past one framed token in `T` (whose bit `T[k]` sits at input
position `2 * k + 1`), then jump to `retLabel`. -/
private def skipTokCode (b ptrReg retLabel : ℕ) : List Instr :=
  [read (add (mul (const 2) (reg ptrReg)) (const 1)) (b + 1) (b + 2) (b + 2),
   assign ptrReg (add (reg ptrReg) (const 2)) b,
   assign ptrReg (add (reg ptrReg) (const 1)) retLabel]

/-- Compute `endPos(curReg)` in place into `curReg`, using `balReg` as the arity-balance counter
(leaving `balReg = 0`), then jump to `retLabel`. -/
private def endPosCode (b curReg balReg retLabel : ℕ) : List Instr :=
  [assign balReg (const 1) (b + 1),
   lt (const 0) (reg balReg) (b + 2) retLabel,
   read (add (mul (const 2) (add (reg curReg) (const 1))) (const 1)) (b + 4) (b + 3) (b + 3),
   assign balReg (sub (reg balReg) (const 1)) (b + 6),
   read (add (mul (const 2) (add (reg curReg) (const 3))) (const 1)) (b + 5) (b + 6) (b + 6),
   assign balReg (add (reg balReg) (const 1)) (b + 6)] ++
  skipTokCode (b + 6) curReg (b + 1)

/-- Decode the little-endian binary variable index `i` from the `.input i` token at `rPos`, read
input bit `i` past the framed formula (of length `rTlen`), store its Boolean value in `rVal`, and
jump to `retLabel`. Uses `rIdx`, `rPow`, and `rCur` as scratch registers. -/
private def readInputCode (b rTlen rPos rVal rIdx rPow rCur retLabel : ℕ) : List Instr :=
  [assign rIdx (const 0) (b + 1),
   assign rPow (const 1) (b + 2),
   assign rCur (add (reg rPos) (const 4)) (b + 3),
   read (add (mul (const 2) (reg rCur)) (const 1)) (b + 4) (b + 8) (b + 8),
   read (add (mul (const 2) (add (reg rCur) (const 1))) (const 1)) (b + 5) (b + 6) (b + 6),
   assign rIdx (add (reg rIdx) (reg rPow)) (b + 6),
   assign rPow (mul (const 2) (reg rPow)) (b + 7),
   assign rCur (add (reg rCur) (const 2)) (b + 3),
   read (add (add (mul (const 2) (reg rTlen)) (const 1)) (reg rIdx)) (b + 9) (b + 10) (b + 10),
   assign rVal (const 1) retLabel,
   assign rVal (const 0) retLabel]

/-- Find the bit offset of the immediate parent of the non-root node at `rPos` by scanning token
offsets `rScan < rPos` and recording the largest `rScan` with `rPos < endPos(rScan)` in `rPar`,
then jump to `retLabel`. -/
private def findParentCode (b rPos rPar rScan rCur rBal retLabel : ℕ) : List Instr :=
  [assign rPar (const 0) (b + 1),
   assign rScan (const 0) (b + 2),
   lt (reg rScan) (reg rPos) (b + 3) retLabel,
   assign rCur (reg rScan) (b + 4)] ++
  endPosCode (b + 4) rCur rBal (b + 13) ++
  [lt (reg rPos) (reg rCur) (b + 14) (b + 15),
   assign rPar (reg rScan) (b + 15)] ++
  skipTokCode (b + 15) rScan (b + 2)

/-- **Lynch (1977) stackless deterministic logspace formula evaluator** [Lynch1977].

Registers (7 total, all bounded by `(|w| + 1) ^ 2`):
* `0`: `Tlen` — bit length of `encFormula x.formula`,
* `1`: `pos` — bit offset of the active node in `encFormula x.formula`,
* `2`: `val` — Boolean value (`0` or `1`) of the just-completed subtree,
* `3`: `par` (or `idx` during leaf lookup),
* `4`: `scan` (or `pow` during leaf lookup),
* `5`: `cur` — inner cursor for `endPos` / leaf lookup,
* `6`: `bal` — arity-balance counter for `endPos`.

Labels: `0..1` count `Tlen`, `2..9` enter node `pos`, `10..20` evaluate `.input i`, `21..24`
ascend or halt at root, `25..42` locate the parent of `pos`, `43..50` apply negation or
short-circuiting binary dispatch, and `51..59` advance from left to right child via `endPos`. -/
private def evalProgram : CounterProgram where
  code := List.flatten [
    -- 0..1: compute r0 = Tlen
    [read (mul (const 2) (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0],
    -- 2..9: ENTER node at r1 = pos
    [read (add (mul (const 2) (add (reg 1) (const 1))) (const 1)) 7 3 3,
     read (add (mul (const 2) (add (reg 1) (const 3))) (const 1)) 10 4 4,
     read (add (mul (const 2) (add (reg 1) (const 5))) (const 1)) 5 6 6,
     assign 2 (const 1) 21,
     assign 2 (const 0) 21,
     read (add (mul (const 2) (add (reg 1) (const 3))) (const 1)) 9 8 8,
     assign 1 (add (reg 1) (const 5)) 2,
     assign 1 (add (reg 1) (const 7)) 2],
    -- 10..20: read `.input i` leaf
    readInputCode 10 0 1 2 3 4 5 21,
    -- 21..24: ASCEND from r1 = pos with r2 = val
    [lt (const 0) (reg 1) 25 22,
     lt (const 0) (reg 2) 23 24,
     accept,
     reject],
    -- 25..42: find parent of r1 into r3
    findParentCode 25 1 3 4 5 6 43,
    -- 43..50: parent dispatch (`.not`, right child, or short-circuiting left child)
    [read (add (mul (const 2) (add (reg 3) (const 3))) (const 1)) 46 44 44,
     assign 1 (reg 3) 45,
     assign 2 (sub (const 1) (reg 2)) 21,
     lt (add (reg 3) (const 7)) (reg 1) 47 48,
     assign 1 (reg 3) 21,
     read (add (mul (const 2) (add (reg 3) (const 5))) (const 1)) 50 49 49,
     lt (const 0) (reg 2) 51 47,
     lt (const 0) (reg 2) 47 51],
    -- 51..59: advance r1 from left child to right child via endPos, then ENTER at 2
    endPosCode 51 1 6 2]
  registers := 7

/-! ### Structural token-offset geometry and bit reads -/

/-- The bit offset in `encList encFormulaToken toks` where token `k` begins. -/
private def tokOff (toks : List FormulaToken) (k : ℕ) : ℕ :=
  (encList encFormulaToken (toks.take k)).length

private abbrev tlen (x : FormulaValueInstance) : ℕ := (encFormula x.formula).length
private abbrev off (x : FormulaValueInstance) (k : ℕ) : ℕ := tokOff x.formula.tokens k
private abbrev evalVal (x : FormulaValueInstance) (G : Formula Boolean.signature x.arity) : Bool :=
  G.eval Boolean.interpretation x.input

private theorem length_encFormulaValue (x : FormulaValueInstance) :
    (encFormulaValue x).length = 2 * tlen x + 1 + x.arity := by
  rw [encFormulaValue_apply, List.length_append, length_delimit, List.length_ofFn]

private theorem length_frame_encFormulaToken_ge_five (t : FormulaToken) :
    5 ≤ (delimit (encFormulaToken t)).length := by
  cases t <;> simp [encFormulaToken, length_delimit]

private theorem tokOff_zero (toks : List FormulaToken) : tokOff toks 0 = 0 := rfl

private theorem tokOff_succ (toks : List FormulaToken) {k : ℕ} (hk : k < toks.length) :
    tokOff toks (k + 1) = tokOff toks k + (delimit (encFormulaToken toks[k])).length := by
  simp only [tokOff, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]

private theorem tokOff_le (toks : List FormulaToken) (k : ℕ) :
    tokOff toks k ≤ (encList encFormulaToken toks).length := by
  simp only [tokOff]
  conv_rhs => rw [← List.take_append_drop k toks]
  rw [encList_append, List.length_append]
  omega

private theorem off_le_B {x : FormulaValueInstance} {B : ℕ} (hB : tlen x ≤ B) (k : ℕ) :
    off x k ≤ B :=
  (tokOff_le _ k).trans hB

private theorem tokOff_strictMono (toks : List FormulaToken) {i j : ℕ} (hij : i < j)
    (hj : j ≤ toks.length) : tokOff toks i < tokOff toks j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := tokOff_succ toks (by omega : j < toks.length)
    have hfive := length_frame_encFormulaToken_ge_five toks[j]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have := ih hlt (by omega)
      omega
    · omega

private theorem tokOff_lt_iff (toks : List FormulaToken) {i j : ℕ}
    (hi : i ≤ toks.length) (hj : j ≤ toks.length) :
    tokOff toks i < tokOff toks j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hgt | rfl
    · exact absurd hlt (Nat.not_lt_of_ge (tokOff_strictMono toks hgt hi).le)
    · exact lt_irrefl _ hlt
  · exact fun hlt => tokOff_strictMono toks hlt hj

private theorem exists_subtree_at_binary {n : ℕ} {t : FormulaToken}
    {F G H : Formula Boolean.signature n}
    (htok : H.tokens = t :: (F.tokens ++ G.tokens))
    (ihF : ∀ j < F.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      F.tokens.drop j = S.tokens ++ suf)
    (ihG : ∀ j < G.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      G.tokens.drop j = S.tokens ++ suf)
    {j : ℕ} (hj : j < H.tokens.length) :
    ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      H.tokens.drop j = S.tokens ++ suf := by
  rcases j with _ | j
  · exact ⟨H, [], by simp⟩
  · rw [htok] at hj ⊢
    simp only [List.length_cons, List.length_append, List.drop_succ_cons] at hj ⊢
    by_cases hj0 : j < F.tokens.length
    · obtain ⟨S, suf, hS⟩ := ihF j hj0
      refine ⟨S, suf ++ G.tokens, ?_⟩
      rw [List.drop_append_of_le_length hj0.le, hS, List.append_assoc]
    · obtain ⟨S, suf, hS⟩ := ihG (j - F.tokens.length) (by omega)
      refine ⟨S, suf, ?_⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_lt hj0), List.nil_append, hS]

private theorem exists_subtree_at {n : ℕ} (H : Formula Boolean.signature n) :
    ∀ j < H.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      H.tokens.drop j = S.tokens ++ suf := by
  induction H with
  | input i =>
    intro j hj
    simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    exact ⟨.input i, [], by simp [Formula.tokens]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      intro j hj
      simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      exact ⟨.gate (.const b) args, [], by simp [Formula.tokens]⟩
    | not =>
      intro j hj
      rcases j with _ | j
      · exact ⟨.gate .not args, [], by simp⟩
      · simp only [Formula.tokens, List.length_cons, List.drop_succ_cons] at hj ⊢
        exact ih 0 j (Nat.lt_of_succ_lt_succ hj)
    | and | or => exact fun _ hj => exists_subtree_at_binary rfl (ih 0) (ih 1) hj

private theorem tokens_drop_cons {toks rest suf : List FormulaToken} {t : FormulaToken} {k : ℕ}
    (hk : k < toks.length) (hdrop : toks.drop k = (t :: rest) ++ suf) :
    toks[k] = t ∧ toks.drop (k + 1) = rest ++ suf := by
  have hcons := List.drop_eq_getElem_cons hk
  rw [hdrop, List.cons_append] at hcons
  exact ⟨(List.cons.inj hcons.symm).1, (List.cons.inj hcons).2.symm⟩

private theorem tokens_drop_right {toks u v suf : List FormulaToken} {k : ℕ}
    (hdrop : toks.drop (k + 1) = u ++ (v ++ suf)) :
    toks.drop (k + 1 + u.length) = v ++ suf := by
  rw [← List.drop_drop, hdrop, List.drop_left]

private theorem w_tok_bit (x : FormulaValueInstance) {k j : ℕ}
    (hk : k < x.formula.tokens.length)
    (hj : j < (delimit (encFormulaToken x.formula.tokens[k])).length) :
    (encFormulaValue x)[2 * (off x k + j) + 1]? =
      (delimit (encFormulaToken x.formula.tokens[k]))[j]? := by
  rw [encFormulaValue_apply, encFormula_apply]
  have hlt : off x k + j < (encList encFormulaToken x.formula.tokens).length := by
    have hs := tokOff_succ x.formula.tokens hk
    have hle := tokOff_le x.formula.tokens (k + 1)
    dsimp only [off]
    omega
  rw [(getElem?_delimit_append _ _ hlt).2, ← List.getElem?_eq_getElem hlt]
  have hge : (encList encFormulaToken (x.formula.tokens.take k)).length ≤ off x k + j :=
    Nat.le_add_right _ _
  rw [encList_split_at encFormulaToken x.formula.tokens hk, List.append_assoc,
    List.getElem?_append_right hge, show off x k + j -
      (encList encFormulaToken (x.formula.tokens.take k)).length = j by simp [off, tokOff],
    List.getElem?_append_left hj]

private theorem w_tok_mark (x : FormulaValueInstance) {k j : ℕ}
    (hk : k < x.formula.tokens.length)
    (hj : j < (encFormulaToken x.formula.tokens[k]).length) :
    (encFormulaValue x)[2 * (off x k + 2 * j) + 1]? = some true := by
  rw [w_tok_bit x hk (by enc_len), getElem?_delimit_two_mul hj]

private theorem w_tok_end (x : FormulaValueInstance) {k : ℕ}
    (hk : k < x.formula.tokens.length) :
    (encFormulaValue x)[2 * (off x k +
      2 * (encFormulaToken x.formula.tokens[k]).length) + 1]? = some false := by
  rw [w_tok_bit x hk (by enc_len), getElem?_delimit_two_mul_length]

private theorem w_tok_data (x : FormulaValueInstance) {k j : ℕ} {b : Bool}
    (hk : k < x.formula.tokens.length)
    (hb : (encFormulaToken x.formula.tokens[k])[j]? = some b) :
    (encFormulaValue x)[2 * (off x k + (2 * j + 1)) + 1]? = some b := by
  have hj := (List.getElem?_eq_some_iff.mp hb).1
  rw [w_tok_bit x hk (by enc_len), getElem?_delimit_two_mul_add_one hj, hb]

private theorem w_tok_bit1 (x : FormulaValueInstance) {k : ℕ} {t : FormulaToken} {b : Bool}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = t)
    (hb : (encFormulaToken t)[0]? = some b) :
    (encFormulaValue x)[2 * (off x k + 1) + 1]? = some b := w_tok_data x hk (htk ▸ hb)

private theorem w_tok_bit3 (x : FormulaValueInstance) {k : ℕ} {t : FormulaToken} {b : Bool}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = t)
    (hb : (encFormulaToken t)[1]? = some b) :
    (encFormulaValue x)[2 * (off x k + 3) + 1]? = some b := w_tok_data x hk (htk ▸ hb)

private theorem w_tok_bit5 (x : FormulaValueInstance) {k : ℕ} {t : FormulaToken} {b : Bool}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = t)
    (hb : (encFormulaToken t)[2]? = some b) :
    (encFormulaValue x)[2 * (off x k + 5) + 1]? = some b := w_tok_data x hk (htk ▸ hb)

private theorem forall_mem_set2 {regs : List ℕ} {B i j a b : ℕ}
    (hr : ∀ r ∈ regs, r ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    ∀ r ∈ (regs.set i a).set j b, r ≤ B :=
  List.forall_mem_set_of_forall_mem (List.forall_mem_set_of_forall_mem hr ha) hb

/-! ### Reachability proofs for the subroutines -/

private theorem reaches_skipTokCode_loop {P : CounterProgram} (x : FormulaValueInstance)
    {B b ptrReg retLabel k : ℕ} {regs : List ℕ}
    (hcode : P.CodeAt b (skipTokCode b ptrReg retLabel))
    (hptr : ptrReg < regs.length) (hk : k < x.formula.tokens.length)
    (hB : tlen x ≤ B) (hregs : ∀ r ∈ regs, r ≤ B) :
    ∀ j ≤ (encFormulaToken x.formula.tokens[k]).length,
      P.Reaches (encFormulaValue x) (P.Running B)
        ⟨b, regs.set ptrReg (off x k + 2 * j)⟩ ⟨retLabel, regs.set ptrReg (off x (k + 1))⟩ := by
  set u := encFormulaToken x.formula.tokens[k]
  have h0 : P.instr b = read (add (mul (const 2) (reg ptrReg)) (const 1)) (b + 1) (b + 2) (b + 2) :=
    hcode 0 (by simp [skipTokCode])
  have h1 : P.instr (b + 1) = assign ptrReg (add (reg ptrReg) (const 2)) b :=
    hcode 1 (by simp [skipTokCode])
  have h2 : P.instr (b + 2) = assign ptrReg (add (reg ptrReg) (const 1)) retLabel :=
    hcode 2 (by simp [skipTokCode])
  have hsucc : off x (k + 1) = off x k + (2 * u.length + 1) := by
    rw [off, tokOff_succ x.formula.tokens hk, length_delimit]
  have hle : off x (k + 1) ≤ B := off_le_B hB (k + 1)
  intro j hj
  induction h : u.length - j generalizing j with
  | zero =>
    obtain rfl : j = u.length := by omega
    have hgd := getD_set_self (l := regs) (x := off x k + 2 * u.length) (d := 0) hptr
    have hend : (encFormulaValue x)[2 * (off x k + 2 * u.length) + 1]? = some false :=
      w_tok_end x hk
    cp_step [h0, hgd, hend]
    cp_step [h2, hgd, List.set_set, show off x k + 2 * u.length + 1 = off x (k + 1) by omega]
  | succ _ ih =>
    have hjlt : j < u.length := by omega
    have hgd := getD_set_self (l := regs) (x := off x k + 2 * j) (d := 0) hptr
    cp_step [h0, hgd, w_tok_mark x hk hjlt]
    cp_step [h1, hgd, List.set_set, show off x k + 2 * j + 2 = off x k + 2 * (j + 1) by omega]
    exact ih (j + 1) (by omega) (by omega)

/-- Running `skipTokCode` from the start offset of token `k` advances `ptrReg` to the start offset
of token `k + 1` and leaves all other registers unchanged. -/
private theorem reaches_skipTokCode {P : CounterProgram} (x : FormulaValueInstance)
    {B b ptrReg retLabel k : ℕ} {regs : List ℕ}
    (hcode : P.CodeAt b (skipTokCode b ptrReg retLabel))
    (hptr : ptrReg < regs.length) (hk : k < x.formula.tokens.length)
    (hreg : regs.getD ptrReg 0 = off x k) (hB : tlen x ≤ B) (hregs : ∀ r ∈ regs, r ≤ B) :
    P.Reaches (encFormulaValue x) (P.Running B)
      ⟨b, regs⟩ ⟨retLabel, regs.set ptrReg (off x (k + 1))⟩ := by
  have hinit : regs.set ptrReg (off x k + 2 * 0) = regs := by
    simp only [Nat.mul_zero, Nat.add_zero, ← hreg, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hptr, Option.getD_some, List.set_getElem_self]
  simpa only [hinit] using
    reaches_skipTokCode_loop x hcode hptr hk hB hregs 0 (Nat.zero_le _)

private theorem set_cur_bal_collapse {α : Type*} (regs : List α) {curReg balReg : ℕ}
    (a b c d e f : α) :
    (((((regs.set balReg a).set curReg b).set curReg c).set balReg d).set curReg e).set balReg f =
      (regs.set curReg e).set balReg f := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_set]
  split_ifs <;> rfl

private theorem endPosCode_instr {P : CounterProgram} {b curReg balReg retLabel : ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel)) :
    P.instr (b + 1) = lt (const 0) (reg balReg) (b + 2) retLabel ∧
    P.instr (b + 2) =
      read (add (mul (const 2) (add (reg curReg) (const 1))) (const 1)) (b + 4) (b + 3) (b + 3) ∧
    P.instr (b + 3) = assign balReg (sub (reg balReg) (const 1)) (b + 6) ∧
    P.instr (b + 4) =
      read (add (mul (const 2) (add (reg curReg) (const 3))) (const 1)) (b + 5) (b + 6) (b + 6) ∧
    P.instr (b + 5) = assign balReg (add (reg balReg) (const 1)) (b + 6) ∧
    P.CodeAt (b + 6) (skipTokCode (b + 6) curReg (b + 1)) := by
  refine ⟨hcode 1 (by simp [endPosCode]), hcode 2 (by simp [endPosCode]),
    hcode 3 (by simp [endPosCode]), hcode 4 (by simp [endPosCode]),
    hcode 5 (by simp [endPosCode]), ?_⟩
  simpa [List.length_cons, List.length_nil] using (codeAt_append.mp hcode).2

/-- Specification of the inner loop of `endPosCode` on a subformula `G`. -/
private def EndPosLoopSpec (P : CounterProgram) (x : FormulaValueInstance)
    (B b curReg balReg : ℕ) (G : Formula Boolean.signature x.arity) : Prop :=
  ∀ (k bal₀ : ℕ) (suf : List FormulaToken) (regs : List ℕ),
    curReg < regs.length → balReg < regs.length →
    x.formula.tokens.drop k = G.tokens ++ suf →
    k + G.tokens.length ≤ x.formula.tokens.length →
    bal₀ + G.tokens.length + 1 ≤ B →
    regs.getD curReg 0 = off x k →
    regs.getD balReg 0 = bal₀ + 1 →
    (∀ r ∈ regs, r ≤ B) →
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs⟩
      ⟨b + 1, (regs.set curReg (off x (k + G.tokens.length))).set balReg bal₀⟩

private theorem reaches_endPosCode_leaf {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel : ℕ} {G : Formula Boolean.signature x.arity} {t : FormulaToken}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : tlen x ≤ B)
    (htok : G.tokens = [t]) (hbit0 : (encFormulaToken t)[0]? = some false) :
    EndPosLoopSpec P x B b curReg balReg G := by
  intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
  obtain ⟨h1, h2, h3, -, -, hskip⟩ := endPosCode_instr hcode
  have hlen1 : G.tokens.length = 1 := by rw [htok, List.length_singleton]
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, -⟩ := tokens_drop_cons hklt (htok ▸ hdrop)
  cp_step [h1, hrb]
  cp_step [h2, hrc, w_tok_bit1 x hklt htk hbit0]
  cp_step [h3, hrb, Nat.add_sub_cancel]
  have hskip_run := reaches_skipTokCode x (regs := regs.set balReg bal₀) hskip
    (by simp [hcur]) hklt ((getD_set_ne hne.symm).trans hrc) hB
    (List.forall_mem_set_of_forall_mem hregs (by omega))
  simpa only [hlen1, List.set_comm _ _ hne.symm] using hskip_run

private theorem reaches_endPosCode_binary {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel : ℕ} {isOr : Bool}
    {F0 F1 H : Formula Boolean.signature x.arity}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : tlen x ≤ B)
    (htok : H.tokens = (if isOr then FormulaToken.or else FormulaToken.and) ::
      (F0.tokens ++ F1.tokens))
    (ih0 : EndPosLoopSpec P x B b curReg balReg F0)
    (ih1 : EndPosLoopSpec P x B b curReg balReg F1) :
    EndPosLoopSpec P x B b curReg balReg H := by
  intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
  obtain ⟨h1, h2, -, h4, h5, hskip⟩ := endPosCode_instr hcode
  rw [htok] at hdrop hk hbalB ⊢
  simp only [List.length_cons, List.length_append] at hk hbalB ⊢
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop1⟩ := tokens_drop_cons hklt hdrop
  rw [List.append_assoc] at hdrop1
  have hbit1 := w_tok_bit1 x hklt htk (by cases isOr <;> rfl)
  have hbit3 := w_tok_bit3 x hklt htk (by cases isOr <;> rfl)
  have hpos1 := formula_tokens_pos F1
  cp_step [h1, hrb]
  cp_step [h2, hrc, hbit1]
  cp_step [h4, hrc, hbit3]
  cp_step [h5, hrb]
  have hskip_run := reaches_skipTokCode x (regs := regs.set balReg (bal₀ + 1 + 1)) hskip
    (by simp [hcur]) hklt ((getD_set_ne hne.symm).trans hrc) hB
    (List.forall_mem_set_of_forall_mem hregs (by omega))
  set regs1 := (regs.set balReg (bal₀ + 1 + 1)).set curReg (off x (k + 1))
  have hregs1B : ∀ r ∈ regs1, r ≤ B := forall_mem_set2 hregs (by omega) (off_le_B hB (k + 1))
  have hrun0 := ih0 (k + 1) (bal₀ + 1) (F1.tokens ++ suf) regs1
    (by simp [regs1, hcur]) (by simp [regs1, hbal]) hdrop1 (by omega) (by omega)
    (getD_set_self (by simp [hcur])) (by rw [getD_set_ne hne, getD_set_self hbal]) hregs1B
  set regs2 := (regs1.set curReg (off x (k + 1 + F0.tokens.length))).set balReg (bal₀ + 1)
  have hrun1 := ih1 (k + 1 + F0.tokens.length) bal₀ suf regs2
    (by simp [regs2, regs1, hcur]) (by simp [regs2, regs1, hbal]) (tokens_drop_right hdrop1)
    (by omega) (by omega) (by rw [getD_set_ne hne.symm, getD_set_self (by simp [regs1, hcur])])
    (getD_set_self (by simp [regs1, hbal])) (forall_mem_set2 hregs1B (off_le_B hB _) (by omega))
  refine (hskip_run.trans hrun0).trans ?_
  have hset_eq : (regs2.set curReg (off x (k + 1 + F0.tokens.length + F1.tokens.length))).set
      balReg bal₀ =
      (regs.set curReg (off x (k + (F0.tokens.length + F1.tokens.length + 1)))).set
        balReg bal₀ := by
    rw [show k + 1 + F0.tokens.length + F1.tokens.length =
        k + (F0.tokens.length + F1.tokens.length + 1) by omega]
    exact set_cur_bal_collapse regs _ _ _ _ _ _
  rwa [hset_eq] at hrun1

/-- Inner loop of `endPosCode`: starting at label `b + 1` with `curReg = off x k` (the root of a
subformula `G` in `x.formula.tokens`) and `balReg = bal₀ + 1`, the loop scans `G` and returns to
`b + 1` with `curReg = off x (k + G.tokens.length)` and `balReg = bal₀`. -/
private theorem reaches_endPosCode_loop {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel : ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : tlen x ≤ B) (G : Formula Boolean.signature x.arity) :
    EndPosLoopSpec P x B b curReg balReg G := by
  induction G with
  | input i => exact reaches_endPosCode_leaf x hcode hne hB rfl rfl
  | gate op args ih =>
    cases op with
    | const c => exact reaches_endPosCode_leaf x hcode hne hB rfl rfl
    | not =>
      intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
      obtain ⟨h1, h2, -, h4, -, hskip⟩ := endPosCode_instr hcode
      simp only [Formula.tokens, List.length_cons] at hk hbalB
      have hklt : k < x.formula.tokens.length := by omega
      obtain ⟨htk, hdrop1⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
      cp_step [h1, hrb]
      cp_step [h2, hrc, w_tok_bit1 x hklt htk rfl]
      cp_step [h4, hrc, w_tok_bit3 x hklt htk rfl]
      have hskip_run := reaches_skipTokCode x hskip hcur hklt hrc hB hregs
      have hnext := ih 0 (k + 1) bal₀ suf _ (by simp [hcur]) (by simp [hbal]) hdrop1 (by omega)
        (by omega) (getD_set_self hcur) ((getD_set_ne hne).trans hrb)
        (List.forall_mem_set_of_forall_mem hregs (off_le_B hB _))
      refine hskip_run.trans ?_
      simpa only [Formula.tokens, List.length_cons, List.set_set,
        show k + 1 + (args 0).tokens.length = k + ((args 0).tokens.length + 1) by omega] using hnext
    | and => exact reaches_endPosCode_binary x (isOr := false) hcode hne hB rfl (ih 0) (ih 1)
    | or => exact reaches_endPosCode_binary x (isOr := true) hcode hne hB rfl (ih 0) (ih 1)

/-- Full execution of `endPosCode` on a subformula `G` starting at token index `k`: advances
`curReg` to `off x (k + G.tokens.length)`, resets `balReg` to `0`, and jumps to `retLabel`. -/
private theorem reaches_endPosCode {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel k : ℕ} {G : Formula Boolean.signature x.arity}
    {suf : List FormulaToken} {regs : List ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hcur : curReg < regs.length) (hbal : balReg < regs.length)
    (hdrop : x.formula.tokens.drop k = G.tokens ++ suf)
    (hk : k + G.tokens.length ≤ x.formula.tokens.length)
    (hB : tlen x ≤ B) (hregs : ∀ r ∈ regs, r ≤ B) (hrc : regs.getD curReg 0 = off x k) :
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b, regs⟩
      ⟨retLabel, (regs.set curReg (off x (k + G.tokens.length))).set balReg 0⟩ := by
  have h0 : P.instr b = assign balReg (const 1) (b + 1) := hcode 0 (by simp [endPosCode])
  have h1 : P.instr (b + 1) = lt (const 0) (reg balReg) (b + 2) retLabel :=
    hcode 1 (by simp [endPosCode])
  have hfive := five_mul_length_le_encList x.formula.tokens
  have hpos := formula_tokens_pos x.formula
  have hbalB : 0 + G.tokens.length + 1 ≤ B := by
    rw [tlen, encFormula_apply] at hB
    omega
  cp_step [h0]
  have hloop := reaches_endPosCode_loop x hcode hne hB G k 0 suf (regs.set balReg 1)
    (by simp [hcur]) (by simp [hbal]) hdrop hk hbalB
    ((getD_set_ne hne.symm).trans hrc) (getD_set_self hbal)
    (List.forall_mem_set_of_forall_mem hregs (by omega))
  refine hloop.trans ?_
  have htokB := off_le_B hB (k + G.tokens.length)
  have hgd0 : (((regs.set balReg 1).set curReg
      (off x (k + G.tokens.length))).set balReg 0).getD balReg 0 = 0 :=
    getD_set_self (by simp [hbal])
  cp_step [h1, hgd0]
  rw [List.set_comm _ _ hne.symm, List.set_set]
  exact Reaches.refl _

private theorem ofBits_take_le_val (n j : ℕ) : ofBits (n.bits.take j) ≤ n :=
  (ofBits_take_le n.bits j).trans_eq (Nat.foldr_bit_bits n)

private theorem reaches_readInput_step (x : FormulaValueInstance)
    {B k j : ℕ} {i : Fin x.arity} {r2 r6 : ℕ}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hjlt : j < i.val.bits.length) (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : tlen x ≤ B) (hpow_max : 2 ^ i.val.bits.length ≤ B)
    (hcur_max : off x k + 4 + 2 * i.val.bits.length ≤ tlen x)
    (hr2 : r2 ≤ B) (hr6 : r6 ≤ B) :
    evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨13, [tlen x, off x k, r2, ofBits (i.val.bits.take j), 2 ^ j, off x k + 4 + 2 * j, r6]⟩
      ⟨13, [tlen x, off x k, r2, ofBits (i.val.bits.take (j + 1)), 2 ^ (j + 1),
            off x k + 4 + 2 * (j + 1), r6]⟩ := by
  have hlen_w := length_encFormulaValue x
  have hpB := off_le_B hTlenB k
  have hi := i.isLt
  have hidx_le : ofBits (i.val.bits.take j) ≤ B := (ofBits_take_le_val i.val j).trans (by omega)
  have hidx_next : ofBits (i.val.bits.take (j + 1)) ≤ B :=
    (ofBits_take_le_val i.val (j + 1)).trans (by omega)
  have hpow_le : 2 ^ j ≤ B := (Nat.pow_le_pow_right (by decide) hjlt.le).trans hpow_max
  have hpow_next : 2 ^ (j + 1) ≤ B := (Nat.pow_le_pow_right (by decide) hjlt).trans hpow_max
  have hmark : (encFormulaValue x)[2 * (off x k + 4 + 2 * j) + 1]? = some true := by
    rw [show off x k + 4 + 2 * j = off x k + 2 * (j + 2) by omega]
    exact w_tok_mark x hk (by
      rw [htk]
      simp [encFormulaToken, encNat_apply]
      omega)
  have hdata : (encFormulaValue x)[2 * (off x k + 4 + 2 * j + 1) + 1]? = some i.val.bits[j] := by
    rw [show off x k + 4 + 2 * j + 1 = off x k + (2 * (j + 2) + 1) by omega]
    exact w_tok_data x hk (by
      rw [htk]
      simp [encFormulaToken, encNat_apply, List.getElem?_eq_getElem hjlt])
  have hpow_succ : 2 * 2 ^ j = 2 ^ (j + 1) := by
    rw [pow_succ]
    ring
  have hstep := ofBits_take_succ i.val.bits hjlt
  cp_step [hmark]
  cases hbj : i.val.bits[j]
  · rw [hbj] at hdata hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
    cp_step [hdata]
    cp_step [hpow_succ, ← hstep]
    cp_step [show off x k + 4 + 2 * j + 2 = off x k + 4 + 2 * (j + 1) by omega]
  · rw [hbj] at hdata hstep
    simp only [↓reduceIte] at hstep
    cp_step [hdata]
    cp_step [← hstep]
    cp_step [hpow_succ]
    cp_step [show off x k + 4 + 2 * j + 2 = off x k + 4 + 2 * (j + 1) by omega]

private theorem reaches_readInput_loop (x : FormulaValueInstance)
    {B k : ℕ} {i : Fin x.arity} {r2 r6 : ℕ}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    (hpow_max : 2 ^ i.val.bits.length ≤ B)
    (hcur_max : off x k + 4 + 2 * i.val.bits.length ≤ tlen x) (hr2 : r2 ≤ B) (hr6 : r6 ≤ B) :
    ∀ j ≤ i.val.bits.length,
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨13, [tlen x, off x k, r2, ofBits (i.val.bits.take j), 2 ^ j, off x k + 4 + 2 * j, r6]⟩
        ⟨18, [tlen x, off x k, r2, i.val, 2 ^ i.val.bits.length,
              off x k + 4 + 2 * i.val.bits.length, r6]⟩ := by
  intro j hj
  induction h : i.val.bits.length - j generalizing j with
  | zero =>
    obtain rfl : j = i.val.bits.length := by omega
    rw [List.take_length, ofBits, Nat.foldr_bit_bits]
    have hlen_w := length_encFormulaValue x
    have hi := i.isLt
    have hpB := off_le_B hTlenB k
    have hbit : (encFormulaValue x)[2 * (off x k + 4 + 2 * i.val.bits.length) + 1]? =
        some false := by
      have hlen : (encFormulaToken x.formula.tokens[k]).length = i.val.bits.length + 2 := by
        rw [htk]
        simp [encFormulaToken, encNat_apply]
      rw [show off x k + 4 + 2 * i.val.bits.length =
          off x k + 2 * (encFormulaToken x.formula.tokens[k]).length by omega]
      exact w_tok_end x hk
    cp_step [hbit]
  | succ _ ih =>
    exact (reaches_readInput_step x hk htk (by omega) hB hTlenB hpow_max hcur_max hr2 hr6).trans
      (ih (j + 1) (by omega) (by omega))

/-- Execution of `readInputCode` inside `evalProgram` on an `.input i` leaf at token index `k`:
decodes `i.val` in binary, reads `x.input i` from the input tape, stores `(x.input i).toNat` in
register `2`, and jumps to `L_ASCEND = 21`. -/
private theorem reaches_readInput (x : FormulaValueInstance)
    {B k : ℕ} {i : Fin x.arity} {r2 r3 r4 r5 r6 : ℕ}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r3' r4' r5', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨10, [tlen x, off x k, r2, r3, r4, r5, r6]⟩
        ⟨21, [tlen x, off x k, (x.input i).toNat, r3', r4', r5', r6]⟩ := by
  have hlen_w := length_encFormulaValue x
  have hTlenB : tlen x ≤ B := by omega
  have hpB := off_le_B hTlenB k
  have hi := i.isLt
  have hpow_max : 2 ^ i.val.bits.length ≤ B := by
    have hs := Nat.two_pow_size_le i.val
    rw [← Nat.size_eq_bits_len] at hs
    omega
  have hcur_max : off x k + 4 + 2 * i.val.bits.length ≤ tlen x := by
    have hsucc := tokOff_succ x.formula.tokens hk
    have hle := tokOff_le x.formula.tokens (k + 1)
    have hdel : (delimit (encFormulaToken x.formula.tokens[k])).length =
        4 + (2 * i.val.bits.length + 1) := by
      enc_len [htk, encFormulaToken, Function.Embedding.coeFn_mk, encNat_apply]
    dsimp only [off, tlen]
    rw [encFormula_apply]
    omega
  refine ⟨i.val, 2 ^ i.val.bits.length, off x k + 4 + 2 * i.val.bits.length,
    by omega, hpow_max, by omega, ?_⟩
  cp_step
  cp_step
  cp_step
  have hloop :=
    reaches_readInput_loop x hk htk hB hTlenB hpow_max hcur_max hr2 hr6 0 (Nat.zero_le _)
  simp only [List.take_zero, ofBits, List.foldr_nil, pow_zero, Nat.mul_zero, Nat.add_zero] at hloop
  refine hloop.trans ?_
  have hinp : (encFormulaValue x)[2 * tlen x + 1 + i.val]? = some (x.input i) := by
    rw [encFormulaValue_apply]
    have h := getElem?_delimit_append_boundary (encFormula x.formula) (List.ofFn x.input) i.val
    simpa only [List.getElem?_eq_getElem (show i.val < (List.ofFn x.input).length by simp),
      List.getElem_ofFn] using h
  cases hval : x.input i
  · rw [hval] at hinp
    cp_step [hinp]
    cp_step [Bool.toNat_false]
  · rw [hval] at hinp
    cp_step [hinp]
    cp_step [Bool.toNat_true]

/-- Witness that token `p` is the immediate parent of non-root token `c` in `x.formula.tokens`. -/
private structure IsParent (x : FormulaValueInstance) (p c : ℕ) : Prop where
  lt : p < c
  hc : c < x.formula.tokens.length
  contains : ∃ (Gp : Formula Boolean.signature x.arity) (restp : List FormulaToken),
    x.formula.tokens.drop p = Gp.tokens ++ restp ∧ c < p + Gp.tokens.length
  between : ∀ j, p < j → j < c →
    ∀ (S : Formula Boolean.signature x.arity) (suf : List FormulaToken),
      x.formula.tokens.drop j = S.tokens ++ suf → j + S.tokens.length ≤ c

private theorem IsParent.firstChild (x : FormulaValueInstance) {k : ℕ}
    {H : Formula Boolean.signature x.arity} {suf : List FormulaToken}
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hlen : 1 < H.tokens.length) : IsParent x k (k + 1) :=
  ⟨Nat.lt_succ_self k, by omega, ⟨H, suf, hdrop, by omega⟩, fun _ _ _ => by omega⟩

private theorem subtree_end_le_of_mem_leftChild {n : ℕ}
    {toks : List FormulaToken} {F0 F1 : Formula Boolean.signature n} {suf : List FormulaToken}
    {k j : ℕ} (hdrop0 : toks.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hkj : k < j) (hjc2 : j < k + 1 + F0.tokens.length)
    {S : Formula Boolean.signature n} {suf' : List FormulaToken}
    (hdropj : toks.drop j = S.tokens ++ suf') :
    j + S.tokens.length ≤ k + 1 + F0.tokens.length := by
  have hsub_j : j - (k + 1) < F0.tokens.length := by omega
  obtain ⟨S', suf0, hS'⟩ := exists_subtree_at F0 (j - (k + 1)) hsub_j
  have hdrop_eq : toks.drop j = S'.tokens ++ (suf0 ++ F1.tokens ++ suf) := by
    have hd : toks.drop j = (toks.drop (k + 1)).drop (j - (k + 1)) := by
      rw [List.drop_drop, show k + 1 + (j - (k + 1)) = j by omega]
    rw [hd, hdrop0, List.drop_append_of_le_length hsub_j.le, hS',
      List.append_assoc, List.append_assoc]
  obtain rfl := (formula_tokens_append_inj (hdropj.symm.trans hdrop_eq)).1
  have hlen := congrArg List.length hS'
  simp only [List.length_drop, List.length_append] at hlen
  omega

private theorem IsParent.rightChild (x : FormulaValueInstance) {k : ℕ}
    {F0 F1 H : Formula Boolean.signature x.arity} {suf : List FormulaToken}
    (hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1)
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hdrop0 : x.formula.tokens.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hk : k + H.tokens.length ≤ x.formula.tokens.length) :
    IsParent x k (k + 1 + F0.tokens.length) := by
  have hpos1 := formula_tokens_pos F1
  exact ⟨by omega, by omega, ⟨H, suf, hdrop, by omega⟩,
    fun _ hkj hjc2 _ _ hdropj => subtree_end_le_of_mem_leftChild hdrop0 hkj hjc2 hdropj⟩

private theorem reaches_findParent_step (x : FormulaValueInstance)
    {B c v j par cur bal : ℕ} {S : Formula Boolean.signature x.arity} {suf : List FormulaToken}
    (hjc : j < c) (hc : c < x.formula.tokens.length)
    (hdropS : x.formula.tokens.drop j = S.tokens ++ suf)
    (hB : tlen x ≤ B) (hv : v ≤ B) (hpar : par ≤ B) (hcur : cur ≤ B) (hbal : bal ≤ B) :
    ∃ cur', cur' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨27, [tlen x, off x c, v, par, off x j, cur, bal]⟩
        ⟨27, [tlen x, off x c, v, if c < j + S.tokens.length then off x j else par,
              off x (j + 1), cur', 0]⟩ := by
  have hendCode : evalProgram.CodeAt 29 (endPosCode 29 5 6 38) := codeAt_of_prefix ⟨_, rfl⟩
  have hskipCode : evalProgram.CodeAt 40 (skipTokCode 40 4 27) := codeAt_of_prefix ⟨_, rfl⟩
  have hj_lt : j < x.formula.tokens.length := Nat.lt_trans hjc hc
  have hSj_le : j + S.tokens.length ≤ x.formula.tokens.length := by
    have hlen := congrArg List.length hdropS
    simp only [List.length_drop, List.length_append] at hlen
    omega
  have hj_off_lt : off x j < off x c := tokOff_strictMono _ hjc hc.le
  have hj_off_le := off_le_B hB j
  have hSend_le := off_le_B hB (j + S.tokens.length)
  have hposB := off_le_B hB c
  set par' := if c < j + S.tokens.length then off x j else par
  have hpar'B : par' ≤ B := by
    dsimp only [par']
    split_ifs <;> assumption
  have hend := reaches_endPosCode x (regs := [tlen x, off x c, v, par, off x j, off x j, bal])
    hendCode (by decide) (by simp) (by simp) hdropS hSj_le hB
    (by simp [hB, hposB, hv, hpar, hj_off_le, hbal]) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at hend
  have hskip := reaches_skipTokCode x
    (regs := [tlen x, off x c, v, par', off x j, off x (j + S.tokens.length), 0])
    hskipCode (by simp) hj_lt rfl hB (by simp [hB, hposB, hv, hpar'B, hj_off_le, hSend_le])
  simp only [List.set_cons_succ, List.set_cons_zero] at hskip
  refine ⟨off x (j + S.tokens.length), hSend_le, ?_⟩
  cp_step [hj_off_lt]
  cp_step
  refine hend.trans ?_
  by_cases hlt : c < j + S.tokens.length
  · have hoff_lt := (tokOff_lt_iff x.formula.tokens hc.le hSj_le).mpr hlt
    simp only [par', hlt, ↓reduceIte] at hskip ⊢
    cp_step [hoff_lt]
    cp_step
  · have hoff_ge := mt (tokOff_lt_iff x.formula.tokens hc.le hSj_le).mp hlt
    simp only [par', hlt, ↓reduceIte] at hskip ⊢
    cp_step [hoff_ge]

private theorem reaches_findParent_loop (x : FormulaValueInstance) {B c v lo hi : ℕ}
    (hhi : hi ≤ c) (hc : c < x.formula.tokens.length) (hB : tlen x ≤ B) (hv : v ≤ B)
    {I : ℕ → Prop} (hIB : ∀ par, I par → par ≤ B)
    (hstep : ∀ j, lo ≤ j → j < hi →
      ∀ (S : Formula Boolean.signature x.arity) (suf : List FormulaToken),
        x.formula.tokens.drop j = S.tokens ++ suf → ∀ par, I par →
          I (if c < j + S.tokens.length then off x j else par)) :
    ∀ j, lo ≤ j → j ≤ hi → ∀ par cur bal, I par → cur ≤ B → bal ≤ B →
      ∃ par' cur' bal', I par' ∧ cur' ≤ B ∧ bal' ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨27, [tlen x, off x c, v, par, off x j, cur, bal]⟩
          ⟨27, [tlen x, off x c, v, par', off x hi, cur', bal']⟩ := by
  intro j hlo hjhi
  induction h : hi - j generalizing j with
  | zero =>
    obtain rfl : j = hi := by omega
    intro par cur bal hI hcur hbal
    exact ⟨par, cur, bal, hI, hcur, hbal, Reaches.refl _⟩
  | succ _ ih =>
    intro par cur bal hI hcur hbal
    obtain ⟨S, suf, hdropS⟩ := exists_subtree_at x.formula j (by omega)
    obtain ⟨cur₁, hcur₁, hst⟩ :=
      reaches_findParent_step x (by omega) hc hdropS hB hv (hIB par hI) hcur hbal
    obtain ⟨par', cur', bal', hI', hcur', hbal', hrest⟩ :=
      ih (j + 1) (by omega) (by omega) (by omega) _ cur₁ 0
        (hstep j hlo (by omega) S suf hdropS par hI) hcur₁ (Nat.zero_le B)
    exact ⟨par', cur', bal', hI', hcur', hbal', hst.trans hrest⟩

/-- Ascend from a non-root child `c > 0` at `L_ASCEND = 21` to label `43` after locating its
immediate parent `p < c`. -/
private theorem reaches_ascend_to_parent (x : FormulaValueInstance)
    {B p c r3 r4 r5 r6 : ℕ} {v : Bool} (hp : IsParent x p c)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r5' r6', r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨21, [tlen x, off x c, v.toNat, r3, r4, r5, r6]⟩
        ⟨43, [tlen x, off x c, v.toNat, off x p, off x c, r5', r6']⟩ := by
  obtain ⟨Gp, restp, hdrop_p, hc_in_p⟩ := hp.contains
  have hlt := hp.lt
  have hpos_gt : 0 < off x c := by
    simpa only [off, tokOff_zero] using
      tokOff_strictMono x.formula.tokens (by omega : 0 < c) hp.hc.le
  have hvB : v.toNat ≤ B := (Bool.toNat_le v).trans (by omega)
  have hpcB := off_le_B hTlenB c
  have hppB := off_le_B hTlenB p
  obtain ⟨par₁, cur₁, bal₁, hpar₁, hcur₁, hbal₁, hph1⟩ :=
    reaches_findParent_loop x (lo := 0) (hi := p) hlt.le hp.hc hTlenB hvB
      (I := (· ≤ B)) (fun _ h => h)
      (fun j _ _ _ _ _ _ hpar => by
        split_ifs
        · exact off_le_B hTlenB j
        · exact hpar)
      0 (Nat.zero_le _) (Nat.zero_le _) 0 r5 r6 (Nat.zero_le B) hr5 hr6
  obtain ⟨cur₂, hcur₂, hstp⟩ :=
    reaches_findParent_step x hlt hp.hc hdrop_p hTlenB hvB hpar₁ hcur₁ hbal₁
  simp only [hc_in_p, ↓reduceIte] at hstp
  obtain ⟨par₂, cur', bal', rfl, hcur', hbal', hph2⟩ :=
    reaches_findParent_loop x (lo := p + 1) (hi := c) le_rfl hp.hc hTlenB hvB
      (I := (· = off x p)) (fun _ h => h ▸ hppB)
      (fun j hlo hjc S suf hdropS _ hpar => by
        have hle := hp.between j (by omega) hjc S suf hdropS
        simp [show ¬ c < j + S.tokens.length by omega, hpar])
      (p + 1) le_rfl hlt (off x p) cur₂ 0 rfl hcur₂ (Nat.zero_le B)
  refine ⟨cur', bal', hcur', hbal', ?_⟩
  cp_step [hpos_gt]
  cp_step
  cp_step
  refine (((show _ from hph1).trans hstp).trans hph2).trans ?_
  cp_step

/-! ### Main structural induction for stackless Lynch (1977) evaluation -/

/-- Specification of subtree evaluation by `evalProgram` from `L_ENTER = 2` to `L_ASCEND = 21`. -/
private def EvalSubtreeSpec (x : FormulaValueInstance) (B : ℕ)
    (G : Formula Boolean.signature x.arity) : Prop :=
  ∀ (k r2 r3 r4 r5 r6 : ℕ) (suf : List FormulaToken),
    x.formula.tokens.drop k = G.tokens ++ suf →
    k + G.tokens.length ≤ x.formula.tokens.length →
    r2 ≤ B → r3 ≤ B → r4 ≤ B → r5 ≤ B → r6 ≤ B →
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [tlen x, off x k, r2, r3, r4, r5, r6]⟩
        ⟨21, [tlen x, off x k, (evalVal x G).toNat, r3', r4', r5', r6']⟩

/-- Shared first-child evaluation phase for both `.not` (`isBinary = false`, delta `5`) and binary
gates (`isBinary = true`, delta `7`): descends from `k` to `k + 1`, evaluates `F0`, and ascends
back to parent `k` at label `43`. -/
private theorem reaches_eval_firstChild (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    {isBinary : Bool} {F0 H : Formula Boolean.signature x.arity}
    {k r2 r3 r4 r5 r6 : ℕ} {suf suf0 : List FormulaToken}
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hdrop0 : x.formula.tokens.drop (k + 1) = F0.tokens ++ suf0)
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hlen : 1 + F0.tokens.length ≤ H.tokens.length)
    (hbit1 : (encFormulaValue x)[2 * (off x k + 1) + 1]? = some true)
    (hbit3 : (encFormulaValue x)[2 * (off x k + 3) + 1]? = some isBinary)
    (hoff1 : off x k + (if isBinary then 7 else 5) = off x (k + 1))
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B)
    (ih0 : EvalSubtreeSpec x B F0) :
    ∃ r5₂ r6₂, r5₂ ≤ B ∧ r6₂ ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [tlen x, off x k, r2, r3, r4, r5, r6]⟩
        ⟨43, [tlen x, off x (k + 1), (evalVal x F0).toNat, off x k, off x (k + 1), r5₂, r6₂]⟩ := by
  have hpos0 := formula_tokens_pos F0
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  obtain ⟨r3₁, r4₁, r5₁, r6₁, hr3₁, hr4₁, hr5₁, hr6₁, hsub0⟩ :=
    ih0 (k + 1) r2 r3 r4 r5 r6 suf0 hdrop0 (by omega) hr2 hr3 hr4 hr5 hr6
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hasc⟩ := reaches_ascend_to_parent x
    (IsParent.firstChild x hdrop hk (by omega)) hB hTlenB hr3₁ hr4₁ hr5₁ hr6₁
  refine ⟨r5₂, r6₂, hr5₂, hr6₂, ?_⟩
  cp_step [hbit1]
  cases isBinary
  · simp only [Bool.false_eq_true, ↓reduceIte] at hoff1
    cp_step [hbit3]
    cp_step [hoff1]
    exact hsub0.trans hasc
  · simp only [↓reduceIte] at hoff1
    cp_step [hbit3]
    cp_step [hoff1]
    exact hsub0.trans hasc

/-- Second-child evaluation phase for `reaches_eval_binary`: advances `r1` from the left child `F0`
to the right child `F1` via `endPosCode`, evaluates `F1`, finds parent `k`, and returns to
`L_ASCEND = 21` at `k` with `val = (evalVal x F1).toNat`. -/
private theorem reaches_eval_rightChild (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    {F0 F1 H : Formula Boolean.signature x.arity} {k v0Nat r5₂ r6₂ : ℕ} {suf : List FormulaToken}
    (hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1)
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hdrop0 : x.formula.tokens.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hoff1 : off x k + 7 = off x (k + 1))
    (hbit3 : (encFormulaValue x)[2 * (off x k + 3) + 1]? = some true)
    (hv0B : v0Nat ≤ B) (hr5₂ : r5₂ ≤ B) (hr6₂ : r6₂ ≤ B) (ih1 : EvalSubtreeSpec x B F1) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨51, [tlen x, off x (k + 1), v0Nat, off x k, off x (k + 1), r5₂, r6₂]⟩
        ⟨21, [tlen x, off x k, (evalVal x F1).toNat, r3', r4', r5', r6']⟩ := by
  have hendCode51 : evalProgram.CodeAt 51 (endPosCode 51 1 6 2) := codeAt_of_prefix ⟨_, rfl⟩
  have hpos0 := formula_tokens_pos F0
  have hpos1 := formula_tokens_pos F1
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  have hc2_lt : k + 1 + F0.tokens.length < x.formula.tokens.length := by omega
  have hp2B := off_le_B hTlenB (k + 1 + F0.tokens.length)
  have h51_2 := reaches_endPosCode x
    (regs := [tlen x, off x (k + 1), v0Nat, off x k, off x (k + 1), r5₂, r6₂])
    hendCode51 (by decide) (by simp) (by simp)
    hdrop0 (by omega) hTlenB (by simp [hTlenB, hp1B, hv0B, hpB, hr5₂, hr6₂]) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at h51_2
  obtain ⟨r3₃, r4₃, r5₃, r6₃, hr3₃, hr4₃, hr5₃, hr6₃, hsub1⟩ :=
    ih1 (k + 1 + F0.tokens.length) v0Nat (off x k) (off x (k + 1)) r5₂ 0 suf
      (tokens_drop_right hdrop0) (by omega) hv0B hpB hp1B hr5₂ (Nat.zero_le B)
  have hv1B : (evalVal x F1).toNat ≤ B := (Bool.toNat_le _).trans (by omega)
  obtain ⟨r5₄, r6₄, hr5₄, hr6₄, hasc2⟩ := reaches_ascend_to_parent x
    (IsParent.rightChild x hlenH hdrop hdrop0 hk) hB hTlenB hr3₃ hr4₃ hr5₃ hr6₃
  have hright_lt : off x k + 7 < off x (k + 1 + F0.tokens.length) := by
    rw [hoff1]
    exact tokOff_strictMono x.formula.tokens (by omega) hc2_lt.le
  refine ⟨off x k, off x (k + 1 + F0.tokens.length), r5₄, r6₄,
    hpB, hp2B, hr5₄, hr6₄, ((h51_2.trans hsub1).trans hasc2).trans ?_⟩
  cp_step [hbit3]
  cp_step [hright_lt]
  cp_step

private theorem reaches_binary_shortCircuit (x : FormulaValueInstance) {B k r5₂ r6₂ : ℕ}
    {isOr : Bool} (hTlenB : tlen x ≤ B) (h1B : 1 ≤ B)
    (hbit5 : (encFormulaValue x)[2 * (off x k + 5) + 1]? = some isOr)
    (hr5₂ : r5₂ ≤ B) (hr6₂ : r6₂ ≤ B) :
    evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨48, [tlen x, off x (k + 1), isOr.toNat, off x k, off x (k + 1), r5₂, r6₂]⟩
      ⟨21, [tlen x, off x k, isOr.toNat, off x k, off x (k + 1), r5₂, r6₂]⟩ := by
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  cases isOr
  · simp only [Bool.toNat_false]
    cp_step [hbit5]
    cp_step
    cp_step
  · simp only [Bool.toNat_true]
    cp_step [hbit5]
    cp_step
    cp_step

private theorem reaches_binary_toRight (x : FormulaValueInstance) {B k r5₂ r6₂ : ℕ}
    {isOr : Bool} (hTlenB : tlen x ≤ B) (h1B : 1 ≤ B)
    (hbit5 : (encFormulaValue x)[2 * (off x k + 5) + 1]? = some isOr)
    (hr5₂ : r5₂ ≤ B) (hr6₂ : r6₂ ≤ B) :
    evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨48, [tlen x, off x (k + 1), (!isOr).toNat, off x k, off x (k + 1), r5₂, r6₂]⟩
      ⟨51, [tlen x, off x (k + 1), (!isOr).toNat, off x k, off x (k + 1), r5₂, r6₂]⟩ := by
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  cases isOr
  · simp only [Bool.not_false, Bool.toNat_true]
    cp_step [hbit5]
    cp_step
  · simp only [Bool.not_true, Bool.toNat_false]
    cp_step [hbit5]
    cp_step

/-- Shared binary-gate evaluation step for `reaches_eval_subtree` (handles both `.and` with
`isOr = false` and `.or` with `isOr = true`, including Lynch short-circuiting on the left child). -/
private theorem reaches_eval_binary (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    {isOr : Bool} {F0 F1 H : Formula Boolean.signature x.arity}
    (htok : H.tokens = (if isOr then FormulaToken.or else FormulaToken.and) ::
      (F0.tokens ++ F1.tokens))
    (heval_eq : evalVal x H =
      if isOr then (evalVal x F0 || evalVal x F1) else (evalVal x F0 && evalVal x F1))
    (ih0 : EvalSubtreeSpec x B F0) (ih1 : EvalSubtreeSpec x B F1) :
    EvalSubtreeSpec x B H := by
  intro k r2 r3 r4 r5 r6 suf hdrop hk hr2 hr3 hr4 hr5 hr6
  have hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1 := by
    rw [htok, List.length_cons, List.length_append]
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop0⟩ := tokens_drop_cons hklt (htok ▸ hdrop)
  rw [List.append_assoc] at hdrop0
  have hoff1 : off x k + 7 = off x (k + 1) := by
    rw [off, off, tokOff_succ _ hklt, htk]
    cases isOr <;> simp [encFormulaToken]
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  have hbit1 := w_tok_bit1 x hklt htk (by cases isOr <;> rfl)
  have hbit3 := w_tok_bit3 x hklt htk (by cases isOr <;> rfl)
  have hbit5 := w_tok_bit5 x hklt htk (b := isOr) (by cases isOr <;> rfl)
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hfc⟩ := reaches_eval_firstChild x hB hTlenB (isBinary := true)
    hdrop hdrop0 hk (by omega) hbit1 hbit3 hoff1 hr2 hr3 hr4 hr5 hr6 ih0
  have hv0B : (evalVal x F0).toNat ≤ B := (Bool.toNat_le _).trans (by omega)
  by_cases hsc : evalVal x F0 = isOr
  · have hval : evalVal x H = evalVal x F0 := by
      rw [heval_eq]
      cases isOr <;> simp [hsc]
    refine ⟨off x k, off x (k + 1), r5₂, r6₂, hpB, hp1B, hr5₂, hr6₂, hval ▸ hfc.trans ?_⟩
    cp_step [hbit3]
    cp_step [hoff1]
    rw [hsc]
    exact reaches_binary_shortCircuit x hTlenB (by omega) hbit5 hr5₂ hr6₂
  · have hv0_ne : evalVal x F0 = !isOr := by cases isOr <;> cases h0 : evalVal x F0 <;> simp_all
    obtain ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6', hright⟩ :=
      reaches_eval_rightChild x hB hTlenB hlenH hdrop hdrop0 hk hoff1 hbit3 hv0B hr5₂ hr6₂ ih1
    have hval : evalVal x H = evalVal x F1 := by
      rw [heval_eq]
      cases isOr <;> simp [hv0_ne]
    refine ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6', hval ▸ hfc.trans ?_⟩
    cp_step [hbit3]
    cp_step [hoff1]
    rw [hv0_ne] at hright ⊢
    exact (reaches_binary_toRight x hTlenB (by omega) hbit5 hr5₂ hr6₂).trans hright

private theorem reaches_eval_not (x : FormulaValueInstance) {B : ℕ}
    {args : Fin (Boolean.signature.Arity Boolean.Op.not) → Formula Boolean.signature x.arity}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (hTlenB : tlen x ≤ B)
    (ih : EvalSubtreeSpec x B (args 0)) :
    EvalSubtreeSpec x B (Formula.gate (σ := Boolean.signature) Boolean.Op.not args) := by
  intro k r2 r3 r4 r5 r6 suf hdrop hk hr2 hr3 hr4 hr5 hr6
  simp only [Formula.tokens, List.length_cons] at hk
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop0⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
  have hoff1 : off x k + 5 = off x (k + 1) := by
    rw [off, off, tokOff_succ x.formula.tokens hklt, htk]
    simp [encFormulaToken]
  have hpB := off_le_B hTlenB k
  have hp1B := off_le_B hTlenB (k + 1)
  have hbit1 := w_tok_bit1 x hklt htk rfl
  have hbit3 := w_tok_bit3 x hklt htk rfl
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hfc⟩ := reaches_eval_firstChild x hB hTlenB (isBinary := false)
    hdrop hdrop0 (by simpa only [Formula.tokens, List.length_cons] using hk)
    (by rw [Formula.tokens, List.length_cons, Nat.add_comm]) hbit1 hbit3 hoff1
    hr2 hr3 hr4 hr5 hr6 ih
  have hv0B : (evalVal x (args 0)).toNat ≤ B := (Bool.toNat_le _).trans (by omega)
  have hnot_eq : 1 - (evalVal x (args 0)).toNat = (!(evalVal x (args 0))).toNat := by
    cases evalVal x (args 0) <;> rfl
  refine ⟨off x k, off x (k + 1), r5₂, r6₂, hpB, hp1B, hr5₂, hr6₂, hfc.trans ?_⟩
  cp_step [hbit3]
  cp_step
  cp_step [hnot_eq, evalVal, Formula.eval_gate, Boolean.interpretation]

/-- **Core subtree evaluation invariant**: starting at `L_ENTER = 2` with `r1` pointing to the
prefix offset of any subformula `G` inside `x.formula`, `evalProgram` evaluates `G` without a
recursion stack and reaches `L_ASCEND = 21` with `r1` restored to the root of `G` and
`r2 = (evalVal x G).toNat`. -/
private theorem reaches_eval_subtree (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B) (G : Formula Boolean.signature x.arity) :
    EvalSubtreeSpec x B G := by
  have hlen_w := length_encFormulaValue x
  have hTlenB : tlen x ≤ B := by omega
  induction G with
  | input i =>
    intro k r2 r3 r4 r5 r6 suf hdrop hk hr2 hr3 hr4 hr5 hr6
    simp only [Formula.tokens, List.length_singleton] at hk
    have hklt : k < x.formula.tokens.length := by omega
    obtain ⟨htk, -⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
    have hpB := off_le_B hTlenB k
    obtain ⟨r3', r4', r5', hr3', hr4', hr5', hread⟩ :=
      reaches_readInput x hklt htk hB hr2 hr3 hr4 hr5 hr6
    refine ⟨r3', r4', r5', r6, hr3', hr4', hr5', hr6, ?_⟩
    cp_step [w_tok_bit1 x hklt htk rfl]
    cp_step [w_tok_bit3 x hklt htk rfl]
    exact hread
  | gate op args ih =>
    cases op with
    | const c =>
      intro k r2 r3 r4 r5 r6 suf hdrop hk hr2 hr3 hr4 hr5 hr6
      simp only [Formula.tokens, List.length_singleton] at hk
      have hklt : k < x.formula.tokens.length := by omega
      obtain ⟨htk, -⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
      have hpB := off_le_B hTlenB k
      have hbit5 := w_tok_bit5 x hklt htk rfl
      refine ⟨r3, r4, r5, r6, hr3, hr4, hr5, hr6, ?_⟩
      cp_step [w_tok_bit1 x hklt htk rfl]
      cp_step [w_tok_bit3 x hklt htk rfl]
      cases c
      · cp_step [hbit5]
        cp_step [evalVal, Formula.eval_gate, Boolean.interpretation, Bool.toNat_false]
      · cp_step [hbit5]
        cp_step [evalVal, Formula.eval_gate, Boolean.interpretation, Bool.toNat_true]
    | not => exact reaches_eval_not x hB hTlenB (ih 0)
    | and => exact reaches_eval_binary x hB hTlenB (isOr := false) rfl rfl (ih 0) (ih 1)
    | or => exact reaches_eval_binary x hB hTlenB (isOr := true) rfl rfl (ih 0) (ih 1)

private theorem reaches_evalProgram_scanTlen (x : FormulaValueInstance) {B : ℕ}
    (hTlenB : tlen x ≤ B) :
    ∀ j ≤ tlen x,
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨0, [j, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [tlen x, 0, 0, 0, 0, 0, 0]⟩ := by
  intro j hj
  induction h : tlen x - j generalizing j with
  | zero =>
    obtain rfl : j = tlen x := by omega
    have hend : (encFormulaValue x)[2 * tlen x]? = some false := by
      rw [encFormulaValue_apply]
      exact getElem?_delimit_append_length (encFormula x.formula) (List.ofFn x.input)
    cp_step [hend]
  | succ _ ih =>
    have hjlt : j < (encFormula x.formula).length := by
      dsimp only [tlen] at h
      omega
    have hmark : (encFormulaValue x)[2 * j]? = some true := by
      rw [encFormulaValue_apply]
      exact (getElem?_delimit_append (encFormula x.formula) (List.ofFn x.input) hjlt).1
    cp_step [hmark]
    cp_step
    exact ih (j + 1) (by omega) (by omega)

/-- Full run of `evalProgram` on `encFormulaValue x`: counts `Tlen`, evaluates the root formula
at offset `0`, and halts with `encBool (evalVal x x.formula)`. -/
private theorem reaches_evalProgram (x : FormulaValueInstance) :
    ∃ s, evalProgram.Reaches (encFormulaValue x)
        (evalProgram.Running (((encFormulaValue x).length + 1) ^ 2)) evalProgram.init s ∧
      evalProgram.instr s.label = .halt (encBool (evalVal x x.formula)) ∧
      ∀ r ∈ s.regs, r ≤ ((encFormulaValue x).length + 1) ^ 2 := by
  set B := ((encFormulaValue x).length + 1) ^ 2
  have hB : 2 * (encFormulaValue x).length + 1 ≤ B := by
    dsimp only [B]
    nlinarith
  have hlen_w := length_encFormulaValue x
  have hTlenB : tlen x ≤ B := by omega
  obtain ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6', heval⟩ :=
    reaches_eval_subtree x hB x.formula 0 0 0 0 0 0 []
      (by simp) (by simp) (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) (Nat.zero_le B)
  simp only [off, tokOff_zero] at heval
  have hhead := (reaches_evalProgram_scanTlen x hTlenB 0 (Nat.zero_le _)).trans heval
  cases hv : evalVal x x.formula
  · rw [hv, Bool.toNat_false] at hhead
    refine ⟨⟨24, [tlen x, 0, 0, r3', r4', r5', r6']⟩, hhead.trans ?_, rfl,
      by simp [hTlenB, hr3', hr4', hr5', hr6']⟩
    cp_step
    cp_step
  · rw [hv, Bool.toNat_true] at hhead
    refine ⟨⟨23, [tlen x, 0, 1, r3', r4', r5', r6']⟩, hhead.trans ?_, rfl,
      by simp [hTlenB, hr3', hr4', hr5', hr6', show 1 ≤ B by omega]⟩
    cp_step
    cp_step

end FormulaValue

/-! ### Headline theorems -/

/-- **Evaluating an arbitrary De Morgan Boolean formula is computable in deterministic logarithmic
space** [Lynch1977]. Works on arbitrary unbalanced (linear-depth) formulas without a recursion
stack. -/
@[fun_prop]
theorem computableInLogSpace_evalFormula :
    ComputableInLogSpace
      (fun x : FormulaValueInstance => x.formula.eval Boolean.interpretation x.input)
      encFormulaValue encBool :=
  FormulaValue.evalProgram.computableInLogSpace_of_reaches 2 FormulaValue.reaches_evalProgram

/-- **Lynch (1977)**: Deterministic logarithmic-space evaluation of arbitrary (possibly deeply
unbalanced) De Morgan Boolean formulas (`FormulaValue ∈ L`) [Lynch1977]. -/
theorem formulaValue_mem_L : FormulaValue ∈ L encFormulaValue :=
  ⟨fun x => x.formula.eval Boolean.interpretation x.input,
    computableInLogSpace_evalFormula, fun _ => Iff.rfl⟩

end Cslib.Complexity
