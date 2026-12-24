/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprPolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
import CslibFrontier.Computability.Circuit.Boolean.WireExprSupportPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.PrefixDrop
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time range bounds and input images of wire expressions

`WireExpr.rangeBound f n` bounds the values of `f` below `n`, and `WireExpr.inputImage f m lo hi`
is an interval containing every input below `m` whose value lies in `[lo, hi)`. Both are
computed here on the preorder tokens of `f` (`eWireExpr`) by stack machines in the style of
`wEvalRun`: a command bounds or images the subtree at a token position, and the parent combines
the results on the value stack. The range machine adds two bounds or takes their maximum, and
the image machine joins the image of a `cond` node's low branch with the shifted image of its high
branch (`intervalUnion`, `shiftInterval`). Each machine halts within three steps per token, and
every step raises the position and bit-size bounds by at most the encoded length of the tokens
plus a constant (and, for images, the bit size of `lo`), so both are polynomial-time.

The image of `digits R hi lo` with an affine `hi` needs `lo.rangeBound R`. The image machine
reads it off the range machine started at the token of `lo`.

## Main definitions

* `Cslib.Circuits.Boolean.wRangeRun`: the range machine on a token list.

## Main results

* `Cslib.Circuits.Boolean.wRangeRun_eq`: started at a position from which `toks` contains the
  tokens of `f`, the range machine computes `f.rangeBound`.
* `Cslib.Circuits.Boolean.wireExpr_rangeBound_polyTime`: `WireExpr.rangeBound` is
  polynomial-time under `eWireExpr` and a binary input.
* `Cslib.Circuits.Boolean.wireRangeBound_size_le`: the bit size of a range bound is at most the
  input's plus a quadratic term in the encoded length of the expression.
* `Cslib.Circuits.Boolean.wireExpr_inputImage_polyTime`: `WireExpr.inputImage` is
  polynomial-time under `eWireExpr` and binary `m`, `lo` and `hi`, with binary endpoints.
* `Cslib.Circuits.Boolean.wireInputImage_endpoints_le`: the lower endpoint of an image has bit
  size at most `lo`'s plus the encoded length of the expression, and the upper one is at most `m`.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] unary_add' binary_add' binary_sub' binary_mul' binary_div' binary_lt'
  binary_le' binary_max' binary_min' intervalUnion_polyTime shiftInterval_polyTime

/-! ### The range machine -/

/-- Command of the range machine: `.inl (pos, n)` bounds the subtree at token `pos` below `n`,
`.inr (.inl pos)` bounds the subtree at `pos` below the top value, and `.inr (.inr b)` replaces
the top two values by their maximum if `b` and by their sum otherwise. -/
private abbrev WRangeCmd := (ℕ × ℕ) ⊕ (ℕ ⊕ Bool)

/-- Encoding of `WRangeCmd`: token positions in unary, inputs in binary. -/
private abbrev eWRangeCmd : WRangeCmd ↪ List Bool :=
  encSum (encProd encUnary encNat) (encSum encUnary encBool)

/-- The maximum of `v₁` and `v₂` if `b`, their sum otherwise. -/
private def wRangeCombine (b : Bool) (v₁ v₂ : ℕ) : ℕ :=
  if b then max v₁ v₂ else v₁ + v₂

/-- The step of `.inl (pos, n)` once the token at `pos` is read. -/
private def wRangeTok (pos n : ℕ) (cs : List WRangeCmd) (vs : List ℕ) :
    WireTok → List WRangeCmd × List ℕ
  | .affine a b => (cs, (WireExpr.affine a b).rangeBound n :: vs)
  | .digits R hiSz =>
    (.inl (pos + 1, n) :: .inl (pos + 1 + hiSz, max R n) :: .inr (.inr false) :: cs, vs)
  | .cond _ _ loSz => (.inl (pos + 1, n) :: .inl (pos + 1 + loSz, n) :: .inr (.inr true) :: cs, vs)
  | .comp fSz => (.inl (pos + 1 + fSz, n) :: .inr (.inl (pos + 1)) :: cs, vs)
  | .table l => (cs, (WireExpr.table l).rangeBound n :: vs)

/-- One step of the range machine on the token list `toks`. A missing token bounds by `0`. -/
private def wRangeStep (toks : List WireTok) : List WRangeCmd × List ℕ → List WRangeCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.inl (pos, n) :: cs, vs) => toks[pos]?.elim (cs, 0 :: vs) (wRangeTok pos n cs vs)
  | (.inr (.inl pos) :: cs, v :: vs) => (.inl (pos, v) :: cs, vs)
  | (.inr (.inl _) :: cs, []) => (cs, [])
  | (.inr (.inr b) :: cs, v₂ :: v₁ :: vs) => (cs, wRangeCombine b v₁ v₂ :: vs)
  | (.inr (.inr _) :: cs, vs) => (cs, vs)

/-- The range machine: `3 * toks.length` steps from bounding the subtree at token `pos` below `n`,
then the top value (`0` if the value stack is empty). -/
def wRangeRun (toks : List WireTok) (pos n : ℕ) : ℕ :=
  (((wRangeStep toks)^[3 * toks.length] ([.inl (pos, n)], [])).2).headD 0

/-- Positions are at most `P` and inputs have bit size at most `B`. -/
private def wRangeCmdOk (P B : ℕ) : WRangeCmd → Prop
  | .inl (pos, n) => pos ≤ P ∧ n.size ≤ B
  | .inr (.inl pos) => pos ≤ P
  | .inr (.inr _) => True

private theorem wRangeStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WRangeCmd × List ℕ}
    (h : StackBounds C V (wRangeCmdOk P B) (fun v => v.size ≤ B) st) :
    let M := (encList eWireTok toks).length + 6
    StackBounds (C + 2) (V + 1) (wRangeCmdOk (P + M) (B + M)) (fun v => v.size ≤ B + M)
      (wRangeStep toks st) := by
  set M := (encList eWireTok toks).length + 6
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_) (fun _ hv => hv.trans (Nat.le_add_right ..))
    (fun _ => rfl) ?_
  · rcases c with ⟨pos, n⟩ | pos | b <;> simp only [wRangeCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  rcases cmd with ⟨pos, n⟩ | pos | b <;> simp only [wRangeCmdOk] at hcmd
  · simp only [wRangeStep]
    cases htok : toks[pos]? with
    | none => exact push 0 (by simp)
    | some tok =>
      have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
      have pushAll (cmds : List WRangeCmd) (hlen : cmds.length ≤ 3)
          (hcmds : List.Forall (wRangeCmdOk (P + M) (B + M)) cmds) :
          StackBounds (C + 2) (V + 1) (wRangeCmdOk (P + M) (B + M)) (fun v => v.size ≤ B + M)
            (cmds ++ rest, vs) :=
        StackBounds.pushCmds hC (by omega) hV (List.forall_iff_forall_mem.1 hcmds) hrest hvs'
      have : (1 : ℕ).size = 1 := Nat.size_one
      simp only [Option.elim]
      cases tok with simp only [wireTokBits] at htb
      | affine a b =>
        have := Nat.size_add_le_max (a * n + b) 1
        have := Nat.size_add_le_max (a * n) b
        have := Nat.size_mul_le a n
        refine push _ ?_
        simp only [WireExpr.rangeBound]
        omega
      | table l =>
        have := Nat.size_add_le_max (l.sum + n) 1
        have := Nat.size_add_le_max l.sum n
        have := (Nat.size_sum_le fun x hx => List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
          (Nat.add_le_add_left (Nat.size_le_self l.length) _)
        refine push _ ?_
        simp only [WireExpr.rangeBound]
        omega
      | digits R s | cond R _ s =>
        have : (max R n).size ≤ max R.size n.size :=
          (Monotone.map_max (f := Nat.size) fun _ _ => Nat.size_le_size).le
        exact pushAll [_, _, _] (by simp) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      | comp fSz =>
        exact pushAll [_, _] (by simp) ⟨⟨by omega, by omega⟩, show pos + 1 ≤ P + M by omega⟩
  · exact StackBounds.applyTop (fun v => (.inl (pos, v) : WRangeCmd))
      (fun l => wRangeStep toks (.inr (.inl pos) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun v hv => ⟨by omega, by omega⟩
  · exact StackBounds.binVal (wRangeCombine b) (fun l => wRangeStep toks (.inr (.inr b) :: rest, l))
      hC (Nat.le_add_right ..) hV hrest hvs hvs' fun x y hx hy => by
        have := Nat.size_add_le_max x y
        have := Nat.size_le_size (show max x y ≤ x + y by omega)
        cases b <;> simp only [wRangeCombine, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The value computed by the range machine has bit size at most the input's plus
`3 * toks.length * (|toks| + 6)`, where `|toks|` is the encoded length of the tokens. -/
theorem wRangeRun_size_le (toks : List WireTok) (pos n : ℕ) :
    (wRangeRun toks pos n).size ≤
      n.size + 3 * toks.length * ((encList eWireTok toks).length + 6) :=
  StackBounds.val_headD_iterate wRangeCmdOk (fun B v => v.size ≤ B) (wRangeStep toks) 2 _ _
    (show wRangeCmdOk pos n.size (.inl (pos, n)) from ⟨le_rfl, le_rfl⟩) (wRangeStep_ok toks) _ 0
    fun _ => Nat.zero_le _

private theorem wRangeStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × List WRangeCmd × List ℕ => wRangeStep q.1 q.2)
      (encProd (encList eWireTok) (encStackPair eWRangeCmd encNat))
      (encStackPair eWRangeCmd encNat) := by
  let encS := encProd (encList eWireTok) (encStackPair eWRangeCmd encNat)
  let encOut := encStackPair eWRangeCmd encNat
  refine (optionElimWithInput (encA := encS) (encB := eWRangeCmd) (encC := encOut)
    (value := fun q : List WireTok × List WRangeCmd × List ℕ => q.2.1.head?)
    (fallback := fun q => ([], q.2.2))
    (body := fun q c => wRangeStep q.1 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> rfl
  let encSC := encProd encS eWRangeCmd
  refine (sumElimWithInput (eg := encSC) (ed := encOut) (value := fun p => p.2)
    (left := fun p c => wRangeStep p.1.1 (.inl c :: p.1.2.1.tail, p.1.2.2))
    (right := fun p c => wRangeStep p.1.1 (.inr c :: p.1.2.1.tail, p.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inl (pos, n)`: read the token at `pos`, then dispatch on it
    let encP := encProd encSC (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eWireTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (wireTok_cases_polyTime (encIn := encProd encP eWireTok) (t := Prod.snd)
        (F := fun q t => wRangeTok q.1.2.1 q.1.2.2 q.1.1.1.2.1.tail q.1.1.1.2.2 t) (by polytime)
        ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals polytime [wRangeTok, WireExpr.rangeBound]
  · let encR := encProd encSC (encSum encUnary encBool)
    refine (sumElimWithInput (eg := encR) (ed := encOut) (value := fun p => p.2)
      (left := fun p pos => wRangeStep p.1.1.1 (.inr (.inl pos) :: p.1.1.2.1.tail, p.1.1.2.2))
      (right := fun p b => wRangeStep p.1.1.1 (.inr (.inr b) :: p.1.1.2.1.tail, p.1.1.2.2))
      (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
    · -- `.inr (.inl pos)`: bound the subtree at `pos` below the top value
      exact (optionElimWithInput (encA := encProd encR encUnary) (encB := encNat) (encC := encOut)
        (value := fun p => p.1.1.1.2.2.head?)
        (fallback := fun p => (p.1.1.1.2.1.tail, []))
        (body := fun p v => (.inl (p.2, v) :: p.1.1.1.2.1.tail, p.1.1.1.2.2.tail))
        (by polytime) (by polytime) (by polytime)).of_enc_eq fun ⟨⟨⟨⟨_, _, vs⟩, _⟩, _⟩, _⟩ => by
        cases vs <;> rfl
    · -- `.inr (.inr b)`: combine the top two values
      exact (optionElimWithInput (encA := encProd encR encBool) (encB := encNat) (encC := encOut)
        (value := fun p => p.1.1.1.2.2.tail.head?)
        (fallback := fun p => (p.1.1.1.2.1.tail, p.1.1.1.2.2))
        (body := fun p v =>
          (p.1.1.1.2.1.tail, wRangeCombine p.2 v (p.1.1.1.2.2.headD 0) :: p.1.1.1.2.2.tail.tail))
        (by polytime) (by polytime) (by polytime [wRangeCombine])).of_enc_eq
        fun ⟨⟨⟨⟨_, _, vs⟩, _⟩, _⟩, _⟩ => by rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

/-- `wRangeRun` is polynomial-time in the tokens, the unary start position and the binary
input. -/
theorem wRangeRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {pos n : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wRangeRun (toks x) (pos x) (n x)) encIn encNat :=
  (stackRun_polyTime eWireTok eWRangeCmd encNat 0 (fun pos n => .inl (pos, n)) wRangeStep
    wRangeCmdOk (fun B v => v.size ≤ B) 2 6 5 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun {P B c} hc => by
      rcases c with ⟨pos, n⟩ | pos | b <;>
        enc_len [wRangeCmdOk, length_encNat_eq_size] at hc ⊢)
    (by
      intros
      rw [length_encNat_eq_size]
      omega)
    wRangeStep_ok (by polytime)
    wRangeStep_polyTime).comp ((ht.prod hp).prod hn)

open Cslib.ForMathlib.List in
private theorem wRangeStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : wireToFlat f <+: toks.drop pos) (n : ℕ) (cs : List WRangeCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wRangeStep toks)^[steps] (.inl (pos, n) :: cs, vs) = (cs, f.rangeBound n :: vs) := by
  induction f generalizing pos n cs vs with
  | affine _ _ | table _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wRangeStep, wRangeTok, h0, WireExpr.rangeBound]
  | digits R hi lo ihHi ihLo =>
    obtain ⟨h0, hhi, hlo⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) hhi n
      (.inl (pos + 1 + (wireToFlat hi).length, max R n) :: .inr (.inr false) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) hlo (max R n)
      (.inr (.inr false) :: cs) (hi.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), ?_, ?_⟩
    · simp only [wireToFlat, List.length_cons, List.length_append]
      omega
    · simp [Function.iterate_add_apply, wRangeStep, wRangeTok, wRangeCombine, h0, hr1, hr2,
        WireExpr.rangeBound]
  | cond R c lo hi ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo n
      (.inl (pos + 1 + (wireToFlat lo).length, n) :: .inr (.inr true) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) hhi n
      (.inr (.inr true) :: cs) (lo.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), ?_, ?_⟩
    · simp only [wireToFlat, List.length_cons, List.length_append]
      omega
    · simp [Function.iterate_add_apply, wRangeStep, wRangeTok, wRangeCombine, h0, hr1, hr2,
        WireExpr.rangeBound]
  | comp f g ihF ihG =>
    obtain ⟨h0, hf, hg⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) hg n
      (.inr (.inl (pos + 1)) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) hf (g.rangeBound n) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
    · simp only [wireToFlat, List.length_cons, List.length_append]
      omega
    · simp [Function.iterate_add_apply, wRangeStep, wRangeTok, h0, hr1, hr2, WireExpr.rangeBound]

private theorem wRangeRun_eq_of_prefix {toks : List WireTok} {pos : ℕ} {f : WireExpr}
    (hsub : wireToFlat f <+: toks.drop pos) (n : ℕ) : wRangeRun toks pos n = f.rangeBound n := by
  have hlen := hsub.length_le
  rw [List.length_drop] at hlen
  exact headD_iterate_of_run (wRangeStep toks) (wRangeStep_run toks pos f hsub n [] [])
    (by omega) rfl

/-- If the tokens of `f` occur in `toks` from position `pos` on, the range machine started at
`pos` computes `f.rangeBound`. -/
theorem wRangeRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?) (n : ℕ) :
    wRangeRun toks pos n = f.rangeBound n :=
  wRangeRun_eq_of_prefix (List.prefix_iff_getElem?.2 fun k hk => by
    rw [List.getElem?_drop, hsub k hk, List.getElem?_eq_getElem hk]) n

/-- `WireExpr.rangeBound` is polynomial-time under `eWireExpr` and a binary input. -/
theorem wireExpr_rangeBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (f x).rangeBound (n x)) encIn encNat :=
  (wRangeRun_polyTime (wireToFlat_polyTime hf) (const 0) hn).of_enc_eq fun x =>
    congrArg encNat (wRangeRun_eq_of_prefix (pos := 0) (by simp) (n x)).symm

/-- The range bound of a wire expression has bit size at most the input's plus
`3 * |eWireExpr f| * (|eWireExpr f| + 6)`. -/
theorem wireRangeBound_size_le (f : WireExpr) (n : ℕ) :
    (f.rangeBound n).size ≤ n.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 6) := by
  rw [← wRangeRun_eq_of_prefix (toks := wireToFlat f) (pos := 0) (by simp) n]
  have hlen := length_le_length_encList eWireTok (wireToFlat f)
  dsimp only [eWireExpr, Function.Embedding.coeFn_mk]
  exact (wRangeRun_size_le (wireToFlat f) 0 n).trans (by gcongr)

/-! ### The image machine -/

/-- Command of the image machine: `.inl (pos, m)` takes the image of `[lo, hi)` under the subtree
at token `pos` with inputs below `m`, and `.inr c` replaces the top two intervals `r₁` (below)
and `r₂` (on top) by `intervalUnion r₁ (shiftInterval c r₂)`. -/
private abbrev WImgCmd := (ℕ × ℕ) ⊕ ℕ

/-- Encoding of `WImgCmd`: token positions in unary, inputs and shifts in binary. -/
private abbrev eWImgCmd : WImgCmd ↪ List Bool := encSum (encProd encUnary encNat) encNat

/-- The image of `[lo, hi)` that keeps every input below `m`, or nothing if `[lo, hi)` is empty. -/
private def wImgAll (m lo hi : ℕ) : ℕ × ℕ :=
  if hi ≤ lo then (0, 0) else (0, m)

/-- The image under `digits R hiE loE` once the first token of `hiE` is read, where `rb` is
`loE.rangeBound R`. Only an affine `hiE` is analysed, by `WireExpr.digitsAffineImage`. -/
private def wImgDigits (R m lo hi rb : ℕ) : WireTok → ℕ × ℕ
  | .affine a b => WireExpr.digitsAffineImage R a b rb m lo hi
  | _ => wImgAll m lo hi

-- Leaf images: the lower endpoint is bounded by `lo` (by `lo.size + R.size` in bits for `digits`),
-- and the upper endpoint by `m`.
private theorem wImgAll_le (m lo hi : ℕ) : (wImgAll m lo hi).1 = 0 ∧ (wImgAll m lo hi).2 ≤ m := by
  unfold wImgAll
  split_ifs <;> simp

private theorem inputImage_affine_le (a b m lo hi : ℕ) :
    ((WireExpr.affine a b).inputImage m lo hi).1 ≤ lo ∧
      ((WireExpr.affine a b).inputImage m lo hi).2 ≤ m := by
  have := (Nat.div_le_self (lo - b) a).trans (Nat.sub_le lo b)
  have := min_le_left m ((hi - b + a - 1) / a)
  simp only [WireExpr.inputImage]
  split_ifs <;> omega

private theorem wImgDigits_le (R m lo hi rb : ℕ) (t : WireTok) :
    (wImgDigits R m lo hi rb t).1.size ≤ lo.size + R.size ∧ (wImgDigits R m lo hi rb t).2 ≤ m := by
  cases t with simp only [wImgDigits, wImgAll, WireExpr.digitsAffineImage]
  | affine a b =>
    have := Nat.size_le_size ((Nat.div_le_self (lo - (b + rb)) a).trans (Nat.sub_le lo (b + rb)))
    have := Nat.size_mul_le ((lo - (b + rb)) / a) R
    have := min_le_left m ((hi - b + a - 1) / a * R)
    split_ifs <;> simp only [Nat.size_zero] <;> omega
  | digits | cond | comp | table => split_ifs <;> simp

/-- The step of `.inl (pos, m)` once the token at `pos` is read. A `digits` token reads the next
token and runs the range machine on its low part. -/
private def wImgTok (toks : List WireTok) (lo hi pos m : ℕ) (cs : List WImgCmd)
    (vs : List (ℕ × ℕ)) : WireTok → List WImgCmd × List (ℕ × ℕ)
  | .affine a b => (cs, (WireExpr.affine a b).inputImage m lo hi :: vs)
  | .digits R hiSz =>
    (cs, toks[pos + 1]?.elim (wImgAll m lo hi)
      (wImgDigits R m lo hi (wRangeRun toks (pos + 1 + hiSz) R)) :: vs)
  | .cond R c loSz =>
    if R = 0 then (.inl (pos + 1, min c m) :: .inl (pos + 1 + loSz, m - c) :: .inr c :: cs, vs)
    else (cs, wImgAll m lo hi :: vs)
  | .comp _ | .table _ => (cs, wImgAll m lo hi :: vs)

/-- One step of the image machine for `[lo, hi)` on the token list `toks`. -/
private def wImgStep (toks : List WireTok) (lo hi : ℕ) :
    List WImgCmd × List (ℕ × ℕ) → List WImgCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.inl (pos, m) :: cs, vs) =>
    toks[pos]?.elim (cs, wImgAll m lo hi :: vs) (wImgTok toks lo hi pos m cs vs)
  | (.inr c :: cs, r₂ :: r₁ :: vs) => (cs, intervalUnion r₁ (shiftInterval c r₂) :: vs)
  | (.inr _ :: cs, vs) => (cs, vs)

/-- Positions are at most `P`, and inputs and shifts have bit size at most `B`. -/
private def wImgCmdOk (P B : ℕ) : WImgCmd → Prop
  | .inl (pos, m) => pos ≤ P ∧ m.size ≤ B
  | .inr c => c.size ≤ B

private theorem wImgStep_ok (toks : List WireTok) (lo hi : ℕ) {C V P B : ℕ}
    {st : List WImgCmd × List (ℕ × ℕ)}
    (h : StackBounds C V (wImgCmdOk P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st) :
    let M := (encList eWireTok toks).length + lo.size + 6
    StackBounds (C + 2) (V + 1) (wImgCmdOk (P + M) (B + M))
      (fun r => r.1.size ≤ B + M ∧ r.2.size ≤ B + M) (wImgStep toks lo hi st) := by
  set M := (encList eWireTok toks).length + lo.size + 6
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_)
    (fun _ hv => ⟨hv.1.trans (Nat.le_add_right ..), hv.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · rcases c with ⟨pos, m⟩ | c <;> simp only [wImgCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  rcases cmd with ⟨pos, m⟩ | c <;> simp only [wImgCmdOk] at hcmd
  · -- a leaf image is pushed: its lower endpoint is bounded by `lo` and its upper one by `m`
    have leaf (r : ℕ × ℕ) (h1 : r.1.size ≤ B + M) (h2 : r.2 ≤ m) := push r
      ⟨h1, (Nat.size_le_size h2).trans (hcmd.2.trans (Nat.le_add_right ..))⟩
    have pushAll := leaf _ (by simp [(wImgAll_le m lo hi).1]) (wImgAll_le m lo hi).2
    simp only [wImgStep]
    cases htok : toks[pos]? with
    | none => exact pushAll
    | some tok =>
      have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
      simp only [Option.elim]
      cases tok with simp only [wireTokBits, wImgTok] at htb ⊢
      | affine a b =>
        have h := inputImage_affine_le a b m lo hi
        exact leaf _ ((Nat.size_le_size h.1).trans (by omega)) h.2
      | digits R hiSz =>
        have h := wImgDigits_le R m lo hi (wRangeRun toks (pos + 1 + hiSz) R)
        cases toks[pos + 1]? with
        | none => exact pushAll
        | some t => exact leaf _ ((h t).1.trans (by omega)) (h t).2
      | cond R c loSz =>
        split_ifs
        · have := Nat.size_le_size (min_le_right c m)
          have := Nat.size_le_size (Nat.sub_le m c)
          exact StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV
            (List.forall_iff_forall_mem.1
              ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, show c.size ≤ B + M by omega⟩)
            hrest hvs'
        · exact pushAll
      | comp _ | table _ => exact pushAll
  · exact StackBounds.binVal (fun r₁ r₂ => intervalUnion r₁ (shiftInterval c r₂))
      (fun l => wImgStep toks lo hi (.inr c :: rest, l)) hC (Nat.le_add_right ..) hV hrest hvs
      hvs' fun r₁ r₂ h₁ h₂ => by
        have := size_intervalUnion_le r₁ (shiftInterval c r₂)
        have := size_shiftInterval_le c r₂
        exact ⟨by omega, by omega⟩

private theorem wImgDigits_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {R m lo hi rb : γ → ℕ} {t : γ → WireTok}
    (hR : ComputableInPolyTime R encIn encNat) (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat)
    (hrb : ComputableInPolyTime rb encIn encNat) (ht : ComputableInPolyTime t encIn eWireTok) :
    ComputableInPolyTime (fun x => wImgDigits (R x) (m x) (lo x) (hi x) (rb x) (t x)) encIn
      (encProd encNat encNat) :=
  wireTok_cases_polyTime (F := fun x t => wImgDigits (R x) (m x) (lo x) (hi x) (rb x) t) ht
    (by polytime [wImgDigits, WireExpr.digitsAffineImage]) (by polytime [wImgDigits, wImgAll])
    (by polytime [wImgDigits, wImgAll]) (by polytime [wImgDigits, wImgAll])
    (by polytime [wImgDigits, wImgAll])

private theorem wImgStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × ℕ × ℕ) × List WImgCmd × List (ℕ × ℕ) =>
        wImgStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encList eWireTok) (encProd encNat encNat))
        (encStackPair eWImgCmd (encProd encNat encNat)))
      (encStackPair eWImgCmd (encProd encNat encNat)) := by
  let encS := encProd (encProd (encList eWireTok) (encProd encNat encNat))
    (encStackPair eWImgCmd (encProd encNat encNat))
  let encOut := encStackPair eWImgCmd (encProd encNat encNat)
  refine (optionElimWithInput (encA := encS) (encB := eWImgCmd) (encC := encOut)
    (value := fun q : (List WireTok × ℕ × ℕ) × List WImgCmd × List (ℕ × ℕ) => q.2.1.head?)
    (fallback := fun q => ([], q.2.2))
    (body := fun q c => wImgStep q.1.1 q.1.2.1 q.1.2.2 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> rfl
  let encSC := encProd encS eWImgCmd
  refine (sumElimWithInput (eg := encSC) (ed := encOut) (value := fun p => p.2)
    (left := fun p c => wImgStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 (.inl c :: p.1.2.1.tail, p.1.2.2))
    (right := fun p c => wImgStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 (.inr c :: p.1.2.1.tail, p.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inl (pos, m)`: read the token at `pos`, then dispatch on it
    let encP := encProd encSC (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eWireTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime)))
      (by polytime [wImgAll])
      (wireTok_cases_polyTime (encIn := encProd encP eWireTok) (t := Prod.snd)
        (F := fun q t => wImgTok q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.2.1 q.1.2.2
          q.1.1.1.2.1.tail q.1.1.1.2.2 t) (by polytime) ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    · polytime [wImgTok, WireExpr.inputImage]
    · -- `digits`: read the next token, and run the range machine on the low part
      simp only [wImgTok]
      refine prod (by polytime) (cons' (optionElimWithInput
        (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime)))
        (by polytime [wImgAll])
        (wImgDigits_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
          (wRangeRun_polyTime (by polytime) (by polytime) (by polytime)) (by polytime)))
        (by polytime))
    all_goals polytime [wImgTok, wImgAll]
  · -- `.inr c`: shift the top interval by `c` and take its union with the one below
    exact (optionElimWithInput (encA := encProd encSC encNat) (encB := encProd encNat encNat)
      (encC := encOut) (value := fun p => p.1.1.2.2.tail.head?)
      (fallback := fun p => (p.1.1.2.1.tail, p.1.1.2.2))
      (body := fun p r => (p.1.1.2.1.tail,
        intervalUnion r (shiftInterval p.2 (p.1.1.2.2.headD (0, 0))) :: p.1.1.2.2.tail.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨⟨_, _, vs⟩, _⟩, _⟩ => by rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

/-- `WireExpr.inputImage` of the tokens from `pos`, computed in `3 * toks.length` steps of the
image machine (`(0, 0)` if the value stack is empty). -/
private def wImgRun (toks : List WireTok) (pos m lo hi : ℕ) : ℕ × ℕ :=
  (((wImgStep toks lo hi)^[3 * toks.length] ([.inl (pos, m)], [])).2).headD (0, 0)

private theorem wImgRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {pos m lo hi : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hp : ComputableInPolyTime pos encIn encUnary) (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => wImgRun (toks x) (pos x) (m x) (lo x) (hi x)) encIn
      (encProd encNat encNat) := by
  have hsize {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
      PolyBounded (fun x => (encIn x).length) fun x => (f x).size := by
    simpa only [length_encNat_eq_size] using hf.polyBounded_length
  have hL : PolyBounded (fun x => (encIn x).length)
      fun x => (encList eWireTok (toks x)).length + (lo x).size + 6 := by
    growth_poly [ht.polyBounded_length, hsize hlo]
  exact boundedStackRun_polyTime (fun p : List WireTok × ℕ × ℕ => wImgStep p.1 p.2.1 p.2.2)
    (ht.prod (hlo.prod hhi)) (unary_mul.comp ((const 3).prod ((length_list eWireTok).comp ht)))
    (start := fun x => (.inl (pos x, m x) : WImgCmd)) (by polytime) wImgStep_polyTime
    (fun _ => wImgCmdOk) (fun _ B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 1 (.const 2)
    (.const 3) (.const 1) hp.polyBounded (hsize hm) hL hL (.const 4) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ {P B c} hc => by
      rcases c with ⟨pos, m⟩ | c <;> enc_len [wImgCmdOk, length_encNat_eq_size] at hc ⊢)
    (fun _ {B v} hv => by enc_len [length_encNat_eq_size]) (fun q => wImgStep_ok _ _ _)

open Cslib.ForMathlib.List in
private theorem wImgStep_run (toks : List WireTok) (lo hi pos : ℕ) (f : WireExpr)
    (hsub : wireToFlat f <+: toks.drop pos) (m : ℕ) (cs : List WImgCmd) (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wImgStep toks lo hi)^[steps] (.inl (pos, m) :: cs, vs) =
        (cs, f.inputImage m lo hi :: vs) := by
  induction f generalizing pos m cs vs with
  | affine _ _ | table _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wImgStep, wImgTok, wImgAll, h0, WireExpr.inputImage]
  | comp _ _ _ _ =>
    have h0 := (prefix_drop_cons_append hsub).1
    refine ⟨1, ?_, ?_⟩
    · simp only [wireToFlat, List.length_cons, List.length_append]
      omega
    · simp [wImgStep, wImgTok, wImgAll, h0, WireExpr.inputImage]
  | digits R hiE loE _ _ =>
    obtain ⟨h0, hhi, hlo⟩ := prefix_drop_cons_append hsub
    have h1 : toks[pos + 1]? = (wireToFlat hiE).head? := by
      obtain ⟨t, rest, ht⟩ := List.exists_cons_of_length_pos (wireToFlat_pos hiE)
      rw [ht] at hhi ⊢
      exact (prefix_drop_cons_append (l₂ := []) (by simpa using hhi)).1
    have hrb := wRangeRun_eq_of_prefix hlo R
    refine ⟨1, ?_, ?_⟩
    · simp only [wireToFlat, List.length_cons, List.length_append]
      omega
    cases hiE <;> simp_all [wImgStep, wImgTok, wImgDigits, wImgAll, wireToFlat, WireExpr.inputImage]
  | cond R c loE hiE ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    cases R with
    | zero =>
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo (min c m)
        (.inl (pos + 1 + (wireToFlat loE).length, m - c) :: .inr c :: cs) vs
      obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat loE).length) hhi (m - c)
        (.inr c :: cs) (loE.inputImage (min c m) lo hi :: vs)
      refine ⟨1 + (s2 + (s1 + 1)), ?_, ?_⟩
      · simp only [wireToFlat, List.length_cons, List.length_append]
        omega
      · simp [Function.iterate_add_apply, wImgStep, wImgTok, h0, hr1, hr2, WireExpr.inputImage]
    | succ R =>
      refine ⟨1, ?_, ?_⟩
      · simp only [wireToFlat, List.length_cons, List.length_append]
        omega
      · simp [wImgStep, wImgTok, wImgAll, h0, WireExpr.inputImage]

/-- `WireExpr.inputImage` is polynomial-time under `eWireExpr` and binary `m`, `lo` and `hi`,
with the endpoints of the image in binary. -/
theorem wireExpr_inputImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {m lo hi : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (f x).inputImage (m x) (lo x) (hi x))
      encIn (encProd encNat encNat) :=
  (wImgRun_polyTime (wireToFlat_polyTime hf) (const 0) hm hlo hhi).of_enc_eq fun x =>
    congrArg (encProd encNat encNat) (headD_iterate_of_run (wImgStep _ (lo x) (hi x))
      (wImgStep_run _ (lo x) (hi x) 0 (f x) (by simp) (m x) [] []) le_rfl rfl).symm

/-- The lower endpoint of `f.inputImage m lo hi` has bit size at most `lo`'s plus the encoded
length of `f`, and the upper endpoint is at most `m`. -/
theorem wireInputImage_endpoints_le (f : WireExpr) (m lo hi : ℕ) :
    (f.inputImage m lo hi).1.size ≤ lo.size + (eWireExpr f).length ∧
    (f.inputImage m lo hi).2 ≤ m := by
  have hall (m k : ℕ) : (wImgAll m lo hi).1.size ≤ lo.size + k ∧ (wImgAll m lo hi).2 ≤ m := by
    rw [(wImgAll_le m lo hi).1, Nat.size_zero]
    exact ⟨Nat.zero_le _, (wImgAll_le m lo hi).2⟩
  induction f generalizing m with
  | affine a b =>
    have h := inputImage_affine_le a b m lo hi
    exact ⟨(Nat.size_le_size h.1).trans (Nat.le_add_right ..), h.2⟩
  | digits R hiE loE _ _ =>
    have htb := wireTokBits_mem_le (toks := wireToFlat (.digits R hiE loE))
      (t := .digits R (wireToFlat hiE).length) (by simp [wireToFlat])
    simp only [wireTokBits] at htb
    change _ ≤ lo.size + (encList eWireTok _).length ∧ _
    have h : ((WireExpr.digits R hiE loE).inputImage m lo hi).1.size ≤ lo.size + R.size ∧
        ((WireExpr.digits R hiE loE).inputImage m lo hi).2 ≤ m := by
      cases hiE with
      | affine a b => exact wImgDigits_le R m lo hi (loE.rangeBound R) (.affine a b)
      | digits | cond | comp | table => exact hall m _
    exact ⟨h.1.trans (by omega), h.2⟩
  | cond R c loE hiE ihLo ihHi =>
    cases R with
    | zero =>
      simp only [WireExpr.inputImage]
      obtain ⟨hlo1, hlo2⟩ := ihLo (min c m)
      obtain ⟨hhi1, hhi2⟩ := ihHi (m - c)
      have hlen : c.size + (eWireExpr loE).length + (eWireExpr hiE).length + 1 ≤
          (eWireExpr (.cond 0 c loE hiE)).length := by
        enc_len [eWireExpr, Function.Embedding.coeFn_mk, wireToFlat, encList_append, eWireTok_apply,
          eWireTok_toSum, length_encNat_eq_size]
      have hshift := (size_shiftInterval_le c (hiE.inputImage (m - c) lo hi)).1
      constructor
      · exact (size_intervalUnion_le _ _).1.trans (by omega)
      · unfold intervalUnion shiftInterval
        split_ifs <;> omega
    | succ _ => exact hall m _
  | comp _ _ _ _ | table _ => exact hall m _

end Cslib.Circuits.Boolean
