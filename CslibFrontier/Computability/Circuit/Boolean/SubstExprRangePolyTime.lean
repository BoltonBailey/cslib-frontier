/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SubstExprPolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
import CslibFrontier.Computability.Circuit.Boolean.WireExprCandsPolyTime
import CslibFrontier.Computability.Circuit.Boolean.WireExprRangePolyTime
import CslibFrontier.Computability.Circuit.Boolean.WireExprSupportPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.PrefixDrop
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time input images and preimages of substitution expressions

`SubstExpr.inputImage s m lo hi` is a conservative interval containing every input below `m` at
which `s` reads an input in `[lo, hi)`. It is computed here on the preorder tokens of `s`
(`eSubstExpr`) by a stack machine in the style of the `WireExpr.inputImage` machine of
`CslibFrontier.Computability.Circuit.Boolean.WireExprRangePolyTime`. A command takes the image of
an interval under the subtree at a token position with inputs below a bound. A `cond` node joins
the image of its low branch with the shifted image of its high branch (`shiftUnionTop`). A
`bind s t` node first takes the image under `t` with inputs below `s.rangeBound m`, which a second
stack machine, for `SubstExpr.rangeBound`, reads off the tokens of `s`; then a command pops that
image and takes its image under `s`.

Both machines halt within three steps per token. A step of the range machine raises the bit-size
bound by a quadratic in the encoded length of the tokens (`wireRangeBound_size_le`), so a step of
the image machine raises it by a cubic, and the image is polynomial-time.

`SubstExpr.preimages s y n` lists the outputs below `n` reading input `y`. A third machine, in the
style of the `WireExpr.cands` machine of
`CslibFrontier.Computability.Circuit.Boolean.WireExprCandsPolyTime`, lists the candidates
`SubstExpr.cands s y n` with every list capped at `cap` entries. A command lists the candidates of
the subtree at a token position; an `inp` leaf calls `wireCandsBounded`, a `cond` node appends
the shifted candidates of its high branch to those of its low branch, and a `bind s t` node lists
the candidates under `t` below the range bound of `s` and expands each of them under `s`. For a
non-degenerate `s` no list on the stack is longer than `s.candFanout`, a variant of
`SubstExpr.fanout` that counts the leaves without inputs as `1`, so once `s.candFanout ≤ cap` the
machine halts within `3 * |tokens| * cap` steps with the exact candidates. With `cap` in unary its
lists stay polynomial in length and bit size, and filtering them gives the preimages in polynomial
time.

## Main definitions

* `Cslib.Circuits.Boolean.SubstExpr.candFanout`: the cap under which the candidate machine is
  exact.
* `Cslib.Circuits.Boolean.substPreimagesBounded`: the preimages among the capped candidates.

## Main results

* `Cslib.Circuits.Boolean.substExpr_inputImage_polyTime`: `SubstExpr.inputImage` is
  polynomial-time under `eSubstExpr` and binary `m`, `lo` and `hi`, with binary endpoints.
* `Cslib.Circuits.Boolean.substInputImage_endpoints_le`: the lower endpoint of an image has bit
  size at most `lo`'s plus the encoded length of the expression, and the upper one is at most `m`.
* `Cslib.Circuits.Boolean.substPreimagesBounded_eq`: for a non-degenerate `s` with
  `s.candFanout ≤ cap`, the capped preimages are `s.preimages`.
* `Cslib.Circuits.Boolean.substPreimagesBounded_polyTime`: they are polynomial-time under
  `eSubstExpr`, a unary cap and binary `y` and `n`.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_min' binary_sub' binary_max' wireExpr_rangeBound_polyTime
  wireExpr_inputImage_polyTime shiftUnionTop_polyTime

/-! ### The range machine -/

/-- Command of the range machine: `.inl (pos, n)` bounds the subtree at token `pos` below `n`,
`.inr (.inl pos)` pops the top value and bounds the subtree at `pos` below it, and
`.inr (.inr ())` replaces the top two values by their maximum. -/
private abbrev SRangeCmd := (ℕ × ℕ) ⊕ (ℕ ⊕ Unit)

/-- Encoding of `SRangeCmd`: token positions in unary, inputs in binary. -/
private abbrev eSRangeCmd : SRangeCmd ↪ List Bool :=
  encSum (encProd encUnary encNat) (encSum encUnary encUnit)

/-- The step of `.inl (pos, n)` once the token at `pos` is read. -/
private def sRangeTok (pos n : ℕ) (cs : List SRangeCmd) (vs : List ℕ) :
    SubstTok → List SRangeCmd × List ℕ
  | .inp f => (cs, f.rangeBound n :: vs)
  | .cond _ _ loSz => (.inl (pos + 1, n) :: .inl (pos + 1 + loSz, n) :: .inr (.inr ()) :: cs, vs)
  | .bind sSz => (.inl (pos + 1, n) :: .inr (.inl (pos + 1 + sSz)) :: cs, vs)
  | _ => (cs, 0 :: vs)

/-- One step of the range machine on the token list `toks`. A missing token bounds by `0`, and a
command that needs more values than the stack holds only pops itself. -/
private def sRangeStep (toks : List SubstTok) : List SRangeCmd × List ℕ → List SRangeCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.inl (pos, n) :: cs, vs) => toks[pos]?.elim (cs, 0 :: vs) (sRangeTok pos n cs vs)
  | (.inr (.inl pos) :: cs, vs) => (vs.head?.elim cs fun v => .inl (pos, v) :: cs, vs.tail)
  | (.inr (.inr ()) :: cs, v₂ :: v₁ :: vs) => (cs, max v₁ v₂ :: vs)
  | (.inr (.inr ()) :: cs, vs) => (cs, vs)

/-- The range machine: `3 * toks.length` steps from bounding the subtree at token `pos` below `n`,
then the top value (`0` if the value stack is empty). -/
private def sRangeRun (toks : List SubstTok) (pos n : ℕ) : ℕ :=
  (((sRangeStep toks)^[3 * toks.length] ([.inl (pos, n)], [])).2).headD 0

/-- Positions are at most `P` and inputs have bit size at most `B`. -/
private def sRangeCmdOk (P B : ℕ) : SRangeCmd → Prop
  | .inl (pos, n) => pos ≤ P ∧ n.size ≤ B
  | .inr (.inl pos) => pos ≤ P
  | .inr (.inr ()) => True

private theorem sRangeStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SRangeCmd × List ℕ}
    (h : StackBounds C V (sRangeCmdOk P B) (fun v => v.size ≤ B) st) :
    let L := (encList eSubstTok toks).length + 1
    StackBounds (C + 2) (V + 1) (sRangeCmdOk (P + L) (B + 3 * L * (L + 6)))
      (fun v => v.size ≤ B + 3 * L * (L + 6)) (sRangeStep toks st) := by
  set L := (encList eSubstTok toks).length + 1
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_) (fun _ hv => hv.trans (Nat.le_add_right ..))
    (fun _ => rfl) ?_
  · rcases c with ⟨pos, n⟩ | pos | ⟨⟩ <;> simp only [sRangeCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  rcases cmd with ⟨pos, n⟩ | pos | ⟨⟩ <;> simp only [sRangeCmdOk] at hcmd
  · simp only [sRangeStep]
    cases htok : toks[pos]? with
    | none => exact push 0 (by simp)
    | some tok =>
      have htb := substTokBound_mem_le (List.mem_of_getElem? htok)
      simp only [Option.elim]
      cases tok with simp only [substTokBound, sRangeTok] at htb ⊢
      | inp f =>
        have := wireRangeBound_size_le f n
        have hfL : (eWireExpr f).length ≤ L := by omega
        have : 3 * (eWireExpr f).length * ((eWireExpr f).length + 6) ≤ 3 * L * (L + 6) := by
          gcongr
        exact push _ (by omega)
      | cond _ _ loSz =>
        exact StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV
          (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩)
          hrest hvs'
      | bind sSz =>
        exact StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV
          (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega⟩, show pos + 1 + sSz ≤ P + L by omega⟩)
          hrest hvs'
      | _ => exact push 0 (by simp)
  · exact StackBounds.applyTop (fun v => (.inl (pos, v) : SRangeCmd))
      (fun l => sRangeStep toks (.inr (.inl pos) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun v hv => ⟨by omega, by omega⟩
  · exact StackBounds.binVal max (fun l => sRangeStep toks (.inr (.inr ()) :: rest, l))
      hC (Nat.le_add_right ..) hV hrest hvs hvs' fun x y hx hy => by
        have : (max x y).size ≤ max x.size y.size :=
          (Monotone.map_max (f := Nat.size) fun _ _ => Nat.size_le_size).le
        omega

/-- The value computed by the range machine has bit size at most the input's plus
`3 * L * (3 * L * (L + 6))`, where `L` is the encoded length of the tokens plus one. -/
private theorem sRangeRun_size_le (toks : List SubstTok) (pos n : ℕ) :
    let L := (encList eSubstTok toks).length + 1
    (sRangeRun toks pos n).size ≤ n.size + 3 * L * (3 * L * (L + 6)) := by
  intro L
  have hlen : toks.length ≤ L := (length_le_length_encList eSubstTok toks).trans (by omega)
  refine (StackBounds.val_headD_iterate sRangeCmdOk (fun B v => v.size ≤ B) (sRangeStep toks) 2
    _ _ (show sRangeCmdOk pos n.size (.inl (pos, n)) from ⟨le_rfl, le_rfl⟩) (sRangeStep_ok toks) _ 0
    fun _ => Nat.zero_le _).trans ?_
  gcongr

private theorem sRangeStep_polyTime :
    ComputableInPolyTime (fun q : List SubstTok × List SRangeCmd × List ℕ => sRangeStep q.1 q.2)
      (encProd (encList eSubstTok) (encStackPair eSRangeCmd encNat))
      (encStackPair eSRangeCmd encNat) := by
  let encS := encProd (encList eSubstTok) (encStackPair eSRangeCmd encNat)
  let encOut := encStackPair eSRangeCmd encNat
  refine sumStackStep_polyTime sRangeStep (fun _ _ => rfl) ?_ ?_
  · -- `.inl (pos, n)`: read the token at `pos`, then dispatch on it
    let encP := encProd encS (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eSubstTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (substTok_cases_polyTime (encIn := encProd encP eSubstTok) (t := Prod.snd)
        (F := fun q t => sRangeTok q.1.2.1 q.1.2.2 q.1.1.2.1 q.1.1.2.2 t)
        (by polytime) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals polytime [sRangeTok]
  · let encR := encProd encS (encSum encUnary encUnit)
    refine (sumElimWithInput (eg := encR) (ed := encOut) (value := fun p => p.2)
      (left := fun p pos => sRangeStep p.1.1 (.inr (.inl pos) :: p.1.2.1, p.1.2.2))
      (right := fun p u => sRangeStep p.1.1 (.inr (.inr u) :: p.1.2.1, p.1.2.2))
      (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
    · -- `.inr (.inl pos)`: bound the subtree at `pos` below the top value
      simp only [sRangeStep]
      exact prod (optionElimWithInput (encB := encNat) (by polytime) (by polytime) (by polytime))
        (by polytime)
    · -- `.inr (.inr ())`: replace the top two values by their maximum
      exact (optionElimWithInput (encA := encProd encR encUnit) (encB := encNat) (encC := encOut)
        (value := fun p => p.1.1.2.2.tail.head?)
        (fallback := fun p => (p.1.1.2.1, p.1.1.2.2))
        (body := fun p v => (p.1.1.2.1, max v (p.1.1.2.2.headD 0) :: p.1.1.2.2.tail.tail))
        (by polytime) (by polytime) (by polytime)).of_enc_eq
        fun ⟨⟨⟨_, _, vs⟩, _⟩, ⟨⟩⟩ => by rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

@[local fun_prop]
private theorem sRangeRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List SubstTok} {pos n : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eSubstTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => sRangeRun (toks x) (pos x) (n x)) encIn encNat :=
  (stackRun_polyTime eSubstTok eSRangeCmd encNat 0 (fun pos n => .inl (pos, n)) sRangeStep
    sRangeCmdOk (fun B v => v.size ≤ B) 2 1 5 (fun L => 3 * L * (L + 6)) (by growth_poly)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun {P B c} hc => by
      rcases c with ⟨pos, n⟩ | pos | ⟨⟩ <;>
        enc_len [sRangeCmdOk, encUnit_apply, length_encNat_eq_size] at hc ⊢)
    (fun {B v} hv => by enc_len [length_encNat_eq_size])
    sRangeStep_ok (by polytime) sRangeStep_polyTime).comp ((ht.prod hp).prod hn)

open Cslib.ForMathlib.List in
private theorem sRangeStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : substToFlat s <+: toks.drop pos) (n : ℕ) (cs : List SRangeCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sRangeStep toks)^[steps] (.inl (pos, n) :: cs, vs) = (cs, s.rangeBound n :: vs) := by
  induction s generalizing pos n cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    exact ⟨1, by simp [substToFlat], by simp [sRangeStep, sRangeTok, h0, SubstExpr.rangeBound]⟩
  | cond R c lo hi ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo n
      (.inl (pos + 1 + (substToFlat lo).length, n) :: .inr (.inr ()) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) hhi n
      (.inr (.inr ()) :: cs) (lo.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by grind [substToFlat], ?_⟩
    simp [Function.iterate_add_apply, sRangeStep, sRangeTok, h0, hr1, hr2, SubstExpr.rangeBound]
  | bind s t ihS ihT =>
    obtain ⟨h0, hs, ht⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihS (pos + 1) hs n
      (.inr (.inl (pos + 1 + (substToFlat s).length)) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihT (pos + 1 + (substToFlat s).length) ht (s.rangeBound n) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by grind [substToFlat], ?_⟩
    simp [Function.iterate_add_apply, sRangeStep, sRangeTok, h0, hr1, hr2, SubstExpr.rangeBound]

/-- If the tokens of `s` occur in `toks` from position `pos` on, the range machine started at
`pos` computes `s.rangeBound`. -/
private theorem sRangeRun_eq {toks : List SubstTok} {pos : ℕ} {s : SubstExpr}
    (hsub : substToFlat s <+: toks.drop pos) (n : ℕ) : sRangeRun toks pos n = s.rangeBound n := by
  have hlen := hsub.length_le
  rw [List.length_drop] at hlen
  exact headD_iterate_of_run (sRangeStep toks) (sRangeStep_run toks pos s hsub n [] [])
    (by omega) rfl

/-! ### The image machine -/

/-- Command of the image machine: `.inl (pos, m, lo, hi)` takes the image of `[lo, hi)` under the
subtree at token `pos` with inputs below `m`, `.inr (.inl c)` combines the top two intervals by
`shiftUnionTop c`, and `.inr (.inr (pos, m))` pops the top interval and takes its image under the
subtree at `pos` with inputs below `m`. -/
private abbrev SImgCmd := (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × ℕ))

/-- Encoding of `SImgCmd`: token positions in unary, everything else in binary. -/
private abbrev eSImgCmd : SImgCmd ↪ List Bool :=
  encSum (encProd encUnary (encProd encNat (encProd encNat encNat)))
    (encSum encNat (encProd encUnary encNat))

/-- The step of `.inl (pos, m, lo, hi)` once the token at `pos` is read. An `inp` token pushes its
image and the other leaves push the empty interval. A `cond` token schedules its two children and
the command that combines them. A `bind` token schedules the image under its second child, with
inputs below the range bound of its first child, and the command that takes the image of the
result under its first child. -/
private def sImgTok (toks : List SubstTok) (pos m lo hi : ℕ) (cs : List SImgCmd)
    (vs : List (ℕ × ℕ)) : SubstTok → List SImgCmd × List (ℕ × ℕ)
  | .inp f => (cs, f.inputImage m lo hi :: vs)
  | .cond R c loSz =>
    (.inl (pos + 1, if R = 0 then min c m else m, lo, hi) :: .inl (pos + 1 + loSz, m - c, lo, hi) ::
      .inr (.inl c) :: cs, vs)
  | .bind sSz =>
    (.inl (pos + 1 + sSz, sRangeRun toks (pos + 1) m, lo, hi) :: .inr (.inr (pos + 1, m)) :: cs, vs)
  | _ => (cs, (0, 0) :: vs)

/-- One step of the image machine on the token list `toks`. A missing token has an empty image,
and a command that needs more intervals than the stack holds only pops itself. -/
private def sImgStep (toks : List SubstTok) :
    List SImgCmd × List (ℕ × ℕ) → List SImgCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.inl (pos, m, lo, hi) :: cs, vs) =>
    toks[pos]?.elim (cs, (0, 0) :: vs) (sImgTok toks pos m lo hi cs vs)
  | (.inr (.inl c) :: cs, vs) => (cs, shiftUnionTop c vs)
  | (.inr (.inr q) :: cs, vs) =>
    (vs.head?.elim cs fun r => .inl (q.1, q.2, r.1, r.2) :: cs, vs.tail)

/-- Positions are at most `P`, and inputs, interval endpoints and shifts have bit size at most
`B`. -/
private def sImgCmdOk (P B : ℕ) : SImgCmd → Prop
  | .inl (pos, m, lo, hi) => pos ≤ P ∧ m.size ≤ B ∧ lo.size ≤ B ∧ hi.size ≤ B
  | .inr (.inl c) => c.size ≤ B
  | .inr (.inr (pos, m)) => pos ≤ P ∧ m.size ≤ B

private theorem sImgStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SImgCmd × List (ℕ × ℕ)}
    (h : StackBounds C V (sImgCmdOk P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st) :
    let L := (encList eSubstTok toks).length + 1
    let M := L + 3 * L * (3 * L * (L + 6))
    StackBounds (C + 2) (V + 1) (sImgCmdOk (P + L) (B + M))
      (fun r => r.1.size ≤ B + M ∧ r.2.size ≤ B + M) (sImgStep toks st) := by
  set L := (encList eSubstTok toks).length + 1
  set M := L + 3 * L * (3 * L * (L + 6))
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_)
    (fun _ hv => ⟨hv.1.trans (Nat.le_add_right ..), hv.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · rcases c with ⟨pos, m, lo, hi⟩ | c | ⟨pos, m⟩ <;> simp only [sImgCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  rcases cmd with ⟨pos, m, lo, hi⟩ | c | ⟨pos, m⟩ <;> simp only [sImgCmdOk] at hcmd
  · simp only [sImgStep]
    cases htok : toks[pos]? with
    | none => exact push (0, 0) (by simp)
    | some tok =>
      have htb := substTokBound_mem_le (List.mem_of_getElem? htok)
      simp only [Option.elim]
      cases tok with simp only [substTokBound, sImgTok] at htb ⊢
      | inp f =>
        obtain ⟨h1, h2⟩ := wireInputImage_endpoints_le f m lo hi
        have := Nat.size_le_size h2
        exact push _ ⟨by omega, by omega⟩
      | cond R c loSz =>
        have := Nat.size_le_size (show (if R = 0 then min c m else m) ≤ m by split_ifs <;> omega)
        have := Nat.size_le_size (Nat.sub_le m c)
        exact StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV
          (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩, show c.size ≤ B + M by omega⟩) hrest hvs'
      | bind sSz =>
        have : (sRangeRun toks (pos + 1) m).size ≤ m.size + 3 * L * (3 * L * (L + 6)) :=
          sRangeRun_size_le toks (pos + 1) m
        exact StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV
          (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega, by omega, by omega⟩,
            show pos + 1 ≤ P + L ∧ m.size ≤ B + M by omega⟩) hrest hvs'
      | _ => exact push (0, 0) (by simp)
  · exact stackBounds_shiftUnionTop hC (Nat.le_add_right ..) hV hrest hvs (by omega) (by omega)
  · exact StackBounds.applyTop (fun r => (.inl (pos, m, r.1, r.2) : SImgCmd))
      (fun l => sImgStep toks (.inr (.inr (pos, m)) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun r hr => ⟨by omega, by omega, by omega, by omega⟩

private theorem sImgStep_polyTime :
    ComputableInPolyTime
      (fun q : List SubstTok × List SImgCmd × List (ℕ × ℕ) => sImgStep q.1 q.2)
      (encProd (encList eSubstTok) (encStackPair eSImgCmd (encProd encNat encNat)))
      (encStackPair eSImgCmd (encProd encNat encNat)) := by
  let encS := encProd (encList eSubstTok) (encStackPair eSImgCmd (encProd encNat encNat))
  let encOut := encStackPair eSImgCmd (encProd encNat encNat)
  refine sumStackStep_polyTime sImgStep (fun _ _ => rfl) ?_ ?_
  · -- `.inl (pos, m, lo, hi)`: read the token at `pos`, then dispatch on it
    let encP := encProd encS (encProd encUnary (encProd encNat (encProd encNat encNat)))
    refine (optionElimWithInput (encA := encP) (encB := eSubstTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (substTok_cases_polyTime (encIn := encProd encP eSubstTok) (t := Prod.snd)
        (F := fun q t => sImgTok q.1.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2
          q.1.1.2.1 q.1.1.2.2 t)
        (by polytime) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals polytime [sImgTok]
  · let encR := encProd encS (encSum encNat (encProd encUnary encNat))
    refine (sumElimWithInput (eg := encR) (ed := encOut) (value := fun p => p.2)
      (left := fun p c => sImgStep p.1.1 (.inr (.inl c) :: p.1.2.1, p.1.2.2))
      (right := fun p c => sImgStep p.1.1 (.inr (.inr c) :: p.1.2.1, p.1.2.2))
      (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
    · -- `.inr (.inl c)`: combine the top two intervals
      polytime [sImgStep]
    · -- `.inr (.inr (pos, m))`: take the image of the top interval under the subtree at `pos`
      simp only [sImgStep]
      exact prod (optionElimWithInput (encB := encProd encNat encNat) (by polytime) (by polytime)
        (by polytime)) (by polytime)

open Cslib.ForMathlib.List in
private theorem sImgStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : substToFlat s <+: toks.drop pos) (m lo hi : ℕ) (cs : List SImgCmd)
    (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sImgStep toks)^[steps] (.inl (pos, m, lo, hi) :: cs, vs) =
        (cs, s.inputImage m lo hi :: vs) := by
  induction s generalizing pos m lo hi cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    exact ⟨1, by simp [substToFlat], by simp [sImgStep, sImgTok, h0, SubstExpr.inputImage]⟩
  | cond R c loE hiE ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo (if R = 0 then min c m else m) lo hi
      (.inl (pos + 1 + (substToFlat loE).length, m - c, lo, hi) :: .inr (.inl c) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat loE).length) hhi (m - c) lo hi
      (.inr (.inl c) :: cs) (loE.inputImage (if R = 0 then min c m else m) lo hi :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by grind [substToFlat], ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, sImgStep, sImgTok, h0, Option.elim,
      hr1, hr2, shiftUnionTop]
    cases R <;> rfl
  | bind s t ihS ihT =>
    obtain ⟨h0, hs, ht⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihT (pos + 1 + (substToFlat s).length) ht (s.rangeBound m) lo hi
      (.inr (.inr (pos + 1, m)) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihS (pos + 1) hs m (t.inputImage (s.rangeBound m) lo hi).1
      (t.inputImage (s.rangeBound m) lo hi).2 cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by grind [substToFlat], ?_⟩
    simp [Function.iterate_add_apply, sImgStep, sImgTok, h0, sRangeRun_eq hs, hr1, hr2,
      SubstExpr.inputImage]

/-- `SubstExpr.inputImage` is polynomial-time under `eSubstExpr` and binary `m`, `lo` and `hi`,
with the endpoints of the image in binary. -/
theorem substExpr_inputImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {m lo hi : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (s x).inputImage (m x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have ht := substToFlat_polyTime hs
  have hL : PolyBounded (fun x => (encIn x).length)
      fun x => (encList eSubstTok (substToFlat (s x))).length + 1 := by
    growth_poly [ht.polyBounded_length]
  refine (boundedStackRun_polyTime sImgStep ht
    (unary_mul.comp ((const 3).prod ((length_list eSubstTok).comp ht)))
    (start := fun x => (.inl (0, m x, lo x, hi x) : SImgCmd)) (by polytime) sImgStep_polyTime
    (fun _ => sImgCmdOk) (fun _ B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 5 (.const 2)
    (.const 3) (.const 1) (.const 0) (hm.prod (hlo.prod hhi)).polyBounded_length hL
    (by growth_poly [hL]) (.const 6) (fun _ => by enc_len [sImgCmdOk, length_encNat_eq_size])
    (fun _ {P B c} hc => by
      rcases c with ⟨pos, m, lo, hi⟩ | c | ⟨pos, m⟩ <;>
        enc_len [sImgCmdOk, length_encNat_eq_size] at hc ⊢)
    (fun _ {B v} hv => by enc_len [length_encNat_eq_size]) (fun q => sImgStep_ok _)).of_enc_eq
    fun x => congrArg (encProd encNat encNat) (headD_iterate_of_run (sImgStep _)
      (sImgStep_run _ 0 (s x) (by simp) (m x) (lo x) (hi x) [] []) le_rfl rfl).symm

/-- The lower endpoint of `s.inputImage m lo hi` has bit size at most `lo`'s plus the encoded
length of `s`, and the upper endpoint is at most `m`. -/
theorem substInputImage_endpoints_le (s : SubstExpr) (m lo hi : ℕ) :
    (s.inputImage m lo hi).1.size ≤ lo.size + (eSubstExpr s).length ∧
    (s.inputImage m lo hi).2 ≤ m := by
  induction s generalizing m lo hi with
  | inp f =>
    have h := wireInputImage_endpoints_le f m lo hi
    have := substTokBound_mem_le (t := .inp f) (toks := [.inp f]) List.mem_cons_self
    simp only [substTokBound] at this
    exact ⟨h.1.trans (Nat.add_le_add_left this _), h.2⟩
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    simp [SubstExpr.inputImage]
  | cond R c loE hiE ihLo ihHi =>
    have hlen : c.size + (eSubstExpr loE).length + (eSubstExpr hiE).length + 1 ≤
        (eSubstExpr (.cond R c loE hiE)).length := by
      enc_len [eSubstExpr, Function.Embedding.coeFn_mk, substToFlat, encList_append,
        eSubstTok_apply, eSubstTok_toSum, length_encNat_eq_size]
    have hle : (if R = 0 then min c m else m) ≤ m := by split_ifs <;> omega
    rw [show (SubstExpr.cond R c loE hiE).inputImage m lo hi =
      intervalUnion (loE.inputImage (if R = 0 then min c m else m) lo hi)
        (shiftInterval c (hiE.inputImage (m - c) lo hi)) by cases R <;> rfl]
    generalize (if R = 0 then min c m else m) = ml at hle ⊢
    have hl := ihLo ml lo hi
    have hr := ihHi (m - c) lo hi
    have hs := (size_shiftInterval_le c (hiE.inputImage (m - c) lo hi)).1
    constructor
    · exact (size_intervalUnion_le _ _).1.trans (by omega)
    · unfold intervalUnion shiftInterval
      split_ifs <;> omega
  | bind s t ihS ihT =>
    have hlen : (eSubstExpr s).length + (eSubstExpr t).length ≤
        (eSubstExpr (.bind s t)).length := by
      enc_len [eSubstExpr, Function.Embedding.coeFn_mk, substToFlat, encList_append]
    have ht := ihT (s.rangeBound m) lo hi
    have hs := ihS m (t.inputImage (s.rangeBound m) lo hi).1 (t.inputImage (s.rangeBound m) lo hi).2
    simp only [SubstExpr.inputImage]
    exact ⟨by omega, hs.2⟩

/-! ### The candidate machine -/

/-- `SubstExpr.fanout`, except that a leaf without an input counts `1` instead of `0`. For a
non-degenerate `s` it bounds the length of the candidate list of every subtree of `s`, which
`SubstExpr.fanout` does not: `(SubstExpr.bind s t).fanout` is `0` when `s.fanout = 0`, for
instance when `s` has no `inp` leaf, whatever the candidates of `t`. -/
@[expose] def SubstExpr.candFanout : SubstExpr → ℕ
  | .inp f => f.fanout
  | .const _ | .bit .. | .adv .. | .bitLsb .. | .advLsb .. => 1
  | .cond _ _ lo hi => lo.candFanout + hi.candFanout
  | .bind s t => t.candFanout * s.candFanout

private theorem SubstExpr.candFanout_pos (s : SubstExpr) : 0 < s.candFanout := by
  induction s with
  | inp f => exact f.fanout_pos
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    exact Nat.one_pos
  | cond _ _ _ _ ih₁ ih₂ => exact Nat.add_pos_left ih₁ _
  | bind _ _ ih₁ ih₂ => exact Nat.mul_pos ih₂ ih₁

/-- `SubstExpr.candFanout` bounds `SubstExpr.fanout`. -/
theorem SubstExpr.fanout_le_candFanout (s : SubstExpr) : s.fanout ≤ s.candFanout := by
  induction s with
  | inp _ => exact le_rfl
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ => exact Nat.zero_le _
  | cond _ _ _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | bind _ _ ih₁ ih₂ => exact Nat.mul_le_mul ih₂ ih₁

attribute [local fun_prop] wireCandsBounded_polyTime substExpr_eval_polyTime

/-- Command of the candidate machine: `.inl (pos, y, n)` lists the candidates of `y` below `n`
under the subtree at token `pos`, `.inr (.inl c)` appends the top list, shifted by `c`, to the one
below it, and `.inr (.inr (pos, n))` replaces the top list by the candidates below `n` under the
subtree at `pos` of each of its entries, appended. -/
private abbrev SCandCmd := (ℕ × ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × ℕ))

/-- Encoding of `SCandCmd`: token positions in unary, everything else in binary. -/
private abbrev eSCandCmd : SCandCmd ↪ List Bool :=
  encSum (encProd encUnary (encProd encNat encNat)) (encSum encNat (encProd encUnary encNat))

/-- The step of `.inl (pos, y, n)` once the token at `pos` is read. An `inp` token pushes its
capped candidates and the other leaves push the empty list. A `cond` token schedules its two
children and the command that joins them. A `bind` token schedules the candidates under its second
child, with inputs below the range bound of its first child, and the command that expands them
under its first child. -/
private def sCandTok (toks : List SubstTok) (cap pos y n : ℕ) (cs : List SCandCmd)
    (vs : List (List ℕ)) : SubstTok → List SCandCmd × List (List ℕ)
  | .inp f => (cs, wireCandsBounded f cap y n :: vs)
  | .cond _ c loSz =>
    (.inl (pos + 1, y, n) :: .inl (pos + 1 + loSz, y, n) :: .inr (.inl c) :: cs, vs)
  | .bind sSz =>
    (.inl (pos + 1 + sSz, y, sRangeRun toks (pos + 1) n) :: .inr (.inr (pos + 1, n)) :: cs, vs)
  | _ => (cs, [] :: vs)

/-- One step of the candidate machine on the token list `toks`, capping lists at `cap` entries.
A missing token has no candidates, and a command that needs more lists than the stack holds only
pops itself. The expansion of `.inr (.inr (pos, n))` pushes an empty list and accumulates the
candidates of each entry onto it with shift-`0` appends. -/
private def sCandStep (toks : List SubstTok) (cap : ℕ) :
    List SCandCmd × List (List ℕ) → List SCandCmd × List (List ℕ)
  | ([], vs) => ([], vs)
  | (.inl (pos, y, n) :: cs, vs) => toks[pos]?.elim (cs, [] :: vs) (sCandTok toks cap pos y n cs vs)
  | (.inr (.inl c) :: cs, vs) =>
    (cs, vs.tail.head?.elim vs fun l => (l ++ (vs.headD []).map (· + c)).take cap :: vs.tail.tail)
  | (.inr (.inr (pos, n)) :: cs, vs) => vs.head?.elim (cs, []) fun zs =>
    (((zs.take cap).flatMap fun z => [.inl (pos, z, n), .inr (.inl 0)]) ++ cs, [] :: vs.tail)

/-- The candidate machine: `3 * toks.length * cap` steps from listing the candidates of `y` below
`n` under the tokens from position `0`, then the top list (`[]` if there is none). -/
private def sCandRun (toks : List SubstTok) (cap y n : ℕ) : List ℕ :=
  (((sCandStep toks cap)^[3 * toks.length * cap] ([.inl (0, y, n)], [])).2).headD []

/-- The preimages of `y` below `n` under `s` among the candidates that the candidate machine lists
with lists capped at `cap` entries, without repetition. They are `s.preimages y n` when `s` is
non-degenerate and `s.candFanout ≤ cap` (`substPreimagesBounded_eq`). -/
def substPreimagesBounded (s : SubstExpr) (cap y n : ℕ) : List ℕ :=
  ((sCandRun (substToFlat s) cap y n).filter fun j => decide (j < n ∧ s.eval j = .inl y)).dedup

/-- Positions are at most `P`, and targets, input bounds and shifts have bit size at most `B`. -/
private def sCandCmdOk (P B : ℕ) : SCandCmd → Prop
  | .inl (pos, y, n) => pos ≤ P ∧ y.size ≤ B ∧ n.size ≤ B
  | .inr (.inl c) => c.size ≤ B
  | .inr (.inr (pos, n)) => pos ≤ P ∧ n.size ≤ B

private theorem sCandTok_ok {toks : List SubstTok} {cap C V P B L M pos y n : ℕ} {tok : SubstTok}
    {rest : List SCandCmd} {vs : List (List ℕ)} (hL : (encList eSubstTok toks).length + 1 = L)
    (hM : L + 4 * L * (cap + 1) * (L + 7) + 3 * L * (3 * L * (L + 6)) ≤ M)
    (htok : tok ∈ toks) (hcmd : pos ≤ P ∧ y.size ≤ B ∧ n.size ≤ B)
    (hC : rest.length + 1 ≤ C) (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, sCandCmdOk (P + L) (B + M) d)
    (hvs' : ∀ v ∈ vs, v.length ≤ cap ∧ ∀ u ∈ v, u.size ≤ B + M)
    (push : ∀ v : List ℕ, (v.length ≤ cap ∧ ∀ u ∈ v, u.size ≤ B + M) →
      StackBounds (C + (2 * cap + 2)) (V + 1) (sCandCmdOk (P + L) (B + M))
        (fun xs => xs.length ≤ cap ∧ ∀ u ∈ xs, u.size ≤ B + M) (rest, v :: vs)) :
    StackBounds (C + (2 * cap + 2)) (V + 1) (sCandCmdOk (P + L) (B + M))
      (fun xs => xs.length ≤ cap ∧ ∀ u ∈ xs, u.size ≤ B + M)
      (sCandTok toks cap pos y n rest vs tok) := by
  subst hL
  have htb := substTokBound_mem_le htok
  cases tok with simp only [substTokBound, sCandTok] at htb ⊢
  | inp f =>
    refine push _ ⟨length_wireCandsBounded_le f cap y n, fun u hu => ?_⟩
    have := size_le_of_mem_wireCandsBounded hu
    have : 4 * (eWireExpr f).length * (cap + 1) * ((eWireExpr f).length + 7) ≤
        4 * ((encList eSubstTok toks).length + 1) * (cap + 1) *
          ((encList eSubstTok toks).length + 1 + 7) := by
      gcongr <;> omega
    omega
  | cond _ c loSz =>
    exact StackBounds.pushCmds (cmds := [_, _, _]) hC
      (by simp) hV
      (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩, show c.size ≤ B + M by omega⟩) hrest hvs'
  | bind sSz =>
    have hr := sRangeRun_size_le toks (pos + 1) n
    dsimp only at hr
    exact StackBounds.pushCmds (cmds := [_, _]) hC
      (by simp) hV
      (List.forall_iff_forall_mem.1 ⟨⟨by omega, by omega, by omega⟩,
        show pos + 1 ≤ _ ∧ n.size ≤ B + M from ⟨by omega, by omega⟩⟩) hrest hvs'
  | _ => exact push [] ⟨Nat.zero_le _, by simp⟩

private theorem sCandStep_ok (toks : List SubstTok) (cap : ℕ) {C V P B : ℕ}
    {st : List SCandCmd × List (List ℕ)}
    (h : StackBounds C V (sCandCmdOk P B) (fun xs => xs.length ≤ cap ∧ ∀ u ∈ xs, u.size ≤ B) st) :
    let L := (encList eSubstTok toks).length + 1
    let M := L + 4 * L * (cap + 1) * (L + 7) + 3 * L * (3 * L * (L + 6))
    StackBounds (C + (2 * cap + 2)) (V + 1) (sCandCmdOk (P + L) (B + M))
      (fun xs => xs.length ≤ cap ∧ ∀ u ∈ xs, u.size ≤ B + M) (sCandStep toks cap st) := by
  set L := (encList eSubstTok toks).length + 1
  set M := L + 4 * L * (cap + 1) * (L + 7) + 3 * L * (3 * L * (L + 6))
  have hLM : 1 ≤ M := by omega
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_)
    (fun _ hv => ⟨hv.1, fun u h => (hv.2 u h).trans (Nat.le_add_right ..)⟩) (fun _ => rfl) ?_
  · rcases c with ⟨pos, y, n⟩ | c | ⟨pos, n⟩ <;> simp only [sCandCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
  rcases cmd with ⟨pos, y, n⟩ | c | ⟨pos, n⟩ <;> simp only [sCandCmdOk] at hcmd
  · simp only [sCandStep]
    cases htok : toks[pos]? with
    | none => exact push [] ⟨Nat.zero_le _, by simp⟩
    | some tok =>
      exact sCandTok_ok rfl le_rfl (List.mem_of_getElem? htok) hcmd hC hV hrest hvs' push
  · -- `.inr (.inl c)`: append the shifted top list to the one below it
    exact StackBounds.binVal (fun l r => (l ++ r.map (· + c)).take cap)
      (fun l => sCandStep toks cap (.inr (.inl c) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun l r hl hr => ⟨by simp, fun u hu => by
        rcases List.mem_append.mp (List.mem_of_mem_take hu) with hu | hu
        · exact (hl.2 u hu).trans (Nat.le_add_right ..)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          have := hr.2 v hv
          have := Nat.size_add_le_max v c
          omega⟩
  · -- `.inr (.inr (pos, n))`: expand each entry of the top list
    cases vs with
    | nil => exact pop
    | cons zs vs' =>
      simp only [sCandStep]
      refine StackBounds.pushCmds hC ?_ (by simpa using hV) (fun cm hcm => ?_) hrest
        (List.forall_mem_cons.mpr ⟨⟨Nat.zero_le _, by simp⟩, (List.forall_mem_cons.mp hvs').2⟩)
      · simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, List.length_take]
        omega
      · obtain ⟨z, hz, hcm⟩ := List.mem_flatMap.mp hcm
        have := (hvs zs List.mem_cons_self).2 z (List.mem_of_mem_take hz)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        rcases hcm with rfl | rfl
        · exact ⟨by omega, by omega, by omega⟩
        · simp [sCandCmdOk]

private theorem sCandStep_polyTime :
    ComputableInPolyTime
      (fun q : (List SubstTok × ℕ) × List SCandCmd × List (List ℕ) => sCandStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eSubstTok) encUnary) (encStackPair eSCandCmd (encList encNat)))
      (encStackPair eSCandCmd (encList encNat)) := by
  let encS :=
    encProd (encProd (encList eSubstTok) encUnary) (encStackPair eSCandCmd (encList encNat))
  let encOut := encStackPair eSCandCmd (encList encNat)
  refine sumStackStep_polyTime (fun p : List SubstTok × ℕ => sCandStep p.1 p.2) (fun _ _ => rfl)
    ?_ ?_
  · -- `.inl (pos, y, n)`: read the token at `pos`, then dispatch on it
    let encP := encProd encS (encProd encUnary (encProd encNat encNat))
    refine (optionElimWithInput (encA := encP) (encB := eSubstTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (substTok_cases_polyTime (encIn := encProd encP eSubstTok) (t := Prod.snd)
        (F := fun q t => sCandTok q.1.1.1.1 q.1.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2
          q.1.1.2.1 q.1.1.2.2 t)
        (by polytime) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals polytime [sCandTok]
  let encR := encProd encS (encSum encNat (encProd encUnary encNat))
  refine (sumElimWithInput (eg := encR) (ed := encOut) (value := fun p => p.2)
    (left := fun p c => sCandStep p.1.1.1 p.1.1.2 (.inr (.inl c) :: p.1.2.1, p.1.2.2))
    (right := fun p c => sCandStep p.1.1.1 p.1.1.2 (.inr (.inr c) :: p.1.2.1, p.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inr (.inl c)`: append the shifted top list to the one below it
    simp only [sCandStep]
    exact prod (by polytime) (optionElimWithInput (encB := encList encNat) (by polytime)
      (by polytime) (by polytime))
  · -- `.inr (.inr (pos, n))`: expand each entry of the top list
    simp only [sCandStep]
    exact optionElimWithInput (encB := encList encNat) (by polytime) (by polytime) (by polytime)

private theorem sCandRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List SubstTok} {cap y n : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eSubstTok))
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => sCandRun (toks x) (cap x) (y x) (n x)) encIn
      (encList encNat) := by
  have hL := ht.polyBounded_length.add (.const 1)
  have hK := hcap.polyBounded
  refine boundedStackRun_polyTime (fun p : List SubstTok × ℕ => sCandStep p.1 p.2) (ht.prod hcap)
    (by polytime : ComputableInPolyTime (fun x => 3 * (toks x).length * cap x) encIn encUnary)
    (start := fun x => (.inl (0, y x, n x) : SCandCmd)) (by polytime) sCandStep_polyTime
    (fun _ => sCandCmdOk) (fun x B xs => xs.length ≤ cap x ∧ ∀ u ∈ xs, u.size ≤ B)
    [] 5 (by growth_poly [hK]) (.mul (.const 2) hK) hK (.const 0) (hy.prod hn).polyBounded_length
    hL (by growth_poly [hL, hK]) (.const 6)
    (fun _ => by enc_len [sCandCmdOk, length_encNat_eq_size]) ?_ ?_
    (fun x => sCandStep_ok (toks x) (cap x))
  · intro x P B c hc
    rcases c with ⟨pos, y, n⟩ | c | ⟨pos, n⟩ <;>
      enc_len [sCandCmdOk, length_encNat_eq_size] at hc ⊢
  · intro x B xs hxs
    refine (length_encList_le encNat xs (b := B) fun v hv => ?_).trans ?_
    · rw [length_encNat_eq_size]
      exact hxs.2 v hv
    · have := Nat.mul_le_mul_right (2 * B + 1) hxs.1
      linarith

/-- `substPreimagesBounded` is polynomial-time under `eSubstExpr`, a unary cap and binary `y` and
`n`. -/
theorem substPreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {cap y n : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => substPreimagesBounded (s x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  (filterWithInput (sCandRun_polyTime (substToFlat_polyTime hs) hcap hy hn) (by polytime)).dedup

/-- Started at token `pos` on the subtree `s`, the candidate machine lists `s.cands y n` within
`3 * |substToFlat s| * s.candFanout` steps when `s` is non-degenerate and `s.candFanout ≤ cap`. -/
private def SCandRuns (toks : List SubstTok) (cap : ℕ) (s : SubstExpr) : Prop :=
  ∀ pos, substToFlat s <+: toks.drop pos → s.Nondeg → s.candFanout ≤ cap →
    ∀ y n (cs : List SCandCmd) (vs : List (List ℕ)),
      ∃ steps ≤ 3 * (substToFlat s).length * s.candFanout,
        (sCandStep toks cap)^[steps] (.inl (pos, y, n) :: cs, vs) = (cs, s.cands y n :: vs)

open Cslib.ForMathlib.List in
private theorem sCandRuns_cond {toks : List SubstTok} {cap R c : ℕ} {lo hi : SubstExpr}
    (ihLo : SCandRuns toks cap lo) (ihHi : SCandRuns toks cap hi) :
    SCandRuns toks cap (.cond R c lo hi) := by
  intro pos hsub hnd hcap y n cs vs
  obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
  have hlen : (lo.cands y n ++ (hi.cands y n).map (· + c)).length ≤ cap := by
    simpa [SubstExpr.cands] using ((SubstExpr.cond R c lo hi).length_cands_le hnd y n).trans
      ((SubstExpr.fanout_le_candFanout _).trans hcap)
  simp only [SubstExpr.candFanout] at hcap
  obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo hnd.1 (by omega) y n
    (.inl (pos + 1 + (substToFlat lo).length, y, n) :: .inr (.inl c) :: cs) vs
  obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) hhi hnd.2 (by omega) y n
    (.inr (.inl c) :: cs) (lo.cands y n :: vs)
  refine ⟨1 + (s2 + (s1 + 1)), ?_, ?_⟩
  · have := lo.candFanout_pos
    have := hi.candFanout_pos
    simp only [substToFlat, List.length_cons, List.length_append, SubstExpr.candFanout]
    nlinarith
  · simp only [Function.iterate_add_apply, Function.iterate_one, sCandStep, h0, Option.elim,
      sCandTok]
    rw [hr1, hr2]
    simp only [List.tail_cons, List.head?_cons, List.headD_cons, List.take_of_length_le hlen,
      SubstExpr.cands]

open Cslib.ForMathlib.List in
private theorem sCandRuns_bind {toks : List SubstTok} {cap : ℕ} {s t : SubstExpr}
    (ihS : SCandRuns toks cap s) (ihT : SCandRuns toks cap t) :
    SCandRuns toks cap (.bind s t) := by
  intro pos hsub hnd hcap y n cs vs
  obtain ⟨h0, hs, ht⟩ := prefix_drop_cons_append hsub
  have hlenAll := ((SubstExpr.bind s t).length_cands_le hnd y n).trans
    ((SubstExpr.fanout_le_candFanout _).trans hcap)
  simp only [SubstExpr.candFanout] at hcap
  have hcapS : s.candFanout ≤ cap := (Nat.le_mul_of_pos_left _ t.candFanout_pos).trans hcap
  have hcapT : t.candFanout ≤ cap := (Nat.le_mul_of_pos_right _ s.candFanout_pos).trans hcap
  obtain ⟨s1, hs1, hr1⟩ := ihT (pos + 1 + (substToFlat s).length) ht hnd.2 hcapT y
    (s.rangeBound n) (.inr (.inr (pos + 1, n)) :: cs) vs
  set zs := t.cands y (s.rangeBound n)
  have hzs : zs.length ≤ t.candFanout :=
    (t.length_cands_le hnd.2 y _).trans t.fanout_le_candFanout
  obtain ⟨s2, hs2, hr2⟩ := stackRun_flatMap (sCandStep toks cap) cap zs
    (fun z => [.inl (pos + 1, z, n), .inr (.inl 0)]) (fun z => s.cands z n)
    (3 * (substToFlat s).length * s.candFanout + 1)
    (fun z _ cs' acc vs' hacc => by
      obtain ⟨sg, hsg, hrg⟩ := ihS (pos + 1) hs hnd.1 hcapS z n (.inr (.inl 0) :: cs')
        (acc :: vs')
      refine ⟨1 + sg, by omega, ?_⟩
      simp [Function.iterate_add_apply, hrg, sCandStep, List.take_of_length_le hacc])
    cs [] vs (by simpa [SubstExpr.cands, zs] using hlenAll)
  refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
  · have hs2' := hs2.trans (Nat.mul_le_mul_right _ hzs)
    simp only [substToFlat, List.length_cons, List.length_append, SubstExpr.candFanout]
    nlinarith [s.candFanout_pos, t.candFanout_pos]
  · simp only [Function.iterate_add_apply, Function.iterate_one, sCandStep, h0, Option.elim,
      sCandTok, sRangeRun_eq hs]
    rw [hr1]
    simpa [sCandStep, SubstExpr.cands, zs, List.take_of_length_le (hzs.trans hcapT)] using hr2

open Cslib.ForMathlib.List in
private theorem sCandRuns_all (toks : List SubstTok) (cap : ℕ) (s : SubstExpr) :
    SCandRuns toks cap s := by
  induction s with
  | inp f =>
    intro pos hsub hnd hcap y n cs vs
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    refine ⟨1, ?_, ?_⟩
    · have := f.fanout_pos
      simp only [substToFlat, List.length_singleton, SubstExpr.candFanout]
      omega
    · simp only [SubstExpr.Nondeg, SubstExpr.candFanout] at hnd hcap
      simp [sCandStep, sCandTok, h0, SubstExpr.cands, wireCandsBounded_eq hnd hcap]
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    intro pos hsub _ _ y n cs vs
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    exact ⟨1, by simp [substToFlat, SubstExpr.candFanout],
      by simp [sCandStep, sCandTok, h0, SubstExpr.cands]⟩
  | cond R c lo hi ihLo ihHi => exact sCandRuns_cond ihLo ihHi
  | bind s t ihS ihT => exact sCandRuns_bind ihS ihT

/-- For a non-degenerate `s` with `s.candFanout ≤ cap`, the capped preimages are
`s.preimages`. -/
theorem substPreimagesBounded_eq {s : SubstExpr} (hnd : s.Nondeg) {cap : ℕ}
    (hcap : s.candFanout ≤ cap) (y n : ℕ) :
    substPreimagesBounded s cap y n = s.preimages y n := by
  have hrun : sCandRun (substToFlat s) cap y n = s.cands y n :=
    headD_iterate_of_run (sCandStep (substToFlat s) cap)
      (sCandRuns_all (substToFlat s) cap s 0 (by simp) hnd hcap y n [] [])
      (Nat.mul_le_mul_left _ hcap) rfl
  simp only [substPreimagesBounded, SubstExpr.preimages, hrun]

end Cslib.Circuits.Boolean
