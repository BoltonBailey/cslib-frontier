/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExpr
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Foundations.Data.List.PrefixDrop
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time evaluation of wire expressions

A `WireExpr` is encoded by its preorder token list (`wireToFlat`). Each token stores its
arithmetic parameters in binary and the token count of its left subtree in unary, so a machine
can jump from a node to either child. The recursive token streams of `enc_inductive` store no
subtree sizes, but the evaluator passes an input down and must reach a right child without
walking the left one: `cond` skips a child, and `comp` evaluates its right child first.

`WireExpr.eval` is computed by a stack machine over this token list (`wEvalRun`). A command
evaluates the subtree at a token position on an input, or applies a subtree to the value on top
of the value stack, or adds the top two values. On the tokens of an expression the machine halts
within three steps per token, and every step raises the position and bit-size bounds by at most
the encoded length of the tokens plus four, so the evaluation is polynomial-time.

## Main definitions

* `Cslib.Circuits.Boolean.WireTok`, `Cslib.Circuits.Boolean.wireToFlat`: the preorder tokens.
* `Cslib.Circuits.Boolean.eWireExpr`: the encoding of `WireExpr` by its token list.
* `Cslib.Circuits.Boolean.wEvalRun`: the stack-machine evaluator on a token list.

## Main results

* `Cslib.Circuits.Boolean.wEvalRun_eq`: the evaluator computes `WireExpr.eval`.
* `Cslib.Circuits.Boolean.wireExpr_eval_polyTime`: `WireExpr.eval` is polynomial-time under
  `eWireExpr` and a binary input.
* `Cslib.Circuits.Boolean.wireEval_size_le`: the bit size of a value is at most the input's plus
  a quadratic term in the encoded length of the expression.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The token encoding -/

/-- Preorder token of a `WireExpr`. A node with two children stores the token count of its
left child. -/
inductive WireTok where
  | affine (a b : ℕ)
  | digits (R hiSize : ℕ)
  | cond (R c loSize : ℕ)
  | comp (fSize : ℕ)
  | table (l : List ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `WireTok`: arithmetic parameters in binary, subtree sizes in unary. -/
enc_inductive eWireTok : WireTok where
  | affine : encNat, encNat
  | digits : encNat, encUnary
  | cond : encNat, encNat, encUnary
  | comp : encUnary
  | table : (encList encNat)

attribute [nolint defsWithUnderscore] eWireTok_toSum eWireTok_elim

/-- Case analysis on a computed token is polynomial-time when every branch is, as a function of
the input and the token's fields in their `eWireTok` encodings. -/
theorem wireTok_cases_polyTime {γ σ : Type} {encIn : γ ↪ List Bool}
    {encOut : σ ↪ List Bool} {t : γ → WireTok} {F : γ → WireTok → σ}
    (ht : ComputableInPolyTime t encIn eWireTok)
    (h0 : ComputableInPolyTime (fun q : γ × ℕ × ℕ => F q.1 (.affine q.2.1 q.2.2))
      (encProd encIn (encProd encNat encNat)) encOut)
    (h1 : ComputableInPolyTime (fun q : γ × ℕ × ℕ => F q.1 (.digits q.2.1 q.2.2))
      (encProd encIn (encProd encNat encUnary)) encOut)
    (h2 : ComputableInPolyTime (fun q : γ × ℕ × ℕ × ℕ => F q.1 (.cond q.2.1 q.2.2.1 q.2.2.2))
      (encProd encIn (encProd encNat (encProd encNat encUnary))) encOut)
    (h3 : ComputableInPolyTime (fun q : γ × ℕ => F q.1 (.comp q.2)) (encProd encIn encUnary)
      encOut)
    (h4 : ComputableInPolyTime (fun q : γ × List ℕ => F q.1 (.table q.2))
      (encProd encIn (encList encNat)) encOut) :
    ComputableInPolyTime (fun x => F x (t x)) encIn encOut :=
  ((eWireTok_elim_polyTime h0 h1 h2 h3 h4).comp (id'.prod ht)).of_enc_eq fun x => by
    simp only [Function.comp_apply]
    cases t x <;> rfl

/-- The preorder token list of a `WireExpr`. -/
@[expose] def wireToFlat : WireExpr → List WireTok
  | .affine a b => [.affine a b]
  | .digits R hi lo => .digits R (wireToFlat hi).length :: (wireToFlat hi ++ wireToFlat lo)
  | .cond R c lo hi => .cond R c (wireToFlat lo).length :: (wireToFlat lo ++ wireToFlat hi)
  | .comp f g => .comp (wireToFlat f).length :: (wireToFlat f ++ wireToFlat g)
  | .table l => [.table l]

/-- Distinct wire expressions have distinct token lists. -/
theorem wireToFlat_injective : Function.Injective wireToFlat := by
  intro f
  induction f with
  | affine _ _ | table _ => intro g hg; cases g <;> simp_all [wireToFlat]
  | digits _ _ _ ih1 ih2 | cond _ _ _ _ ih1 ih2 | comp _ _ ih1 ih2 =>
    intro g hg
    cases g <;> simp only [wireToFlat, List.cons.injEq, reduceCtorEq, false_and] at hg
    first
    | (simp only [WireTok.cond.injEq] at hg
       obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [WireTok.digits.injEq] at hg
       obtain ⟨⟨rfl, hlen⟩, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [WireTok.comp.injEq] at hg
       obtain ⟨hlen, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])

/-- The token list of a `WireExpr` is nonempty. -/
theorem wireToFlat_pos (f : WireExpr) : 0 < (wireToFlat f).length := by
  cases f <;> simp [wireToFlat]

/-- Encoding of `WireExpr` by its preorder token list. -/
@[expose] def eWireExpr : WireExpr ↪ List Bool :=
  ⟨fun f => encList eWireTok (wireToFlat f),
    (encList eWireTok).injective.comp wireToFlat_injective⟩

/-- The token list of a computed `WireExpr` is computed by the same machine. -/
theorem wireToFlat_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok) :=
  hf.of_enc_eq fun _ => rfl

private theorem of_wireToFlat_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → WireExpr}
    (hf : ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok)) :
    ComputableInPolyTime f encIn eWireExpr :=
  hf.of_enc_eq fun _ => rfl

section Constructors

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `WireExpr.affine` of computed binary parameters is polynomial-time. -/
theorem wireExpr_affine_polyTime {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.affine (a x) (b x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_affine_polyTime ha hb) (const []))

/-- `WireExpr.digits` of computed parts is polynomial-time. -/
theorem wireExpr_digits_polyTime {R : γ → ℕ} {hi lo : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hhi : ComputableInPolyTime hi encIn eWireExpr)
    (hlo : ComputableInPolyTime lo encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.digits (R x) (hi x) (lo x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons'
    (eWireTok_digits_polyTime hR (length_list' (wireToFlat_polyTime hhi)))
    (listAppend' (wireToFlat_polyTime hhi) (wireToFlat_polyTime hlo)))

/-- `WireExpr.cond` of computed parts is polynomial-time. -/
theorem wireExpr_cond_polyTime {R c : γ → ℕ} {lo hi : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hlo : ComputableInPolyTime lo encIn eWireExpr)
    (hhi : ComputableInPolyTime hi encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.cond (R x) (c x) (lo x) (hi x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_cond_polyTime hR hc
    (length_list' (wireToFlat_polyTime hlo)))
    (listAppend' (wireToFlat_polyTime hlo) (wireToFlat_polyTime hhi)))

/-- `WireExpr.comp` of computed parts is polynomial-time. -/
theorem wireExpr_comp_polyTime {f g : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.comp (f x) (g x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_comp_polyTime (length_list' (wireToFlat_polyTime hf)))
    (listAppend' (wireToFlat_polyTime hf) (wireToFlat_polyTime hg)))

end Constructors

/-- Size budget of one token: the bit sizes of its binary fields, its unary subtree sizes and the
length of its table, plus three. `wireTokBits_mem_le` bounds it by the encoded length of a token
list containing it. -/
@[expose] def wireTokBits : WireTok → ℕ
  | .affine a b => a.size + b.size + 3
  | .digits R hiSz => R.size + hiSz + 3
  | .cond R c loSz => R.size + c.size + loSz + 3
  | .comp fSz => fSz + 3
  | .table l => (l.map Nat.size).sum + l.length + 3

/-- The budget of a token in `toks` is at most the encoded length of `toks` plus three. -/
theorem wireTokBits_mem_le {toks : List WireTok} {t : WireTok} (ht : t ∈ toks) :
    wireTokBits t ≤ (encList eWireTok toks).length + 3 := by
  refine le_trans ?_ (Nat.add_le_add_right (length_le_encList_of_mem eWireTok ht) 3)
  cases t with
  | table l =>
    have h : (l.map Nat.size).sum = (l.map fun a => a.size).sum := rfl
    enc_len [wireTokBits, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size,
      Cslib.Encoding.length_encList]
  | _ => enc_len [wireTokBits, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

/-! ### The stack machine -/

/-- Command of the evaluator: evaluate the subtree at token `pos` on input `j`, apply the subtree
at token `pos` to the top value, or add the top two values. -/
inductive WEvalCmd where
  | eval (pos j : ℕ)
  | apply (pos : ℕ)
  | add
  deriving DecidableEq, Inhabited

/-- Encoding of `WEvalCmd`: token positions in unary, inputs in binary. -/
enc_inductive eWEvalCmd : WEvalCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | add

attribute [nolint defsWithUnderscore] eWEvalCmd_toSum eWEvalCmd_elim

/-- The step of `eval pos j` once the token at `pos` is read. -/
private def wEvalTok (pos j : ℕ) (cs : List WEvalCmd) (vs : List ℕ) :
    WireTok → List WEvalCmd × List ℕ
  | .affine a b => (cs, (a * j + b) :: vs)
  | .digits R hiSz => (.eval (pos + 1) (j / R) :: .eval (pos + 1 + hiSz) (j % R) :: .add :: cs, vs)
  | .cond R c loSz =>
    if j % R < c then (.eval (pos + 1) j :: cs, vs) else (.eval (pos + 1 + loSz) (j - c) :: cs, vs)
  | .comp fSz => (.eval (pos + 1 + fSz) j :: .apply (pos + 1) :: cs, vs)
  | .table l => (cs, l.getD j j :: vs)

/-- One step of the evaluator on the token list `toks`. A missing token evaluates to `0`. -/
private def wEvalStep (toks : List WireTok) : List WEvalCmd × List ℕ → List WEvalCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.eval pos j :: cs, vs) => toks[pos]?.elim (cs, 0 :: vs) (wEvalTok pos j cs vs)
  | (.apply pos :: cs, v :: vs) => (.eval pos v :: cs, vs)
  | (.apply _ :: cs, []) => (cs, [])
  | (.add :: cs, v₂ :: v₁ :: vs) => (cs, (v₁ + v₂) :: vs)
  | (.add :: cs, vs) => (cs, vs)

/-- The evaluator: `3 * toks.length` steps from `eval pos j`, then the top value (`0` if the
value stack is empty). -/
def wEvalRun (toks : List WireTok) (pos j : ℕ) : ℕ :=
  (((wEvalStep toks)^[3 * toks.length] ([.eval pos j], [])).2).headD 0

/-- Positions are at most `P` and inputs have bit size at most `B`. -/
private def wEvalCmdOk (P B : ℕ) : WEvalCmd → Prop
  | .eval pos j => pos ≤ P ∧ j.size ≤ B
  | .apply pos => pos ≤ P
  | .add => True

private theorem size_getD_le (l : List ℕ) (j : ℕ) :
    (l.getD j j).size ≤ j.size + (l.map Nat.size).sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => simp
  | some v =>
    exact le_trans (List.le_sum_of_mem (List.mem_map.2 ⟨v, List.mem_of_getElem? h, rfl⟩))
      (Nat.le_add_left _ _)

/-- Push the commands `cs`, proving them admissible with `t`. -/
local macro "push_cmds " cs:term " by " t:tacticSeq : tactic =>
  `(tactic| (
    refine StackBounds.pushCmds (cmds := $cs) (by assumption) (by simp) (by assumption) ?_
      (by assumption) (by assumption)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      wEvalCmdOk]
    ($t)))

private theorem wEvalStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WEvalCmd × List ℕ} (h : StackBounds C V (wEvalCmdOk P B) (fun v => v.size ≤ B) st) :
    let M := (encList eWireTok toks).length + 4
    StackBounds (C + 2) (V + 1) (wEvalCmdOk (P + M) (B + M)) (fun v => v.size ≤ B + M)
      (wEvalStep toks st) := by
  set M := (encList eWireTok toks).length + 4
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_) (fun _ hv => hv.trans (Nat.le_add_right ..))
    (fun _ => rfl) ?_
  · cases c <;> simp only [wEvalCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  cases cmd with simp only [wEvalCmdOk] at hcmd
  | eval pos j =>
    simp only [wEvalStep]
    cases htok : toks[pos]? with
    | none => exact push 0 (by simp)
    | some tok =>
      have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
      cases tok with (simp only [wireTokBits] at htb; simp only [Option.elim, wEvalTok])
      | affine a b =>
        have := Nat.size_add_le_max (a * j) b; have := Nat.size_mul_le a j
        exact push _ (by omega)
      | table l =>
        have := size_getD_le l j
        exact push _ (by omega)
      | digits R hiSz =>
        have := Nat.size_le_size (Nat.div_le_self j R)
        have := Nat.size_le_size (Nat.mod_le j R)
        push_cmds [_, _, _] by exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      | cond R c loSz =>
        have := Nat.size_le_size (Nat.sub_le j c)
        split_ifs <;> push_cmds [_] by exact ⟨by omega, by omega⟩
      | comp fSz =>
        push_cmds [_, _] by exact ⟨⟨by omega, by omega⟩, by omega⟩
  | apply pos =>
    exact StackBounds.applyTop (WEvalCmd.eval pos)
      (fun l => wEvalStep toks (.apply pos :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun v hv => ⟨by omega, by omega⟩
  | add =>
    exact StackBounds.binVal (· + ·) (fun l => wEvalStep toks (.add :: rest, l))
      hC (Nat.le_add_right ..) hV hrest hvs hvs'
      fun a b ha hb => by have := Nat.size_add_le_max a b; omega

attribute [local fun_prop] unary_add' binary_add' binary_sub' binary_mul' binary_div' binary_mod'
  binary_lt'

private theorem wEvalStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × List WEvalCmd × List ℕ => wEvalStep q.1 q.2)
      (encProd (encList eWireTok) (encStackPair eWEvalCmd encNat))
      (encStackPair eWEvalCmd encNat) := by
  let encS := encProd (encList eWireTok) (encStackPair eWEvalCmd encNat)
  let encOut := encStackPair eWEvalCmd encNat
  refine (optionElimWithInput (encA := encS) (encB := eWEvalCmd) (encC := encOut)
    (value := fun q : List WireTok × List WEvalCmd × List ℕ => q.2.1.head?)
    (fallback := fun q => ([], q.2.2)) (body := fun q c => wEvalStep q.1 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> rfl
  refine (eWEvalCmd_elim_polyTime (encP := encS)
    (g0 := fun p => wEvalStep p.1.1 (.eval p.2.1 p.2.2 :: p.1.2.1.tail, p.1.2.2))
    (g1 := fun p => wEvalStep p.1.1 (.apply p.2 :: p.1.2.1.tail, p.1.2.2))
    (g2 := fun p => wEvalStep p.1.1 (.add :: p.1.2.1.tail, p.1.2.2)) ?_ ?_ ?_).of_enc_eq
    fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `eval pos j`: read the token at `pos`, then dispatch on it
    let encP := encProd encS (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eWireTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (wireTok_cases_polyTime (encIn := encProd encP eWireTok) (t := Prod.snd)
        (F := fun q t => wEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2 t) (by polytime)
        ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals simp only [wEvalTok]; polytime
  · -- `apply pos`: evaluate at `pos` on the top value
    exact (optionElimWithInput (encA := encProd encS encUnary) (encB := encNat) (encC := encOut)
      (value := fun p => p.1.2.2.head?)
      (fallback := fun p => (p.1.2.1.tail, []))
      (body := fun p v => (.eval p.2 v :: p.1.2.1.tail, p.1.2.2.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq fun ⟨⟨_, _, vs⟩, _⟩ => by
      cases vs <;> rfl
  · -- `add`: add the top two values
    exact (optionElimWithInput (encA := encProd encS encUnit) (encB := encNat) (encC := encOut)
      (value := fun p => p.1.2.2.tail.head?)
      (fallback := fun p => (p.1.2.1.tail, p.1.2.2))
      (body := fun p v => (p.1.2.1.tail, (v + p.1.2.2.headD 0) :: p.1.2.2.tail.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq fun ⟨⟨_, _, vs⟩, _⟩ => by
      rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

/-- `wEvalRun` is polynomial-time in the tokens, the unary start position and the binary input. -/
theorem wEvalRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {pos j : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => wEvalRun (toks x) (pos x) (j x)) encIn encNat :=
  (stackRun_polyTime eWireTok eWEvalCmd encNat 0 WEvalCmd.eval wEvalStep wEvalCmdOk
    (fun B v => v.size ≤ B) 2 4 4 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun {P B c} hc => by
      cases c <;>
        enc_len [wEvalCmdOk, eWEvalCmd_apply, eWEvalCmd_toSum, encUnit_apply,
          length_encNat_eq_size] at hc ⊢)
    (by intros; rw [length_encNat_eq_size]; omega) wEvalStep_ok
    (by polytime) wEvalStep_polyTime).comp ((ht.prod hp).prod hj)

/-! ### Correctness -/

open Cslib.ForMathlib.List in
private theorem wEvalStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : wireToFlat f <+: toks.drop pos) (j : ℕ) (cs : List WEvalCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wEvalStep toks)^[steps] (.eval pos j :: cs, vs) = (cs, f.eval j :: vs) := by
  induction f generalizing pos j cs vs with
  | affine _ _ | table _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wEvalStep, wEvalTok, h0, WireExpr.eval]
  | digits R hi lo ihHi ihLo =>
    obtain ⟨h0, hhi, hlo⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) hhi (j / R)
      (.eval (pos + 1 + (wireToFlat hi).length) (j % R) :: .add :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) hlo (j % R)
      (.add :: cs) (hi.eval (j / R) :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp [Function.iterate_add_apply, wEvalStep, wEvalTok, h0, hr1, hr2, WireExpr.eval]
  | cond R c lo hi ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    by_cases hc : j % R < c
    · obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo j cs vs
      refine ⟨s1 + 1, by simp [wireToFlat]; omega, ?_⟩
      simp [wEvalStep, wEvalTok, h0, hc, hr1, WireExpr.eval]
    · obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) hhi (j - c) cs vs
      refine ⟨s2 + 1, by simp [wireToFlat]; omega, ?_⟩
      simp [wEvalStep, wEvalTok, h0, hc, hr2, WireExpr.eval]
  | comp f g ihF ihG =>
    obtain ⟨h0, hf, hg⟩ := prefix_drop_cons_append hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) hg j
      (.apply (pos + 1) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) hf (g.eval j) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp [Function.iterate_add_apply, wEvalStep, wEvalTok, h0, hr1, hr2, WireExpr.eval]

/-- If the tokens of `f` occur in `toks` from position `pos` on, the evaluator started at `pos`
computes `f.eval`. -/
theorem wEvalRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?) (j : ℕ) :
    wEvalRun toks pos j = f.eval j := by
  have hlast := hsub _ (Nat.sub_one_lt (wireToFlat_pos f).ne')
  rw [List.getElem?_eq_getElem (Nat.sub_one_lt (wireToFlat_pos f).ne')] at hlast
  have hlt := (List.getElem?_eq_some_iff.mp hlast).1
  have hpre : wireToFlat f <+: toks.drop pos := by
    refine List.prefix_iff_getElem?.2 fun k hk => ?_
    rw [List.getElem?_drop, hsub k hk, List.getElem?_eq_getElem hk]
  exact headD_iterate_of_run (wEvalStep toks) (wEvalStep_run toks pos f hpre j [] [])
    (by omega) rfl

/-- `WireExpr.eval` is polynomial-time under `eWireExpr` and a binary input. -/
theorem wireExpr_eval_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → WireExpr} {j : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (f x).eval (j x)) encIn encNat :=
  (wEvalRun_polyTime (wireToFlat_polyTime hf) (const 0) hj).of_enc_eq fun x =>
    congrArg encNat (wEvalRun_eq (wireToFlat (f x)) 0 (f x) (fun _ _ => by simp) (j x)).symm

/-- The value of a wire expression has bit size at most the input's plus
`3 * |eWireExpr f| * (|eWireExpr f| + 4)`. -/
theorem wireEval_size_le (f : WireExpr) (j : ℕ) :
    (f.eval j).size ≤ j.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 4) := by
  rw [← wEvalRun_eq (wireToFlat f) 0 f (fun k _ => by simp) j]
  have h := StackBounds.val_headD_iterate wEvalCmdOk (fun B v => v.size ≤ B)
    (wEvalStep (wireToFlat f)) 2 _ _ (show wEvalCmdOk 0 j.size (.eval 0 j) from ⟨le_rfl, le_rfl⟩)
    (wEvalStep_ok (wireToFlat f)) (3 * (wireToFlat f).length) 0 fun _ => Nat.zero_le _
  have hlen := length_le_length_encList eWireTok (wireToFlat f)
  dsimp only [eWireExpr, Function.Embedding.coeFn_mk]
  exact h.trans (by gcongr)

end Cslib.Circuits.Boolean
