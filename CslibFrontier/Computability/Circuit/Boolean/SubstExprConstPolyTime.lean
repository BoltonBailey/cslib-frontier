/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SubstExprPolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
import CslibFrontier.Computability.Circuit.Boolean.WireExprSupportPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.PrefixDrop
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time constant supports of substitution expressions

`SubstExpr.constSupport s m b` is a conservative interval containing every input below `m` at
which `s` supplies the constant `b`. It is computed here on the preorder tokens of `s`
(`eSubstExpr`) by a stack machine in the style of the `WireExpr.inputImage` machine of
`CslibFrontier.Computability.Circuit.Boolean.WireExprRangePolyTime`. A command takes the support
of the subtree at a token position with inputs below a bound, and a `cond` node with radix `0`
joins the support of its low branch with the shifted support of its high branch
(`intervalUnion`, `shiftInterval`). The machine halts within three steps per token, and every step
raises the position and bit-size bounds by at most the encoded length of the tokens plus one, so
the support is polynomial-time.

## Main results

* `Cslib.Circuits.Boolean.substExpr_constSupport_polyTime`: `SubstExpr.constSupport` is
  polynomial-time under `eSubstExpr`, a binary input bound and a Boolean constant, with the
  endpoints of the interval in binary.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_min' intervalUnion_polyTime shiftInterval_polyTime

/-- Command of the support machine: `.inl (pos, m)` takes the support of the subtree at token
`pos` with inputs below `m`, and `.inr c` replaces the top two intervals `r₁` (below) and `r₂`
(on top) by `intervalUnion r₁ (shiftInterval c r₂)`. -/
private abbrev SConstCmd := (ℕ × ℕ) ⊕ ℕ

/-- Encoding of `SConstCmd`: token positions in unary, input bounds and shifts in binary. -/
private abbrev eSConstCmd : SConstCmd ↪ List Bool := encSum (encProd encUnary encNat) encNat

/-- The step of `.inl (pos, m)` for the constant `b` once the token at `pos` is read. A leaf token
pushes its support. A `cond` token with radix `0` schedules its two children and the `.inr c`
command that combines them; a `cond` token with another radix and a `bind` token push `(0, m)`. -/
private def sConstTok (b : Bool) (pos m : ℕ) (cs : List SConstCmd) (vs : List (ℕ × ℕ)) :
    SubstTok → List SConstCmd × List (ℕ × ℕ)
  | .inp f => (cs, (SubstExpr.inp f).constSupport m b :: vs)
  | .const b' => (cs, (SubstExpr.const b').constSupport m b :: vs)
  | .bit f c g => (cs, (SubstExpr.bit f c g).constSupport m b :: vs)
  | .adv base sl f c g => (cs, (SubstExpr.adv base sl f c g).constSupport m b :: vs)
  | .bitLsb f g => (cs, (SubstExpr.bitLsb f g).constSupport m b :: vs)
  | .advLsb base sl f g => (cs, (SubstExpr.advLsb base sl f g).constSupport m b :: vs)
  | .cond R c loSz =>
    if R = 0 then (.inl (pos + 1, min c m) :: .inl (pos + 1 + loSz, m - c) :: .inr c :: cs, vs)
    else (cs, (0, m) :: vs)
  | .bind _ => (cs, (0, m) :: vs)

/-- One step of the support machine on the tokens `toks` for the constant `b`. A missing token
has empty support, and `.inr c` on fewer than two values only pops itself. -/
private def sConstStep (toks : List SubstTok) (b : Bool) :
    List SConstCmd × List (ℕ × ℕ) → List SConstCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.inl (pos, m) :: cs, vs) => toks[pos]?.elim (cs, (0, 0) :: vs) (sConstTok b pos m cs vs)
  | (.inr c :: cs, r₂ :: r₁ :: vs) => (cs, intervalUnion r₁ (shiftInterval c r₂) :: vs)
  | (.inr _ :: cs, vs) => (cs, vs)

/-- Positions are at most `P`, and input bounds and shifts have bit size at most `B`. -/
private def sConstCmdOk (P B : ℕ) : SConstCmd → Prop
  | .inl (pos, m) => pos ≤ P ∧ m.size ≤ B
  | .inr c => c.size ≤ B

private theorem sConstStep_ok (toks : List SubstTok) (b : Bool) {C V P B : ℕ}
    {st : List SConstCmd × List (ℕ × ℕ)}
    (h : StackBounds C V (sConstCmdOk P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st) :
    let L := (encList eSubstTok toks).length + 1
    StackBounds (C + 2) (V + 1) (sConstCmdOk (P + L) (B + L))
      (fun r => r.1.size ≤ B + L ∧ r.2.size ≤ B + L) (sConstStep toks b st) := by
  set L := (encList eSubstTok toks).length + 1
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_)
    (fun _ hv => by omega) (fun _ => rfl) ?_
  · rcases c with ⟨pos, m⟩ | c <;> simp only [sConstCmdOk] at hc ⊢ <;> omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
  rcases cmd with ⟨pos, m⟩ | c <;> simp only [sConstCmdOk] at hcmd
  · -- a leaf pushes an interval with endpoints at most `m`
    have leaf (r : ℕ × ℕ) (h : r.1 ≤ m ∧ r.2 ≤ m) := push r
      ⟨(Nat.size_le_size h.1).trans (hcmd.2.trans (Nat.le_add_right ..)),
        (Nat.size_le_size h.2).trans (hcmd.2.trans (Nat.le_add_right ..))⟩
    simp only [sConstStep]
    cases htok : toks[pos]? with
    | none => exact leaf _ (by simp)
    | some tok =>
      have htb := substTokBound_mem_le (List.mem_of_getElem? htok)
      simp only [Option.elim]
      cases tok with simp only [substTokBound, sConstTok] at htb ⊢
      | cond R c loSz =>
        split_ifs
        · have := Nat.size_le_size (min_le_right c m)
          have := Nat.size_le_size (Nat.sub_le m c)
          exact StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV
            (List.forall_iff_forall_mem.1
              ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, show c.size ≤ B + L by omega⟩)
            hrest hvs'
        · exact leaf _ (by simp)
      | _ => exact leaf _ (by grind [SubstExpr.constSupport])
  · exact StackBounds.binVal (fun r₁ r₂ => intervalUnion r₁ (shiftInterval c r₂))
      (fun l => sConstStep toks b (.inr c :: rest, l)) hC (Nat.le_add_right ..) hV hrest hvs
      hvs' fun r₁ r₂ h₁ h₂ => by
        have := size_intervalUnion_le r₁ (shiftInterval c r₂)
        have := size_shiftInterval_le c r₂
        omega

private theorem sConstStep_polyTime :
    ComputableInPolyTime
      (fun q : (List SubstTok × Bool) × List SConstCmd × List (ℕ × ℕ) => sConstStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eSubstTok) encBool)
        (encStackPair eSConstCmd (encProd encNat encNat)))
      (encStackPair eSConstCmd (encProd encNat encNat)) := by
  let encS := encProd (encProd (encList eSubstTok) encBool)
    (encStackPair eSConstCmd (encProd encNat encNat))
  let encOut := encStackPair eSConstCmd (encProd encNat encNat)
  refine (optionElimWithInput (encA := encS) (encB := eSConstCmd) (encC := encOut)
    (value := fun q : (List SubstTok × Bool) × List SConstCmd × List (ℕ × ℕ) => q.2.1.head?)
    (fallback := fun q => ([], q.2.2))
    (body := fun q c => sConstStep q.1.1 q.1.2 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> rfl
  let encSC := encProd encS eSConstCmd
  refine (sumElimWithInput (eg := encSC) (ed := encOut) (value := fun p => p.2)
    (left := fun p c => sConstStep p.1.1.1 p.1.1.2 (.inl c :: p.1.2.1.tail, p.1.2.2))
    (right := fun p c => sConstStep p.1.1.1 p.1.1.2 (.inr c :: p.1.2.1.tail, p.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inl (pos, m)`: read the token at `pos`, then dispatch on it
    let encP := encProd encSC (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eSubstTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      (substTok_cases_polyTime (encIn := encProd encP eSubstTok) (t := Prod.snd)
        (F := fun q t => sConstTok q.1.1.1.1.2 q.1.2.1 q.1.2.2 q.1.1.1.2.1.tail q.1.1.1.2.2 t)
        (by polytime) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
    all_goals polytime [sConstTok, SubstExpr.constSupport]
  · -- `.inr c`: shift the top interval by `c` and take its union with the one below
    exact (optionElimWithInput (encA := encProd encSC encNat) (encB := encProd encNat encNat)
      (encC := encOut) (value := fun p => p.1.1.2.2.tail.head?)
      (fallback := fun p => (p.1.1.2.1.tail, p.1.1.2.2))
      (body := fun p r => (p.1.1.2.1.tail,
        intervalUnion r (shiftInterval p.2 (p.1.1.2.2.headD (0, 0))) :: p.1.1.2.2.tail.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨⟨_, _, vs⟩, _⟩, _⟩ => by rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

open Cslib.ForMathlib.List in
private theorem sConstStep_run (toks : List SubstTok) (b : Bool) (pos : ℕ) (s : SubstExpr)
    (hsub : substToFlat s <+: toks.drop pos) (m : ℕ) (cs : List SConstCmd)
    (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sConstStep toks b)^[steps] (.inl (pos, m) :: cs, vs) =
        (cs, s.constSupport m b :: vs) := by
  induction s generalizing pos m cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
    refine ⟨1, by simp [substToFlat], ?_⟩
    simp [sConstStep, sConstTok, h0]
  | cond R c lo hi ihLo ihHi =>
    obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
    cases R with
    | zero =>
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo (min c m)
        (.inl (pos + 1 + (substToFlat lo).length, m - c) :: .inr c :: cs) vs
      obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) hhi (m - c)
        (.inr c :: cs) (lo.constSupport (min c m) b :: vs)
      refine ⟨1 + (s2 + (s1 + 1)), by grind [substToFlat], ?_⟩
      simp [Function.iterate_add_apply, sConstStep, sConstTok, h0, hr1, hr2, SubstExpr.constSupport]
    | succ R =>
      exact ⟨1, by grind [substToFlat], by simp [sConstStep, sConstTok, h0, SubstExpr.constSupport]⟩
  | bind _ _ _ _ =>
    exact ⟨1, by grind [substToFlat], by
      simp [sConstStep, sConstTok, (prefix_drop_cons_append hsub).1, SubstExpr.constSupport]⟩

/-- `SubstExpr.constSupport` is polynomial-time under `eSubstExpr`, a binary input bound and a
Boolean constant, with the endpoints of the interval in binary. -/
theorem substExpr_constSupport_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {m : γ → ℕ} {b : γ → Bool}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (s x).constSupport (m x) (b x))
      encIn (encProd encNat encNat) := by
  have ht := substToFlat_polyTime hs
  have hL : PolyBounded (fun x => (encIn x).length)
      fun x => (encList eSubstTok (substToFlat (s x))).length + 1 := by
    growth_poly [ht.polyBounded_length]
  refine (boundedStackRun_polyTime (fun p => sConstStep p.1 p.2) (ht.prod hb)
    (unary_mul.comp ((const 3).prod ((length_list eSubstTok).comp ht)))
    (start := fun x => (.inl (0, m x) : SConstCmd)) (by polytime) sConstStep_polyTime
    (fun _ => sConstCmdOk) (fun _ B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 1 (.const 2)
    (.const 3) (.const 1) (.const 0)
    (by simpa only [length_encNat_eq_size] using hm.polyBounded_length) hL hL (.const 4)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ {P B c} hc => by
      rcases c with ⟨pos, m⟩ | c <;> enc_len [sConstCmdOk, length_encNat_eq_size] at hc ⊢)
    (fun _ {B v} hv => by enc_len [length_encNat_eq_size]) (fun q => sConstStep_ok _ _)).of_enc_eq
    fun x => congrArg (encProd encNat encNat) (headD_iterate_of_run (sConstStep _ _)
      (sConstStep_run _ (b x) 0 (s x) (by simp) (m x) [] []) le_rfl rfl).symm

end Cslib.Circuits.Boolean
