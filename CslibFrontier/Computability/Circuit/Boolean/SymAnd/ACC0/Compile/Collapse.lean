/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Evaluate
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.List.GetD

/-!
# Executable layer evaluation, Beigel–Tarui collapse, and shared circuit compiler

Implements pure-`ℕ` modular evaluation of `combineQ`/`digitQ` layers and the Beigel–Tarui parity
amplifier, budget-capped Möbius collapse, multi-layer tower collapse, input-slot restriction, and
the unified circuit compiler `compileCircuit`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.compileCircuit`: shared budget-capped circuit compiler
  mapping `(n, gates, outs, ℓ, U)` to `(inst : SymAndInstance, mods : List ℕ)`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.compileCircuit_n`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.computableInPolyTime_compileCircuit`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.towerS_lift_bounds_core`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.compileCircuit_spec`.

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ACC0Compile

open Finset BitString Polynomial Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ACC0ToSymAnd
open Cslib.BinaryField
open scoped Cslib.Circuits.Boolean.SymAnd.ACC0Compile

attribute [local irreducible] encCompileCtx

/-! ### 1. Pure-`ℕ` modular arithmetic and executable compiler stages -/

private def posMod (M : ℕ) : ℕ := if M = 0 then 1 else M
private def subMod (M b a : ℕ) : ℕ := (M + b - a % M) % M
private def chooseMod (M n k : ℕ) : ℕ := n.choose k % M
private def bitMod (M : ℕ) (b : Bool) : ℕ := if b then 1 % M else 0

private noncomputable def layerOfOpt {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) : Option ℕ → SLayer (Seed ℓ) (Slot n g m)
  | none => ⟨2, fun r => combineQ P r⟩
  | some p₀ => ⟨p₀, fun _ => digitQ P p₀⟩

@[local simp]
private theorem layerOfOpt_p {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) (layer : Option ℕ) :
    (layerOfOpt P m ℓ layer).lift.p = layer.getD 2 := by
  cases layer <;> rfl

private theorem posMod_pos (M : ℕ) : 0 < posMod M := by
  unfold posMod
  split_ifs <;> omega

private theorem posMod_eq_of_pos {M : ℕ} (hM : 0 < M) : posMod M = M := by
  unfold posMod
  exact ite_eq_right hM.ne'

private def evalOneSubParityAmpMod (k M y : ℕ) : ℕ :=
  let fac := powMod M (subMod M 1 y) k
  let kern := ((List.range k).map fun j =>
    chooseMod M (k - 1 + j) j * powMod M y j % M).sum % M
  subMod M 1 (fac * kern)

private def orTestProdMod (w M : ℕ) (pows : List (List Bool)) (ws : List ℕ)
    (rOff : ℕ) (uSub : List ℕ) (negate : Bool) : ℕ :=
  let M' := posMod M
  (List.range w).foldl (fun acc j =>
    let cnt := ws.countP fun wire =>
      ((pows.getD wire []).getD j false) &&
        xor negate (uSub.any fun x => decide (x = rOff + wire))
    acc * subMod M' 1 cnt % M') (1 % M')

private def evalLayerQMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (M : ℕ) (uSub : List ℕ) (t : ℕ) : ℕ :=
  let r := t / ctx.nSlot
  let s := t % ctx.nSlot
  let rOff := r * ctx.nSlot
  let nWire := ctx.n + ctx.g
  let m1 := m + 1
  let hitT := bitMod M (uSub.any fun x => decide (x = t))
  match layer with
  | none =>
    if decide (ctx.n ≤ s) && decide (s < nWire) then
      let k := s - ctx.n
      let gate := ctx.gates.getD k (0, [])
      let wsDedup := ctx.gatesDedup.getD k []
      let pows := ctx.seedPows.getD r []
      if gate.1 = 0 then
        bitMod M !(uSub.any fun x => decide (x = rOff + gate.2.getD 0 0))
      else if gate.1 = 1 then
        orTestProdMod ctx.w M pows wsDedup rOff uSub true
      else if gate.1 = 2 then
        subMod M 1 (orTestProdMod ctx.w M pows wsDedup rOff uSub false)
      else
        bitMod M ((relList m).any fun pi =>
          uSub.any fun x => decide (x = rOff + nWire + (k * (m1 * m1) + pi.1 * m1 + pi.2)))
    else hitT
  | some p₀ =>
    if s < nWire then hitT
    else
      let off := s - nWire
      let k := off / (m1 * m1)
      let rem := off % (m1 * m1)
      let p := rem / m1
      let i := rem % m1
      if decide (p = p₀) &&
          (relList m).any (fun pi => decide (pi.1 = p) && decide (pi.2 = i)) then
        let cnt := (ctx.gates.getD k (0, [])).2.countP fun wire =>
          uSub.any fun x => decide (x = rOff + wire)
        chooseMod M cnt (min (p₀ ^ i) m)
      else hitT

private def ampGateProdMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M : ℕ) (uSub : List ℕ) (S : List ℕ) : ℕ :=
  let M' := posMod M
  S.foldl (fun pacc t =>
    pacc * evalOneSubParityAmpMod k M'
      (powMod M' (evalLayerQMod m layer ctx M' uSub t) (layer.getD 2 - 1)) % M') (1 % M')

private def amplifiedCountMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M : ℕ) (W : List WGate) (uSub : List ℕ) : ℕ :=
  let M' := posMod M
  W.foldl (fun acc entry =>
    (acc + entry.2 % M' * ampGateProdMod m layer ctx k M' uSub entry.1 % M') % M') 0

private def mobiusCoeffMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M U : ℕ) (W : List WGate) (S : List ℕ) : ℕ :=
  let M' := posMod M
  (sublistsLenLeCapped S S.length U).foldl (fun acc uSub =>
    let val := amplifiedCountMod m layer ctx k M' W uSub
    let term := if (S.length - uSub.length) % 2 = 0 then val % M' else subMod M' 0 val
    (acc + term) % M') 0

private def collapseStepExec (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx) (U B : ℕ)
    (W : List WGate) : List WGate :=
  let p := layer.getD 2
  let k := B + 1
  let M := p ^ k
  let fanInCur := (W.map fun e => e.1.length).foldl max 0
  let D := min (fanInCur * ((2 * k - 1) * ((p - 1) * B))) U
  let cand := sublistsLenLeCapped (List.range (ctx.nSeed * ctx.nSlot)) D U
  (cand.map fun S => (S, mobiusCoeffMod m layer ctx k M U W S)).filter fun e => decide (0 < e.2)

private def collapseRunExec (m : ℕ) (ctx : CompileCtx) (U : ℕ) :
    List (Option ℕ) → ℕ → List WGate → List WGate × List ℕ
  | [], _, W => (W, [])
  | layer :: rest, B, W =>
    let p := layer.getD 2
    let M := p ^ (B + 1)
    let W' := collapseStepExec m layer ctx U B W
    let B' := min (5 * B ^ 5) U
    let res := collapseRunExec m ctx U rest B' W'
    (res.1, M :: res.2)

private def restrictAndExpand (ctx : CompileCtx) (U : ℕ) (W : List WGate) : SymAndInstance :=
  let kept := W.filter fun e => e.1.all fun t => decide (t % ctx.nSlot < ctx.n)
  let gates := kept.flatMap fun e =>
    let mask := (List.range ctx.n).map fun i => e.1.any fun t => decide (t % ctx.nSlot = i)
    List.replicate (min e.2 U) mask
  ⟨ctx.n, gates⟩

/-! ### 2. Polynomial-time certificates for the compiler pipeline -/

section PolyEval

open ComputableInPolyTime

variable {α : Type} {encIn : α ↪ List Bool}
variable {fctx : α → CompileCtx} {fk fM fU fB ft fa fe fb fx fw frOff fn : α → ℕ}
variable {fW : α → List WGate} {fuSub fS fws : α → List ℕ} {fpows : α → List (List Bool)}
variable {fneg : α → Bool}

local notation:50 f " ∈ₚ " enc => ComputableInPolyTime f encIn enc

private theorem computableInPolyTime_posMod (hM : fM ∈ₚ encNat) :
    (fun a => posMod (fM a)) ∈ₚ encNat :=
  ite_decide (decide_eq' hM (const 0)) (const 1) hM

private theorem computableInPolyTime_subMod (hM : fM ∈ₚ encNat) (hb : fb ∈ₚ encNat)
    (hx : fx ∈ₚ encNat) : (fun a => subMod (fM a) (fb a) (fx a)) ∈ₚ encNat :=
  binary_mod' (binary_sub' (binary_add' hM hb) (binary_mod' hx hM)) hM

private theorem computableInPolyTime_chooseMod (hM : fM ∈ₚ encNat) (hn : fn ∈ₚ encUnary)
    (hk : fk ∈ₚ encUnary) : (fun a => chooseMod (fM a) (fn a) (fk a)) ∈ₚ encNat :=
  binary_mod' (binary_choose' hn hk) hM

private theorem computableInPolyTime_bitMod (hM : fM ∈ₚ encNat) (hb : fneg ∈ₚ encBool) :
    (fun a => bitMod (fM a) (fneg a)) ∈ₚ encNat :=
  ite hb (binary_mod' (const 1) hM) (const 0)

private theorem computableInPolyTime_powMod_unary (hM : fM ∈ₚ encNat) (ha : fa ∈ₚ encNat)
    (he : fe ∈ₚ encUnary) : (fun a => powMod (fM a) (fa a) (fe a)) ∈ₚ encNat :=
  computableInPolyTime_powMod hM ha (unary_to_binary.comp he)

private theorem computableInPolyTime_foldlMod {γ : Type} {encA : γ ↪ List Bool}
    {flist : α → List γ} {finit : α → ℕ} {fstep : α → ℕ → γ → ℕ}
    (hM : fM ∈ₚ encNat) (hlist : flist ∈ₚ encList encA) (hinit : finit ∈ₚ encNat)
    (hinit_le : ∀ a, finit a ≤ posMod (fM a))
    (hstep : ComputableInPolyTime (fun ⟨⟨a, acc⟩, x⟩ => fstep a acc x)
      (encProd (encProd encIn encNat) encA) encNat) :
    (fun a => (flist a).foldl (fun acc x => fstep a acc x % posMod (fM a)) (finit a)) ∈ₚ encNat :=
  foldlWith_nat_le (encA := encA) id' hlist hinit (computableInPolyTime_posMod hM)
    (binary_mod' hstep
      (computableInPolyTime_posMod (hM.comp ((fst encIn encNat).comp (fst _ _)))))
    hinit_le (fun a _ _ _ _ => (Nat.mod_lt _ (posMod_pos (fM a))).le)

private theorem computableInPolyTime_anyEqUnary (huSub : fuSub ∈ₚ encList encUnary)
    (ht : ft ∈ₚ encUnary) :
    (fun a => (fuSub a).any fun x => decide (x = ft a)) ∈ₚ encBool :=
  anyWithInput huSub (decide_eq' (snd encIn encUnary) (ht.comp (fst encIn encUnary)))

private theorem computableInPolyTime_evalOneSubParityAmpMod (hk : fk ∈ₚ encUnary)
    (hM : fM ∈ₚ encNat) (hy : fx ∈ₚ encNat) :
    (fun a => evalOneSubParityAmpMod (fk a) (fM a) (fx a)) ∈ₚ encNat :=
  computableInPolyTime_subMod hM (const 1) (binary_mul'
    (computableInPolyTime_powMod_unary hM (computableInPolyTime_subMod hM (const 1) hy) hk)
    (binary_mod' (binary_sum.comp (mapWithInput
      (f := fun a j => chooseMod (fM a) (fk a - 1 + j) j * powMod (fM a) (fx a) j % fM a)
      (range.comp hk) (binary_mod' (binary_mul'
        (computableInPolyTime_chooseMod (hM.comp (fst _ _))
          (unary_add' (unary_sub' (hk.comp (fst _ _)) (const 1)) (snd _ _)) (snd _ _))
        (computableInPolyTime_powMod_unary (hM.comp (fst _ _)) (hy.comp (fst _ _)) (snd _ _)))
        (hM.comp (fst _ _))))) hM))

private theorem computableInPolyTime_orTestProdMod (hw : fw ∈ₚ encUnary) (hM : fM ∈ₚ encNat)
    (hpows : fpows ∈ₚ encList encBits) (hws : fws ∈ₚ encList encUnary) (hrOff : frOff ∈ₚ encUnary)
    (huSub : fuSub ∈ₚ encList encUnary) (hneg : fneg ∈ₚ encBool) :
    (fun a => orTestProdMod (fw a) (fM a) (fpows a) (fws a) (frOff a) (fuSub a) (fneg a)) ∈ₚ
      encNat := by
  have ha := (fst encIn encNat).comp (fst (encProd encIn encNat) encUnary)
  have hs := fst (encProd (encProd encIn encNat) encUnary) encUnary
  have ha' := ha.comp hs
  refine computableInPolyTime_foldlMod (encA := encUnary) hM (range.comp hw)
    (binary_mod' (const 1) (computableInPolyTime_posMod hM))
    (fun a => (Nat.mod_lt 1 (posMod_pos (fM a))).le)
    (binary_mul' ((snd encIn encNat).comp (fst _ _))
      (computableInPolyTime_subMod (computableInPolyTime_posMod (hM.comp ha)) (const 1)
        (unary_to_binary.comp (countPWithInput (hws.comp ha) (bool_and'
          (bitsGetDWithInput (listGetDWithInput (hpows.comp ha') (snd _ _) [])
            ((snd _ _).comp hs) false)
          (bool_xor.comp ((hneg.comp ha').prod
            (computableInPolyTime_anyEqUnary (huSub.comp ha')
              (unary_add' (hrOff.comp ha') (snd _ _))))))))))

private theorem computableInPolyTime_evalLayerQMod (m : ℕ) (layer : Option ℕ)
    (hctx : fctx ∈ₚ encCompileCtx) (hM : fM ∈ₚ encNat) (huSub : fuSub ∈ₚ encList encUnary)
    (ht : ft ∈ₚ encUnary) :
    (fun a => evalLayerQMod m layer (fctx a) (fM a) (fuSub a) (ft a)) ∈ₚ encNat := by
  have hn := encCompileCtx_n_polyTime hctx
  have hnSlot := encCompileCtx_nSlot_polyTime hctx
  have hr := unary_div' ht hnSlot
  have hs := unary_mod' ht hnSlot
  have hrOff := unary_mul' hr hnSlot
  have hnWire := unary_add' hn (encCompileCtx_g_polyTime hctx)
  have hbitT := computableInPolyTime_bitMod hM (computableInPolyTime_anyEqUnary huSub ht)
  cases layer with
  | none =>
    have hk := unary_sub' hs hn
    have hgate := listGetDWithInput (encCompileCtx_gates_polyTime hctx) hk (0, [])
    have hg1 := (fst encUnary (encList encUnary)).comp hgate
    have hwsD := listGetDWithInput (encCompileCtx_gatesDedup_polyTime hctx) hk []
    have hsp := listGetDWithInput (encCompileCtx_seedPows_polyTime hctx) hr []
    exact ite (bool_and' (unary_le' hn hs) (unary_lt' hs hnWire))
      (ite_decide (decide_eq' hg1 (const 0))
        (computableInPolyTime_bitMod hM (bool_not.comp (computableInPolyTime_anyEqUnary huSub
          (unary_add' hrOff (listGetDWithInput ((snd _ _).comp hgate) (const 0) 0)))))
        (ite_decide (decide_eq' hg1 (const 1))
          (computableInPolyTime_orTestProdMod (encCompileCtx_w_polyTime hctx) hM hsp hwsD hrOff
            huSub (const true))
          (ite_decide (decide_eq' hg1 (const 2))
            (computableInPolyTime_subMod hM (const 1)
              (computableInPolyTime_orTestProdMod (encCompileCtx_w_polyTime hctx) hM hsp hwsD hrOff
                huSub (const false)))
            (computableInPolyTime_bitMod hM (anyWithInput (encA := encProd encUnary encUnary)
              (const (relList m)) (computableInPolyTime_anyEqUnary (huSub.comp (fst _ _))
                (unary_add' (unary_add' (hrOff.comp (fst _ _)) (hnWire.comp (fst _ _)))
                  (unary_add' (unary_add' (unary_mul' (hk.comp (fst _ _))
                      (const ((m + 1) * (m + 1))))
                    (unary_mul' ((fst encUnary encUnary).comp (snd _ _)) (const (m + 1))))
                    ((snd encUnary encUnary).comp (snd _ _)))))))))) hbitT
  | some p₀ =>
    have hoff := unary_sub' hs hnWire
    have hrem := unary_mod' hoff (const ((m + 1) * (m + 1)))
    have hp := unary_div' hrem (const (m + 1))
    have hi := unary_mod' hrem (const (m + 1))
    exact ite_decide (unary_lt' hs hnWire) hbitT (ite (bool_and' (decide_eq' hp (const p₀))
      (anyWithInput (encA := encProd encUnary encUnary) (const (relList m)) (bool_and'
        (decide_eq' ((fst encUnary encUnary).comp (snd _ _)) (hp.comp (fst _ _)))
        (decide_eq' ((snd encUnary encUnary).comp (snd _ _)) (hi.comp (fst _ _))))))
      (computableInPolyTime_chooseMod hM
        (countPWithInput ((snd encUnary (encList encUnary)).comp
            (listGetDWithInput (encCompileCtx_gates_polyTime hctx)
              (unary_div' hoff (const ((m + 1) * (m + 1)))) (0, [])))
          (computableInPolyTime_anyEqUnary (huSub.comp (fst _ _))
            (unary_add' (hrOff.comp (fst _ _)) (snd _ _))))
        (binary_min_unary_left' (binary_pow' (const p₀) hi) (const m))) hbitT)

private theorem computableInPolyTime_ampGateProdMod (m : ℕ) (layer : Option ℕ)
    (hctx : fctx ∈ₚ encCompileCtx) (hk : fk ∈ₚ encUnary) (hM : fM ∈ₚ encNat)
    (huSub : fuSub ∈ₚ encList encUnary) (hS : fS ∈ₚ encList encUnary) :
    (fun a => ampGateProdMod m layer (fctx a) (fk a) (fM a) (fuSub a) (fS a)) ∈ₚ encNat := by
  have ha := (fst encIn encNat).comp (fst (encProd encIn encNat) encUnary)
  have hM' := computableInPolyTime_posMod (hM.comp ha)
  exact computableInPolyTime_foldlMod (encA := encUnary) hM hS
    (binary_mod' (const 1) (computableInPolyTime_posMod hM))
    (fun a => (Nat.mod_lt 1 (posMod_pos (fM a))).le)
    (binary_mul' ((snd encIn encNat).comp (fst _ _)) (computableInPolyTime_evalOneSubParityAmpMod
      (hk.comp ha) hM' (computableInPolyTime_powMod_unary hM' (computableInPolyTime_evalLayerQMod
        m layer (hctx.comp ha) hM' (huSub.comp ha) (snd _ _)) (const (layer.getD 2 - 1)))))

private theorem computableInPolyTime_amplifiedCountMod (m : ℕ) (layer : Option ℕ)
    (hctx : fctx ∈ₚ encCompileCtx) (hk : fk ∈ₚ encUnary) (hM : fM ∈ₚ encNat)
    (hW : fW ∈ₚ encWList) (huSub : fuSub ∈ₚ encList encUnary) :
    (fun a => amplifiedCountMod m layer (fctx a) (fk a) (fM a) (fW a) (fuSub a)) ∈ₚ encNat := by
  have ha := (fst encIn encNat).comp (fst (encProd encIn encNat) encWGate)
  have hM' := computableInPolyTime_posMod (hM.comp ha)
  exact computableInPolyTime_foldlMod (encA := encWGate) hM hW (const 0) (fun _ => Nat.zero_le _)
    (binary_add' ((snd encIn encNat).comp (fst _ _)) (binary_mod' (binary_mul'
      (binary_mod' ((snd (encList encUnary) encNat).comp (snd _ _)) hM')
      (computableInPolyTime_ampGateProdMod m layer (hctx.comp ha) (hk.comp ha) hM'
        (huSub.comp ha) ((fst (encList encUnary) encNat).comp (snd _ _)))) hM'))

private theorem computableInPolyTime_mobiusCoeffMod (m : ℕ) (layer : Option ℕ)
    (hctx : fctx ∈ₚ encCompileCtx) (hk : fk ∈ₚ encUnary) (hM : fM ∈ₚ encNat)
    (hU : fU ∈ₚ encUnary) (hW : fW ∈ₚ encWList) (hS : fS ∈ₚ encList encUnary) :
    (fun a => mobiusCoeffMod m layer (fctx a) (fk a) (fM a) (fU a) (fW a) (fS a)) ∈ₚ encNat := by
  have ha := (fst encIn encNat).comp (fst (encProd encIn encNat) (encList encUnary))
  have hM' := computableInPolyTime_posMod (hM.comp ha)
  have hval := computableInPolyTime_amplifiedCountMod m layer (hctx.comp ha) (hk.comp ha) hM'
    (hW.comp ha) (snd _ _)
  exact computableInPolyTime_foldlMod (encA := encList encUnary) hM
    (computableInPolyTime_sublistsLenLeCapped hS (length_list' hS) hU) (const 0)
    (fun _ => Nat.zero_le _) (binary_add' ((snd encIn encNat).comp (fst _ _))
      (ite_decide (decide_eq' (unary_mod' (unary_sub' (length_list' (hS.comp ha))
          (length_list' (snd _ _))) (const 2)) (const 0))
        (binary_mod' hval hM') (computableInPolyTime_subMod hM' (const 0) hval)))

private theorem computableInPolyTime_collapseStepExec (m : ℕ) (layer : Option ℕ)
    (hctx : fctx ∈ₚ encCompileCtx) (hU : fU ∈ₚ encUnary) (hB : fB ∈ₚ encUnary)
    (hW : fW ∈ₚ encWList) :
    (fun a => collapseStepExec m layer (fctx a) (fU a) (fB a) (fW a)) ∈ₚ encWList := by
  have hk := unary_add' hB (const 1)
  have hM := binary_pow' (const (layer.getD 2)) hk
  have hcand := computableInPolyTime_sublistsLenLeCapped
    (range.comp (unary_mul' (encCompileCtx_nSeed_polyTime hctx)
      (encCompileCtx_nSlot_polyTime hctx)))
    (unary_min' (unary_mul' ((unary_foldl_max 0).comp
        ((map (length_list' (fst (encList encUnary) encNat))).comp hW))
      (unary_mul' (unary_sub' (unary_mul' (const 2) hk) (const 1))
        (unary_mul' (const (layer.getD 2 - 1)) hB))) hU) hU
  exact (filter (binary_lt' (const 0) (snd (encList encUnary) encNat))).comp
    (mapWithInput hcand ((snd encIn (encList encUnary)).prod
      (computableInPolyTime_mobiusCoeffMod m layer (hctx.comp (fst _ _)) (hk.comp (fst _ _))
        (hM.comp (fst _ _)) (hU.comp (fst _ _)) (hW.comp (fst _ _)) (snd _ _))))

private theorem computableInPolyTime_collapseRunExec (m : ℕ) (Ls : List (Option ℕ))
    (hctx : fctx ∈ₚ encCompileCtx) (hU : fU ∈ₚ encUnary) (hB : fB ∈ₚ encUnary)
    (hW : fW ∈ₚ encWList) :
    (fun a => collapseRunExec m (fctx a) (fU a) Ls (fB a) (fW a)) ∈ₚ
      encProd encWList (encList encNat) := by
  induction Ls generalizing fB fW with
  | nil => exact hW.prod (const [])
  | cons layer rest ih =>
    have hres := ih (binary_min_unary_left' (binary_mul' (const 5)
        (binary_pow' (unary_to_binary.comp hB) (const 5))) hU)
      (computableInPolyTime_collapseStepExec m layer hctx hU hB hW)
    exact hres.fst'.prod ((ComputableInPolyTime.cons encNat).comp
      ((binary_pow' (const (layer.getD 2)) (unary_add' hB (const 1))).prod hres.snd'))

private theorem computableInPolyTime_restrictAndExpand (hctx : fctx ∈ₚ encCompileCtx)
    (hU : fU ∈ₚ encUnary) (hW : fW ∈ₚ encWList) :
    (fun a => restrictAndExpand (fctx a) (fU a) (fW a)) ∈ₚ encSymAndInstance := by
  have hn := encCompileCtx_n_polyTime hctx
  have hnSlot := encCompileCtx_nSlot_polyTime hctx
  have hp1 := fst encIn encWGate
  have hp2 := snd encIn encWGate
  exact encSymAndInstance_mk_polyTime hn (flatMapWithInput
    (filterWithInput hW (allWith (unary_lt' (unary_mod' (snd _ _) (hnSlot.comp (fst _ _)))
      (hn.comp (fst _ _))) hp1 ((fst (encList encUnary) encNat).comp hp2)))
    (replicate (binary_min_unary_left' ((snd (encList encUnary) encNat).comp hp2) (hU.comp hp1))
      (listToBits.comp (mapWithInput (range.comp (hn.comp hp1))
        (anyWithInput ((fst (encList encUnary) encNat).comp (hp2.comp (fst _ _)))
          (decide_eq' (unary_mod' (snd _ _) (hnSlot.comp (hp1.comp ((fst _ _).comp (fst _ _)))))
            ((snd (encProd encIn encWGate) encUnary).comp (fst _ _))))))))

end PolyEval

/-! ### 3. Modular correctness of layer evaluation and Möbius collapse -/

private theorem subMod_modEq {M : ℕ} (hM : 0 < M) (b a : ℕ) :
    ((subMod M b a : ℕ) : ℤ) ≡ (b : ℤ) - (a : ℤ) [ZMOD (M : ℤ)] := by
  have hlt := Nat.mod_lt a hM
  rw [subMod, Int.natCast_emod, Int.natCast_sub (by omega), Nat.cast_add, Int.natCast_emod]
  simpa only [zero_add] using (Int.mod_modEq _ _).trans
    (((Int.modEq_zero_iff_dvd.2 dvd_rfl).add_right (b : ℤ)).sub (Int.mod_modEq a M))

private theorem subMod_one_modEq {M : ℕ} (hM : 0 < M) (a : ℕ) :
    ((subMod M 1 a : ℕ) : ℤ) ≡ 1 - (a : ℤ) [ZMOD (M : ℤ)] := by
  simpa only [Nat.cast_one] using subMod_modEq hM 1 a

private theorem powMod_modEq {M : ℕ} (hM : 0 < M) (a e : ℕ) :
    ((powMod M a e : ℕ) : ℤ) ≡ (a : ℤ) ^ e [ZMOD (M : ℤ)] := by
  rw [powMod_of_ne_zero hM.ne', Int.natCast_emod, Int.natCast_pow]
  exact Int.mod_modEq _ _

private theorem bitMod_modEq {M : ℕ} (b : Bool) :
    ((bitMod M b : ℕ) : ℤ) ≡ bitVal ℤ b [ZMOD (M : ℤ)] := by
  cases b
  · exact Int.ModEq.rfl
  · simpa only [bitMod, ↓reduceIte, bitVal, Int.natCast_emod, Nat.cast_one] using Int.mod_modEq 1 M

private theorem bitMod_any_eq_modEq {n g m ℓ M : ℕ} (uSub : List ℕ) (t : Seed ℓ × Slot n g m) :
    ((bitMod M (uSub.any fun x => decide (x = slotToNat t)) : ℕ) : ℤ) ≡
      bitVal ℤ (decide (t ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  simpa only [← List.decide_mem_eq_any, mem_decodeIdxSet] using bitMod_modEq (M := M) _

private theorem foldl_add_mod_modEq {α : Type*} {M : ℕ} (l : List α) (f : α → ℕ) (g : α → ℤ)
    (h : ∀ a ∈ l, (f a : ℤ) ≡ g a [ZMOD (M : ℤ)]) :
    ((l.foldl (fun acc x => (acc + f x) % M) 0 : ℕ) : ℤ) ≡ (l.map g).sum [ZMOD (M : ℤ)] := by
  have hsum := Nat.foldl_add_mod f M l 0
  simp only [Nat.zero_mod, Nat.zero_add] at hsum
  rw [hsum, Int.natCast_emod, Nat.cast_list_sum, List.map_map]
  exact (Int.mod_modEq _ _).trans (Int.ModEq.listSum_map h)

private theorem any_relList_iff {m : ℕ} (P : ℕ × ℕ → Bool) :
    (relList m).any P = true ↔ ∃ pi ∈ rel m, P (pi.1.val, pi.2.val) = true := by
  simp only [List.any_eq_true, mem_rel]
  exact ⟨fun ⟨⟨p, i⟩, hpi, hP⟩ =>
      let ⟨hp, hi, hpr, hdvd⟩ := mem_relList_iff.1 hpi
      ⟨(⟨p, hp⟩, ⟨i, hi⟩), ⟨hpr, hdvd⟩, hP⟩,
    fun ⟨⟨p, i⟩, ⟨hpr, hdvd⟩, hP⟩ => ⟨(p.val, i.val), by simp [p.isLt, i.isLt, hpr, hdvd], hP⟩⟩

private theorem evalOneSubParityAmpMod_modEq {k M y : ℕ} (hM : 0 < M) :
    ((evalOneSubParityAmpMod k M y : ℕ) : ℤ) ≡
      1 - (parityAmplifier k).eval (y : ℤ) [ZMOD (M : ℤ)] := by
  refine (subMod_one_modEq hM _).trans (Int.ModEq.sub_left 1 ?_)
  rw [Nat.cast_mul, parityAmplifier, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  refine ((powMod_modEq hM _ k).trans ((subMod_one_modEq hM y).pow k)).mul ?_
  rw [Int.natCast_emod]
  refine (Int.mod_modEq _ _).trans ?_
  rw [parityKernel, paritySeriesAux, ← Polynomial.coe_evalRingHom, map_sum,
    Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Int.ModEq.sum fun j _ => ?_
  simp only [Function.comp_apply, Polynomial.coe_evalRingHom, eval_mul, eval_natCast, eval_pow,
    eval_X, chooseMod, Int.natCast_emod, Nat.cast_mul]
  exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul (powMod_modEq hM y j))

private theorem orTestProdMod_modEq {n g m ℓ M ar : ℕ} (hM : 0 < M) (r : Seed ℓ)
    (ws : Fin ar → Wire n g) (uSub : List ℕ) (neg : Bool) :
    let w := 2 * ℓ + 2
    let rIdx := (BinaryField.equivFin (show w ≠ 0 by omega) r).val
    ((orTestProdMod w M (seedPowsForSeed (fieldTable w) w (n + g) rIdx)
      ((List.ofFn fun a => (ws a).toNat).eraseDupsBy fun a b => decide (a = b))
      (rIdx * slotCount n g m) uSub neg : ℕ) : ℤ) ≡
    ∏ j : Fin w, (1 - ∑ wire ∈ Finset.univ.image ws,
      (((seedBasis ℓ).repr (r ^ widx wire) j).val : ℤ) *
        bitVal ℤ (xor neg (decide ((r, Sum.inl wire) ∈ decodeIdxSet n g m ℓ uSub))))
      [ZMOD (M : ℤ)] := by
  set w := 2 * ℓ + 2
  have hw : w ≠ 0 := by omega
  set rIdx := (BinaryField.equivFin hw r).val
  set wsD := (List.ofFn fun a => (ws a).toNat).eraseDupsBy fun a b => decide (a = b)
  set sp := seedPowsForSeed (fieldTable w) w (n + g) rIdx
  unfold orTestProdMod
  simp only [posMod_eq_of_pos hM, Nat.foldl_mul_mod, Nat.one_mul, Int.natCast_emod,
    List.prod_map_range, Nat.cast_prod]
  refine (Int.mod_modEq _ _).trans (Int.ModEq.prod fun j _ => (subMod_one_modEq hM _).trans ?_)
  have hwsD : wsD.toFinset = (Finset.univ.image ws).image Wire.toNat := by
    ext x
    simp [wsD, List.mem_eraseDupsBy_eq]
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_eraseDupsBy_eq _).filter _),
    List.toFinset_filter, hwsD, Finset.filter_image,
    Finset.card_image_of_injective _ Wire.toNat_injective, Finset.card_filter, Nat.cast_sum]
  rw [Int.ModEq]
  refine congrArg (fun s : ℤ => (1 - s) % (M : ℤ)) (Finset.sum_congr rfl fun wire _ => ?_)
  have hrepr : ((seedBasis ℓ).repr (r ^ widx wire) j).val =
      ((sp.getD wire.toNat []).getD j.val false).toNat := by
    have hfv := seedPowsForSeed_spec hw (n + g) (BinaryField.equivFin hw r).isLt
      (Wire.toNat_lt wire)
    rw [(BinaryField.equivFin hw).symm_apply_apply r] at hfv
    rw [show widx wire = wire.toNat by cases wire <;> rfl, ← hfv, seedBasis, repr_fieldOfBits]
    cases (sp.getD wire.toNat []).getD j.val false <;> rfl
  simp only [hrepr, mem_decodeIdxSet, slotToNat_inl, ← List.decide_mem_eq_any]
  cases (sp.getD wire.toNat []).getD j.val false <;>
    cases xor neg (decide (rIdx * slotCount n g m + wire.toNat ∈ uSub)) <;> simp [bitVal]

private theorem evalLayerQMod_modEq {n g m ℓ M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (uSub : List ℕ) (t : Seed ℓ × Slot n g m) :
    ((evalLayerQMod m layer ctx M uSub (slotToNat t) : ℕ) : ℤ) ≡
      (layerOfOpt P m ℓ layer).lift.q t
        (fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  rcases t with ⟨r, s⟩
  have hw : 2 * ℓ + 2 ≠ 0 := by omega
  cases layer with
  | none =>
    simp only [evalLayerQMod, layerOfOpt, SLayer.lift, hctx.hn, hctx.hg, hctx.hnSlot, hctx.hw,
      slotToNat_div, slotToNat_mod]
    rcases s with (i | k) | ⟨k, p, i⟩
    · simp only [slotOffset, Nat.not_le.2 i.isLt, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, combineQ]
      exact bitMod_any_eq_modEq uSub _
    · simp only [slotOffset, Nat.le_add_right, Nat.add_lt_add_left k.isLt n, decide_true,
        Bool.and_self, ↓reduceIte, Nat.add_sub_cancel_left, combineQ]
      rw [hctx.hgates k, hctx.hdedup k, hctx.hseedPows _ (BinaryField.equivFin hw r).isLt]
      cases hop : P.lines k with
      | mk op ws =>
        rcases op with ((_ | ar | ar) | ar)
        · have hlen1 : 0 < (List.ofFn fun a => (ws a).toNat).length := by
            simp [Unbounded.extSignature]
          simp only [extOpTag, ↓reduceIte, linePoly, List.getD_eq_getElem _ _ hlen1,
            List.getElem_ofFn, ← List.decide_mem_eq_any, mem_decodeIdxSet, slotToNat_inl]
          refine (bitMod_modEq _).trans ?_
          by_cases hmem :
            (BinaryField.equivFin hw r).val * slotCount n g m + (ws 0).toNat ∈ uSub <;>
            simp [hmem, bitVal]
        · simp only [extOpTag, Nat.one_ne_zero, ↓reduceIte, linePoly, orTest, sub_sub_cancel]
          simpa only [Bool.true_xor] using orTestProdMod_modEq (m := m) (ℓ := ℓ) hM r ws uSub true
        · simp only [extOpTag, Nat.succ_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, linePoly,
            orTest]
          exact (subMod_one_modEq hM _).trans (Int.ModEq.sub_left 1
            (by simpa only [Bool.false_xor] using
              orTestProdMod_modEq (m := m) (ℓ := ℓ) hM r ws uSub false))
        · simp only [extOpTag, Nat.succ_ne_zero, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, linePoly]
          rw [← bitVal_decide_exists_mem, Bool.eq_iff_iff.2 ((by
            simp only [any_relList_iff, ← List.decide_mem_eq_any, decide_eq_true_eq,
              mem_decodeIdxSet, slotToNat, slotOffset, Nat.add_assoc] :
            ((relList m).any fun pi =>
              uSub.any fun x => decide (x = (BinaryField.equivFin hw r).val * slotCount n g m +
                (n + g) + (k.val * ((m + 1) * (m + 1)) + pi.1 * (m + 1) + pi.2))) = true ↔
              ∃ pi ∈ rel m, (r, Sum.inr (k, pi)) ∈ decodeIdxSet n g m ℓ uSub).trans
            decide_eq_true_iff.symm)]
          exact bitMod_modEq _
    · simp only [slotOffset, Nat.not_lt.2 (Nat.le_add_right (n + g) _), decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, combineQ]
      exact bitMod_any_eq_modEq uSub _
  | some p₀ =>
    simp only [evalLayerQMod, layerOfOpt, SLayer.lift, hctx.hn, hctx.hg, hctx.hnSlot,
      slotToNat_div, slotToNat_mod]
    rcases s with wire | ⟨k, p, i⟩
    · simp only [slotOffset_inl, Wire.toNat_lt wire, ↓reduceIte, digitQ]
      exact bitMod_any_eq_modEq uSub _
    · obtain ⟨hk, hp, hi⟩ := inrOffset_div_mod k p i
      simp only [slotOffset, Nat.not_lt.2 (Nat.le_add_right (n + g) _), ↓reduceIte,
        Nat.add_sub_cancel_left, hk, hp, hi, digitQ]
      have hcond_iff : (decide (p.val = p₀) && (relList m).any
          (fun pi => decide (pi.1 = p.val) && decide (pi.2 = i.val))) = true ↔
          (p.val = p₀ ∧ (p, i) ∈ rel m) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, any_relList_iff]
        exact ⟨fun ⟨hp0, ⟨p', i'⟩, hpi, h1, h2⟩ => ⟨hp0, Fin.ext h1 ▸ Fin.ext h2 ▸ hpi⟩,
          fun ⟨hp0, hpi⟩ => ⟨hp0, (p, i), hpi, rfl, rfl⟩⟩
      by_cases hcond : p.val = p₀ ∧ (p, i) ∈ rel m
      · rw [ite_eq_left (hcond_iff.2 hcond), ite_eq_left hcond]
        have he_le : p₀ ^ i.val ≤ m := by
          obtain ⟨rfl, hpi⟩ := hcond
          exact (Nat.pow_le_pow_right (mem_rel.1 hpi).1.pos (Nat.le_succ _)).trans
            (Nat.le_of_dvd hm (mem_rel.1 hpi).2)
        rw [Nat.min_eq_left he_le, hctx.hgates k, digitPoly, sum_powersetCard_monomial, chooseMod,
          show ((List.ofFn fun a => ((P.lines k).wires a).toNat).countP fun wire =>
              uSub.any fun x => decide (x = (BinaryField.equivFin hw r).val *
                slotCount n g m + wire)) =
              #{a | decide ((r, Sum.inl ((P.lines k).wires a)) ∈
                decodeIdxSet n g m ℓ uSub) = true} by
            rw [List.countP_ofFn, Finset.card_filter, Finset.card_filter]
            exact Finset.sum_congr rfl fun a _ => by
              simp only [← List.decide_mem_eq_any, mem_decodeIdxSet, slotToNat_inl],
          Int.natCast_emod]
        exact Int.mod_modEq _ _
      · rw [ite_eq_right (fun h => hcond (hcond_iff.1 h)), ite_eq_right hcond]
        exact bitMod_any_eq_modEq uSub _

private theorem amplifiedCountMod_modEq {n g m ℓ M k : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (W : List WGate)
    (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C) (uSub : List ℕ) :
    let L := layerOfOpt P m ℓ layer
    ((amplifiedCountMod m layer ctx k M W uSub : ℕ) : ℤ) ≡
      SymAnd.amplifiedCount C L.lift k
        (fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  let L := layerOfOpt P m ℓ layer
  let v : Seed ℓ × Slot n g m → Bool := fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)
  let slotF (t : Seed ℓ × Slot n g m) : ℤ :=
    1 - (parityAmplifier k).eval (L.lift.q t v ^ (L.lift.p - 1))
  have hslot_mod (t : Seed ℓ × Slot n g m) :
      ((evalOneSubParityAmpMod k M
        (powMod M (evalLayerQMod m layer ctx M uSub (slotToNat t))
          (layer.getD 2 - 1)) : ℕ) : ℤ) ≡ slotF t [ZMOD (M : ℤ)] := by
    have hpow : ((powMod M (evalLayerQMod m layer ctx M uSub (slotToNat t))
        (layer.getD 2 - 1) : ℕ) : ℤ) ≡ L.lift.q t v ^ (L.lift.p - 1) [ZMOD (M : ℤ)] := by
      rw [← layerOfOpt_p P m ℓ layer]
      exact (powMod_modEq hM _ _).trans ((evalLayerQMod_modEq hm hM P hctx layer uSub t).pow _)
    refine (evalOneSubParityAmpMod_modEq hM).trans (Int.ModEq.sub_left 1 ?_)
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Int.ModEq.sum fun i _ => Int.ModEq.mul_left _ (hpow.pow i)
  have hsum_eq : SymAnd.amplifiedCount C L.lift k v =
      (W.map fun e => (e.2 : ℤ) * ∏ t ∈ decodeIdxSet n g m ℓ e.1, slotF t).sum := by
    rw [SymAnd.amplifiedCount, ← hW.1, decodeWList, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, ← Multiset.sum_coe, Multiset.map_coe]
    rfl
  dsimp only
  rw [hsum_eq, amplifiedCountMod, posMod_eq_of_pos hM]
  refine foldl_add_mod_modEq W _ _ fun e he => ?_
  obtain ⟨hnd, hlt, _⟩ := hW.2 e he
  rw [Int.natCast_emod, Nat.cast_mul, Int.natCast_emod]
  refine (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul ?_)
  simp only [ampGateProdMod, posMod_eq_of_pos hM, Nat.foldl_mul_mod, Nat.one_mul,
    Int.natCast_emod, Nat.cast_list_prod, List.map_map]
  refine (Int.mod_modEq _ _).trans ?_
  rw [← List.prod_toFinset _ hnd, ← image_slotToNat_decodeIdxSet hlt,
    Finset.prod_image slotToNat_injective.injOn]
  exact Int.ModEq.prod fun t _ => hslot_mod t

private theorem mobiusCoeffMod_eq {n g m ℓ k M U : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (W : List WGate)
    (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    {S : List ℕ} (hSnd : S.Nodup) (hSlt : ∀ a ∈ S, a < totalSlots n g m ℓ)
    (h2S : 2 ^ S.length ≤ U) :
    let L := layerOfOpt P m ℓ layer
    mobiusCoeffMod m layer ctx k M U W S =
      (subsetMobius (fun U' => SymAnd.amplifiedCount C L.lift k fun t => decide (t ∈ U'))
        (decodeIdxSet n g m ℓ S) % (M : ℤ)).toNat := by
  let L := layerOfOpt P m ℓ layer
  let F := S.sublists'.filter fun s => decide (s.length ≤ S.length)
  have hsubs : sublistsLenLeCapped S S.length U = F :=
    sublistsLenLeCapped_eq ((List.length_filter_le _ _).trans (by simpa using h2S))
  have hSlen : #(decodeIdxSet n g m ℓ S) = S.length :=
    Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hSnd hSlt
  let f (U' : Finset (Seed ℓ × Slot n g m)) : ℤ :=
    (-1 : ℤ) ^ (#(decodeIdxSet n g m ℓ S) - #U') *
      SymAnd.amplifiedCount C L.lift k fun t => decide (t ∈ U')
  have hsum_f : (F.map fun u => f (decodeIdxSet n g m ℓ u)).sum =
      subsetMobius (fun U' => SymAnd.amplifiedCount C L.lift k fun t => decide (t ∈ U'))
        (decodeIdxSet n g m ℓ S) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe,
      show (fun u => f (decodeIdxSet n g m ℓ u)) = f ∘ decodeIdxSet n g m ℓ from rfl,
      ← Multiset.map_map, map_decodeFinEquiv_sublists_filter (slotEquiv n g m ℓ) hSnd hSlt,
      Finset.filter_true_of_mem fun U' hU' =>
        (Finset.card_le_card (Finset.mem_powerset.1 hU')).trans_eq hSlen,
      subsetMobius, Finset.sum_eq_multiset_sum]
    simp only [f, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hltM : mobiusCoeffMod m layer ctx k M U W S < M := by
    rw [mobiusCoeffMod, posMod_eq_of_pos hM, hsubs]
    exact Nat.foldl_add_mod _ M F 0 ▸ Nat.mod_lt _ hM
  rw [← Nat.mod_eq_of_lt hltM, ← Int.toNat_natCast (_ % M), Int.natCast_emod]
  refine congrArg Int.toNat ?_
  rw [mobiusCoeffMod, posMod_eq_of_pos hM, hsubs, ← hsum_f]
  refine foldl_add_mod_modEq F _ _ fun uSub hu => ?_
  have huSub := List.mem_sublists'.1 (List.mem_filter.1 hu).1
  have hulen : #(decodeIdxSet n g m ℓ uSub) = uSub.length :=
    Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) (huSub.nodup hSnd)
      fun a ha => hSlt a (huSub.subset ha)
  dsimp only [f]
  rw [hSlen, hulen]
  refine Int.ModEq.trans ?_
    (Int.ModEq.mul_left _ (amplifiedCountMod_modEq hm hM P hctx layer W C hW uSub))
  by_cases hpar : (S.length - uSub.length) % 2 = 0
  · rw [ite_eq_left hpar, Int.natCast_emod, (Nat.even_iff.2 hpar).neg_one_pow, one_mul]
    exact Int.mod_modEq _ _
  · rw [ite_eq_right hpar, (Nat.odd_iff.2 (by omega)).neg_one_pow, neg_one_mul]
    simpa only [Nat.cast_zero, zero_sub] using subMod_modEq hM 0 _

private theorem collapseStepExec_rep {n g m ℓ B U : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (hp : (layer.getD 2).Prime)
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hD_U : C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B)) ≤ U)
    (hSub_U : (Fintype.card (Seed ℓ × Slot n g m) + 1) ^
        (C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) ≤ U)
    (hPow_U : 2 ^ (C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) ≤ U) :
    let L := layerOfOpt P m ℓ layer
    WListRep n g m ℓ
      (collapseStepExec m layer ctx U B W)
      (SymAnd.collapseStep C L.lift (B + 1) B) := by
  let p := layer.getD 2
  let M := p ^ (B + 1)
  have hM : 0 < M := pow_pos hp.pos _
  let D := C.fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))
  let F := (List.range (totalSlots n g m ℓ)).sublists'.filter fun s => decide (s.length ≤ D)
  have hD_min : min ((W.map fun e => e.1.length).foldl max 0 *
      ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) U = D :=
    fanIn_eq_of_wListRep hW ▸ Nat.min_eq_left hD_U
  have hcand : sublistsLenLeCapped (List.range (totalSlots n g m ℓ)) D U = F :=
    sublistsLenLeCapped_eq ((length_sublists_range_filter_le _ D).trans
      (by rwa [← card_seed_slot_eq n g m ℓ]))
  have hF_mem (S : List ℕ) (hS : S ∈ F) :
      S.Nodup ∧ S.length ≤ D ∧ ∀ a ∈ S, a < totalSlots n g m ℓ := by
    obtain ⟨hsub, hsl⟩ := List.mem_filter.1 hS
    have hsub' := List.mem_sublists'.1 hsub
    exact ⟨hsub'.nodup List.nodup_range, of_decide_eq_true hsl,
      fun a ha => List.mem_range.1 (hsub'.subset ha)⟩
  refine ⟨?_, fun e he => ?_⟩
  · simp only [collapseStepExec, hctx.hnSeed, hctx.hnSlot, hD_min, hcand, SymAnd.collapseStep,
      SymAnd.ofLowDegree, SymAnd.mobiusGates, layerOfOpt_p]
    have hbind_filt : decodeWList n g m ℓ
        ((F.map fun S => (S, mobiusCoeffMod m layer ctx (B + 1) M U W S)).filter
          fun e => decide (0 < e.2)) =
        ((F : Multiset (List ℕ)).bind fun S =>
          Multiset.replicate (mobiusCoeffMod m layer ctx (B + 1) M U W S)
            (decodeIdxSet n g m ℓ S)) := by
      simp only [decodeWList, ← Multiset.filter_coe, ← Multiset.map_coe, Multiset.bind_filter,
        Multiset.bind_map]
      refine Multiset.bind_congr fun S _ => ?_
      split_ifs with h
      · rfl
      · rw [Nat.eq_zero_of_not_pos h, Multiset.replicate_zero]
    rw [hbind_filt, ← Finset.powerset_univ, ← decodeFinEquiv_range_eq_univ (slotEquiv n g m ℓ),
      ← map_decodeFinEquiv_sublists_filter (slotEquiv n g m ℓ) List.nodup_range
        (fun _ => List.mem_range.1), Multiset.bind_map]
    refine Multiset.bind_congr fun S hS => ?_
    obtain ⟨hSnd, hSl, hSlt⟩ := hF_mem S hS
    rw [mobiusCoeffMod_eq hm hM P hctx layer W C hW hSnd hSlt
      ((Nat.pow_le_pow_right (by decide) hSl).trans hPow_U)]
  · simp only [collapseStepExec, hctx.hnSeed, hctx.hnSlot, hD_min, hcand,
      List.mem_filter, List.mem_map, decide_eq_true_eq] at he
    obtain ⟨⟨S, hS, rfl⟩, hpos⟩ := he
    obtain ⟨hnd, _, hlt⟩ := hF_mem S hS
    exact ⟨hnd, hlt, hpos⟩

private noncomputable def layersOfSpec {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) (Ls : List (Option ℕ)) : List (SLayer (Seed ℓ) (Slot n g m)) :=
  Ls.map (layerOfOpt P m ℓ)

private theorem layersOfSpec_layerSpec {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ d : ℕ) : layersOfSpec P m ℓ (layerSpec d m) = towerS P m ℓ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [layersOfSpec] at ih ⊢
    simp only [layerSpec, towerS, macroS, List.map_append, List.map_cons, List.map_map,
      Function.comp_def, layerOfOpt, ih]

private theorem tower_step_bounds {B p fanIn r : ℕ} (hp : 1 < p) (hpB : p ≤ B) (hf : fanIn ≤ B) :
    let D := fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))
    let B₁ := 5 * B ^ 5
    B ≤ B₁ ∧ D ≤ B₁ ∧ (2 * B₁) ^ 5 ^ r ≤ (2 * B) ^ 5 ^ (r + 1) ∧
    B * (B + 1) + B * D ≤ B₁ := by
  have hB1 : 1 ≤ B := le_trans hp.le hpB
  have hD : fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B)) ≤ 3 * B ^ 4 :=
    (Nat.mul_le_mul hf (Nat.mul_le_mul (by omega : 2 * (B + 1) - 1 ≤ 3 * B)
      (Nat.mul_le_mul_right B (by omega : p - 1 ≤ B)))).trans_eq <| by
      rw [show B ^ 4 = B * (B * (B * B)) by
        rw [pow_succ, pow_succ, pow_succ, pow_one, Nat.mul_assoc, Nat.mul_assoc]]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm B 3]
  have hpow5 (e : ℕ) (he : e ≤ 5) : B ^ e ≤ B ^ 5 := Nat.pow_le_pow_right hB1 he
  refine ⟨(Nat.le_self_pow (by decide) B).trans (Nat.le_mul_of_pos_left _ (by decide)),
    hD.trans ((Nat.mul_le_mul_right _ (by decide)).trans
      (Nat.mul_le_mul_left 5 (hpow5 4 (by decide)))), ?_, ?_⟩
  · rw [pow_succ' 5 r, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.mul_assoc 2 5 _).symm.le.trans
      ((Nat.mul_le_mul_right _ (by decide : 10 ≤ 32)).trans_eq (Nat.mul_pow 2 B 5).symm)) _
  · have h3 : B * (fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))) ≤ 3 * B ^ 5 :=
      (Nat.mul_le_mul_left B hD).trans_eq (by rw [Nat.mul_left_comm B 3, ← pow_succ'])
    have h1 := hpow5 1 (by decide)
    have h2 := hpow5 2 (by decide)
    have hsum : B * (B + 1) = B ^ 2 + B ^ 1 := by rw [Nat.mul_add, sq, pow_one, Nat.mul_one]
    change B * (B + 1) + B * (fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))) ≤ 5 * B ^ 5
    omega

private theorem collapseRunExec_spec {n g m ℓ B_init B U : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (Ls : List (Option ℕ))
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hB_ge : B_init ≤ B)
    (hLs_ok : ∀ layer ∈ Ls, (layer.getD 2).Prime ∧ layer.getD 2 ≤ B_init)
    (hLs_deg : ∀ L ∈ (layersOfSpec P m ℓ Ls).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot n g m) B)
    (hT : Fintype.card (Seed ℓ × Slot n g m) + 1 ≤ 2 ^ B_init)
    (hf : C.fanIn ≤ B) (hs : C.size ≤ 2 ^ B)
    (hU : 2 ^ ((B_init + 2) * (2 * B) ^ 5 ^ Ls.length) ≤ U) :
    let Ls' := (layersOfSpec P m ℓ Ls).map SLayer.lift
    let res := collapseRunExec m ctx U Ls B W
    WListRep n g m ℓ res.1 (SymAnd.collapseRun C Ls' B) ∧
    (∀ (C' : SymAnd (Seed ℓ × Slot n g m)) z,
      (SymAnd.collapseRun C' Ls' B).out z = C'.out (SymOutParam.nestedMod res.2 z)) ∧
    res.2.length = Ls.length ∧
    (∀ M ∈ res.2, M ≤ 2 ^ ((B_init + 2) * (2 * B) ^ 5 ^ Ls.length)) ∧
    (∀ e ∈ res.1, e.2 ≤ U) := by
  induction Ls generalizing W C B with
  | nil =>
    refine ⟨hW, fun _ _ => rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun e he => ?_⟩
    have hcard_le : e.2 ≤ C.size := by
      rw [SymAnd.size, ← hW.1, decodeWList, Multiset.card_bind]
      simp only [Function.comp_def, Multiset.card_replicate]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ (Multiset.mem_coe.2 he))
    exact hcard_le.trans (hs.trans ((Nat.pow_le_pow_right (by decide) <| by
      simp only [List.length_nil, pow_zero, pow_one]
      exact (by omega : B ≤ 2 * B).trans (Nat.le_mul_of_pos_left _ (by omega))).trans hU))
  | cons layer rest ih =>
    let p := layer.getD 2
    let D := C.fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))
    let B₁ := 5 * B ^ 5
    let E := (B_init + 2) * (2 * B) ^ 5 ^ (layer :: rest).length
    obtain ⟨hp, hpBi⟩ := hLs_ok layer List.mem_cons_self
    have hp1 := hp.one_lt
    obtain ⟨hB_le_B1, hD_le_B1, h5pow, hlog⟩ :=
      tower_step_bounds (r := rest.length) hp1 (hpBi.trans hB_ge) hf
    have h2E (a x : ℕ) (ha : a ≤ 2 ^ B_init) (hx : x ≤ (2 * B) ^ 5 ^ (layer :: rest).length) :
        a ^ x ≤ 2 ^ E :=
      ((Nat.pow_le_pow_left ha x).trans_eq (pow_mul 2 B_init x).symm).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hx))
    have hB1_le_pow : B₁ ≤ (2 * B) ^ 5 ^ (layer :: rest).length :=
      (by omega : B₁ ≤ 2 * B₁).trans
        ((Nat.le_self_pow (pow_ne_zero _ (by decide)) (2 * B₁)).trans h5pow)
    have hExp_step : (B_init + 2) * (2 * B₁) ^ 5 ^ rest.length ≤ E := Nat.mul_le_mul_left _ h5pow
    have h2Bi : 2 ≤ 2 ^ B_init := Nat.le_self_pow (by omega) 2
    have hPow_U : 2 ^ D ≤ U := (h2E 2 D h2Bi (hD_le_B1.trans hB1_le_pow)).trans hU
    have hStep := collapseStepExec_rep hm P hctx layer hp W C hW
      (Nat.lt_two_pow_self.le.trans hPow_U)
      ((h2E _ D hT (hD_le_B1.trans hB1_le_pow)).trans hU) hPow_U
    let L₀ := layerOfOpt P m ℓ layer
    have hf1 : (SymAnd.collapseStep C L₀.lift (B + 1) B).fanIn ≤ B₁ :=
      (layerOfOpt_p P m ℓ layer ▸ SymAnd.fanIn_collapseStep_le C L₀.lift (B + 1) B).trans hD_le_B1
    have hs1 : (SymAnd.collapseStep C L₀.lift (B + 1) B).size ≤ 2 ^ B₁ := by
      have h1 := SymAnd.size_collapseStep_le C L₀.lift (layerOfOpt_p P m ℓ layer ▸ hp.pos) (B + 1) B
      rw [layerOfOpt_p] at h1
      exact ((h1.trans (Nat.mul_le_mul
          (Nat.pow_le_pow_left ((hpBi.trans hB_ge).trans Nat.lt_two_pow_self.le) _)
          (Nat.pow_le_pow_left (hT.trans (Nat.pow_le_pow_right (by decide) hB_ge)) _))).trans_eq
        (by rw [← pow_mul, ← pow_mul, ← pow_add])).trans (Nat.pow_le_pow_right (by decide) hlog)
    obtain ⟨hRep, hOut, hLen, hMods, hE⟩ := ih (collapseStepExec m layer ctx U B W)
      (SymAnd.collapseStep C L₀.lift (B + 1) B) hStep (hB_ge.trans hB_le_B1)
      (fun l hl => hLs_ok l (List.mem_cons_of_mem layer hl))
      (fun L' hL' => let ⟨hL'p, hL'le, hL'q⟩ := hLs_deg L' (List.mem_cons_of_mem _ hL')
        ⟨hL'p, hL'le.trans hB_le_B1, fun t => lowDegree_mono hB_le_B1 (hL'q t)⟩)
      hf1 hs1 ((Nat.pow_le_pow_right (by decide) hExp_step).trans hU)
    have hM_le : p ^ (B + 1) ≤ 2 ^ E := h2E p (B + 1) (hpBi.trans Nat.lt_two_pow_self.le)
      ((show B + 1 ≤ 2 * B by omega).trans
        (Nat.le_self_pow (pow_ne_zero _ (by decide)) (2 * B)))
    have hminB1 : min (5 * B ^ 5) U = B₁ :=
      Nat.min_eq_left ((Nat.lt_two_pow_self.le.trans (h2E 2 B₁ h2Bi hB1_le_pow)).trans hU)
    dsimp only
    rw [show layersOfSpec P m ℓ (layer :: rest) = L₀ :: layersOfSpec P m ℓ rest from rfl,
      List.map_cons, SymAnd.collapseRun]
    simp only [collapseRunExec, hminB1]
    refine ⟨hRep, fun C' z => by
        simp [L₀, B₁, SymAnd.collapseRun, hOut _ z, SymAnd.collapseStep, SymAnd.ofLowDegree],
      by simp [B₁, hLen], fun M' hM' => (List.mem_cons.1 hM').elim (· ▸ hM_le)
        fun h => (hMods M' h).trans (Nat.pow_le_pow_right (by decide) hExp_step), hE⟩

private theorem restrictAndExpand_spec {n g m ℓ U : ℕ} {ctx : CompileCtx}
    (hn : ctx.n = n) (hnSlot : ctx.nSlot = slotCount n g m)
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hU : ∀ e ∈ W, e.2 ≤ U) :
    let inst := restrictAndExpand ctx U W
    (∀ g' ∈ inst.gates, g'.length = n) ∧
    (inst.gates.map (gateSet n) : Multiset (Finset (Fin n))) =
      (C.restrict slotInput).gates := by
  refine ⟨fun g' hg' => ?_, ?_⟩
  · simp only [restrictAndExpand, List.mem_flatMap, List.mem_filter, List.mem_replicate] at hg'
    obtain ⟨_, _, _, rfl⟩ := hg'
    simp only [List.length_map, List.length_range, hn]
  · dsimp only [restrictAndExpand]
    rw [hn, hnSlot, SymAnd.restrict, ← hW.1, decodeWList]
    have hSlot_mod (t : Seed ℓ × Slot n g m) :
        (slotToNat t % slotCount n g m < n ↔ (slotInput t).isSome) ∧
        ∀ i : Fin n, (slotToNat t % slotCount n g m = i.val ↔ slotInput t = some i) := by
      rcases t with ⟨r, (i | k) | ⟨k, p, i⟩⟩
      · rw [slotToNat_mod]
        simp [slotOffset, slotInput, i.isLt, Fin.ext_iff]
      · simp only [slotToNat_mod, slotOffset, slotInput, Option.isSome_none, Bool.false_eq_true,
          reduceCtorEq, iff_false]
        exact ⟨Nat.not_lt.2 (Nat.le_add_right _ _),
          fun j => Nat.ne_of_gt (j.isLt.trans_le (Nat.le_add_right _ _))⟩
      · simp only [slotToNat_mod, slotOffset, slotInput, Option.isSome_none, Bool.false_eq_true,
          reduceCtorEq, iff_false]
        have hle (x : ℕ) := (Nat.le_add_right n g).trans (Nat.le_add_right _ x)
        exact ⟨Nat.not_lt.2 (hle _), fun j => Nat.ne_of_gt (j.isLt.trans_le (hle _))⟩
    have hEntry_eq (e : WGate) (he : e ∈ W) :
        (e.1.all fun a => decide (a % slotCount n g m < n)) = true ↔
          ∀ t ∈ decodeIdxSet n g m ℓ e.1, (slotInput t).isSome := by
      obtain ⟨_, hlt, _⟩ := hW.2 e he
      simp only [List.all_eq_true, decide_eq_true_eq, mem_decodeIdxSet]
      exact ⟨fun h t ht => (hSlot_mod t).1.1 (h (slotToNat t) ht), fun h a ha =>
        slotToNat_slotEquiv_symm (hlt a ha) ▸
          (hSlot_mod _).1.2 (h _ ((slotToNat_slotEquiv_symm (hlt a ha)).symm ▸ ha))⟩
    have hGateSet_eq (e : WGate) (he : e ∈ W) :
        gateSet n ((List.range n).map fun i => e.1.any fun a => decide (a % slotCount n g m = i)) =
          (decodeIdxSet n g m ℓ e.1).biUnion fun t => (slotInput t).toFinset := by
      obtain ⟨_, hlt, _⟩ := hW.2 e he
      ext i
      simp only [gateSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Option.mem_toFinset, mem_decodeIdxSet]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
        List.any_eq_true]
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨a, ha, hmod⟩ =>
          ⟨_, (slotToNat_slotEquiv_symm (hlt a ha)).symm ▸ ha,
            ((hSlot_mod _).2 i).1 ((slotToNat_slotEquiv_symm (hlt a ha)).symm ▸ hmod)⟩,
        fun ⟨t, ht, hopt⟩ => ⟨slotToNat t, ht, ((hSlot_mod t).2 i).2 hopt⟩⟩
    rw [← Multiset.map_coe, ← Multiset.coe_bind,
      show ((W.filter fun e => e.1.all fun a =>
          decide (a % slotCount n g m < n)) : Multiset WGate) =
        (W : Multiset WGate).filter fun e =>
          (e.1.all fun a => decide (a % slotCount n g m < n)) = true by
        rw [Multiset.filter_coe]
        simp only [Bool.decide_eq_true],
      Multiset.map_bind, Multiset.bind_filter, Multiset.filter_bind, Multiset.map_bind]
    refine Multiset.bind_congr fun e he => ?_
    have he' : e ∈ W := Multiset.mem_coe.1 he
    by_cases hkeep : ∀ t ∈ decodeIdxSet n g m ℓ e.1, (slotInput t).isSome = true
    · rw [ite_eq_left ((hEntry_eq e he').2 hkeep), Multiset.coe_replicate, Multiset.map_replicate,
        Multiset.filter_eq_self.2 (fun _ hs => Multiset.eq_of_mem_replicate hs ▸ hkeep),
        Multiset.map_replicate, Nat.min_eq_left (hU e he'), hGateSet_eq e he']
    · rw [ite_eq_right (fun h => hkeep ((hEntry_eq e he').1 h)),
        Multiset.filter_eq_nil.2 (fun _ hs => Multiset.eq_of_mem_replicate hs ▸ hkeep),
        Multiset.map_zero]

/-! ### 4. Unified circuit compiler (`compileCircuit`) and specification -/

/-- Unified budget-capped compiler mapping raw circuit components `(n, gatesRaw, outsRaw)` and
parameters `(ℓ, U)` to `(inst : SymAndInstance, mods : List ℕ)`. -/
def compileCircuit (d m n : ℕ) (gatesRaw : List (Unbounded.ExtOp × List ℕ))
    (outsRaw : List ℕ) (ℓ U : ℕ) : SymAndInstance × List ℕ :=
  let ctx := buildCtxWithLog m n gatesRaw ℓ U
  let outsU := outsRaw.map fun o => min o (ctx.n + ctx.g)
  let B₀ := min (baseBound m ℓ) U
  let W₀ := initW0 ctx.nSeed ctx.nSlot outsU
  let res := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
  (restrictAndExpand ctx U res.1, res.2)

/-- `compileCircuit` preserves the circuit input arity `n`. -/
@[simp]
theorem compileCircuit_n (d m n : ℕ) (gatesRaw : List (Unbounded.ExtOp × List ℕ))
    (outsRaw : List ℕ) (ℓ U : ℕ) :
    (compileCircuit d m n gatesRaw outsRaw ℓ U).1.n = n := by
  rfl

/-- `compileCircuit d m` runs in polynomial time in unary `n`, raw gates/outputs, and unary
parameters `ℓ` and `U`. -/
@[fun_prop]
theorem computableInPolyTime_compileCircuit (d m : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {fn fℓ fU : α → ℕ} {fgates : α → List (Unbounded.ExtOp × List ℕ)} {fouts : α → List ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hgates : ComputableInPolyTime fgates encIn (encList (Circuit.encGate Unbounded.encExtOp)))
    (houts : ComputableInPolyTime fouts encIn (encList encNat))
    (hℓ : ComputableInPolyTime fℓ encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime
      (fun a => compileCircuit d m (fn a) (fgates a) (fouts a) (fℓ a) (fU a))
      encIn (encProd encSymAndInstance (encList encNat)) := by
  open ComputableInPolyTime in
  have hctx := computableInPolyTime_buildCtxWithLog m hn hgates hℓ hU
  have hctx1 := hctx.comp (fst encIn encNat)
  have houtsU : ComputableInPolyTime
      (fun a => (fouts a).map fun o => min o ((buildCtxWithLog m (fn a) (fgates a) (fℓ a)
        (fU a)).n + (buildCtxWithLog m (fn a) (fgates a) (fℓ a) (fU a)).g))
      encIn (encList encUnary) :=
    mapWithInput houts (binary_min_unary_left' (snd _ _)
      (unary_add' (encCompileCtx_n_polyTime hctx1) (encCompileCtx_g_polyTime hctx1)))
  have hres := computableInPolyTime_collapseRunExec m (layerSpec d m) hctx hU
    (unary_min' (unary_mul' (.const 3)
      (unary_add' (unary_add' (.const ((m + 1) ^ 2)) hℓ) (.const 1))) hU)
    (computableInPolyTime_initW0 (encCompileCtx_nSeed_polyTime hctx)
      (encCompileCtx_nSlot_polyTime hctx) houtsU)
  exact (computableInPolyTime_restrictAndExpand hctx hU hres.fst').prod hres.snd'

private theorem baseBound_bounds (m ℓ : ℕ) :
    3 * (m + 1) ^ 2 + 3 * ℓ + 3 ≤ baseBound m ℓ := by
  rw [baseBound_eq]
  omega

/-- Degree and slot-cardinality bounds for the lifted Beigel–Tarui tower `towerS`. -/
theorem towerS_lift_bounds_core {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (d : ℕ) {m ℓ : ℕ} (hm : 0 < m) (hN : n + g < 2 ^ ℓ) :
    (∀ L ∈ (towerS P m ℓ d).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ baseBound m ℓ ∧
        ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot n g m) (baseBound m ℓ)) ∧
    Fintype.card (Seed ℓ × Slot n g m) + 1 ≤ 2 ^ baseBound m ℓ := by
  have hbb := baseBound_bounds m ℓ
  refine ⟨fun L hL => ?_, (card_seed_slot_lt (m := m) hN).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
  obtain ⟨hp, hpB, hq⟩ := layer_ok P hm (mem_macroS_of_mem_towerS P hL₀)
  have hm1 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  exact ⟨hp, hpB.trans (by omega),
    SLayer.lift_mem_lowDegree L₀ fun r s => lowDegree_mono (by omega) (hq r s)⟩

/-- Unified specification for `compileCircuit`: whenever `n + C.size < 2 ^ ℓ`,
`(topMulti ℓ C.outputs).size ≤ 2 ^ baseBound m ℓ`, and `2 ^ budgetExpOf d m ℓ ≤ U`,
`compileCircuit` matches the restricted collapsed tower with explicit shape, size, fan-in, and
modulus bounds. -/
theorem compileCircuit_spec (d : ℕ) {m n k ℓ U : ℕ} (hm : 0 < m)
    (C : Circuit Unbounded.extSignature n k)
    (hN : n + C.size < 2 ^ ℓ)
    (hs : (topMulti (m := m) ℓ C.outputs).size ≤ 2 ^ baseBound m ℓ)
    (hU : 2 ^ budgetExpOf d m ℓ ≤ U) :
    let B₀ := baseBound m ℓ
    let res := compileCircuit d m n C.code.1 C.code.2 ℓ U
    res.1.n = n ∧
    (∀ g' ∈ res.1.gates, g'.length = n) ∧
    (res.1.gates.map (gateSet n) : Multiset (Finset (Fin n))) =
      ((SymAnd.collapseRun (topMulti (m := m) ℓ C.outputs)
        ((towerS C.program m ℓ d).map SLayer.lift) B₀).restrict slotInput).gates ∧
    res.1.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    (∀ g' ∈ res.1.gates, #(gateSet n g') ≤ (2 * B₀) ^ 5 ^ (d * (m + 2))) ∧
    (∀ C' z, (SymAnd.collapseRun C' ((towerS C.program m ℓ d).map SLayer.lift) B₀).out z =
      C'.out (SymOutParam.nestedMod res.2 z)) ∧
    res.2.length ≤ d * (m + 2) ∧
    ∀ M' ∈ res.2, M' ≤ 2 ^ budgetExpOf d m ℓ := by
  intro B₀ res
  have hbb : 3 * (m + 1) ^ 2 + 3 * ℓ + 3 ≤ B₀ := baseBound_bounds m ℓ
  have h2w_U : 2 ^ (2 * ℓ + 2) ≤ U := (Nat.pow_le_pow_right (by decide)
    ((by omega : 2 * ℓ + 2 ≤ B₀ + 2).trans (baseBound_add_two_le_budgetExpOf d m ℓ))).trans hU
  set ctx := buildCtxWithLog m n C.code.1 ℓ U
  have hctx : CtxValid C.program m ℓ ctx := ctxValid_buildCtxWithLog C h2w_U
  obtain ⟨hLs_tower, hT⟩ := towerS_lift_bounds_core C.program d hm hN
  have hf : (topMulti (m := m) ℓ C.outputs).fanIn ≤ B₀ :=
    (fanIn_topMulti_le _ _).trans (by omega)
  have hLs_len := length_layerSpec_le d m
  have hPow_len : (2 * B₀) ^ 5 ^ (layerSpec d m).length ≤ (2 * B₀) ^ 5 ^ (d * (m + 2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hLs_len)
  have hU_ge : 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (layerSpec d m).length) ≤ U :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hPow_len)).trans hU
  have hB₀_U : B₀ ≤ U :=
    ((Nat.le_add_right B₀ 2).trans (baseBound_add_two_le_budgetExpOf d m ℓ)).trans
      (Nat.lt_two_pow_self.le.trans hU)
  set W₀ := initW0 ctx.nSeed ctx.nSlot (C.code.2.map fun o => min o (ctx.n + ctx.g))
  have hW₀ : WListRep n C.size m ℓ W₀ (topMulti (m := m) ℓ C.outputs) := by
    rw [show W₀ = initW0 (2 ^ (2 * ℓ + 2)) (slotCount n C.size m)
      (List.ofFn fun j => (C.outputs j).toNat) by
        rw [← hctx.hnSeed, ← hctx.hnSlot]
        simpa only [W₀, Circuit.code, hctx.hn, hctx.hg] using
          congrArg (initW0 ctx.nSeed ctx.nSlot) (map_min_ofFn_toNat C.outputs)]
    exact wListRep_initW0 C.outputs
  have hLs_ok : ∀ layer ∈ layerSpec d m, (layer.getD 2).Prime ∧ layer.getD 2 ≤ B₀ := fun l hl => by
    have hl' : layerOfOpt C.program m ℓ l ∈ towerS C.program m ℓ d := by
      rw [← layersOfSpec_layerSpec C.program m ℓ d]
      exact List.mem_map_of_mem hl
    obtain ⟨hp, hpB, _⟩ := hLs_tower _ (List.mem_map_of_mem hl')
    rw [layerOfOpt_p] at hp hpB
    exact ⟨hp, hpB⟩
  obtain ⟨hRep, hOut, hLen, hMods, hE⟩ := collapseRunExec_spec hm C.program hctx (layerSpec d m)
    W₀ (topMulti (m := m) ℓ C.outputs) hW₀ le_rfl hLs_ok
    (by rwa [layersOfSpec_layerSpec]) hT hf hs hU_ge
  rw [layersOfSpec_layerSpec] at hRep hOut
  obtain ⟨hinst_len, hinst_gates⟩ := restrictAndExpand_spec hctx.hn hctx.hnSlot _ _ hRep hE
  have hPow_t : (2 * B₀) ^ 5 ^ ((towerS C.program m ℓ d).map SLayer.lift).length ≤
      (2 * B₀) ^ 5 ^ (d * (m + 2)) := by
    simpa only [List.length_map, length_towerS, ← length_layerSpec] using hPow_len
  dsimp only [res, compileCircuit]
  rw [Nat.min_eq_left hB₀_U]
  refine ⟨hctx.hn, hinst_len, hinst_gates, ?_, fun g' hg' => ?_, hOut, hLen.le.trans hLs_len,
    fun M' hM' => (hMods M' hM').trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ hPow_len))⟩
  · have h1 := congrArg Multiset.card hinst_gates
    simp only [Multiset.coe_card, List.length_map] at h1
    exact h1.le.trans ((SymAnd.size_restrict_le _ _).trans
      ((SymAnd.size_collapseRun_le _ _ hLs_tower hT hf hs).trans
        (Nat.pow_le_pow_right (by decide) hPow_t)))
  · have hmem : gateSet n g' ∈ (((topMulti ℓ C.outputs).collapseRun
        ((towerS C.program m ℓ d).map SLayer.lift) B₀).restrict slotInput).gates := by
      rw [← hinst_gates]
      exact Multiset.mem_coe.2 (List.mem_map_of_mem hg')
    exact (SymAnd.card_le_fanIn hmem).trans
      ((SymAnd.fanIn_restrict_le _ _).trans
        ((SymAnd.fanIn_collapseRun_le _ _ hLs_tower hT hf hs).trans hPow_t))

end Cslib.Circuits.Boolean.SymAnd.ACC0Compile
