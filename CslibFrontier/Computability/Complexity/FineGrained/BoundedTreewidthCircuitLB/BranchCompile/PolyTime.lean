/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificate for template-level branching CNF compilation

Internal module for
`CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile`.
Certifies `ComputableInPolyTime` for `allBranchCNFsFromTemplates` over `(x, cnfF, cnfT, cutLen)`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity.CookLevin.Quasilinear
open Layout

attribute [local irreducible] packedClauseAt encUnary encNat encBool Layout.τ Layout.N Layout.W
  Layout.C Layout.RB Layout.P Layout.L Layout.AUX Layout.MAXI Layout.A Layout.expo
attribute [local fun_prop] ComputableInPolyTime.binary_testBit_binary Layout.poly_τ Layout.poly_W
  Layout.poly_RB Layout.poly_P Layout.poly_L Layout.poly_N Layout.poly_MAXI Layout.poly_AUX
  Layout.poly_A Layout.poly_expo

private structure SubstPar where
  τ : ℕ
  r : ℕ
  copyIdx : ℕ
  cutLen : ℕ
  mode : ℕ
  param : ℕ
  high : ℕ
  constLow : ℕ
  cnfF : CNF ℕ
  cnfT : CNF ℕ
  sign : Bool

private enc_structure encSubstPar : SubstPar where
  τ : encNat, r : encNat, copyIdx : encNat, cutLen : encNat, mode : encNat, param : encNat,
  high : encNat, constLow : encNat, cnfF : encCNF, cnfT : encCNF, sign : encBool

private structure BranchCtx where
  x : List Bool
  cnfF : CNF ℕ
  cnfT : CNF ℕ
  cutLen : ℕ

private enc_structure encBranchCtx : BranchCtx where
  x : encBits, cnfF : encCNF, cnfT : encCNF, cutLen : encUnary

section PolyHelpers

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem poly_cond08 {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => cond08 (b a)) encIn encNat :=
  (hb.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 8)).of_enc_eq fun _ => rfl

private theorem poly_layout_k (spec : PackedSpec) {x : γ → List Bool} :
    ComputableInPolyTime (fun a => (spec.layout (x a)).k) encIn encUnary :=
  ComputableInPolyTime.const spec.k

private theorem poly_packedWidthR (spec : PackedSpec) {x : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => packedWidthR (spec.layout (x a)) spec.D.pairs.length)
      encIn encUnary :=
  (computableInPolyTime_packedWidthR spec).comp hx

private theorem poly_layout_G (spec : PackedSpec) {x : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => (spec.layout (x a)).G spec.D.pairs.length) encIn encUnary :=
  ((Layout.computableInPolyTime_G spec.k spec.S spec.D.pairs.length).comp
    (by polytime : ComputableInPolyTime (fun a => (x a).length + spec.κ) encIn encUnary)).of_enc_eq
    fun _ => rfl

private theorem poly_packedClauseAt_real (spec : PackedSpec) {x : γ → List Bool} {i : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => packedClauseAt (spec.layout (x a)) spec.D ((x a)[·]?) (i a))
      encIn (encClause encNat) :=
  (computableInPolyTime_packedClauseAt_both spec).1.comp (hx.prod hi)

private theorem poly_packedClauseAt_none (spec : PackedSpec) {x : γ → List Bool} {i : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a => packedClauseAt (spec.layout (x a)) spec.D (fun _ => none) (i a))
      encIn (encClause encNat) :=
  (computableInPolyTime_packedClauseAt_both spec).2.comp (hx.prod hi)

attribute [local fun_prop] poly_cond08 poly_layout_k
  computableInPolyTime_specLayout poly_packedWidthR poly_layout_G
  poly_packedClauseAt_real poly_packedClauseAt_none
  Cslib.Tactic.PolyTime.Internal.plain_unary_to_binary
attribute [local irreducible] cond08

private theorem poly_substLitCopy {τ r copyIdx cutLen mode param high constLow : γ → ℕ}
    {cnfF cnfT : γ → CNF ℕ} {sign : γ → Bool}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hcopy : ComputableInPolyTime copyIdx encIn encNat)
    (hcut : ComputableInPolyTime cutLen encIn encNat)
    (hF : ComputableInPolyTime cnfF encIn encCNF) (hT : ComputableInPolyTime cnfT encIn encCNF)
    (hm : ComputableInPolyTime mode encIn encNat) (hp : ComputableInPolyTime param encIn encNat)
    (hh : ComputableInPolyTime high encIn encNat) (hc : ComputableInPolyTime constLow encIn encNat)
    (hs : ComputableInPolyTime sign encIn encBool) :
    ComputableInPolyTime
      (fun a => substLitCopy (τ a) (r a) (copyIdx a) (cutLen a) (cnfF a) (cnfT a)
        (mode a) (param a) (high a) (constLow a) (sign a)) encIn encCNF := by
  have hbase : ComputableInPolyTime
      (fun p : SubstPar => substLitCopy p.τ p.r p.copyIdx p.cutLen p.cnfF p.cnfT
        p.mode p.param p.high p.constLow p.sign) encSubstPar encCNF := by
    let Q := SubstPar × (ℕ × Bool)
    let encQ := encProd encSubstPar (encProd encNat encBool)
    have hIsC : ComputableInPolyTime
        (fun q : Q => wireIsConst q.1.τ q.1.r q.1.mode q.1.param q.2.1) encQ encBool := by
      simp only [wireIsConst, beq_eq_decide]
      polytime
    have hsatLit : ComputableInPolyTime
        (fun q : Q =>
          let (p, v, s) := q
          wireIsConst p.τ p.r p.mode p.param v &&
            (wireConstVal p.τ p.r p.mode p.param p.high p.constLow v == s))
        encQ encBool := by
      refine ComputableInPolyTime.bool_and' hIsC (ComputableInPolyTime.beq ?_ (by polytime))
      clear hIsC
      simp only [wireConstVal, beq_eq_decide]
      polytime
    have hlitMap : ComputableInPolyTime
        (fun q : Q =>
          let (p, v, s) := q
          if wireIsConst p.τ p.r p.mode p.param v then []
          else [(wireVar p.τ p.r p.copyIdx p.cutLen v,
            s ^^ wireFlip p.τ p.r p.mode p.param v)])
        encQ (encList (encProd encNat encBool)) := by
      clear hsatLit
      refine hIsC.ite (ComputableInPolyTime.const [])
        ((ComputableInPolyTime.prod ?_ (ComputableInPolyTime.bool_xor.comp
          ((ComputableInPolyTime.snd' (ComputableInPolyTime.snd _ _)).prod ?_))).cons'
          (ComputableInPolyTime.const []))
      · clear hIsC
        polytime [wireVar]
      · clear hIsC
        simp only [beq_eq_decide]
        polytime
    have hclBody : ComputableInPolyTime
        (fun c : SubstPar × Clause ℕ =>
          let (p, cl) := c
          substClauseBy (wireIsConst p.τ p.r p.mode p.param)
            (wireConstVal p.τ p.r p.mode p.param p.high p.constLow)
            (wireFlip p.τ p.r p.mode p.param) (wireVar p.τ p.r p.copyIdx p.cutLen) cl)
        (encProd encSubstPar (encClause encNat)) encCNF :=
      ((ComputableInPolyTime.anyWith hsatLit (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.snd _ _)).ite (ComputableInPolyTime.const [])
        ((ComputableInPolyTime.flatMapWith hlitMap (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.snd _ _)).cons' (ComputableInPolyTime.const []))).of_enc_eq
        fun ⟨_, _⟩ => rfl
    have hsrc : ComputableInPolyTime (fun p : SubstPar => if p.sign then p.cnfF else p.cnfT)
        encSubstPar encCNF := by
      clear hsatLit hlitMap hclBody
      polytime
    exact (ComputableInPolyTime.flatMapWithInput hsrc hclBody).of_enc_eq fun _ => rfl
  exact hbase.comp (by polytime : ComputableInPolyTime
    (fun a => SubstPar.mk (τ a) (r a) (copyIdx a) (cutLen a) (mode a) (param a)
      (high a) (constLow a) (cnfF a) (cnfT a) (sign a)) encIn encSubstPar)

private theorem poly_clauseLitMode {shifted : γ → Bool} {high₀ low₀ : γ → ℕ}
    (hsh : ComputableInPolyTime shifted encIn encBool)
    (hh : ComputableInPolyTime high₀ encIn encNat) (hl : ComputableInPolyTime low₀ encIn encNat) :
    ComputableInPolyTime (fun a => clauseLitMode (shifted a) (high₀ a) (low₀ a)) encIn encNat := by
  polytime [clauseLitMode]

attribute [local fun_prop] poly_substLitCopy poly_clauseLitMode
  ComputableInPolyTime.listGetD_binary ComputableInPolyTime.binary_div'
  ComputableInPolyTime.binary_mod'
attribute [local irreducible] substLitCopy clauseLitMode pay0Field switchUnits switchMidMode
  switchMidParam switchMidHigh

private theorem poly_clauseBranchCNF {τ r N cutLen p : γ → ℕ} {cnfF cnfT units : γ → CNF ℕ}
    {shifted : γ → Bool} {cl : γ → Clause ℕ}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hN : ComputableInPolyTime N encIn encNat) (hcut : ComputableInPolyTime cutLen encIn encNat)
    (hF : ComputableInPolyTime cnfF encIn encCNF) (hT : ComputableInPolyTime cnfT encIn encCNF)
    (hu : ComputableInPolyTime units encIn encCNF)
    (hsh : ComputableInPolyTime shifted encIn encBool) (hp : ComputableInPolyTime p encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encClause encNat)) :
    ComputableInPolyTime
      (fun a => clauseBranchCNF (τ a) (r a) (N a) (cutLen a) (cnfF a) (cnfT a)
        (units a) (shifted a) (p a) (cl a)) encIn encCNF := by
  polytime [clauseBranchCNF, clauseBranchBody]

private theorem poly_switchBranchCNF (spec : PackedSpec) {x : γ → List Bool}
    {cutLen j ℓ b s : γ → ℕ} {cnfF cnfT : γ → CNF ℕ} {bBit : γ → Bool}
    (hx : ComputableInPolyTime x encIn encBits) (hcut : ComputableInPolyTime cutLen encIn encUnary)
    (hF : ComputableInPolyTime cnfF encIn encCNF) (hT : ComputableInPolyTime cnfT encIn encCNF)
    (hj : ComputableInPolyTime j encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hbBit : ComputableInPolyTime bBit encIn encBool) :
    ComputableInPolyTime
      (fun a => switchBranchCNF (spec.layout (x a))
        (packedWidthR (spec.layout (x a)) spec.D.pairs.length) (cutLen a) (cnfF a) (cnfT a)
        (j a) (ℓ a) (b a) (s a) (bBit a)) encIn encCNF := by
  have _ : ComputableInPolyTime
      (fun a => switchUnits (spec.layout (x a)).τ (ℓ a) (b a) (bBit a)) encIn encCNF := by
    polytime [switchUnits]
  have _ : ComputableInPolyTime
      (fun a => switchMidMode (spec.layout (x a)).τ (ℓ a) (b a) (s a)) encIn encNat := by
    polytime [switchMidMode]
  have _ : ComputableInPolyTime
      (fun a => switchMidParam (spec.layout (x a)) (ℓ a) (s a)) encIn encNat := by
    polytime [switchMidParam]
  have _ : ComputableInPolyTime (fun a => pay0Field (spec.layout (x a)) (j a) (b a))
      encIn encUnary := by polytime [pay0Field, Layout.offPos, Layout.offTape, Layout.C]
  have _ : ComputableInPolyTime
      (fun a => switchMidHigh (spec.layout (x a)) (j a) (ℓ a) (b a) (s a) (bBit a))
      encIn encNat := by polytime [switchMidHigh]
  polytime [switchBranchCNF, switchBody]

private theorem poly_blockClauseIdxAt (spec : PackedSpec) {x : γ → List Bool}
    {famIdx inst gIdx s : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hf : ComputableInPolyTime famIdx encIn encNat) (hi : ComputableInPolyTime inst encIn encNat)
    (hg : ComputableInPolyTime gIdx encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime
      (fun a => blockClauseIdxAt (spec.layout (x a)) spec.D.pairs.length
        (famIdx a) (inst a) (gIdx a) (s a)) encIn encNat := by
  dsimp only [blockClauseIdxAt, Layout.count]
  polytime

private theorem poly_carryUnits {p : γ → ℕ} (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => carryUnits (p a)) encIn encCNF := by
  polytime [carryUnits]

private theorem poly_geUnits {τ n d : γ → ℕ} (hτ : ComputableInPolyTime τ encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => geUnits (τ a) (n a) (d a)) encIn encCNF := by
  polytime [geUnits]

attribute [local fun_prop] poly_clauseBranchCNF poly_switchBranchCNF poly_blockClauseIdxAt
  poly_carryUnits poly_geUnits
attribute [local irreducible] clauseBranchCNF switchBranchCNF blockClauseIdxAt carryUnits geUnits
  fixedInstPairs shiftedInstPairs

/-- Polynomial-time certificate for `allBranchCNFsFromTemplates`. -/
theorem computableInPolyTime_allBranchCNFsFromTemplates (spec : PackedSpec)
    {x : γ → List Bool} {cnfF cnfT : γ → CNF ℕ} {cutLen : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (hF : ComputableInPolyTime cnfF encIn encCNF) (hT : ComputableInPolyTime cnfT encIn encCNF)
    (hcut : ComputableInPolyTime cutLen encIn encUnary) :
    ComputableInPolyTime
      (fun a => allBranchCNFsFromTemplates spec (x a) (cnfF a) (cnfT a) (cutLen a))
      encIn (encList encCNF) := by
  have hfixed : ComputableInPolyTime
      (fun a : BranchCtx => fixedBranchCNFs spec a.x a.cnfF a.cnfT a.cutLen)
      encBranchCtx (encList encCNF) := by
    have _ : ComputableInPolyTime (fun a : BranchCtx => fixedInstPairs (spec.layout a.x) a.x.length)
        encBranchCtx (encList (encProd encNat encNat)) := by polytime [fixedInstPairs]
    polytime [fixedBranchCNFs]
  have hshifted : ComputableInPolyTime
      (fun a : BranchCtx => shiftedBranchCNFs spec a.x a.cnfF a.cnfT a.cutLen)
      encBranchCtx (encList encCNF) := by
    clear hfixed
    have _ : ComputableInPolyTime (fun a : BranchCtx => shiftedInstPairs (spec.layout a.x))
        encBranchCtx (encList (encProd encNat encNat)) := by polytime [shiftedInstPairs]
    polytime [shiftedBranchCNFs]
  have hinSym : ComputableInPolyTime
      (fun a : BranchCtx => inSymGeBranchCNFs spec a.x a.cnfF a.cnfT a.cutLen)
      encBranchCtx (encList encCNF) := by
    clear hfixed hshifted
    polytime [inSymGeBranchCNFs]
  have hswitch : ComputableInPolyTime
      (fun a : BranchCtx => switchBranchCNFs spec a.x a.cnfF a.cnfT a.cutLen)
      encBranchCtx (encList encCNF) := by
    clear hfixed hshifted hinSym
    polytime [switchBranchCNFs]
  exact ((ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hfixed hshifted) hinSym)
    hswitch).of_enc_eq fun _ => rfl).comp
    (by polytime : ComputableInPolyTime
      (fun a => BranchCtx.mk (x a) (cnfF a) (cnfT a) (cutLen a)) encIn encBranchCtx)

end PolyHelpers

end Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal
