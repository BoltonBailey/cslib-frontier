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
  (Layout.computableInPolyTime_G spec.k spec.S spec.D.pairs.length).comp (by polytime)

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
  ComputableInPolyTime.listGetD_binary ComputableInPolyTime.binary_div'
  ComputableInPolyTime.binary_mod'
attribute [local irreducible] cond08

private theorem poly_wireIsConst {τ r mode param w : γ → ℕ}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hm : ComputableInPolyTime mode encIn encNat) (hp : ComputableInPolyTime param encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => wireIsConst (τ a) (r a) (mode a) (param a) (w a))
      encIn encBool := by
  simp only [wireIsConst, beq_eq_decide]
  polytime

private theorem poly_wireConstVal {τ r mode param high constLow w : γ → ℕ}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hm : ComputableInPolyTime mode encIn encNat) (hp : ComputableInPolyTime param encIn encNat)
    (hh : ComputableInPolyTime high encIn encNat) (hc : ComputableInPolyTime constLow encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun a => wireConstVal (τ a) (r a) (mode a) (param a) (high a) (constLow a) (w a))
      encIn encBool := by
  simp only [wireConstVal, beq_eq_decide]
  polytime

private theorem poly_wireFlip {τ r mode param w : γ → ℕ}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hm : ComputableInPolyTime mode encIn encNat) (hp : ComputableInPolyTime param encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => wireFlip (τ a) (r a) (mode a) (param a) (w a))
      encIn encBool := by
  simp only [wireFlip, beq_eq_decide]
  polytime

private theorem poly_wireVar {τ r copyIdx cutLen w : γ → ℕ}
    (hτ : ComputableInPolyTime τ encIn encNat) (hr : ComputableInPolyTime r encIn encNat)
    (hcopy : ComputableInPolyTime copyIdx encIn encNat)
    (hcut : ComputableInPolyTime cutLen encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => wireVar (τ a) (r a) (copyIdx a) (cutLen a) (w a))
      encIn encNat := by
  polytime [wireVar]

attribute [local fun_prop] poly_wireIsConst poly_wireConstVal poly_wireFlip poly_wireVar
attribute [local irreducible] wireIsConst wireConstVal wireFlip wireVar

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
  unfold substLitCopy substClauseBy
  simp only [beq_eq_decide]
  polytime

attribute [local fun_prop] poly_substLitCopy
attribute [local irreducible] substLitCopy pay0Field switchUnits switchMidMode switchMidParam
  switchMidHigh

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
  polytime [clauseBranchCNF, clauseBranchBody, clauseLitMode]

private theorem poly_switchUnits {τ ℓ b : γ → ℕ} {bBit : γ → Bool}
    (hτ : ComputableInPolyTime τ encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hbBit : ComputableInPolyTime bBit encIn encBool) :
    ComputableInPolyTime (fun a => switchUnits (τ a) (ℓ a) (b a) (bBit a)) encIn encCNF := by
  polytime [switchUnits]

private theorem poly_switchMidMode {τ ℓ b s : γ → ℕ}
    (hτ : ComputableInPolyTime τ encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => switchMidMode (τ a) (ℓ a) (b a) (s a)) encIn encNat := by
  polytime [switchMidMode]

private theorem poly_switchMidParam (spec : PackedSpec) {x : γ → List Bool} {ℓ s : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => switchMidParam (spec.layout (x a)) (ℓ a) (s a))
      encIn encNat := by
  polytime [switchMidParam]

private theorem poly_pay0Field (spec : PackedSpec) {x : γ → List Bool} {j b : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hj : ComputableInPolyTime j encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun a => pay0Field (spec.layout (x a)) (j a) (b a)) encIn encUnary := by
  polytime [pay0Field, Layout.offPos, Layout.offTape, Layout.C]

attribute [local fun_prop] poly_switchUnits poly_switchMidMode poly_switchMidParam poly_pay0Field

private theorem poly_switchMidHigh (spec : PackedSpec) {x : γ → List Bool} {j ℓ b s : γ → ℕ}
    {bBit : γ → Bool} (hx : ComputableInPolyTime x encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hbBit : ComputableInPolyTime bBit encIn encBool) :
    ComputableInPolyTime
      (fun a => switchMidHigh (spec.layout (x a)) (j a) (ℓ a) (b a) (s a) (bBit a))
      encIn encNat := by
  polytime [switchMidHigh]

attribute [local fun_prop] poly_switchMidHigh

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

private theorem poly_fixedInstPairs (spec : PackedSpec) {x : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => fixedInstPairs (spec.layout (x a)) (x a).length)
      encIn (encList (encProd encNat encNat)) := by
  polytime [fixedInstPairs]

private theorem poly_shiftedInstPairs (spec : PackedSpec) {x : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => shiftedInstPairs (spec.layout (x a)))
      encIn (encList (encProd encNat encNat)) := by
  polytime [shiftedInstPairs]

attribute [local fun_prop] poly_clauseBranchCNF poly_switchBranchCNF poly_blockClauseIdxAt
  poly_carryUnits poly_geUnits poly_fixedInstPairs poly_shiftedInstPairs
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
  polytime [allBranchCNFsFromTemplates, fixedBranchCNFs, shiftedBranchCNFs,
    inSymGeBranchCNFs, switchBranchCNFs]

end PolyHelpers

end Cslib.Complexity.BoundedTreewidthCircuitLB.BranchCompileInternal
