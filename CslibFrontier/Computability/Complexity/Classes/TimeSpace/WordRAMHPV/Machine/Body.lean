/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Base
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Oracle
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.TryC
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Internal
import CslibFrontier.Tactic.Space

/-!
# Top-level explicit-stack body (`hpvBody`) and `hpvBody_inSpace` for `WordRAMHPV.Machine`

Assembles the four frame-role handlers (`baseBody`, `tryC2Body`, `tryC1Body`, and `oracleDispatch`)
into the single-step explicit-stack body `hpvBody`, together with its unfolding equations
`hpvBody_oracle`, `hpvBody_eq`, and `ComputableInSpaceWithOutput` certificate `hpvBody_inSpace`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.WordRAM.HPV.Internal

/-- Single-step explicit-stack body implementing `evalHPV` and `oracleHPV` for `recWithRuns`. -/
noncomputable def hpvBody {B : Basis} {r : ℕ} (p : Program B r) :
    (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) →
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)
  | (((c, l), s), a) =>
    if c.1.kind = 0 then baseBody p c s
    else if c.1.kind = 1 then tryC2Body p c s
    else if c.1.kind = 2 then tryC1Body p c s
    else if c.1.kind = 3 then oracleBody c l s a.1
    else (.inr HPVRet.fail, s)

/-- `hpvBody p` is computable within `hpvBodyBudget` for any `LinearSpaceBasis B`. -/
theorem hpvBody_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput (hpvBody p)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := baseBody_inSpace hB p
  have _ := tryC2Body_inSpace hB p
  have _ := tryC1Body_inSpace hB p
  have _ := oracleBody_inSpace
  have hmain : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        if (bodyFrame q).kind = 0 then
          match q with | (((c, _), s), _) => baseBody p c s
        else if (bodyFrame q).kind = 1 then
          match q with | (((c, _), s), _) => tryC2Body p c s
        else if (bodyFrame q).kind = 2 then
          match q with | (((c, _), s), _) => tryC1Body p c s
        else if (bodyFrame q).kind = 3 then
          match q with | (((c, l), s), a) => oracleBody c l s a.1
        else (.inr HPVRet.fail, bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    space [HPVRet.fail]
  exact hmain.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

/-- Unfolding `hpvBody` on an `oracle` frame (`kind = 3`). -/
theorem hpvBody_oracle {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame) (o : Option HPVRet)
    (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ) (h3 : f.kind = 3) :
    hpvBody p ((((f, o), l), s), a) =
      match o with
      | none => oracleDispatch f.L f.targetA s a.1 l 0
      | some r1 =>
        if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
        else oracleDispatch f.L f.targetA s a.1 l (f.i + 1) := by
  cases o <;> simp [hpvBody, oracleBody, h3]

/-- Definitional unfolding of `hpvBody` into its four frame-role handlers. -/
theorem hpvBody_eq {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet) (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ) :
    hpvBody p (((c, l), s), a) =
      if c.1.kind = 0 then baseBody p c s
      else if c.1.kind = 1 then tryC2Body p c s
      else if c.1.kind = 2 then tryC1Body p c s
      else if c.1.kind = 3 then
        if c.2.isSome then
          let r1 := c.2.getD HPVRet.fail
          if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
          else oracleDispatch c.1.L c.1.targetA s a.1 l (c.1.i + 1)
        else oracleDispatch c.1.L c.1.targetA s a.1 l 0
      else (.inr HPVRet.fail, s) := by
  unfold hpvBody oracleBody
  rfl

end Cslib.WordRAM.HPV
