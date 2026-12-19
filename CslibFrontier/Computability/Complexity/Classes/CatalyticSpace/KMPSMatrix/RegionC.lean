/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach

/-!
# Region `C` matrix-file address bounds, tape-agreement view, and parameter inequalities

Defines the region `C = [extraBase .. cNeed)` catalytic-tape agreement predicate
`SameOutsideRegionC`, region-`C` upper bounds for `flatMatAddr`, and derived `kmpsParams`
inequalities shared across the KMPS matrix-arithmetic (`KMPSMatrix.*`) and streaming solver
(`CompressOrCompute`) phases.

## Main definitions

* `Cslib.Complexity.CatalyticStep.SameOutsideRegionC`: agreement of two catalytic tapes everywhere
  outside region `C`.

## Main results

* `Cslib.Complexity.CatalyticStep.flatMatAddr_lt_cNeed`: strict region-`C` upper bound for
  `flatMatAddr` with `n = kThr + 1`.
* `Cslib.Complexity.CatalyticStep.kmpsParams_mat_bounds`: derived parameter inequalities for matrix
  arithmetic and streaming phases.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- Non-strict entry-end region-`C` upper bound for `flatMatAddr` with `n = kThr + 1`. -/
theorem flatMatAddr_le_cNeed {extraBase kThr dPow bitW reg u v : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) :
    flatMatAddr extraBase (kThr + 1) bitW reg u v 0 + bitW ≤
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  have h := flatMatAddr_le_end (base := extraBase) (n := kThr + 1) (d := dPow) (m := bitW) hr hu hv
  have hsq : (2 * dPow + 1) * (kThr + 1) * (kThr + 1) * bitW + extraBase =
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
    rw [Nat.add_comm, Nat.pow_two, Nat.mul_assoc (2 * dPow + 1)]
  omega

/-- Strict region-`C` upper bound for `flatMatAddr` with `n = kThr + 1`. -/
theorem flatMatAddr_lt_cNeed {extraBase kThr dPow bitW reg u v j : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) (hj : j < bitW) :
    flatMatAddr extraBase (kThr + 1) bitW reg u v j <
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  have hle := flatMatAddr_le_cNeed (extraBase := extraBase) (dPow := dPow) (bitW := bitW) hr hu hv
  change flatMatAddr extraBase (kThr + 1) bitW reg u v 0 + j < _
  omega

/-- Agreement of two catalytic tapes everywhere outside region `C = [extraBase .. cNeed)`. -/
@[expose] def SameOutsideRegionC (extraBase cNeed cTot : ℕ) (cat₁ cat₂ : List Bool) : Prop :=
  ∀ j < cTot, (j < extraBase ∨ cNeed ≤ j) → cat₁.getD j false = cat₂.getD j false

/-- Reflexivity of `SameOutsideRegionC`. -/
@[simp] theorem SameOutsideRegionC.refl {extraBase cNeed cTot : ℕ} (cat : List Bool) :
    SameOutsideRegionC extraBase cNeed cTot cat cat :=
  fun _ _ _ => rfl

theorem SameOutsideRegionC.trans {extraBase cNeed cTot : ℕ} {c₁ c₂ c₃ : List Bool}
    (h₁ : SameOutsideRegionC extraBase cNeed cTot c₁ c₂)
    (h₂ : SameOutsideRegionC extraBase cNeed cTot c₂ c₃) :
    SameOutsideRegionC extraBase cNeed cTot c₁ c₃ :=
  fun j hj hout => (h₁ j hj hout).trans (h₂ j hj hout)

theorem SameOutsideRegionC.catSlice_eq {extraBase cNeed cTot off c : ℕ}
    {cat₁ cat₂ : List Bool} (h : SameOutsideRegionC extraBase cNeed cTot cat₁ cat₂)
    (hoff : off + c ≤ extraBase) (hbound : off + c ≤ cTot) :
    catSlice cat₁ off c = catSlice cat₂ off c := by
  funext i
  exact h (off + i.val) (by omega) (Or.inl (by omega))

/-- Derived parameter inequalities for matrix arithmetic and streaming phases. -/
theorem kmpsParams_mat_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    0 < (kmpsParams M eS dM pM w).bitW ∧
    (kmpsParams M eS dM pM w).kThr + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).dPow + 2 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).dPow + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).mSteps ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).c ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).extraBase ≤ kmpsCNeed k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).lPow - 2 < (kmpsParams M eS dM pM w).bitW := by
  obtain ⟨hb1, _, _, _, _, hcNeed_eq, hcNeed_B, _, h37, _, _, _, h2kC, h2bwC, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hbw_def : (kmpsParams M eS dM pM w).bitW =
      (kmpsParams M eS dM pM w).lPow * ((kmpsParams M eS dM pM w).dPow + 1) +
        (kmpsParams M eS dM pM w).lPow + 2 := by
    rw [kmpsParams_bitW_eq, ptmBitWidth]
    dsimp only
    rw [← kmpsParams_dPow_eq, ← kmpsParams_lPow_eq]
  have hd_lt : (kmpsParams M eS dM pM w).dPow < 37 ^ (kmpsParams M eS dM pM w).dPow :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h37_pos : 1 ≤ 37 ^ (kmpsParams M eS dM pM w).dPow := Nat.one_le_pow _ _ (by decide)
  have h37_succ : 37 ^ ((kmpsParams M eS dM pM w).dPow + 1) =
      37 * 37 ^ (kmpsParams M eS dM pM w).dPow := by rw [pow_succ, mul_comm]
  have hm_le : (kmpsParams M eS dM pM w).mSteps ≤
      (kmpsParams M eS dM pM w).mSteps * (kmpsParams M eS dM pM w).b :=
    Nat.le_mul_of_pos_right _ hb1
  have hex_def := kmpsParams_extraBase_eq M eS dM pM w
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

end Cslib.Complexity.CatalyticStep
