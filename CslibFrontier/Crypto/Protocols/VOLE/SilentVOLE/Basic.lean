/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.VOLE.Compression
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Shared Concrete Building Blocks for Silent-VOLE

Provides the concrete definitions and Layer-2 multi-tree SPVOLE reductions over a commutative ring
`F` (with no `CharP F 2` restriction; `svSender_multiTree_advantage_le` additionally requires a
finite ring with bijection `leafEquiv : BitString κ ≃ F`, forcing dyadic cardinality
`|F| = 2 ^ κ`, matching `BitRingFamily` and `ExecSPVOLEFamily`'s exact-width `R.bitLen n = n` in
the uniform modules) shared by
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/UniformBase.lean`,
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`, Forward Silent-VOLE, and
Reverse-Gilboa Silent-VOLE ([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]):

* **Bit decomposition (`RingBitDecomp`):** additive bit-basis weights `pow2 : Fin d → F` and bit
  extractor `bits : F → Fin d → Bool` satisfying `toDelta pow2 (bits x) = x`.
* **Concrete regular-noise ring dual-LPN games (`ringDualLPNReal`, `ringDualLPNIdeal`):** compares
  `H *ᵥ regularSparseVec α uBase` against a uniform vector in `Fin m → F`.
* **Shared Layer-2 multi-tree SPVOLE reductions and bounds (`svSenderTreeReal`, `svSenderTreeSim`,
  `svSenderCompress`, `svToLayer2OTRecvDist`, `svToLayer2PPRFDist`,
  `svSender_multiTree_advantage_le`, `svRecvTreeReal`, `svRecvTreeSim`, `svRecvCompress`,
  `svToLayer2OTSenderDist`, `svRecv_multiTree_advantage_le`):** lifts single-tree SPVOLE security
  (`spvoleExec_corruptSenderAdvantage_le`, `spvoleExec_corruptReceiverAdvantage_le`) across `t`
  parallel compressed trees via `Game.advantage_pi_le_sum`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RingBitDecomp`: additive bit-basis ring decomposition.
* `Cslib.Crypto.Protocols.VOLE.ringDualLPNReal`,
  `Cslib.Crypto.Protocols.VOLE.ringDualLPNIdeal`: concrete regular-noise ring dual-LPN games.
* `Cslib.Crypto.Protocols.VOLE.svSenderTreeReal`,
  `Cslib.Crypto.Protocols.VOLE.svSenderTreeSim`,
  `Cslib.Crypto.Protocols.VOLE.svSenderCompress`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2OTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2PPRFDist`: corrupted-sender multi-tree SPVOLE block
  programs, compression map, and concrete Layer-2 reductions.
* `Cslib.Crypto.Protocols.VOLE.svRecvTreeReal`,
  `Cslib.Crypto.Protocols.VOLE.svRecvTreeSim`,
  `Cslib.Crypto.Protocols.VOLE.svRecvCompress`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2OTSenderDist`: corrupted-receiver multi-tree SPVOLE block
  programs, compression map, and concrete Layer-2 reduction.

## Main results

* `Cslib.Crypto.Protocols.VOLE.svSender_multiTree_advantage_le`,
  `Cslib.Crypto.Protocols.VOLE.svRecv_multiTree_advantage_le`: shared `t`-tree Layer-2 SPVOLE
  concrete security reductions.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Bit Decomposition and Concrete Ring Dual-LPN Games -/

section CoreDefinitions

/-- Additive bit-basis decomposition of width `d` for a ring `F`: basis weights `pow2 : Fin d → F`
and bit extractor `bits : F → Fin d → Bool` satisfying `toDelta pow2 (bits x) = x`. -/
structure RingBitDecomp (F : Type) [AddCommMonoid F] (d : ℕ) where
  /-- Additive basis elements `pow2 i` in `F`. -/
  pow2 : Fin d → F
  /-- Bit decomposition `F → Fin d → Bool`. -/
  bits : F → Fin d → Bool
  /-- Reconstruction identity `toDelta pow2 (bits x) = x`. -/
  sum_bits : ∀ x : F, toDelta pow2 (bits x) = x

/-- Concrete regular-noise dual-LPN real distinguishing game over a commutative ring `F` for
parity-check matrix `H : Matrix (Fin m) (Fin (t * 2 ^ d)) F` and block-weight law `uDist`. -/
@[expose] noncomputable def ringDualLPNReal {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (uDist : ProbComp (Fin t → F))
    (D : (Fin m → F) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let α ← ProbComp.uniform (Fin t → BitString d)
    let uBase ← uDist
    D (H *ᵥ regularSparseVec α uBase)

/-- Concrete regular-noise dual-LPN ideal (uniform-target) distinguishing game over a finite
nonempty type `F`. -/
@[expose] noncomputable def ringDualLPNIdeal {F : Type} [Fintype F] [Nonempty F] (m : ℕ)
    (D : (Fin m → F) → ProbComp Bool) : Game :=
  ProbComp.eval (ProbComp.uniform (Fin m → F) >>= D)

end CoreDefinitions

/-! ## 2. Shared Layer-2 Multi-Tree SPVOLE Reductions and Bounds -/

section MultiTreeConcrete

variable {F TrS2 TrR2 : Type} [CommRing F] {dPprf t m κ : ℕ}

/-- Single-tree real Layer-2 SPVOLE corrupted-sender block program. -/
@[expose] noncomputable def svSenderTreeReal
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) := do
  let out ← spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i)
  return (out.senderView, out.w)

/-- Single-tree simulated Layer-2 SPVOLE corrupted-sender block program. -/
@[expose] noncomputable def svSenderTreeSim [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) := do
  let viewS ← spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (vBase i)
  return (viewS, fun x => (if x = α i then uBase i else 0) * Δ + viewS.v x)

/-- Compresses `t` SPVOLE corrupted-sender tree outputs `(senderView, w)` via `H`. -/
@[expose] def svSenderCompress (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F)
    (α : Fin t → BitString dPprf) (uBase : Fin t → F)
    (xs : Fin t → SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) :
    VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) :=
  (⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (xs i).1.v), Δ,
    H *ᵥ packBlocks (fun i => (xs i).2)⟩, fun i => (xs i).1)

/-- Layer-2 slot-`j` OT2-receiver distinguisher passing `Game.piSlotDistinguisher` across the `t`
SPVOLE trees into `spvoleToOTRecvDist`. -/
@[expose] noncomputable def svToLayer2OTRecvDist [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool)
    (j : Fin t) (s : BitString κ) : (Fin dPprf → BitString κ) × TrR2 → ProbComp Bool :=
  spvoleToOTRecvDist G2 leaf (wBase j) (α j) (uBase j) (vBase j)
    (Game.piSlotDistinguisher
      (svSenderTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svSenderTreeSim G2 leaf simOT2R Δ α uBase vBase)
      (fun xs => D (svSenderCompress H Δ α uBase xs)) j) s

/-- Layer-2 slot-`j` selective PPRF distinguisher passing `Game.piSlotDistinguisher` across the
`t` SPVOLE trees into `spvoleToPPRFDist`. -/
@[expose] noncomputable def svToLayer2PPRFDist [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool)
    (j : Fin t) (p : PuncturedKey κ dPprf × BitString κ) : ProbComp Bool :=
  spvoleToPPRFDist G2 leaf simOT2R (wBase j) (α j) (uBase j) (vBase j)
    (Game.piSlotDistinguisher
      (svSenderTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svSenderTreeSim G2 leaf simOT2R Δ α uBase vBase)
      (fun xs => D (svSenderCompress H Δ α uBase xs)) j) p

/-- Single-tree real Layer-2 SPVOLE corrupted-receiver block program. -/
@[expose] noncomputable def svRecvTreeReal
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) := do
  let out ← spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i)
  return (out.receiverView, out.v)

/-- Single-tree simulated Layer-2 SPVOLE corrupted-receiver block program. -/
@[expose] noncomputable def svRecvTreeSim
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) := do
  let viewR ← spvoleReceiverSim G2 simOT2S (wBase i)
  return (viewR, fun x =>
    leaf (GGM.evalBits G2 viewR.rootSeed x) - (if x = α i then uBase i else 0) * Δ)

/-- Compresses `t` SPVOLE corrupted-receiver tree outputs `(receiverView, v)` via `H`. -/
@[expose] def svRecvCompress
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F)
    (α : Fin t → BitString dPprf) (uBase : Fin t → F)
    (xs : Fin t → SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) :
    VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) :=
  (⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (xs i).2), Δ,
    H *ᵥ packBlocks fun i x => leaf (GGM.evalBits G2 (xs i).1.rootSeed x)⟩,
    fun i => (xs i).1)

/-- Layer-2 slot-`j` OT2-sender distinguisher passing `Game.piSlotDistinguisher` across the `t`
SPVOLE trees into `spvoleToOTSenderDist`. -/
@[expose] noncomputable def svToLayer2OTSenderDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) → ProbComp Bool)
    (j : Fin t) (s : BitString κ) : TrS2 × (Fin dPprf → BitString κ) → ProbComp Bool :=
  spvoleToOTSenderDist G2 leaf (wBase j) (α j) (vBase j)
    (Game.piSlotDistinguisher
      (svRecvTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)
      (fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs)) j) s

/-- **Shared Layer-2 multi-tree corrupted-sender bound:** over any finite commutative ring `F`
equipped with a leaf bijection `leafEquiv : BitString κ ≃ F` (forcing `|F| = 2 ^ κ`) and valid
base correlations `hwBase : ∀ i, wBase i = uBase i * Δ + vBase i`, replacing `t` real SPVOLE
trees by `t` `spvoleSenderSim` trees costs at most the sum over `j` of OT2-receiver advantage
(`svToLayer2OTRecvDist`) plus selective PPRF advantage (`svToLayer2PPRFDist`). -/
theorem svSender_multiTree_advantage_le [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leafEquiv : BitString κ ≃ F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (hwBase : ∀ i, wBase i = uBase i * Δ + vBase i)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svSenderTreeReal G2 leafEquiv ot2 α uBase vBase wBase) >>=
        fun xs => D (svSenderCompress H Δ α uBase xs)))
      (ProbComp.eval (OracleComp.pi (svSenderTreeSim G2 leafEquiv simOT2R Δ α uBase vBase) >>=
        fun xs => D (svSenderCompress H Δ α uBase xs))) ≤
      ∑ j : Fin t,
        ((∑ s : BitString κ,
            ot2.corruptReceiverAdvantage simOT2R (spvoleLevelSums G2 dPprf s) (fun l => !(α j l))
              (svToLayer2OTRecvDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase D j s)) /
          Fintype.card (BitString κ) +
        Game.advantage
          ((pprfRealDist G2 (α j)).bind fun p =>
            ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase
              D j p))
          ((pprfIdealDist G2 (α j)).bind fun p =>
            ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase
              D j p))) := by
  refine (Game.advantage_pi_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [svSenderTreeReal, svSenderTreeSim, svToLayer2OTRecvDist, svToLayer2PPRFDist,
    bind_assoc, pure_bind] using
    spvoleExec_corruptSenderAdvantage_le G2 leafEquiv ot2 simOT2R (hwBase j) (α j)
      (Game.piSlotDistinguisher
        (svSenderTreeReal G2 leafEquiv ot2 α uBase vBase wBase)
        (svSenderTreeSim G2 leafEquiv simOT2R Δ α uBase vBase)
        (fun xs => D (svSenderCompress H Δ α uBase xs)) j)

/-- **Shared Layer-2 multi-tree corrupted-receiver bound:** over any commutative ring `F` with
valid base correlations `hwBase : ∀ i, wBase i = uBase i * Δ + vBase i`, replacing `t` real
SPVOLE trees by `t` `spvoleReceiverSim` trees costs at most the sum over `j` of OT2-sender
advantage (`svToLayer2OTSenderDist`). -/
theorem svRecv_multiTree_advantage_le
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (hwBase : ∀ i, wBase i = uBase i * Δ + vBase i)
    (D : VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svRecvTreeReal G2 leaf ot2 α uBase vBase wBase) >>=
        fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs)))
      (ProbComp.eval (OracleComp.pi (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase) >>=
        fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs))) ≤
      ∑ j : Fin t,
        (∑ s : BitString κ,
          ot2.corruptSenderAdvantage simOT2S (spvoleLevelSums G2 dPprf s) (fun l => !(α j l))
            (svToLayer2OTSenderDist G2 leaf ot2 simOT2S H Δ α uBase vBase wBase D j s)) /
          Fintype.card (BitString κ) := by
  refine (Game.advantage_pi_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [svRecvTreeReal, svRecvTreeSim, svToLayer2OTSenderDist, bind_assoc, pure_bind] using
    spvoleExec_corruptReceiverAdvantage_le G2 leaf ot2 simOT2S (hwBase j) (α j)
      (Game.piSlotDistinguisher
        (svRecvTreeReal G2 leaf ot2 α uBase vBase wBase)
        (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)
        (fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs)) j)

end MultiTreeConcrete

/-! ## 3. Concrete Non-Vacuity Witnesses -/

section Witness

/-- Negative witness for `ringDualLPNReal` and `ringDualLPNIdeal`: the all-zero parity-check
matrix over `ZMod 2` has distinguishing advantage `1 / 2 > 0` against the test `u 0 = 0`. -/
private example :
    0 < Game.advantage
      (ringDualLPNReal (0 : Matrix (Fin 1) (Fin (1 * 2 ^ 1)) (ZMod 2))
        (ProbComp.uniform (Fin 1 → ZMod 2)) fun u => pure (decide (u 0 = 0)))
      (ringDualLPNIdeal 1 fun u : Fin 1 → ZMod 2 => pure (decide (u 0 = 0))) := by
  have hR : ringDualLPNReal (0 : Matrix (Fin 1) (Fin (1 * 2 ^ 1)) (ZMod 2))
      (ProbComp.uniform (Fin 1 → ZMod 2)) (fun u => pure (decide (u 0 = 0))) = PMF.pure true := by
    simp only [ringDualLPNReal, Matrix.zero_mulVec, Pi.zero_apply, decide_true, pmf_norm,
      ProbComp.eval_uniform, PMF.bind_const]
  have hI : ringDualLPNIdeal 1 (fun u : Fin 1 → ZMod 2 => pure (decide (u 0 = 0))) true =
      (2 : ℝ≥0∞)⁻¹ := by
    simp only [ringDualLPNIdeal, pmf_norm, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
    rw [Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
    · simp
    · intro v _ hv
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      simp [hv0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR, Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hI]
  norm_num [PMF.pure_apply, ENNReal.toNNReal_ofNat]

/-- Positive `ZMod 2` witness exercising `svSender_multiTree_advantage_le` and
`svRecv_multiTree_advantage_le` with `t = 2` ideal-OT trees at depth `0` (exact advantage `0`). -/
private example (D_S : VOLECorrelation (ZMod 2) 2 ×
      (Fin 2 → SPVOLESenderView 1 0 (ZMod 2) Unit) → ProbComp Bool)
    (D_R : VOLECorrelation (ZMod 2) 2 ×
      (Fin 2 → SPVOLEReceiverView 1 (ZMod 2) Unit) → ProbComp Bool) :
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leafEquiv : BitString 1 ≃ ZMod 2 :=
      { toFun := fun s => if s 0 then 1 else 0
        invFun := fun x _ => decide (x = 1)
        left_inv := fun s => funext fun i => by fin_cases i; cases hs : s 0 <;> simp [hs]
        right_inv := fun x => by fin_cases x <;> rfl }
    let ot2 : BaseOTScheme 0 (BitString 1) Unit Unit := idealBaseOTScheme 0 () ()
    let H : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 2) := 1
    let α : Fin 2 → BitString 0 := fun _ => Fin.elim0
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svSenderTreeReal G2 leafEquiv ot2 α 1 0 1) >>=
        fun xs => D_S (svSenderCompress H 1 α 1 xs)))
      (ProbComp.eval (OracleComp.pi (svSenderTreeSim G2 leafEquiv (fun _ _ => pure ()) 1 α 1 0) >>=
        fun xs => D_S (svSenderCompress H 1 α 1 xs))) = 0 ∧
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svRecvTreeReal G2 leafEquiv ot2 α 1 0 1) >>=
        fun xs => D_R (svRecvCompress G2 leafEquiv H 1 α 1 xs)))
      (ProbComp.eval (OracleComp.pi (svRecvTreeSim G2 leafEquiv (fun _ => pure ()) 1 α 1 1) >>=
        fun xs => D_R (svRecvCompress G2 leafEquiv H 1 α 1 xs))) = 0 := by
  intro G2 leafEquiv ot2 H α
  have hw : ∀ i : Fin 2, (1 : Fin 2 → ZMod 2) i = (1 : Fin 2 → ZMod 2) i * 1 + 0 :=
    fun _ => by simp
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · have h := svSender_multiTree_advantage_le G2 leafEquiv ot2 (fun _ _ => pure ()) H 1 α 1 0 1
      hw D_S
    have hot : ∀ k γ D', ot2.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
    have hpprf : ∀ x : BitString 0, pprfRealDist G2 x = pprfIdealDist G2 x := fun x => by
      simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
    simpa only [hot, hpprf, Game.advantage_self, Finset.sum_const_zero, zero_div, add_zero] using h
  · have h := svRecv_multiTree_advantage_le G2 leafEquiv ot2 (fun _ => pure ()) H 1 α 1 0 1 hw D_R
    have hot : ∀ k γ D', ot2.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
    simpa only [hot, Finset.sum_const_zero, zero_div] using h

end Witness

end Cslib.Crypto.Protocols.VOLE
