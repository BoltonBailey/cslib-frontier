/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.ReverseSecurity
public import CslibFrontier.Crypto.Protocols.VOLE.Realization
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Basic
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Concrete 3-Layer Reverse-Gilboa Silent-VOLE Realizing `F_sVOLE`

Composes three concrete VOLE layers into a transcript-emitting `VOLERealization` of silent VOLE
(`F_sVOLE`) over an **arbitrary finite commutative ring `F`** — with no `CharP F 2` restriction,
no `[Field F]` hypothesis, no Layer-1 PRG, and no `|F|⁻¹` loss (`Δ = 0` is included
unconditionally); semi-honest corrupted-sender security additionally requires a leaf bijection
`leafEquiv : BitString κ ≃ F` (forcing dyadic cardinality `|F| = 2 ^ κ`)
([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]):

1. **Layer 1 (Reverse-Gilboa Base-VOLE):** runs `revGilboaBaseVoleExec` on `Δ` and the bit
   decompositions `γ j = bd.bits (uBase j)` to produce a length-`t` base correlation
   `(uBase, vBase, Δ, wBase)` and Layer-1 views.
2. **Layer 2 (`t`-parallel interactive SPVOLE):** runs `t` independent `spvoleExec` trees of depth
   `dPprf` using `(wBase i, α i, uBase i, vBase i)` to expand the base correlation into `t`
   single-point VOLE tables of length `2 ^ dPprf`.
3. **Layer 3 (Linear matrix compression):** packs the `t` tables via `regularSparseVec` and
   `packBlocks` and multiplies by a public parity-check matrix
   `H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F` to obtain a length-`m` `VOLECorrelation F m`.

All security bounds operate under semi-honest declared-transcript / declared-state `BaseOTScheme`
semantics; `uDist`'s internal coins are not part of the sender trace (only the sampled `uBase`,
via its bit decomposition `γ` and SPVOLE views).

Key properties established in this module:

* **General-`failProb` correctness and pre-flight-1 `u`-determinism
  (`revSilentVoleExec_correct_prob`, `revSilentVoleExec_correct`,
  `revSilentVoleRealization_valid_fail_le`, `revSilentVoleExec_u_before_flight1`):** correlation
  validity fails with probability at most `t * ot1.failProb + t * ot2.failProb` in `ℝ≥0∞` (zero
  when both OTs have `failProb = 0`), and the compressed vector `out.corr.u` is determined solely
  by `(pow2, H, α, γ)`, independent of `Δ` and all OT replies.
* **Semi-honest corrupted VOLE Sender (`revSilentVole_fsVoleCorruptSenderAdvantage_le`):** over
  any finite commutative ring `F` with `[NeZero dDelta]` and `leafEquiv : BitString κ ≃ F`,
  reduces `F_sVOLE` corrupted-sender indistinguishability against `revSilentVoleFsSenderSim` to
  Layer-1 OT1-receiver security (`revSvToLayer1SenderDist`), Layer-2 OT2-receiver security
  (`svToLayer2OTRecvDist`), and Layer-2 selective GGM PPRF security (`svToLayer2PPRFDist`), with
  zero dual-LPN, PRG1, or `|F|⁻¹` loss.
* **Semi-honest corrupted VOLE Receiver (`revSilentVole_fsVoleCorruptReceiverAdvantage_le`):**
  over any finite commutative ring `F` with `[NeZero dDelta]` and an arbitrary leaf map
  `leaf : BitString κ → F`, reduces `F_sVOLE` corrupted-receiver indistinguishability against
  `revSilentVoleFsReceiverSim` (for every `Δ : F`, including `Δ = 0`) to Layer-1 OT1-sender
  security (`revSvToLayer1RecvDist`), Layer-2 OT2-sender security (`svToLayer2OTSenderDist`), and
  regular-noise ring dual-LPN (`ringDualLPNReal` vs `ringDualLPNIdeal` on
  `revSvToRingDualLPNDist`), with zero PRG1, PPRF, or `|F|⁻¹` loss.

Original 3-layer formalization grounded in [BoyleCouteauGilboaIshaiKohlScholl2019] and
[BoyleCGIKS2019] (not a numbered paper theorem).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RevSilentVOLESenderTrace`,
  `Cslib.Crypto.Protocols.VOLE.RevSilentVOLEReceiverTrace`,
  `Cslib.Crypto.Protocols.VOLE.RevSilentVOLEExecOut`: named trace and execution output records.
* `Cslib.Crypto.Protocols.VOLE.revSilentVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleRealization`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleFsSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleFsReceiverSim`: 3-layer Reverse-Gilboa Silent-VOLE
  execution, `VOLERealization`, and `F_sVOLE` corrupted-sender / corrupted-receiver simulators.
* `Cslib.Crypto.Protocols.VOLE.revSvToLayer1SenderDist`,
  `Cslib.Crypto.Protocols.VOLE.revSvToLayer1RecvDist`,
  `Cslib.Crypto.Protocols.VOLE.revSvToRingDualLPNDist`: explicit concrete Layer-1 and Layer-3
  reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.revSilentVoleExec_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleExec_correct`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleRealization_valid_fail_le`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVoleExec_u_before_flight1`: general-`failProb`
  correctness, support correctness, and pre-flight-1 `u`-determinism.
* `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsSender_eval_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsSender_eval_hyb1_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsSender_eval_ideal_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsRecv_eval_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsRecv_eval_hyb1_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsRecv_eval_hyb2_eq`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsRecv_eval_ideal_eq`: intermediate hybrid evaluation
  identities reused by the uniform strict-PPT layer.
* `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsVoleCorruptSenderAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsVoleCorruptReceiverAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo`:
  concrete and statistical (`CloseTo`) `F_sVOLE` security bounds for Reverse-Gilboa Silent-VOLE.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Records, Execution, `VOLERealization`, and Simulators -/

section CoreDefinitions

/-- Corrupted VOLE-Sender trace for 3-layer Reverse-Gilboa Silent-VOLE: Layer-1 Reverse-Gilboa
sender view and `t` Layer-2 SPVOLE sender views. -/
@[ext] structure RevSilentVOLESenderTrace (dDelta dPprf t κ : ℕ) (F TrR1 TrR2 : Type) where
  /-- Layer-1 Reverse-Gilboa VOLE-Sender (OT1-Receiver) view. -/
  revGilboa : RevGilboaSenderView dDelta t F TrR1
  /-- Layer-2 `t`-tree SPVOLE VOLE-Sender views. -/
  spvole : Fin t → SPVOLESenderView κ dPprf F TrR2
  deriving DecidableEq

/-- Corrupted VOLE-Receiver trace for 3-layer Reverse-Gilboa Silent-VOLE: Layer-1 Reverse-Gilboa
receiver view and `t` Layer-2 SPVOLE receiver views. -/
@[ext] structure RevSilentVOLEReceiverTrace (dDelta t κ : ℕ) (F TrS1 TrS2 : Type) where
  /-- Layer-1 Reverse-Gilboa VOLE-Receiver (OT1-Sender) view. -/
  revGilboa : RevGilboaReceiverView dDelta t F TrS1
  /-- Layer-2 `t`-tree SPVOLE VOLE-Receiver views. -/
  spvole : Fin t → SPVOLEReceiverView κ F TrS2
  deriving DecidableEq

/-- Joint execution output of 3-layer Reverse-Gilboa Silent-VOLE: compressed length-`m`
correlation plus Layer-1 and Layer-2 execution outputs. -/
@[ext] structure RevSilentVOLEExecOut (dDelta dPprf t m κ : ℕ) (F TrS1 TrR1 TrS2 TrR2 : Type) where
  /-- Compressed length-`m` VOLE correlation. -/
  corr : VOLECorrelation F m
  /-- Layer-1 Reverse-Gilboa Base-VOLE execution output. -/
  revGilboaOut : RevGilboaExecOut dDelta t F TrS1 TrR1
  /-- Layer-2 `t` parallel SPVOLE execution outputs. -/
  spvoleOuts : Fin t → SPVOLEExecOut κ dPprf F TrS2 TrR2
  deriving DecidableEq

variable {F TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] {dDelta dPprf t m κ : ℕ}

/-- 3-layer Reverse-Gilboa Silent-VOLE execution given `(Δ, α, γ)`: runs Layer-1 Reverse-Gilboa
Base-VOLE, expands into `t` parallel interactive SPVOLE trees, and compresses via `H`. -/
@[expose] noncomputable def revSilentVoleExec [Fintype F]
    (pow2 : Fin dDelta → F) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (γ : Fin t → Fin dDelta → Bool) :
    ProbComp (RevSilentVOLEExecOut dDelta dPprf t m κ F TrS1 TrR1 TrS2 TrR2) := do
  let g ← revGilboaBaseVoleExec pow2 ot1 Δ γ
  let pOuts ← OracleComp.pi fun i =>
    spvoleExec G2 leaf ot2 (g.corr.w i) (α i) (g.corr.u i) (g.corr.v i)
  let corr : VOLECorrelation F m :=
    ⟨H *ᵥ regularSparseVec α g.corr.u,
      H *ᵥ packBlocks (fun i => (pOuts i).v),
      g.corr.delta,
      H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
  return ⟨corr, g, pOuts⟩

/-- Transcript-emitting `VOLERealization` for 3-layer Reverse-Gilboa Silent-VOLE sampling uniform
`Δ`, uniform regular indices `α`, and base weights `uBase ← uDist` (`uDist`'s internal coins are
not part of the sender trace, only the sampled `uBase`). -/
@[expose] noncomputable def revSilentVoleRealization [Fintype F]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    VOLERealization F m (RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2)
      (RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2) where
  exec := do
    let Δ ← ProbComp.uniform F
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let out ← revSilentVoleExec bd.pow2 ot1 G2 leaf ot2 H Δ α (fun j => bd.bits (uBase j))
    return ⟨out.corr,
      ⟨out.revGilboaOut.senderView, fun i => (out.spvoleOuts i).senderView⟩,
      ⟨out.revGilboaOut.receiverView, fun i => (out.spvoleOuts i).receiverView⟩⟩

/-- Corrupted VOLE-Sender `F_sVOLE` simulator for 3-layer Reverse-Gilboa Silent-VOLE: samples
`(α, uBase, vBase)` and runs `revGilboaSenderSim` followed by `t` independent `spvoleSenderSim`
calls, compressing `(u, v)` via `H` with no dependence on `Δ`. -/
@[expose] noncomputable def revSilentVoleFsSenderSim [Fintype F]
    (bd : RingBitDecomp F dDelta)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → F) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    ProbComp (VOLESenderSimOut F m (RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2)) := do
  let α ← ProbComp.uniform (Fin t → BitString dPprf)
  let uBase ← uDist
  let vBase ← ProbComp.uniform (Fin t → F)
  let gViewS ← revGilboaSenderSim simOT1R (fun j => bd.bits (uBase j)) vBase
  let pViewsS ← OracleComp.pi fun i => spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (vBase i)
  return ⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (pViewsS i).v),
    ⟨gViewS, pViewsS⟩⟩

/-- Corrupted VOLE-Receiver `F_sVOLE` simulator for 3-layer Reverse-Gilboa Silent-VOLE: samples
uniform `wBase`, runs `revGilboaReceiverSim` and `t` independent `spvoleReceiverSim` calls, and
compresses the resulting GGM leaf tags via `H` — working for every `Δ : F`, including `Δ = 0`. -/
@[expose] noncomputable def revSilentVoleFsReceiverSim [Fintype F]
    (bd : RingBitDecomp F dDelta)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F) :
    ProbComp (VOLEReceiverSimOut F m (RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2)) := do
  let wBase ← ProbComp.uniform (Fin t → F)
  let gViewR ← revGilboaReceiverSim bd.pow2 simOT1S Δ wBase
  let pViewsR ← OracleComp.pi fun i => spvoleReceiverSim G2 simOT2S (wBase i)
  let w := H *ᵥ packBlocks fun i x => leaf (GGM.evalBits G2 (pViewsR i).rootSeed x)
  return ⟨w, ⟨gViewR, pViewsR⟩⟩

end CoreDefinitions

/-! ## 2. General-`failProb` Correctness and Pre-Flight-1 `u`-Determinism -/

section Correctness

variable {F TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] [Fintype F] {dDelta dPprf t m κ : ℕ}

/-- **3-Layer Reverse-Gilboa Silent-VOLE Correctness (general `failProb`):** over any finite
commutative ring `F`, `out.corr.Valid` fails with probability at most
`t * ot1.failProb + t * ot2.failProb` (stated directly in `ℝ≥0∞`, matching
`revGilboaBaseVole_correct_prob` and `spvoleExec_correct_prob`). -/
theorem revSilentVoleExec_correct_prob
    (pow2 : Fin dDelta → F) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (γ : Fin t → Fin dDelta → Bool) :
    (ProbComp.eval (revSilentVoleExec pow2 ot1 G2 leaf ot2 H Δ α γ)).toOuterMeasure
        {out | ¬out.corr.Valid} ≤
      ((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) := by
  simp only [revSilentVoleExec, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ {g | (RevGilboaExecOut.corr g).Valid}
      {out | ¬(RevSilentVOLEExecOut.corr out).Valid} ((t : ℝ≥0) * ot2.failProb : ℝ≥0)
      fun g _ hg => ?_).trans (by
        simpa only [Set.compl_ofPred, ENNReal.coe_add] using
          add_le_add (revGilboaBaseVole_correct_prob pow2 ot1 Δ γ) le_rfl)
  change ((ProbComp.eval _).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact spvole_multiTree_compress_fail_le G2 leaf ot2 H hg α

/-- **3-Layer Reverse-Gilboa Silent-VOLE Support Correctness (`failProb = 0`):** every supported
execution produces a valid length-`m` `VOLECorrelation F m`. -/
theorem revSilentVoleExec_correct
    (pow2 : Fin dDelta → F) (ot1 : BaseOTScheme dDelta F TrS1 TrR1) (h01 : ot1.failProb = 0)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2) (h02 : ot2.failProb = 0)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (γ : Fin t → Fin dDelta → Bool)
    {out : RevSilentVOLEExecOut dDelta dPprf t m κ F TrS1 TrR1 TrS2 TrR2}
    (hout : out ∈ (ProbComp.eval (revSilentVoleExec pow2 ot1 G2 leaf ot2 H Δ α γ)).support) :
    out.corr.Valid := by
  have hle := revSilentVoleExec_correct_prob pow2 ot1 G2 leaf ot2 H Δ α γ
  simp only [h01, h02, mul_zero, add_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
    PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  exact not_not.mp (Set.disjoint_left.mp hle hout)

/-- **Realization Correctness (general `failProb`):** `(revSilentVoleRealization ...).exec`
violates `VOLECorrelation.Valid` with probability at most `t * ot1.failProb + t * ot2.failProb`
(stated directly in `ℝ≥0∞`, matching `VOLERealization` consumers). -/
theorem revSilentVoleRealization_valid_fail_le
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    (ProbComp.eval (revSilentVoleRealization bd ot1 G2 leaf ot2 H uDist).exec).toOuterMeasure
        {out | ¬out.corr.Valid} ≤
      ((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) := by
  simp only [revSilentVoleRealization, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun Δ => PMF.toOuterMeasure_bind_le _ _ _ fun α =>
    PMF.toOuterMeasure_bind_le _ _ _ fun uBase => ?_
  change ((ProbComp.eval _).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact revSilentVoleExec_correct_prob bd.pow2 ot1 G2 leaf ot2 H Δ α _

/-- **Pre-Flight-1 `u`-Determinism:** on every supported execution of `revSilentVoleExec`, the
sender's compressed vector `out.corr.u` depends only on `(pow2, H, α, γ)` — completely
independent of `Δ` and all OT1/OT2 replies (enabling 1-round 2-flight VOLE-PSI). -/
theorem revSilentVoleExec_u_before_flight1
    (pow2 : Fin dDelta → F) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (γ : Fin t → Fin dDelta → Bool)
    {out : RevSilentVOLEExecOut dDelta dPprf t m κ F TrS1 TrR1 TrS2 TrR2}
    (hout : out ∈ (ProbComp.eval (revSilentVoleExec pow2 ot1 G2 leaf ot2 H Δ α γ)).support) :
    out.corr.u = H *ᵥ regularSparseVec α (fun j => toDelta pow2 (γ j)) := by
  supp_cases hout [revSilentVoleExec, revGilboaBaseVoleExec] with ⟨g, hg, _, _, rfl⟩
  rcases hg with ⟨_, _, _, rfl⟩
  rfl

end Correctness

/-! ## 3. Concrete Reductions, Hybrid Identities, and `F_sVOLE` Security Bounds -/

section ConcreteReductions

variable {F TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] {dDelta dPprf t m κ : ℕ}

/-- Layer-1 corrupted-sender reduction feeding Layer-1 `(gViewS, gCorr)` into `t` real Layer-2
`spvoleExec` trees and compressing via `H`. -/
@[expose] noncomputable def revSvToLayer1SenderDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (α : Fin t → BitString dPprf)
    (D : VOLECorrelation F m ×
      RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2 → ProbComp Bool) :
    RevGilboaSenderView dDelta t F TrR1 × VOLECorrelation F t → ProbComp Bool :=
  fun (gViewS, gCorr) => do
    let pOuts ← OracleComp.pi fun i =>
      spvoleExec G2 leaf ot2 (gCorr.w i) (α i) (gCorr.u i) (gCorr.v i)
    let corr : VOLECorrelation F m :=
      ⟨H *ᵥ regularSparseVec α gCorr.u, H *ᵥ packBlocks (fun i => (pOuts i).v), gCorr.delta,
        H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
    D (corr, ⟨gViewS, fun i => (pOuts i).senderView⟩)

/-- Layer-1 corrupted-receiver reduction feeding Layer-1 `(gCorr, gViewR)` into `t` real Layer-2
`spvoleExec` trees and compressing via `H`. -/
@[expose] noncomputable def revSvToLayer1RecvDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (α : Fin t → BitString dPprf)
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) :
    VOLECorrelation F t × RevGilboaReceiverView dDelta t F TrS1 → ProbComp Bool :=
  fun (gCorr, gViewR) => do
    let pOuts ← OracleComp.pi fun i =>
      spvoleExec G2 leaf ot2 (gCorr.w i) (α i) (gCorr.u i) (gCorr.v i)
    let corr : VOLECorrelation F m :=
      ⟨H *ᵥ regularSparseVec α gCorr.u, H *ᵥ packBlocks (fun i => (pOuts i).v), gCorr.delta,
        H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
    D (corr, ⟨gViewR, fun i => (pOuts i).receiverView⟩)

/-- Layer-3 regular-noise ring dual-LPN distinguisher at fixed `Δ` (including `Δ = 0`): runs
`revSilentVoleFsReceiverSim` to generate `(w, trR)` and passes `(⟨uVec, w - uVec * Δ, Δ, w⟩, trR)`
to `D`. -/
@[expose] noncomputable def revSvToRingDualLPNDist [Fintype F]
    (bd : RingBitDecomp F dDelta)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool)
    (Δ : F) (uVec : Fin m → F) : ProbComp Bool := do
  let simOut ← revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S H Δ
  D (⟨uVec, fun k => simOut.w k - uVec k * Δ, Δ, simOut.w⟩, simOut.transcript)

/-! ### Hybrid evaluation identities and concrete `F_sVOLE` security bounds -/

section ReverseHybrids

variable [Fintype F]

/-- Real corrupted-sender experiment factored through `revSvToLayer1SenderDist`. -/
theorem revSilentVole_fsSender_eval_real_eq (bd : RingBitDecomp F dDelta)
    (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let out ← (revSilentVoleRealization bd ot1 G2 leaf ot2 H uDist).exec
        D (out.corr, out.senderTranscript)) =
      ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let g ← revGilboaBaseVoleExec bd.pow2 ot1 Δ (fun j => bd.bits (uBase j))
        revSvToLayer1SenderDist G2 leaf ot2 H α D (g.senderView, g.corr)) := by
  simp only [revSilentVoleRealization, revSilentVoleExec, revSvToLayer1SenderDist, pmf_norm]

/-- Hybrid 1 corrupted-sender identity equating Layer-1-simulated `revSvToLayer1SenderDist` with
`OracleComp.pi (svSenderTreeReal ...)` compressed by `svSenderCompress`. -/
theorem revSilentVole_fsSender_eval_hyb1_eq (bd : RingBitDecomp F dDelta)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → F) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let vBase ← ProbComp.uniform (Fin t → F)
        let gViewS ← revGilboaSenderSim simOT1R (fun j => bd.bits (uBase j)) vBase
        revSvToLayer1SenderDist G2 leaf ot2 H α D
          (gViewS, voleSample (fun j => toDelta bd.pow2 (bd.bits (uBase j))) vBase Δ)) =
      ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let vBase ← ProbComp.uniform (Fin t → F)
        let gViewS ← revGilboaSenderSim simOT1R (fun j => bd.bits (uBase j)) vBase
        let xs ← OracleComp.pi (svSenderTreeReal G2 leaf ot2 α uBase vBase
          fun i => uBase i * Δ + vBase i)
        let p := svSenderCompress H Δ α uBase xs
        D (p.1, ⟨gViewS, p.2⟩)) := by
  unfold svSenderTreeReal
  simp only [revSvToLayer1SenderDist, svSenderCompress, bd.sum_bits, voleSample,
    eval_pi_bind_pure, pmf_norm]
  peel_binds Δ α uBase vBase gViewS pOuts
  simp only [show (fun i => (pOuts i).senderView.v) = fun i => (pOuts i).v from funext fun i => by
    have hi := (ProbComp.mem_support_pi_iff _ _).mp pOuts_mem i
    supp_cases hi [spvoleExec] with ⟨_, _, _, hEq⟩
    rw [hEq]]

/-- Ideal corrupted-sender identity equating `OracleComp.pi (svSenderTreeSim ...)` compressed by
`svSenderCompress` with `fsVoleCorruptSenderIdeal F (revSilentVoleFsSenderSim ...) >>= D`. -/
theorem revSilentVole_fsSender_eval_ideal_eq (bd : RingBitDecomp F dDelta)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → F) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let vBase ← ProbComp.uniform (Fin t → F)
        let gViewS ← revGilboaSenderSim simOT1R (fun j => bd.bits (uBase j)) vBase
        let xs ← OracleComp.pi (svSenderTreeSim G2 leaf simOT2R Δ α uBase vBase)
        let p := svSenderCompress H Δ α uBase xs
        D (p.1, ⟨gViewS, p.2⟩)) =
      ProbComp.eval (fsVoleCorruptSenderIdeal F
        (revSilentVoleFsSenderSim bd simOT1R G2 leaf simOT2R H uDist) >>= D) := by
  unfold svSenderTreeSim
  simp only [fsVoleCorruptSenderIdeal, revSilentVoleFsSenderSim, svSenderCompress,
    eval_pi_bind_pure, pmf_norm, packBlocks_singlePoint_w_eq, voleSample]
  pmf_swap

/-- Real corrupted-receiver experiment at fixed `Δ` factored through `revSvToLayer1RecvDist`. -/
theorem revSilentVole_fsRecv_eval_real_eq (bd : RingBitDecomp F dDelta)
    (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) :
    ProbComp.eval (do
        let out ← (revSilentVoleRealization bd ot1 G2 leaf ot2 H uDist).exec
        D (out.corr, out.receiverTranscript)) =
      (PMF.uniformOfFintype F).bind fun Δ =>
        ProbComp.eval (do
          let α ← ProbComp.uniform (Fin t → BitString dPprf)
          let uBase ← uDist
          let g ← revGilboaBaseVoleExec bd.pow2 ot1 Δ (fun j => bd.bits (uBase j))
          revSvToLayer1RecvDist G2 leaf ot2 H α D (g.corr, g.receiverView)) := by
  simp only [revSilentVoleRealization, revSilentVoleExec, revSvToLayer1RecvDist, pmf_norm,
    ProbComp.eval_uniform]

/-- Hybrid 1 corrupted-receiver identity at fixed `Δ` (for any `Δ : F`, including `Δ = 0`)
equating Layer-1-simulated `revSvToLayer1RecvDist` with `OracleComp.pi (svRecvTreeReal ...)`
compressed by `svRecvCompress`. -/
theorem revSilentVole_fsRecv_eval_hyb1_eq (bd : RingBitDecomp F dDelta)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) (Δ : F) :
    ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← revGilboaReceiverSim bd.pow2 simOT1S Δ wBase
        let u : Fin t → F := fun j => toDelta bd.pow2 (bd.bits (uBase j))
        revSvToLayer1RecvDist G2 leaf ot2 H α D
          (⟨u, fun j => wBase j - u j * Δ, Δ, wBase⟩, gViewR)) =
      ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← revGilboaReceiverSim bd.pow2 simOT1S Δ wBase
        let xs ← OracleComp.pi (svRecvTreeReal G2 leaf ot2 α uBase
          (fun j => wBase j - uBase j * Δ) wBase)
        let p := svRecvCompress G2 leaf H Δ α uBase xs
        D (p.1, ⟨gViewR, p.2⟩)) := by
  unfold svRecvTreeReal
  simp only [revSvToLayer1RecvDist, svRecvCompress, bd.sum_bits, eval_pi_bind_pure, pmf_norm]
  peel_binds α uBase wBase gViewR pOuts
  simp only [show (fun i x => leaf (GGM.evalBits G2 (pOuts i).receiverView.rootSeed x)) =
      fun i => (pOuts i).w from funext fun i => by
    have hi := (ProbComp.mem_support_pi_iff _ _).mp pOuts_mem i
    supp_cases hi [spvoleExec] with ⟨_, _, _, hEq⟩
    rw [hEq]]

/-- Hybrid 2 corrupted-receiver identity at fixed `Δ` equating `OracleComp.pi (svRecvTreeSim ...)`
compressed by `svRecvCompress` with the real ring dual-LPN game on `revSvToRingDualLPNDist`. -/
theorem revSilentVole_fsRecv_eval_hyb2_eq (bd : RingBitDecomp F dDelta)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) (Δ : F) :
    ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← revGilboaReceiverSim bd.pow2 simOT1S Δ wBase
        let xs ← OracleComp.pi (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)
        let p := svRecvCompress G2 leaf H Δ α uBase xs
        D (p.1, ⟨gViewR, p.2⟩)) =
      ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ
          (H *ᵥ regularSparseVec α uBase)) := by
  unfold svRecvTreeSim
  simp only [revSvToRingDualLPNDist, revSilentVoleFsReceiverSim, svRecvCompress,
    eval_pi_bind_pure, pmf_norm, packBlocks_singlePoint_v_eq]

/-- Ideal corrupted-receiver identity factoring `fsVoleCorruptReceiverIdeal` through
`revSvToRingDualLPNDist`. -/
theorem revSilentVole_fsRecv_eval_ideal_eq (bd : RingBitDecomp F dDelta)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) :
    ProbComp.eval (fsVoleCorruptReceiverIdeal F
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S H) >>= D) =
      (PMF.uniformOfFintype F).bind fun Δ =>
        ProbComp.eval (ProbComp.uniform (Fin m → F) >>=
          revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ) := by
  simp only [fsVoleCorruptReceiverIdeal, revSvToRingDualLPNDist, pmf_norm, ProbComp.eval_uniform]
  peel_binds Δ
  pmf_swap

/-- **Concrete Semi-Honest `F_sVOLE` Corrupted VOLE-Sender Security Bound (Reverse-Gilboa
Silent-VOLE):** over any finite commutative ring `F` (`[NeZero dDelta]`) equipped with a leaf
bijection `leafEquiv : BitString κ ≃ F` (forcing `|F| = 2 ^ κ`, with no `CharP F 2` restriction),
under declared-transcript / declared-state `BaseOTScheme` semantics (`uDist`'s internal coins are
not part of the sender trace, only the sampled `uBase`), bounds `fsVoleCorruptSenderAdvantage`
against `revSilentVoleFsSenderSim` by Layer-1 OT1-receiver advantage (`revSvToLayer1SenderDist`),
Layer-2 OT2-receiver advantage (`svToLayer2OTRecvDist`), and Layer-2 selective PPRF advantage
(`svToLayer2PPRFDist`), with zero PRG1, dual-LPN, or `|F|⁻¹` loss. -/
theorem revSilentVole_fsVoleCorruptSenderAdvantage_le [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → F) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leafEquiv : BitString κ ≃ F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLESenderTrace dDelta dPprf t κ F TrR1 TrR2 → ProbComp Bool) :
    fsVoleCorruptSenderAdvantage
        (revSilentVoleRealization bd ot1 G2 leafEquiv ot2 H uDist)
        (revSilentVoleFsSenderSim bd simOT1R G2 leafEquiv simOT2R H uDist) D ≤
      (∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal *
        ∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑ j : Fin t,
                (∑ rj : Fin dDelta → F,
                  ot1.corruptReceiverAdvantage simOT1R (otMul2BasisPairs bd.pow2 Δ rj)
                    (bd.bits (uBase j))
                    (revGilboaToOTRecvDist bd.pow2 ot1 simOT1R Δ (fun k => bd.bits (uBase k))
                      (revSvToLayer1SenderDist G2 leafEquiv ot2 H α D) j rj)) /
                  Fintype.card (Fin dDelta → F)) +
      (∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal *
        ∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑' vBase : Fin t → F, ((PMF.uniformOfFintype (Fin t → F)) vBase).toNNReal *
                ∑' gViewS : RevGilboaSenderView dDelta t F TrR1,
                  ((ProbComp.eval (revGilboaSenderSim simOT1R (fun k => bd.bits (uBase k))
                    vBase)) gViewS).toNNReal *
                    ∑ j : Fin t,
                      ((∑ s : BitString κ,
                          ot2.corruptReceiverAdvantage simOT2R (spvoleLevelSums G2 dPprf s)
                            (fun l => !(α j l))
                            (svToLayer2OTRecvDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase
                              (fun i => uBase i * Δ + vBase i)
                              (fun r => D (r.1, ⟨gViewS, r.2⟩)) j s)) /
                        Fintype.card (BitString κ) +
                      Game.advantage
                        ((pprfRealDist G2 (α j)).bind fun p =>
                          ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase
                            vBase (fun i => uBase i * Δ + vBase i)
                            (fun r => D (r.1, ⟨gViewS, r.2⟩)) j p))
                        ((pprfIdealDist G2 (α j)).bind fun p =>
                          ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase
                            vBase (fun i => uBase i * Δ + vBase i)
                            (fun r => D (r.1, ⟨gViewS, r.2⟩)) j p)))) := by
  let hyb1 : Game := ProbComp.eval do
    let Δ ← ProbComp.uniform F
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let vBase ← ProbComp.uniform (Fin t → F)
    let gViewS ← revGilboaSenderSim simOT1R (fun j => bd.bits (uBase j)) vBase
    revSvToLayer1SenderDist G2 leafEquiv ot2 H α D
      (gViewS, voleSample (fun j => toDelta bd.pow2 (bd.bits (uBase j))) vBase Δ)
  unfold fsVoleCorruptSenderAdvantage
  rw [revSilentVole_fsSender_eval_real_eq, ← revSilentVole_fsSender_eval_ideal_eq]
  refine (Game.advantage_triangle _ hyb1 _).trans (add_le_add ?_ ?_)
  · conv_lhs => simp only [hyb1, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) _ _ _ fun Δ =>
      advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) _ _ _ fun α =>
        advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) _ _ _ fun uBase =>
          ⟨by
            have h := revGilboaBaseVole_corruptSenderAdvantage_le bd.pow2 ot1 simOT1R Δ
              (fun k => bd.bits (uBase k)) (revSvToLayer1SenderDist G2 leafEquiv ot2 H α D)
            conv_lhs at h => simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
            exact h,
            sum_fin_le _ 1 fun _ => avg_le_one_of_le_one _ fun _ =>
              Game.advantage_le_one _ _⟩).1
  · dsimp only [hyb1]
    rw [revSilentVole_fsSender_eval_hyb1_eq]
    conv_lhs => simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 2) _ _ _ fun Δ =>
      advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 2) _ _ _ fun α =>
        advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 2) _ _ _ fun uBase =>
          advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 2) _ _ _ fun vBase =>
            advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 2) _ _ _ fun gViewS =>
              ⟨by
                have h := svSender_multiTree_advantage_le G2 leafEquiv ot2 simOT2R H Δ α uBase
                  vBase (fun i => uBase i * Δ + vBase i) (fun _ => rfl)
                  (fun r => D (r.1, ⟨gViewS, r.2⟩))
                rwa [ProbComp.eval_bind, ProbComp.eval_bind] at h,
              sum_fin_le _ 2 fun _ =>
                (add_le_add (avg_le_one_of_le_one _ fun _ => Game.advantage_le_one _ _)
                  (Game.advantage_le_one _ _)).trans_eq (by norm_num)⟩).1

/-- **Concrete Semi-Honest `F_sVOLE` Corrupted VOLE-Receiver Security Bound (Reverse-Gilboa
Silent-VOLE):** over **any finite commutative ring `F`** (`[NeZero dDelta]`) and arbitrary leaf map
`leaf : BitString κ → F` (no `CharP F 2`, no `leafEquiv`, and no `Δ ≠ 0` exclusion), under
declared-transcript / declared-state `BaseOTScheme` semantics, bounds
`fsVoleCorruptReceiverAdvantage` against `revSilentVoleFsReceiverSim` by the expectation over all
`Δ : F` (including `Δ = 0`) of Layer-1 OT1-sender advantage (`revSvToLayer1RecvDist`), Layer-2
OT2-sender advantage (`svToLayer2OTSenderDist`), and Layer-3 regular-noise ring dual-LPN advantage
(`ringDualLPNReal` vs `ringDualLPNIdeal` on `revSvToRingDualLPNDist`), with zero PRG1, PRG2, or
`|F|⁻¹` loss. -/
theorem revSilentVole_fsVoleCorruptReceiverAdvantage_le [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) :
    fsVoleCorruptReceiverAdvantage
        (revSilentVoleRealization bd ot1 G2 leaf ot2 H uDist)
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S H) D ≤
      ∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal *
        ((∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑ j : Fin t,
                (∑ rj : Fin dDelta → F,
                  ot1.corruptSenderAdvantage simOT1S (otMul2BasisPairs bd.pow2 Δ rj)
                    (bd.bits (uBase j))
                    (revGilboaToOTSenderDist bd.pow2 ot1 simOT1S Δ (fun k => bd.bits (uBase k))
                      (revSvToLayer1RecvDist G2 leaf ot2 H α D) j rj)) /
                  Fintype.card (Fin dDelta → F)) +
        (∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑' wBase : Fin t → F, ((PMF.uniformOfFintype (Fin t → F)) wBase).toNNReal *
                ∑' gViewR : RevGilboaReceiverView dDelta t F TrS1,
                  ((ProbComp.eval (revGilboaReceiverSim bd.pow2 simOT1S Δ wBase)) gViewR).toNNReal *
                    ∑ j : Fin t,
                      (∑ s : BitString κ,
                        ot2.corruptSenderAdvantage simOT2S (spvoleLevelSums G2 dPprf s)
                          (fun l => !(α j l))
                          (svToLayer2OTSenderDist G2 leaf ot2 simOT2S H Δ α uBase
                            (fun i => wBase i - uBase i * Δ) wBase
                            (fun r => D (r.1, ⟨gViewR, r.2⟩)) j s)) /
                        Fintype.card (BitString κ)) +
        Game.advantage
          (ringDualLPNReal H uDist (revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ))
          (ringDualLPNIdeal m (revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ))) := by
  unfold fsVoleCorruptReceiverAdvantage
  rw [revSilentVole_fsRecv_eval_real_eq, revSilentVole_fsRecv_eval_ideal_eq]
  refine (advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1 + (t : ℝ≥0) * 1 + 1) _ _ _ fun Δ => ?_).1
  let hyb1 : Game := ProbComp.eval do
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let wBase ← ProbComp.uniform (Fin t → F)
    let gViewR ← revGilboaReceiverSim bd.pow2 simOT1S Δ wBase
    let u : Fin t → F := fun j => toDelta bd.pow2 (bd.bits (uBase j))
    revSvToLayer1RecvDist G2 leaf ot2 H α D (⟨u, fun j => wBase j - u j * Δ, Δ, wBase⟩, gViewR)
  let hyb2 : Game :=
    ringDualLPNReal H uDist (revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ)
  have h1 := advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1)
    (PMF.uniformOfFintype (Fin t → BitString dPprf)) _ _ fun α =>
    advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) (ProbComp.eval uDist) _ _ fun uBase =>
      ⟨by
        have h := revGilboaBaseVole_corruptReceiverAdvantage_le bd.pow2 ot1 simOT1S Δ
          (fun k => bd.bits (uBase k)) (revSvToLayer1RecvDist G2 leaf ot2 H α D)
        conv_lhs at h => simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
        exact h,
      sum_fin_le _ 1 fun _ => avg_le_one_of_le_one _ fun _ => Game.advantage_le_one _ _⟩
  have h2 := advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1)
    (PMF.uniformOfFintype (Fin t → BitString dPprf)) _ _ fun α =>
    advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) (ProbComp.eval uDist) _ _ fun uBase =>
      advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1) (PMF.uniformOfFintype (Fin t → F)) _ _
        fun wBase => advantage_bind_le_tsum_step (B := (t : ℝ≥0) * 1)
          (ProbComp.eval (revGilboaReceiverSim bd.pow2 simOT1S Δ wBase)) _ _ fun gViewR =>
          ⟨by
            have h := svRecv_multiTree_advantage_le G2 leaf ot2 simOT2S H Δ α uBase
              (fun i => wBase i - uBase i * Δ) wBase (fun _ => by ring)
              (fun r => D (r.1, ⟨gViewR, r.2⟩))
            rwa [ProbComp.eval_bind, ProbComp.eval_bind] at h,
          sum_fin_le _ 1 fun _ => avg_le_one_of_le_one _ fun _ => Game.advantage_le_one _ _⟩
  refine ⟨?_, add_le_add (add_le_add h1.2 h2.2) (Game.advantage_le_one _ _)⟩
  game_trans [hyb1, hyb2] using [_, _, le_rfl]
  · refine (le_of_eq ?_).trans h1.1
    dsimp only [hyb1]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  · refine (le_of_eq ?_).trans h2.1
    dsimp only [hyb1, hyb2, ringDualLPNReal]
    rw [revSilentVole_fsRecv_eval_hyb1_eq, ← revSilentVole_fsRecv_eval_hyb2_eq]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  · exact le_rfl

/-- **Statistical (`CloseTo`) `F_sVOLE` Corrupted VOLE-Receiver Security Bound (Reverse-Gilboa
Silent-VOLE):** specializes `revSilentVole_fsVoleCorruptReceiverAdvantage_le` to caller-supplied
total-variation bounds `εOT1`, `εOT2`, `εLPN` on Layer-1/Layer-2 OT-sender privacy and
regular-noise ring dual-LPN (satisfiable statistically in the non-compressive / high-entropy
regime, e.g., `t ≥ m`). -/
theorem revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => H *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin m → F)) εLPN)
    (D : VOLECorrelation F m ×
      RevSilentVOLEReceiverTrace dDelta t κ F TrS1 TrS2 → ProbComp Bool) :
    fsVoleCorruptReceiverAdvantage
        (revSilentVoleRealization bd ot1 G2 leaf ot2 H uDist)
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S H) D ≤
      (t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN := by
  have hTsum {α : Type} (p : PMF α) {f : α → ℝ≥0} {B : ℝ≥0} (h : ∀ a, f a ≤ B) :
      ∑' a, (p a).toNNReal * f a ≤ B :=
    (advantage_bind_le_tsum_step p (fun _ => PMF.pure false) (fun _ => PMF.pure false)
      fun a => ⟨by simp, h a⟩).2
  have hOT {d : ℕ} {Msg TrS TrR : Type} {ot : BaseOTScheme d Msg TrS TrR}
      {simS : (Fin d → Bool → Msg) → ProbComp TrS} {m : Fin d → Bool → Msg} {γ : Fin d → Bool}
      {ε : ℝ≥0}
      (h : CloseTo
        ((ProbComp.eval (ot.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
        ((ProbComp.eval (simS m)).map fun trS => (trS, fun i => m i (γ i))) ε)
      (D' : TrS × (Fin d → Msg) → ProbComp Bool) : ot.corruptSenderAdvantage simS m γ D' ≤ ε := by
    simpa only [BaseOTScheme.corruptSenderAdvantage, pmf_norm, PMF.bind_map] using
      Game.advantage_bind_le_of_closeTo h fun x => ProbComp.eval (D' x)
  refine (revSilentVole_fsVoleCorruptReceiverAdvantage_le bd ot1 simOT1S G2 leaf ot2 simOT2S H
      uDist D).trans ?_
  refine hTsum _ fun Δ => add_le_add (add_le_add
    (hTsum _ fun _ => hTsum _ fun _ => sum_fin_le _ εOT1 fun _ =>
      avg_le_of_le _ εOT1 fun _ => hOT (hOT1 _ _) _)
    (hTsum _ fun _ => hTsum _ fun _ => hTsum _ fun _ => hTsum _ fun _ =>
      sum_fin_le _ εOT2 fun _ => avg_le_of_le _ εOT2 fun _ => hOT (hOT2 _ _) _)) ?_
  simpa only [ringDualLPNReal, ringDualLPNIdeal, pmf_norm, ProbComp.eval_uniform,
    PMF.bind_map] using Game.advantage_bind_le_of_closeTo hLPN fun x =>
    ProbComp.eval (revSvToRingDualLPNDist bd simOT1S G2 leaf simOT2S H D Δ x)

end ReverseHybrids

end ConcreteReductions

/-! ## 4. Concrete Non-Characteristic-2 Witnesses (`ZMod 5` and `ZMod 4`) -/

section Witnesses

private def witnessBlockTrueH (R : Type) [Zero R] [One R] : Matrix (Fin 2) (Fin (2 * 2 ^ 1)) R :=
  fun i idx =>
    let p := (blockIndexEquiv 2 1).symm idx
    if p.1 = i ∧ p.2 ⟨0, Nat.zero_lt_one⟩ = true then 1 else 0

private noncomputable def witnessFailOT2 : BaseOTScheme 1 (BitString 1) Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 4)
    return ⟨(), fun i => if b = 0 then fun k => !(m i (γ i) k) else m i (γ i), ()⟩
  failProb := 1 / 4
  correct m γ := by
    rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

private def witnessZMod4LeafEquiv : BitString 2 ≃ ZMod 4 where
  toFun s := toDelta (RingBitDecomp.ofZMod (q := 4) (d := 2) (by decide)).pow2 s
  invFun x := (RingBitDecomp.ofZMod (q := 4) (d := 2) (by decide)).bits x
  left_inv s := by
    funext i
    have hs : s = ![s 0, s 1] := funext fun j => by fin_cases j <;> rfl
    cases h0 : s 0 <;> cases h1 : s 1 <;> rw [hs, h0, h1] <;> fin_cases i <;> decide
  right_inv x := (RingBitDecomp.ofZMod (q := 4) (d := 2) (by decide)).sum_bits x

/-- Concrete Witness 1 over non-characteristic-2 `ZMod 5` (`dDelta = 3`): exercises
`revSilentVoleRealization_valid_fail_le` with genuinely failing `ot2` (`0 < badProb ≤ 1 / 2`),
`revSilentVoleExec_u_before_flight1`, and `revSilentVole_fsVoleCorruptReceiverAdvantage_le` (exact
advantage `0`, including `Δ = 0`). -/
private example :
    let bd5 : RingBitDecomp (ZMod 5) 3 := RingBitDecomp.ofZMod (by decide)
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leaf5 : BitString 1 → ZMod 5 := fun s => if s 0 then 1 else 0
    let ot1 : BaseOTScheme 3 (ZMod 5) Unit Unit := idealBaseOTScheme 3 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let uDist : ProbComp (Fin 2 → ZMod 5) := ProbComp.uniform (Fin 2 → ZMod 5)
    let badProb := (ProbComp.eval
      (revSilentVoleRealization bd5 ot1 G2 leaf5 witnessFailOT2
        (witnessBlockTrueH (ZMod 5)) uDist).exec).toOuterMeasure {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ Δ α γ out, out ∈ (ProbComp.eval (revSilentVoleExec bd5.pow2 ot1 G2 leaf5 ot2
        (blockSumMatrix (ZMod 5) 2 1) Δ α γ)).support →
      out.corr.u = blockSumMatrix (ZMod 5) 2 1 *ᵥ
        regularSparseVec α (fun j => toDelta bd5.pow2 (γ j))) ∧
    (∀ D, fsVoleCorruptReceiverAdvantage
        (revSilentVoleRealization bd5 ot1 G2 leaf5 ot2
          (blockSumMatrix (ZMod 5) 2 1) uDist)
        (revSilentVoleFsReceiverSim bd5 (fun _ => pure ()) G2 leaf5
          (fun _ => pure ()) (blockSumMatrix (ZMod 5) 2 1)) D = 0) := by
  intro bd5 G2 leaf5 ot1 ot2 uDist badProb
  refine ⟨⟨?_, ?_⟩, fun Δ α γ _ hout => revSilentVoleExec_u_before_flight1 _ ot1 G2 leaf5 ot2 _
      Δ α γ hout, fun D => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    let s0 : BitString 1 := fun _ => false
    let α0 : Fin 2 → BitString 1 := fun _ => s0
    let w0 : BitString 1 → ZMod 5 := fun x => leaf5 (GGM.evalBits G2 s0 x)
    let chBad : Fin 1 → BitString 1 := fun i k => !(spvoleLevelSums G2 1 s0 i true k)
    let vBad : BitString 1 → ZMod 5 :=
      spvoleSenderOut G2 leaf5 0 s0 chBad (0 - ∑ x : BitString 1, w0 x)
    let pBad : SPVOLEExecOut 1 1 (ZMod 5) Unit Unit :=
      ⟨w0, ⟨s0, 0, ()⟩, fun _ => 0, vBad, ⟨s0, 0, 0, chBad, (), 0 - ∑ x, w0 x, vBad⟩⟩
    refine ⟨⟨⟨witnessBlockTrueH (ZMod 5) *ᵥ regularSparseVec α0 0,
        witnessBlockTrueH (ZMod 5) *ᵥ packBlocks (fun _ => vBad), 0,
        witnessBlockTrueH (ZMod 5) *ᵥ packBlocks (fun _ => w0)⟩,
        ⟨⟨fun _ => bd5.bits 0, 0, fun _ => (), 0⟩, fun _ => pBad.senderView⟩,
        ⟨⟨0, 0, fun _ => (), 0⟩, fun _ => pBad.receiverView⟩⟩, ?_, ?_⟩
    · simp only [revSilentVoleRealization, revSilentVoleExec, revGilboaBaseVoleExec, ot1,
        idealBaseOTScheme, uDist, pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨0, trivial, α0, trivial, 0, trivial, 0, trivial, fun _ => ⟨(), 0, ()⟩, ?_,
        fun _ => pBad, ?_, ?_⟩
      · rw [ProbComp.mem_support_pi_iff]
        intro _
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
        ext i
        simp [otMul2BasisPairs, bd5, RingBitDecomp.ofZMod]
      · rw [ProbComp.mem_support_pi_iff]
        intro _
        simp only [spvoleExec, witnessFailOT2, pmf_norm, ProbComp.eval_uniform,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
        refine ⟨s0, trivial, 0, trivial, ?_⟩
        ext <;> simp [pBad, w0, vBad, chBad, s0, α0, revGilboaComputeW, revGilboaComputeV,
          bd5.sum_bits 0]
      · ext <;> simp [pBad, revGilboaComputeW, revGilboaComputeV, bd5.sum_bits 0, Pi.zero_def]
    · exact fun hv => absurd (hv 0) (by decide)
  · exact (revSilentVoleRealization_valid_fail_le bd5 ot1 G2 leaf5 witnessFailOT2
      (witnessBlockTrueH (ZMod 5)) uDist).trans_eq
      (congrArg ENNReal.ofNNReal (by norm_num [ot1, idealBaseOTScheme, witnessFailOT2]))
  · have hlpn (D') : Game.advantage (ringDualLPNReal (blockSumMatrix (ZMod 5) 2 1) uDist D')
        (ringDualLPNIdeal 2 D') = 0 := by
      simp only [ringDualLPNReal, ringDualLPNIdeal, uDist, pmf_norm, ProbComp.eval_uniform,
        blockSumMatrix_mulVec_regularSparseVec, PMF.bind_const, Game.advantage_self]
    refine le_antisymm ((revSilentVole_fsVoleCorruptReceiverAdvantage_le bd5 ot1
      (fun _ => pure ()) G2 leaf5 ot2 (fun _ => pure ()) (blockSumMatrix (ZMod 5) 2 1) uDist
      D).trans_eq ?_) zero_le
    simp only [ot1, ot2, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme, pure_bind,
      Game.advantage_self, hlpn, Finset.sum_const_zero, zero_div, add_zero, mul_zero, tsum_zero]

/-- Concrete Witness 2 over non-characteristic-2 `ZMod 4` (with zero divisors `2 * 2 = 0` and
dyadic `|ZMod 4| = 2 ^ 2`, `dDelta = 2`): exercises BOTH
`revSilentVole_fsVoleCorruptSenderAdvantage_le` (exact advantage `0` at `dPprf = 0`) and
`revSilentVole_fsVoleCorruptReceiverAdvantage_le` (exact advantage `0` at `dPprf = 1`). -/
private example :
    let bd4 : RingBitDecomp (ZMod 4) 2 := RingBitDecomp.ofZMod (by decide)
    let G2 : PRG.Generator (BitString 2) (BitString (2 * 2)) :=
      ⟨fun s i => s ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩⟩
    let ot1 : BaseOTScheme 2 (ZMod 4) Unit Unit := idealBaseOTScheme 2 () ()
    let ot2 : BaseOTScheme 1 (BitString 2) Unit Unit := idealBaseOTScheme 1 () ()
    let ot2Zero : BaseOTScheme 0 (BitString 2) Unit Unit := idealBaseOTScheme 0 () ()
    let uDist : ProbComp (Fin 2 → ZMod 4) := ProbComp.uniform (Fin 2 → ZMod 4)
    (2 : ZMod 4) * 2 = 0 ∧
    (∀ D, fsVoleCorruptSenderAdvantage
        (revSilentVoleRealization bd4 ot1 G2 witnessZMod4LeafEquiv ot2Zero
          (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 4)) uDist)
        (revSilentVoleFsSenderSim bd4 (fun _ _ => pure ()) G2 witnessZMod4LeafEquiv
          (fun _ _ => pure ()) (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 4)) uDist) D = 0) ∧
    (∀ D, fsVoleCorruptReceiverAdvantage
        (revSilentVoleRealization bd4 ot1 G2 witnessZMod4LeafEquiv ot2
          (blockSumMatrix (ZMod 4) 2 1) uDist)
        (revSilentVoleFsReceiverSim bd4 (fun _ => pure ()) G2 witnessZMod4LeafEquiv
          (fun _ => pure ()) (blockSumMatrix (ZMod 4) 2 1)) D = 0) := by
  intro bd4 G2 ot1 ot2 ot2Zero uDist
  refine ⟨by decide, fun D => ?_, fun D => ?_⟩
  · have h := revSilentVole_fsVoleCorruptSenderAdvantage_le bd4 ot1
      (fun _ _ => pure ()) G2 witnessZMod4LeafEquiv ot2Zero (fun _ _ => pure ())
      (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 4)) uDist D
    have hot1R : ∀ k γ D', ot1.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot1, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
    have hot2R : ∀ k γ D', ot2Zero.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2Zero, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
    have hpprf : ∀ α : BitString 0, pprfRealDist G2 α = pprfIdealDist G2 α := fun α => by
      simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
    simp only [hot1R, hot2R, hpprf, Game.advantage_self, Finset.sum_const_zero, zero_div,
      add_zero, mul_zero, tsum_zero] at h
    exact le_antisymm h zero_le
  · have h := revSilentVole_fsVoleCorruptReceiverAdvantage_le bd4 ot1
      (fun _ => pure ()) G2 witnessZMod4LeafEquiv ot2 (fun _ => pure ())
      (blockSumMatrix (ZMod 4) 2 1) uDist D
    have hot1S : ∀ k γ D', ot1.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot1, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
    have hot2S : ∀ k γ D', ot2.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
    have hlpn : ∀ D', Game.advantage (ringDualLPNReal (blockSumMatrix (ZMod 4) 2 1) uDist D')
        (ringDualLPNIdeal 2 D') = 0 := fun D' => by
      simp only [ringDualLPNReal, ringDualLPNIdeal, uDist, pmf_norm, ProbComp.eval_uniform]
      simp_rw [blockSumMatrix_mulVec_regularSparseVec]
      simp [PMF.bind_const]
    simp only [hot1S, hot2S, hlpn, Finset.sum_const_zero, zero_div, add_zero, mul_zero,
      tsum_zero] at h
    exact le_antisymm h zero_le

end Witnesses

end Cslib.Crypto.Protocols.VOLE
