/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.ForwardSecurity
public import CslibFrontier.Crypto.Protocols.VOLE.Realization
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Basic
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Concrete 3-Layer Forward Silent-VOLE Realizing `F_sVOLE`

Composes three concrete VOLE layers into a transcript-emitting `VOLERealization` of silent VOLE
(`F_sVOLE`) over any finite characteristic-2 commutative ring `F` (`[CharP F 2]`; corrupted-sender
security additionally requires a leaf bijection `leafEquiv : BitString κ ≃ F`, forcing dyadic
cardinality `|F| = 2 ^ κ`) ([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]), matching
the canonical party roles of `CslibFrontier/Crypto/Protocols/VOLE/Basic.lean` (`w = u * Δ + v`)
and reusing `RingBitDecomp`, `ringDualLPNReal`/`ringDualLPNIdeal`, and the shared Layer-2
multi-tree SPVOLE reductions from `CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/Basic.lean`:

1. **Layer 1 (Forward Gilboa Base-VOLE):** runs `gilboaBaseVoleExec` on `bd.bits Δ` and `uBase`
   to produce a length-`t` base correlation `(uBase, vBase, Δ, wBase)` and Layer-1 views.
2. **Layer 2 (`t`-parallel interactive SPVOLE):** runs `t` independent `spvoleExec` trees of depth
   `dPprf` using `(wBase i, α i, uBase i, vBase i)` to expand the base correlation into `t`
   single-point VOLE tables of length `2 ^ dPprf`.
3. **Layer 3 (Linear matrix compression):** packs the `t` tables via `regularSparseVec` and
   `packBlocks` and multiplies by a public parity-check matrix
   `H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F` to obtain a length-`m` `VOLECorrelation F m`.

Because Layer 2 depends only on Layer 1's produced correlation `g.corr`, ordering the security
hybrids **Layer 1 first, then Layer 2, then Layer 3** avoids extra `failProb` peels:

* **General-`failProb` correctness (`silentVoleExec_correct_prob`,
  `silentVoleRealization_valid_fail_le`):** correlation validity fails with probability at most
  `ot1.failProb + t * ot2.failProb`, and holds on every supported outcome when both OT failure
  probabilities vanish (`silentVoleExec_correct`).
* **Corrupted VOLE Sender (`silentVole_fsVoleCorruptSenderAdvantage_le`):** over `[CharP F 2]`
  with `leafEquiv : BitString κ ≃ F` (`|F| = 2 ^ κ`), reduces `F_sVOLE` corrupted-sender
  indistinguishability against `silentVoleFsSenderSim` to Layer-1 OT1-sender security
  (`svToLayer1SenderDist`), Layer-2 OT2-receiver security (`svToLayer2OTRecvDist`), and Layer-2
  selective GGM PPRF security (`svToLayer2PPRFDist`), with zero dual-LPN, PRG1, or `|F|⁻¹` loss.
* **Corrupted VOLE Receiver (`silentVole_fsVoleCorruptReceiverAdvantage_le`):** over `[CharP F 2]`,
  reduces `F_sVOLE` corrupted-receiver indistinguishability against `silentVoleFsReceiverSim` to
  the `Δ = 0` event (`|F|⁻¹`), Layer-1 OT1-receiver and PRG1 security (`svToLayer1RecvDist`),
  Layer-2 OT2-sender security (`svToLayer2OTSenderDist`), and regular-noise ring dual-LPN
  (`ringDualLPNReal` vs `ringDualLPNIdeal` on `svToRingDualLPNDist`), with zero Layer-2 PPRF loss.

Original 3-layer formalization grounded in [BoyleCouteauGilboaIshaiKohlScholl2019] and
[BoyleCGIKS2019]; it does not state a specific numbered theorem of either paper.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.SilentVOLESenderTrace`,
  `Cslib.Crypto.Protocols.VOLE.SilentVOLEReceiverTrace`,
  `Cslib.Crypto.Protocols.VOLE.SilentVOLEExecOut`: named trace and execution output records.
* `Cslib.Crypto.Protocols.VOLE.silentVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.silentVoleRealization`,
  `Cslib.Crypto.Protocols.VOLE.silentVoleFsSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.silentVoleFsReceiverSim`: 3-layer Forward Silent-VOLE execution,
  `VOLERealization`, and `F_sVOLE` corrupted-sender / corrupted-receiver simulators.
* `Cslib.Crypto.Protocols.VOLE.svToLayer1SenderDist`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer1RecvDist`,
  `Cslib.Crypto.Protocols.VOLE.svToRingDualLPNDist`: explicit concrete Layer-1 and Layer-3
  reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.RingBitDecomp.exists_true_of_ne_zero`: every nonzero ring element
  has an active bit in any `RingBitDecomp`.
* `Cslib.Crypto.Protocols.VOLE.silentVoleExec_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.silentVoleExec_correct`,
  `Cslib.Crypto.Protocols.VOLE.silentVoleRealization_valid_fail_le`: general-`failProb` and
  support correctness of Forward Silent-VOLE.
* `Cslib.Crypto.Protocols.VOLE.silentVole_fsSender_eval_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsSender_eval_hyb1_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsSender_eval_ideal_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsRecv_eval_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsRecv_eval_hyb1_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsRecv_eval_hyb2_eq`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsRecv_eval_ideal_eq`: intermediate hybrid game
  identities reused by the uniform strict-PPT layer.
* `Cslib.Crypto.Protocols.VOLE.silentVole_fsVoleCorruptSenderAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_fsVoleCorruptReceiverAdvantage_le`: concrete `F_sVOLE`
  corrupted-sender and corrupted-receiver security bounds for Forward Silent-VOLE.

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

/-! ## 1. Active-Bit Lemma, Traces, and Protocol Execution -/

section CoreDefinitions

/-- Every nonzero element `x ≠ 0` has at least one `true` bit in any `RingBitDecomp`. -/
theorem RingBitDecomp.exists_true_of_ne_zero {F : Type} [AddCommMonoid F] {d : ℕ}
    (bd : RingBitDecomp F d) {x : F} (hx : x ≠ 0) :
    ∃ i : Fin d, bd.bits x i = true := by
  by_contra hall
  push Not at hall
  apply hx
  rw [← bd.sum_bits x]
  simp [toDelta, hall]

/-- Corrupted VOLE-Sender trace for 3-layer Forward Silent-VOLE: Layer-1 Gilboa sender view and
`t` Layer-2 SPVOLE sender views. -/
@[ext] structure SilentVOLESenderTrace (dDelta dPprf t κ : ℕ) (F Seed1 TrS1 TrR2 : Type) where
  /-- Layer-1 Forward-Gilboa VOLE-Sender view. -/
  gilboa : GilboaSenderView dDelta t F Seed1 TrS1
  /-- Layer-2 `t`-tree SPVOLE VOLE-Sender views. -/
  spvole : Fin t → SPVOLESenderView κ dPprf F TrR2
  deriving DecidableEq

/-- Corrupted VOLE-Receiver trace for 3-layer Forward Silent-VOLE: Layer-1 Gilboa receiver view
and `t` Layer-2 SPVOLE receiver views. -/
@[ext] structure SilentVOLEReceiverTrace (dDelta t κ : ℕ) (F Seed1 TrR1 TrS2 : Type) where
  /-- Layer-1 Forward-Gilboa VOLE-Receiver view. -/
  gilboa : GilboaReceiverView dDelta t F Seed1 TrR1
  /-- Layer-2 `t`-tree SPVOLE VOLE-Receiver views. -/
  spvole : Fin t → SPVOLEReceiverView κ F TrS2
  deriving DecidableEq

/-- Joint execution output of 3-layer Forward Silent-VOLE: compressed length-`m` correlation plus
Layer-1 and Layer-2 execution outputs. -/
@[ext] structure SilentVOLEExecOut (dDelta dPprf t m κ : ℕ)
    (F Seed1 TrS1 TrR1 TrS2 TrR2 : Type) where
  /-- Compressed length-`m` VOLE correlation. -/
  corr : VOLECorrelation F m
  /-- Layer-1 Forward-Gilboa Base-VOLE execution output. -/
  gilboaOut : GilboaExecOut dDelta t F Seed1 TrS1 TrR1
  /-- Layer-2 `t` parallel SPVOLE execution outputs. -/
  spvoleOuts : Fin t → SPVOLEExecOut κ dPprf F TrS2 TrR2
  deriving DecidableEq

variable {F Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] {dDelta dPprf t m κ : ℕ}

/-- 3-layer Forward Silent-VOLE execution given `(δ, α, uBase)`: runs Layer-1 Forward Gilboa
Base-VOLE, expands into `t` parallel interactive SPVOLE trees, and compresses via `H`. -/
@[expose] noncomputable def silentVoleExec [Fintype Seed1] [Nonempty Seed1]
    (pow2 : Fin dDelta → F) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (δ : Fin dDelta → Bool) (α : Fin t → BitString dPprf) (uBase : Fin t → F) :
    ProbComp (SilentVOLEExecOut dDelta dPprf t m κ F Seed1 TrS1 TrR1 TrS2 TrR2) := do
  let g ← gilboaBaseVoleExec pow2 G1 ot1 δ uBase
  let pOuts ← OracleComp.pi fun i =>
    spvoleExec G2 leaf ot2 (g.corr.w i) (α i) (g.corr.u i) (g.corr.v i)
  let corr : VOLECorrelation F m :=
    ⟨H *ᵥ regularSparseVec α g.corr.u,
      H *ᵥ packBlocks (fun i => (pOuts i).v),
      g.corr.delta,
      H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
  return ⟨corr, g, pOuts⟩

/-- Transcript-emitting `VOLERealization` for 3-layer Forward Silent-VOLE sampling uniform `Δ`,
uniform regular indices `α`, and base weights `uBase ← uDist`. -/
@[expose] noncomputable def silentVoleRealization [Fintype F] [Fintype Seed1]
    [Nonempty Seed1] (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    VOLERealization F m (SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2)
      (SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2) where
  exec := do
    let Δ ← ProbComp.uniform F
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let out ← silentVoleExec bd.pow2 G1 ot1 G2 leaf ot2 H (bd.bits Δ) α uBase
    return ⟨out.corr,
      ⟨out.gilboaOut.senderView, fun i => (out.spvoleOuts i).senderView⟩,
      ⟨out.gilboaOut.receiverView, fun i => (out.spvoleOuts i).receiverView⟩⟩

/-- Corrupted VOLE-Sender `F_sVOLE` simulator for 3-layer Forward Silent-VOLE: samples `(α, uBase)`
and runs `gilboaSenderSim` followed by `t` independent `spvoleSenderSim` calls, compressing `(u, v)`
via `H` with no dependence on `Δ`. -/
@[expose] noncomputable def silentVoleFsSenderSim [Fintype F] [Fintype Seed1] [Nonempty Seed1]
    (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1S : (Fin dDelta → Bool → Seed1) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    ProbComp (VOLESenderSimOut F m
      (SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2)) := do
  let α ← ProbComp.uniform (Fin t → BitString dPprf)
  let uBase ← uDist
  let gViewS ← gilboaSenderSim G1 simOT1S uBase
  let pViewsS ← OracleComp.pi fun i =>
    spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (gViewS.v i)
  return ⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (pViewsS i).v),
    ⟨gViewS, pViewsS⟩⟩

/-- Corrupted VOLE-Receiver `F_sVOLE` simulator for 3-layer Forward Silent-VOLE: samples uniform
`wBase`, runs `gilboaReceiverSim` and `t` independent `spvoleReceiverSim` calls, and compresses
the resulting GGM leaf tags via `H` with no dependence on `(α, uBase)`. -/
@[expose] noncomputable def silentVoleFsReceiverSim [Fintype F] [Fintype Seed1]
    [Nonempty Seed1] (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F) :
    ProbComp (VOLEReceiverSimOut F m
      (SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2)) := do
  let wBase ← ProbComp.uniform (Fin t → F)
  let gViewR ← gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase
  let pViewsR ← OracleComp.pi fun i => spvoleReceiverSim G2 simOT2S (wBase i)
  let w := H *ᵥ packBlocks fun i x => leaf (GGM.evalBits G2 (pViewsR i).rootSeed x)
  return ⟨w, ⟨gViewR, pViewsR⟩⟩

end CoreDefinitions

/-! ## 2. General-`failProb` Correctness -/

section Correctness

variable {F Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] [CharP F 2]
  [Fintype Seed1] [Nonempty Seed1] {dDelta dPprf t m κ : ℕ}

private theorem silentVoleExec_correct_prob_ennreal (pow2 : Fin dDelta → F)
    (G1 : PRG.Generator Seed1 (Fin t → F)) (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (δ : Fin dDelta → Bool) (α : Fin t → BitString dPprf) (uBase : Fin t → F) :
    (ProbComp.eval (silentVoleExec pow2 G1 ot1 G2 leaf ot2 H δ α uBase)).toOuterMeasure
        {out | ¬out.corr.Valid} ≤
      (ot1.failProb : ℝ≥0∞) + (t : ℝ≥0∞) * (ot2.failProb : ℝ≥0∞) := by
  simp only [silentVoleExec, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.toOuterMeasure_bind_failure_le _ _
      {g : GilboaExecOut dDelta t F Seed1 TrS1 TrR1 | g.corr.Valid}
      {out : SilentVOLEExecOut dDelta dPprf t m κ F Seed1 TrS1 TrR1 TrS2 TrR2 | ¬out.corr.Valid}
      ((t : ℝ≥0∞) * (ot2.failProb : ℝ≥0∞)) fun g _ hg => ?_).trans ?_
  · let f : Fin t → ProbComp (SPVOLEExecOut κ dPprf F TrS2 TrR2) :=
      fun i => spvoleExec G2 leaf ot2 (g.corr.w i) (α i) (g.corr.u i) (g.corr.v i)
    let badI (i : Fin t) : Set (SPVOLEExecOut κ dPprf F TrS2 TrR2) :=
      {out | ∃ x, out.w x ≠ (if x = α i then g.corr.u i else 0) * g.corr.delta + out.v x}
    have hsub :
        (fun pOuts : Fin t → SPVOLEExecOut κ dPprf F TrS2 TrR2 =>
          (⟨⟨H *ᵥ regularSparseVec α g.corr.u, H *ᵥ packBlocks (fun i => (pOuts i).v),
              g.corr.delta, H *ᵥ packBlocks (fun i => (pOuts i).w)⟩, g, pOuts⟩ :
            SilentVOLEExecOut dDelta dPprf t m κ F Seed1 TrS1 TrR1 TrS2 TrR2)) ⁻¹'
          {out | ¬out.corr.Valid} ⊆
        ⋃ i : Fin t, (fun pOuts : Fin t → SPVOLEExecOut κ dPprf F TrS2 TrR2 => pOuts i) ⁻¹'
          badI i := by
      intro pOuts hbad
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_preimage, badI, Set.mem_ofPred_eq, not_exists,
        not_not] at hnone
      exact hbad (silentVole_compress_valid H g.corr.delta α g.corr.u hnone)
    change ((ProbComp.eval (OracleComp.pi f)).map _).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (g := fun _ : Fin t => (ot2.failProb : ℝ≥0∞)) fun i _ => ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← PMF.toOuterMeasure_map_apply, ProbComp.eval_pi_eq_piFin, PMF.piFin_map_eval]
    have heq : (ProbComp.eval (f i)).toOuterMeasure (badI i) =
        (ProbComp.eval (f i)).toOuterMeasure
          {out | ∃ x, out.w x ≠ out.u x * g.corr.delta + out.v x} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun out => ?_
      by_cases hmem : out ∈ (ProbComp.eval (f i)).support
      · have hu : out.u = fun x => if x = α i then g.corr.u i else 0 := by
          supp_cases hmem [f, spvoleExec] with ⟨_, _, _, rfl⟩
          rfl
        by_cases h1 : out ∈ badI i
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (by simpa [badI, hu] using h1)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (by simpa [badI, hu] using h1)]
      · have h0 : (ProbComp.eval (f i)) out = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [Set.indicator, h0]
    rw [heq]
    exact spvoleExec_correct_prob G2 leaf ot2 (hg i) (α i)
  · exact add_le_add (gilboaBaseVole_correct_prob pow2 G1 ot1 δ uBase) le_rfl

/-- **3-Layer Forward Silent-VOLE Correctness (general `failProb`):** `out.corr.Valid` fails with
probability at most `ot1.failProb + t * ot2.failProb`. -/
theorem silentVoleExec_correct_prob (pow2 : Fin dDelta → F)
    (G1 : PRG.Generator Seed1 (Fin t → F)) (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (δ : Fin dDelta → Bool) (α : Fin t → BitString dPprf) (uBase : Fin t → F) :
    ((ProbComp.eval (silentVoleExec pow2 G1 ot1 G2 leaf ot2 H δ α uBase)).toOuterMeasure
        {out | ¬out.corr.Valid}).toNNReal ≤
      ot1.failProb + t * ot2.failProb := by
  ennreal_to_nnreal using silentVoleExec_correct_prob_ennreal pow2 G1 ot1 G2 leaf ot2 H δ α uBase

/-- **3-Layer Forward Silent-VOLE Support Correctness (`failProb = 0`):** every supported execution
produces a valid length-`m` `VOLECorrelation F m`. -/
theorem silentVoleExec_correct (pow2 : Fin dDelta → F)
    (G1 : PRG.Generator Seed1 (Fin t → F)) (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (h01 : ot1.failProb = 0) (G2 : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (leaf : BitString κ → F) (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (h02 : ot2.failProb = 0) (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (δ : Fin dDelta → Bool) (α : Fin t → BitString dPprf) (uBase : Fin t → F)
    {out : SilentVOLEExecOut dDelta dPprf t m κ F Seed1 TrS1 TrR1 TrS2 TrR2}
    (hout : out ∈ (ProbComp.eval (silentVoleExec pow2 G1 ot1 G2 leaf ot2 H δ α uBase)).support) :
    out.corr.Valid := by
  have hle := silentVoleExec_correct_prob_ennreal pow2 G1 ot1 G2 leaf ot2 H δ α uBase
  rw [h01, h02, ENNReal.coe_zero, mul_zero, add_zero, nonpos_iff_eq_zero,
    PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- **Realization Correctness (general `failProb`):** `(silentVoleRealization ...).exec` violates
`VOLECorrelation.Valid` with probability at most `ot1.failProb + t * ot2.failProb`. -/
theorem silentVoleRealization_valid_fail_le [Fintype F]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F)) :
    ((ProbComp.eval (silentVoleRealization bd G1 ot1 G2 leaf ot2 H uDist).exec).toOuterMeasure
        {out | ¬out.corr.Valid}).toNNReal ≤
      ot1.failProb + t * ot2.failProb := by
  have hle :
      (ProbComp.eval (silentVoleRealization bd G1 ot1 G2 leaf ot2 H uDist).exec).toOuterMeasure
        {out | ¬out.corr.Valid} ≤
      (ot1.failProb : ℝ≥0∞) + (t : ℝ≥0∞) * (ot2.failProb : ℝ≥0∞) := by
    simp only [silentVoleRealization, ProbComp.eval_bind, ProbComp.eval_pure]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun Δ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun α =>
        PMF.toOuterMeasure_bind_le _ _ _ fun uBase => ?_
    change ((ProbComp.eval (silentVoleExec bd.pow2 G1 ot1 G2 leaf ot2 H (bd.bits Δ) α uBase)).map
      _).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    exact silentVoleExec_correct_prob_ennreal bd.pow2 G1 ot1 G2 leaf ot2 H (bd.bits Δ) α uBase
  ennreal_to_nnreal using hle

end Correctness

/-! ## 3. Concrete Layer-1/3 Reductions, Hybrid Identities, and `F_sVOLE` Bounds -/

section ConcreteReductions

private theorem packBlocks_singlePoint_w_eq {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (Δ : F) (α : Fin t → BitString d)
    (uBase : Fin t → F) (v : Fin t → BitString d → F) :
    H *ᵥ packBlocks (fun i x => (if x = α i then uBase i else 0) * Δ + v i x) =
      fun k => (H *ᵥ regularSparseVec α uBase) k * Δ + (H *ᵥ packBlocks v) k :=
  funext (silentVole_compress_valid H Δ α uBase (fun _ _ => rfl))

private theorem packBlocks_singlePoint_v_eq {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (Δ : F) (α : Fin t → BitString d)
    (uBase : Fin t → F) (w : Fin t → BitString d → F) :
    H *ᵥ packBlocks (fun i x => w i x - (if x = α i then uBase i else 0) * Δ) =
      fun k => (H *ᵥ packBlocks w) k - (H *ᵥ regularSparseVec α uBase) k * Δ := by
  have hvalid := silentVole_compress_valid H Δ α uBase
    (v := fun i x => w i x - (if x = α i then uBase i else 0) * Δ) (w := w) (fun _ _ => by ring)
  funext k
  have hk := hvalid k
  dsimp only at hk
  linear_combination -hk

variable {F Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [CommRing F] {dDelta dPprf t m κ : ℕ}

/-- Layer-1 corrupted-sender reduction feeding Layer-1 `(gViewS, gCorr)` into `t` real Layer-2
`spvoleExec` trees and compressing via `H`. -/
@[expose] noncomputable def svToLayer1SenderDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (α : Fin t → BitString dPprf)
    (D : VOLECorrelation F m ×
      SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2 → ProbComp Bool) :
    GilboaSenderView dDelta t F Seed1 TrS1 × VOLECorrelation F t → ProbComp Bool :=
  fun (gViewS, gCorr) => do
    let pOuts ← OracleComp.pi fun i =>
      spvoleExec G2 leaf ot2 (gCorr.w i) (α i) (gCorr.u i) (gCorr.v i)
    let corr : VOLECorrelation F m :=
      ⟨H *ᵥ regularSparseVec α gCorr.u, H *ᵥ packBlocks (fun i => (pOuts i).v), gCorr.delta,
        H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
    D (corr, ⟨gViewS, fun i => (pOuts i).senderView⟩)

/-- Layer-1 corrupted-receiver reduction feeding Layer-1 `(gCorr, gViewR)` into `t` real Layer-2
`spvoleExec` trees and compressing via `H`. -/
@[expose] noncomputable def svToLayer1RecvDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (α : Fin t → BitString dPprf)
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) :
    VOLECorrelation F t × GilboaReceiverView dDelta t F Seed1 TrR1 → ProbComp Bool :=
  fun (gCorr, gViewR) => do
    let pOuts ← OracleComp.pi fun i =>
      spvoleExec G2 leaf ot2 (gCorr.w i) (α i) (gCorr.u i) (gCorr.v i)
    let corr : VOLECorrelation F m :=
      ⟨H *ᵥ regularSparseVec α gCorr.u, H *ᵥ packBlocks (fun i => (pOuts i).v), gCorr.delta,
        H *ᵥ packBlocks (fun i => (pOuts i).w)⟩
    D (corr, ⟨gViewR, fun i => (pOuts i).receiverView⟩)

/-- Layer-3 regular-noise ring dual-LPN distinguisher at fixed `Δ`: runs `silentVoleFsReceiverSim`
to generate `(w, trR)` and passes `(⟨uVec, w - uVec * Δ, Δ, w⟩, trR)` to `D`. -/
@[expose] noncomputable def svToRingDualLPNDist [Fintype F] [Fintype Seed1]
    [Nonempty Seed1] (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool)
    (Δ : F) (uVec : Fin m → F) : ProbComp Bool := do
  let simOut ← silentVoleFsReceiverSim bd G1 simOT1R G2 leaf simOT2S H Δ
  D (⟨uVec, fun k => simOut.w k - uVec k * Δ, Δ, simOut.w⟩, simOut.transcript)

/-! ### Intermediate hybrid equalities and main `F_sVOLE` concrete security bounds -/

section ForwardHybrids

variable [Fintype F] [Fintype Seed1] [Nonempty Seed1]

/-- Real corrupted-sender experiment factored through `svToLayer1SenderDist`. -/
theorem silentVole_fsSender_eval_real_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F)) (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let out ← (silentVoleRealization bd G1 ot1 G2 leaf ot2 H uDist).exec
        D (out.corr, out.senderTranscript)) =
      ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let g ← gilboaBaseVoleExec bd.pow2 G1 ot1 (bd.bits Δ) uBase
        svToLayer1SenderDist G2 leaf ot2 H α D (g.senderView, g.corr)) := by
  simp only [silentVoleRealization, silentVoleExec, svToLayer1SenderDist, pmf_norm]

/-- Hybrid 1 corrupted-sender identity equating Layer-1-simulated `svToLayer1SenderDist` with
`OracleComp.pi (svSenderTreeReal ...)` compressed by `svSenderCompress`. -/
theorem silentVole_fsSender_eval_hyb1_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1S : (Fin dDelta → Bool → Seed1) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let gViewS ← gilboaSenderSim G1 simOT1S uBase
        svToLayer1SenderDist G2 leaf ot2 H α D
          (gViewS, voleSample uBase gViewS.v (toDelta bd.pow2 (bd.bits Δ)))) =
      ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let gViewS ← gilboaSenderSim G1 simOT1S uBase
        let xs ← OracleComp.pi (svSenderTreeReal G2 leaf ot2 α uBase gViewS.v
          fun i => uBase i * Δ + gViewS.v i)
        let p := svSenderCompress H Δ α uBase xs
        D (p.1, ⟨gViewS, p.2⟩)) := by
  simp only [svToLayer1SenderDist, svSenderCompress, bd.sum_bits, voleSample, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun Δ => congrArg (PMF.bind _) (funext fun α =>
    congrArg (PMF.bind _) (funext fun uBase => congrArg (PMF.bind _) (funext fun gViewS => ?_))))
  have hpi :
      ProbComp.eval (OracleComp.pi (svSenderTreeReal G2 leaf ot2 α uBase gViewS.v
          fun i => uBase i * Δ + gViewS.v i)) =
        (ProbComp.eval (OracleComp.pi fun i =>
          spvoleExec G2 leaf ot2 (uBase i * Δ + gViewS.v i) (α i) (uBase i) (gViewS.v i))).map
          fun pOuts i => ((pOuts i).senderView, (pOuts i).w) := by
    rw [show svSenderTreeReal G2 leaf ot2 α uBase gViewS.v (fun i => uBase i * Δ + gViewS.v i) =
        fun i => (fun out => (out.senderView, out.w)) <$>
          spvoleExec G2 leaf ot2 (uBase i * Δ + gViewS.v i) (α i) (uBase i) (gViewS.v i) from
      funext fun i => by simp [svSenderTreeReal, bind_pure_comp]]
    exact ProbComp.eval_pi_map _ _
  rw [hpi, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun pOuts hpOuts => ?_
  rw [ProbComp.mem_support_pi_iff] at hpOuts
  have hv : (fun i => (pOuts i).senderView.v) = fun i => (pOuts i).v := funext fun i => by
    have hi := hpOuts i
    supp_cases hi [spvoleExec] with ⟨_, _, _, hEq⟩
    rw [hEq]
  simp [hv]

/-- Ideal corrupted-sender identity equating `OracleComp.pi (svSenderTreeSim ...)` compressed by
`svSenderCompress` with `fsVoleCorruptSenderIdeal F (silentVoleFsSenderSim ...) >>= D`. -/
theorem silentVole_fsSender_eval_ideal_eq (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1S : (Fin dDelta → Bool → Seed1) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2 → ProbComp Bool) :
    ProbComp.eval (do
        let Δ ← ProbComp.uniform F
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let gViewS ← gilboaSenderSim G1 simOT1S uBase
        let xs ← OracleComp.pi (svSenderTreeSim G2 leaf simOT2R Δ α uBase gViewS.v)
        let p := svSenderCompress H Δ α uBase xs
        D (p.1, ⟨gViewS, p.2⟩)) =
      ProbComp.eval (fsVoleCorruptSenderIdeal F
        (silentVoleFsSenderSim G1 simOT1S G2 leaf simOT2R H uDist) >>= D) := by
  have hpi (Δ : F) (α : Fin t → BitString dPprf) (uBase : Fin t → F)
      (gViewS : GilboaSenderView dDelta t F Seed1 TrS1) :
      ProbComp.eval (OracleComp.pi (svSenderTreeSim G2 leaf simOT2R Δ α uBase gViewS.v)) =
        (ProbComp.eval (OracleComp.pi fun i =>
          spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (gViewS.v i))).map
          fun pViewsS i => (pViewsS i,
            fun x => (if x = α i then uBase i else 0) * Δ + (pViewsS i).v x) := by
    rw [show svSenderTreeSim G2 leaf simOT2R Δ α uBase gViewS.v =
        fun i => (fun viewS => (viewS, fun x => (if x = α i then uBase i else 0) * Δ + viewS.v x))
          <$> spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (gViewS.v i) from
      funext fun i => by simp [svSenderTreeSim, bind_pure_comp]]
    exact ProbComp.eval_pi_map _ _
  simp only [fsVoleCorruptSenderIdeal, silentVoleFsSenderSim, svSenderCompress, pmf_norm, hpi,
    PMF.bind_map, Function.comp_def, packBlocks_singlePoint_w_eq, voleSample]
  pmf_swap

private theorem coe_tsum_pmf_toNNReal_mul {α : Type*} (p : PMF α) (f : α → ℝ≥0) (B : ℝ≥0)
    (hf : ∀ a, f a ≤ B) :
    ((∑' a, (p a).toNNReal * f a : ℝ≥0) : ℝ≥0∞) = ∑' a, p a * (f a : ℝ≥0∞) := by
  have hne : (∑' a, p a * (f a : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top ENNReal.coe_ne_top)
      ((tsum_le_tsum fun a => mul_le_mul_right (ENNReal.coe_le_coe.mpr (hf a)) _).trans_eq
        (by rw [ENNReal.tsum_mul_right, p.tsum_coe]))
  have hsum : Summable fun a => (p a).toNNReal * f a := by
    simpa only [Function.comp_def, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] using
      ENNReal.summable_toNNReal_of_tsum_ne_top hne
  rw [ENNReal.coe_tsum hsum]
  exact tsum_congr fun a => by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (p.apply_ne_top a)]

private theorem advantage_bind_le_tsum_step {α : Type*} (p : PMF α) (g₁ g₂ : α → Game)
    {f : α → ℝ≥0} {B : ℝ≥0}
    (h : ∀ a, Game.advantage (g₁ a) (g₂ a) ≤ f a ∧ f a ≤ B) :
    Game.advantage (p.bind g₁) (p.bind g₂) ≤ ∑' a, (p a).toNNReal * f a ∧
      ∑' a, (p a).toNNReal * f a ≤ B := by
  have hcoe := coe_tsum_pmf_toNNReal_mul p f B fun a => (h a).2
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.coe_le_coe, hcoe]
    exact (Game.coe_advantage_bind_le_tsum p g₁ g₂).trans
      (tsum_le_tsum fun a => mul_le_mul_right (ENNReal.coe_le_coe.mpr (h a).1) _)
  · rw [← ENNReal.coe_le_coe, hcoe]
    exact (tsum_le_tsum fun a => mul_le_mul_right (ENNReal.coe_le_coe.mpr (h a).2) _).trans_eq
      (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])

private theorem avg_le_one_of_le_one {α : Type*} [Fintype α] (f : α → ℝ≥0)
    (hf : ∀ a, f a ≤ 1) : (∑ a : α, f a) / Fintype.card α ≤ 1 :=
  div_le_one_of_le₀
    ((Finset.sum_le_card_nsmul Finset.univ f 1 fun a _ => hf a).trans_eq
      (by simp only [Finset.card_univ, nsmul_eq_mul, mul_one])) zero_le

private theorem corruptSender_le_one {d : ℕ} {M TrS TrR : Type} (ot : BaseOTScheme d M TrS TrR)
    (sim k δ D) : ot.corruptSenderAdvantage sim k δ D ≤ 1 := Game.advantage_le_one _ _

private theorem corruptRecv_le_one {d : ℕ} {M TrS TrR : Type} (ot : BaseOTScheme d M TrS TrR)
    (sim k δ D) : ot.corruptReceiverAdvantage sim k δ D ≤ 1 := Game.advantage_le_one _ _

/-- **Concrete `F_sVOLE` Corrupted VOLE-Sender Security Bound:** over any finite characteristic-2
commutative ring `F` (`[CharP F 2]`) with leaf bijection `leafEquiv : BitString κ ≃ F` (forcing
dyadic cardinality `|F| = 2 ^ κ`), bounds `fsVoleCorruptSenderAdvantage` against
`silentVoleFsSenderSim` by Layer-1 OT1-sender advantage (`svToLayer1SenderDist`), Layer-2
OT2-receiver advantage (`svToLayer2OTRecvDist`), and Layer-2 selective PPRF advantage
(`svToLayer2PPRFDist`), with zero dual-LPN, PRG1, or `|F|⁻¹` loss. -/
theorem silentVole_fsVoleCorruptSenderAdvantage_le [CharP F 2]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → Seed1) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leafEquiv : BitString κ ≃ F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLESenderTrace dDelta dPprf t κ F Seed1 TrS1 TrR2 → ProbComp Bool) :
    fsVoleCorruptSenderAdvantage
        (silentVoleRealization bd G1 ot1 G2 leafEquiv ot2 H uDist)
        (silentVoleFsSenderSim G1 simOT1S G2 leafEquiv simOT2R H uDist) D ≤
      (∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal *
        ∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ((∑ k : Fin dDelta → Bool → Seed1,
                  ot1.corruptSenderAdvantage simOT1S k (bd.bits Δ)
                    (gilboaToOTSenderDist bd.pow2 G1 (bd.bits Δ) uBase
                      (svToLayer1SenderDist G2 leafEquiv ot2 H α D) k)) /
                Fintype.card (Fin dDelta → Bool → Seed1))) +
      (∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal *
        ∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑' gViewS : GilboaSenderView dDelta t F Seed1 TrS1,
                ((ProbComp.eval (gilboaSenderSim G1 simOT1S uBase)) gViewS).toNNReal *
                  ∑ j : Fin t,
                    ((∑ s : BitString κ,
                        ot2.corruptReceiverAdvantage simOT2R (spvoleLevelSums G2 dPprf s)
                          (fun l => !(α j l))
                          (svToLayer2OTRecvDist G2 leafEquiv ot2 simOT2R H Δ α uBase gViewS.v
                            (fun i => uBase i * Δ + gViewS.v i)
                            (fun r => D (r.1, ⟨gViewS, r.2⟩)) j s)) /
                      Fintype.card (BitString κ) +
                    Game.advantage
                      ((pprfRealDist G2 (α j)).bind fun p =>
                        ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase
                          gViewS.v (fun i => uBase i * Δ + gViewS.v i)
                          (fun r => D (r.1, ⟨gViewS, r.2⟩)) j p))
                      ((pprfIdealDist G2 (α j)).bind fun p =>
                        ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase
                          gViewS.v (fun i => uBase i * Δ + gViewS.v i)
                          (fun r => D (r.1, ⟨gViewS, r.2⟩)) j p)))) := by
  let hyb1 : Game := ProbComp.eval do
    let Δ ← ProbComp.uniform F
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let gViewS ← gilboaSenderSim G1 simOT1S uBase
    svToLayer1SenderDist G2 leafEquiv ot2 H α D
      (gViewS, voleSample uBase gViewS.v (toDelta bd.pow2 (bd.bits Δ)))
  unfold fsVoleCorruptSenderAdvantage
  rw [silentVole_fsSender_eval_real_eq, ← silentVole_fsSender_eval_ideal_eq]
  refine (Game.advantage_triangle _ hyb1 _).trans (add_le_add ?_ ?_)
  · simp only [hyb1, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (advantage_bind_le_tsum_step (B := 1) _ _ _ fun Δ =>
      advantage_bind_le_tsum_step (B := 1) _ _ _ fun α =>
        advantage_bind_le_tsum_step (B := 1) _ _ _ fun uBase =>
          ⟨by
            have h := gilboaBaseVole_corruptSenderAdvantage_le bd.pow2 G1 ot1 simOT1S (bd.bits Δ)
              uBase (svToLayer1SenderDist G2 leafEquiv ot2 H α D)
            rwa [ProbComp.eval_bind, ProbComp.eval_bind] at h,
            avg_le_one_of_le_one _ fun _ => corruptSender_le_one ..⟩).1
  · dsimp only [hyb1]
    rw [silentVole_fsSender_eval_hyb1_eq]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (advantage_bind_le_tsum_step (B := 2 * t) _ _ _ fun Δ =>
      advantage_bind_le_tsum_step (B := 2 * t) _ _ _ fun α =>
        advantage_bind_le_tsum_step (B := 2 * t) _ _ _ fun uBase =>
          advantage_bind_le_tsum_step (B := 2 * t) _ _ _ fun gViewS =>
            ⟨by
              have h := svSender_multiTree_advantage_le G2 leafEquiv ot2 simOT2R H Δ α uBase
                gViewS.v (fun i => uBase i * Δ + gViewS.v i) (fun _ => rfl)
                (fun r => D (r.1, ⟨gViewS, r.2⟩))
              rwa [ProbComp.eval_bind, ProbComp.eval_bind] at h,
              (Finset.sum_le_card_nsmul Finset.univ _ 2 fun _ _ =>
                (add_le_add (avg_le_one_of_le_one _ fun _ => corruptRecv_le_one ..)
                  (Game.advantage_le_one _ _)).trans_eq (by norm_num)).trans_eq
                (by simp [nsmul_eq_mul, mul_comm])⟩).1

/-- Real corrupted-receiver experiment at fixed `Δ` factored through `svToLayer1RecvDist`. -/
theorem silentVole_fsRecv_eval_real_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F)) (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) :
    ProbComp.eval (do
        let out ← (silentVoleRealization bd G1 ot1 G2 leaf ot2 H uDist).exec
        D (out.corr, out.receiverTranscript)) =
      (PMF.uniformOfFintype F).bind fun Δ =>
        ProbComp.eval (do
          let α ← ProbComp.uniform (Fin t → BitString dPprf)
          let uBase ← uDist
          let g ← gilboaBaseVoleExec bd.pow2 G1 ot1 (bd.bits Δ) uBase
          svToLayer1RecvDist G2 leaf ot2 H α D (g.corr, g.receiverView)) := by
  simp only [silentVoleRealization, silentVoleExec, svToLayer1RecvDist, pmf_norm,
    ProbComp.eval_uniform]

/-- Hybrid 1 corrupted-receiver identity at fixed `Δ` equating Layer-1-simulated
`svToLayer1RecvDist` with `OracleComp.pi (svRecvTreeReal ...)` compressed by `svRecvCompress`. -/
theorem silentVole_fsRecv_eval_hyb1_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) (Δ : F) :
    ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase
        svToLayer1RecvDist G2 leaf ot2 H α D
          (⟨uBase, fun j => wBase j + uBase j * toDelta bd.pow2 (bd.bits Δ),
            toDelta bd.pow2 (bd.bits Δ), wBase⟩, gViewR)) =
      ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase
        let xs ← OracleComp.pi (svRecvTreeReal G2 leaf ot2 α uBase
          (fun j => wBase j + uBase j * Δ) wBase)
        let p := svRecvCompress G2 leaf H Δ α uBase xs
        D (p.1, ⟨gViewR, p.2⟩)) := by
  simp only [svToLayer1RecvDist, svRecvCompress, bd.sum_bits, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun uBase =>
    congrArg (PMF.bind _) (funext fun wBase => congrArg (PMF.bind _) (funext fun gViewR => ?_))))
  have hpi :
      ProbComp.eval (OracleComp.pi (svRecvTreeReal G2 leaf ot2 α uBase
          (fun j => wBase j + uBase j * Δ) wBase)) =
        (ProbComp.eval (OracleComp.pi fun i =>
          spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (wBase i + uBase i * Δ))).map
          fun pOuts i => ((pOuts i).receiverView, (pOuts i).v) := by
    rw [show svRecvTreeReal G2 leaf ot2 α uBase (fun j => wBase j + uBase j * Δ) wBase =
        fun i => (fun out => (out.receiverView, out.v)) <$>
          spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (wBase i + uBase i * Δ) from
      funext fun i => by simp [svRecvTreeReal, bind_pure_comp]]
    exact ProbComp.eval_pi_map _ _
  rw [hpi, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun pOuts hpOuts => ?_
  rw [ProbComp.mem_support_pi_iff] at hpOuts
  have hw : (fun i x => leaf (GGM.evalBits G2 (pOuts i).receiverView.rootSeed x)) =
      fun i => (pOuts i).w := funext fun i => by
    have hi := hpOuts i
    supp_cases hi [spvoleExec] with ⟨_, _, _, hEq⟩
    rw [hEq]
  simp [hw]

/-- Hybrid 2 corrupted-receiver identity at fixed `Δ` equating `OracleComp.pi (svRecvTreeSim ...)`
compressed by `svRecvCompress` with the real ring dual-LPN game on `svToRingDualLPNDist`. -/
theorem silentVole_fsRecv_eval_hyb2_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) (Δ : F) :
    ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let wBase ← ProbComp.uniform (Fin t → F)
        let gViewR ← gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase
        let xs ← OracleComp.pi (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)
        let p := svRecvCompress G2 leaf H Δ α uBase xs
        D (p.1, ⟨gViewR, p.2⟩)) =
      ProbComp.eval (do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ
          (H *ᵥ regularSparseVec α uBase)) := by
  have hpi (α : Fin t → BitString dPprf) (uBase wBase : Fin t → F) :
      ProbComp.eval (OracleComp.pi (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)) =
        (ProbComp.eval (OracleComp.pi fun i => spvoleReceiverSim G2 simOT2S (wBase i))).map
          fun pViewsR i => (pViewsR i, fun x =>
            leaf (GGM.evalBits G2 (pViewsR i).rootSeed x) -
              (if x = α i then uBase i else 0) * Δ) := by
    rw [show svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase =
        fun i => (fun viewR => (viewR, fun x =>
            leaf (GGM.evalBits G2 viewR.rootSeed x) - (if x = α i then uBase i else 0) * Δ))
          <$> spvoleReceiverSim G2 simOT2S (wBase i) from
      funext fun i => by simp [svRecvTreeSim, bind_pure_comp]]
    exact ProbComp.eval_pi_map _ _
  simp only [svToRingDualLPNDist, silentVoleFsReceiverSim, svRecvCompress, pmf_norm, hpi,
    PMF.bind_map, Function.comp_def, packBlocks_singlePoint_v_eq]

/-- Ideal corrupted-receiver identity factoring `fsVoleCorruptReceiverIdeal` through
`svToRingDualLPNDist`. -/
theorem silentVole_fsRecv_eval_ideal_eq (bd : RingBitDecomp F dDelta)
    (G1 : PRG.Generator Seed1 (Fin t → F))
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) :
    ProbComp.eval (fsVoleCorruptReceiverIdeal F
        (silentVoleFsReceiverSim bd G1 simOT1R G2 leaf simOT2S H) >>= D) =
      (PMF.uniformOfFintype F).bind fun Δ =>
        ProbComp.eval (ProbComp.uniform (Fin m → F) >>=
          svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ) := by
  simp only [fsVoleCorruptReceiverIdeal, svToRingDualLPNDist, pmf_norm, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun Δ => ?_)
  pmf_swap

private theorem silentVole_fsRecv_at_nonzero_le [CharP F 2]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool)
    {Δ : F} (hΔ : Δ ≠ 0) :
    let bound :=
      (∑' α : Fin t → BitString dPprf,
        ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
          ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
            ((∑ k : Fin dDelta → Bool → Seed1,
                ot1.corruptReceiverAdvantage simOT1R k (bd.bits Δ)
                  (gilboaToOTRecvDist bd.pow2 G1 (bd.bits Δ) uBase
                    (svToLayer1RecvDist G2 leaf ot2 H α D) k)) /
              Fintype.card (Fin dDelta → Bool → Seed1) +
            ∑ j : Fin dDelta, Game.advantage
              (G1.realExperiment fun v => ProbComp.eval (gilboaToPRGDist bd.pow2 G1 (bd.bits Δ)
                uBase simOT1R (svToLayer1RecvDist G2 leaf ot2 H α D) j v))
              (PRG.Generator.idealExperiment fun v => ProbComp.eval (gilboaToPRGDist bd.pow2 G1
                (bd.bits Δ) uBase simOT1R (svToLayer1RecvDist G2 leaf ot2 H α D) j v)))) +
      (∑' α : Fin t → BitString dPprf,
        ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
          ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
            ∑' wBase : Fin t → F, ((PMF.uniformOfFintype (Fin t → F)) wBase).toNNReal *
              ∑' gViewR : GilboaReceiverView dDelta t F Seed1 TrR1,
                ((ProbComp.eval (gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase)) gViewR).toNNReal *
                  ∑ j : Fin t,
                    (∑ s : BitString κ,
                      ot2.corruptSenderAdvantage simOT2S (spvoleLevelSums G2 dPprf s)
                        (fun l => !(α j l))
                        (svToLayer2OTSenderDist G2 leaf ot2 simOT2S H Δ α uBase
                          (fun i => wBase i + uBase i * Δ) wBase
                          (fun r => D (r.1, ⟨gViewR, r.2⟩)) j s)) /
                      Fintype.card (BitString κ)) +
      Game.advantage
        (ringDualLPNReal H uDist (svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ))
        (ringDualLPNIdeal m (svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ))
    Game.advantage
      (ProbComp.eval do
        let α ← ProbComp.uniform (Fin t → BitString dPprf)
        let uBase ← uDist
        let g ← gilboaBaseVoleExec bd.pow2 G1 ot1 (bd.bits Δ) uBase
        svToLayer1RecvDist G2 leaf ot2 H α D (g.corr, g.receiverView))
      (ProbComp.eval (ProbComp.uniform (Fin m → F) >>=
        svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ)) ≤ bound ∧
      bound ≤ 1 + dDelta + t + 1 := by
  let hyb1 : Game := ProbComp.eval do
    let α ← ProbComp.uniform (Fin t → BitString dPprf)
    let uBase ← uDist
    let wBase ← ProbComp.uniform (Fin t → F)
    let gViewR ← gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase
    svToLayer1RecvDist G2 leaf ot2 H α D
      (⟨uBase, fun j => wBase j + uBase j * toDelta bd.pow2 (bd.bits Δ),
        toDelta bd.pow2 (bd.bits Δ), wBase⟩, gViewR)
  let hyb2 : Game :=
    ringDualLPNReal H uDist (svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ)
  have hsum1 {k : ℕ} (f : Fin k → ℝ≥0) (h : ∀ a, f a ≤ 1) : ∑ a, f a ≤ (k : ℝ≥0) :=
    (Finset.sum_le_card_nsmul Finset.univ _ 1 fun a _ => h a).trans_eq (by simp)
  have h1 := advantage_bind_le_tsum_step (B := 1 + dDelta)
    (PMF.uniformOfFintype (Fin t → BitString dPprf)) _ _ fun α =>
    advantage_bind_le_tsum_step (B := 1 + dDelta) (ProbComp.eval uDist) _ _ fun uBase =>
      ⟨by
        have hG := gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true bd.pow2 G1 ot1
          simOT1R (bd.bits Δ) (bd.exists_true_of_ne_zero hΔ) uBase
          (svToLayer1RecvDist G2 leaf ot2 H α D)
        simp only [PRG.Generator.advantage_eq_game, ← NNReal.coe_sum, ← NNReal.coe_natCast,
          ← NNReal.coe_div, ← NNReal.coe_add, NNReal.coe_le_coe] at hG
        simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using hG,
      add_le_add (avg_le_one_of_le_one _ fun _ => corruptRecv_le_one ..)
        (hsum1 _ fun _ => Game.advantage_le_one _ _)⟩
  have h2 := advantage_bind_le_tsum_step (B := t)
    (PMF.uniformOfFintype (Fin t → BitString dPprf)) _ _ fun α =>
    advantage_bind_le_tsum_step (B := t) (ProbComp.eval uDist) _ _ fun uBase =>
      advantage_bind_le_tsum_step (B := t) (PMF.uniformOfFintype (Fin t → F)) _ _ fun wBase =>
        advantage_bind_le_tsum_step (B := t)
          (ProbComp.eval (gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase)) _ _ fun gViewR =>
          ⟨by
            have h := svRecv_multiTree_advantage_le G2 leaf ot2 simOT2S H Δ α uBase
              (fun i => wBase i + uBase i * Δ) wBase
              (fun i => by linear_combination -CharTwo.add_self_eq_zero (uBase i * Δ))
              (fun r => D (r.1, ⟨gViewR, r.2⟩))
            rwa [ProbComp.eval_bind, ProbComp.eval_bind] at h,
          hsum1 _ fun _ => avg_le_one_of_le_one _ fun _ => corruptSender_le_one ..⟩
  refine ⟨?_, add_le_add (add_le_add h1.2 h2.2) (Game.advantage_le_one _ _)⟩
  game_trans [hyb1, hyb2] using [_, _, le_rfl]
  · simpa only [hyb1, ProbComp.eval_bind, ProbComp.eval_uniform] using h1.1
  · refine (le_of_eq ?_).trans h2.1
    dsimp only [hyb1, hyb2, ringDualLPNReal]
    rw [silentVole_fsRecv_eval_hyb1_eq, ← silentVole_fsRecv_eval_hyb2_eq]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  · exact le_rfl

/-- **Concrete `F_sVOLE` Corrupted VOLE-Receiver Security Bound:** over any finite characteristic-2
commutative ring `F` (`[CharP F 2]`), bounds `fsVoleCorruptReceiverAdvantage` against
`silentVoleFsReceiverSim` by `|F|⁻¹` (from `Δ = 0`) plus the expectation over `Δ ≠ 0` of Layer-1
OT1-receiver and PRG1 advantage (`svToLayer1RecvDist`), Layer-2 OT2-sender advantage
(`svToLayer2OTSenderDist`), and Layer-3 regular-noise ring dual-LPN advantage (`ringDualLPNReal` vs
`ringDualLPNIdeal` on `svToRingDualLPNDist`), with zero Layer-2 PPRF loss. -/
theorem silentVole_fsVoleCorruptReceiverAdvantage_le [CharP F 2] [DecidableEq F]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (simOT1R : (Fin dDelta → Bool) → (Fin dDelta → Seed1) → ProbComp TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (D : VOLECorrelation F m ×
      SilentVOLEReceiverTrace dDelta t κ F Seed1 TrR1 TrS2 → ProbComp Bool) :
    fsVoleCorruptReceiverAdvantage
        (silentVoleRealization bd G1 ot1 G2 leaf ot2 H uDist)
        (silentVoleFsReceiverSim bd G1 simOT1R G2 leaf simOT2S H) D ≤
      (Fintype.card F : ℝ≥0)⁻¹ +
      ∑' Δ : F, ((PMF.uniformOfFintype F) Δ).toNNReal * if Δ ≠ 0 then
        ((∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ((∑ k : Fin dDelta → Bool → Seed1,
                  ot1.corruptReceiverAdvantage simOT1R k (bd.bits Δ)
                    (gilboaToOTRecvDist bd.pow2 G1 (bd.bits Δ) uBase
                      (svToLayer1RecvDist G2 leaf ot2 H α D) k)) /
                Fintype.card (Fin dDelta → Bool → Seed1) +
              ∑ j : Fin dDelta, Game.advantage
                (G1.realExperiment fun v => ProbComp.eval (gilboaToPRGDist bd.pow2 G1 (bd.bits Δ)
                  uBase simOT1R (svToLayer1RecvDist G2 leaf ot2 H α D) j v))
                (PRG.Generator.idealExperiment fun v => ProbComp.eval (gilboaToPRGDist bd.pow2 G1
                  (bd.bits Δ) uBase simOT1R (svToLayer1RecvDist G2 leaf ot2 H α D) j v)))) +
        (∑' α : Fin t → BitString dPprf,
          ((PMF.uniformOfFintype (Fin t → BitString dPprf)) α).toNNReal *
            ∑' uBase : Fin t → F, ((ProbComp.eval uDist) uBase).toNNReal *
              ∑' wBase : Fin t → F, ((PMF.uniformOfFintype (Fin t → F)) wBase).toNNReal *
                ∑' gViewR : GilboaReceiverView dDelta t F Seed1 TrR1,
                  ((ProbComp.eval (gilboaReceiverSim G1 simOT1R (bd.bits Δ) wBase))
                    gViewR).toNNReal *
                    ∑ j : Fin t,
                      (∑ s : BitString κ,
                        ot2.corruptSenderAdvantage simOT2S (spvoleLevelSums G2 dPprf s)
                          (fun l => !(α j l))
                          (svToLayer2OTSenderDist G2 leaf ot2 simOT2S H Δ α uBase
                            (fun i => wBase i + uBase i * Δ) wBase
                            (fun r => D (r.1, ⟨gViewR, r.2⟩)) j s)) /
                        Fintype.card (BitString κ)) +
        Game.advantage
          (ringDualLPNReal H uDist (svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ))
          (ringDualLPNIdeal m (svToRingDualLPNDist bd G1 simOT1R G2 leaf simOT2S H D Δ)))
      else 0 := by
  unfold fsVoleCorruptReceiverAdvantage
  rw [silentVole_fsRecv_eval_real_eq, silentVole_fsRecv_eval_ideal_eq]
  have hbad : Game.succProbability
      ((PMF.uniformOfFintype F).bind fun Δ => PMF.pure (decide (Δ = 0))) ≤
      (Fintype.card F : ℝ≥0)⁻¹ := by
    simpa only [Game.advantage_pure_false] using Game.advantage_bind_uniformOfFintype_of_ne_le
      (0 : F) (fun Δ => PMF.pure (decide (Δ = 0))) (PMF.pure false) (fun _ h => by simp [h])
  refine ((Game.advantage_bind_split_bad (PMF.uniformOfFintype F) (fun Δ => decide (Δ = 0))
      (fun Δ => decide (Δ ≠ 0)) _ _ (fun _ h0 hne => by simp_all)).trans
    (add_le_add hbad le_rfl)).trans (add_le_add le_rfl ?_)
  simp only [decide_eq_true_eq]
  exact (advantage_bind_le_tsum_step (B := 1 + dDelta + t + 1) _ _ _ fun Δ => by
      split_ifs with hΔ
      · exact silentVole_fsRecv_at_nonzero_le bd G1 ot1 simOT1R G2 leaf ot2 simOT2S H uDist D hΔ
      · simp).1

end ForwardHybrids

end ConcreteReductions

/-! ## 4. Concrete Non-Vacuity Witnesses Over `ZMod 2` -/

section Witness

private def witnessZMod2Decomp : RingBitDecomp (ZMod 2) 1 where
  pow2 _ := 1
  bits x _ := decide (x = 1)
  sum_bits x := by fin_cases x <;> simp [toDelta] <;> rfl

private def witnessLeafEquiv : BitString 1 ≃ ZMod 2 where
  toFun s := if s 0 then 1 else 0
  invFun x _ := decide (x = 1)
  left_inv s := funext fun i => by
    fin_cases i
    cases hs : s 0 <;> simp [hs]
  right_inv x := by fin_cases x <;> rfl

private def witnessBlockSumH : Matrix (Fin 2) (Fin (2 * 2 ^ 1)) (ZMod 2) :=
  fun i idx => if ((blockIndexEquiv 2 1).symm idx).1 = i then 1 else 0

private def witnessBlockTrueH : Matrix (Fin 2) (Fin (2 * 2 ^ 1)) (ZMod 2) :=
  fun i idx =>
    let p := (blockIndexEquiv 2 1).symm idx
    if p.1 = i ∧ p.2 ⟨0, Nat.zero_lt_one⟩ = true then 1 else 0

private theorem witnessBlockSumH_mulVec_regularSparseVec (α : Fin 2 → BitString 1)
    (uBase : Fin 2 → ZMod 2) :
    witnessBlockSumH *ᵥ regularSparseVec α uBase = uBase := by
  funext i
  simp only [Matrix.mulVec, dotProduct, witnessBlockSumH, regularSparseVec, packBlocks]
  rw [← Equiv.sum_comp (blockIndexEquiv 2 1), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def witnessFailOT2 : BaseOTScheme 1 (BitString 1) Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 4)
    return ⟨(), fun i => if b = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
  failProb := 1 / 4
  correct m γ := by
    rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete `ZMod 2` correctness witness (`dDelta = 1`, `t = 2`, `m = 2`, `κ = 1`) exercising a
genuinely failing `ot2` (`0 < badProb ≤ 1 / 2` via `silentVoleRealization_valid_fail_le`) alongside
exact `failProb = 0` support correctness via `silentVoleExec_correct`. -/
private example :
    let G1 : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let ot1 : BaseOTScheme 1 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let uDist : ProbComp (Fin 2 → ZMod 2) := ProbComp.uniform (Fin 2 → ZMod 2)
    let badProb := ((ProbComp.eval
      (silentVoleRealization witnessZMod2Decomp G1 ot1 G2 witnessLeafEquiv witnessFailOT2
        witnessBlockTrueH uDist).exec).toOuterMeasure {out | ¬out.corr.Valid}).toNNReal
    (0 < badProb ∧ badProb ≤ 1 / 2) ∧
    (∀ δ α uBase out, out ∈ (ProbComp.eval (silentVoleExec witnessZMod2Decomp.pow2 G1 ot1 G2
        witnessLeafEquiv ot2 witnessBlockSumH δ α uBase)).support → out.corr.Valid) := by
  intro G1 G2 ot1 ot2 uDist badProb
  refine ⟨⟨?_, ?_⟩, fun δ α uBase _ hout => silentVoleExec_correct _ G1 ot1 rfl G2
      witnessLeafEquiv ot2 rfl witnessBlockSumH δ α uBase hout⟩
  · refine ENNReal.toNNReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun _ => Set.indicator_apply_le fun _ => le_rfl).trans_eq
        (PMF.tsum_coe _)))
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    let s0 : BitString 1 := fun _ => false
    let α0 : Fin 2 → BitString 1 := fun _ => s0
    let w0 : BitString 1 → ZMod 2 := fun x => witnessLeafEquiv (GGM.evalBits G2 s0 x)
    let chBad : Fin 1 → BitString 1 := fun i => spvoleLevelSums G2 1 s0 i true + 1
    let vBad : BitString 1 → ZMod 2 :=
      spvoleSenderOut G2 witnessLeafEquiv 0 s0 chBad (0 - ∑ x : BitString 1, w0 x)
    let pBad : SPVOLEExecOut 1 1 (ZMod 2) Unit Unit :=
      ⟨w0, ⟨s0, 0, ()⟩, fun _ => 0, vBad, ⟨s0, 0, 0, chBad, (), 0 - ∑ x, w0 x, vBad⟩⟩
    refine ⟨⟨⟨witnessBlockTrueH *ᵥ regularSparseVec α0 0,
        witnessBlockTrueH *ᵥ packBlocks (fun _ => vBad), toDelta witnessZMod2Decomp.pow2 (fun _ =>
          false), witnessBlockTrueH *ᵥ packBlocks (fun _ => w0)⟩,
        ⟨⟨0, fun _ _ => 0, (), 0⟩, fun _ => pBad.senderView⟩,
        ⟨⟨fun _ => false, fun _ => 0, (), fun _ _ => 0, 0⟩, fun _ => pBad.receiverView⟩⟩, ?_, ?_⟩
    · simp only [silentVoleRealization, silentVoleExec, gilboaBaseVoleExec, ot1,
        idealBaseOTScheme, uDist, pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨0, trivial, α0, trivial, 0, trivial, fun _ _ => 0, trivial, fun _ => pBad, ?_, ?_⟩
      · rw [ProbComp.mem_support_pi_iff]
        intro _
        simp only [spvoleExec, witnessFailOT2, pmf_norm, ProbComp.eval_uniform,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
        refine ⟨s0, trivial, 0, trivial, ?_⟩
        ext <;> simp [pBad, w0, vBad, chBad, s0, α0, G1, gilboaComputeV, gilboaComputeW,
          witnessZMod2Decomp]
      · ext <;> simp [pBad, G1, gilboaComputeV, gilboaComputeW, gilboaCorrectionWords,
          witnessZMod2Decomp]
    · intro hv
      have h0 := hv 0
      revert h0
      decide
  · refine (silentVoleRealization_valid_fail_le witnessZMod2Decomp G1 ot1 G2 witnessLeafEquiv
      witnessFailOT2 witnessBlockTrueH uDist).trans_eq ?_
    simp only [ot1, idealBaseOTScheme, witnessFailOT2, zero_add]
    norm_num

/-- Concrete `ZMod 2` `F_sVOLE` security witness exercising
`silentVole_fsVoleCorruptSenderAdvantage_le` (exact advantage `0` at `dPprf = 0`) and
`silentVole_fsVoleCorruptReceiverAdvantage_le` (advantage `≤ 1 / 2` at `dPprf = 1`). -/
private example :
    let G1 : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let ot1 : BaseOTScheme 1 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let ot2Zero : BaseOTScheme 0 (BitString 1) Unit Unit := idealBaseOTScheme 0 () ()
    let uDist : ProbComp (Fin 2 → ZMod 2) := ProbComp.uniform (Fin 2 → ZMod 2)
    (∀ D, fsVoleCorruptSenderAdvantage
        (silentVoleRealization witnessZMod2Decomp G1 ot1 G2 witnessLeafEquiv ot2Zero
          (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 2)) uDist)
        (silentVoleFsSenderSim G1 (fun _ => pure ()) G2 witnessLeafEquiv (fun _ _ => pure ())
          (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 2)) uDist) D = 0) ∧
    (∀ D, fsVoleCorruptReceiverAdvantage
        (silentVoleRealization witnessZMod2Decomp G1 ot1 G2 witnessLeafEquiv ot2
          witnessBlockSumH uDist)
        (silentVoleFsReceiverSim witnessZMod2Decomp G1 (fun _ _ => pure ()) G2 witnessLeafEquiv
          (fun _ => pure ()) witnessBlockSumH) D ≤ 1 / 2) := by
  intro G1 G2 ot1 ot2 ot2Zero uDist
  refine ⟨fun D => ?_, fun D => ?_⟩
  · have h := silentVole_fsVoleCorruptSenderAdvantage_le witnessZMod2Decomp G1 ot1
      (fun _ => pure ()) G2 witnessLeafEquiv ot2Zero (fun _ _ => pure ())
      (1 : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 2)) uDist D
    have hot1S : ∀ k γ D', ot1.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot1, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
    have hot2R : ∀ k γ D', ot2Zero.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2Zero, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
    have hpprf : ∀ α : BitString 0, pprfRealDist G2 α = pprfIdealDist G2 α := fun α => by
      simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
    simp only [hot1S, hot2R, hpprf, Game.advantage_self, Finset.sum_const_zero, zero_div,
      add_zero, mul_zero, tsum_zero] at h
    exact le_antisymm h zero_le
  · have h := silentVole_fsVoleCorruptReceiverAdvantage_le witnessZMod2Decomp G1 ot1
      (fun _ _ => pure ()) G2 witnessLeafEquiv ot2 (fun _ => pure ()) witnessBlockSumH uDist D
    have hG1 : ∀ A, Game.advantage (G1.realExperiment A) (PRG.Generator.idealExperiment A) = 0 :=
      fun A => by
        simp [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
          PRG.Generator.outputDist, G1]
    have hot1R : ∀ k γ D', ot1.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot1, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
    have hot2S : ∀ k γ D', ot2.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
      fun _ _ _ => by simp [ot2, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
    have hlpn : ∀ D', Game.advantage (ringDualLPNReal witnessBlockSumH uDist D')
        (ringDualLPNIdeal 2 D') = 0 := fun D' => by
      simp only [ringDualLPNReal, ringDualLPNIdeal, uDist, pmf_norm, ProbComp.eval_uniform]
      simp_rw [witnessBlockSumH_mulVec_regularSparseVec]
      simp [PMF.bind_const]
    simp only [hot1R, hot2S, hG1, hlpn, Finset.sum_const_zero, zero_div, add_zero, mul_zero,
      tsum_zero, ite_self] at h
    simpa only [ZMod.card, Nat.cast_ofNat, one_div] using h

end Witness

end Cslib.Crypto.Protocols.VOLE
