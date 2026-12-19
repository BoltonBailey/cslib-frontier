/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep
import Mathlib.Tactic.LinearCombination

/-!
# Concrete Semi-Honest Security of Reverse-Gilboa Base-VOLE

Establishes fixed-parameter semi-honest simulation reductions for the Reverse-Gilboa Base-VOLE
protocol defined in `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean`, over any finite
commutative ring `F` (with no `CharP F 2` restriction, no PRG, and no `Δ ≠ 0` side condition).
Uniform strict-PPT efficiency certificates and asymptotic security headlines over growing bit-ring
families live in `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformReverse.lean`.

1. **Corrupted VOLE-Receiver (OT-Sender) reduction
   (`revGilboaBaseVole_corruptReceiverAdvantage_le`):** compares real execution against
   `revGilboaReceiverSim` (which draws additive shares of uniform `w : Fin t → F` via
   `ProbComp.sampleAdditiveShares` and sets `v j = w j - u j * Δ`), holding for every `Δ : F`
   including `Δ = 0`, bounded by the sum over `j : Fin t` of uniform averages of
   `ot.corruptSenderAdvantage` on `revGilboaToOTSenderDist`.
2. **Corrupted VOLE-Sender (OT-Receiver) reduction
   (`revGilboaBaseVole_corruptSenderAdvantage_le`):** compares real execution against
   `revGilboaSenderSim` paired with `VOLE.voleSample u v Δ` (drawing additive shares of `-v j` for
   uniform `v : Fin t → F`), bounded by the sum over `j : Fin t` of uniform averages of
   `ot.corruptReceiverAdvantage` on `revGilboaToOTRecvDist`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RevGilboaRecvBlock`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSendBlock`: per-block hybrid records for Reverse-Gilboa
  corrupted-Receiver and corrupted-Sender reductions.
* `Cslib.Crypto.Protocols.VOLE.revGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSenderSim`: semi-honest simulators for corrupted
  VOLE-Receiver and corrupted VOLE-Sender.
* `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockSim`: single-block real and simulated hybrid
  programs.
* `Cslib.Crypto.Protocols.VOLE.revGilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaToOTRecvDist`: explicit per-block Base-OT distinguisher
  reductions built with `Game.piSlotDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptReceiverAdvantage_le`: concrete semi-honest
  corrupted VOLE-Receiver reduction for Reverse-Gilboa Base-VOLE (valid for all `Δ : F`, including
  `Δ = 0`).
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptSenderAdvantage_le`: concrete semi-honest
  corrupted VOLE-Sender reduction for Reverse-Gilboa Base-VOLE against `VOLE.voleSample`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Simulators, Hybrid Block Records, and Explicit Base-OT Reductions -/

section ReverseSecurityDefinitions

/-- Per-block record for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[ext] structure RevGilboaRecvBlock (d : ℕ) (F TrS : Type) where
  /-- Per-bit OT-Sender mask vector `r k : Fin d → F`. -/
  masks : Fin d → F
  /-- Per-block OT-Sender transcript. -/
  trOT : TrS
  /-- Per-block sender VOLE mask share `v k`. -/
  shareV : F
  deriving DecidableEq

/-- Per-block record for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[ext] structure RevGilboaSendBlock (d : ℕ) (F TrR : Type) where
  /-- Per-bit OT-Receiver chosen vector `chosen k : Fin d → F`. -/
  chosen : Fin d → F
  /-- Per-block OT-Receiver transcript. -/
  trOT : TrR
  /-- Per-block receiver VOLE tag share `w k`. -/
  shareW : F
  deriving DecidableEq

/-- Explicit corrupted VOLE-Receiver (OT-Sender) simulator taking `(delta, w)` — works for every
`delta` including `delta = 0`, using `ProbComp.sampleAdditiveShares` and zero PRGs (exact sum
preservation in the security theorem uses `[NeZero d]`; at `d = 0`, `sampleAdditiveShares` returns
the empty tuple). -/
@[expose] noncomputable def revGilboaReceiverSim {F TrS : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (w : Fin t → F) :
    ProbComp (RevGilboaReceiverView d t F TrS) := do
  let r ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (w j)
  let trOT ← OracleComp.pi fun j => simOTS (otMul2BasisPairs pow2 delta (r j))
  return ⟨delta, r, trOT, w⟩

/-- Explicit corrupted VOLE-Sender (OT-Receiver) simulator taking `(γ, v)` (independent of `Δ`),
sampling additive shares of `-v j` via `ProbComp.sampleAdditiveShares` so `revGilboaComputeV`
reproduces the externally supplied ideal share `v` (under `[NeZero d]`; at `d = 0`,
`sampleAdditiveShares` returns the empty tuple). -/
@[expose] noncomputable def revGilboaSenderSim {F TrR : Type} [AddCommGroup F]
    [Fintype F] {d t : ℕ}
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (γ : Fin t → Fin d → Bool)
    (v : Fin t → F) : ProbComp (RevGilboaSenderView d t F TrR) := do
  let chosen ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (-v j)
  let trOT ← OracleComp.pi fun j => simOTR (γ j) (chosen j)
  return ⟨γ, chosen, trOT, v⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[expose] noncomputable def revGilboaRecvBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaRecvBlock d F TrS) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨rk, res.senderTranscript, -(∑ i : Fin d, res.chosen i)⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Receiver hybrid, drawing
additive mask shares via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaRecvBlockSim {F TrS : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaRecvBlock d F TrS) := do
  let wk ← ProbComp.uniform F
  let rk ← ProbComp.sampleAdditiveShares d wk
  let trS ← simOTS (otMul2BasisPairs pow2 delta rk)
  return ⟨rk, trS, wk - toDelta pow2 γk * delta⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[expose] noncomputable def revGilboaSendBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaSendBlock d F TrR) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨res.chosen, res.receiverTranscript, ∑ i : Fin d, rk i⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Sender hybrid, sampling
additive shares of `-vk` via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaSendBlockSim {F TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaSendBlock d F TrR) := do
  let vk ← ProbComp.uniform F
  let chosenk ← ProbComp.sampleAdditiveShares d (-vk)
  let trR ← simOTR γk chosenk
  return ⟨chosenk, trR, toDelta pow2 γk * delta + vk⟩

/-- Explicit block-`j` OT-Sender distinguisher constructed from a Reverse-Gilboa corrupted-Receiver
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTSenderDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOTS : (Fin d → Bool → F) → ProbComp TrS)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : TrS × (Fin d → F) → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaRecvBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k))
    (fun blocks =>
      let r : Fin t → Fin d → F := fun k => (blocks k).masks
      let w := revGilboaComputeW r
      D (⟨fun k => toDelta pow2 (γ k), fun k => (blocks k).shareV, delta, w⟩,
        ⟨delta, r, fun k => (blocks k).trOT, w⟩))
    j ⟨rj, p.1, -(∑ i : Fin d, p.2 i)⟩

/-- Explicit block-`j` OT-Receiver distinguisher constructed from a Reverse-Gilboa corrupted-Sender
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTRecvDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : (Fin d → F) × TrR → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaSendBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k))
    (fun blocks =>
      let chosen : Fin t → Fin d → F := fun k => (blocks k).chosen
      D (⟨γ, chosen, fun k => (blocks k).trOT, revGilboaComputeV chosen⟩,
        ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
          fun k => (blocks k).shareW⟩))
    j ⟨p.1, p.2, ∑ i : Fin d, rj i⟩

end ReverseSecurityDefinitions

/-! ## 2. Block Hybrid Factorizations and Concrete Security Bounds -/

section ReverseSecurityProofs

/-- Single-block hybrid factorization for real Reverse-Gilboa corrupted-Receiver execution. -/
theorem revGilboaRecv_eval_real_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.corr, out.receiverView)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)) >>=
        fun p =>
          let r : Fin t → Fin d → F := fun j => (p j).masks
          let w := revGilboaComputeW r
          D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
            ⟨delta, r, fun j => (p j).trOT, w⟩)) := by
  simp only [revGilboaBaseVoleExec, revGilboaRecvBlockReal, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  rfl

/-- Single-block hybrid factorization for ideal Reverse-Gilboa corrupted-Receiver execution. -/
theorem revGilboaRecv_eval_sim_eq {F TrS : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (simOTS : (Fin d → Bool → F) → ProbComp TrS)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOTS delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaRecvBlockSim pow2 simOTS delta (γ j)) >>=
        fun p =>
          let r : Fin t → Fin d → F := fun j => (p j).masks
          let w := revGilboaComputeW r
          D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
            ⟨delta, r, fun j => (p j).trOT, w⟩)) := by
  simp only [revGilboaReceiverSim, revGilboaRecvBlockSim, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  refine congrArg _ (funext fun w => PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
  have hw : revGilboaComputeW r = w := funext fun j =>
    ProbComp.sum_sampleAdditiveShares (w j) ((ProbComp.mem_support_pi_iff _ r).mp hr j)
  rw [hw]

/-- Single-block slot identity equating `revGilboaRecvBlockSim j` fed to `piSlotDistinguisher`
with uniform mask sampling fed to `revGilboaToOTSenderDist`. -/
theorem revGilboaRecv_slot_sim_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) (j : Fin t) :
    ProbComp.eval (revGilboaRecvBlockSim pow2 simOTS delta (γ j) >>=
        Game.piSlotDistinguisher (fun k => revGilboaRecvBlockReal pow2 ot delta (γ k))
          (fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k))
          (fun p =>
            let r : Fin t → Fin d → F := fun k => (p k).masks
            let w := revGilboaComputeW r
            D (⟨fun k => toDelta pow2 (γ k), fun k => (p k).shareV, delta, w⟩,
              ⟨delta, r, fun k => (p k).trOT, w⟩)) j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOTS (otMul2BasisPairs pow2 delta rj) >>= fun trS =>
          revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj
            (trS, fun i => otMul2BasisPairs pow2 delta rj i (γ j i))) := by
  let fReal := fun k => revGilboaRecvBlockReal pow2 ot delta (γ k)
  let fSim := fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k)
  let K : (Fin t → RevGilboaRecvBlock d F TrS) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun k => (p k).masks
    let w := revGilboaComputeW r
    D (⟨fun k => toDelta pow2 (γ k), fun k => (p k).shareV, delta, w⟩,
      ⟨delta, r, fun k => (p k).trOT, w⟩)
  let cont : (Fin d → F) × F → PMF Bool := fun p =>
    (ProbComp.eval (simOTS (otMul2BasisPairs pow2 delta p.1))).bind fun trS =>
      ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
        ⟨p.1, trS, p.2 - toDelta pow2 (γ j) * delta⟩)
  have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      ((ProbComp.eval (ProbComp.uniform F)).bind fun wk =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares d wk)).map fun rk => (rk, wk)).bind
          cont := by
    simp [fSim, revGilboaRecvBlockSim, cont, pmf_norm]
  rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
  simp only [ProbComp.eval_uniform, pmf_norm, cont, revGilboaToOTSenderDist]
  refine congrArg _ (funext fun rj => ?_)
  have hc := otMul2Basis_correct pow2 delta (γ j) rj
  rw [← toDelta, mul_comm] at hc
  rw [show ∑ i : Fin d, rj i - toDelta pow2 (γ j) * delta =
    -(∑ i : Fin d, otMul2BasisPairs pow2 delta rj i (γ j i)) by linear_combination hc]

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction for Reverse-Gilboa Base-VOLE:**
compares the real execution against the ideal experiment where `w ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaReceiverSim` with `v j = w j - u j * Δ`, holding for **every
`Δ : F` including `Δ = 0`** over any finite commutative ring `F` (`[NeZero d]`), bounded for every
distinguisher `D` by the sum over `j : Fin t` of uniform averages of `ot.corruptSenderAdvantage` on
`revGilboaToOTSenderDist`. -/
theorem revGilboaBaseVole_corruptReceiverAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOTS delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptSenderAdvantage simOTS (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaRecvBlockSim pow2 simOTS delta (γ j)
  let K : (Fin t → RevGilboaRecvBlock d F TrS) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun j => (p j).masks
    let w := revGilboaComputeW r
    D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
      ⟨delta, r, fun j => (p j).trOT, w⟩)
  rw [revGilboaRecv_eval_real_eq, revGilboaRecv_eval_sim_eq]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj
            (res.senderTranscript, res.chosen)) := by
    simp only [fReal, revGilboaRecvBlockReal, revGilboaToOTSenderDist, pmf_norm,
      ProbComp.eval_uniform]
    rfl
  rw [hRealEq, revGilboaRecv_slot_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Single-block hybrid factorization for real Reverse-Gilboa corrupted-Sender execution. -/
theorem revGilboaSend_eval_real_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaSendBlockReal pow2 ot delta (γ j)) >>=
        fun p =>
          let chosen : Fin t → Fin d → F := fun j => (p j).chosen
          D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
            ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta,
              fun j => (p j).shareW⟩)) := by
  simp only [revGilboaBaseVoleExec, revGilboaSendBlockReal, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform,
    ProbComp.eval_pi_pure]
  rfl

/-- Single-block hybrid factorization for ideal Reverse-Gilboa corrupted-Sender execution. -/
theorem revGilboaSend_eval_sim_eq {F TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOTR γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaSendBlockSim pow2 simOTR delta (γ j)) >>=
        fun p =>
          let chosen : Fin t → Fin d → F := fun j => (p j).chosen
          D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
            ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta,
              fun j => (p j).shareW⟩)) := by
  simp only [revGilboaSenderSim, revGilboaSendBlockSim, voleSample, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  refine congrArg _ (funext fun v => PMF.bind_congr_on_support _ _ _ fun chosen hc => ?_)
  have hv : revGilboaComputeV chosen = v := funext fun j => by
    simpa only [revGilboaComputeV, neg_neg] using
      congrArg Neg.neg (ProbComp.sum_sampleAdditiveShares (-v j)
        ((ProbComp.mem_support_pi_iff _ chosen).mp hc j))
  rw [hv]

/-- Single-block slot identity equating `revGilboaSendBlockSim j` fed to `piSlotDistinguisher`
with uniform mask sampling fed to `revGilboaToOTRecvDist`. -/
theorem revGilboaSend_slot_sim_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) (j : Fin t) :
    ProbComp.eval (revGilboaSendBlockSim pow2 simOTR delta (γ j) >>=
        Game.piSlotDistinguisher (fun k => revGilboaSendBlockReal pow2 ot delta (γ k))
          (fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k))
          (fun p =>
            let chosen : Fin t → Fin d → F := fun k => (p k).chosen
            D (⟨γ, chosen, fun k => (p k).trOT, revGilboaComputeV chosen⟩,
              ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
                fun k => (p k).shareW⟩)) j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOTR (γ j) (fun i => otMul2BasisPairs pow2 delta rj i (γ j i)) >>=
          fun trR => revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj
            (fun i => otMul2BasisPairs pow2 delta rj i (γ j i), trR)) := by
  let fReal := fun k => revGilboaSendBlockReal pow2 ot delta (γ k)
  let fSim := fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k)
  let K : (Fin t → RevGilboaSendBlock d F TrR) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun k => (p k).chosen
    D (⟨γ, chosen, fun k => (p k).trOT, revGilboaComputeV chosen⟩,
      ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta, fun k => (p k).shareW⟩)
  let cont : (Fin d → F) × F → PMF Bool := fun p =>
    (ProbComp.eval (simOTR (γ j) p.1)).bind fun trR =>
      ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
        ⟨p.1, trR, toDelta pow2 (γ j) * delta - p.2⟩)
  have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      ((ProbComp.eval (ProbComp.uniform F)).bind fun s =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares d s)).map fun ck => (ck, s)).bind
          cont := by
    simp only [fSim, revGilboaSendBlockSim, cont, pmf_norm, ProbComp.eval_uniform]
    relabel_uniform (Equiv.neg F) with vk
    simp only [Equiv.neg_apply, neg_neg, sub_eq_add_neg]
  rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
  simp only [ProbComp.eval_uniform, pmf_norm, cont, revGilboaToOTRecvDist]
  symm
  relabel_uniform (otMul2BasisMaskEquiv pow2 delta (γ j)) with rj
  have hsum : toDelta pow2 (γ j) * delta -
      ∑ i : Fin d, otMul2BasisMaskEquiv pow2 delta (γ j) rj i = ∑ i : Fin d, rj i := by
    have hm := otMul2Basis_share0_maskEquiv pow2 delta (γ j) rj
    rw [← toDelta, mul_comm] at hm
    linear_combination -hm
  rw [hsum]
  rfl

/-- **Semi-Honest Corrupted VOLE-Sender Concrete Reduction for Reverse-Gilboa Base-VOLE:**
compares the real execution against the ideal experiment where `v ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaSenderSim` alongside `voleSample u v delta`, holding for every
`(Δ, γ)` over any finite commutative ring `F` (`[NeZero d]`), bounded for every distinguisher `D`
by the sum over `j : Fin t` of uniform averages of `ot.corruptReceiverAdvantage` on
`revGilboaToOTRecvDist`. -/
theorem revGilboaBaseVole_corruptSenderAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOTR γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptReceiverAdvantage simOTR (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaSendBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaSendBlockSim pow2 simOTR delta (γ j)
  let K : (Fin t → RevGilboaSendBlock d F TrR) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun j => (p j).chosen
    D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
      ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta, fun j => (p j).shareW⟩)
  rw [revGilboaSend_eval_real_eq, revGilboaSend_eval_sim_eq]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj
            (res.chosen, res.receiverTranscript)) := by
    simp only [fReal, fSim, K, revGilboaSendBlockReal, revGilboaToOTRecvDist, pmf_norm,
      ProbComp.eval_uniform]
  rw [hRealEq, revGilboaSend_slot_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

end ReverseSecurityProofs

/-! ## 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete Reverse-Gilboa security witness over `ZMod 5` (non-characteristic-2 ring) exercising
`revGilboaBaseVole_corruptReceiverAdvantage_le` at `Δ = 0` and
`revGilboaBaseVole_corruptSenderAdvantage_le` at `Δ = 3` against `VOLE.voleSample`. -/
private example :
    let ot5 : BaseOTScheme 2 (ZMod 5) Unit Unit := idealBaseOTScheme 2 () ()
    let pow5 : Fin 2 → ZMod 5 := ![1, 2]
    let γ5 : Fin 2 → Fin 2 → Bool := fun j i => decide (j.val = i.val)
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 0 γ5
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewR ← revGilboaReceiverSim pow5 (fun _ => pure ()) 0 w
          let u : Fin 2 → ZMod 5 := fun j => toDelta pow5 (γ5 j)
          D (⟨u, fun j => w j - u j * 0, 0, w⟩, viewR)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 3 γ5
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewS ← revGilboaSenderSim (fun _ _ => pure ()) γ5 v
          D (viewS, voleSample (fun j => toDelta pow5 (γ5 j)) v 3)) = 0) := by
  intro ot5 pow5 γ5
  refine ⟨fun D => ?_, fun D => ?_⟩
  · have h := revGilboaBaseVole_corruptReceiverAdvantage_le pow5 ot5 (fun _ => pure ()) 0 γ5 D
    exact le_antisymm
      (by simpa [ot5, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme] using h) zero_le
  · have h := revGilboaBaseVole_corruptSenderAdvantage_le pow5 ot5 (fun _ _ => pure ()) 3 γ5 D
    exact le_antisymm
      (by simpa [ot5, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme] using h) zero_le

end Witness

end Cslib.Crypto.Protocols.VOLE
