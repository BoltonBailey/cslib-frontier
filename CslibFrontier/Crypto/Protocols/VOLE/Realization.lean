/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Transcript-Emitting VOLE Realization, `F_sVOLE` Ideal Dealers, and Multi-Session Composition

Provides the composable protocol-realization interface for ideal VOLE (`F_VOLE`) and silent-VOLE
(`F_sVOLE`) functionalities ([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]) over
arbitrary finite commutative rings `F`, using `Cslib.Crypto.Protocols.VOLE.VOLECorrelation` directly
with named transcript records:

1. **Realization and `F_sVOLE` ideal dealers (`VOLERealizationOut`, `VOLERealization`,
   `VOLESenderSimOut`, `VOLEReceiverSimOut`, `voleIdealComp`, `fsVoleCorruptSenderIdeal`,
   `fsVoleCorruptReceiverIdeal`):** packages a concrete protocol execution emitting a correlation
   together with caller-declared transcript values `TrS`/`TrR` (the interface does not
   automatically expose internal `ProbComp` coins unless the realization places them in the
   declared transcript fields), alongside ideal `F_VOLE` and `F_sVOLE` corrupted-sender and
   corrupted-receiver dealers and their support-validity invariants.
2. **Ideal conditional and one-time-pad masking laws (`voleIdealDist_sender_indep_delta`,
   `voleIdealDist_receiver_indep_u`, `fsVoleCorruptReceiverIdeal_otp_mask`):** characterizes the
   joint distribution from each party's view and proves exact one-time-pad hiding of
   `voleCommitWitness P corr.u` under `fsVoleCorruptReceiverIdeal` for any simulator `simR`.
3. **Hybrid lifts and `k`-session composition (`voleCorruptSenderAdvantage`,
   `voleCorruptReceiverAdvantage`, `fsVoleCorruptSenderAdvantage`, `fsVoleCorruptReceiverAdvantage`,
   `voleHybrid_corruptSender_le`, `voleHybrid_corruptReceiver_le`, `fsVoleHybrid_corruptSender_le`,
   `fsVoleHybrid_corruptReceiver_le`, `voleRealization_multiSession_corruptSender_le`,
   `voleRealization_multiSession_corruptReceiver_le`,
   `fsVoleRealization_multiSession_corruptSender_le`,
   `fsVoleRealization_multiSession_corruptReceiver_le`):** single-session triangle-inequality
   hybrid lifts and statistical/all-distinguisher `k`-session (`Fin k`) parallel hybrid composition
   via `Game.advantage_pi_le_sum` (computational `k`-session composition calls
   `Game.advantage_pi_le_sum` directly with uniform PPT / finite-control bounds on
   `Game.piSlotDistinguisher`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLERealizationOut`, `Cslib.Crypto.Protocols.VOLE.VOLERealization`:
  transcript-emitting VOLE protocol output record and realization wrapper.
* `Cslib.Crypto.Protocols.VOLE.VOLESenderSimOut`, `Cslib.Crypto.Protocols.VOLE.VOLEReceiverSimOut`:
  corrupted-sender and corrupted-receiver simulator output records for `F_sVOLE`.
* `Cslib.Crypto.Protocols.VOLE.voleIdealComp`: `ProbComp` sampler realizing `voleIdealDist`.
* `Cslib.Crypto.Protocols.VOLE.fsVoleCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleCorruptReceiverIdeal`: ideal `F_sVOLE` dealers for corrupted
  sender and corrupted receiver.
* `Cslib.Crypto.Protocols.VOLE.voleCorruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.voleCorruptReceiverAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleCorruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleCorruptReceiverAdvantage`: single-session distinguishing
  advantages against `F_VOLE` and `F_sVOLE`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.eval_voleIdealComp`: `voleIdealComp` evaluates to `voleIdealDist`.
* `Cslib.Crypto.Protocols.VOLE.valid_of_mem_support_fsVoleCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.VOLE.valid_of_mem_support_fsVoleCorruptReceiverIdeal`: every sample in
  the support of the `F_sVOLE` ideal dealers satisfies `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.voleIdealDist_sender_indep_delta`,
  `Cslib.Crypto.Protocols.VOLE.voleIdealDist_receiver_indep_u`: conditional independence laws for
  `voleIdealDist` from the sender's and receiver's perspectives.
* `Cslib.Crypto.Protocols.VOLE.fsVoleCorruptReceiverIdeal_otp_mask`: exact one-time-pad hiding of
  `voleCommitWitness P corr.u` alongside `(corr.receiverView, trR)` under any corrupted-receiver
  simulator `simR`.
* `Cslib.Crypto.Protocols.VOLE.voleHybrid_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.voleHybrid_corruptReceiver_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleHybrid_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleHybrid_corruptReceiver_le`: single-session hybrid lifts
  replacing ideal `F_VOLE` or `F_sVOLE` with any `VOLERealization`.
* `Cslib.Crypto.Protocols.VOLE.voleRealization_multiSession_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.voleRealization_multiSession_corruptReceiver_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleRealization_multiSession_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleRealization_multiSession_corruptReceiver_le`: statistical /
  all-distinguisher `k`-session (`Fin k`) additive hybrid composition bounds via
  `Game.advantage_pi_le_sum`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators NNReal

/-! ### Transcript-emitting VOLE realization and `F_sVOLE` ideal dealers -/

section RealizationAndDealers

/-- Joint output of a transcript-emitting VOLE realization: the produced `VOLECorrelation` together
with each party's declared transcript (`TrS`, `TrR`). As in `BaseOTScheme`, `TrS` and `TrR` are
caller-chosen types and do not automatically include internal `ProbComp` execution coins unless the
realization explicitly places them in these fields. -/
@[ext]
structure VOLERealizationOut (F : Type) (m : ℕ) (TrS TrR : Type) where
  /-- The produced VOLE correlation `(u, v, Δ, w)`. -/
  corr : VOLECorrelation F m
  /-- The VOLE sender's declared protocol transcript. -/
  senderTranscript : TrS
  /-- The VOLE receiver's declared protocol transcript. -/
  receiverTranscript : TrR

/-- A concrete VOLE protocol realization producing a correlation alongside both parties' declared
protocol transcripts. -/
structure VOLERealization (F : Type) (m : ℕ) (TrS TrR : Type) where
  /-- The joint randomized execution of the VOLE protocol. -/
  exec : ProbComp (VOLERealizationOut F m TrS TrR)

/-- Output of a corrupted-sender simulator for `F_sVOLE`: sender vectors `(u, v)` together with a
simulated sender transcript. -/
@[ext]
structure VOLESenderSimOut (F : Type) (m : ℕ) (TrS : Type) where
  /-- The simulated sender vector `u`. -/
  u : Fin m → F
  /-- The simulated sender additive mask vector `v`. -/
  v : Fin m → F
  /-- The simulated sender protocol transcript. -/
  transcript : TrS

/-- Output of a corrupted-receiver simulator for `F_sVOLE`: receiver MAC tag vector `w` together
with a simulated receiver transcript. -/
@[ext]
structure VOLEReceiverSimOut (F : Type) (m : ℕ) (TrR : Type) where
  /-- The simulated receiver MAC tag vector `w`. -/
  w : Fin m → F
  /-- The simulated receiver protocol transcript. -/
  transcript : TrR

/-- `ProbComp` sampler realizing the ideal VOLE distribution `voleIdealDist F m`. -/
@[expose] noncomputable def voleIdealComp (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m : ℕ) : ProbComp (VOLECorrelation F m) := do
  let u ← ProbComp.uniform (Fin m → F)
  let v ← ProbComp.uniform (Fin m → F)
  let delta ← ProbComp.uniform F
  return voleSample u v delta

/-- Evaluating `voleIdealComp F m` produces `voleIdealDist F m`. -/
@[simp]
theorem eval_voleIdealComp (F : Type) [CommRing F] [Fintype F] [Nonempty F] (m : ℕ) :
    ProbComp.eval (voleIdealComp F m) = voleIdealDist F m := by
  simp only [voleIdealComp, voleIdealDist, pmf_norm, ProbComp.eval_uniform]

/-- Ideal `F_sVOLE` corrupted-sender distribution: runs `simS` to obtain `(u, v, trS)`, draws an
independent uniform global key `delta : F`, and returns `(voleSample u v delta, trS)`. -/
@[expose] noncomputable def fsVoleCorruptSenderIdeal (F : Type) [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS : Type} (simS : ProbComp (VOLESenderSimOut F m TrS)) :
    ProbComp (VOLECorrelation F m × TrS) := do
  let out ← simS
  let delta ← ProbComp.uniform F
  return (voleSample out.u out.v delta, out.transcript)

/-- Ideal `F_sVOLE` corrupted-receiver distribution: draws a uniform global key `delta : F`, runs
`simR delta` to obtain `(w, trR)`, draws an independent uniform `u : Fin m → F`, and sets
`v i = w i - u i * delta`. -/
@[expose] noncomputable def fsVoleCorruptReceiverIdeal (F : Type) [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrR : Type} (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) :
    ProbComp (VOLECorrelation F m × TrR) := do
  let delta ← ProbComp.uniform F
  let out ← simR delta
  let u ← ProbComp.uniform (Fin m → F)
  return (⟨u, fun i => out.w i - u i * delta, delta, out.w⟩, out.transcript)

/-- Every pair `(corr, trS)` in the support of `fsVoleCorruptSenderIdeal` has a valid VOLE
correlation. -/
theorem valid_of_mem_support_fsVoleCorruptSenderIdeal {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS : Type} {simS : ProbComp (VOLESenderSimOut F m TrS)}
    {p : VOLECorrelation F m × TrS}
    (hp : p ∈ (ProbComp.eval (fsVoleCorruptSenderIdeal F simS)).support) :
    p.1.Valid := by
  supp_cases hp [fsVoleCorruptSenderIdeal] with ⟨out, _, delta, rfl⟩
  exact valid_voleSample out.u out.v delta

/-- Every pair `(corr, trR)` in the support of `fsVoleCorruptReceiverIdeal` has a valid VOLE
correlation. -/
theorem valid_of_mem_support_fsVoleCorruptReceiverIdeal {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrR : Type} {simR : F → ProbComp (VOLEReceiverSimOut F m TrR)}
    {p : VOLECorrelation F m × TrR}
    (hp : p ∈ (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).support) :
    p.1.Valid := by
  supp_cases hp [fsVoleCorruptReceiverIdeal] with ⟨delta, out, _, u, rfl⟩
  intro i
  dsimp only
  ring

end RealizationAndDealers

/-! ### Ideal conditional and one-time-pad masking laws -/

section IdealConditionalLaws

/-- **Sender-view conditional law of `voleIdealDist`:** `(u, v)` is uniformly distributed on
`(Fin m → F) × (Fin m → F)` and `delta` is sampled independently and uniformly from `F`. -/
theorem voleIdealDist_sender_indep_delta (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m : ℕ) :
    voleIdealDist F m =
      (PMF.uniformOfFintype ((Fin m → F) × (Fin m → F))).bind fun uv =>
        (PMF.uniformOfFintype F).map fun delta =>
          voleSample uv.1 uv.2 delta := by
  rw [← PMF.uniformOfFintype_prod]
  simp only [voleIdealDist, pmf_norm, PMF.map]

/-- **Receiver-view conditional law of `voleIdealDist`:** `(delta, w)` is uniformly distributed and
`u : Fin m → F` is sampled independently and uniformly, determining `v i = w i - u i * delta`. -/
theorem voleIdealDist_receiver_indep_u (F : Type) [CommRing F] [Fintype F] [Nonempty F] (m : ℕ) :
    voleIdealDist F m =
      (PMF.uniformOfFintype F).bind fun delta =>
        (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
          (PMF.uniformOfFintype (Fin m → F)).map fun u =>
            ⟨u, fun i => w i - u i * delta, delta, w⟩ := by
  have hshift (delta : F) (u : Fin m → F) :
      ((PMF.uniformOfFintype (Fin m → F)).bind fun v => PMF.pure (voleSample u v delta)) =
        (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
          PMF.pure (⟨u, fun i => w i - u i * delta, delta, w⟩ : VOLECorrelation F m) := by
    rw [← PMF.uniformOfFintype_bind_sub_right (fun i => u i * delta)]
    refine congrArg _ (funext fun w => congrArg PMF.pure ?_)
    ext i
    · rfl
    · rfl
    · rfl
    · simp only [voleSample_w, Pi.sub_apply]
      ring
  have hreorder :
      voleIdealDist F m =
        (PMF.uniformOfFintype F).bind fun delta =>
          (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
            (PMF.uniformOfFintype (Fin m → F)).bind fun v => PMF.pure (voleSample u v delta) := by
    simp only [voleIdealDist, pmf_norm]
    pmf_swap
  rw [hreorder]
  have hsub :
      ((PMF.uniformOfFintype F).bind fun delta =>
          (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
            (PMF.uniformOfFintype (Fin m → F)).bind fun v => PMF.pure (voleSample u v delta)) =
        (PMF.uniformOfFintype F).bind fun delta =>
          (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
            (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
              PMF.pure (⟨u, fun i => w i - u i * delta, delta, w⟩ : VOLECorrelation F m) :=
    congrArg _ (funext fun delta => congrArg _ (funext fun u => hshift delta u))
  rw [hsub]
  pmf_swap

/-- **Exact one-time-pad hiding under `fsVoleCorruptReceiverIdeal`:** for any corrupted-receiver
simulator `simR` and any fixed vector `P : Fin m → F`, `(corr.receiverView, trR, P - corr.u)`
distributes identically to sampling `delta ←$ F`, `(w, trR) ← simR delta`, and an independent
uniform vector `mask ←$ (Fin m → F)`. -/
theorem fsVoleCorruptReceiverIdeal_otp_mask {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrR : Type} (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) (P : Fin m → F) :
    (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).map
        (fun p => (p.1.receiverView, p.2, voleCommitWitness P p.1.u)) =
      (PMF.uniformOfFintype F).bind fun delta =>
        (ProbComp.eval (simR delta)).bind fun out =>
          (PMF.uniformOfFintype (Fin m → F)).map fun mask =>
            ((delta, out.w), out.transcript, mask) := by
  simp only [fsVoleCorruptReceiverIdeal, VOLECorrelation.receiverView, pmf_norm,
    ProbComp.eval_uniform]
  refine congrArg _ (funext fun delta => congrArg _ (funext fun out => ?_))
  calc
    (PMF.uniformOfFintype (Fin m → F)).bind
        (fun u => PMF.pure ((delta, out.w), out.transcript, voleCommitWitness P u)) =
        ((PMF.uniformOfFintype (Fin m → F)).map (voleCommitWitness P)).map
          (fun mask => ((delta, out.w), out.transcript, mask)) := by
      rw [PMF.map_comp, PMF.map]
      rfl
    _ = (PMF.uniformOfFintype (Fin m → F)).map
          (fun mask => ((delta, out.w), out.transcript, mask)) := by
      rw [voleCommitWitness_uniform (R := F) (n := m) P]

end IdealConditionalLaws

/-! ### `F_VOLE` and `F_sVOLE` advantages, hybrid lifts, and `k`-session composition -/

section AdvantagesAndComposition

/-- Distinguishing advantage between a concrete VOLE realization `V` and ideal `F_VOLE` with
corrupted-sender transcript simulator `simS` against `exp`. -/
@[expose] noncomputable def voleCorruptSenderAdvantage {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS)
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.senderTranscript))
    (ProbComp.eval do
      let corr ← voleIdealComp F m
      let trS ← simS corr.senderView
      exp (corr, trS))

/-- Distinguishing advantage between a concrete VOLE realization `V` and ideal `F_VOLE` with
corrupted-receiver transcript simulator `simR` against `exp`. -/
@[expose] noncomputable def voleCorruptReceiverAdvantage {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR)
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.receiverTranscript))
    (ProbComp.eval do
      let corr ← voleIdealComp F m
      let trR ← simR corr.receiverView
      exp (corr, trR))

/-- Distinguishing advantage between a concrete VOLE realization `V` and ideal `F_sVOLE` with
corrupted-sender simulator `simS` against `exp`. -/
@[expose] noncomputable def fsVoleCorruptSenderAdvantage {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F m TrS))
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.senderTranscript))
    (ProbComp.eval (fsVoleCorruptSenderIdeal F simS >>= exp))

/-- Distinguishing advantage between a concrete VOLE realization `V` and ideal `F_sVOLE` with
corrupted-receiver simulator `simR` against `exp`. -/
@[expose] noncomputable def fsVoleCorruptReceiverAdvantage {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR))
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.receiverTranscript))
    (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR >>= exp))

/-- **Corrupted-sender `F_VOLE` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete VOLE realization `V` against `idealGame` by `voleCorruptSenderAdvantage` plus
the `F_VOLE`-hybrid advantage. -/
theorem voleHybrid_corruptSender_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS)
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.senderTranscript))
        idealGame ≤
      voleCorruptSenderAdvantage V simS exp +
        Game.advantage
          (ProbComp.eval do
            let corr ← voleIdealComp F m
            let trS ← simS corr.senderView
            exp (corr, trS))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Corrupted-receiver `F_VOLE` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete VOLE realization `V` against `idealGame` by `voleCorruptReceiverAdvantage`
plus the `F_VOLE`-hybrid advantage. -/
theorem voleHybrid_corruptReceiver_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR)
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.receiverTranscript))
        idealGame ≤
      voleCorruptReceiverAdvantage V simR exp +
        Game.advantage
          (ProbComp.eval do
            let corr ← voleIdealComp F m
            let trR ← simR corr.receiverView
            exp (corr, trR))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Corrupted-sender `F_sVOLE` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete VOLE realization `V` against `idealGame` by `fsVoleCorruptSenderAdvantage`
plus the `F_sVOLE`-hybrid advantage. -/
theorem fsVoleHybrid_corruptSender_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F m TrS))
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.senderTranscript))
        idealGame ≤
      fsVoleCorruptSenderAdvantage V simS exp +
        Game.advantage (ProbComp.eval (fsVoleCorruptSenderIdeal F simS >>= exp)) idealGame :=
  Game.advantage_triangle _ _ _

/-- **Corrupted-receiver `F_sVOLE` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete VOLE realization `V` against `idealGame` by `fsVoleCorruptReceiverAdvantage`
plus the `F_sVOLE`-hybrid advantage. -/
theorem fsVoleHybrid_corruptReceiver_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR))
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.receiverTranscript))
        idealGame ≤
      fsVoleCorruptReceiverAdvantage V simR exp +
        Game.advantage (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR >>= exp)) idealGame :=
  Game.advantage_triangle _ _ _

/-- **Statistical `k`-session corrupted-sender `F_VOLE` composition:** given an all-distinguisher
single-session bound `hV`, bounds the distinguishing advantage across `k` independent sessions by
`k * ε` via `Game.advantage_pi_le_sum`. Computational callers should instead apply
`Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on `Game.piSlotDistinguisher`.
-/
theorem voleRealization_multiSession_corruptSender_le {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m k : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS) {ε : ℝ≥0}
    (hV : ∀ D', voleCorruptSenderAdvantage V simS D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrS) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.senderTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let corr ← voleIdealComp F m
          let trS ← simS corr.senderView
          return (corr, trS)) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.senderTranscript))
    (fun _ : Fin k => do
      let corr ← voleIdealComp F m
      let trS ← simS corr.senderView
      return (corr, trS)) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [voleCorruptSenderAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical `k`-session corrupted-receiver `F_VOLE` composition:** given an all-distinguisher
single-session bound `hV`, bounds the distinguishing advantage across `k` independent sessions by
`k * ε` via `Game.advantage_pi_le_sum`. Computational callers should instead apply
`Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on `Game.piSlotDistinguisher`.
-/
theorem voleRealization_multiSession_corruptReceiver_le {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m k : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR) {ε : ℝ≥0}
    (hV : ∀ D', voleCorruptReceiverAdvantage V simR D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrR) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.receiverTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let corr ← voleIdealComp F m
          let trR ← simR corr.receiverView
          return (corr, trR)) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.receiverTranscript))
    (fun _ : Fin k => do
      let corr ← voleIdealComp F m
      let trR ← simR corr.receiverView
      return (corr, trR)) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [voleCorruptReceiverAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical `k`-session corrupted-sender `F_sVOLE` composition:** given an all-distinguisher
single-session bound `hV`, bounds the distinguishing advantage across `k` independent sessions by
`k * ε` via `Game.advantage_pi_le_sum`. Computational callers should instead apply
`Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on `Game.piSlotDistinguisher`.
-/
theorem fsVoleRealization_multiSession_corruptSender_le {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m k : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F m TrS)) {ε : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrS) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.senderTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k =>
          fsVoleCorruptSenderIdeal F simS) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.senderTranscript))
    (fun _ : Fin k => fsVoleCorruptSenderIdeal F simS) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [fsVoleCorruptSenderAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical `k`-session corrupted-receiver `F_sVOLE` composition:** given an all-distinguisher
single-session bound `hV`, bounds the distinguishing advantage across `k` independent sessions by
`k * ε` via `Game.advantage_pi_le_sum`. Computational callers should instead apply
`Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on `Game.piSlotDistinguisher`.
-/
theorem fsVoleRealization_multiSession_corruptReceiver_le {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m k : ℕ} {TrS TrR : Type} (V : VOLERealization F m TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) {ε : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrR) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.receiverTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k =>
          fsVoleCorruptReceiverIdeal F simR) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.receiverTranscript))
    (fun _ : Fin k => fsVoleCorruptReceiverIdeal F simR) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [fsVoleCorruptReceiverAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

end AdvantagesAndComposition

end Cslib.Crypto.Protocols.VOLE
