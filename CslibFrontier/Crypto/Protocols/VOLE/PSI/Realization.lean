/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed
public import CslibFrontier.Crypto.Protocols.VOLE.Realization
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Generic `VOLERealization` and `F_sVOLE` Composition for Hashed VOLE-PSI

Composes the hashed and shuffled VOLE-PSI protocol
(`CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`, modeled on [RindalSchoppmann2021]) with an
arbitrary transcript-emitting VOLE realization `V : VOLERealization F m TrS TrR` and the ideal
silent-VOLE (`F_sVOLE`) dealers `fsVoleCorruptSenderIdeal` and `fsVoleCorruptReceiverIdeal` from
`CslibFrontier.Crypto.Protocols.VOLE.Realization` ([BoyleCouteauGilboaIshaiKohlScholl2019];
[BoyleCGIKS2019]). This is an original formalization composing those modules; it does not state a
numbered theorem of the cited papers.

Party-role alignment follows `Cslib.Crypto.Protocols.VOLE.VOLECorrelation` (`w i = u i * Δ + v i`):

* **PSI receiver (party 0) = VOLE sender** (holds `Y`, OKVS store `P`, VOLE vectors `(u, v)`, and
  VOLE sender transcript `TrS`): corrupt-receiver (sender-privacy) security composes against
  `fsVoleCorruptSenderIdeal F simS` and `fsVoleCorruptSenderAdvantage V simS` over any finite field
  `[Field F]`. Because `hashedVolePSI_sender_fixed_closeTo` averages only over the uniform global
  key `Δ` for arbitrary fixed `(u, v)`, there is **zero marginal-`v` uniformity penalty**.
* **PSI sender (party 1) = VOLE receiver** (holds `X`, VOLE key and tags `(Δ, w)`, and VOLE
  receiver transcript `TrR`): corrupt-sender (receiver-privacy) security composes against
  `fsVoleCorruptReceiverIdeal F simR` and `fsVoleCorruptReceiverAdvantage V simR` over any finite
  commutative ring `[CommRing F]`, using the exact one-time-pad hiding law
  `fsVoleCorruptReceiverIdeal_otp_mask`.

For any VOLE realization `V` with correlation-validity failure probability
`badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}`, intersection recovery
holds with failure probability (and, via `closeTo_pure_iff`, statistical TV distance) at most
`badProb + nY * X.length / |Digest|` over any `[CommRing F]`
(`hashedVolePSIRealJointOfVole_correct_le`), with zero false negatives whenever every supported
correlation of `V.exec` is valid (`hashedVolePSIRealJointOfVole_no_false_negatives`).

## Scope and limitations

* **Statistical `VOLERealization` composition premise (`hV`):** The generic composition theorems
  `hashedVolePSI_of_vole_receiver_nprom_bound`, `hashedVolePSI_of_vole_sender_nprom_bound`, and
  `hashedVolePSI_of_vole_sender_nprom_bound_of_hasSlack` quantify over arbitrary `ProbComp Bool`
  distinguishers `D'` in `hV`, so statistical or information-theoretic VOLE realizations discharge
  `hV` directly. Instantiating `hV` with a computationally secure PPT VOLE protocol (such as
  Silent-VOLE / PCG) requires an `IsOraclePPT` random-oracle distinguisher layer and
  complexity-preserving reduction certificates (tracked under #5293 and #13167).
* **Algebraic requirements and assumptions:** Correctness, zero false negatives, and corrupt-sender
  (receiver-privacy) NPROM bounds hold over arbitrary finite commutative rings `[CommRing F]`;
  corrupt-receiver (sender-privacy) NPROM bounds require a finite field `[Field F]`. No new
  computational hardness assumptions are introduced.
* **Inherited NPROM and view boundaries:** Fixed oracle-independent inputs `(Y, X)`, empty initial
  lazy-RO caches, uncertified explicit simulators, duplicate-free `X.Nodup` for sender privacy, and
  the base view omissions (`rPairs` and `encode` coins) are inherited from
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`, augmented here with the declared VOLE
  transcript fields `TrS` and `TrR`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSIFullReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSIFullSenderView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSIRealizationExec`: transcript-preserving corrupted
  party views and realization-parameterized joint execution record.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOfVoleCoreComp`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOfVoleCore`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealJointOfVole`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealReceiverOfVole`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealSenderOfVole`: fixed-VOLE `ProbComp`/PMF core
  and concrete `VOLERealization` protocol executions.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIFsSenderDealerRealReceiver`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIFsReceiverDealerRealSender`: ideal `F_sVOLE`-dealer
  hybrid executions.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIFullSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIFullReceiverSim`: explicit transcript-preserving
  NPROM simulators.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealJoint_eq_bind_core`: `hashedVolePSIRealJoint`
  equals `hashedVolePSIOfVoleCore` averaged over `voleIdealDist F m`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOfVoleCore_no_false_negatives`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIOfVoleCore_correct_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealJointOfVole_no_false_negatives`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealJointOfVole_correct_le`: pure statistical
  correctness and zero false negatives for arbitrary `VOLERealization`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_fsVoleReceiver_nprom_bound`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_fsVoleSender_nprom_bound`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_fsVoleSender_nprom_bound_of_hasSlack`: exact
  `F_sVOLE`-ideal-dealer NPROM receiver- and sender-privacy bounds.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_of_vole_receiver_nprom_bound`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_of_vole_sender_nprom_bound`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_of_vole_sender_nprom_bound_of_hasSlack`: generic
  statistical `VOLERealization` composition lifts.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE.PSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal NNReal Matrix

/-! ### 1. Realization-parameterized protocol, transcript views, and explicit simulators -/

section Definitions

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- Corrupted receiver (party 0) view in hashed and shuffled VOLE-PSI instantiated over a concrete
VOLE realization, pairing `HashedVolePSIReceiverView` with the VOLE sender transcript `TrS`. -/
@[ext]
structure HashedVolePSIFullReceiverView (K F Digest TrS : Type) (m nY : ℕ) where
  /-- Base ideal-VOLE receiver view `(Y, P, (u, v), tags)`. -/
  base : HashedVolePSIReceiverView K F Digest m nY
  /-- Declared VOLE sender transcript observed by the PSI receiver. -/
  voleTranscript : TrS

/-- Corrupted sender (party 1) view in hashed and shuffled VOLE-PSI instantiated over a concrete
VOLE realization, pairing `HashedVolePSISenderView` with the VOLE receiver transcript `TrR`. -/
@[ext]
structure HashedVolePSIFullSenderView (K F TrR : Type) (m : ℕ) where
  /-- Base ideal-VOLE sender view `(X, (Δ, w), A)`. -/
  base : HashedVolePSISenderView K F m
  /-- Declared VOLE receiver transcript observed by the PSI sender. -/
  voleTranscript : TrR

/-- Outcome of one joint execution of hashed and shuffled VOLE-PSI instantiated over a
transcript-emitting VOLE realization. -/
@[ext]
structure HashedVolePSIRealizationExec (K F Digest TrS TrR : Type) (m : ℕ) where
  /-- Base hashed VOLE-PSI execution outcome `(store, vole, tags, out, cache)`. -/
  base : HashedVolePSIExec K F Digest m
  /-- Declared VOLE sender transcript (held by the PSI receiver, party 0). -/
  senderTranscript : TrS
  /-- Declared VOLE receiver transcript (held by the PSI sender, party 1). -/
  receiverTranscript : TrR

/-- `ProbComp` core execution of hashed and shuffled VOLE-PSI conditioned on a fixed VOLE
correlation `c`: samples `P ← encode Y`, runs the sender and receiver lazy-RO programs via
`ProbOracleComp.runState` against a fresh memoized uniform oracle `H₂`, shuffles the sender tags,
and derives the receiver output. -/
@[expose] noncomputable def hashedVolePSIOfVoleCoreComp (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (c : VOLECorrelation F m) : ProbComp (HashedVolePSIExec K F Digest m) :=
  let ro := Cslib.memoize fun _ : K × F => ProbComp.uniform Digest
  do
    let P ← encode Y
    let r₁ ← ((senderHashProg O H c P X).runState ro).run []
    let tags ← shuffleListComp r₁.1
    let r₂ ← ((receiverEvalProg O c Y).runState ro).run r₁.2
    return ⟨P, c, tags, hashedVolePSIReceiverOutput tags r₂.1, r₂.2⟩

/-- Core execution distribution of hashed and shuffled VOLE-PSI conditioned on a fixed VOLE
correlation `c`, obtained by evaluating `hashedVolePSIOfVoleCoreComp`. -/
@[expose] noncomputable def hashedVolePSIOfVoleCore (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (c : VOLECorrelation F m) : PMF (HashedVolePSIExec K F Digest m) :=
  ProbComp.eval (hashedVolePSIOfVoleCoreComp (Digest := Digest) O H encode Y X c)

private theorem hashedVolePSIOfVoleCore_eq (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (c : VOLECorrelation F m) :
    hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c =
      (ProbComp.eval (encode Y)).bind fun P =>
        (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
            (senderHashProg O H c P X) []).bind fun r₁ =>
          (shuffleList r₁.1).bind fun tags =>
            (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
                (receiverEvalProg O c Y) r₁.2).map fun r₂ =>
              ⟨P, c, tags, hashedVolePSIReceiverOutput tags r₂.1, r₂.2⟩ := by
  simp only [hashedVolePSIOfVoleCore, hashedVolePSIOfVoleCoreComp, pmf_norm,
    ProbOracleComp.eval_runState, ProbComp.eval_memoize, ProbComp.eval_uniform,
    eval_shuffleListComp, PMF.map]

/-- `hashedVolePSIRealJoint` is `hashedVolePSIOfVoleCore` averaged over `voleIdealDist F m`. -/
theorem hashedVolePSIRealJoint_eq_bind_core [Fintype F] (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    hashedVolePSIRealJoint (Digest := Digest) O H encode Y X =
      (voleIdealDist F m).bind (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X) := by
  simp only [hashedVolePSIRealJoint]
  pmf_swap
  exact (hashedVolePSIOfVoleCore_eq O H encode Y X _).symm

/-- Joint real execution of hashed and shuffled VOLE-PSI instantiated over an arbitrary
`VOLERealization V`. -/
@[expose] noncomputable def hashedVolePSIRealJointOfVole {TrS TrR : Type}
    (V : VOLERealization F m TrS TrR) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF (HashedVolePSIRealizationExec K F Digest TrS TrR m) :=
  (ProbComp.eval V.exec).bind fun out =>
    (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X out.corr).map fun e =>
      ⟨e, out.senderTranscript, out.receiverTranscript⟩

/-- Real joint view-output-cache distribution for corrupt receiver (party 0) over a concrete
`VOLERealization V`, preserving `senderTranscript : TrS`. -/
@[expose] noncomputable def hashedVolePSIRealReceiverOfVole {TrS TrR : Type}
    (V : VOLERealization F m TrS TrR) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullReceiverView K F Digest TrS m nY × (Finset K × PUnit)) ×
      List ((K × F) × Digest)) :=
  (hashedVolePSIRealJointOfVole (Digest := Digest) V O H encode Y X).map fun e =>
    ((⟨⟨Y, e.base.store, e.base.vole.senderView, e.base.tags⟩, e.senderTranscript⟩,
      (e.base.out, PUnit.unit)), e.base.cache)

/-- Real joint view-output-cache distribution for corrupt sender (party 1) over a concrete
`VOLERealization V`, preserving `receiverTranscript : TrR`. -/
@[expose] noncomputable def hashedVolePSIRealSenderOfVole {TrS TrR : Type}
    (V : VOLERealization F m TrS TrR) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullSenderView K F TrR m × (Finset K × PUnit)) ×
      List ((K × F) × Digest)) :=
  (hashedVolePSIRealJointOfVole (Digest := Digest) V O H encode Y X).map fun e =>
    ((⟨⟨X, e.base.vole.receiverView, voleReceiverMessage e.base.vole e.base.store⟩,
        e.receiverTranscript⟩, (e.base.out, PUnit.unit)), e.base.cache)

/-- Hybrid corrupt-receiver (party 0) distribution using the ideal `F_sVOLE` corrupted-sender
dealer `fsVoleCorruptSenderIdeal F simS`. -/
@[expose] noncomputable def hashedVolePSIFsSenderDealerRealReceiver [Fintype F] {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F m TrS)) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullReceiverView K F Digest TrS m nY × (Finset K × PUnit)) ×
      List ((K × F) × Digest)) :=
  (ProbComp.eval (fsVoleCorruptSenderIdeal F simS)).bind fun (c, trS) =>
    (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
      ((⟨⟨Y, e.store, e.vole.senderView, e.tags⟩, trS⟩, (e.out, PUnit.unit)), e.cache)

/-- Hybrid corrupt-sender (party 1) distribution using the ideal `F_sVOLE` corrupted-receiver
dealer `fsVoleCorruptReceiverIdeal F simR`. -/
@[expose] noncomputable def hashedVolePSIFsReceiverDealerRealSender [Fintype F] {TrR : Type}
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIFullSenderView K F TrR m × (Finset K × PUnit)) ×
      List ((K × F) × Digest)) :=
  (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun (c, trR) =>
    (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
      ((⟨⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩, trR⟩,
        (e.out, PUnit.unit)), e.cache)

/-- Explicit transcript-preserving NPROM simulator for corrupt sender (party 1): samples uniform
`Δ`, runs `simR Δ` to obtain `(w, trR)`, samples a uniform masked OKVS commitment `A`, and queries
`H₂` on the exact adjusted sender OPRF points. -/
@[expose] noncomputable def hashedVolePSIFullSenderSim [Fintype F] {TrR : Type}
    (O : LinearOKVS K F m) (H : K → F) (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) :
    MPC.NPROMSimulator (List K) PUnit PUnit (HashedVolePSIFullSenderView K F TrR m)
      (K × F) Digest where
  sim X _ _ := do
    let Δ ← ProbOracleComp.sample (ProbComp.uniform F)
    let out ← ProbOracleComp.sample (simR Δ)
    let A ← ProbOracleComp.sample (ProbComp.uniform (Fin m → F))
    let B := voleAdjustReceiver out.w A Δ
    let _ ← (X.map fun x => (x, O.decode B x - Δ * H x)).mapM
      fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q
    return ⟨⟨X, (Δ, out.w), A⟩, out.transcript⟩

/-- Explicit transcript-preserving NPROM simulator for corrupt receiver (party 0): samples
`P ← encode Y`, runs `simS` to obtain `(u, v, trS)`, and runs `hashedVolePSIReceiverSimFixed`. -/
@[expose] noncomputable def hashedVolePSIFullReceiverSim {TrS : Type} (O : LinearOKVS K F m)
    (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (simS : ProbComp (VOLESenderSimOut F m TrS)) :
    MPC.NPROMSimulator (Fin nY → K) (Finset K) ℕ
      (HashedVolePSIFullReceiverView K F Digest TrS m nY) (K × F) Digest where
  sim Y inter nX := do
    let P ← ProbOracleComp.sample (encode Y)
    let out ← ProbOracleComp.sample simS
    let base ← hashedVolePSIReceiverSimFixed O Y inter nX P out.u out.v
    return ⟨base, out.transcript⟩

end Definitions

/-! ### 2. Pure statistical correctness and zero false negatives for arbitrary `VOLERealization` -/

section Correctness

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- **Zero false negatives for any valid VOLE correlation:** whenever `c.Valid` holds and every
store `P` produced by `encode Y` decodes `H` on `Y`, every supported execution of
`hashedVolePSIOfVoleCore` includes the full intersection `X ∩ Y` in `e.out`. -/
theorem hashedVolePSIOfVoleCore_no_false_negatives (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    {c : VOLECorrelation F m} (hc : c.Valid)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {e : HashedVolePSIExec K F Digest m}
    (he : e ∈ (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ e.out := by
  rw [hashedVolePSIOfVoleCore_eq] at he
  supp_cases he with
    ⟨P, hP, ⟨sTags, cache₁⟩, hs, tags, htags, ⟨rPairs, cache₂⟩, hr, rfl⟩
  obtain ⟨hslen, hslk, -⟩ := RandomOracle.mem_support_runWith_memoize_mapM_query _ _ [] hs
  exact hashedVolePSI_fixed_no_false_negatives O H X hc (hEnc P hP)
    (by simpa only [List.length_map] using hslen)
    (fun i hi => by have h := hslk i (by simpa using hi); rwa [List.getElem_map] at h)
    (fun _ => (shuffleList_mem_support htags).mem_iff) hr

/-- **Core correctness for any valid VOLE correlation:** whenever `c.Valid` holds and every store
`P` produced by `encode Y` decodes `H` on `Y`, `hashedVolePSIOfVoleCore` fails to recover `X ∩ Y`
with probability at most `nY * X.length / |Digest|`. -/
theorem hashedVolePSIOfVoleCore_correct_le (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    {c : VOLECorrelation F m} (hc : c.Valid)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) :
    (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).toOuterMeasure
        {e | e.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      (nY * X.length : ℝ≥0∞) / Fintype.card Digest := by
  rw [hashedVolePSIOfVoleCore_eq]
  let ε : ℝ≥0∞ := (nY * X.length : ℝ≥0∞) / Fintype.card Digest
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun P hP _ => ?_).trans_eq (by simp [ε])
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun sc hsc _ => ?_).trans_eq (by simp)
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun tags htags _ => ?_).trans_eq (by simp)
  rw [PMF.toOuterMeasure_map_apply]
  exact hashedVolePSI_fixed_correct_le O H X hc (hEnc P hP) hsc htags

/-- **Zero false negatives for a valid VOLE realization:** whenever every correlation in the
support of `V.exec` satisfies `Valid` and `encode Y` decodes `H` on `Y`, every supported execution
of `hashedVolePSIRealJointOfVole` includes `X ∩ Y` in `e.base.out`. -/
theorem hashedVolePSIRealJointOfVole_no_false_negatives {TrS TrR : Type}
    (V : VOLERealization F m TrS TrR) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hValid : ∀ out ∈ (ProbComp.eval V.exec).support, out.corr.Valid)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {e : HashedVolePSIRealizationExec K F Digest TrS TrR m}
    (he : e ∈ (hashedVolePSIRealJointOfVole (Digest := Digest) V O H encode Y X).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out := by
  supp_cases he [hashedVolePSIRealJointOfVole] with ⟨out, hout, e₀, he₀, rfl⟩
  exact hashedVolePSIOfVoleCore_no_false_negatives O H encode Y X (hValid out hout) hEnc he₀

/-- **Correctness for an arbitrary VOLE realization:** for any `V : VOLERealization F m TrS TrR`
with correlation-validity failure probability `badProb`, `hashedVolePSIRealJointOfVole` fails to
recover `X ∩ Y` with probability at most `badProb + nY * X.length / |Digest|`. -/
theorem hashedVolePSIRealJointOfVole_correct_le {TrS TrR : Type}
    (V : VOLERealization F m TrS TrR) (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) :
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    (hashedVolePSIRealJointOfVole (Digest := Digest) V O H encode Y X).toOuterMeasure
        {e | e.base.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      badProb + (nY * X.length : ℝ≥0∞) / Fintype.card Digest := by
  dsimp only [hashedVolePSIRealJointOfVole]
  refine PMF.toOuterMeasure_bind_le_add (ProbComp.eval V.exec) _ {out | ¬ out.corr.Valid} _ _
    fun out _ hgood => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact hashedVolePSIOfVoleCore_correct_le O H encode Y X (not_not.mp hgood) hEnc

/-- Replacing `e.out` with the exact ideal intersection in any valid-support VOLE-correlation
distribution moves any view-and-cache projection by at most `nY * X.length / |Digest|`. -/
private theorem hashedVolePSI_ofVole_closeTo_idealOut {Tr View : Type} (O : LinearOKVS K F m)
    (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (μ : PMF (VOLECorrelation F m × Tr))
    (hValid : ∀ p ∈ μ.support, p.1.Valid)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    (proj : HashedVolePSIExec K F Digest m → Tr → View) :
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    CloseTo
      (μ.bind fun (c, tr) =>
        (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
          ((proj e tr, idealOut), e.cache))
      (μ.bind fun (c, tr) =>
        (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
          ((proj e tr, (e.out, PUnit.unit)), e.cache))
      ((((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0) : ℝ≥0∞) := by
  intro idealOut
  refine CloseTo.bind_right μ fun ⟨c, tr⟩ hmem => ?_
  have hct := Interactive.CloseTo.bind_of_eq_on
    (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c)
    (PMF.pure ∘ fun e => ((proj e tr, idealOut), e.cache))
    (PMF.pure ∘ fun e => ((proj e tr, (e.out, PUnit.unit)), e.cache))
    {e | e.out ≠ X.toFinset ∩ Finset.univ.image Y}
    (fun e _ he => by simp_all [idealOut])
  simp only [PMF.bind_pure_comp] at hct
  exact hct.mono (by
    simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] using
      hashedVolePSIOfVoleCore_correct_le (Digest := Digest) O H encode Y X (hValid _ hmem) hEnc)

private theorem hashedVolePSI_ofVole_oracleDistAdvantage_le {Tr View : Type} (O : LinearOKVS K F m)
    (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (μ : PMF (VOLECorrelation F m × Tr))
    (hValid : ∀ p ∈ μ.support, p.1.Valid)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    (proj : HashedVolePSIExec K F Digest m → Tr → View)
    (idealDist : PMF ((View × (Finset K × PUnit)) × List ((K × F) × Digest)))
    (D : View × (Finset K × PUnit) → ProbOracleComp (fun _ : K × F => Digest) Bool)
    {εMid : ℝ≥0}
    (hMid : Game.advantage
      (Game.runOracleDistinguisher (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        idealDist D)
      (Game.runOracleDistinguisher (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        (μ.bind fun (c, tr) =>
          (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
            ((proj e tr, (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)), e.cache)) D) ≤ εMid) :
    Game.oracleDistAdvantage (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        idealDist
        (μ.bind fun (c, tr) =>
          (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
            ((proj e tr, (e.out, PUnit.unit)), e.cache)) D ≤
      ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest + εMid := by
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  have h1 := Game.oracleDistAdvantage_le_of_closeTo (Cslib.memoize dist)
    (hashedVolePSI_ofVole_closeTo_idealOut (Digest := Digest) O H encode Y X μ hValid hEnc proj) D
  unfold Game.oracleDistAdvantage at h1 ⊢
  rw [add_comm]
  game_trans [Game.runOracleDistinguisher (Cslib.memoize dist)
    (μ.bind fun (c, tr) =>
      (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
        ((proj e tr, (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)), e.cache)) D] using [hMid, h1]

end Correctness

/-! ### 3. Exact `F_sVOLE`-ideal-dealer NPROM security -/

section FsVoleReceiverPrivacy

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- **Exact `F_sVOLE`-ideal-dealer NPROM receiver privacy (corrupt PSI sender = corrupt VOLE
receiver, party 1):** over any finite commutative ring `F`, `hashedVolePSIFullSenderSim` achieves
concrete NPROM distinguishing advantage at most `nY * X.length / |Digest|` against every
`qD`-query-bounded adaptive distinguisher whenever `encode Y` decodes `H` on `Y`. -/
theorem hashedVolePSI_fsVoleReceiver_nprom_bound {TrR : Type}
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR))
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIFsReceiverDealerRealSender (Digest := Digest) simR O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
      (hashedVolePSIFullSenderSim (Digest := Digest) O H simR)
      (fun Y _ => ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
      (fun _ X _ _ => ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest) := by
  intro Y X hEnc qD D _
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  let proj : HashedVolePSIExec K F Digest m → TrR → HashedVolePSIFullSenderView K F TrR m :=
    fun e trR => ⟨⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩, trR⟩
  refine (hashedVolePSI_ofVole_oracleDistAdvantage_le (Digest := Digest) O H encode Y X
    (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR))
    (fun _ hp => valid_of_mem_support_fsVoleCorruptReceiverIdeal hp) hEnc proj _ D (εMid := 0)
    ?_).trans_eq (add_zero _)
  suffices hmid :
      Game.runOracleDistinguisher (Cslib.memoize dist)
          ((ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).bind fun (c, trR) =>
            (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
              ((proj e trR, idealOut), e.cache)) D =
        Game.runOracleDistinguisher (Cslib.memoize dist)
          (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
            (hashedVolePSIFullSenderSim (Digest := Digest) O H simR) Y X) D by
    rw [hmid, Game.advantage_self]
  trans (ProbComp.eval (encode Y)).bind fun _ =>
    Game.runOracleDistinguisher (Cslib.memoize dist)
      (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
        (hashedVolePSIFullSenderSim (Digest := Digest) O H simR) Y X) D
  · simp only [Game.runOracleDistinguisher, hashedVolePSIOfVoleCore_eq, proj,
      MPC.twoPartyIdealPROM, MPC.NPROMSimulator.toPROM, ProbOracleComp.runWith_map, Prod.map,
      hashedVolePSIFunctionality, hashedVolePSIFullSenderSim, MPC.twoPartyTuple_one,
      ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_uniform, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def,
      List.append_nil, id_eq]
    pmf_swap with P
    let F_cont : (F × (Fin m → F)) × TrR × (Fin m → F) → Game := fun ((Δ, w), trR, A) =>
      (ProbOracleComp.runWith (Cslib.memoize dist)
        ((X.map fun x => (x, O.decode (voleAdjustReceiver w A Δ) x - Δ * H x)).mapM
          fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q) []).bind
        fun r₁ => (ProbOracleComp.runWith (Cslib.memoize dist)
          (D (⟨⟨X, (Δ, w), A⟩, trR⟩, idealOut)) r₁.2).map Prod.fst
    trans ((ProbComp.eval (fsVoleCorruptReceiverIdeal F simR)).map
      (fun p => (p.1.receiverView, p.2, voleCommitWitness P p.1.u))).bind F_cont
    · rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ⟨c, trR⟩ =>
        congrArg (PMF.bind _) (funext fun ⟨_, cache₁⟩ => ?_))
      dsimp only [F_cont, Function.comp_def]
      rw [PMF.bind_const]
      exact RandomOracle.runWith_memoize_discard_prog dist (receiverEvalProg O c Y) _ cache₁
    · rw [fsVoleCorruptReceiverIdeal_otp_mask simR P]
      simp only [F_cont, pmf_norm, Function.comp_def]
      rfl
  · exact PMF.bind_const _ _

end FsVoleReceiverPrivacy

section FsVoleSenderPrivacy

variable {K F Digest : Type} [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- **Exact `F_sVOLE`-ideal-dealer NPROM sender privacy (corrupt PSI receiver = corrupt VOLE
sender, party 0, general encoder):** over any finite field `F`, `hashedVolePSIFullReceiverSim`
achieves concrete NPROM distinguishing advantage at most
`nY * X.length / |Digest| + qD / |F| + εColl Y X` with zero marginal-`v` uniformity penalty. -/
theorem hashedVolePSI_fsVoleSender_nprom_bound {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F m TrS))
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (εColl : (Fin nY → K) → List K → ℝ≥0) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIFsSenderDealerRealReceiver (Digest := Digest) simS O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIFullReceiverSim (Digest := Digest) O encode simS)
      (fun Y X => X.Nodup ∧
        (∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) ∧
        (ProbComp.eval (encode Y)).toOuterMeasure
          {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤ εColl Y X)
      (fun Y X qD _ =>
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          (qD : ℝ≥0) / Fintype.card F + εColl Y X) := by
  intro Y X ⟨hXnd, hEnc, hColl⟩ qD D hD
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let proj : HashedVolePSIExec K F Digest m → TrS →
      HashedVolePSIFullReceiverView K F Digest TrS m nY :=
    fun e trS => ⟨⟨Y, e.store, e.vole.senderView, e.tags⟩, trS⟩
  refine (hashedVolePSI_ofVole_oracleDistAdvantage_le (Digest := Digest) O H encode Y X
    (ProbComp.eval (fsVoleCorruptSenderIdeal F simS))
    (fun _ hp => valid_of_mem_support_fsVoleCorruptSenderIdeal hp) hEnc proj _ D
    (εMid := (qD : ℝ≥0) / Fintype.card F + εColl Y X) ?_).trans_eq (add_assoc _ _ _).symm
  let D' : TrS → HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool :=
    fun trS r => D (⟨r.1, trS⟩, r.2)
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  have hmid_eq :
      Game.runOracleDistinguisher (Cslib.memoize dist)
          ((ProbComp.eval (fsVoleCorruptSenderIdeal F simS)).bind fun (c, trS) =>
            (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
              ((proj e trS, idealOut), e.cache)) D =
        (ProbComp.eval (encode Y)).bind fun P =>
          (ProbComp.eval simS).bind fun out =>
            (PMF.uniformOfFintype F).bind fun Δ =>
              hashedVolePSISenderMidGame O H Y X P out.u out.v Δ (D' out.transcript) := by
    simp only [Game.runOracleDistinguisher, hashedVolePSIOfVoleCore_eq, proj, idealOut,
      fsVoleCorruptSenderIdeal, hashedVolePSISenderMidGame, D', VOLECorrelation.senderView,
      voleSample, ProbComp.eval_uniform, pmf_norm, Function.comp_def]
    pmf_swap
  have hsim_eq : Game.runOracleDistinguisher (Cslib.memoize dist)
      (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
        (hashedVolePSIFullReceiverSim (Digest := Digest) O encode simS) Y X) D =
      (ProbComp.eval (encode Y)).bind fun P =>
        (ProbComp.eval simS).bind fun out =>
          (ProbOracleComp.runWith (Cslib.memoize dist)
            (hashedVolePSIReceiverSimFixed O Y (X.toFinset ∩ Finset.univ.image Y) X.length
              P out.u out.v) []).bind fun r =>
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (D' out.transcript (r.1, idealOut)) r.2).map Prod.fst := by
    simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, MPC.NPROMSimulator.toPROM,
      ProbOracleComp.runWith_map, Prod.map, hashedVolePSIFunctionality,
      hashedVolePSIFullReceiverSim, MPC.twoPartyTuple_zero, ProbComp.eval_pure,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      D', idealOut, pmf_norm, Function.comp_def, List.append_nil, id_eq]
    rfl
  rw [Game.advantage_comm, ← Game.closeTo_iff_advantage_le, hmid_eq, hsim_eq]
  let badP : Set (Fin m → F) := {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x}
  let δ : ℝ≥0∞ := (((qD : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
  refine (CloseTo.bind_of_bad (ProbComp.eval (encode Y)) badP (δ := δ) fun P hP hgood =>
    CloseTo.bind_right (ProbComp.eval simS) fun out _ => ?_).mono ?_
  · simpa [δ, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] using
      hashedVolePSI_sender_fixed_closeTo O H Y X P out.u out.v hXnd (hEnc P hP)
        (fun x hx hnot heq => hgood ⟨x, hx, hnot, heq⟩) (D' out.transcript) (fun _ => hD _)
  · rw [ENNReal.coe_add, add_comm]
    exact add_le_add le_rfl hColl

/-- **Exact `F_sVOLE`-ideal-dealer NPROM sender privacy for a slack OKVS (`OKVS.encodeComp`):**
discharges the non-member decode-collision premise via `O.HasSlack nY`, yielding concrete NPROM
distinguishing advantage at most `nY * X.length / |Digest| + (qD + X.length) / |F|`. -/
theorem hashedVolePSI_fsVoleSender_nprom_bound_of_hasSlack {TrS : Type}
    (simS : ProbComp (VOLESenderSimOut F m TrS)) (O : LinearOKVS K F m)
    (hSlack : O.HasSlack nY) (Rinv : (Fin nY → K) → Matrix (Fin m) (Fin nY) F) (H : K → F) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIFsSenderDealerRealReceiver (Digest := Digest) simS O H
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)))
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIFullReceiverSim (Digest := Digest) O
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)) simS)
      (fun Y X => X.Nodup ∧ O.rowMatrix Y * Rinv Y = 1)
      (fun _ X qD _ =>
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          ((qD + X.length : ℕ) : ℝ≥0) / Fintype.card F) := by
  intro Y X ⟨hXnd, hR⟩ qD D hD
  have hEnc : ∀ P ∈ (ProbComp.eval (encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))).support,
      ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  have h := hashedVolePSI_fsVoleSender_nprom_bound (Digest := Digest) simS O H
    (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))
    (fun _ X => (X.length : ℝ≥0) / Fintype.card F) Y X
    ⟨hXnd, hEnc, hashedVolePSI_encodeComp_collision_le O hSlack (Rinv Y) H Y X⟩ qD D hD
  refine h.trans_eq ?_
  dsimp only
  rw [add_assoc, ← add_div, Nat.cast_add]

end FsVoleSenderPrivacy

/-! ### 4. Generic statistical `VOLERealization` composition lifts -/

section VoleRealizationLifts

private noncomputable def voleDistTail {K F Digest View Tr : Type} [DecidableEq K] [CommRing F]
    [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (Y : Fin nY → K) (X : List K)
    (proj : HashedVolePSIExec K F Digest m → Tr → View)
    (D : View × (Finset K × PUnit) → ProbOracleComp (fun _ : K × F => Digest) Bool) :
    VOLECorrelation F m × Tr → ProbComp Bool := fun (c, tr) => do
  let e ← hashedVolePSIOfVoleCoreComp (Digest := Digest) O H encode Y X c
  let res ← ((D (proj e tr, (e.out, PUnit.unit))).runState
    (Cslib.memoize fun _ : K × F => ProbComp.uniform Digest)).run e.cache
  return res.1

private theorem eval_voleDistTail {K F Digest View Tr : Type} [DecidableEq K] [CommRing F]
    [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (Y : Fin nY → K) (X : List K)
    (proj : HashedVolePSIExec K F Digest m → Tr → View)
    (D : View × (Finset K × PUnit) → ProbOracleComp (fun _ : K × F => Digest) Bool)
    (μ : ProbComp (VOLECorrelation F m × Tr)) :
    ProbComp.eval (μ >>= voleDistTail (Digest := Digest) O H encode Y X proj D) =
      Game.runOracleDistinguisher
        (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        ((ProbComp.eval μ).bind fun (c, tr) =>
          (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
            ((proj e tr, (e.out, PUnit.unit)), e.cache)) D := by
  simp only [voleDistTail, hashedVolePSIOfVoleCore, Game.runOracleDistinguisher, pmf_norm,
    ProbOracleComp.eval_runState, ProbComp.eval_memoize, ProbComp.eval_uniform, Function.comp_def,
    PMF.map]

private theorem oracleDistAdvantage_le_of_voleHybrid {K F Digest Tr View : Type} [DecidableEq K]
    [CommRing F] [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    {m nY : ℕ} (realVole idealVole : ProbComp (VOLECorrelation F m × Tr))
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (Y : Fin nY → K) (X : List K)
    (proj : HashedVolePSIExec K F Digest m → Tr → View)
    (idealDist : PMF ((View × (Finset K × PUnit)) × List ((K × F) × Digest)))
    (D : View × (Finset K × PUnit) → ProbOracleComp (fun _ : K × F => Digest) Bool)
    {ε₁ ε₂ : ℝ≥0}
    (h1 : Game.advantage
      (ProbComp.eval (realVole >>= voleDistTail (Digest := Digest) O H encode Y X proj D))
      (ProbComp.eval (idealVole >>= voleDistTail (Digest := Digest) O H encode Y X proj D)) ≤ ε₁)
    (h2 : Game.oracleDistAdvantage
      (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest) idealDist
      ((ProbComp.eval idealVole).bind fun (c, tr) =>
        (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
          ((proj e tr, (e.out, PUnit.unit)), e.cache)) D ≤ ε₂) :
    Game.oracleDistAdvantage
      (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest) idealDist
      ((ProbComp.eval realVole).bind fun (c, tr) =>
        (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
          ((proj e tr, (e.out, PUnit.unit)), e.cache)) D ≤ ε₁ + ε₂ := by
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  rw [eval_voleDistTail (Digest := Digest) O H encode Y X proj D realVole,
    eval_voleDistTail (Digest := Digest) O H encode Y X proj D idealVole,
    Game.advantage_comm] at h1
  rw [Game.oracleDistAdvantage] at h2 ⊢
  rw [add_comm]
  game_trans [Game.runOracleDistinguisher (Cslib.memoize dist)
    ((ProbComp.eval idealVole).bind fun (c, tr) =>
      (hashedVolePSIOfVoleCore (Digest := Digest) O H encode Y X c).map fun e =>
        ((proj e tr, (e.out, PUnit.unit)), e.cache)) D] using [h2, h1]

/-- **Statistical (all-distinguisher) corrupt-sender (receiver-privacy) NPROM composition for any
`VOLERealization`:** over any finite commutative ring `F`, replacing ideal `F_sVOLE` with any
`V : VOLERealization F m TrS TrR` whose `fsVoleCorruptReceiverAdvantage` against `simR` is at most
`εV` for every `ProbComp Bool` distinguisher `D'` yields concrete NPROM distinguishing advantage at
most `εV + nY * X.length / |Digest|`. -/
theorem hashedVolePSI_of_vole_receiver_nprom_bound {K F Digest TrS TrR : Type}
    [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
    [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}
    (V : VOLERealization F m TrS TrR)
    (simR : F → ProbComp (VOLEReceiverSimOut F m TrR)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ εV)
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIRealSenderOfVole (Digest := Digest) V O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
      (hashedVolePSIFullSenderSim (Digest := Digest) O H simR)
      (fun Y _ => ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
      (fun _ X _ _ => εV + ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest) := by
  intro Y X hEnc qD D hD
  let proj : HashedVolePSIExec K F Digest m → TrR → HashedVolePSIFullSenderView K F TrR m :=
    fun e trR => ⟨⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩, trR⟩
  let realVole : ProbComp (VOLECorrelation F m × TrR) := do
    let out ← V.exec
    return (out.corr, out.receiverTranscript)
  have h1 : Game.advantage
      (ProbComp.eval (realVole >>= voleDistTail (Digest := Digest) O H encode Y X proj D))
      (ProbComp.eval (fsVoleCorruptReceiverIdeal F simR >>=
        voleDistTail (Digest := Digest) O H encode Y X proj D)) ≤ εV := by
    simpa only [realVole, fsVoleCorruptReceiverAdvantage, bind_assoc, pure_bind] using
      hV (voleDistTail (Digest := Digest) O H encode Y X proj D)
  have h2 := hashedVolePSI_fsVoleReceiver_nprom_bound (Digest := Digest) simR O H encode Y X
    hEnc qD D hD
  have h := oracleDistAdvantage_le_of_voleHybrid (Digest := Digest) realVole
    (fsVoleCorruptReceiverIdeal F simR) O H encode Y X proj _ D h1 h2
  simpa only [realVole, hashedVolePSIRealSenderOfVole, hashedVolePSIRealJointOfVole, proj,
    pmf_norm] using h

/-- **Statistical (all-distinguisher) corrupt-receiver (sender-privacy) NPROM composition for any
`VOLERealization` (general encoder):** over any finite field `F`, replacing ideal `F_sVOLE` with
any `V : VOLERealization F m TrS TrR` whose `fsVoleCorruptSenderAdvantage` against `simS` is at
most `εV` for every `ProbComp Bool` distinguisher `D'` yields concrete NPROM distinguishing
advantage at most `εV + (nY * X.length / |Digest| + qD / |F| + εColl Y X)` (with zero marginal-`v`
penalty). -/
theorem hashedVolePSI_of_vole_sender_nprom_bound {K F Digest TrS TrR : Type}
    [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}
    (V : VOLERealization F m TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F m TrS)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ εV)
    (O : LinearOKVS K F m) (H : K → F) (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (εColl : (Fin nY → K) → List K → ℝ≥0) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIRealReceiverOfVole (Digest := Digest) V O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIFullReceiverSim (Digest := Digest) O encode simS)
      (fun Y X => X.Nodup ∧
        (∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) ∧
        (ProbComp.eval (encode Y)).toOuterMeasure
          {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤ εColl Y X)
      (fun Y X qD _ =>
        εV + (((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          (qD : ℝ≥0) / Fintype.card F + εColl Y X)) := by
  intro Y X hValid qD D hD
  let proj : HashedVolePSIExec K F Digest m → TrS →
      HashedVolePSIFullReceiverView K F Digest TrS m nY :=
    fun e trS => ⟨⟨Y, e.store, e.vole.senderView, e.tags⟩, trS⟩
  let realVole : ProbComp (VOLECorrelation F m × TrS) := do
    let out ← V.exec
    return (out.corr, out.senderTranscript)
  have h1 : Game.advantage
      (ProbComp.eval (realVole >>= voleDistTail (Digest := Digest) O H encode Y X proj D))
      (ProbComp.eval (fsVoleCorruptSenderIdeal F simS >>=
        voleDistTail (Digest := Digest) O H encode Y X proj D)) ≤ εV := by
    simpa only [realVole, fsVoleCorruptSenderAdvantage, bind_assoc, pure_bind] using
      hV (voleDistTail (Digest := Digest) O H encode Y X proj D)
  have h2 := hashedVolePSI_fsVoleSender_nprom_bound (Digest := Digest) simS O H encode εColl Y X
    hValid qD D hD
  have h := oracleDistAdvantage_le_of_voleHybrid (Digest := Digest) realVole
    (fsVoleCorruptSenderIdeal F simS) O H encode Y X proj _ D h1 h2
  simpa only [realVole, hashedVolePSIRealReceiverOfVole, hashedVolePSIRealJointOfVole, proj,
    pmf_norm] using h

/-- **Statistical (all-distinguisher) corrupt-receiver (sender-privacy) NPROM composition for any
`VOLERealization` with a slack OKVS (`OKVS.encodeComp`):** given an all-distinguisher `F_sVOLE`
bound `hV`, discharges the non-member decode-collision premise via `O.HasSlack nY`, yielding
concrete NPROM distinguishing advantage at most
`εV + (nY * X.length / |Digest| + (qD + X.length) / |F|)`. -/
theorem hashedVolePSI_of_vole_sender_nprom_bound_of_hasSlack {K F Digest TrS TrR : Type}
    [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}
    (V : VOLERealization F m TrS TrR)
    (simS : ProbComp (VOLESenderSimOut F m TrS)) {εV : ℝ≥0}
    (hV : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ εV)
    (O : LinearOKVS K F m) (hSlack : O.HasSlack nY)
    (Rinv : (Fin nY → K) → Matrix (Fin m) (Fin nY) F) (H : K → F) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIRealReceiverOfVole (Digest := Digest) V O H
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)))
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIFullReceiverSim (Digest := Digest) O
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)) simS)
      (fun Y X => X.Nodup ∧ O.rowMatrix Y * Rinv Y = 1)
      (fun _ X qD _ =>
        εV + (((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          ((qD + X.length : ℕ) : ℝ≥0) / Fintype.card F)) := by
  intro Y X ⟨hXnd, hR⟩ qD D hD
  have hEnc : ∀ P ∈ (ProbComp.eval (encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))).support,
      ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  have h := hashedVolePSI_of_vole_sender_nprom_bound (Digest := Digest) V simS hV O H
    (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))
    (fun _ X => (X.length : ℝ≥0) / Fintype.card F) Y X
    ⟨hXnd, hEnc, hashedVolePSI_encodeComp_collision_le O hSlack (Rinv Y) H Y X⟩ qD D hD
  refine h.trans_eq ?_
  dsimp only
  rw [add_assoc, ← add_div, Nat.cast_add]

end VoleRealizationLifts

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `vandermondeOKVS (ZMod 17) 4` (`Digest = Fin 32`, `Y = ![1, 2]`,
`X = [1, 3]`, `qD = 1`) instantiated with the exact `voleIdealComp` realization (`εV = 0`):
instantiates zero false negatives, statistical TV correctness (`4 / 32 < 1`), receiver privacy
(`4 / 32 < 1`), and slack-OKVS sender privacy (`4 / 32 + 3 / 17 = 41 / 136 < 1`). -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : LinearOKVS (ZMod 17) (ZMod 17) 4 := vandermondeOKVS (ZMod 17) 4
    let Rinv : (Fin 2 → ZMod 17) → Matrix (Fin 4) (Fin 2) (ZMod 17) :=
      fun Y' => rightInvOrZero (O.rowMatrix Y')
    let H : ZMod 17 → ZMod 17 := fun x => x ^ 2
    let encode := fun Y' => encodeComp (O.rowMatrix Y') (Rinv Y') (H ∘ Y')
    let Y : Fin 2 → ZMod 17 := ![1, 2]
    let X : List (ZMod 17) := [1, 3]
    let V : VOLERealization (ZMod 17) 4 PUnit PUnit :=
      ⟨do let c ← voleIdealComp (ZMod 17) 4; return ⟨c, PUnit.unit, PUnit.unit⟩⟩
    let simR : ZMod 17 → ProbComp (VOLEReceiverSimOut (ZMod 17) 4 PUnit) :=
      fun _ => do let w ← ProbComp.uniform (Fin 4 → ZMod 17); return ⟨w, PUnit.unit⟩
    let simS : ProbComp (VOLESenderSimOut (ZMod 17) 4 PUnit) := do
      let u ← ProbComp.uniform (Fin 4 → ZMod 17)
      let v ← ProbComp.uniform (Fin 4 → ZMod 17)
      return ⟨u, v, PUnit.unit⟩
    (∀ e ∈ (hashedVolePSIRealJointOfVole (Digest := Fin 32) V O H encode Y X).support,
        X.toFinset ∩ Finset.univ.image Y ⊆ e.base.out) ∧
    CloseTo
      ((hashedVolePSIRealJointOfVole (Digest := Fin 32) V O H encode Y X).map (·.base.out))
      (PMF.pure (X.toFinset ∩ Finset.univ.image Y))
      ((2 * X.length : ℝ≥0∞) / Fintype.card (Fin 32)) ∧
    (∀ D, (∀ x, (D x).IsQueryBounded 1) →
      Game.oracleDistAdvantage
        (Cslib.memoize fun _ : ZMod 17 × ZMod 17 => PMF.uniformOfFintype (Fin 32))
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := ZMod 17) (nY := 2)) 1
          (hashedVolePSIFullSenderSim (Digest := Fin 32) O H simR) Y X)
        (hashedVolePSIRealSenderOfVole (Digest := Fin 32) V O H encode Y X) D ≤
        0 + ((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32)) ∧
    (∀ D, (∀ x, (D x).IsQueryBounded 1) →
      Game.oracleDistAdvantage
        (Cslib.memoize fun _ : ZMod 17 × ZMod 17 => PMF.uniformOfFintype (Fin 32))
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := ZMod 17) (nY := 2)) 0
          (hashedVolePSIFullReceiverSim (Digest := Fin 32) O encode simS) Y X)
        (hashedVolePSIRealReceiverOfVole (Digest := Fin 32) V O H encode Y X) D ≤
        0 + (((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32) +
          ((1 + X.length : ℕ) : ℝ≥0) / Fintype.card (ZMod 17))) ∧
    (((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32) +
      ((1 + X.length : ℕ) : ℝ≥0) / Fintype.card (ZMod 17) < 1) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O Rinv H encode Y X V simR simS
  have hYinj : Function.Injective Y := by decide
  have hR : O.rowMatrix Y * Rinv Y = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hYinj (by omega))
  have hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  have hValid : ∀ out ∈ (ProbComp.eval V.exec).support, out.corr.Valid := by
    intro out hout
    supp_cases hout [V, eval_voleIdealComp] with ⟨c, hc, rfl⟩
    exact valid_of_mem_support_voleIdealDist hc
  have hBad : (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro out
    by_cases hmem : out ∈ (ProbComp.eval V.exec).support
    · exact Set.indicator_of_notMem (fun h : ¬ out.corr.Valid => h (hValid out hmem)) _
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  have hV_R : ∀ D', fsVoleCorruptReceiverAdvantage V simR D' ≤ 0 := fun D' => by
    have heq : ProbComp.eval (do let out ← V.exec; D' (out.corr, out.receiverTranscript)) =
        ProbComp.eval (fsVoleCorruptReceiverIdeal (ZMod 17) simR >>= D') := by
      simp only [V, simR, fsVoleCorruptReceiverIdeal, eval_voleIdealComp, ProbComp.eval_uniform,
        pmf_norm]
      rw [voleIdealDist_receiver_indep_u (ZMod 17) 4]
      simp only [pmf_norm]
    rw [fsVoleCorruptReceiverAdvantage, heq, Game.advantage_self]
  have hV_S : ∀ D', fsVoleCorruptSenderAdvantage V simS D' ≤ 0 := fun D' => by
    have heq : ProbComp.eval (do let out ← V.exec; D' (out.corr, out.senderTranscript)) =
        ProbComp.eval (fsVoleCorruptSenderIdeal (ZMod 17) simS >>= D') := by
      simp only [V, simS, fsVoleCorruptSenderIdeal, eval_voleIdealComp, voleIdealDist,
        ProbComp.eval_uniform, pmf_norm]
    rw [fsVoleCorruptSenderAdvantage, heq, Game.advantage_self]
  refine ⟨fun _ he => hashedVolePSIRealJointOfVole_no_false_negatives (Digest := Fin 32) V O H
      encode Y X hValid hEnc he,
    by rw [closeTo_pure_iff, PMF.toOuterMeasure_map_apply]
       exact (hashedVolePSIRealJointOfVole_correct_le (Digest := Fin 32) V O H encode Y X
         hEnc).trans_eq (by simp only [hBad, zero_add, Nat.cast_ofNat]),
    hashedVolePSI_of_vole_receiver_nprom_bound (Digest := Fin 32) V simR hV_R O H encode Y X
      hEnc 1,
    hashedVolePSI_of_vole_sender_nprom_bound_of_hasSlack (Digest := Fin 32) V simS hV_S O
      (vandermondeOKVS_hasSlack (by omega)) Rinv H Y X ⟨by decide, hR⟩ 1, ?_⟩
  simp [X]
  norm_num

/-- Concrete non-vacuity witness exercising a genuinely failing `VOLERealization` over
`vandermondeOKVS (ZMod 17) 4` (`Digest = Fin 32`, `Y = ![1, 2]`, `X = [1, 3]`): corrupts coordinate
`0` of `w` with probability `1 / 4`, yielding `0 < badProb ≤ 1 / 4` and TV correctness bound
`1 / 4 + 4 / 32 = 3 / 8 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : LinearOKVS (ZMod 17) (ZMod 17) 4 := vandermondeOKVS (ZMod 17) 4
    let Rinv : (Fin 2 → ZMod 17) → Matrix (Fin 4) (Fin 2) (ZMod 17) :=
      fun Y' => rightInvOrZero (O.rowMatrix Y')
    let H : ZMod 17 → ZMod 17 := fun x => x ^ 2
    let encode := fun Y' => encodeComp (O.rowMatrix Y') (Rinv Y') (H ∘ Y')
    let Y : Fin 2 → ZMod 17 := ![1, 2]
    let X : List (ZMod 17) := [1, 3]
    let corruptCorr : VOLECorrelation (ZMod 17) 4 → VOLECorrelation (ZMod 17) 4 :=
      fun c => { c with w := fun i => if i = 0 then c.w 0 + 1 else c.w i }
    let V : VOLERealization (ZMod 17) 4 PUnit PUnit :=
      ⟨do
        let c ← voleIdealComp (ZMod 17) 4
        let r ← ProbComp.uniform (Fin 4)
        return ⟨if r = 0 then corruptCorr c else c, PUnit.unit, PUnit.unit⟩⟩
    let badProb := (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid}
    0 < badProb ∧ badProb ≤ 1 / 4 ∧
      CloseTo
        ((hashedVolePSIRealJointOfVole (Digest := Fin 32) V O H encode Y X).map (·.base.out))
        (PMF.pure (X.toFinset ∩ Finset.univ.image Y)) (3 / 8 : ℝ≥0∞) ∧
      (3 / 8 : ℝ≥0∞) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O Rinv H encode Y X corruptCorr V badProb
  have hYinj : Function.Injective Y := by decide
  have hR : O.rowMatrix Y * Rinv Y = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hYinj (by omega))
  have hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  have hBad : badProb = (1 : ℝ≥0∞) / 4 := by
    simp only [badProb, V, eval_voleIdealComp, ProbComp.eval_uniform, pmf_norm]
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_congr fun c => ?_).trans (by
      rw [ENNReal.tsum_mul_right, (voleIdealDist (ZMod 17) 4).tsum_coe, one_mul, one_div])
    by_cases hcs : c ∈ (voleIdealDist (ZMod 17) 4).support
    · have hc : c.Valid := valid_of_mem_support_voleIdealDist hcs
      have hnc : ¬ (corruptCorr c).Valid := fun h => by
        have h0 := h 0
        simp only [corruptCorr, ↓reduceIte, hc 0, add_eq_left, one_ne_zero] at h0
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single (0 : Fin 4)]
      · simp [PMF.uniformOfFintype_apply, hnc]
      · intro r hr
        simp [hr, hc]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hcs]
  have h14 : (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h38 : (3 : ℝ≥0∞) / 8 = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have hsum : (1 : ℝ≥0∞) / 4 + (2 * X.length : ℝ≥0∞) / Fintype.card (Fin 32) = 3 / 8 := by
    simp only [X, List.length_cons, List.length_nil, Fintype.card_fin, Nat.reduceAdd,
      Nat.cast_ofNat]
    have h432 : (2 * 2 : ℝ≥0∞) / 32 = ((4 / 32 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num)]
      norm_num
    rw [h14, h38, h432, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) + 4 / 32 = 3 / 8)
  have htv : CloseTo
      ((hashedVolePSIRealJointOfVole (Digest := Fin 32) V O H encode Y X).map (·.base.out))
      (PMF.pure (X.toFinset ∩ Finset.univ.image Y)) (3 / 8 : ℝ≥0∞) := by
    rw [closeTo_pure_iff, PMF.toOuterMeasure_map_apply]
    exact (hashedVolePSIRealJointOfVole_correct_le (Digest := Fin 32) V O H encode Y X
      hEnc).trans_eq (by
        rw [show (ProbComp.eval V.exec).toOuterMeasure {out | ¬ out.corr.Valid} = badProb from rfl,
          hBad, Nat.cast_ofNat, hsum])
  refine ⟨?_, by rw [hBad], htv, ?_⟩
  · rw [hBad, h14, ← ENNReal.coe_zero, ENNReal.coe_lt_coe]
    norm_num
  · rw [h38, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num

end Witnesses

end Cslib.Crypto.Protocols.VOLE.PSI
