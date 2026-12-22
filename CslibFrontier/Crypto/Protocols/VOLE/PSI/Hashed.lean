/-
Copyright (c) 2026 Karn Seth, James Choncholas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, James Choncholas
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.RandomOracle
public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.Uniform.Shuffle
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Semi-Honest Ideal-VOLE Hashed and Shuffled VOLE-PSI in the Lazy NPROM

Extends the unhashed linear VOLE-OPRF core in `CslibFrontier.Crypto.Protocols.VOLE.PSI` with an
outer key-bound random oracle `H₂ : K × F → Digest` and a uniform sender tag shuffle, addressing
the omitted outer hash and sender-privacy scope items of that module. This is an original
formalization modeled on the hashed-output VOLE-PSI construction of [RindalSchoppmann2021]; it
does not state a numbered result of that paper. The protocol proceeds in three steps:

1. The receiver (party 0) holds `Y : Fin nY → K`, samples an OKVS store `P ← encode Y`, and
   commits `A = voleReceiverMessage c P = P - u` using an ideal VOLE correlation
   `c ← voleIdealDist F m`.
2. The sender (party 1) holds `X : List K`, computes `senderOPRF O H c P x` for each `x ∈ X`,
   queries the key-bound outer random oracle `H₂ (x, senderOPRF O H c P x)` to obtain digests, and
   sends a uniformly shuffled list `tags : List Digest` of length `X.length`.
3. The receiver queries `H₂ (Y b, receiverOPRF O c (Y b))` for each `b : Fin nY` against the same
   lazy random oracle and outputs the keys whose digest appears in `tags`.

Because `H₂` is key-bound (the key `x` is part of the oracle input `(x, y)`), distinct keys `x ≠ y`
never collide on their `H₂` query even if their unhashed linear evaluations coincide. Thus every
supported execution has zero false negatives (`hashedVolePSI_no_false_negatives`) and intersection
recovery fails with probability at most `nY * X.length / |Digest|` (`hashedVolePSI_correct_le`).

Against adaptive `qD`-query-bounded distinguishers in the semi-honest ideal-VOLE non-programmable
random-oracle model (`MPC.TwoPartyNPROMAdvBound`), explicit simulators achieve:

* **Receiver privacy (corrupt sender, party 1, `HashedVolePSISenderView`, `leak₁ = PUnit`):**
  `nY * X.length / |Digest|` (`hashedVolePSI_ideal_receiver_nprom_bound`) whenever `encode Y`
  decodes `H` on `Y`, combining `VOLE.PSI.voleIdealDist_map_psiSenderView` with
  `RandomOracle.runWith_memoize_discard_prog`.
* **Sender privacy (corrupt receiver, party 0, `HashedVolePSIReceiverView`, explicit cardinality
  leakage `X.length`):**
  * For any encoder decoding `H` on `Y` with non-member decode-collision probability at most
    `εColl Y X`, and any duplicate-free sender list `X` (`X.Nodup`), distinguishing advantage is at
    most `nY * X.length / |Digest| + qD / |F| + εColl Y X`
    (`hashedVolePSI_ideal_sender_nprom_bound`).
  * For any slack OKVS (`O.HasSlack nY`) using `OKVS.encodeComp`, whenever `X.Nodup` and
    `O.rowMatrix Y * Rinv Y = 1`, the decode-collision term is discharged at `X.length / |F|` via
    `OKVS.encodeDist_decode_eq_uniform`, giving total advantage at most
    `nY * X.length / |Digest| + (qD + X.length) / |F|`
    (`hashedVolePSI_ideal_sender_nprom_bound_of_hasSlack`).

Note on naming: `hashedVolePSI_ideal_receiver_nprom_bound` protects the receiver's private set `Y`
against a corrupted sender (`HashedVolePSISenderView`, party 1), while
`hashedVolePSI_ideal_sender_nprom_bound` protects the sender's private set `X` against a corrupted
receiver (`HashedVolePSIReceiverView`, party 0).

Whereas `CslibFrontier.Crypto.Protocols.VOLE.PSI.SlackOPRF` establishes single-key uniformity of
one unhashed unmatched evaluation and `VOLE.PSI.delta_eq_of_senderOPRF` shows that an unhashed
non-member evaluation recovers `Δ` deterministically, Section 5 further extends ideal-VOLE sender
privacy to **two-stage adaptive ROM distinguishers** `(A₁, A₂)` making `q₁` queries to `H₂` *before*
the sender hashes and shuffles `X` (with `(u, v)`—and, under `encodeDist`, `P`—already in hand) and
`q₂` queries *after* receiving `tags`:

* **Eager-table equivalence (`hashedVolePSIAdaptiveReal_eq_eager`):** on finite `K`, the lazy ROM
  execution `hashedVolePSIAdaptiveReal` coincides with sampling an eager uniform function
  `H₂ : K × R → Digest` up front.
* **`|X|`-independent two-stage adaptive sender privacy
  (`advantage_hashedVolePSIAdaptiveReal_ideal_le`):** `Game.advantage` at most `(q₁ + q₂) / |F|`
  for any fixed non-colliding store `P` and `X.Nodup`.
* **Slack-OKVS two-stage adaptive sender privacy
  (`advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le`):** sampling `P ← encodeDist` on
  both real and ideal sides and passing `P` to `A₁` discharges non-member non-collision under
  `RowOutsideSpan` at cost `|X \ Y| / |F|`, giving total bound `(|X \ Y| + q₁ + q₂) / |F|`.
* **Necessity of non-member non-collision (`advantage_nonMemberCollisionAttack_ge`):** if some
  `x₀ ∈ X \ Y` satisfies `O.decode P x₀ = H x₀`, a 1-query distinguisher achieves advantage at least
  `1 - X.length / |Digest|`.

## Scope and limitations

* **Ideal VOLE model:** The protocol samples `(u, v, Δ, w)` from `voleIdealDist F m` directly;
  instantiating VOLE from Silent-VOLE / PCG is out of scope here (tracked under #13167).
* **Fixed deterministic `H` vs. random oracle `H₁`:** `H : K → F` is a fixed deterministic public
  function rather than a random oracle `H₁`, so non-member non-collision `O.decode P x ≠ H x`
  (`x ∈ X \ Y`) is either assumed via `εColl Y X` (`hashedVolePSI_ideal_sender_nprom_bound`) or
  discharged via `O.HasSlack nY` / `O.RowOutsideSpan` + `OKVS.encodeComp` / `OKVS.encodeDist`
  (`hashedVolePSI_ideal_sender_nprom_bound_of_hasSlack`,
  `advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le`), which is not satisfied by generic
  sparse OKVS constructions lacking full `nY`-load span independence.
* **Fixed oracle-independent inputs:** Both the `MPC.TwoPartyNPROMAdvBound` layer (empty initial
  lazy caches `[]`, post-protocol `qD` queries) and the two-stage adaptive ROM layer
  (`hashedVolePSIAdaptiveReal` / `hashedVolePSIAdaptiveIdeal`, allowing `q₁` pre-message queries
  before `senderHashProg` and `q₂` post-message queries after, comparing receiver views directly
  without a receiver-output error term) fix inputs `(Y, X)`—and fix `P` (or sample `P ← encodeDist`)
  —independently of `H₂` (no pre-input adaptive `choose` stage selecting `P`, `Y`, or `X` from `H₂`;
  under the non-programmable oracle `RandomOracle.answer`, `A₁` commutes with `senderHashProg`).
* **Concrete bounds and uncertified simulators:** The explicit simulators `hashedVolePSISenderSim`
  and `hashedVolePSIReceiverSim` carry no `IsOraclePPT` or `IsQueryBounded` certificate;
  distinguishers are query-bounded (`IsQueryBounded qD`) but computationally unbounded, and all
  bounds are concrete rather than asymptotic `Negligible` (efficiency certification tracked under
  #5293).
* **Corrupt-sender leakage and omitted view fields:** Corrupt-sender leakage is `leak₁ = PUnit`
  beyond the public parameters `O, H, m` (with `nY` fixed in the functionality type, and `nY ≤ m`
  whenever `Nontrivial F` and `O.rowMatrix Y` has a right inverse). Both
  `HashedVolePSIReceiverView` and `hashedVolePSIAdaptiveReal` omit the receiver's
  `H₂ (Y b, O.decode v (Y b))` digests `rPairs` (recomputing them from `(O, Y, voleSender.2)` and
  `H₂` consumes up to `nY` queries of the distinguisher's query budget, so reducing a full-view
  `qD`-query distinguisher yields `(qD + nY) / |F|` rather than `qD / |F|`, and at `qD = 0` `D`
  cannot read `rPairs`) and `encode Y` / `encodeDist`'s internal random coins (recording only
  `store : Fin m → F`; for `encodeComp`, the sampled vector `u` maps many-to-one onto `P` when
  `nY > 0`, so an unbounded `D` can resample `encode`'s coins conditioned on `P` in 0 oracle
  queries, whereas a PPT extension would need the coins or efficient fiber sampling). Omitting
  `sTags` from `HashedVolePSISenderView` incurs no bound loss because
  `hashedVolePSI_ideal_receiver_nprom_bound` is independent of `qD`.
* **Duplicate-free sender list (`X.Nodup`):** Both sender-privacy bounds require `X.Nodup`; if `X`
  contains a repeated non-member `x`, the real sender outputs duplicate digests while the simulator
  pads with independent uniform digests (0-query distinguishing advantage `1 - 1 / |Digest|`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIFunctionality`: explicit-leakage two-party PSI
  functionality revealing `X ∩ Y` and sender set size `X.length` to the receiver and `PUnit` to
  the sender.
* `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSIReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSISenderView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.HashedVolePSIExec`: corrupted party views and joint execution
  outcome record.
* `Cslib.Crypto.Protocols.VOLE.PSI.senderHashProg`,
  `Cslib.Crypto.Protocols.VOLE.PSI.receiverEvalProg`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIReceiverOutput`: sender/receiver lazy-RO programs
  and receiver output derivation.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealJoint`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealReceiver`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIRealSender`: real lazy-RO executions.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSISenderSim`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIReceiverSim`: explicit NPROM simulators.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIAdaptiveReal`,
  `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIAdaptiveIdeal`: two-stage adaptive ROM real and
  simulated receiver executions in the ideal VOLE model.
* `Cslib.Crypto.Protocols.VOLE.PSI.nonMemberCollisionAttack`: 1-query distinguisher witnessing the
  necessity of the non-member non-collision hypothesis.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_no_false_negatives`: every supported real
  execution includes the full intersection `X ∩ Y` in the receiver's output.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_correct_le`: intersection recovery fails with
  probability at most `nY * X.length / |Digest|` (with zero false negatives).
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_ideal_receiver_nprom_bound`: semi-honest
  ideal-VOLE NPROM receiver privacy (corrupt sender) within `nY * X.length / |Digest|` whenever
  `encode Y` decodes `H` on `Y`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_ideal_sender_nprom_bound`: semi-honest ideal-VOLE
  NPROM sender privacy (corrupt receiver, cardinality leakage `X.length`) within
  `nY * X.length / |Digest| + qD / |F| + εColl Y X` under `X.Nodup`, encoder correctness on `Y`,
  and collision bound `εColl Y X`.
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSI_ideal_sender_nprom_bound_of_hasSlack`: semi-honest
  ideal-VOLE NPROM sender privacy for `O.HasSlack nY` with `OKVS.encodeComp` within
  `nY * X.length / |Digest| + (qD + X.length) / |F|` under `X.Nodup` and a right inverse
  `O.rowMatrix Y * Rinv Y = 1` (discharging the decode-collision premise).
* `Cslib.Crypto.Protocols.VOLE.PSI.hashedVolePSIAdaptiveReal_eq_eager`: equivalence of the lazy
  two-stage ROM real execution with eager uniform `H₂` sampling on finite `K`.
* `Cslib.Crypto.Protocols.VOLE.PSI.advantage_hashedVolePSIAdaptiveReal_ideal_le`:
  `|X|`-independent `(q₁ + q₂) / |F|` two-stage adaptive ROM sender privacy for a fixed
  non-colliding store `P` and `X.Nodup`.
* `Cslib.Crypto.Protocols.VOLE.PSI.advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le`:
  `(|X \ Y| + q₁ + q₂) / |F|` two-stage adaptive ROM sender privacy over `encodeDist` with `P`
  included in Stage 1's view, under `O.rowMatrix Y * Rinv = 1`, `X.Nodup`, and `O.RowOutsideSpan`
  on non-members.
* `Cslib.Crypto.Protocols.VOLE.PSI.advantage_nonMemberCollisionAttack_ge`: `1 - X.length / |Digest|`
  lower bound showing non-member non-collision cannot be dropped.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE.PSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal NNReal Matrix

/-! ### 1. Protocol, views, functionality, and explicit NPROM simulators -/

section Definitions

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- Explicit-leakage two-party PSI functionality: party 0 (receiver) learns the exact intersection
`X ∩ Y` together with explicit sender-size leakage `X.length`; party 1 (sender) receives `PUnit`. -/
@[expose] noncomputable def hashedVolePSIFunctionality :
    MPC.TwoPartyFunctionality (Fin nY → K) (List K) (Finset K) PUnit ℕ PUnit :=
  fun Y X => pure ⟨X.toFinset ∩ Finset.univ.image Y, PUnit.unit, X.length, PUnit.unit⟩

/-- Corrupted receiver (party 0) view in hashed and shuffled VOLE-PSI. The receiver's own
`H₂ (Y b, O.decode v (Y b))` digests `rPairs` and `encode Y`'s internal random coins are omitted as
fields: `rPairs` is deterministically recomputable from `(O, Y, voleSender.2)` and `H₂`, but
recomputing it consumes up to `nY` queries of `D`'s `qD` budget (so a full-view `qD`-query
distinguisher reduces at `(qD + nY) / |F|`, and at `qD = 0` cannot read `rPairs`); omitting
`encode`'s internal coins is free for unbounded `D` (which can resample conditioned on `store` in
0 oracle queries), whereas a PPT-distinguisher extension would need the coins or efficient fiber
sampling. The receiver's protocol output is delivered separately to the distinguisher. -/
structure HashedVolePSIReceiverView (K F Digest : Type) (m nY : ℕ) where
  /-- Receiver input keys. -/
  Y : Fin nY → K
  /-- Encoded OKVS store. -/
  store : Fin m → F
  /-- Receiver VOLE vectors `(u, v)`. -/
  voleSender : (Fin m → F) × (Fin m → F)
  /-- Shuffled sender OPRF digests. -/
  tags : List Digest

/-- Corrupted sender (party 1) view in hashed and shuffled VOLE-PSI. The sender's unshuffled
digests and tag-shuffle permutation are omitted as fields because the digests are deterministically
queryable from `(X, voleReceiver, receiverMsg)` via `H₂` (incurring no bound loss since
`hashedVolePSI_ideal_receiver_nprom_bound` is independent of `qD`) and the shuffle permutation is
independent local randomness. -/
structure HashedVolePSISenderView (K F : Type) (m : ℕ) where
  /-- Sender input keys. -/
  X : List K
  /-- Sender VOLE key and tags `(Δ, w)`. -/
  voleReceiver : F × (Fin m → F)
  /-- Receiver OKVS commitment `A = P - u`. -/
  receiverMsg : Fin m → F

/-- Outcome of one joint execution of hashed and shuffled VOLE-PSI against the lazy random oracle
`H₂ : K × F → Digest`. -/
structure HashedVolePSIExec (K F Digest : Type) (m : ℕ) where
  /-- Receiver's encoded OKVS store `P`. -/
  store : Fin m → F
  /-- Ideal VOLE correlation `(u, v, Δ, w)`. -/
  vole : VOLECorrelation F m
  /-- Shuffled sender OPRF digests sent to the receiver. -/
  tags : List Digest
  /-- Receiver's computed PSI output set. -/
  out : Finset K
  /-- Post-protocol lazy random-oracle cache for `H₂`. -/
  cache : List ((K × F) × Digest)

/-- Sender RO program querying `H₂ (x, senderOPRF O H c P x)` for each `x ∈ xs`. -/
@[expose] def senderHashProg (O : LinearOKVS K F m) (H : K → F)
    (c : VOLECorrelation F m) (P : Fin m → F) (xs : List K) :
    ProbOracleComp (fun _ : K × F => Digest) (List Digest) :=
  (xs.map fun x => (x, senderOPRF O H c P x)).mapM
    fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q

/-- Receiver RO program querying `H₂ (Y b, receiverOPRF O c (Y b))` for each `b : Fin nY`. -/
@[expose] def receiverEvalProg (O : LinearOKVS K F m) (c : VOLECorrelation F m)
    (Y : Fin nY → K) : ProbOracleComp (fun _ : K × F => Digest) (List (K × Digest)) :=
  List.zip ((List.finRange nY).map Y) <$>
    (((List.finRange nY).map fun b => (Y b, receiverOPRF O c (Y b))).mapM
      fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q)

/-- Receiver PSI output computed from sender digests `tags` and receiver `(key, digest)` pairs. -/
@[expose] def hashedVolePSIReceiverOutput (tags : List Digest)
    (rPairs : List (K × Digest)) : Finset K :=
  ((rPairs.filter fun p => p.2 ∈ tags).map Prod.fst).toFinset

/-- Joint real execution of hashed and shuffled VOLE-PSI against a fresh lazy uniform random
oracle `H₂ : K × F → Digest`. -/
@[expose] noncomputable def hashedVolePSIRealJoint (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF (HashedVolePSIExec K F Digest m) :=
  (ProbComp.eval (encode Y)).bind fun P =>
    (voleIdealDist F m).bind fun c =>
      (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
          (senderHashProg O H c P X) []).bind fun r₁ =>
        (shuffleList r₁.1).bind fun tags =>
          (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
              (receiverEvalProg O c Y) r₁.2).map fun r₂ =>
            ⟨P, c, tags, hashedVolePSIReceiverOutput tags r₂.1, r₂.2⟩

/-- Real joint distribution for corrupt receiver (party 0). -/
@[expose] noncomputable def hashedVolePSIRealReceiver (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit)) ×
      List ((K × F) × Digest)) :=
  (hashedVolePSIRealJoint O H encode Y X).map fun e =>
    ((⟨Y, e.store, e.vole.senderView, e.tags⟩, (e.out, PUnit.unit)), e.cache)

/-- Real joint distribution for corrupt sender (party 1). -/
@[expose] noncomputable def hashedVolePSIRealSender (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K) :
    PMF ((HashedVolePSISenderView K F m × (Finset K × PUnit)) × List ((K × F) × Digest)) :=
  (hashedVolePSIRealJoint O H encode Y X).map fun e =>
    ((⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩, (e.out, PUnit.unit)), e.cache)

/-- Explicit NPROM simulator for corrupt sender (party 1): samples uniform `((Δ, w), A)` and
queries `H₂` on the exact sender OPRF points `O.decode (voleAdjustReceiver w A Δ) x - Δ * H x`. -/
@[expose] noncomputable def hashedVolePSISenderSim (O : LinearOKVS K F m) (H : K → F) :
    MPC.NPROMSimulator (List K) PUnit PUnit (HashedVolePSISenderView K F m) (K × F) Digest where
  sim X _ _ := do
    let ((Δ, w), A) ← ProbOracleComp.sample (ProbComp.uniform ((F × (Fin m → F)) × (Fin m → F)))
    let B := voleAdjustReceiver w A Δ
    let _ ← (X.map fun x => (x, O.decode B x - Δ * H x)).mapM
      fun q => ProbOracleComp.query (spec := fun _ : K × F => Digest) q
    return ⟨X, (Δ, w), A⟩

/-- Fixed-`(P, u, v)` core of the corrupt-receiver NPROM simulator: queries `H₂` on `Y`,
collects intersection digests for `inter`, pads with `nX - interList.length` fresh uniform
digests without querying `H₂`, and shuffles uniformly. -/
@[expose] noncomputable def hashedVolePSIReceiverSimFixed (O : LinearOKVS K F m)
    (Y : Fin nY → K) (inter : Finset K) (nX : ℕ) (P u v : Fin m → F) :
    ProbOracleComp (fun _ : K × F => Digest) (HashedVolePSIReceiverView K F Digest m nY) := do
  let _ ← receiverEvalProg O (voleSample u v 0) Y
  let interList := ((List.finRange nY).map Y).dedup.filter fun y => y ∈ inter
  let interTags ← interList.mapM fun y =>
    ProbOracleComp.query (spec := fun _ : K × F => Digest) (y, O.decode v y)
  let dummyTags ← ProbOracleComp.sample
    (OracleComp.replicate (nX - interList.length) (ProbComp.uniform Digest))
  let tags ← ProbOracleComp.sample (shuffleListComp (interTags ++ dummyTags))
  return ⟨Y, P, (u, v), tags⟩

/-- Explicit NPROM simulator for corrupt receiver (party 0): samples `P ← encode Y` and uniform
`u, v`, then runs `hashedVolePSIReceiverSimFixed`. -/
@[expose] noncomputable def hashedVolePSIReceiverSim (O : LinearOKVS K F m)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    MPC.NPROMSimulator (Fin nY → K) (Finset K) ℕ
      (HashedVolePSIReceiverView K F Digest m nY) (K × F) Digest where
  sim Y inter nX := do
    let P ← ProbOracleComp.sample (encode Y)
    let u ← ProbOracleComp.sample (ProbComp.uniform (Fin m → F))
    let v ← ProbOracleComp.sample (ProbComp.uniform (Fin m → F))
    hashedVolePSIReceiverSimFixed O Y inter nX P u v

/-- Intermediate experiment for fixed `(P, u, v, Δ)`: real hashed VOLE-PSI view paired with the
exact ideal intersection output. -/
@[expose] noncomputable def hashedVolePSISenderMidGame (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (Δ : F)
    (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) : Game :=
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  let c := voleSample u v Δ
  (ProbOracleComp.runWith (Cslib.memoize dist) (senderHashProg O H c P X) []).bind
    fun r₁ => (shuffleList r₁.1).bind fun tags =>
      (ProbOracleComp.runWith (Cslib.memoize dist) (receiverEvalProg O c Y) r₁.2).bind
        fun r₂ =>
          (ProbOracleComp.runWith (Cslib.memoize dist)
            (D (⟨Y, P, (u, v), tags⟩, idealOut)) r₂.2).map Prod.fst

end Definitions

/-! ### 2. Correctness and zero false negatives -/

section Correctness

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

omit [Fintype F] [DecidableEq Digest] in
private theorem mem_support_receiverEvalProg (O : LinearOKVS K F m) (c : VOLECorrelation F m)
    (Y : Fin nY → K) {cache₁ cache₂ : List ((K × F) × Digest)} {rPairs : List (K × Digest)}
    (hmem : (rPairs, cache₂) ∈ (ProbOracleComp.runWith
      (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
      (receiverEvalProg O c Y) cache₁).support) :
    (∀ b : Fin nY, ∃ d, (Y b, d) ∈ rPairs ∧
        cache₂.lookup (Y b, receiverOPRF O c (Y b)) = some d) ∧
      (∀ p ∈ rPairs, ∃ b : Fin nY, p.1 = Y b ∧
        cache₂.lookup (Y b, receiverOPRF O c (Y b)) = some p.2) := by
  simp only [receiverEvalProg, ProbOracleComp.runWith_map] at hmem
  supp_cases hmem with ⟨⟨ds, c'⟩, hds, heq⟩
  rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hlen, hlk, -⟩ := RandomOracle.mem_support_runWith_memoize_mapM_query _ _ cache₁ hds
  rw [List.length_map, List.length_finRange] at hlen
  refine ⟨fun b => ?_, fun p hp => ?_⟩
  · have hbi : b.val < (((List.finRange nY).map Y).zip ds).length := by simp [hlen]
    refine ⟨ds[b.val]'(by omega), ?_, ?_⟩
    · have hm := List.getElem_mem hbi
      simpa using hm
    · have h := hlk b.val (by simp)
      simpa using h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < nY := by
      simpa only [List.length_zip, List.length_map, List.length_finRange, hlen, min_self] using hi
    refine ⟨⟨i, hi'⟩, by simp, ?_⟩
    have h := hlk i (by simp [hi'])
    simpa using h

omit [Fintype F] in
/-- For a fixed valid VOLE correlation `c`, store `P` decoding `H` on `Y`, and supported sender
hash/shuffle outputs, every supported run of `receiverEvalProg` includes `X ∩ Y` in the output. -/
theorem hashedVolePSI_fixed_no_false_negatives (O : LinearOKVS K F m) (H : K → F)
    {P : Fin m → F} {c : VOLECorrelation F m} {Y : Fin nY → K} (X : List K)
    (hc : c.Valid) (hP : ∀ b, O.decode P (Y b) = H (Y b))
    {sTags : List Digest} {cache₁ : List ((K × F) × Digest)}
    (hslen : sTags.length = X.length)
    (hslk : ∀ i (hi : i < X.length),
      cache₁.lookup (X[i], senderOPRF O H c P X[i]) = some (sTags[i]'(hslen.symm ▸ hi)))
    {tags : List Digest} (htmem : ∀ a, a ∈ tags ↔ a ∈ sTags)
    {rPairs : List (K × Digest)} {cache₂ : List ((K × F) × Digest)}
    (hmem : (rPairs, cache₂) ∈ (ProbOracleComp.runWith
      (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
      (receiverEvalProg O c Y) cache₁).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ hashedVolePSIReceiverOutput tags rPairs := by
  obtain ⟨hrb, -⟩ := mem_support_receiverEvalProg O c Y hmem
  intro y hy
  obtain ⟨hyX, hyY⟩ := Finset.mem_inter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyX)
  have hlk₁ : cache₁.lookup (Y b, receiverOPRF O c (Y b)) = some (sTags[i]'(by omega)) := by
    have h := hslk i hi
    simp only [hXi, voleOPRF_eq_of_decode_eq O H hc (hP b)] at h
    exact h
  have hlk₂ := RandomOracle.mem_support_runWith_memoize_lookup_of_some _ _ hlk₁ hmem
  obtain ⟨d, hdmem, hdlk⟩ := hrb b
  have hdeq : d = sTags[i]'(by omega) := Option.some.inj (hdlk.symm.trans hlk₂)
  have hdin : d ∈ tags := (htmem d).mpr (hdeq ▸ List.getElem_mem _)
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(Y b, d), List.mem_filter.mpr ⟨hdmem, decide_eq_true hdin⟩, rfl⟩)

/-- **Zero false negatives:** whenever every store `P` produced by `encode Y` decodes `H` on `Y`,
every supported execution of `hashedVolePSIRealJoint` includes the full intersection `X ∩ Y` in the
receiver's output. -/
theorem hashedVolePSI_no_false_negatives (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {e : HashedVolePSIExec K F Digest m}
    (he : e ∈ (hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).support) :
    X.toFinset ∩ Finset.univ.image Y ⊆ e.out := by
  simp only [hashedVolePSIRealJoint] at he
  supp_cases he with
    ⟨P, hP, c, hc, ⟨sTags, cache₁⟩, hs, tags, htags, ⟨rPairs, cache₂⟩, hr, rfl⟩
  obtain ⟨hslen, hslk, -⟩ := RandomOracle.mem_support_runWith_memoize_mapM_query _ _ [] hs
  rw [List.length_map] at hslen
  have hperm := shuffleList_mem_support htags
  exact hashedVolePSI_fixed_no_false_negatives O H X (valid_of_mem_support_voleIdealDist hc)
    (hEnc P hP) hslen
    (fun i hi => by have h := hslk i (by simpa using hi); rwa [List.getElem_map] at h)
    (fun _ => hperm.mem_iff) hr

omit [Fintype F] in
private theorem hashedVolePSI_fixed_subset (O : LinearOKVS K F m) (H : K → F)
    {P : Fin m → F} {c : VOLECorrelation F m} {Y : Fin nY → K} (X : List K)
    (hc : c.Valid) (hP : ∀ b, O.decode P (Y b) = H (Y b))
    {sTags : List Digest} {cache₁ : List ((K × F) × Digest)}
    (hslen : sTags.length = X.length)
    (hslk : ∀ i (hi : i < X.length),
      cache₁.lookup (X[i], senderOPRF O H c P X[i]) = some (sTags[i]'(hslen.symm ▸ hi)))
    {tags : List Digest} (htmem : ∀ a, a ∈ tags ↔ a ∈ sTags) :
    {z : List (K × Digest) × List ((K × F) × Digest) |
        hashedVolePSIReceiverOutput tags z.1 ≠ X.toFinset ∩ Finset.univ.image Y} ∩
      (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        (receiverEvalProg O c Y) cache₁).support ⊆
      ⋃ b : Fin nY, {z | Y b ∉ X ∧
        ∃ d, z.2.lookup (Y b, receiverOPRF O c (Y b)) = some d ∧ d ∈ tags} := by
  rintro ⟨rPairs, cache₂⟩ ⟨hne, hmem⟩
  obtain ⟨-, hrp⟩ := mem_support_receiverEvalProg O c Y hmem
  have hinc := hashedVolePSI_fixed_no_false_negatives O H X hc hP hslen hslk htmem hmem
  obtain ⟨y, hy, hyinter⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨hpmem, hptag⟩ := List.mem_filter.mp hp
  obtain ⟨b, hp1, hplk⟩ := hrp p hpmem
  rw [hp1] at hyinter
  refine Set.mem_iUnion.mpr ⟨b, fun hbX => hyinter (Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr hbX, Finset.mem_image_of_mem Y (Finset.mem_univ b)⟩),
    p.2, hplk, of_decide_eq_true hptag⟩

omit [Fintype F] in
/-- For a fixed valid VOLE correlation `c`, store `P` decoding `H` on `Y`, and supported sender
hash/shuffle outputs, `receiverEvalProg` fails to recover `X ∩ Y` with probability at most
`nY * X.length / |Digest|`. -/
theorem hashedVolePSI_fixed_correct_le (O : LinearOKVS K F m) (H : K → F)
    {P : Fin m → F} {c : VOLECorrelation F m} {Y : Fin nY → K} (X : List K)
    (hc : c.Valid) (hP : ∀ b, O.decode P (Y b) = H (Y b))
    {sTags : List Digest} {cache₁ : List ((K × F) × Digest)}
    (hs : (sTags, cache₁) ∈ (ProbOracleComp.runWith
      (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
      (senderHashProg O H c P X) []).support)
    {tags : List Digest} (htags : tags ∈ (shuffleList sTags).support) :
    (ProbOracleComp.runWith (Cslib.memoize fun _ : K × F => PMF.uniformOfFintype Digest)
        (receiverEvalProg O c Y) cache₁).toOuterMeasure
        {z | hashedVolePSIReceiverOutput tags z.1 ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      (nY * X.length : ℝ≥0∞) / Fintype.card Digest := by
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let run := ProbOracleComp.runWith (Cslib.memoize dist) (receiverEvalProg O c Y) cache₁
  obtain ⟨hslen, hslk, hskeys⟩ := RandomOracle.mem_support_runWith_memoize_mapM_query dist _ [] hs
  rw [List.length_map] at hslen
  have hperm := shuffleList_mem_support htags
  have htags_len : tags.length = X.length := hperm.length_eq.trans hslen
  have hsub := hashedVolePSI_fixed_subset (cache₁ := cache₁) O H X hc hP hslen
    (fun i hi => by have h := hslk i (by simpa using hi); rwa [List.getElem_map] at h)
    (fun _ => hperm.mem_iff)
  have hsingle : ∀ b : Fin nY,
      run.toOuterMeasure
          {z | Y b ∉ X ∧ ∃ d, z.2.lookup (Y b, receiverOPRF O c (Y b)) = some d ∧ d ∈ tags} ≤
        (X.length : ℝ≥0∞) / Fintype.card Digest := fun b => by
    by_cases hbX : Y b ∈ X
    · simp [hbX]
    · have hnone : cache₁.lookup (Y b, receiverOPRF O c (Y b)) = none := by
        by_contra hne
        obtain ⟨x, hx, hxq⟩ := List.mem_map.mp ((hskeys _ hne).resolve_left (by simp))
        exact hbX ((Prod.mk.inj hxq).1 ▸ hx)
      let q₀ : K × F := (Y b, receiverOPRF O c (Y b))
      let E : Set (List (K × Digest) × List ((K × F) × Digest)) :=
        {z | ∃ d, z.2.lookup q₀ = some d ∧ d ∈ tags}
      have hmarg := RandomOracle.runWith_memoize_bind_query_of_none dist q₀
        (receiverEvalProg O c Y) hnone
      have hbound : run.toOuterMeasure E ≤ (dist q₀).toOuterMeasure {d | d ∈ tags} := by
        rw [← hmarg, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun ⟨r, c'⟩ => ?_
        by_cases hz : (r, c') ∈ E
        · obtain ⟨d, hlk, hdt⟩ := hz
          simp only [Set.indicator_of_mem (show (r, c') ∈ E from ⟨d, hlk, hdt⟩),
            memoize_of_some dist q₀ c' d hlk, PMF.monad_pure_eq_pure, PMF.pure_map,
            PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hdt, ↓reduceIte, mul_one, run,
            le_refl]
        · simp [Set.indicator_of_notMem hz]
      calc run.toOuterMeasure {z | Y b ∉ X ∧ ∃ d, z.2.lookup q₀ = some d ∧ d ∈ tags}
          ≤ run.toOuterMeasure E := run.toOuterMeasure.mono fun _ (h : Y b ∉ X ∧ _) => h.2
        _ ≤ (PMF.uniformOfFintype Digest).toOuterMeasure {d | d ∈ tags} := hbound
        _ ≤ (tags.length : ℝ≥0∞) * (1 / Fintype.card Digest) :=
              PMF.toOuterMeasure_uniformOfFintype_mem_list_le tags
        _ = (X.length : ℝ≥0∞) / Fintype.card Digest := by rw [htags_len, one_div, div_eq_mul_inv]
  calc _ ≤ run.toOuterMeasure (⋃ b : Fin nY, {z | Y b ∉ X ∧
              ∃ d, z.2.lookup (Y b, receiverOPRF O c (Y b)) = some d ∧ d ∈ tags}) :=
          run.toOuterMeasure_mono hsub
    _ ≤ ∑ b : Fin nY, run.toOuterMeasure {z | Y b ∉ X ∧
          ∃ d, z.2.lookup (Y b, receiverOPRF O c (Y b)) = some d ∧ d ∈ tags} :=
          MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _b : Fin nY, (X.length : ℝ≥0∞) / Fintype.card Digest := Finset.sum_le_sum fun b _ =>
          hsingle b
    _ = (nY * X.length : ℝ≥0∞) / Fintype.card Digest := by
          simp [Finset.sum_const, Finset.card_univ, mul_div_assoc]

/-- **Correctness of hashed and shuffled VOLE-PSI:** whenever every store `P` produced by
`encode Y` decodes `H` on `Y`, `hashedVolePSIRealJoint` recovers `X ∩ Y` except with
false-positive probability at most `nY * X.length / |Digest|` (with zero false negatives). -/
theorem hashedVolePSI_correct_le (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) :
    (hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).toOuterMeasure
        {e | e.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      (nY * X.length : ℝ≥0∞) / Fintype.card Digest := by
  dsimp only [hashedVolePSIRealJoint]
  let ε : ℝ≥0∞ := (nY * X.length : ℝ≥0∞) / Fintype.card Digest
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun P hP _ => ?_).trans_eq (by simp [ε])
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun c hc _ => ?_).trans_eq (by simp)
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun sc hsc _ => ?_).trans_eq (by simp)
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ ε fun tags htags _ => ?_).trans_eq (by simp)
  rw [PMF.toOuterMeasure_map_apply]
  exact hashedVolePSI_fixed_correct_le O H X
    (valid_of_mem_support_voleIdealDist hc) (hEnc P hP) hsc htags

/-- Replacing the real PSI output in `hashedVolePSIRealJoint` with the exact ideal intersection
moves any view-and-cache projection by at most `nY * X.length / |Digest|`. -/
private theorem hashedVolePSI_closeTo_idealOut {View : Type} (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    (proj : HashedVolePSIExec K F Digest m → View) :
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    CloseTo
      ((hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).map fun e =>
        ((proj e, idealOut), e.cache))
      ((hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).map fun e =>
        ((proj e, (e.out, PUnit.unit)), e.cache))
      ((((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0) : ℝ≥0∞) := by
  intro idealOut
  rhl_prob_le
  refine Game.PRHL.approx_mono (Game.PRHL.approxCoupled_map_of_up_to_bad _ _
    (fun e => e.out ≠ X.toFinset ∩ Finset.univ.image Y)
    (Game.PRHL.rhl_refl _ fun e _ he => by simp [idealOut, not_not.mp he])) ?_
  simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] using
    hashedVolePSI_correct_le (Digest := Digest) O H encode Y X hEnc

end Correctness

/-! ### 3. Semi-honest ideal-VOLE NPROM receiver privacy (corrupt sender) -/

section ReceiverPrivacy

variable {K F Digest : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

/-- With the ideal intersection output substituted, the real corrupt-sender experiment matches
`hashedVolePSISenderSim` exactly. -/
private theorem hashedVolePSI_receiver_mid_eq_ideal (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (D : HashedVolePSISenderView K F m × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    let midDist := (hashedVolePSIRealJoint O H encode Y X).map fun e =>
      ((⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩, idealOut), e.cache)
    Game.runOracleDistinguisher (Cslib.memoize dist) midDist D =
      Game.runOracleDistinguisher (Cslib.memoize dist)
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
          (hashedVolePSISenderSim O H) Y X) D := by
  intro dist idealOut midDist
  trans (ProbComp.eval (encode Y)).bind fun _ =>
    Game.runOracleDistinguisher (Cslib.memoize dist)
      (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
        (hashedVolePSISenderSim O H) Y X) D
  · simp only [Game.runOracleDistinguisher, midDist, hashedVolePSIRealJoint,
      MPC.twoPartyIdealPROM, MPC.NPROMSimulator.toPROM, ProbOracleComp.runWith_map, Prod.map,
      hashedVolePSIFunctionality, hashedVolePSISenderSim, MPC.twoPartyTuple_one,
      ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_uniform, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def,
      List.append_nil]
    refine congrArg (PMF.bind _) (funext fun P => ?_)
    rw [← voleIdealDist_map_psiSenderView P, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun c =>
      congrArg (PMF.bind _) (funext fun ⟨_, cache₁⟩ => ?_))
    dsimp only
    rw [PMF.bind_const]
    exact RandomOracle.runWith_memoize_discard_prog dist (receiverEvalProg O c Y) _ cache₁
  · exact PMF.bind_const _ _

/-- **Semi-honest ideal-VOLE NPROM receiver privacy (corrupt sender):**
`hashedVolePSISenderSim` achieves concrete distinguishing advantage at most
`nY * X.length / |Digest|` against every `qD`-query-bounded adaptive RO distinguisher whenever
`encode Y` outputs valid OKVS stores for `Y`. -/
theorem hashedVolePSI_ideal_receiver_nprom_bound (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) :
    MPC.TwoPartyNPROMAdvBound (hashedVolePSIRealSender (Digest := Digest) O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 1
      (hashedVolePSISenderSim (Digest := Digest) O H)
      (fun Y _ => ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
      (fun _ X _ _ => ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest) := by
  intro Y X hEnc qD D _
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  let midDist := (hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).map fun e =>
    (((⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩ :
      HashedVolePSISenderView K F m), idealOut), e.cache)
  have hct : CloseTo midDist (hashedVolePSIRealSender (Digest := Digest) O H encode Y X)
      ((((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0) : ℝ≥0∞) :=
    hashedVolePSI_closeTo_idealOut (Digest := Digest) O H encode Y X hEnc
      (fun e => (⟨X, e.vole.receiverView, voleReceiverMessage e.vole e.store⟩ :
        HashedVolePSISenderView K F m))
  rw [Game.oracleDistAdvantage, ← hashedVolePSI_receiver_mid_eq_ideal O H encode Y X D]
  exact Game.oracleDistAdvantage_le_of_closeTo (Cslib.memoize dist) hct D

end ReceiverPrivacy

/-! ### 4. Semi-honest ideal-VOLE NPROM sender privacy (corrupt receiver) -/

section SenderPrivacy

variable {K F Digest : Type} [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] {m nY : ℕ}

private def hashedVolePSIInterList (Y : Fin nY → K) (X : List K) : List K :=
  ((List.finRange nY).map Y).dedup.filter fun y => y ∈ X.toFinset ∩ Finset.univ.image Y

private theorem perm_filter_mem_append_notMem {α : Type} [DecidableEq α]
    (S : Finset α) (l : List α) :
    l.Perm (l.filter (fun x => decide (x ∈ S)) ++ l.filter (fun x => decide (x ∉ S))) := by
  have hcongr : l.filter (fun x => !decide (x ∈ S)) = l.filter (fun x => decide (x ∉ S)) :=
    List.filter_congr fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
  rw [← hcongr]
  exact (List.filter_append_perm (fun x => decide (x ∈ S)) l).symm

private theorem hashedVolePSIInterList_perm {Y : Fin nY → K} {X : List K} (hXnd : X.Nodup) :
    (hashedVolePSIInterList Y X).Perm (X.filter fun x => decide (x ∈ Finset.univ.image Y)) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (hXnd.filter _)).mpr fun _ => by
    simp [List.mem_dedup, List.mem_filter, List.mem_map, List.mem_finRange,
      Finset.mem_inter, List.mem_toFinset, Finset.mem_image]

private theorem hashedVolePSI_nonMatch_length {Y : Fin nY → K} {X : List K} (hXnd : X.Nodup) :
    (X.filter fun x => decide (x ∉ Finset.univ.image Y)).length =
      X.length - (hashedVolePSIInterList Y X).length := by
  have h1 := (perm_filter_mem_append_notMem (Finset.univ.image Y) X).length_eq
  rw [List.length_append, ← (hashedVolePSIInterList_perm hXnd).length_eq] at h1
  omega

/-- Simulated corrupt-receiver `answerList`-form game for fixed `(P, u, v)`. -/
private noncomputable def hashedVolePSISenderSimAnswer (O : LinearOKVS K F m)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (d0 : Digest)
    (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) : Game :=
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  let qsY := (List.finRange nY).map fun b => (Y b, O.decode v (Y b))
  let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
  (RandomOracle.answerList dist qsY (fun _ => none)).bind fun cacheY =>
    (ProbComp.eval (OracleComp.replicate X_non.length (ProbComp.uniform Digest))).bind
      fun dummyTags =>
        (shuffleList (((hashedVolePSIInterList Y X).map fun y =>
            (cacheY (y, O.decode v y)).getD d0) ++ dummyTags)).bind fun tags =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (D (⟨Y, P, (u, v), tags⟩, idealOut)) cacheY).map Prod.fst

omit [Fintype F] [DecidableEq Digest] in
/-- Running `receiverEvalProg` under `answer dist` and continuing only through its final cache
equals binding `answerList` over the receiver's queries. -/
private theorem runWith_answer_receiverEval_bind (O : LinearOKVS K F m) (c : VOLECorrelation F m)
    (Y : Fin nY → K) (d0 : Digest) (cache : RandomOracle.Cache fun _ : K × F => Digest)
    (k : RandomOracle.Cache (fun _ : K × F => Digest) → PMF Bool) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    ((ProbOracleComp.runWith (RandomOracle.answer dist) (receiverEvalProg O c Y) cache).bind
        fun r => k r.2) =
      (RandomOracle.answerList dist
        ((List.finRange nY).map fun b => (Y b, receiverOPRF O c (Y b))) cache).bind k := by
  intro dist
  rw [receiverEvalProg, ProbOracleComp.runWith_map, PMF.bind_map]
  simp only [Function.comp_def, RandomOracle.runWith_answer_mapM_query dist d0, PMF.bind_map,
    Prod.map_snd, id_eq]

omit [Fintype F] [DecidableEq Digest] in
/-- Any list of keys inside `image Y` has every `(x, O.decode v x)` entry populated in any cache
supported by `answerList` on `Y`'s receiver queries. -/
private theorem answerList_isSome_of_subset_image (O : LinearOKVS K F m)
    (Y : Fin nY → K) (v : Fin m → F) {cacheY : RandomOracle.Cache fun _ : K × F => Digest}
    (hcY : cacheY ∈ (RandomOracle.answerList (fun _ : K × F => PMF.uniformOfFintype Digest)
      ((List.finRange nY).map fun b => (Y b, O.decode v (Y b))) (fun _ => none)).support)
    {xs : List K} (hxs : ∀ x ∈ xs, x ∈ Finset.univ.image Y) :
    ∀ q ∈ xs.map fun x => (x, O.decode v x), (cacheY q).isSome = true := by
  obtain ⟨_, hdomY⟩ := RandomOracle.mem_support_answerList _ _ _ hcY
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (hxs x hx)
  exact hdomY _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)

omit [Fintype F] [DecidableEq Digest] in
/-- Transport the real fixed-`(P, u, v, Δ)` experiment from `memoize` to `answerList (qsX ++ qsY)`.
-/
private theorem hashedVolePSI_sender_real_to_answer (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (Δ : F) (d0 : Digest)
    (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    let qsX := X.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)
    let qsY := (List.finRange nY).map fun b => (Y b, O.decode v (Y b))
    hashedVolePSISenderMidGame O H Y X P u v Δ D =
      (RandomOracle.answerList dist (qsX ++ qsY) (fun _ => none)).bind fun cache₂ =>
        (shuffleList (qsX.map fun q => (cache₂ q).getD d0)).bind fun tags =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (D (⟨Y, P, (u, v), tags⟩, idealOut)) cache₂).map Prod.fst := by
  intro dist idealOut qsX qsY
  dsimp only [hashedVolePSISenderMidGame]
  simp_rw [RandomOracle.runWith_memoize_map_fst_eq_answer]
  simp_rw [fun (tags : List Digest) (cache₁ : List ((K × F) × Digest)) =>
    RandomOracle.runWith_memoize_bind_answer (fun _ : K × F => PMF.uniformOfFintype Digest)
      (receiverEvalProg O (voleSample u v Δ) Y) cache₁
      (fun _ c₂ => (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : K × F => PMF.uniformOfFintype Digest)
        (D (⟨Y, P, (u, v), tags⟩, (X.toFinset ∩ Finset.univ.image Y, PUnit.unit))) c₂).map
        Prod.fst)]
  simp_rw [fun (tags : List Digest) (cache₁ : List ((K × F) × Digest)) =>
    runWith_answer_receiverEval_bind O (voleSample u v Δ) Y d0 (RandomOracle.ofList cache₁)
      (fun c₂ => (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : K × F => PMF.uniformOfFintype Digest)
        (D (⟨Y, P, (u, v), tags⟩, (X.toFinset ∩ Finset.univ.image Y, PUnit.unit))) c₂).map
        Prod.fst)]
  rw [RandomOracle.runWith_memoize_bind_answer (fun _ : K × F => PMF.uniformOfFintype Digest)
    (senderHashProg O H (voleSample u v Δ) P X) []
    (fun sTags c₁ => (shuffleList sTags).bind fun tags =>
      (RandomOracle.answerList (fun _ : K × F => PMF.uniformOfFintype Digest)
        ((List.finRange nY).map fun b => (Y b, receiverOPRF O (voleSample u v Δ) (Y b))) c₁).bind
        fun c₂ =>
        (ProbOracleComp.runWith
          (RandomOracle.answer fun _ : K × F => PMF.uniformOfFintype Digest)
          (D (⟨Y, P, (u, v), tags⟩, (X.toFinset ∩ Finset.univ.image Y, PUnit.unit))) c₂).map
          Prod.fst),
    senderHashProg, RandomOracle.runWith_answer_mapM_query _ d0 qsX (RandomOracle.ofList []),
    PMF.bind_map]
  exact RandomOracle.answerList_bind_map_getD_comm dist d0 qsX qsY (fun _ => none) shuffleList _

omit [Fintype F] [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] in
/-- Partition the sender's `H₂` query list into intersection queries (matching `receiverOPRF`) and
non-member queries when `P` encodes `H` on `Y`. -/
private theorem qsX_perm_inter_append_nonMatch (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (Δ : F)
    (hPY : ∀ b, O.decode P (Y b) = H (Y b)) :
    let c := voleSample u v Δ
    let X_inter := X.filter fun x => decide (x ∈ Finset.univ.image Y)
    let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
    (X.map fun x => (x, senderOPRF O H c P x)).Perm
      ((X_inter.map fun x => (x, O.decode v x)) ++
        (X_non.map fun x => (x, senderOPRF O H c P x))) := by
  intro c X_inter X_non
  have h2 : X_inter.map (fun x => (x, senderOPRF O H c P x)) =
      X_inter.map fun x => (x, O.decode v x) :=
    List.map_congr_left fun x hx => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp hx).2)
      simp [voleOPRF_eq_of_decode_eq O H (valid_voleSample u v Δ) (hPY b), receiverOPRF, c]
  rw [← h2]
  simpa only [X_inter, X_non, List.map_append] using
    (perm_filter_mem_append_notMem (Finset.univ.image Y) X).map fun x =>
      (x, senderOPRF O H c P x)

omit [Fintype F] [DecidableEq Digest] in
/-- When every non-member sender query is uncached in `cache`, answering `qsNon` and shuffling the
sender tags equals drawing `X_non.length` fresh uniform digests, shuffling them with the
intersection tags from `cache`, and continuing with `updateList cache qsNon dummyTags`. -/
private theorem answerList_nonMatch_shuffle_bind {β : Type} (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (Δ : F) (d0 : Digest)
    (hXnd : X.Nodup) (hPY : ∀ b, O.decode P (Y b) = H (Y b))
    (cache : RandomOracle.Cache fun _ : K × F => Digest)
    (hnone : ∀ q ∈ (X.filter fun x => decide (x ∉ Finset.univ.image Y)).map
      fun x => (x, senderOPRF O H (voleSample u v Δ) P x), cache q = none)
    (k : List Digest → RandomOracle.Cache (fun _ : K × F => Digest) → PMF β) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
    let qsX := X.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)
    let qsNon := X_non.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)
    ((RandomOracle.answerList dist qsNon cache).bind fun c₂ =>
        (shuffleList (qsX.map fun q => (c₂ q).getD d0)).bind fun tags => k tags c₂) =
      (ProbComp.eval (OracleComp.replicate X_non.length (ProbComp.uniform Digest))).bind
        fun dummyTags =>
          (shuffleList (((hashedVolePSIInterList Y X).map fun y =>
              (cache (y, O.decode v y)).getD d0) ++ dummyTags)).bind fun tags =>
            k tags (RandomOracle.updateList cache qsNon dummyTags) := by
  intro dist X_non qsX qsNon
  rw [show dist = fun _ => ProbComp.eval (ProbComp.uniform Digest) from
      funext fun _ => (ProbComp.eval_uniform Digest).symm,
    RandomOracle.answerList_fresh (ProbComp.uniform Digest) qsNon cache hnone, PMF.bind_map]
  simp only [qsNon, List.length_map]
  refine PMF.bind_congr_on_support _ _ _ fun dummyTags hdt => ?_
  have hdt_len : dummyTags.length = X_non.length :=
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hdt).1
  have hqsX_perm := qsX_perm_inter_append_nonMatch O H Y X P u v Δ hPY
  have hqsNon_nd : qsNon.Nodup := (hXnd.filter _).map fun _ _ h => (Prod.mk.inj h).1
  have hp1 := hqsX_perm.map fun q => (RandomOracle.updateList cache qsNon dummyTags q).getD d0
  rw [List.map_append, RandomOracle.updateList_map_getD cache d0 hqsNon_nd
      (by simpa only [qsNon, List.length_map] using hdt_len)] at hp1
  have hinter_eq : ((X.filter fun x => decide (x ∈ Finset.univ.image Y)).map
      fun x => (x, O.decode v x)).map
      (fun q => (RandomOracle.updateList cache qsNon dummyTags q).getD d0) =
      (X.filter fun x => decide (x ∈ Finset.univ.image Y)).map
        fun y => (cache (y, O.decode v y)).getD d0 := by
    simp only [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hnot : (x, O.decode v x) ∉ qsNon := fun hm => by
      obtain ⟨x', hx', hxx'⟩ := List.mem_map.mp hm
      exact of_decide_eq_true (List.mem_filter.mp hx').2
        ((Prod.mk.inj hxx').1 ▸ of_decide_eq_true (List.mem_filter.mp hx).2)
    simp [RandomOracle.updateList_of_notMem cache qsNon dummyTags hnot]
  rw [hinter_eq] at hp1
  simp only [Function.comp_def]
  rw [shuffleList_perm (hp1.trans (((hashedVolePSIInterList_perm hXnd).symm.map _).append_right _))]

omit [Fintype F] [DecidableEq Digest] in
/-- Rewrite the real fixed-`(P, u, v, Δ)` game so `cacheY` and `dummyTags` are drawn independently
of `Δ`, with `Δ`-dependent non-member queries recorded via `updateList`. -/
private theorem hashedVolePSI_sender_real_fixed_eq (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (Δ : F) (d0 : Digest)
    (hXnd : X.Nodup) (hPY : ∀ b, O.decode P (Y b) = H (Y b))
    (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    let interList := hashedVolePSIInterList Y X
    let qsY := (List.finRange nY).map fun b => (Y b, O.decode v (Y b))
    let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
    hashedVolePSISenderMidGame O H Y X P u v Δ D =
      (RandomOracle.answerList dist qsY (fun _ => none)).bind fun cacheY =>
        (ProbComp.eval (OracleComp.replicate X_non.length (ProbComp.uniform Digest))).bind
          fun dummyTags =>
            (shuffleList ((interList.map fun y => (cacheY (y, O.decode v y)).getD d0) ++
                dummyTags)).bind fun tags =>
              let qsNon := X_non.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)
              (ProbOracleComp.runWith (RandomOracle.answer dist)
                (D (⟨Y, P, (u, v), tags⟩, idealOut))
                (RandomOracle.updateList cacheY qsNon dummyTags)).map Prod.fst := by
  intro dist idealOut interList qsY X_non
  rw [hashedVolePSI_sender_real_to_answer O H Y X P u v Δ d0 D]
  let c := voleSample u v Δ
  let X_inter := X.filter fun x => decide (x ∈ Finset.univ.image Y)
  let qsX := X.map fun x => (x, senderOPRF O H c P x)
  let qsInter := X_inter.map fun x => (x, O.decode v x)
  let qsNon := X_non.map fun x => (x, senderOPRF O H c P x)
  have hperm_all : (qsX ++ qsY).Perm (qsY ++ qsInter ++ qsNon) :=
    ((qsX_perm_inter_append_nonMatch O H Y X P u v Δ hPY).append_right qsY).trans
      (List.perm_append_comm.trans (by rw [List.append_assoc]))
  rw [RandomOracle.answerList_perm dist hperm_all, RandomOracle.answerList_append,
    RandomOracle.answerList_append, PMF.bind_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cacheY hcY => ?_
  have hInter_some := answerList_isSome_of_subset_image O Y v hcY
    (xs := X_inter) fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  rw [RandomOracle.answerList_eq_of_all_some dist qsInter hInter_some, PMF.pure_bind]
  have hqsNon_none : ∀ q ∈ qsNon, cacheY q = none := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    by_contra hne
    rcases RandomOracle.mem_support_answerList_dom_sub dist qsY hcY _ hne with hnil | hmemY
    · exact hnil rfl
    · obtain ⟨b, -, hbq⟩ := List.mem_map.mp hmemY
      exact of_decide_eq_true (List.mem_filter.mp hx).2
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, (Prod.mk.inj hbq).1⟩)
  exact answerList_nonMatch_shuffle_bind O H Y X P u v Δ d0 hXnd hPY cacheY hqsNon_none
    fun tags c₂ => (ProbOracleComp.runWith (RandomOracle.answer dist)
      (D (⟨Y, P, (u, v), tags⟩, idealOut)) c₂).map Prod.fst

omit [Fintype F] [DecidableEq Digest] in
/-- Rewrite the fixed-`(P, u, v)` corrupt-receiver simulator body into
`hashedVolePSISenderSimAnswer`. -/
private theorem hashedVolePSI_sender_sim_eq (O : LinearOKVS K F m)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F) (d0 : Digest) (hXnd : X.Nodup)
    (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    ((ProbOracleComp.runWith (Cslib.memoize dist)
        (hashedVolePSIReceiverSimFixed O Y (X.toFinset ∩ Finset.univ.image Y) X.length P u v)
        []).bind
      fun r => (ProbOracleComp.runWith (Cslib.memoize dist) (D (r.1, idealOut)) r.2).map
        Prod.fst) =
      hashedVolePSISenderSimAnswer O Y X P u v d0 D := by
  intro dist idealOut
  let interList := hashedVolePSIInterList Y X
  let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
  have hXnon_len : X_non.length = X.length - interList.length := hashedVolePSI_nonMatch_length hXnd
  refine (congrArg (PMF.bind _)
    (funext fun r : HashedVolePSIReceiverView K F Digest m nY × List ((K × F) × Digest) =>
      RandomOracle.runWith_memoize_map_fst_eq_answer dist (D (r.1, idealOut)) r.2)).trans ?_
  rw [RandomOracle.runWith_memoize_bind_answer dist _ []
    (fun vw c => (ProbOracleComp.runWith (RandomOracle.answer dist)
      (D (vw, idealOut)) c).map Prod.fst)]
  simp only [hashedVolePSIReceiverSimFixed, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def,
    eval_shuffleListComp]
  let contSim : RandomOracle.Cache (fun _ : K × F => Digest) → PMF Bool := fun c =>
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (interList.mapM fun y =>
        ProbOracleComp.query (spec := fun _ : K × F => Digest) (y, O.decode v y)) c).bind
      fun r =>
        (ProbComp.eval (OracleComp.replicate (X.length - interList.length)
            (ProbComp.uniform Digest))).bind fun dTags =>
          (shuffleList (r.1 ++ dTags)).bind fun tags =>
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              (D (⟨Y, P, (u, v), tags⟩, idealOut)) r.2).map Prod.fst
  refine (runWith_answer_receiverEval_bind O (voleSample u v 0) Y d0 (RandomOracle.ofList [])
    contSim).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun cacheY hcY => ?_
  have hmapM : (interList.mapM fun y =>
      ProbOracleComp.query (spec := fun _ : K × F => Digest) (y, O.decode v y)) =
      ((interList.map fun y => (y, O.decode v y)).mapM fun q =>
        ProbOracleComp.query (spec := fun _ : K × F => Digest) q) := by
    simp [List.mapM_map, Function.comp_def]
  have hInter_some := answerList_isSome_of_subset_image O Y v hcY
    (xs := interList) fun _ hy =>
      (Finset.mem_inter.mp (of_decide_eq_true (List.mem_filter.mp hy).2)).2
  dsimp only [contSim]
  rw [hmapM, RandomOracle.runWith_answer_mapM_query dist d0 _ cacheY,
    RandomOracle.answerList_eq_of_all_some dist _ hInter_some, PMF.pure_map, PMF.pure_bind,
    List.map_map, ← hXnon_len]
  rfl

omit [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] in
/-- For any fixed query `q = (qK, qF)`, the probability over uniform `Δ : F` that `q` hits the
sender's non-member `H₂` query list is at most `1 / |F|` when `P` has no non-member decode
collisions. -/
private theorem uniform_hit_nonMatch_le (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F)
    (hPnon : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.decode P x ≠ H x) :
    let X_non : List K := X.filter fun x => decide (x ∉ Finset.univ.image Y)
    ∀ q : K × F,
      (PMF.uniformOfFintype F).toOuterMeasure
          {Δ : F | q ∈ X_non.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)} ≤
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro X_non ⟨qK, qF⟩
  by_cases hqK : qK ∈ X_non
  · have hne := hPnon qK (List.mem_filter.mp hqK).1
      (of_decide_eq_true (List.mem_filter.mp hqK).2)
    have hsub : {Δ : F | (qK, qF) ∈ X_non.map fun x =>
          (x, senderOPRF O H (voleSample u v Δ) P x)} ⊆
        {Δ : F | senderOPRF O H (voleSample u v Δ) P qK = qF} := fun Δ hΔ => by
      obtain ⟨x, _, hxq⟩ := List.mem_map.mp hΔ
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hxq
      exact h2
    calc _ ≤ ((PMF.uniformOfFintype F).map
              (fun Δ => senderOPRF O H (voleSample u v Δ) P qK)).toOuterMeasure {qF} := by
              rw [PMF.toOuterMeasure_map_apply]
              exact (PMF.uniformOfFintype F).toOuterMeasure.mono hsub
      _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by
            rw [senderOPRF_uniform O H u v P hne, PMF.toOuterMeasure_apply_singleton,
              PMF.uniformOfFintype_apply]
  · have hempty : {Δ : F | (qK, qF) ∈ X_non.map fun x =>
        (x, senderOPRF O H (voleSample u v Δ) P x)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun Δ hΔ =>
        let ⟨x, hx, hxq⟩ := List.mem_map.mp hΔ
        hqK ((Prod.mk.inj hxq).1 ▸ hx)
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

omit [DecidableEq Digest] in
/-- For any good OKVS store `P` (non-colliding on `X \ Y`) and fixed `(u, v)`, averaging over
uniform `Δ` makes `hashedVolePSISenderMidGame` `qD / |F|`-close to running
`hashedVolePSIReceiverSimFixed` followed by `D`. -/
theorem hashedVolePSI_sender_fixed_closeTo (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (X : List K) (P u v : Fin m → F)
    (hXnd : X.Nodup) (hPY : ∀ b, O.decode P (Y b) = H (Y b))
    (hPnon : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.decode P x ≠ H x)
    {qD : ℕ} (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool)
    (hD : ∀ r, (D r).IsQueryBounded qD) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    CloseTo
      ((PMF.uniformOfFintype F).bind fun Δ => hashedVolePSISenderMidGame O H Y X P u v Δ D)
      ((ProbOracleComp.runWith (Cslib.memoize dist)
          (hashedVolePSIReceiverSimFixed O Y (X.toFinset ∩ Finset.univ.image Y) X.length P u v)
          []).bind
        fun r => (ProbOracleComp.runWith (Cslib.memoize dist) (D (r.1, idealOut)) r.2).map Prod.fst)
      ((qD : ℝ≥0∞) / Fintype.card F) := by
  intro dist idealOut
  let d0 : Digest := Classical.arbitrary Digest
  let X_non : List K := X.filter fun x => decide (x ∉ Finset.univ.image Y)
  rw [hashedVolePSI_sender_sim_eq O Y X P u v d0 hXnd D]
  simp_rw [hashedVolePSI_sender_real_fixed_eq O H Y X P u v _ d0 hXnd hPY D]
  dsimp only [hashedVolePSISenderSimAnswer]
  rw [PMF.bind_comm]
  peel_binds cacheY
  rw [PMF.bind_comm]
  peel_binds dummyTags
  rw [PMF.bind_comm]
  peel_binds tags
  let S : F → Set (K × F) := fun Δ =>
    {q | q ∈ X_non.map fun x => (x, senderOPRF O H (voleSample u v Δ) P x)}
  ro_reprogram S using
    [fun Δ _ q hq => RandomOracle.updateList_of_notMem cacheY _ dummyTags hq,
     uniform_hit_nonMatch_le O H Y X P u v hPnon, hD _]

/-- With the ideal intersection output substituted, the real corrupt-receiver experiment is within
`qD / |F| + εColl` of `hashedVolePSIReceiverSim`. -/
private theorem hashedVolePSI_sender_mid_sim_closeTo (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F)) (Y : Fin nY → K) (X : List K)
    (hXnd : X.Nodup)
    (hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b))
    {εColl : ℝ≥0}
    (hColl : (ProbComp.eval (encode Y)).toOuterMeasure
      {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤ εColl)
    {qD : ℕ} (D : HashedVolePSIReceiverView K F Digest m nY × (Finset K × PUnit) →
      ProbOracleComp (fun _ : K × F => Digest) Bool)
    (hD : ∀ r, (D r).IsQueryBounded qD) :
    let dist := fun _ : K × F => PMF.uniformOfFintype Digest
    let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
    let midDist := (hashedVolePSIRealJoint O H encode Y X).map fun e =>
      ((⟨Y, e.store, e.vole.senderView, e.tags⟩, idealOut), e.cache)
    CloseTo
      (Game.runOracleDistinguisher (Cslib.memoize dist) midDist D)
      (Game.runOracleDistinguisher (Cslib.memoize dist)
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
          (hashedVolePSIReceiverSim O encode) Y X) D)
      ((((qD : ℝ≥0) / Fintype.card F + εColl : ℝ≥0) : ℝ≥0∞)) := by
  intro dist idealOut midDist
  have hmid : Game.runOracleDistinguisher (Cslib.memoize dist) midDist D =
      (ProbComp.eval (encode Y)).bind fun P =>
        (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
          (PMF.uniformOfFintype (Fin m → F)).bind fun v =>
            (PMF.uniformOfFintype F).bind fun Δ =>
              hashedVolePSISenderMidGame O H Y X P u v Δ D := by
    simp only [Game.runOracleDistinguisher, midDist, hashedVolePSIRealJoint, voleIdealDist,
      hashedVolePSISenderMidGame, pmf_norm, VOLECorrelation.senderView, voleSample,
      Function.comp_def]
    rfl
  have hsim : Game.runOracleDistinguisher (Cslib.memoize dist)
      (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
        (hashedVolePSIReceiverSim O encode) Y X) D =
      (ProbComp.eval (encode Y)).bind fun P =>
        (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
          (PMF.uniformOfFintype (Fin m → F)).bind fun v =>
            (ProbOracleComp.runWith (Cslib.memoize dist)
              (hashedVolePSIReceiverSimFixed O Y (X.toFinset ∩ Finset.univ.image Y) X.length
                P u v) []).bind fun r =>
              (ProbOracleComp.runWith (Cslib.memoize dist) (D (r.1, idealOut)) r.2).map
                Prod.fst := by
    simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, MPC.NPROMSimulator.toPROM,
      ProbOracleComp.runWith_map, Prod.map, hashedVolePSIFunctionality, hashedVolePSIReceiverSim,
      MPC.twoPartyTuple_zero, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, pmf_norm, Function.comp_def,
      List.append_nil, id_eq]
    rfl
  rw [hmid, hsim]
  let badP : Set (Fin m → F) := {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x}
  let δ : ℝ≥0∞ := (((qD : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
  refine (CloseTo.bind_of_bad (ProbComp.eval (encode Y)) badP (δ := δ) fun P hP hgood => ?_).mono ?_
  · peel_binds u v
    have hPnon : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.decode P x ≠ H x :=
      fun x hx hnot heq => hgood ⟨x, hx, hnot, heq⟩
    simpa [δ, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] using
      hashedVolePSI_sender_fixed_closeTo O H Y X P u v hXnd (hEnc P hP) hPnon D hD
  · rw [ENNReal.coe_add, add_comm]
    exact add_le_add le_rfl hColl

/-- **Semi-honest ideal-VOLE NPROM sender privacy (corrupt receiver, general encoder):**
`hashedVolePSIReceiverSim` (receiving only `Y`, `X ∩ Y`, and explicit sender-size leakage
`X.length`) achieves concrete distinguishing advantage at most
`nY * X.length / |Digest| + qD / |F| + εColl Y X` against every `qD`-query-bounded adaptive RO
distinguisher whenever `X` has no duplicates, `encode Y` decodes `H` on `Y`, and the probability of
a non-member decode collision `O.decode P x = H x` (`x ∈ X \ Y`) is at most `εColl Y X`.

Note on the reduced receiver view: `HashedVolePSIReceiverView` omits both the receiver's own
`H₂ (Y b, O.decode v (Y b))` digests `rPairs` and `encode Y`'s internal random coins. Recomputing
`rPairs` from `(O, Y, voleSender.2)` and `H₂` consumes up to `nY` queries, so reducing a full-view
`qD`-query distinguisher yields `(qD + nY) / |F|` rather than `qD / |F|` (and leaves `rPairs`
unreadable at `qD = 0`). Omitting `encode Y`'s internal coins is free for unbounded `D`, whereas a
PPT extension would need the coins or efficient fiber sampling. -/
theorem hashedVolePSI_ideal_sender_nprom_bound (O : LinearOKVS K F m) (H : K → F)
    (encode : (Fin nY → K) → ProbComp (Fin m → F))
    (εColl : (Fin nY → K) → List K → ℝ≥0) :
    MPC.TwoPartyNPROMAdvBound (hashedVolePSIRealReceiver (Digest := Digest) O H encode)
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIReceiverSim (Digest := Digest) O encode)
      (fun Y X => X.Nodup ∧
        (∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b)) ∧
        (ProbComp.eval (encode Y)).toOuterMeasure
          {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤ εColl Y X)
      (fun Y X qD _ =>
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          (qD : ℝ≥0) / Fintype.card F + εColl Y X) := by
  intro Y X ⟨hXnd, hEnc, hColl⟩ qD D hD
  let dist := fun _ : K × F => PMF.uniformOfFintype Digest
  let idealOut : Finset K × PUnit.{1} := (X.toFinset ∩ Finset.univ.image Y, PUnit.unit)
  let midDist := (hashedVolePSIRealJoint (Digest := Digest) O H encode Y X).map fun e =>
    (((⟨Y, e.store, e.vole.senderView, e.tags⟩ : HashedVolePSIReceiverView K F Digest m nY),
      idealOut), e.cache)
  have hct₁ : CloseTo midDist (hashedVolePSIRealReceiver (Digest := Digest) O H encode Y X)
      ((((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest : ℝ≥0) : ℝ≥0∞) :=
    hashedVolePSI_closeTo_idealOut (Digest := Digest) O H encode Y X hEnc
      (fun e =>
        (⟨Y, e.store, e.vole.senderView, e.tags⟩ : HashedVolePSIReceiverView K F Digest m nY))
  have hct₂ := hashedVolePSI_sender_mid_sim_closeTo O H encode Y X hXnd hEnc hColl D hD
  dsimp only at hct₂
  have h1 := Game.oracleDistAdvantage_le_of_closeTo (Cslib.memoize dist) hct₁ D
  have h2 := Game.closeTo_iff_advantage_le.mp hct₂
  rw [Game.advantage_comm] at h2
  unfold Game.oracleDistAdvantage at h1 ⊢
  game_trans [Game.runOracleDistinguisher (Cslib.memoize dist) midDist D] using [h2, h1]

omit [DecidableEq F] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest] in
/-- For any `encodeDist` whose non-member keys lie outside the row span of `Y`, the non-member
decode-collision probability `∃ x ∈ X \ image Y, O.decode P x = H x` is at most
`|X.toFinset \ image Y| / |F|`. -/
private theorem encodeDist_nonMatch_collision_le (O : LinearOKVS K F m)
    (Rinv : Matrix (Fin m) (Fin nY) F) (H : K → F) (Y : Fin nY → K) (X : List K)
    (hslack : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.RowOutsideSpan Y x) :
    (encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).toOuterMeasure
        {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤
      ((X.toFinset \ Finset.univ.image Y).card : ℝ≥0∞) / Fintype.card F := by
  let μ := encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)
  let nonSet := X.toFinset \ Finset.univ.image Y
  have hsub : {P : Fin m → F | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ⊆
      ⋃ x ∈ nonSet, {P | O.decode P x = H x} := by
    rintro P ⟨x, hx, hnot, heq⟩
    exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hx, hnot⟩) heq
  calc μ.toOuterMeasure _
      ≤ μ.toOuterMeasure (⋃ x ∈ nonSet, {P | O.decode P x = H x}) := μ.toOuterMeasure.mono hsub
    _ ≤ ∑ x ∈ nonSet, μ.toOuterMeasure {P | O.decode P x = H x} :=
        MeasureTheory.measure_biUnion_finset_le nonSet _
    _ = ∑ _x ∈ nonSet, (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by
          obtain ⟨hxX, hnot⟩ := Finset.mem_sdiff.mp hx
          have hset : {P : Fin m → F | O.decode P x = H x} =
              (fun P => O.decode P x) ⁻¹' {H x} := rfl
          rw [hset, ← PMF.toOuterMeasure_map_apply,
            encodeDist_decode_eq_uniform O Y Rinv (H ∘ Y)
              (hslack x (List.mem_toFinset.mp hxX) hnot),
            PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    _ = (nonSet.card : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, div_eq_mul_inv]

omit [DecidableEq F] in
/-- For any slack OKVS (`O.HasSlack nY`), encoding with `OKVS.encodeComp` incurs a non-member
decode-collision probability `∃ x ∈ X \ Y, O.decode P x = H x` of at most `X.length / |F|`. -/
theorem hashedVolePSI_encodeComp_collision_le (O : LinearOKVS K F m) (hSlack : O.HasSlack nY)
    (Rinv : Matrix (Fin m) (Fin nY) F) (H : K → F) (Y : Fin nY → K) (X : List K) :
    (ProbComp.eval (encodeComp (O.rowMatrix Y) Rinv (H ∘ Y))).toOuterMeasure
        {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x} ≤
      (((X.length : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  rw [eval_encodeComp, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (encodeDist_nonMatch_collision_le O Rinv H Y X fun x _ hnot =>
    hSlack Y x fun ⟨b, hb⟩ => hnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)).trans ?_
  have hcard : (X.toFinset \ Finset.univ.image Y).card ≤ X.length :=
    (Finset.card_le_card Finset.sdiff_subset).trans X.toFinset_card_le
  gcongr

/-- **Semi-honest ideal-VOLE NPROM sender privacy for a slack OKVS (`OKVS.encodeComp`):** for any
`O.HasSlack nY`, duplicate-free sender list `X` (`X.Nodup`), and receiver input `Y` admitting a
right inverse `O.rowMatrix Y * Rinv Y = 1`, encoding with `OKVS.encodeComp` discharges the
decode-collision premise at `X.length / |F|` via `OKVS.encodeDist_decode_eq_uniform`, giving total
concrete advantage at most `nY * X.length / |Digest| + (qD + X.length) / |F|`.

Note on the reduced receiver view: `HashedVolePSIReceiverView` omits both the receiver's own
`H₂ (Y b, O.decode v (Y b))` digests `rPairs` and `encodeComp`'s internal random coins. Recomputing
`rPairs` from `(O, Y, voleSender.2)` and `H₂` consumes up to `nY` queries, so reducing a full-view
`qD`-query distinguisher yields `(qD + nY + X.length) / |F|` rather than `(qD + X.length) / |F|`
(and leaves `rPairs` unreadable at `qD = 0`). Omitting `encodeComp`'s internal coins is free for
unbounded `D`, whereas a PPT extension would need the coins or efficient fiber sampling. -/
theorem hashedVolePSI_ideal_sender_nprom_bound_of_hasSlack (O : LinearOKVS K F m)
    (hSlack : O.HasSlack nY) (Rinv : (Fin nY → K) → Matrix (Fin m) (Fin nY) F) (H : K → F) :
    MPC.TwoPartyNPROMAdvBound
      (hashedVolePSIRealReceiver (Digest := Digest) O H
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)))
      (hashedVolePSIFunctionality (K := K) (nY := nY)) 0
      (hashedVolePSIReceiverSim (Digest := Digest) O
        (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y)))
      (fun Y X => X.Nodup ∧ O.rowMatrix Y * Rinv Y = 1)
      (fun _ X qD _ =>
        ((nY * X.length : ℕ) : ℝ≥0) / Fintype.card Digest +
          ((qD + X.length : ℕ) : ℝ≥0) / Fintype.card F) := by
  intro Y X ⟨hXnd, hR⟩ qD D hD
  have hEnc : ∀ P ∈ (ProbComp.eval (encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))).support,
      ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  have h := hashedVolePSI_ideal_sender_nprom_bound (Digest := Digest) O H
    (fun Y => encodeComp (O.rowMatrix Y) (Rinv Y) (H ∘ Y))
    (fun _ X => (X.length : ℝ≥0) / Fintype.card F) Y X
    ⟨hXnd, hEnc, hashedVolePSI_encodeComp_collision_le O hSlack (Rinv Y) H Y X⟩ qD D hD
  refine h.trans_eq ?_
  dsimp only
  rw [add_assoc, ← add_div, Nat.cast_add]

end SenderPrivacy

/-! ### 5. Two-stage adaptive ROM sender privacy and necessity of non-member non-collision -/

section AdaptiveDefinitions

variable {K R Digest St α : Type} [DecidableEq K] [CommRing R] [Fintype R] [DecidableEq R]
  [Fintype Digest] [Nonempty Digest] {m nY : ℕ}

/-- **Two-stage adaptive ROM real execution for hashed and shuffled VOLE-PSI (fixed store `P`)**:
samples `c ← voleIdealDist R m`, runs Stage 1 `A₁ c.senderView` against the lazy random oracle
`H₂`, evaluates `senderHashProg O H c P X` and shuffles the digests via `shuffleList`, and runs
Stage 2 `A₂ st tags` against the updated `H₂`. -/
@[expose] noncomputable def hashedVolePSIAdaptiveReal (O : LinearOKVS K R m) (H : K → R)
    (P : Fin m → R) (X : List K)
    (A₁ : (Fin m → R) × (Fin m → R) → ProbOracleComp (fun _ : K × R => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × R => Digest) α) : PMF α :=
  let dist := fun _ : K × R => PMF.uniformOfFintype Digest
  (voleIdealDist R m).bind fun c =>
    (ProbOracleComp.runWith (RandomOracle.answer dist) (A₁ c.senderView) (fun _ => none)).bind
      fun r₁ =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) (senderHashProg O H c P X) r₁.2).bind
          fun rS =>
            (shuffleList rS.1).bind fun tags =>
              (ProbOracleComp.runWith (RandomOracle.answer dist) (A₂ r₁.1 tags) rS.2).map Prod.fst

/-- **Two-stage adaptive ROM ideal execution for hashed and shuffled VOLE-PSI**: samples only the
receiver's VOLE share `sv ← (voleIdealDist R m).map VOLECorrelation.senderView`, runs Stage 1
`A₁ sv` against `H₂`, queries `H₂` only on `(y, O.decode sv.2 y)` for `y ∈ inter` (enumerated
from `Y` without duplicates), pads with `nX - interList.length` fresh i.i.d. uniform digests,
shuffles uniformly via `shuffleList`, and runs Stage 2 `A₂ st tags` against the updated `H₂`. -/
@[expose] noncomputable def hashedVolePSIAdaptiveIdeal (O : LinearOKVS K R m) (Y : Fin nY → K)
    (inter : Finset K) (nX : ℕ)
    (A₁ : (Fin m → R) × (Fin m → R) → ProbOracleComp (fun _ : K × R => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × R => Digest) α) : PMF α :=
  let dist := fun _ : K × R => PMF.uniformOfFintype Digest
  let interList := ((List.finRange nY).map Y).dedup.filter fun y => y ∈ inter
  ((voleIdealDist R m).map VOLECorrelation.senderView).bind fun sv =>
    (ProbOracleComp.runWith (RandomOracle.answer dist) (A₁ sv) (fun _ => none)).bind fun r₁ =>
      (ProbOracleComp.runWith (RandomOracle.answer dist)
          ((interList.map fun y => (y, O.decode sv.2 y)).mapM
            fun q => ProbOracleComp.query (spec := fun _ : K × R => Digest) q) r₁.2).bind
        fun rIn =>
          (ProbComp.eval
              (OracleComp.replicate (nX - interList.length) (ProbComp.uniform Digest))).bind
            fun dummyTags =>
              (shuffleList (rIn.1 ++ dummyTags)).bind fun tags =>
                (ProbOracleComp.runWith (RandomOracle.answer dist) (A₂ r₁.1 tags) rIn.2).map
                  Prod.fst

/-- **Eager-table equivalence for `hashedVolePSIAdaptiveReal`**: when `K` is finite, the lazy ROM
real execution `hashedVolePSIAdaptiveReal` coincides with sampling an eager uniform function
`H₂ ← PMF.uniformOfFintype (K × R → Digest)` up front, shuffling the sender digests
`X.map fun x => H₂ (x, senderOPRF O H c P x)`, and running `A₁` and `A₂` against `H₂`. -/
theorem hashedVolePSIAdaptiveReal_eq_eager [Fintype K] (O : LinearOKVS K R m) (H : K → R)
    (P : Fin m → R) (X : List K)
    (A₁ : (Fin m → R) × (Fin m → R) → ProbOracleComp (fun _ : K × R => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × R => Digest) α) :
    hashedVolePSIAdaptiveReal O H P X A₁ A₂ =
      (voleIdealDist R m).bind fun c =>
        (PMF.uniformOfFintype (K × R → Digest)).bind fun H₂ =>
          (OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H₂ q)))
              (A₁ c.senderView)).bind fun st =>
            (shuffleList (X.map fun x => H₂ (x, senderOPRF O H c P x))).bind fun tags =>
              OracleComp.interpret
                (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H₂ q)))
                (A₂ st tags) := by
  refine congrArg ((voleIdealDist R m).bind ·) (funext fun c => ?_)
  let prog : ProbOracleComp (fun _ : K × R => Digest) α := do
    let st ← A₁ c.senderView
    let sTags ← senderHashProg O H c P X
    let tags ← ProbOracleComp.sample (shuffleListComp sTags)
    A₂ st tags
  have hlazy :
      (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype Digest)
          (A₁ c.senderView) (fun _ => none)).bind (fun r₁ =>
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype Digest)
            (senderHashProg O H c P X) r₁.2).bind fun rS =>
          (shuffleList rS.1).bind fun tags =>
            (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype Digest)
              (A₂ r₁.1 tags) rS.2).map Prod.fst) =
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype Digest) prog
          (fun _ => none)).map Prod.fst := by
    simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      eval_shuffleListComp, pmf_norm, PMF.map_bind]
  have hmapM (H₂ : K × R → Digest) (qs : List (K × R)) :
      OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H₂ q)))
          (qs.mapM fun q => ProbOracleComp.query (spec := fun _ : K × R => Digest) q) =
        PMF.pure (qs.map H₂) := by
    induction qs with
    | nil => simp [List.mapM_nil, interp_norm]
    | cons q rest ih => simp [List.mapM_cons, interp_norm, ih, pmf_norm]
  rw [hlazy, ← RandomOracle.uniform_interpret_prob_eq_lazy prog]
  refine congrArg (PMF.bind _) (funext fun H₂ => ?_)
  simp only [prog, senderHashProg, interp_norm, hmapM, eval_shuffleListComp, pmf_norm, List.map_map,
    Function.comp_def]

end AdaptiveDefinitions

section AdaptiveSenderPrivacy

variable {K F Digest St α : Type} [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
  [Fintype Digest] [Nonempty Digest] {m nY : ℕ}

/-- **Two-stage adaptive ROM semi-honest sender privacy (`CloseTo`, fixed `P`)**: internal
`CloseTo` helper backing `advantage_hashedVolePSIAdaptiveReal_ideal_le` and
`advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le`. -/
private theorem closeTo_hashedVolePSIAdaptiveReal_ideal (O : LinearOKVS K F m) (H : K → F)
    {Y : Fin nY → K} {P : Fin m → F} {X : List K} (hXnd : X.Nodup)
    (hPY : ∀ b, O.decode P (Y b) = H (Y b))
    (hPnon : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.decode P x ≠ H x)
    (A₁ : (Fin m → F) × (Fin m → F) → ProbOracleComp (fun _ : K × F => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × F => Digest) α)
    {q₁ q₂ : ℕ}
    (hq₁ : ∀ sv, (A₁ sv).IsQueryBounded q₁)
    (hq₂ : ∀ st tags, (A₂ st tags).IsQueryBounded q₂) :
    CloseTo
      (hashedVolePSIAdaptiveReal O H P X A₁ A₂)
      (hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length A₁ A₂)
      (((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  let dist : K × F → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  let d0 : Digest := Classical.arbitrary Digest
  let interList := hashedVolePSIInterList Y X
  let X_non := X.filter fun x => decide (x ∉ Finset.univ.image Y)
  rw [hashedVolePSIAdaptiveReal, hashedVolePSIAdaptiveIdeal, voleIdealDist_map_senderView,
    voleIdealDist_eq_bind_senderView, PMF.bind_bind]
  refine CloseTo.bind_right (PMF.uniformOfFintype ((Fin m → F) × (Fin m → F))) fun sv _ => ?_
  simp only [PMF.bind_map, Function.comp_def, VOLECorrelation.senderView, voleSample_u,
    voleSample_v]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  refine CloseTo.bind_right _ fun ⟨st, c₁⟩ hr₁ => ?_
  let qsInterList := interList.map fun y => (y, O.decode sv.2 y)
  let qsNon (Δ : F) := X_non.map fun x => (x, senderOPRF O H (voleSample sv.1 sv.2 Δ) P x)
  have hperm (Δ : F) :
      (X.map fun x => (x, senderOPRF O H (voleSample sv.1 sv.2 Δ) P x)).Perm
        (qsInterList ++ qsNon Δ) :=
    (qsX_perm_inter_append_nonMatch O H Y X P sv.1 sv.2 Δ hPY).trans
      (((hashedVolePSIInterList_perm hXnd).symm.map _).append_right _)
  simp only [senderHashProg,
    RandomOracle.runWith_answer_mapM_query (fun _ : K × F => PMF.uniformOfFintype Digest) d0,
    PMF.bind_map, Function.comp_def]
  simp_rw [fun Δ => RandomOracle.answerList_perm (fun _ : K × F => PMF.uniformOfFintype Digest)
    (hperm Δ) c₁, RandomOracle.answerList_append, PMF.bind_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  refine CloseTo.bind_right (RandomOracle.answerList dist qsInterList c₁) fun cIn hcIn => ?_
  let hyb : PMF α :=
    (PMF.uniformOfFintype F).bind fun Δ =>
      (ProbComp.eval (OracleComp.replicate X_non.length (ProbComp.uniform Digest))).bind
        fun dummyTags =>
          (shuffleList ((interList.map fun y => (cIn (y, O.decode sv.2 y)).getD d0) ++
              dummyTags)).bind fun tags =>
            (ProbOracleComp.runWith (RandomOracle.answer dist) (A₂ st tags)
              (RandomOracle.updateList cIn (qsNon Δ) dummyTags)).map Prod.fst
  have hbad : (PMF.uniformOfFintype F).toOuterMeasure {Δ : F | ∃ q ∈ qsNon Δ, cIn q ≠ none} ≤
      (q₁ : ℝ≥0∞) / Fintype.card F := by
    obtain ⟨⟨st', c₁', tr⟩, htr, heq⟩ := (PMF.mem_support_map_iff ..).mp
      ((ProbOracleComp.run_interpret_withTranscript (RandomOracle.answer dist) (A₁ sv)
        (fun _ => none) []).symm ▸ hr₁)
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hsub : {Δ : F | ∃ q ∈ qsNon Δ, cIn q ≠ none} ⊆
        ⋃ i : Fin tr.length, {Δ : F | (tr[i]).1 ∈ qsNon Δ} := by
      rintro Δ ⟨q, hqNon, hqne⟩
      have hnotIn : q ∉ qsInterList := fun h => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hqNon
        obtain ⟨y, hy, hyq⟩ := List.mem_map.mp h
        exact of_decide_eq_true (List.mem_filter.mp hx).2 ((Prod.mk.inj hyq).1 ▸
          (Finset.mem_inter.mp (of_decide_eq_true (List.mem_filter.mp hy).2)).2)
      have hc1ne :=
        (RandomOracle.mem_support_answerList_dom_sub dist qsInterList hcIn q hqne).resolve_right
          hnotIn
      have hex : ∃ e ∈ tr, e.1 = q := by
        by_contra hnot
        push Not at hnot
        exact hc1ne (RandomOracle.answer_cache_none_of_not_mem_transcript dist (A₁ sv) htr q rfl
          hnot)
      obtain ⟨e, he, rfl⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hqNon⟩
    calc _ ≤ (PMF.uniformOfFintype F).toOuterMeasure
              (⋃ i : Fin tr.length, {Δ : F | (tr[i]).1 ∈ qsNon Δ}) :=
            (PMF.uniformOfFintype F).toOuterMeasure.mono hsub
      _ ≤ ∑ i : Fin tr.length, (PMF.uniformOfFintype F).toOuterMeasure
              {Δ : F | (tr[i]).1 ∈ qsNon Δ} := MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin tr.length, (Fintype.card F : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum fun i _ => uniform_hit_nonMatch_le O H Y X P sv.1 sv.2 hPnon _
      _ = (tr.length : ℝ≥0∞) / Fintype.card F := by simp [Finset.sum_const, div_eq_mul_inv]
      _ ≤ (q₁ : ℝ≥0∞) / Fintype.card F := by
            gcongr
            exact (hq₁ sv).length_transcript_le (RandomOracle.answer dist) htr
  refine (CloseTo.trans (ν := hyb) ?_ ?_).mono (by rw [← ENNReal.add_div, ← Nat.cast_add])
  · refine (CloseTo.bind_of_bad (PMF.uniformOfFintype F)
      {Δ : F | ∃ q ∈ qsNon Δ, cIn q ≠ none} (δ := 0) fun Δ _ hgood => ?_).mono
      (by simpa using hbad)
    rw [answerList_nonMatch_shuffle_bind O H Y X P sv.1 sv.2 Δ d0 hXnd hPY cIn
      (fun q hq => Classical.byContradiction fun hne => hgood ⟨q, hq, hne⟩)]
    exact CloseTo.refl _
  · dsimp only [hyb]
    rw [hashedVolePSI_nonMatch_length hXnd]
    dsimp only [interList, hashedVolePSIInterList]
    simp only [List.map_map, Function.comp_def]
    rw [PMF.bind_comm]
    peel_binds dummyTags
    rw [PMF.bind_comm]
    peel_binds tags
    let S : F → Set (K × F) := fun Δ => {q | q ∈ qsNon Δ}
    ro_reprogram S using
      [fun Δ _ q hq => RandomOracle.updateList_of_notMem cIn _ dummyTags hq,
       uniform_hit_nonMatch_le O H Y X P sv.1 sv.2 hPnon, hq₂ st tags]

/-- **Two-stage adaptive ROM semi-honest sender privacy (fixed `P`)**: for any store `P` encoding
`H` on `Y` and satisfying non-member non-collision on `X \ image Y`, and any duplicate-free sender
list `X`, any two-stage adaptive distinguisher `(A₁, A₂)` with query budgets `(q₁, q₂)` has
`Game.advantage` at most `(q₁ + q₂) / |F|` between `hashedVolePSIAdaptiveReal` and
`hashedVolePSIAdaptiveIdeal` seeing only `(u, v)`, `Y`, `X ∩ Y`, and `X.length`. -/
theorem advantage_hashedVolePSIAdaptiveReal_ideal_le (O : LinearOKVS K F m) (H : K → F)
    {Y : Fin nY → K} {P : Fin m → F} {X : List K} (hXnd : X.Nodup)
    (hPY : ∀ b, O.decode P (Y b) = H (Y b))
    (hPnon : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.decode P x ≠ H x)
    (A₁ : (Fin m → F) × (Fin m → F) → ProbOracleComp (fun _ : K × F => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × F => Digest) Bool)
    {q₁ q₂ : ℕ}
    (hq₁ : ∀ sv, (A₁ sv).IsQueryBounded q₁)
    (hq₂ : ∀ st tags, (A₂ st tags).IsQueryBounded q₂) :
    Game.advantage
        (hashedVolePSIAdaptiveReal O H P X A₁ A₂)
        (hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length A₁ A₂) ≤
      ((q₁ + q₂ : ℕ) : ℝ≥0) / Fintype.card F := by
  have hclose := closeTo_hashedVolePSIAdaptiveReal_ideal O H hXnd hPY hPnon A₁ A₂ hq₁ hq₂
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ← ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hclose
  exact Game.closeTo_iff_advantage_le.mp hclose

/-- **Two-stage adaptive ROM semi-honest sender privacy over `encodeDist`**: when `P` is drawn
from `encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)` with right inverse `Rinv` (`O.rowMatrix Y * Rinv =
1`) and given to Stage 1 `A₁ P sv` alongside the receiver's VOLE share `sv = (u, v)` on both the
real and ideal sides, for any duplicate-free sender list `X` whose non-members satisfy
`O.RowOutsideSpan Y x`, non-member non-collision is discharged at cost `|X.toFinset \ image Y| /
|F|`, giving `Game.advantage` at most `(|X.toFinset \ image Y| + q₁ + q₂) / |F|`. -/
theorem advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le (O : LinearOKVS K F m)
    (H : K → F) {Y : Fin nY → K} {Rinv : Matrix (Fin m) (Fin nY) F}
    (hR : O.rowMatrix Y * Rinv = 1) {X : List K} (hXnd : X.Nodup)
    (hslack : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.RowOutsideSpan Y x)
    (A₁ : (Fin m → F) → (Fin m → F) × (Fin m → F) → ProbOracleComp (fun _ : K × F => Digest) St)
    (A₂ : St → List Digest → ProbOracleComp (fun _ : K × F => Digest) Bool)
    {q₁ q₂ : ℕ}
    (hq₁ : ∀ P sv, (A₁ P sv).IsQueryBounded q₁)
    (hq₂ : ∀ st tags, (A₂ st tags).IsQueryBounded q₂) :
    Game.advantage
        ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
          hashedVolePSIAdaptiveReal O H P X (A₁ P) A₂)
        ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
          hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length (A₁ P) A₂) ≤
      (((X.toFinset \ Finset.univ.image Y).card + q₁ + q₂ : ℕ) : ℝ≥0) / Fintype.card F := by
  let μ := encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)
  let bad : Set (Fin m → F) := {P | ∃ x ∈ X, x ∉ Finset.univ.image Y ∧ O.decode P x = H x}
  refine Game.closeTo_iff_advantage_le.mp <|
    (CloseTo.bind_of_bad μ bad (δ := ((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card F)
      fun P hP hgood => closeTo_hashedVolePSIAdaptiveReal_ideal O H hXnd
        (encodeDist_correct O Y hR (H ∘ Y) P hP)
        (fun x hx hnot heq => hgood ⟨x, hx, hnot, heq⟩) (A₁ P) A₂ (hq₁ P) hq₂).mono ?_
  calc μ.toOuterMeasure bad + ((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card F
      ≤ ((X.toFinset \ Finset.univ.image Y).card : ℝ≥0∞) / Fintype.card F +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card F :=
        add_le_add (encodeDist_nonMatch_collision_le O Rinv H Y X hslack) le_rfl
    _ = (((X.toFinset \ Finset.univ.image Y).card + q₁ + q₂ : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [← ENNReal.add_div, ← Nat.cast_add, add_assoc]
    _ = ((((X.toFinset \ Finset.univ.image Y).card + q₁ + q₂ : ℕ) : ℝ≥0) / Fintype.card F :
          ℝ≥0) := by
        rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
          ENNReal.coe_natCast]

end AdaptiveSenderPrivacy

section NonMemberCollisionAttack

/-- A 1-query ROM distinguisher testing whether `H₂ (x₀, O.decode sv.2 x₀)` appears in the
sender's shuffled digest list `tags`. When `x₀ ∈ X` with `x₀ ∉ image Y` accidentally satisfies
`O.decode P x₀ = H x₀`, this outputs `true` with probability `1` in the real world and at most
`X.length / |Digest|` in the ideal world. -/
@[expose] def nonMemberCollisionAttack {K R Digest : Type} [Semiring R] [DecidableEq Digest]
    {m : ℕ} (O : LinearOKVS K R m) (x₀ : K)
    (sv : (Fin m → R) × (Fin m → R)) (tags : List Digest) :
    ProbOracleComp (fun _ : K × R => Digest) Bool := do
  let d ← ProbOracleComp.query (x₀, O.decode sv.2 x₀)
  return decide (d ∈ tags)

/-- `nonMemberCollisionAttack` makes at most `1` query to `H₂`. -/
theorem isQueryBounded_nonMemberCollisionAttack {K R Digest : Type} [Semiring R]
    [DecidableEq Digest] {m : ℕ} (O : LinearOKVS K R m) (x₀ : K)
    (sv : (Fin m → R) × (Fin m → R)) (tags : List Digest) :
    (nonMemberCollisionAttack (Digest := Digest) O x₀ sv tags).IsQueryBounded 1 := by
  simpa only [nonMemberCollisionAttack] using
    (ProbOracleComp.IsQueryBounded.query (x₀, O.decode sv.2 x₀)).bind fun _ => .pure _ 0

/-- **Necessity of non-member non-collision**: if `x₀ ∈ X` with `x₀ ∉ image Y` violates
non-member non-collision (`O.decode P x₀ = H x₀`), then the 1-query distinguisher
`nonMemberCollisionAttack O x₀` achieves advantage at least `1 - X.length / |Digest|` between
`hashedVolePSIAdaptiveReal` and `hashedVolePSIAdaptiveIdeal`. -/
theorem advantage_nonMemberCollisionAttack_ge {K R Digest : Type} [DecidableEq K] [CommRing R]
    [Fintype R] [DecidableEq R] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    {m nY : ℕ} (O : LinearOKVS K R m) (H : K → R) {Y : Fin nY → K} {P : Fin m → R} {X : List K}
    {x₀ : K} (hx₀ : x₀ ∈ X) (hx₀Y : x₀ ∉ Finset.univ.image Y) (hcoll : O.decode P x₀ = H x₀) :
    (1 : ℝ≥0) - (X.length : ℝ≥0) / Fintype.card Digest ≤
      Game.advantage
        (hashedVolePSIAdaptiveReal O H P X (fun sv => pure sv)
          (nonMemberCollisionAttack (Digest := Digest) O x₀))
        (hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length
          (fun sv => pure sv) (nonMemberCollisionAttack (Digest := Digest) O x₀)) := by
  let dist : K × R → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  let d0 : Digest := Classical.arbitrary Digest
  let real : Game := hashedVolePSIAdaptiveReal O H P X (fun sv => pure sv)
    (nonMemberCollisionAttack (Digest := Digest) O x₀)
  let ideal : Game := hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length
    (fun sv => pure sv) (nonMemberCollisionAttack (Digest := Digest) O x₀)
  have hreal_one : real true = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    dsimp only [real, hashedVolePSIAdaptiveReal]
    refine PMF.le_bind_apply_on_support _ fun c hc => ?_
    have hqmem : (x₀, O.decode c.v x₀) ∈ X.map fun x => (x, senderOPRF O H c P x) :=
      (Prod.ext rfl (voleOPRF_eq_of_decode_eq O H
        (valid_of_mem_support_voleIdealDist hc) hcoll) :
          (x₀, senderOPRF O H c P x₀) = (x₀, O.decode c.v x₀)) ▸ List.mem_map_of_mem hx₀
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, senderHashProg,
      RandomOracle.runWith_answer_mapM_query (fun _ : K × R => PMF.uniformOfFintype Digest) d0,
      PMF.bind_map, Function.comp_def]
    refine PMF.le_bind_apply_on_support _ fun cS hcS => ?_
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
      ((RandomOracle.mem_support_answerList dist _ _ hcS).2 _ hqmem)
    refine PMF.le_bind_apply_on_support _ fun tags htags => ?_
    have hdmem : d ∈ tags := (shuffleList_mem_support htags).mem_iff.mpr
      (List.mem_map.mpr ⟨_, hqmem, by simp [hd]⟩)
    simp only [nonMemberCollisionAttack, VOLECorrelation.senderView, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, RandomOracle.answer_of_some _ _ _
        _ hd, pmf_norm, hdmem, decide_true, PMF.pure_apply_self, le_refl]
  have hideal_le : ideal true ≤ (X.length : ℝ≥0∞) / Fintype.card Digest := by
    let interList := ((List.finRange nY).map Y).dedup.filter
      fun y => y ∈ X.toFinset ∩ Finset.univ.image Y
    have hinter_le : interList.length ≤ X.length :=
      ((List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)).symm.le.trans
        (Finset.card_le_card fun y hy => (Finset.mem_inter.mp (of_decide_eq_true
          (List.mem_filter.mp (List.mem_toFinset.mp hy)).2)).1)).trans X.toFinset_card_le
    dsimp only [ideal, hashedVolePSIAdaptiveIdeal]
    refine PMF.bind_apply_le_on_support _ fun sv _ => ?_
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind,
      RandomOracle.runWith_answer_mapM_query (fun _ : K × R => PMF.uniformOfFintype Digest) d0,
      PMF.bind_map, Function.comp_def]
    refine PMF.bind_apply_le_on_support _ fun cIn hcIn => ?_
    have hnone : cIn (x₀, O.decode sv.2 x₀) = none := by
      by_contra hne
      rcases RandomOracle.mem_support_answerList_dom_sub dist _ hcIn _ hne with hnil | hmem
      · exact hnil rfl
      · obtain ⟨y, hy, hyq⟩ := List.mem_map.mp hmem
        exact hx₀Y ((Prod.mk.inj hyq).1 ▸
          (Finset.mem_inter.mp (of_decide_eq_true (List.mem_filter.mp hy).2)).2)
    refine PMF.bind_apply_le_on_support _ fun dummyTags hdt =>
      PMF.bind_apply_le_on_support _ fun tags htags => ?_
    have htags_len : tags.length = X.length := by
      have hlen := (shuffleList_mem_support htags).length_eq
      have hdt_len := ((ProbComp.mem_support_replicate_iff _ _ _).mp hdt).1
      simp only [List.length_append, List.length_map, hdt_len] at hlen
      dsimp only [interList] at hinter_le hlen
      omega
    simp only [nonMemberCollisionAttack, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer_of_none _ _ _ hnone, pmf_norm]
    change ((PMF.uniformOfFintype Digest).map fun d => decide (d ∈ tags)) true ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun d : Digest => decide (d ∈ tags)) ⁻¹' {true} = {d | d ∈ tags} from
        Set.ext fun _ => by simp]
    simpa only [htags_len, one_div, div_eq_mul_inv, one_mul] using
      PMF.toOuterMeasure_uniformOfFintype_mem_list_le tags
  have htri : real true ≤ ideal true + (Game.advantage real ideal : ℝ≥0∞) := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using
      (Game.closeTo_iff_coe_advantage_le.mpr le_rfl) {true}
  have hle : (1 : ℝ≥0∞) ≤
      (((X.length : ℝ≥0) / Fintype.card Digest + Game.advantage real ideal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_natCast, ENNReal.coe_natCast]
    exact hreal_one.symm.le.trans (htri.trans (add_le_add hideal_le le_rfl))
  exact tsub_le_iff_left.mpr (ENNReal.coe_le_coe.mp hle)

end NonMemberCollisionAttack

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witness

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete non-vacuous witness on a randomized slack Vandermonde OKVS (`vandermondeOKVS (ZMod 17)
4`, `nY = 2`, `Y = ![1, 2]`, nonlinear `H x = x ^ 2`, duplicate-free `X = [1, 3]`,
`Digest = Fin 32`, `qD = 1`): instantiates zero false negatives, correctness within `2 * 2 / 32`,
receiver privacy, and slack-OKVS sender privacy via `OKVS.encodeComp` with concrete bound
`2 * 2 / 32 + (1 + 2) / 17 = 41 / 136 < 1`. -/
private example :
    let O : LinearOKVS (ZMod 17) (ZMod 17) 4 := vandermondeOKVS (ZMod 17) 4
    let Rinv : (Fin 2 → ZMod 17) → Matrix (Fin 4) (Fin 2) (ZMod 17) :=
      fun Y' => rightInvOrZero (O.rowMatrix Y')
    let H : ZMod 17 → ZMod 17 := fun x => x ^ 2
    let encode := fun Y' => encodeComp (O.rowMatrix Y') (Rinv Y') (H ∘ Y')
    let Y : Fin 2 → ZMod 17 := ![1, 2]
    let X : List (ZMod 17) := [1, 3]
    (∀ e ∈ (hashedVolePSIRealJoint (Digest := Fin 32) O H encode Y X).support,
        X.toFinset ∩ Finset.univ.image Y ⊆ e.out) ∧
    ((hashedVolePSIRealJoint (Digest := Fin 32) O H encode Y X).toOuterMeasure
        {e | e.out ≠ X.toFinset ∩ Finset.univ.image Y} ≤
      (2 * X.length : ℝ≥0∞) / Fintype.card (Fin 32)) ∧
    (∀ D, (∀ x, (D x).IsQueryBounded 1) →
      Game.oracleDistAdvantage
        (Cslib.memoize fun _ : ZMod 17 × ZMod 17 => PMF.uniformOfFintype (Fin 32))
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := ZMod 17) (nY := 2)) 1
          (hashedVolePSISenderSim (Digest := Fin 32) O H) Y X)
        (hashedVolePSIRealSender (Digest := Fin 32) O H encode Y X) D ≤
        ((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32)) ∧
    (∀ D, (∀ x, (D x).IsQueryBounded 1) →
      Game.oracleDistAdvantage
        (Cslib.memoize fun _ : ZMod 17 × ZMod 17 => PMF.uniformOfFintype (Fin 32))
        (MPC.twoPartyIdealNPROM (hashedVolePSIFunctionality (K := ZMod 17) (nY := 2)) 0
          (hashedVolePSIReceiverSim (Digest := Fin 32) O encode) Y X)
        (hashedVolePSIRealReceiver (Digest := Fin 32) O H encode Y X) D ≤
        ((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32) +
          ((1 + X.length : ℕ) : ℝ≥0) / Fintype.card (ZMod 17)) ∧
    ((2 * X.length : ℕ) : ℝ≥0) / Fintype.card (Fin 32) +
      ((1 + X.length : ℕ) : ℝ≥0) / Fintype.card (ZMod 17) < 1 := by
  intro O Rinv H encode Y X
  have hYinj : Function.Injective Y := by decide
  have hR : O.rowMatrix Y * Rinv Y = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hYinj (by omega))
  have hEnc : ∀ P ∈ (ProbComp.eval (encode Y)).support, ∀ b, O.decode P (Y b) = H (Y b) := by
    rw [eval_encodeComp]
    exact encodeDist_correct O Y hR (H ∘ Y)
  refine ⟨fun _ he => hashedVolePSI_no_false_negatives (Digest := Fin 32) O H encode Y X
      hEnc he,
    by simpa only [Nat.cast_ofNat] using
        hashedVolePSI_correct_le (Digest := Fin 32) O H encode Y X hEnc,
    hashedVolePSI_ideal_receiver_nprom_bound (Digest := Fin 32) O H encode Y X hEnc 1,
    hashedVolePSI_ideal_sender_nprom_bound_of_hasSlack (Digest := Fin 32) O
      (vandermondeOKVS_hasSlack (by omega)) Rinv H Y X ⟨by decide, hR⟩ 1, ?_⟩
  simp [X]
  norm_num

/-- Concrete non-vacuous two-stage adaptive witness over `ZMod 17` (`vandermondeOKVS (ZMod 17) 4`,
`Y = ![1, 2]`, `X = [1, 3]`, `q₁ = 2`, `q₂ = 3`):
`advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le` gives `(1 + 2 + 3) / 17 = 6 / 17 < 1`.
-/
private example {St : Type}
    (A₁ : (Fin 4 → ZMod 17) → (Fin 4 → ZMod 17) × (Fin 4 → ZMod 17) →
      ProbOracleComp (fun _ : ZMod 17 × ZMod 17 => Fin 32) St)
    (A₂ : St → List (Fin 32) → ProbOracleComp (fun _ : ZMod 17 × ZMod 17 => Fin 32) Bool)
    (hq₁ : ∀ P sv, (A₁ P sv).IsQueryBounded 2)
    (hq₂ : ∀ st tags, (A₂ st tags).IsQueryBounded 3) :
    let O : LinearOKVS (ZMod 17) (ZMod 17) 4 := vandermondeOKVS (ZMod 17) 4
    let Y : Fin 2 → ZMod 17 := ![1, 2]
    let Rinv : Matrix (Fin 4) (Fin 2) (ZMod 17) := rightInvOrZero (O.rowMatrix Y)
    let H : ZMod 17 → ZMod 17 := fun x => x ^ 2
    let X : List (ZMod 17) := [1, 3]
    Game.advantage
        ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
          hashedVolePSIAdaptiveReal O H P X (A₁ P) A₂)
        ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
          hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length (A₁ P) A₂) <
      1 := by
  intro O Y Rinv H X
  have hYinj : Function.Injective Y := by decide
  have hR : O.rowMatrix Y * Rinv = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hYinj (by omega))
  have hslack : ∀ x ∈ X, x ∉ Finset.univ.image Y → O.RowOutsideSpan Y x := fun x _ hnot =>
    vandermondeOKVS_hasSlack (by omega) Y x fun ⟨b, hb⟩ =>
      hnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
  refine lt_of_le_of_lt
    (advantage_hashedVolePSIAdaptiveReal_ideal_of_encodeDist_le O H hR (by decide) hslack A₁ A₂
      hq₁ hq₂) ?_
  have hcard : (X.toFinset \ Finset.univ.image Y).card = 1 := by decide
  rw [hcard, ZMod.card]
  norm_num

/-- Concrete boundary witness over `ZMod 11` (`vandermondeOKVS (ZMod 11) 3`, `Y = ![2, 5]`,
`X = [1, 2, 5]`, `H x = x ^ 3`, `P = ![10, 5, 8]`, `Digest = Fin 11`): `P` validly encodes `H` on
`Y` yet collides at the non-member `x₀ = 1 ∈ X \ image Y`, and the 1-query distinguisher
`nonMemberCollisionAttack O 1` achieves advantage `≥ 8 / 11`. -/
private example :
    let O : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3
    let H : ZMod 11 → ZMod 11 := fun x => x ^ 3
    let Y : Fin 2 → ZMod 11 := ![2, 5]
    let X : List (ZMod 11) := [1, 2, 5]
    let P : Fin 3 → ZMod 11 := ![10, 5, 8]
    (∀ b, O.decode P (Y b) = H (Y b)) ∧
    (8 / 11 : ℝ≥0) ≤
      Game.advantage
        (hashedVolePSIAdaptiveReal O H P X (fun sv => pure sv)
          (nonMemberCollisionAttack (Digest := Fin 11) O 1))
        (hashedVolePSIAdaptiveIdeal O Y (X.toFinset ∩ Finset.univ.image Y) X.length
          (fun sv => pure sv) (nonMemberCollisionAttack (Digest := Fin 11) O 1)) := by
  intro O H Y X P
  refine ⟨by decide, ?_⟩
  have h := advantage_nonMemberCollisionAttack_ge (Digest := Fin 11) O H (Y := Y) (P := P) (X := X)
    (x₀ := 1) (by decide) (by decide) (by decide)
  have hnum : (8 / 11 : ℝ≥0) = (1 : ℝ≥0) - (X.length : ℝ≥0) / Fintype.card (Fin 11) := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe]
      simp only [X, List.length_cons, List.length_nil, Nat.reduceAdd, Fintype.card_fin,
        NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one]
      norm_num)]
    simp [X]
    norm_num
  exact hnum ▸ h

end Witness

end Cslib.Crypto.Protocols.VOLE.PSI
