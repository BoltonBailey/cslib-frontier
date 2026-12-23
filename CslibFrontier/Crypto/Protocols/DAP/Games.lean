/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Crypto.Protocols.DAP.Spec
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# DAP and Mastic VIDPF Security Games and Minimal Defensive Counterexamples

Canonical L2 security games and defensive missing-check counterexample theorems for the Distributed
Aggregation Protocol (`draft-ietf-ppm-dap`) and Mastic VIDPF (`draft-mouris-cfrg-mastic`,
background context; locators not verified; tracking issue `#18410`):

1. **Word-level Mastic VIDPF tree-consistency game (`vidpfTreeConsistencyGame`):**
   - Evaluates arbitrary client-submitted depth-`n` VIDPF keys `(seed₀, seed₁, levels, queries)`
     over bit words using a `4κ + 2`-bit expanding generator `gen` and keyed hashes `(hNode,
     hProof)`.
   - `vidpfWordTreeInconsistent` flags any well-formed submission that passes `H_proof` tag
     equality (`tag₀ = tag₁`) while violating either per-node proof equality (`π₀(q) ≠ π₁(q)`) or
     same-control-bit pad consistency (`ctrl₀ = ctrl₁ ∧ (outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠
     proofPad₁)`).
2. **DAP report confidentiality game (`dapReportConfExperiment`):**
   - Two-stage adaptive chosen-ciphertext game modeling a corrupt aggregator attacking the honest
     target aggregator's HPKE-encrypted input share under DAP `"dap-XX input share"` role-bound
     `info` (`dapWordInfo`) and injective AAD binding (`dapWordAAD`).
3. **Minimal defensive missing-check counterexample theorems:**
   - **Batch-overlap privacy break (`uncheckedDAP_batchOverlap_recovers_secret_input`,
     `uncheckedDAP_batchOverlap_advantage_one`):** running actual `runDAPBatch` twice under
     `BatchPolicy.mk minSize true false` (omitting cross-batch disjointness) lets a malicious
     collector query two valid-sized deduplicated batches `rest` and `target :: rest` differing in
     a single target report and recover `target.measurement` with distinguishing advantage `= 1`,
     whereas `BatchPolicy.strict minSize` rejects the second batch when `1 ≤ minSize`.
   - **Sybil / anti-replay privacy break (`uncheckedDAP_sybilReplay_recovers_secret_input`,
     `uncheckedDAP_sybilReplay_advantage_one`):** running actual `runDAPBatch` under
     `BatchPolicy.mk k false true` (omitting within-batch `report_id` deduplication) lets a
     malicious leader/collector submit `List.replicate k target` (satisfying `minBatchSize = k`)
     and distinguish any `m₀, m₁` with `k • m₀ ≠ k • m₁` with advantage `= 1`, whereas
     `BatchPolicy.strict k` rejects the batch when `2 ≤ k`.
   - **Missing-AAD ciphertext splicing (`uncheckedDAP_missingAAD_splicing_attack`):** omitting
     `InputShareAad` binding lets a 1-query adversary replay `(enc*, ct*)` under a fresh
     `report_id` and recover the challenge input share with advantage `= 1`.
   - **Unchecked VIDPF off-path corruption (`uncheckedVIDPF_offPath_corruption_attack`):** omitting
     the `H_proof` verification check lets a malicious client tamper with `seedCW` inside a single
     shared public share `pubBad` (`k₀Bad.pub = k₁Bad.pub`) to induce a nonzero off-path output,
     whereas enabling `vidpfVerify` rejects `(k₀Bad, k₁Bad)`.

## Scope

This module defines the L2 security experiments and proves defensive mathematical counterexamples
demonstrating the necessity of disjoint-batch enforcement, `report_id` anti-replay, HPKE AAD
binding, and VIDPF `H_proof` verification (`#18410`); positive CRHF/PRG/HPKE/VDAF reductions live
in `DAP.VIDPFSecurity` and `DAP.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.DAP.VIDPFWordLevelCW`, `Cslib.Crypto.Protocols.DAP.VIDPFWordQuery`,
  `Cslib.Crypto.Protocols.DAP.VIDPFWordSubmission`, `Cslib.Crypto.Protocols.DAP.VIDPFWordNode`:
  word-level VIDPF submission and node records with `enc_structure`/`dec_structure` codecs.
* `Cslib.Crypto.Protocols.DAP.vidpfWordEvalNode`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordNodeProof`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordTreeTag`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordTreeInconsistent`,
  `Cslib.Crypto.Protocols.DAP.vidpfTreeConsistencyGame`: word-level VIDPF evaluation and
  tree-consistency security game.
* `Cslib.Crypto.Protocols.DAP.DAPReportChoice`, `Cslib.Crypto.Protocols.DAP.DAPReportQuery`,
  `Cslib.Crypto.Protocols.DAP.DAPReportConfAdv`, `Cslib.Crypto.Protocols.DAP.dapWordInfo`,
  `Cslib.Crypto.Protocols.DAP.dapWordAAD`, `Cslib.Crypto.Protocols.DAP.dapReportConfExperiment`,
  `Cslib.Crypto.Protocols.DAP.uncheckedNoAadReportConfExperiment`: DAP HPKE report confidentiality
  game and missing-AAD ablation.
* `Cslib.Crypto.Protocols.DAP.dapIdealBatchAgg`,
  `Cslib.Crypto.Protocols.DAP.uncheckedBatchOverlapView`,
  `Cslib.Crypto.Protocols.DAP.uncheckedSybilReplayView`: additive batch aggregation and unchecked
  batch-overlap / Sybil replay views.

## Main results

* `Cslib.Crypto.Protocols.DAP.dapWordAAD_injective`,
  `Cslib.Crypto.Protocols.DAP.dapWordInfo_leader_ne_helper`: word-level AAD and role separation.
* `Cslib.Crypto.Protocols.DAP.uncheckedDAP_batchOverlap_recovers_secret_input`,
  `Cslib.Crypto.Protocols.DAP.uncheckedDAP_batchOverlap_advantage_one`: minimal defensive
  batch-overlap privacy-break counterexample.
* `Cslib.Crypto.Protocols.DAP.uncheckedDAP_sybilReplay_recovers_secret_input`,
  `Cslib.Crypto.Protocols.DAP.uncheckedDAP_sybilReplay_advantage_one`: minimal defensive
  Sybil/anti-replay privacy-break counterexample.
* `Cslib.Crypto.Protocols.DAP.uncheckedDAP_missingAAD_splicing_attack`: minimal defensive
  missing-AAD ciphertext splicing counterexample.
* `Cslib.Crypto.Protocols.DAP.uncheckedVIDPF_offPath_corruption_attack`: minimal defensive
  unchecked-VIDPF off-path corruption counterexample.

## References

* T. Geoghegan, C. Patton, B. Pitman, E. Rescorla, C. Wood,
  *Distributed Aggregation Protocol for Privacy Preserving Measurement* (`draft-ietf-ppm-dap`,
  background context; locator not verified).
* D. Mouris, C. Patton, N. G. Tsoutsos, *Mastic: Private Weighted Heavy-Hitters and
  Attribute-Based Metrics* (`draft-mouris-cfrg-mastic`, background context; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.HPKE Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-Level VIDPF Representation and Tree-Consistency Game -/

/-- Word-level per-level correction word for Mastic VIDPF. -/
@[ext]
structure VIDPFWordLevelCW where
  /-- Seed correction mask `seedCW` (length `κ`). -/
  seedCW : List Bool
  /-- Left-child control-bit correction mask. -/
  ctrlL : Bool
  /-- Right-child control-bit correction mask. -/
  ctrlR : Bool
  /-- Incremental output correction word. -/
  outCW : List Bool
  /-- Verification proof correction word `proofCW` (length `ν`). -/
  proofCW : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder for `VIDPFWordLevelCW`. -/
dec_structure encVIDPFWordLevelCW decVIDPFWordLevelCW : VIDPFWordLevelCW where
  seedCW : Decoder.bits, ctrlL : Decoder.bool, ctrlR : Decoder.bool,
  outCW : Decoder.bits, proofCW : Decoder.bits

/-- Word-level VIDPF prefix query `(depth, path)` (`1 ≤ depth ≤ levels.length`). -/
@[ext]
structure VIDPFWordQuery where
  /-- Prefix length (`1`-indexed depth into the binary tree). -/
  depth : ℕ
  /-- Evaluation path bit list. -/
  path : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder for `VIDPFWordQuery` (unary `depth`, raw `path`).
-/
dec_structure encVIDPFWordQuery decVIDPFWordQuery : VIDPFWordQuery where
  depth : Decoder.unary, path : Decoder.bits

/-- Malicious-client submission in the word-level VIDPF tree-consistency game. -/
@[ext]
structure VIDPFWordSubmission where
  /-- Root seed delivered to Server `0` (Leader). -/
  seed₀ : List Bool
  /-- Root seed delivered to Server `1` (Helper). -/
  seed₁ : List Bool
  /-- Shared per-level correction words. -/
  levels : List VIDPFWordLevelCW
  /-- Queried prefix list `Q`. -/
  queries : List VIDPFWordQuery
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder for `VIDPFWordSubmission`. -/
dec_structure encVIDPFWordSubmission decVIDPFWordSubmission : VIDPFWordSubmission where
  seed₀ : Decoder.bits, seed₁ : Decoder.bits,
  levels : (Decoder.list decVIDPFWordLevelCW), queries : (Decoder.list decVIDPFWordQuery)

/-- Word-level node state `(seed, ctrl)` along a VIDPF GGM-tree evaluation path. -/
@[ext]
structure VIDPFWordNode where
  /-- Current PRG seed word. -/
  seed : List Bool
  /-- Current control bit. -/
  ctrl : Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `VIDPFWordNode`. -/
enc_structure encVIDPFWordNode : VIDPFWordNode where
  seed : encBits, ctrl : encBool

/-- Single-level word-level GGM-tree step for a `4κ + 2`-bit expanding generator `gen`. -/
@[expose] def vidpfWordStep (gen : List Bool → List Bool) (κ : ℕ)
    (st : VIDPFWordNode) (cw : VIDPFWordLevelCW) (dir : Bool) : VIDPFWordNode :=
  let out := gen st.seed
  let sL := out.take κ
  let tL := out.getD κ false
  let sR := (out.drop (κ + 1)).take κ
  let tR := out.getD (2 * κ + 1) false
  if dir then
    { seed := if st.ctrl then List.zipWith xor sR cw.seedCW else sR
      ctrl := xor tR (st.ctrl && cw.ctrlR) }
  else
    { seed := if st.ctrl then List.zipWith xor sL cw.seedCW else sL
      ctrl := xor tL (st.ctrl && cw.ctrlL) }

/-- Extract the `κ`-bit `outPad` slice `[2κ + 2 .. 3κ + 2)` from `gen s`. -/
@[expose] def vidpfWordOutPad (gen : List Bool → List Bool) (κ : ℕ) (s : List Bool) : List Bool :=
  ((gen s).drop (2 * κ + 2)).take κ

/-- Extract the `κ`-bit `proofPad` slice `[3κ + 2 .. 4κ + 2)` from `gen s`. -/
@[expose] def vidpfWordProofPad (gen : List Bool → List Bool) (κ : ℕ) (s : List Bool) : List Bool :=
  ((gen s).drop (3 * κ + 2)).take κ

/-- Evaluate party `b`'s word-level node state at query `q` by folding `vidpfWordStep` over
`(levels.take q.depth).zip q.path` (at most `levels.length` steps). -/
@[expose] def vidpfWordEvalNode (gen : List Bool → List Bool) (κ : ℕ)
    (b : Bool) (initSeed : List Bool) (levels : List VIDPFWordLevelCW)
    (q : VIDPFWordQuery) : VIDPFWordNode :=
  ((levels.take q.depth).zip q.path).foldl (fun st p => vidpfWordStep gen κ st p.1 p.2)
    ⟨initSeed, b⟩

/-- Default empty level correction word for total `List.getD` lookups. -/
@[expose] def defaultVIDPFWordLevelCW : VIDPFWordLevelCW :=
  ⟨[], false, false, [], []⟩

/-- Compute party `b`'s word-level per-node verification proof share `π_b(q)`:
`hNode kNode (encTripleBits (prefix ++ [ctrl], outPad, proofPad)) ⊕ (if ctrl then proofCW else 0)`.
Binding `st.ctrl` into the hashed domain matches `vidpfNodeProof`. -/
@[expose] def vidpfWordNodeProof (gen : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool) (kNode : List Bool) (κ : ℕ)
    (b : Bool) (initSeed : List Bool) (levels : List VIDPFWordLevelCW)
    (q : VIDPFWordQuery) : List Bool :=
  let st := vidpfWordEvalNode gen κ b initSeed levels q
  let outPad := vidpfWordOutPad gen κ st.seed
  let proofPad := vidpfWordProofPad gen κ st.seed
  let h := hNode kNode (encTripleBits (q.path.take q.depth ++ [st.ctrl], outPad, proofPad))
  let cw := levels.getD (q.depth - 1) defaultVIDPFWordLevelCW
  if st.ctrl then List.zipWith xor h cw.proofCW else h

/-- Compute party `b`'s list of per-node verification proof shares across `queries`. -/
@[expose] def vidpfWordNodeProofList (gen : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool) (kNode : List Bool) (κ : ℕ)
    (b : Bool) (initSeed : List Bool) (levels : List VIDPFWordLevelCW)
    (queries : List VIDPFWordQuery) : List (List Bool) :=
  queries.map fun q => vidpfWordNodeProof gen hNode kNode κ b initSeed levels q

/-- Compute party `b`'s aggregated word-level `H_proof` tag over `queries`. -/
@[expose] def vidpfWordTreeTag (gen : List Bool → List Bool)
    (hNode hProof : List Bool → List Bool → List Bool) (kNode kProof : List Bool) (κ : ℕ)
    (b : Bool) (initSeed : List Bool) (levels : List VIDPFWordLevelCW)
    (queries : List VIDPFWordQuery) : List Bool :=
  hProof kProof (encList encBits
    (vidpfWordNodeProofList gen hNode kNode κ b initSeed levels queries))

/-- Wire-format well-formedness check on a `VIDPFWordSubmission`: every level's `proofCW` has
length `ν` and every query depth satisfies `1 ≤ q.depth ≤ levels.length`. -/
@[expose] def vidpfWordSubmissionWellFormed (ν : ℕ) (sub : VIDPFWordSubmission) : Bool :=
  (sub.levels.all fun l => decide (l.proofCW.length = ν)) &&
  (sub.queries.all fun q => decide (1 ≤ q.depth ∧ q.depth ≤ sub.levels.length))

/-- Local per-query inconsistency predicate: either the two servers' per-node proofs differ
(`π₀(q) ≠ π₁(q)`), or their control bits match (`ctrl₀ = ctrl₁`) while their derived pads differ
(`outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠ proofPad₁`, breaking off-path zero cancellation). -/
@[expose] def vidpfWordQueryInconsistent (gen : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool) (kNode : List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) (q : VIDPFWordQuery) : Bool :=
  let π₀ := vidpfWordNodeProof gen hNode kNode κ false sub.seed₀ sub.levels q
  let π₁ := vidpfWordNodeProof gen hNode kNode κ true sub.seed₁ sub.levels q
  let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
  let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
  let out₀ := vidpfWordOutPad gen κ st₀.seed
  let out₁ := vidpfWordOutPad gen κ st₁.seed
  let prf₀ := vidpfWordProofPad gen κ st₀.seed
  let prf₁ := vidpfWordProofPad gen κ st₁.seed
  (π₀ != π₁) || (st₀.ctrl == st₁.ctrl && (out₀ != out₁ || prf₀ != prf₁))

/-- Winning condition of the **VIDPF Tree-Consistency Game**: a well-formed submission passes
`H_proof` tag equality (`tag₀ = tag₁`) while violating consistency on at least one queried prefix
`q ∈ sub.queries`. -/
@[expose] def vidpfWordTreeInconsistent (gen : List Bool → List Bool)
    (hNode hProof : List Bool → List Bool → List Bool) (ν : ℕ)
    (kNode kProof : List Bool) (κ : ℕ) (sub : VIDPFWordSubmission) : Bool :=
  let tag₀ :=
    vidpfWordTreeTag gen hNode hProof kNode kProof κ false sub.seed₀ sub.levels sub.queries
  let tag₁ :=
    vidpfWordTreeTag gen hNode hProof kNode kProof κ true sub.seed₁ sub.levels sub.queries
  vidpfWordSubmissionWellFormed ν sub &&
    (tag₀ == tag₁) &&
    sub.queries.any (vidpfWordQueryInconsistent gen hNode kNode κ sub)

/-- **VIDPF Tree-Consistency Security Game:** samples uniform hash keys `kProof, kNode ← {0,1}^n`,
runs adversary `A n kProof kNode` to obtain a client submission `sub`, and checks whether `sub`
passes `H_proof` verification while exhibiting a tree/pad inconsistency. -/
@[expose] noncomputable def vidpfTreeConsistencyGame (gen : List Bool → List Bool)
    (hNode hProof : List Bool → List Bool → List Bool) (κ ν : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) (n : ℕ) : Game :=
  ProbComp.eval do
    let kProof ← BitString.sampleList n
    let kNode ← BitString.sampleList n
    let sub ← A n kProof kNode
    pure (vidpfWordTreeInconsistent gen hNode hProof (ν n) kNode kProof (κ n) sub)

/-! ### 2. DAP Report Confidentiality Game and Missing-AAD Ablation -/

/-- Phase-1 challenge output of a DAP report-confidentiality adversary attacking the honest target
aggregator's HPKE-encrypted input share. -/
structure DAPReportChoice where
  /-- First challenge plaintext input share (`bit = false`). -/
  share₀ : List Bool
  /-- Second challenge plaintext input share (`bit = true`). -/
  share₁ : List Bool
  /-- DAP task identifier (`TaskID`) bound in AAD. -/
  taskId : List Bool
  /-- Encoded `ReportMetadata` (`reportId`, `time`, extensions) bound in AAD. -/
  metaBits : List Bool
  /-- Broadcast VDAF `publicShare` bound in AAD. -/
  publicShare : List Bool
  /-- Adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `DAPReportChoice`. -/
enc_structure encDAPReportChoice : DAPReportChoice where
  share₀ : encBits, share₁ : encBits, taskId : encBits,
  metaBits : encBits, publicShare : encBits, state : encBits

/-- Decryption oracle query `(enc, taskId, metaBits, publicShare, ct)` submitted to the honest
target aggregator in the DAP report-confidentiality game. -/
structure DAPReportQuery where
  /-- Encapsulated KEM key `enc`. -/
  enc : List Bool
  /-- DAP task identifier `taskId`. -/
  taskId : List Bool
  /-- Encoded `ReportMetadata` (`reportId`, `time`, extensions). -/
  metaBits : List Bool
  /-- Broadcast VDAF `publicShare`. -/
  publicShare : List Bool
  /-- AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `DAPReportQuery`. -/
dec_structure encDAPReportQuery decDAPReportQuery : DAPReportQuery where
  enc : Decoder.bits, taskId : Decoder.bits, metaBits : Decoder.bits,
  publicShare : Decoder.bits, ct : Decoder.bits

/-- Two-stage adaptive adversary against DAP report confidentiality for a target aggregator role. -/
structure DAPReportConfAdv where
  /-- Phase 1: given target aggregator's HPKE public key `pk`, query decryption and emit
  `DAPReportChoice`. -/
  choose : List Bool → FunctionOracleComp Unit DAPReportChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query decryption (excluding the challenge report) and
  output a Boolean guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Word-level DAP HPKE `info` string matching `dapInputShareInfo` under `bytesToBitsBE`:
`labelBits ++ bytesToBitsBE [Role.client.toByte, targetRole.toByte]`. -/
@[expose] def dapWordInfo (labelBits : List Bool) (targetRole : Role) : List Bool :=
  labelBits ++ bytesToBitsBE [Role.client.toByte, targetRole.toByte]

/-- Leader and Helper word-level DAP HPKE `info` strings are strictly distinct for every label. -/
theorem dapWordInfo_leader_ne_helper (labelBits : List Bool) :
    dapWordInfo labelBits .leader ≠ dapWordInfo labelBits .helper := by
  intro h
  simp only [dapWordInfo, List.append_cancel_left_eq] at h
  have hbytes := bytesToBitsBE_injective h
  cases hbytes

/-- Word-level injective framing of DAP `InputShareAad` binding `(taskId, metaBits, publicShare)`.
-/
@[expose] def dapWordAAD (taskId metaBits publicShare : List Bool) : List Bool :=
  encTripleBits (taskId, metaBits, publicShare)

/-- `dapWordAAD` is strictly injective in `(taskId, metaBits, publicShare)`. -/
theorem dapWordAAD_injective {t₁ t₂ m₁ m₂ p₁ p₂ : List Bool}
    (h : dapWordAAD t₁ m₁ p₁ = dapWordAAD t₂ m₂ p₂) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ p₁ = p₂ := by
  have heq := encTripleBits.injective h
  exact ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩

/-- Honest target aggregator's word-level report decryption evaluation binding `dapWordInfo` and
`dapWordAAD`. -/
@[expose] def dapReportOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (sk : List Bool) (q : DAPReportQuery) : Option (List Bool) :=
  (E.decaps sk q.enc).bind fun ss =>
    let kn := ks ss (dapWordInfo labelBits targetRole)
    aead.decrypt kn.1 q.ct (dapWordAAD q.taskId q.metaBits q.publicShare) kn.2

/-- **DAP Report Confidentiality Experiment (IND-CCA2 against the non-target aggregator):**
samples `(pk, sk) ← E.keyGen` for the honest `targetRole`, grants adaptive `dapReportOpenFn`
decryption access in Phase 1, encrypts `share_bit` under `(dapWordInfo, dapWordAAD)`, and runs
Phase 2 against a decryption oracle rejecting only the exact challenge tuple
`(enc*, taskId*, metaBits*, publicShare*, ct*)`. -/
@[expose] noncomputable def dapReportConfExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (A : DAPReportConfAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (encSilentOption encBits
      (dapReportOpenFn E ks aead labelBits targetRole keys.2 (decDAPReportQuery.decode req.2)))
  if valid choice.share₀ choice.share₁ then
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 (dapWordInfo labelBits targetRole)
    let aadStar := dapWordAAD choice.taskId choice.metaBits choice.publicShare
    let ctStar := aead.encrypt kn.1 (if bit then choice.share₁ else choice.share₀) aadStar kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      let q := decDAPReportQuery.decode req.2
      if q == ⟨encOut.1, choice.taskId, choice.metaBits, choice.publicShare, ctStar⟩ then
        pure []
      else
        pure (encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole keys.2 q))
  else
    return false

/-- Ablation of `dapReportConfExperiment` that **omits `InputShareAad` binding** (passing empty
AAD `[]` to AEAD encrypt/decrypt), used solely to prove the defensive missing-AAD splicing
counterexample `uncheckedDAP_missingAAD_splicing_attack`. -/
@[expose] noncomputable def uncheckedNoAadReportConfExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (A : DAPReportConfAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    let q := decDAPReportQuery.decode req.2
    pure (encSilentOption encBits ((E.decaps keys.2 q.enc).bind fun ss =>
      let kn := ks ss (dapWordInfo labelBits targetRole)
      aead.decrypt kn.1 q.ct [] kn.2))
  if valid choice.share₀ choice.share₁ then
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 (dapWordInfo labelBits targetRole)
    let ctStar := aead.encrypt kn.1 (if bit then choice.share₁ else choice.share₀) [] kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      let q := decDAPReportQuery.decode req.2
      if q == ⟨encOut.1, choice.taskId, choice.metaBits, choice.publicShare, ctStar⟩ then
        pure []
      else
        pure (encSilentOption encBits ((E.decaps keys.2 q.enc).bind fun ss =>
          let kn := ks ss (dapWordInfo labelBits targetRole)
          aead.decrypt kn.1 q.ct [] kn.2))
  else
    return false

/-! ### 3. Minimal Defensive Missing-Check Counterexample Theorems -/

/-- Additive ideal batch aggregate over a list of DAP client inputs. -/
@[expose] def dapIdealBatchAgg {Agg : Type} [AddCommGroup Agg]
    (batch : List (DAPClientInput Agg)) : Agg :=
  (batch.map DAPClientInput.measurement).sum

/-- **Minimal Defensive Batch-Overlap Privacy-Break Counterexample (Exact Recovery):**
when cross-batch disjointness is omitted, querying two overlapping batches `B₁ = rest` and
`B₂ = target :: rest` differing in a single report `target` recovers `target.measurement` exactly
via `agg(B₂) - agg(B₁)`, regardless of how large `rest` is (`minBatchSize ≤ rest.length`). -/
theorem uncheckedDAP_batchOverlap_recovers_secret_input {Agg : Type} [AddCommGroup Agg]
    (target : DAPClientInput Agg) (rest : List (DAPClientInput Agg)) :
    dapIdealBatchAgg (target :: rest) - dapIdealBatchAgg rest = target.measurement := by
  simp only [dapIdealBatchAgg, List.map_cons, List.sum_cons, add_sub_cancel_right]

/-- Unchecked DAP collector view running two sequential `runDAPBatch` calls on the uploaded report
pool `⟨targetMeta, secretInput⟩ :: rest` with `enforceAntiReplay := true` and
`enforceDisjointBatches := false`, querying overlapping batches `B₁ = rest` and
`B₂ = target :: rest`. -/
@[expose] def uncheckedBatchOverlapView
    {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type}
    (v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg)
    (minSize : ℕ) (aggParam : AggParam)
    (targetMeta : ReportMetadata) (secretInput : Agg) (rest : List (DAPClientInput Agg)) :
    ProbComp (Option (Agg × Agg)) := do
  let policy : BatchPolicy := ⟨minSize, true, false⟩
  let inputs := ⟨targetMeta, secretInput⟩ :: rest
  let b₁Ids := rest.map fun r => r.metadata.reportId
  let b₂Ids := targetMeta.reportId :: b₁Ids
  match ← runDAPBatch v policy AggregatorState.empty (.selected b₁Ids) aggParam inputs with
  | none => pure none
  | some (agg₁, st₁) =>
      match ← runDAPBatch v policy st₁ (.selected b₂Ids) aggParam inputs with
      | none => pure none
      | some (agg₂, _) => pure (some (agg₁, agg₂))

private lemma filter_selected_rest {Agg : Type} (target : DAPClientInput Agg)
    (rest : List (DAPClientInput Agg))
    (hfresh : target.metadata.reportId ∉ rest.map fun r => r.metadata.reportId) :
    let b₁Ids := rest.map fun r => r.metadata.reportId
    ((target :: rest).filter fun inp =>
      (BatchSelector.selected b₁Ids).matches inp.metadata) = rest := by
  intro b₁Ids
  have hnot : b₁Ids.contains target.metadata.reportId = false :=
    Bool.eq_false_iff.mpr fun h => hfresh (List.contains_iff_mem.mp h)
  rw [List.filter_cons, BatchSelector.matches_selected, hnot]
  exact List.filter_eq_self.mpr fun r hr =>
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

private lemma filter_selected_cons_rest {Agg : Type} (target : DAPClientInput Agg)
    (rest : List (DAPClientInput Agg)) :
    let b₂Ids := target.metadata.reportId :: rest.map fun r => r.metadata.reportId
    ((target :: rest).filter fun inp =>
      (BatchSelector.selected b₂Ids).matches inp.metadata) = target :: rest := by
  intro b₂Ids
  refine List.filter_eq_self.mpr fun r hr => ?_
  rw [BatchSelector.matches_selected, List.contains_iff_mem]
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr', rfl⟩)

private lemma eval_uncheckedBatchOverlapView {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type} [AddCommGroup Agg]
    {v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg}
    {valid : AggParam → Agg → Prop}
    (hcorr : v.IsCorrect valid (fun _ ms => ms.sum))
    (minSize : ℕ) (aggParam : AggParam) (rest : List (DAPClientInput Agg))
    (targetMeta : ReportMetadata) (m : Agg)
    (hsize : minSize ≤ rest.length)
    (hnodup : (rest.map fun r => r.metadata.reportId).Nodup)
    (hfresh : targetMeta.reportId ∉ rest.map fun r => r.metadata.reportId)
    (hvalidRest : ∀ r ∈ rest, valid aggParam r.measurement)
    (hvalidM : valid aggParam m) :
    ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m rest) =
      PMF.pure (some (dapIdealBatchAgg rest, dapIdealBatchAgg (⟨targetMeta, m⟩ :: rest))) := by
  let policy : BatchPolicy := ⟨minSize, true, false⟩
  let inputs : List (DAPClientInput Agg) := ⟨targetMeta, m⟩ :: rest
  let b₁Ids := rest.map fun r => r.metadata.reportId
  let b₂Ids := targetMeta.reportId :: b₁Ids
  let st₁ : AggregatorState := ⟨[], [b₁Ids]⟩
  let st₂ : AggregatorState := ⟨[], [b₂Ids, b₁Ids]⟩
  have hfilt₁ : (inputs.filter fun inp => (BatchSelector.selected b₁Ids).matches inp.metadata) =
      rest := filter_selected_rest ⟨targetMeta, m⟩ rest hfresh
  have hfilt₂ : (inputs.filter fun inp => (BatchSelector.selected b₂Ids).matches inp.metadata) =
      inputs := filter_selected_cons_rest ⟨targetMeta, m⟩ rest
  have hacc₁ : AggregatorState.empty.acceptBatch policy b₁Ids = some st₁ := by
    simp only [AggregatorState.acceptBatch, AggregatorState.empty, policy, Bool.not_true,
      Bool.not_false, Bool.false_or, Bool.true_or, b₁Ids, List.length_map, hsize, hnodup,
      decide_true, Bool.and_self, ↓reduceIte, st₁]
  have hacc₂ : st₁.acceptBatch policy b₂Ids = some st₂ := by
    have hsize₂ : minSize ≤ b₂Ids.length := by
      simp only [b₂Ids, b₁Ids, List.length_cons, List.length_map]; omega
    have hnodup₂ : b₂Ids.Nodup := List.nodup_cons.mpr ⟨hfresh, hnodup⟩
    simp only [AggregatorState.acceptBatch, policy, Bool.not_true, Bool.not_false, Bool.false_or,
      Bool.true_or, hsize₂, hnodup₂, decide_true, Bool.and_self, ↓reduceIte, st₁, st₂]
  have hrun₁ := dap_batch_correct hcorr policy AggregatorState.empty st₁ (.selected b₁Ids) aggParam
    inputs (by rw [hfilt₁]; exact hacc₁) (fun inp hinp hm =>
      hvalidRest inp (hfilt₁ ▸ List.mem_filter.mpr ⟨hinp, hm⟩))
  have hrun₂ := dap_batch_correct hcorr policy st₁ st₂ (.selected b₂Ids) aggParam inputs
    (by rw [hfilt₂]; exact hacc₂) (fun inp hinp _ =>
      (List.mem_cons.mp hinp).elim (fun h => h ▸ hvalidM) (hvalidRest inp))
  rw [hfilt₁] at hrun₁
  rw [hfilt₂] at hrun₂
  dsimp only [uncheckedBatchOverlapView, dapIdealBatchAgg]
  change ProbComp.eval (runDAPBatch v policy AggregatorState.empty (.selected b₁Ids) aggParam
      inputs >>= fun o => match o with
        | none => pure none
        | some (agg₁, st₁) =>
            runDAPBatch v policy st₁ (.selected b₂Ids) aggParam inputs >>= fun o₂ =>
              match o₂ with | none => pure none | some (agg₂, _) => pure (some (agg₁, agg₂))) = _
  rw [ProbComp.eval_bind, hrun₁, PMF.pure_bind, ProbComp.eval_bind, hrun₂, PMF.pure_bind,
    ProbComp.eval_pure]

/-- **Minimal Defensive Batch-Overlap Privacy-Break Counterexample (Advantage = 1):**
for any correct additive 2-aggregator VDAF `v`, any minimum batch size `minSize ≥ 1`, any valid
background batch `rest` with `minSize ≤ rest.length` and distinct `reportId`s, any fresh
`targetMeta`, and any two distinct valid secret inputs `m₀ ≠ m₁`:
1. `BatchPolicy.strict minSize` rejects the second overlapping batch `b₂Ids` (`acceptBatch = none`).
2. When `enforceDisjointBatches := false` (`uncheckedBatchOverlapView`, running actual
   `runDAPBatch` twice), there exists a deterministic collector distinguisher `D` achieving exact
   distinguishing advantage `1` even though both queried batches satisfy size and within-batch
   `Nodup` checks. -/
theorem uncheckedDAP_batchOverlap_advantage_one
    {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type} [AddCommGroup Agg]
    (v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg)
    {valid : AggParam → Agg → Prop}
    (hcorr : v.IsCorrect valid (fun _ ms => ms.sum))
    (minSize : ℕ) (hmin : 1 ≤ minSize) (aggParam : AggParam)
    (rest : List (DAPClientInput Agg)) (targetMeta : ReportMetadata)
    (hsize : minSize ≤ rest.length)
    (hnodup : (rest.map fun r => r.metadata.reportId).Nodup)
    (hfresh : targetMeta.reportId ∉ rest.map fun r => r.metadata.reportId)
    (hvalidRest : ∀ r ∈ rest, valid aggParam r.measurement)
    {m₀ m₁ : Agg} (hvalid₀ : valid aggParam m₀) (hvalid₁ : valid aggParam m₁) (hne : m₀ ≠ m₁) :
    let b₁Ids := rest.map fun r => r.metadata.reportId
    let b₂Ids := targetMeta.reportId :: b₁Ids
    (⟨[], [b₁Ids]⟩ : AggregatorState).acceptBatch (BatchPolicy.strict minSize) b₂Ids = none ∧
    ∃ D : Option (Agg × Agg) → ProbComp Bool,
      Game.advantage
        (ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₀ rest >>= D))
        (ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₁ rest >>= D)) =
          1 := by
  classical
  dsimp only
  have hstrictReject :
      (⟨[], [rest.map fun r => r.metadata.reportId]⟩ : AggregatorState).acceptBatch
        (BatchPolicy.strict minSize)
        (targetMeta.reportId :: rest.map fun r => r.metadata.reportId) = none := by
    by_cases hacc :
        (⟨[], [rest.map fun r => r.metadata.reportId]⟩ : AggregatorState).acceptBatch
          (BatchPolicy.strict minSize)
          (targetMeta.reportId :: rest.map fun r => r.metadata.reportId) = none
    · exact hacc
    · obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.mp hacc
      have hdisj := (acceptBatch_implies_valid hst').2.2
        (rest.map fun r => r.metadata.reportId) List.mem_cons_self
      cases rest with
      | nil => simp only [List.length_nil] at hsize; omega
      | cons r₀ rs =>
        have hr₀ : r₀.metadata.reportId ∈ (r₀ :: rs).map fun r => r.metadata.reportId :=
          List.mem_cons_self
        exact absurd hr₀ (hdisj (List.mem_cons_of_mem _ hr₀))
  refine ⟨hstrictReject,
    fun o => pure (match o with | some p => decide (p.2 - p.1 = m₁) | none => false), ?_⟩
  rw [ProbComp.eval_bind, ProbComp.eval_bind,
    eval_uncheckedBatchOverlapView hcorr minSize aggParam rest targetMeta m₀
      hsize hnodup hfresh hvalidRest hvalid₀,
    eval_uncheckedBatchOverlapView hcorr minSize aggParam rest targetMeta m₁
      hsize hnodup hfresh hvalidRest hvalid₁]
  have h0 : dapIdealBatchAgg (⟨targetMeta, m₀⟩ :: rest) - dapIdealBatchAgg rest = m₀ :=
    uncheckedDAP_batchOverlap_recovers_secret_input ⟨targetMeta, m₀⟩ rest
  have h1 : dapIdealBatchAgg (⟨targetMeta, m₁⟩ :: rest) - dapIdealBatchAgg rest = m₁ :=
    uncheckedDAP_batchOverlap_recovers_secret_input ⟨targetMeta, m₁⟩ rest
  simp only [PMF.pure_bind, ProbComp.eval_pure, h0, h1, decide_eq_false hne, decide_true]
  rw [Game.advantage_comm, Game.advantage_pure_false, Game.succProbability_pure_true]

/-- Unchecked DAP collector view running `runDAPBatch` with `enforceAntiReplay := false` and
`enforceDisjointBatches := true` when a malicious leader/collector replays a single target report
`k` times into one batch of size `k`. -/
@[expose] def uncheckedSybilReplayView
    {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type}
    (v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg)
    (k : ℕ) (aggParam : AggParam)
    (targetMeta : ReportMetadata) (secretInput : Agg) : ProbComp (Option Agg) := do
  let policy : BatchPolicy := ⟨k, false, true⟩
  let replayed := List.replicate k (⟨targetMeta, secretInput⟩ : DAPClientInput Agg)
  match ← runDAPBatch v policy AggregatorState.empty
      (.selected [targetMeta.reportId]) aggParam replayed with
  | none => pure none
  | some (agg, _) => pure (some agg)

/-- **Minimal Defensive Sybil / Anti-Replay Counterexample (Exact Scaling):**
replaying `target` `k` times into one unchecked batch yields aggregate `k • target.measurement`. -/
theorem uncheckedDAP_sybilReplay_recovers_secret_input {Agg : Type} [AddCommGroup Agg]
    (k : ℕ) (target : DAPClientInput Agg) :
    dapIdealBatchAgg (List.replicate k target) = k • target.measurement := by
  simp only [dapIdealBatchAgg, List.map_replicate, List.sum_replicate]

private lemma eval_uncheckedSybilReplayView {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type} [AddCommGroup Agg]
    {v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg}
    {valid : AggParam → Agg → Prop}
    (hcorr : v.IsCorrect valid (fun _ ms => ms.sum))
    (k : ℕ) (aggParam : AggParam) (targetMeta : ReportMetadata) (m : Agg)
    (hvalidM : valid aggParam m) :
    ProbComp.eval (uncheckedSybilReplayView v k aggParam targetMeta m) =
      PMF.pure (some (k • m)) := by
  let policy : BatchPolicy := ⟨k, false, true⟩
  let replayed := List.replicate k (⟨targetMeta, m⟩ : DAPClientInput Agg)
  let ids := List.replicate k targetMeta.reportId
  let st' : AggregatorState := ⟨[], [ids]⟩
  have hfilt : (replayed.filter fun inp =>
      (BatchSelector.selected [targetMeta.reportId]).matches inp.metadata) = replayed := by
    refine List.filter_eq_self.mpr fun inp hinp => ?_
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hinp
    simp only [BatchSelector.matches_selected, List.contains_iff_mem, List.mem_singleton]
  have hmap : (replayed.map fun inp => inp.metadata.reportId) = ids := List.map_replicate
  have hacc : AggregatorState.empty.acceptBatch policy ids = some st' := by
    simp only [AggregatorState.acceptBatch, AggregatorState.empty,
      AggregatorState.isDisjointFromCollected, List.all_nil, policy, Bool.not_false, Bool.not_true,
      Bool.true_or, Bool.false_or, Bool.and_true, decide_eq_true_eq, ids, List.length_replicate,
      le_refl, ↓reduceIte, st']
  have hrun : ProbComp.eval (runDAPBatch v policy AggregatorState.empty
      (.selected [targetMeta.reportId]) aggParam replayed) =
      PMF.pure (some (k • m, st')) := by
    have h := dap_batch_correct hcorr policy AggregatorState.empty st'
      (.selected [targetMeta.reportId]) aggParam replayed
      (by rw [hfilt, hmap]; exact hacc)
      (fun inp hinp _ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hinp
        exact hvalidM)
    simpa only [hfilt, replayed, List.map_replicate, List.sum_replicate] using h
  dsimp only [uncheckedSybilReplayView]
  change ProbComp.eval (runDAPBatch v policy AggregatorState.empty
      (.selected [targetMeta.reportId]) aggParam replayed >>= fun o =>
        match o with | none => pure none | some (agg, _) => pure (some agg)) = _
  rw [ProbComp.eval_bind, hrun, PMF.pure_bind, ProbComp.eval_pure]

/-- **Minimal Defensive Sybil / Anti-Replay Privacy-Break Counterexample (Advantage = 1):**
for any correct additive 2-aggregator VDAF `v`, any `k ≥ 2`, any `targetMeta`, and any two valid
secret inputs `m₀, m₁` with `k • m₀ ≠ k • m₁`:
1. `BatchPolicy.strict k` rejects the replayed batch (`acceptBatch = none`).
2. When `enforceAntiReplay := false` (`uncheckedSybilReplayView`, running actual `runDAPBatch`),
   replaying the single target report `k` times satisfies `minBatchSize = k` and yields a
   deterministic distinguisher `D` achieving exact advantage `1`. -/
theorem uncheckedDAP_sybilReplay_advantage_one
    {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type} [AddCommGroup Agg]
    (v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg)
    {valid : AggParam → Agg → Prop}
    (hcorr : v.IsCorrect valid (fun _ ms => ms.sum))
    (k : ℕ) (hk : 2 ≤ k) (aggParam : AggParam) (targetMeta : ReportMetadata)
    {m₀ m₁ : Agg} (hvalid₀ : valid aggParam m₀) (hvalid₁ : valid aggParam m₁)
    (hne : k • m₀ ≠ k • m₁) :
    AggregatorState.empty.acceptBatch (BatchPolicy.strict k)
      (List.replicate k targetMeta.reportId) = none ∧
    ∃ D : Option Agg → ProbComp Bool,
      Game.advantage
        (ProbComp.eval (uncheckedSybilReplayView v k aggParam targetMeta m₀ >>= D))
        (ProbComp.eval (uncheckedSybilReplayView v k aggParam targetMeta m₁ >>= D)) = 1 := by
  classical
  have hstrictReject : AggregatorState.empty.acceptBatch (BatchPolicy.strict k)
      (List.replicate k targetMeta.reportId) = none := by
    by_cases hacc : AggregatorState.empty.acceptBatch (BatchPolicy.strict k)
        (List.replicate k targetMeta.reportId) = none
    · exact hacc
    · obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.mp hacc
      have hnodup := (acceptBatch_implies_valid hst').2.1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_comm 2 j, List.replicate_succ, List.nodup_cons, List.mem_cons, true_or,
        not_true_eq_false, false_and] at hnodup
  refine ⟨hstrictReject, fun o => pure (decide (o = some (k • m₁))), ?_⟩
  rw [ProbComp.eval_bind, ProbComp.eval_bind,
    eval_uncheckedSybilReplayView hcorr k aggParam targetMeta m₀ hvalid₀,
    eval_uncheckedSybilReplayView hcorr k aggParam targetMeta m₁ hvalid₁]
  have hneOpt : (some (k • m₀) : Option Agg) ≠ some (k • m₁) := fun h => hne (Option.some.inj h)
  simp only [PMF.pure_bind, ProbComp.eval_pure, decide_eq_false hneOpt, decide_true]
  rw [Game.advantage_comm, Game.advantage_pure_false, Game.succProbability_pure_true]

/-- **Minimal Defensive Missing-AAD Splicing Counterexample (Advantage = 1):**
when `InputShareAad` binding is omitted (`uncheckedNoAadReportConfExperiment`), a 1-query adversary
choosing any two valid distinct input shares `s₀ ≠ s₁` replays `(enc*, ct*)` under a fresh
`metaBits' ≠ metaBits` to the Phase-2 decryption oracle and recovers `bit` with exact advantage `1`.
-/
theorem uncheckedDAP_missingAAD_splicing_attack
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hAead : aead.Correct)
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool)
    {s₀ s₁ : List Bool} (hval : valid s₀ s₁ = true) (hne : s₀ ≠ s₁) :
    ∃ A : DAPReportConfAdv,
      Experiment.advantage
        (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid A false)
        (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid A true) = 1 := by
  let A : DAPReportConfAdv :=
    { choose := fun _ => pure ⟨s₀, s₁, [], [false], [], []⟩
      guess := fun _ encStar ctStar => do
        let raw ← ProbOracleComp.query ((), encDAPReportQuery ⟨encStar, [], [true], [], ctStar⟩)
        return raw == encSilentOption encBits (some s₁) }
  refine ⟨A, ?_⟩
  have heval : ∀ b : Bool,
      ProbComp.eval
        (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid A b) =
        PMF.pure b := by
    intro b
    have hneqQ : ∀ encStar ctStar : List Bool,
        (⟨encStar, [], [true], [], ctStar⟩ : DAPReportQuery) ≠
          ⟨encStar, [], [false], [], ctStar⟩ := by
      intro encStar ctStar h
      have hm := congrArg DAPReportQuery.metaBits h
      cases hm
    simp only [uncheckedNoAadReportConfExperiment, A, hval, ↓reduceIte, pmf_norm, runWith_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun encOut henc => ?_
    have hdec : E.decaps keys.2 encOut.1 = some encOut.2 := hCorr keys hkeys encOut henc
    have hneq := hneqQ encOut.1 (aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
      (if b then s₁ else s₀) [] (ks encOut.2 (dapWordInfo labelBits targetRole)).2)
    have hbeqF : ((⟨encOut.1, [], [true], [],
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if b then s₁ else s₀) [] (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩ :
        DAPReportQuery) == ⟨encOut.1, [], [false], [],
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if b then s₁ else s₀) [] (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩) =
        false := beq_false_of_ne hneq
    simp only [decDAPReportQuery.decode_enc, hbeqF, Bool.false_eq_true, ↓reduceIte, hdec,
      Option.bind_some, pmf_norm]
    rw [hAead]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hneEnc : encSilentOption encBits (some s₀) ≠ encSilentOption encBits (some s₁) :=
        fun h => hne (Option.some.inj ((encSilentOption encBits).injective h))
      simp only [beq_false_of_ne hneEnc]
    · simp only [↓reduceIte, beq_self_eq_true]
  simp only [Experiment.advantage, heval false, heval true]
  rw [Game.advantage_comm, Game.advantage_pure_false, Game.succProbability_pure_true]

/-- **Minimal Defensive Unchecked-VIDPF Off-Path Corruption Counterexample:**
if the `H_proof` verification check is omitted, a malicious client can alter level-`0`'s `seedCW`
inside a **single shared public share** `pubBad` delivered to both servers (`k₀Bad.pub = k₁Bad.pub`)
so that:
1. At any off-path query `x` with `x 0 ≠ α 0`, Server `0`'s level-`0` state is unchanged (since its
   initial control bit is `false`) while Server `1`'s seed is shifted, yielding a nonzero off-path
   additive output `eval₀(x) + eval₁(x) ≠ 0` whenever `convert` distinguishes the two `outPad`s.
2. When `vidpfVerify` is enabled, it rejects `(k₀Bad, k₁Bad)` on `[⟨0, x⟩]` whenever `proofHash`
   does not collide on the resulting honest vs. tampered node proofs. -/
theorem uncheckedVIDPF_offPath_corruption_attack {κ n ν : ℕ} {Out Tag : Type}
    [AddCommGroup Out] [DecidableEq Tag]
    (prg : VIDPFPRG κ) (convert : BitString κ → Out) (nodeHash : VIDPFNodeHash κ ν)
    (proofHash : List (BitString ν) → Tag)
    (s₀ s₁ : BitString κ) (α x : Fin (n + 1) → Bool) (β : Fin (n + 1) → Out)
    (hdiff : x 0 ≠ α 0) (δ : BitString κ)
    (htampered :
      let (k₀, _) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
      let stHon := vidpfEvalNode prg false k₀ x 0
      let cw0 := (k₀.pub.levels 0).dpfCW
      let stBad := dpfStep prg.tree ⟨s₁, true⟩ { cw0 with seedCW := cw0.seedCW + δ } (x 0)
      convert (prg.outPad stHon.seed) ≠ convert (prg.outPad stBad.seed))
    (hTagNe :
      let (k₀, _) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
      let stHon := vidpfEvalNode prg false k₀ x 0
      let cw0 := (k₀.pub.levels 0).dpfCW
      let stBad := dpfStep prg.tree ⟨s₁, true⟩ { cw0 with seedCW := cw0.seedCW + δ } (x 0)
      let π : DPFNode κ → BitString ν := fun st =>
        let h := nodeHash (vidpfPrefixBits x 0 ++ [st.ctrl])
          (prg.outPad st.seed) (prg.proofPad st.seed)
        if st.ctrl then h + (k₀.pub.levels 0).proofCW else h
      proofHash [π stHon] ≠ proofHash [π stBad]) :
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    let levelsBad : Fin (n + 1) → VIDPFLevelCW κ Out ν := fun i =>
      if i = 0 then
        { k₀.pub.levels 0 with
          dpfCW := { (k₀.pub.levels 0).dpfCW with
            seedCW := (k₀.pub.levels 0).dpfCW.seedCW + δ } }
      else k₀.pub.levels i
    let pubBad : VIDPFPublicShare κ (n + 1) Out ν := ⟨levelsBad⟩
    let k₀Bad : VIDPFKey κ (n + 1) Out ν := ⟨k₀.initSeed, pubBad⟩
    let k₁Bad : VIDPFKey κ (n + 1) Out ν := ⟨k₁.initSeed, pubBad⟩
    vidpfEvalLevel prg convert false k₀Bad x 0 + vidpfEvalLevel prg convert true k₁Bad x 0 ≠ 0 ∧
      vidpfVerify prg nodeHash proofHash k₀Bad k₁Bad [⟨0, x⟩] = false := by
  dsimp only
  set k₀ := (vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β).1
  set k₁ := (vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β).2
  set cwBad : DPFCW κ :=
    { (k₀.pub.levels 0).dpfCW with seedCW := (k₀.pub.levels 0).dpfCW.seedCW + δ }
  set levelsBad : Fin (n + 1) → VIDPFLevelCW κ Out ν := fun i =>
    if i = 0 then { k₀.pub.levels 0 with dpfCW := cwBad } else k₀.pub.levels i
  set pubBad : VIDPFPublicShare κ (n + 1) Out ν := ⟨levelsBad⟩
  set k₀Bad : VIDPFKey κ (n + 1) Out ν := ⟨k₀.initSeed, pubBad⟩
  set k₁Bad : VIDPFKey κ (n + 1) Out ν := ⟨k₁.initSeed, pubBad⟩
  have hinv := (vidpf_evalNode_invariant prg convert nodeHash s₀ s₁ α x β 0).2
    ⟨0, le_refl 0, hdiff⟩
  have hnode0Bad : vidpfEvalNode prg false k₀Bad x 0 = vidpfEvalNode prg false k₀ x 0 := by
    simp only [vidpfEvalNode, Fin.val_zero, dpfEvalPrefix, VIDPFPublicShare.dpfCWs, k₀Bad, pubBad,
      levelsBad, ↓reduceIte, dpfStep, dpfStepOut, Bool.false_eq_true, Bool.false_and,
      Bool.xor_false]
  have hnode1 : vidpfEvalNode prg true k₁ x 0 =
      dpfStep prg.tree ⟨s₁, true⟩ (k₀.pub.levels 0).dpfCW (x 0) := by
    simp only [vidpfEvalNode, Fin.val_zero, dpfEvalPrefix, VIDPFPublicShare.dpfCWs]
    rfl
  have hnode1Bad : vidpfEvalNode prg true k₁Bad x 0 =
      dpfStep prg.tree ⟨s₁, true⟩ cwBad (x 0) := by
    simp only [vidpfEvalNode, Fin.val_zero, dpfEvalPrefix, VIDPFPublicShare.dpfCWs, k₁Bad, pubBad,
      levelsBad, ↓reduceIte]
    rfl
  have hctrlBad : (vidpfEvalNode prg true k₁Bad x 0).ctrl =
      (vidpfEvalNode prg true k₁ x 0).ctrl := by
    rw [hnode1Bad, hnode1]
    simp only [dpfStep, dpfStepOut, cwBad]
    cases prg.tree s₁ with | mk pL pR =>
    cases pL with | mk sL tL =>
    cases pR with | mk sR tR =>
    cases x 0 <;> rfl
  have hctrlEq : (vidpfEvalNode prg true k₁Bad x 0).ctrl =
      (vidpfEvalNode prg false k₀ x 0).ctrl :=
    hctrlBad.trans (congrArg DPFNode.ctrl hinv.symm)
  constructor
  · intro hzero
    change vidpfEvalLevel prg convert false k₀Bad x 0 +
      vidpfEvalLevel prg convert true k₁Bad x 0 = 0 at hzero
    rw [vidpfEvalLevel, vidpfEvalLevel, hnode0Bad] at hzero
    simp only [dpfLeafShare, Bool.false_eq_true, ↓reduceIte, hctrlEq, k₀Bad, k₁Bad, pubBad,
      levelsBad] at hzero
    have hcancel : ∀ a b c : Out, (a + c) + -(b + c) = a - b := fun a b c => by abel
    rw [hcancel] at hzero
    have heq := sub_eq_zero.mp hzero
    rw [hnode1Bad] at heq
    exact htampered heq
  · dsimp only [vidpfVerify]
    rw [decide_eq_false_iff_not]
    simp only [vidpfTreeTag, List.map_cons, List.map_nil, vidpfNodeProof, hnode0Bad, hnode1Bad,
      k₀Bad, k₁Bad, pubBad, levelsBad, ↓reduceIte]
    exact hTagNe

/-- **Negative witness for `vidpfTreeConsistencyGame`:** when the proof hash `hProof` is constant
(violating collision resistance), an explicit constant adversary wins `vidpfTreeConsistencyGame`
with probability `1`. -/
theorem vidpfTreeConsistencyGame_constantHash_succProbability_one (n : ℕ) :
    let gen : List Bool → List Bool := fun s =>
      [s.headD false, false, false, false, s.headD false, false]
    let sub : VIDPFWordSubmission :=
      { seed₀ := [false]
        seed₁ := [true]
        levels := [{ seedCW := [false], ctrlL := false, ctrlR := false,
                     outCW := [false], proofCW := [] }]
        queries := [{ depth := 1, path := [false] }] }
    Game.succProbability
      (vidpfTreeConsistencyGame gen (fun _ _ => []) (fun _ _ => [])
        (fun _ => 1) (fun _ => 0) (fun _ _ _ => pure sub) n) = 1 := by
  intro gen sub
  have hinc : ∀ kNode kProof : List Bool,
      vidpfWordTreeInconsistent gen (fun _ _ => []) (fun _ _ => []) 0 kNode kProof 1 sub = true :=
    fun _ _ => rfl
  simp only [vidpfTreeConsistencyGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hinc,
    PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Negative witness for `dapReportConfExperiment`:** when the AEAD exposes the plaintext
directly (violating AEAD confidentiality), a 0-query adversary wins `dapReportConfExperiment` with
advantage `1`. -/
theorem dapReportConfExperiment_plaintextAead_advantage_one
    (labelBits : List Bool) (targetRole : Role) :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([], []), encaps := fun _ => pure ([], []), decaps := fun _ _ => some [] }
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun _ pt _ _ => pt, decrypt := fun _ ct _ _ => some ct }
    let A : DAPReportConfAdv :=
      { choose := fun _ =>
          pure { share₀ := [false], share₁ := [true], taskId := [], metaBits := [],
                 publicShare := [], state := [] }
        guess := fun _ _ ct => pure (ct.headD false) }
    Experiment.advantage
      (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A false)
      (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A true) = 1 := by
  intro E aead A
  have h0 : ProbComp.eval (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits
      targetRole (fun _ _ => true) A false) = PMF.pure false := by
    simp [dapReportConfExperiment, E, aead, A]
  have h1 : ProbComp.eval (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits
      targetRole (fun _ _ => true) A true) = PMF.pure true := by
    simp [dapReportConfExperiment, E, aead, A]
  simp [Experiment.advantage, h0, h1, Game.advantage, Game.succProbability]

-- Concrete non-vacuity check for `uncheckedVIDPF_offPath_corruption_attack` with a single shared
-- tampered public share (`k₀Bad.pub = k₁Bad.pub`) and `vidpfVerify` rejection.
private example :
    let prg : VIDPFPRG 1 :=
      { tree := ⟨fun s => ((s, false), (s, false))⟩, outPad := id, proofPad := id }
    let convert : BitString 1 → ℤ := fun s => if s 0 then 1 else 0
    let nodeHash : VIDPFNodeHash 1 1 := fun _ o _ => o
    let proofHash : List (BitString 1) → List (BitString 1) := id
    let s₀ : BitString 1 := fun _ => false
    let s₁ : BitString 1 := fun _ => true
    let α : Fin 1 → Bool := fun _ => false
    let x : Fin 1 → Bool := fun _ => true
    let β : Fin 1 → ℤ := fun _ => 1
    let δ : BitString 1 := fun _ => true
    let (k₀, k₁) := vidpfGenOfSeeds prg convert nodeHash s₀ s₁ α β
    let levelsBad : Fin 1 → VIDPFLevelCW 1 ℤ 1 := fun i =>
      if i = 0 then
        { k₀.pub.levels 0 with
          dpfCW := { (k₀.pub.levels 0).dpfCW with
            seedCW := (k₀.pub.levels 0).dpfCW.seedCW + δ } }
      else k₀.pub.levels i
    let pubBad : VIDPFPublicShare 1 1 ℤ 1 := ⟨levelsBad⟩
    let k₀Bad : VIDPFKey 1 1 ℤ 1 := ⟨k₀.initSeed, pubBad⟩
    let k₁Bad : VIDPFKey 1 1 ℤ 1 := ⟨k₁.initSeed, pubBad⟩
    vidpfEvalLevel prg convert false k₀Bad x 0 + vidpfEvalLevel prg convert true k₁Bad x 0 ≠ 0 ∧
      vidpfVerify prg nodeHash proofHash k₀Bad k₁Bad [⟨0, x⟩] = false :=
  uncheckedVIDPF_offPath_corruption_attack
    { tree := ⟨fun s => ((s, false), (s, false))⟩, outPad := id, proofPad := id }
    (fun s => if s 0 then 1 else 0) (fun _ o _ => o) id
    (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true) (fun _ => 1)
    (by decide) (fun _ => true) (by decide) (by decide)

end Cslib.Crypto.Protocols.DAP
