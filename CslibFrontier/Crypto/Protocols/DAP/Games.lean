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
import CslibFrontier.Tactic.RealizePPT

/-!
# DAP and Mastic VIDPF Security Games and Minimal Defensive Counterexamples

Canonical L2 security games and defensive missing-check counterexample theorems for the Distributed
Aggregation Protocol (`draft-ietf-ppm-dap`) and Mastic VIDPF (`draft-mouris-cfrg-mastic`,
background context; locators not verified; tracking issue `#18410`):

1. **Word-level Mastic VIDPF per-node proof and same-control-bit pad-consistency game
   (`vidpfSameCtrlPadConsistencyGame`):**
   - Evaluates arbitrary client-submitted variable-depth VIDPF keys
     `(seed₀, seed₁, levels, queries)` over bit words using a `4κ + 2`-bit expanding generator
     `gen` and keyed hashes `(hNode, hProof)`, checking wire lengths (`seed₀`, `seed₁`, `seedCW` of
     length `κ`; `proofCW` of length `ν`) and query bounds (`1 ≤ q.depth ≤ levels.length`,
     `q.depth ≤ q.path.length`) via `vidpfWordSubmissionWellFormed`.
   - `vidpfWordSameCtrlPadInconsistent` flags **only** well-formed submissions that pass `H_proof`
     tag equality (`tag₀ = tag₁`) while violating either per-node proof equality (`π₀(q) ≠ π₁(q)`)
     or same-control-bit pad consistency (`ctrl₀ = ctrl₁ ∧ (outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠
     proofPad₁)`). It does **not** enforce same-depth one-hotness (two active siblings with
     `ctrl₀ ≠ ctrl₁`), off-path seed equality when pads collide, cross-level / `outCW` consistency
     (`VIDPFWordLevelCW.outCW` is unused here), or full VIDPF verifiability (open under `#18410`).
   - Bridges word-level evaluation (`vidpfWordEvalNode`, `vidpfWordNodeProof`, `vidpfWordTreeTag`)
     to typed `DAP.VIDPF` (`vidpfEvalNode`, `vidpfNodeProof`, `vidpfTreeTag`, `vidpfVerify`) in
     both directions (`vidpfWordEvalNode_ofTyped`, `vidpfWordNodeProof_ofTyped`,
     `vidpfWordTreeTag_ofTyped`, `vidpfVerify_ofTyped_eq_word`,
     `vidpfWordSameCtrlPadInconsistent_false_typed`).
2. **DAP report confidentiality game (`dapReportConfExperiment`):**
   - Two-stage adaptive chosen-ciphertext game modeling a corrupt aggregator attacking the honest
     target aggregator's HPKE-encrypted input share under DAP `"dap-XX input share"` role-bound
     `info` (`dapWordInfo`, matching `Spec.dapInputShareInfo` via `bytesToBitsBE_dapInputShareInfo`)
     and injective bit-level AAD framing (`dapWordAAD`).
   - Note on `Spec.lean` bridge (`#18410`, `#18314`): `dapReportOpenFn` and
     `dapReportConfExperiment` operate over abstract word-level `(E, ks, aead)` and bit-level
     `dapWordAAD` (`encTripleBits`, unconditionally injective on arbitrary bit lists) rather than
     byte-level `Spec.InputShareAad.encode` / `uploadReport` / `openLeaderShare` /
     `openHelperShare` (which additionally depend on the RFC 9180 byte-level HPKE bridge tracked in
     `#18314`).
3. **Minimal defensive missing-check counterexample theorems:**
   - **Batch-overlap privacy break (`uncheckedDAP_batchOverlap_recovers_secret_input`,
     `eval_uncheckedBatchOverlapView`, `batchOverlapDistinguisher`,
     `uncheckedDAP_batchOverlap_advantage_one`):** running actual `runDAPBatch` twice under
     `BatchPolicy.mk minSize true false` (omitting cross-batch disjointness) lets the explicit
     deterministic background-independent collector distinguisher `batchOverlapDistinguisher m₁`
     query two valid-sized deduplicated batches `rest` and `target :: rest` differing in a single
     target report and recover `target.measurement` with exact outputs `false` / `true` and
     distinguishing advantage `= 1`, whereas `BatchPolicy.strict minSize` rejects the second batch
     when `1 ≤ minSize`.
   - **Sybil / anti-replay privacy break (`uncheckedDAP_sybilReplay_recovers_secret_input`,
     `uncheckedDAP_sybilReplay_advantage_one`):** running actual `runDAPBatch` under
     `BatchPolicy.mk k false true` (omitting within-batch `report_id` deduplication) lets a
     malicious leader/collector submit `List.replicate k target` (satisfying `minBatchSize = k`)
     and distinguish any `m₀, m₁` with `k • m₀ ≠ k • m₁` with advantage `= 1`, whereas
     `BatchPolicy.strict k` rejects the batch when `2 ≤ k`.
   - **Missing-AAD ciphertext splicing (`missingAadSplicingAdv`,
     `uncheckedDAP_missingAAD_splicing_attack`):** omitting `InputShareAad` binding lets the
     explicit scheme-independent 0-query Phase-1 / 1-query Phase-2 uniform strict oracle-PPT
     adversary `missingAadSplicingAdv s₀ s₁` replay `(enc*, ct*)` under a fresh `metaBits` and
     recover the challenge input share with advantage `= 1`.
   - **Unchecked VIDPF off-path corruption (`uncheckedVIDPF_offPath_corruption_attack`):** omitting
     the `H_proof` verification check lets a malicious client tamper with `seedCW` inside a single
     shared public share `pubBad` (`k₀Bad.pub = k₁Bad.pub`) to induce a nonzero off-path output,
     whereas enabling `vidpfVerify` rejects `(k₀Bad, k₁Bad)`.

## Scope

This module defines the L2 security experiments, the word-to-typed `DAP.VIDPF` evaluation bridge,
and defensive mathematical counterexamples demonstrating the necessity of disjoint-batch
enforcement, `report_id` anti-replay, HPKE AAD binding, and VIDPF `H_proof` verification
(`#18410`); positive CRHF/PRG/HPKE/VDAF reductions live in `DAP.VIDPFSecurity` and `DAP.Security`.
`vidpfSameCtrlPadConsistencyGame` models local per-node proof and same-control-bit pad consistency
only (omitting one-hotness, off-path seed equality, and cross-level/`outCW` consistency), and
`dapReportConfExperiment` operates over abstract word-level `(E, ks, aead, dapWordAAD)` without a
full byte-level bridge to `Spec.uploadReport`/`openLeaderShare`/`openHelperShare` (`#18410`,
`#18314`).

## Main definitions

* `Cslib.Crypto.Protocols.DAP.VIDPFWordLevelCW`, `Cslib.Crypto.Protocols.DAP.VIDPFWordQuery`,
  `Cslib.Crypto.Protocols.DAP.VIDPFWordSubmission`, `Cslib.Crypto.Protocols.DAP.VIDPFWordNode`:
  word-level VIDPF submission and node records with `enc_structure`/`dec_structure` codecs.
* `Cslib.Crypto.Protocols.DAP.vidpfWordEvalNode`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordNodeProof`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordTreeTag`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordSameCtrlPadQueryInconsistent`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordSameCtrlPadInconsistent`,
  `Cslib.Crypto.Protocols.DAP.vidpfSameCtrlPadConsistencyGame`: word-level VIDPF evaluation and
  local per-node proof / same-control-bit pad-consistency game.
* `Cslib.Crypto.Protocols.DAP.vidpfPRGOfWord`, `Cslib.Crypto.Protocols.DAP.vidpfNodeHashOfWord`,
  `Cslib.Crypto.Protocols.DAP.vidpfProofHashOfWord`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordSubmissionOfTyped`,
  `Cslib.Crypto.Protocols.DAP.vidpfKeyOfWord`, `Cslib.Crypto.Protocols.DAP.vidpfQueryOfWord`:
  typed/word-level `DAP.VIDPF` bridge definitions.
* `Cslib.Crypto.Protocols.DAP.DAPReportChoice`, `Cslib.Crypto.Protocols.DAP.DAPReportQuery`,
  `Cslib.Crypto.Protocols.DAP.DAPReportConfAdv`, `Cslib.Crypto.Protocols.DAP.dapWordInfo`,
  `Cslib.Crypto.Protocols.DAP.dapWordAAD`, `Cslib.Crypto.Protocols.DAP.dapReportConfExperiment`,
  `Cslib.Crypto.Protocols.DAP.uncheckedNoAadReportConfExperiment`,
  `Cslib.Crypto.Protocols.DAP.missingAadSplicingAdv`: DAP HPKE report confidentiality game,
  missing-AAD ablation, and explicit 1-query splicing adversary.
* `Cslib.Crypto.Protocols.DAP.dapIdealBatchAgg`,
  `Cslib.Crypto.Protocols.DAP.uncheckedBatchOverlapView`,
  `Cslib.Crypto.Protocols.DAP.batchOverlapDistinguisher`,
  `Cslib.Crypto.Protocols.DAP.uncheckedSybilReplayView`: additive batch aggregation, explicit
  background-independent batch-overlap distinguisher, and unchecked batch-overlap / Sybil replay
  views.

## Main results

* `Cslib.Crypto.Protocols.DAP.vidpfWordSubmissionWellFormed_ofTyped`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordEvalNode_ofTyped`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordNodeProof_ofTyped`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordTreeTag_ofTyped`,
  `Cslib.Crypto.Protocols.DAP.vidpfVerify_ofTyped_eq_word`,
  `Cslib.Crypto.Protocols.DAP.vidpfWordSameCtrlPadInconsistent_false_typed`: equivalence bridge
  connecting word-level `Games` evaluation and game predicates to typed `DAP.VIDPF`.
* `Cslib.Crypto.Protocols.DAP.bytesToBitsBE_dapInputShareInfo`,
  `Cslib.Crypto.Protocols.DAP.dapWordAAD_injective`,
  `Cslib.Crypto.Protocols.DAP.dapWordInfo_leader_ne_helper`: `Spec` info bridge, word-level AAD
  injectivity, and role separation.
* `Cslib.Crypto.Protocols.DAP.uncheckedDAP_batchOverlap_recovers_secret_input`,
  `Cslib.Crypto.Protocols.DAP.eval_uncheckedBatchOverlapView`,
  `Cslib.Crypto.Protocols.DAP.uncheckedDAP_batchOverlap_advantage_one`: minimal defensive
  batch-overlap privacy-break counterexample.
* `Cslib.Crypto.Protocols.DAP.uncheckedDAP_sybilReplay_recovers_secret_input`,
  `Cslib.Crypto.Protocols.DAP.uncheckedDAP_sybilReplay_advantage_one`: minimal defensive
  Sybil/anti-replay privacy-break counterexample.
* `Cslib.Crypto.Protocols.DAP.isQueryBounded_missingAadSplicingAdv_choose`,
  `Cslib.Crypto.Protocols.DAP.isQueryBounded_missingAadSplicingAdv_guess`,
  `Cslib.Crypto.Protocols.DAP.isOraclePPTOn_missingAadSplicingAdv_choose_uniform`,
  `Cslib.Crypto.Protocols.DAP.isOraclePPTOn_missingAadSplicingAdv_guess_uniform`,
  `Cslib.Crypto.Protocols.DAP.uncheckedDAP_missingAAD_splicing_attack`: query-bounded, uniform
  strict oracle-PPT missing-AAD ciphertext splicing counterexample.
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

/-! ### 1. Word-Level VIDPF Representation and Local Same-Control-Bit Pad-Consistency Game -/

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

/-- Malicious-client submission in the word-level VIDPF same-control-bit pad-consistency game. -/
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

/-- Wire-format well-formedness check on a `VIDPFWordSubmission`: both root seeds and every
level's `seedCW` have length `κ`, every level's `proofCW` has length `ν`, and every query
satisfies `1 ≤ q.depth ≤ sub.levels.length` and `q.depth ≤ q.path.length`. -/
@[expose] def vidpfWordSubmissionWellFormed (κ ν : ℕ) (sub : VIDPFWordSubmission) : Bool :=
  decide (sub.seed₀.length = κ) &&
  decide (sub.seed₁.length = κ) &&
  (sub.levels.all fun l => decide (l.seedCW.length = κ ∧ l.proofCW.length = ν)) &&
  (sub.queries.all fun q =>
    decide (1 ≤ q.depth ∧ q.depth ≤ sub.levels.length ∧ q.depth ≤ q.path.length))

/-- Local per-query proof and same-control-bit pad inconsistency predicate.
This predicate checks **only** per-query proof equality (`π₀(q) = π₁(q)`) and same-control-bit
`(outPad, proofPad)` equality (`ctrl₀ = ctrl₁ → outPad₀ = outPad₁ ∧ proofPad₀ = proofPad₁`);
it does **not** check same-depth one-hotness (two active siblings with `ctrl₀ ≠ ctrl₁`), off-path
seed equality under colliding pads, or cross-level/`outCW` consistency (`VIDPFWordLevelCW.outCW`
is not read; full VIDPF verifiability remains open under `#18410`). -/
@[expose] def vidpfWordSameCtrlPadQueryInconsistent (gen : List Bool → List Bool)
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

/-- Winning condition of the **local per-node proof and same-control-bit pad-consistency game**:
a well-formed submission passes `H_proof` tag equality (`tag₀ = tag₁`) while violating
`vidpfWordSameCtrlPadQueryInconsistent` on at least one queried prefix `q ∈ sub.queries`.
Falls short of full VIDPF tree consistency/verifiability: omits same-depth one-hotness, off-path
seed equality, and cross-level/`outCW` consistency (tracked under `#18410`). -/
@[expose] def vidpfWordSameCtrlPadInconsistent (gen : List Bool → List Bool)
    (hNode hProof : List Bool → List Bool → List Bool) (ν : ℕ)
    (kNode kProof : List Bool) (κ : ℕ) (sub : VIDPFWordSubmission) : Bool :=
  let tag₀ :=
    vidpfWordTreeTag gen hNode hProof kNode kProof κ false sub.seed₀ sub.levels sub.queries
  let tag₁ :=
    vidpfWordTreeTag gen hNode hProof kNode kProof κ true sub.seed₁ sub.levels sub.queries
  vidpfWordSubmissionWellFormed κ ν sub &&
    (tag₀ == tag₁) &&
    sub.queries.any (vidpfWordSameCtrlPadQueryInconsistent gen hNode kNode κ sub)

/-- **Local VIDPF Per-Node Proof and Same-Control-Bit Pad-Consistency Game:** samples uniform
hash keys `kProof, kNode ← {0,1}^n`, runs adversary `A n kProof kNode` to obtain a client
submission `sub`, and checks `vidpfWordSameCtrlPadInconsistent`. This game tests only per-node
proof agreement and same-control-bit `(outPad, proofPad)` consistency; it does **not** enforce
same-depth one-hotness, off-path seed equality, cross-level/`outCW` consistency, or full VIDPF
verifiability (open under `#18410`). -/
@[expose] noncomputable def vidpfSameCtrlPadConsistencyGame (gen : List Bool → List Bool)
    (hNode hProof : List Bool → List Bool → List Bool) (κ ν : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) (n : ℕ) : Game :=
  ProbComp.eval do
    let kProof ← BitString.sampleList n
    let kNode ← BitString.sampleList n
    let sub ← A n kProof kNode
    pure (vidpfWordSameCtrlPadInconsistent gen hNode hProof (ν n) kNode kProof (κ n) sub)

/-! ### 1b. Equivalence Bridge Between Word-Level `Games` and Typed `DAP.VIDPF` -/

/-- Typed `VIDPFPRG κ` induced by a word-level generator `gen : List Bool → List Bool`, matching
the bit slices read by `vidpfWordStep`, `vidpfWordOutPad`, and `vidpfWordProofPad`. -/
@[expose] def vidpfPRGOfWord (gen : List Bool → List Bool) (κ : ℕ) : VIDPFPRG κ where
  tree := ⟨fun s =>
    let out := gen (List.ofFn s)
    ((BitString.ofList κ (out.take κ), out.getD κ false),
     (BitString.ofList κ ((out.drop (κ + 1)).take κ), out.getD (2 * κ + 1) false))⟩
  outPad := fun s => BitString.ofList κ (vidpfWordOutPad gen κ (List.ofFn s))
  proofPad := fun s => BitString.ofList κ (vidpfWordProofPad gen κ (List.ofFn s))

/-- Typed `VIDPFNodeHash κ ν` induced by a keyed word-level hash `hNode kNode`. -/
@[expose] def vidpfNodeHashOfWord (hNode : List Bool → List Bool → List Bool)
    (kNode : List Bool) (κ ν : ℕ) : VIDPFNodeHash κ ν :=
  fun domain outPad proofPad =>
    BitString.ofList ν (hNode kNode (encTripleBits (domain, List.ofFn outPad, List.ofFn proofPad)))

/-- Typed `proofHash` induced by a keyed word-level hash `hProof kProof`. -/
@[expose] def vidpfProofHashOfWord (hProof : List Bool → List Bool → List Bool)
    (kProof : List Bool) (ν : ℕ) : List (BitString ν) → List Bool :=
  fun ps => hProof kProof (encList encBits (ps.map List.ofFn))

/-- Encode a typed `VIDPFLevelCW` into a word-level `VIDPFWordLevelCW`. -/
@[expose] def vidpfWordLevelCWOfTyped {κ ν : ℕ} {Out : Type} (encOut : Out → List Bool)
    (lv : VIDPFLevelCW κ Out ν) : VIDPFWordLevelCW :=
  ⟨List.ofFn lv.dpfCW.seedCW, lv.dpfCW.ctrlL, lv.dpfCW.ctrlR, encOut lv.outCW,
    List.ofFn lv.proofCW⟩

/-- Encode a typed `VIDPFQuery n` into a word-level `VIDPFWordQuery`. -/
@[expose] def vidpfWordQueryOfTyped {n : ℕ} (q : VIDPFQuery n) : VIDPFWordQuery :=
  ⟨q.level.val + 1, List.ofFn q.path⟩

/-- Encode typed keys `(k₀, k₁)` (sharing `k₀.pub`) and `queries` into a `VIDPFWordSubmission`. -/
@[expose] def vidpfWordSubmissionOfTyped {κ n ν : ℕ} {Out : Type} (encOut : Out → List Bool)
    (k₀ k₁ : VIDPFKey κ n Out ν) (queries : List (VIDPFQuery n)) : VIDPFWordSubmission :=
  ⟨List.ofFn k₀.initSeed, List.ofFn k₁.initSeed,
    List.ofFn (fun i => vidpfWordLevelCWOfTyped encOut (k₀.pub.levels i)),
    queries.map vidpfWordQueryOfTyped⟩

/-- Decode word-level `(initSeed, levels)` into a typed `VIDPFKey κ levels.length Out ν`. -/
@[expose] def vidpfKeyOfWord (κ ν : ℕ) {Out : Type} (decOut : List Bool → Out)
    (initSeed : List Bool) (levels : List VIDPFWordLevelCW) : VIDPFKey κ levels.length Out ν :=
  ⟨BitString.ofList κ initSeed,
    ⟨fun i =>
      let lv := levels[i.val]'i.isLt
      ⟨⟨BitString.ofList κ lv.seedCW, lv.ctrlL, lv.ctrlR⟩,
        decOut lv.outCW, BitString.ofList ν lv.proofCW⟩⟩⟩

/-- Decode a well-formed `VIDPFWordQuery` (`1 ≤ q.depth ≤ n`) into a typed `VIDPFQuery n`. -/
@[expose] def vidpfQueryOfWord (n : ℕ) (q : VIDPFWordQuery)
    (h1 : 1 ≤ q.depth) (h2 : q.depth ≤ n) : VIDPFQuery n :=
  ⟨⟨q.depth - 1, by omega⟩, fun i => q.path.getD i.val false⟩

/-- Every typed VIDPF key pair and query list encodes to a well-formed `VIDPFWordSubmission`. -/
theorem vidpfWordSubmissionWellFormed_ofTyped {κ n ν : ℕ} {Out : Type} (encOut : Out → List Bool)
    (k₀ k₁ : VIDPFKey κ n Out ν) (queries : List (VIDPFQuery n)) :
    vidpfWordSubmissionWellFormed κ ν (vidpfWordSubmissionOfTyped encOut k₀ k₁ queries) = true := by
  simp only [vidpfWordSubmissionWellFormed, vidpfWordSubmissionOfTyped, vidpfWordLevelCWOfTyped,
    vidpfWordQueryOfTyped, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_ofFn, List.mem_map, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    simp only [List.length_ofFn, and_self]
  · rintro _ ⟨q, _, rfl⟩
    simp only [List.length_ofFn]
    exact ⟨Nat.succ_pos _, q.level.isLt, q.level.isLt⟩

private lemma vidpfWordStep_ofTyped {κ ν : ℕ} {Out : Type} (gen : List Bool → List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (encOut : Out → List Bool) (st : DPFNode κ) (lv : VIDPFLevelCW κ Out ν) (dir : Bool) :
    vidpfWordStep gen κ ⟨List.ofFn st.seed, st.ctrl⟩ (vidpfWordLevelCWOfTyped encOut lv) dir =
      let st' := dpfStep (vidpfPRGOfWord gen κ).tree st lv.dpfCW dir
      ⟨List.ofFn st'.seed, st'.ctrl⟩ := by
  have hlen := hgenLen (List.ofFn st.seed) List.length_ofFn
  have hL : ((gen (List.ofFn st.seed)).take κ).length = κ := by simp; omega
  have hR : (((gen (List.ofFn st.seed)).drop (κ + 1)).take κ).length = κ := by simp; omega
  have htree : (vidpfPRGOfWord gen κ).tree st.seed =
      ((BitString.ofList κ ((gen (List.ofFn st.seed)).take κ),
        (gen (List.ofFn st.seed)).getD κ false),
       (BitString.ofList κ (((gen (List.ofFn st.seed)).drop (κ + 1)).take κ),
        (gen (List.ofFn st.seed)).getD (2 * κ + 1) false)) := rfl
  dsimp only [vidpfWordStep, vidpfWordLevelCWOfTyped, dpfStep]
  rw [htree]
  dsimp only [dpfStepOut]
  cases dir <;> cases st.ctrl <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitString.ofFn_add,
      BitString.ofFn_ofList hL, BitString.ofFn_ofList hR]

private theorem foldl_vidpfWordStep_ofTyped {κ ν : ℕ} (gen : List Bool → List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    {Out : Type} (encOut : Out → List Bool) :
    ∀ {n : ℕ} (st : DPFNode κ) (levels : Fin n → VIDPFLevelCW κ Out ν)
      (x : Fin n → Bool) (k : ℕ),
      (((List.ofFn fun i => vidpfWordLevelCWOfTyped encOut (levels i)).take k).zip
          (List.ofFn x)).foldl (fun s p => vidpfWordStep gen κ s p.1 p.2)
        ⟨List.ofFn st.seed, st.ctrl⟩ =
      let st' := dpfEvalPrefix (vidpfPRGOfWord gen κ).tree st (fun i => (levels i).dpfCW) x k
      ⟨List.ofFn st'.seed, st'.ctrl⟩
  | _, _, _, _, 0 => by simp [dpfEvalPrefix]
  | 0, _, _, _, _ + 1 => by simp [dpfEvalPrefix]
  | _ + 1, st, levels, x, k + 1 => by
    simp only [List.ofFn_succ, List.take_succ_cons, List.zip_cons_cons, List.foldl_cons,
      dpfEvalPrefix]
    rw [vidpfWordStep_ofTyped gen hgenLen encOut st (levels 0) (x 0)]
    exact foldl_vidpfWordStep_ofTyped gen hgenLen encOut _ (Fin.tail levels) (Fin.tail x) k

/-- Word-level `vidpfWordEvalNode` on encoded typed keys agrees with typed `vidpfEvalNode`. -/
theorem vidpfWordEvalNode_ofTyped {κ n ν : ℕ} {Out : Type} (gen : List Bool → List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (encOut : Out → List Bool) (b : Bool) (k : VIDPFKey κ n Out ν) (q : VIDPFQuery n) :
    vidpfWordEvalNode gen κ b (List.ofFn k.initSeed)
        (List.ofFn fun i => vidpfWordLevelCWOfTyped encOut (k.pub.levels i))
        (vidpfWordQueryOfTyped q) =
      let st := vidpfEvalNode (vidpfPRGOfWord gen κ) b k q.path q.level
      ⟨List.ofFn st.seed, st.ctrl⟩ :=
  foldl_vidpfWordStep_ofTyped gen hgenLen encOut ⟨k.initSeed, b⟩ k.pub.levels q.path
    (q.level.val + 1)

private lemma take_ofFn_eq_vidpfPrefixBits {n : ℕ} (x : Fin n → Bool) (lvl : Fin n) :
    (List.ofFn x).take (lvl.val + 1) = vidpfPrefixBits x lvl := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn, length_vidpfPrefixBits]
    exact Nat.min_eq_left lvl.isLt
  · intro i hi1 _
    simp only [List.getElem_take, List.getElem_ofFn, vidpfPrefixBits, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]

/-- Word-level `vidpfWordNodeProof` on encoded typed keys agrees with typed `vidpfNodeProof`. -/
theorem vidpfWordNodeProof_ofTyped {κ n ν : ℕ} {Out : Type}
    (gen : List Bool → List Bool) (hNode : List Bool → List Bool → List Bool) (kNode : List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (encOut : Out → List Bool) (b : Bool) (k : VIDPFKey κ n Out ν) (q : VIDPFQuery n) :
    vidpfWordNodeProof gen hNode kNode κ b (List.ofFn k.initSeed)
        (List.ofFn fun i => vidpfWordLevelCWOfTyped encOut (k.pub.levels i))
        (vidpfWordQueryOfTyped q) =
      List.ofFn (vidpfNodeProof (vidpfPRGOfWord gen κ)
        (vidpfNodeHashOfWord hNode kNode κ ν) b k q) := by
  set st := vidpfEvalNode (vidpfPRGOfWord gen κ) b k q.path q.level
  have hst := vidpfWordEvalNode_ofTyped gen hgenLen encOut b k q
  have hgen := hgenLen (List.ofFn st.seed) List.length_ofFn
  have houtLen : (vidpfWordOutPad gen κ (List.ofFn st.seed)).length = κ := by
    simp only [vidpfWordOutPad, List.length_take, List.length_drop]; omega
  have hprfLen : (vidpfWordProofPad gen κ (List.ofFn st.seed)).length = κ := by
    simp only [vidpfWordProofPad, List.length_take, List.length_drop]; omega
  have hgetD : (List.ofFn fun i => vidpfWordLevelCWOfTyped encOut (k.pub.levels i)).getD
      q.level.val defaultVIDPFWordLevelCW =
        vidpfWordLevelCWOfTyped encOut (k.pub.levels q.level) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using q.level.isLt),
      Option.getD_some, List.getElem_ofFn]
  have hout : List.ofFn ((vidpfPRGOfWord gen κ).outPad st.seed) =
      vidpfWordOutPad gen κ (List.ofFn st.seed) := BitString.ofFn_ofList houtLen
  have hprf : List.ofFn ((vidpfPRGOfWord gen κ).proofPad st.seed) =
      vidpfWordProofPad gen κ (List.ofFn st.seed) := BitString.ofFn_ofList hprfLen
  dsimp only [vidpfWordNodeProof, vidpfNodeProof]
  rw [hst]
  dsimp only [vidpfWordQueryOfTyped]
  rw [Nat.add_sub_cancel, hgetD, take_ofFn_eq_vidpfPrefixBits]
  dsimp only [vidpfWordLevelCWOfTyped, vidpfNodeHashOfWord]
  rw [hout, hprf]
  split_ifs
  · simp only [BitString.ofFn_add, BitString.ofFn_ofList (hNodeLen _)]
    rfl
  · simp only [BitString.ofFn_ofList (hNodeLen _)]
    rfl

/-- Word-level `vidpfWordTreeTag` on encoded typed keys equals typed `vidpfTreeTag`. -/
theorem vidpfWordTreeTag_ofTyped {κ n ν : ℕ} {Out : Type}
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (kNode kProof : List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (encOut : Out → List Bool) (b : Bool) (k : VIDPFKey κ n Out ν)
    (queries : List (VIDPFQuery n)) :
    vidpfWordTreeTag gen hNode hProof kNode kProof κ b (List.ofFn k.initSeed)
        (List.ofFn fun i => vidpfWordLevelCWOfTyped encOut (k.pub.levels i))
        (queries.map vidpfWordQueryOfTyped) =
      vidpfTreeTag (vidpfPRGOfWord gen κ) (vidpfNodeHashOfWord hNode kNode κ ν)
        (vidpfProofHashOfWord hProof kProof ν) b k queries := by
  simp only [vidpfWordTreeTag, vidpfWordNodeProofList, vidpfTreeTag, vidpfProofHashOfWord,
    List.map_map]
  congr 2
  refine List.map_congr_left fun q _ => ?_
  exact vidpfWordNodeProof_ofTyped gen hNode kNode hgenLen hNodeLen encOut b k q

/-- Typed `vidpfVerify` equals word-level tag equality on `vidpfWordSubmissionOfTyped`. -/
theorem vidpfVerify_ofTyped_eq_word {κ n ν : ℕ} {Out : Type}
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (kNode kProof : List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (encOut : Out → List Bool) (k₀ k₁ : VIDPFKey κ n Out ν) (hpub : k₀.pub = k₁.pub)
    (queries : List (VIDPFQuery n)) :
    let sub := vidpfWordSubmissionOfTyped encOut k₀ k₁ queries
    vidpfVerify (vidpfPRGOfWord gen κ) (vidpfNodeHashOfWord hNode kNode κ ν)
        (vidpfProofHashOfWord hProof kProof ν) k₀ k₁ queries =
      (vidpfWordTreeTag gen hNode hProof kNode kProof κ false sub.seed₀ sub.levels sub.queries ==
        vidpfWordTreeTag gen hNode hProof kNode kProof κ true sub.seed₁ sub.levels
          sub.queries) := by
  dsimp only [vidpfVerify, vidpfWordSubmissionOfTyped]
  rw [← vidpfWordTreeTag_ofTyped gen hNode hProof kNode kProof hgenLen hNodeLen encOut false k₀
      queries,
    ← vidpfWordTreeTag_ofTyped gen hNode hProof kNode kProof hgenLen hNodeLen encOut true k₁
      queries, hpub, beq_eq_decide]

private lemma wordLevels_of_vidpfKeyOfWord {κ ν : ℕ}
    (initSeed : List Bool) (levels : List VIDPFWordLevelCW)
    (hlv : ∀ l ∈ levels, l.seedCW.length = κ ∧ l.proofCW.length = ν) :
    (List.ofFn fun i => vidpfWordLevelCWOfTyped id
        ((vidpfKeyOfWord κ ν id initSeed levels).pub.levels i)) = levels :=
  List.ext_getElem (by simp) fun i _ hi => by
    have h := hlv levels[i] (List.getElem_mem hi)
    simp only [List.getElem_ofFn, vidpfWordLevelCWOfTyped, vidpfKeyOfWord]
    exact VIDPFWordLevelCW.ext (BitString.ofFn_ofList h.1) rfl rfl rfl (BitString.ofFn_ofList h.2)

private lemma take_ofFn_vidpfQueryOfWord {n : ℕ} (q : VIDPFWordQuery)
    (h1 : 1 ≤ q.depth) (h2 : q.depth ≤ n) (h3 : q.depth ≤ q.path.length) :
    (List.ofFn (vidpfQueryOfWord n q h1 h2).path).take q.depth = q.path.take q.depth :=
  List.ext_getElem (by simp; omega) fun i hi _ => by
    have hid : i < q.depth := by simp at hi; omega
    simp [vidpfQueryOfWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hid h3)]

/-- **Reverse word-to-typed bridge:** on any well-formed `VIDPFWordSubmission` that passes
word-level `H_proof` verification and avoids `vidpfWordSameCtrlPadInconsistent`, the decoded typed
keys `k₀, k₁` (for any output type `Out` and decoder `decOut : List Bool → Out`) satisfy typed
`vidpfVerify` on every query list decoded from `sub.queries`, and for every queried prefix
`q ∈ sub.queries` agree on typed `vidpfNodeProof` and same-control-bit `(outPad, proofPad)` values
(supplying the pad-consistency premise of `vidpf_offPath_zero_of_consistent` and
`vidpf_closureQueries_offPath_zero` whenever `[AddCommGroup Out]`). -/
theorem vidpfWordSameCtrlPadInconsistent_false_typed {κ ν : ℕ} {Out : Type}
    (decOut : List Bool → Out)
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (kNode kProof : List Bool)
    (hgenLen : ∀ s : List Bool, s.length = κ → 4 * κ + 2 ≤ (gen s).length)
    (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (sub : VIDPFWordSubmission)
    (hwf : vidpfWordSubmissionWellFormed κ ν sub = true)
    (htag : vidpfWordTreeTag gen hNode hProof kNode kProof κ false sub.seed₀ sub.levels
        sub.queries =
      vidpfWordTreeTag gen hNode hProof kNode kProof κ true sub.seed₁ sub.levels sub.queries)
    (hcons : vidpfWordSameCtrlPadInconsistent gen hNode hProof ν kNode kProof κ sub = false) :
    let k₀ := vidpfKeyOfWord κ ν decOut sub.seed₀ sub.levels
    let k₁ := vidpfKeyOfWord κ ν decOut sub.seed₁ sub.levels
    let prg := vidpfPRGOfWord gen κ
    let nh := vidpfNodeHashOfWord hNode kNode κ ν
    let ph := vidpfProofHashOfWord hProof kProof ν
    (∀ qs : List (VIDPFQuery sub.levels.length),
      (∀ qt ∈ qs, ∃ q ∈ sub.queries, ∃ (h1 : 1 ≤ q.depth) (h2 : q.depth ≤ sub.levels.length),
        qt = vidpfQueryOfWord sub.levels.length q h1 h2) →
      vidpfVerify prg nh ph k₀ k₁ qs = true) ∧
    ∀ q ∈ sub.queries, ∀ (h1 : 1 ≤ q.depth) (h2 : q.depth ≤ sub.levels.length),
      let qt := vidpfQueryOfWord sub.levels.length q h1 h2
      let st₀ := vidpfEvalNode prg false k₀ qt.path qt.level
      let st₁ := vidpfEvalNode prg true k₁ qt.path qt.level
      vidpfNodeProof prg nh false k₀ qt = vidpfNodeProof prg nh true k₁ qt ∧
      (st₀.ctrl = st₁.ctrl →
        prg.outPad st₀.seed = prg.outPad st₁.seed ∧
        prg.proofPad st₀.seed = prg.proofPad st₁.seed) := by
  simp only [vidpfWordSameCtrlPadInconsistent, hwf, htag, beq_self_eq_true, Bool.true_and,
    List.any_eq_false, Bool.not_eq_true] at hcons
  simp only [vidpfWordSubmissionWellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hwf
  obtain ⟨⟨⟨hs0, hs1⟩, hlv⟩, hqs⟩ := hwf
  intro k₀ k₁ prg nh ph
  suffices hper : _ from ⟨fun qs hqs' => decide_eq_true (congrArg ph <|
    List.map_congr_left fun qt hqt =>
      let ⟨q, hq, h1, h2, hEq⟩ := hqs' qt hqt
      hEq ▸ (hper q hq h1 h2).1), hper⟩
  intro q hq h1 h2 qt st₀ st₁
  have hqOk := hcons q hq
  simp only [vidpfWordSameCtrlPadQueryInconsistent, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hqOk
  have htake := take_ofFn_vidpfQueryOfWord q h1 h2 (hqs q hq).2.2
  have hdp : (vidpfWordQueryOfTyped qt).depth = q.depth := by
    simp only [vidpfWordQueryOfTyped, qt, vidpfQueryOfWord, Nat.sub_add_cancel h1]
  have hstepEq (b : Bool) (sd : List Bool) :
      vidpfWordEvalNode gen κ b sd sub.levels q =
        vidpfWordEvalNode gen κ b sd sub.levels (vidpfWordQueryOfTyped qt) := by
    have hzip (p : List Bool) : (sub.levels.take q.depth).zip p =
        (sub.levels.take q.depth).zip (p.take q.depth) :=
      List.ext_getElem (by simp; omega) fun _ _ _ => by simp
    simp only [vidpfWordEvalNode, hdp, hzip q.path, hzip (vidpfWordQueryOfTyped qt).path]
    exact congrArg (List.foldl _ _ ∘ List.zip _) htake.symm
  have hEval (b : Bool) (sd : List Bool) (hsd : sd.length = κ) :
      let st := vidpfEvalNode prg b (vidpfKeyOfWord κ ν decOut sd sub.levels) qt.path qt.level
      vidpfWordEvalNode gen κ b sd sub.levels q = ⟨List.ofFn st.seed, st.ctrl⟩ ∧
      vidpfWordNodeProof gen hNode kNode κ b sd sub.levels q =
        List.ofFn (vidpfNodeProof prg nh b (vidpfKeyOfWord κ ν decOut sd sub.levels) qt) := by
    have h0 := vidpfWordEvalNode_ofTyped gen hgenLen id b (vidpfKeyOfWord κ ν id sd sub.levels) qt
    have h1' := vidpfWordNodeProof_ofTyped gen hNode kNode hgenLen hNodeLen id b
      (vidpfKeyOfWord κ ν id sd sub.levels) qt
    rw [wordLevels_of_vidpfKeyOfWord sd sub.levels hlv,
      show List.ofFn (vidpfKeyOfWord κ ν id sd sub.levels).initSeed = sd from
        BitString.ofFn_ofList hsd] at h0 h1'
    exact ⟨(hstepEq b sd).trans h0, Eq.trans (by simp only [vidpfWordNodeProof, hstepEq, hdp,
      show (vidpfWordQueryOfTyped qt).path.take q.depth = q.path.take q.depth from htake]) h1'⟩
  have ⟨hst0, hp0⟩ := hEval false sub.seed₀ hs0
  have ⟨hst1, hp1⟩ := hEval true sub.seed₁ hs1
  refine ⟨List.ofFn_injective (hp0.symm.trans (hqOk.1.trans hp1)), fun hctrl => ?_⟩
  have hpads := hqOk.2.resolve_left (not_not.mpr (by simpa only [hst0, hst1] using hctrl))
  simp only [hst0, hst1] at hpads
  exact ⟨congrArg (BitString.ofList κ) hpads.1, congrArg (BitString.ofList κ) hpads.2⟩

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

/-- `dapWordInfo` on `bytesToBitsBE label` matches `Spec.dapInputShareInfo` under
`bytesToBitsBE`. -/
theorem bytesToBitsBE_dapInputShareInfo (label : List Byte) (targetRole : Role) :
    bytesToBitsBE (dapInputShareInfo label .client targetRole) =
      dapWordInfo (bytesToBitsBE label) targetRole := by
  simp only [dapInputShareInfo, dapWordInfo, bytesToBitsBE_append]

/-- Leader and Helper word-level DAP HPKE `info` strings are strictly distinct for every label. -/
theorem dapWordInfo_leader_ne_helper (labelBits : List Bool) :
    dapWordInfo labelBits .leader ≠ dapWordInfo labelBits .helper := by
  intro h
  simp only [dapWordInfo, List.append_cancel_left_eq] at h
  have hbytes := bytesToBitsBE_injective h
  cases hbytes

/-- Word-level unconditionally injective framing of DAP `InputShareAad` binding
`(taskId, metaBits, publicShare)` via `encTripleBits`. Note: this bit-level framing accepts
arbitrary bit lists and differs from `Spec.InputShareAad.encode` (big-endian `i2osp` byte
concatenation on fixed-width `taskId`/`reportId`); bridging word-level `dapReportOpenFn` to
byte-level `Spec.uploadReport`/`openLeaderShare`/`openHelperShare` is tracked under `#18410` and
`#18314`. -/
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

/-- Exact evaluation of `uncheckedBatchOverlapView` for any correct additive 2-aggregator VDAF `v`:
when `rest` satisfies `minSize ≤ rest.length`, distinct `reportId`s, and validity, and `targetMeta`
is fresh with valid measurement `m`, the two overlapping `runDAPBatch` calls return the exact
aggregate pair `(dapIdealBatchAgg rest, dapIdealBatchAgg (⟨targetMeta, m⟩ :: rest))`. -/
theorem eval_uncheckedBatchOverlapView {Agg AggParam VerifyKey PublicShare InputShare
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

/-- Deterministic, background-independent collector distinguisher for the unchecked batch-overlap
attack: given two overlapping batch aggregates `(a₁, a₂)`, returns `true` iff `a₂ - a₁ = m₁`. -/
@[expose] def batchOverlapDistinguisher {Agg : Type} [AddCommGroup Agg] [DecidableEq Agg]
    (m₁ : Agg) : Option (Agg × Agg) → Bool
  | some (a₁, a₂) => decide (a₂ - a₁ = m₁)
  | none => false

/-- **Minimal Defensive Batch-Overlap Privacy-Break Counterexample (Advantage = 1):**
for any correct additive 2-aggregator VDAF `v`, any minimum batch size `minSize ≥ 1`, any two
distinct valid secret inputs `m₀ ≠ m₁`, and the single fixed deterministic `rest`-independent
collector distinguisher `D := fun o => pure (batchOverlapDistinguisher m₁ o)`, for **every** valid
background batch `rest` with `minSize ≤ rest.length` and distinct `reportId`s and every fresh
`targetMeta`:
1. `BatchPolicy.strict minSize` rejects the second overlapping batch `b₂Ids` (`acceptBatch = none`).
2. When `enforceDisjointBatches := false` (`uncheckedBatchOverlapView`, running actual
   `runDAPBatch` twice), `D` outputs exact `PMF.pure false` on `m₀`, exact `PMF.pure true` on `m₁`,
   and achieves distinguishing advantage `1` even though both queried batches satisfy size and
   within-batch `Nodup` checks. -/
theorem uncheckedDAP_batchOverlap_advantage_one
    {Agg AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare : Type}
    [AddCommGroup Agg] [DecidableEq Agg]
    (v : VDAF 2 Agg AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Agg)
    {valid : AggParam → Agg → Prop}
    (hcorr : v.IsCorrect valid (fun _ ms => ms.sum))
    (minSize : ℕ) (hmin : 1 ≤ minSize) (aggParam : AggParam)
    {m₀ m₁ : Agg} (hvalid₀ : valid aggParam m₀) (hvalid₁ : valid aggParam m₁) (hne : m₀ ≠ m₁)
    (rest : List (DAPClientInput Agg)) (targetMeta : ReportMetadata)
    (hsize : minSize ≤ rest.length)
    (hnodup : (rest.map fun r => r.metadata.reportId).Nodup)
    (hfresh : targetMeta.reportId ∉ rest.map fun r => r.metadata.reportId)
    (hvalidRest : ∀ r ∈ rest, valid aggParam r.measurement) :
    let b₁Ids := rest.map fun r => r.metadata.reportId
    let b₂Ids := targetMeta.reportId :: b₁Ids
    let D : Option (Agg × Agg) → ProbComp Bool := fun o => pure (batchOverlapDistinguisher m₁ o)
    (⟨[], [b₁Ids]⟩ : AggregatorState).acceptBatch (BatchPolicy.strict minSize) b₂Ids = none ∧
    ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₀ rest >>= D) =
      PMF.pure false ∧
    ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₁ rest >>= D) =
      PMF.pure true ∧
    Game.advantage
      (ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₀ rest >>= D))
      (ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₁ rest >>= D)) =
        1 := by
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
  have h0 : dapIdealBatchAgg (⟨targetMeta, m₀⟩ :: rest) - dapIdealBatchAgg rest = m₀ :=
    uncheckedDAP_batchOverlap_recovers_secret_input ⟨targetMeta, m₀⟩ rest
  have h1 : dapIdealBatchAgg (⟨targetMeta, m₁⟩ :: rest) - dapIdealBatchAgg rest = m₁ :=
    uncheckedDAP_batchOverlap_recovers_secret_input ⟨targetMeta, m₁⟩ rest
  have heval₀ :
      ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₀ rest >>=
        fun o => pure (batchOverlapDistinguisher m₁ o)) = PMF.pure false := by
    rw [ProbComp.eval_bind, eval_uncheckedBatchOverlapView hcorr minSize aggParam rest targetMeta m₀
      hsize hnodup hfresh hvalidRest hvalid₀]
    simp only [PMF.pure_bind, ProbComp.eval_pure, batchOverlapDistinguisher, h0,
      decide_eq_false hne]
  have heval₁ :
      ProbComp.eval (uncheckedBatchOverlapView v minSize aggParam targetMeta m₁ rest >>=
        fun o => pure (batchOverlapDistinguisher m₁ o)) = PMF.pure true := by
    rw [ProbComp.eval_bind, eval_uncheckedBatchOverlapView hcorr minSize aggParam rest targetMeta m₁
      hsize hnodup hfresh hvalidRest hvalid₁]
    simp only [PMF.pure_bind, ProbComp.eval_pure, batchOverlapDistinguisher, h1, decide_true]
  refine ⟨hstrictReject, heval₀, heval₁, ?_⟩
  rw [heval₀, heval₁, Game.advantage_comm, Game.advantage_pure_false,
    Game.succProbability_pure_true]

-- Positive and contrasting negative boundary witness for `uncheckedDAP_batchOverlap_advantage_one`
-- on a concrete additive 2-aggregator VDAF over `ZMod 3`:
-- (1) For every 1-element background batch `rest = [⟨rMeta, s⟩]`, the fixed `rest`-independent
--     `batchOverlapDistinguisher 1` distinguishes `m₀ = 0` from `m₁ = 1` with advantage `1` on
--     `uncheckedBatchOverlapView`, while `BatchPolicy.strict 1` rejects the second overlapping
--     batch.
-- (2) On a single `BatchPolicy.strict 1` batch containing `target :: rest`, no `rest`-independent
--     distinguisher `D : Option (ZMod 3) → ProbComp Bool` achieves advantage `1` across all
--     `s : ZMod 3`.
private example :
    let v : VDAF 2 (ZMod 3) Unit Unit (List Byte) Unit (ZMod 3) (ZMod 3) (ZMod 3) (ZMod 3)
        (ZMod 3) (ZMod 3) (ZMod 3) :=
      { prepRounds := 1, sampleVerifyKey := pure (),
        shard := fun m _ => pure ⟨(), Fin.cases m (fun _ => 0)⟩,
        prepInit := fun _ _ _ _ _ sh => some ⟨sh, sh⟩, prepSharesToPrep := fun _ _ => some 0,
        prepNext := fun st _ => .finish st, aggregate := fun _ outs => outs.sum,
        unshard := fun _ aggs _ => some (aggs 0 + aggs 1) }
    let tMeta : ReportMetadata := ⟨[0], 0, []⟩
    let rMeta : ReportMetadata := ⟨[1], 0, []⟩
    let D_ov : Option (ZMod 3 × ZMod 3) → ProbComp Bool :=
      fun o => pure (batchOverlapDistinguisher (1 : ZMod 3) o)
    (∀ s : ZMod 3,
      let rest : List (DAPClientInput (ZMod 3)) := [⟨rMeta, s⟩]
      (⟨[], [[rMeta.reportId]]⟩ : AggregatorState).acceptBatch (BatchPolicy.strict 1)
          [tMeta.reportId, rMeta.reportId] = none ∧
      ProbComp.eval (uncheckedBatchOverlapView v 1 () tMeta 0 rest >>= D_ov) = PMF.pure false ∧
      ProbComp.eval (uncheckedBatchOverlapView v 1 () tMeta 1 rest >>= D_ov) = PMF.pure true ∧
      Game.advantage
        (ProbComp.eval (uncheckedBatchOverlapView v 1 () tMeta 0 rest >>= D_ov))
        (ProbComp.eval (uncheckedBatchOverlapView v 1 () tMeta 1 rest >>= D_ov)) = 1) ∧
    (¬ ∃ D : Option (ZMod 3) → ProbComp Bool, ∀ s : ZMod 3,
      let singleView (m : ZMod 3) := (Option.map Prod.fst) <$> runDAPBatch v (BatchPolicy.strict 1)
        AggregatorState.empty (.selected [tMeta.reportId, rMeta.reportId]) ()
        [⟨tMeta, m⟩, ⟨rMeta, s⟩]
      Game.advantage (ProbComp.eval (singleView 0 >>= D))
        (ProbComp.eval (singleView 1 >>= D)) = 1) := by
  intro v tMeta rMeta D_ov
  have hprep : ∀ rs : List (VDAF.Report (ZMod 3) (List Byte)), ∃ rv,
      ProbComp.eval (v.runBatchPrep ∅ () () rs) = PMF.pure
        ⟨rv, fun j => if j = 0 then rs.map VDAF.Report.measurement else rs.map fun _ => 0,
          true⟩ := by
    intro rs
    induction rs with
    | nil =>
      refine ⟨[], ?_⟩
      simp only [VDAF.runBatchPrep, ProbComp.eval_pure]
      congr 2
      funext j
      split_ifs <;> rfl
    | cons r rest ih =>
      obtain ⟨rv, hrv⟩ := ih
      let sh : Fin 2 → ZMod 3 := Fin.cases r.measurement (fun _ => 0)
      have hr : (v.runPrep () () r.nonce () sh).outShares = fun j => some (sh j) := by
        funext j
        simp only [VDAF.runPrep, VDAF.runPrepSteps, VDAF.sequenceFin_some, v]
        rfl
      have hacc : (v.runPrep () () r.nonce () sh).allAccepted = true := by
        simp [VDAF.PrepTranscript.allAccepted, hr]
      refine ⟨⟨(), (∅ : Finset (Fin 2)).restrict sh,
        (v.runPrep () () r.nonce () sh).rounds⟩ :: rv, ?_⟩
      simp only [VDAF.runBatchPrep, show v.shard r.measurement r.nonce = pure ⟨(), sh⟩ from rfl,
        pmf_norm, hrv, hr, hacc, Bool.and_self]
      congr 2
      funext j
      fin_cases j <;> rfl
  have hcorr : v.IsCorrect (fun _ _ => True) (fun _ ms => ms.sum) := fun _ rs _ => by
    obtain ⟨rv, hrv⟩ := hprep rs
    simp [VDAF.runHonestBatch, v, hrv, pmf_norm]
  refine ⟨fun s => uncheckedDAP_batchOverlap_advantage_one v hcorr 1 le_rfl () trivial trivial
      (by decide : (0 : ZMod 3) ≠ 1) [⟨rMeta, s⟩] tMeta le_rfl (by simp [rMeta])
      (by simp [tMeta, rMeta]) (fun _ _ => trivial), fun ⟨D, hD⟩ => ?_⟩
  have hsingle (m s : ZMod 3) :
      ProbComp.eval (((Option.map Prod.fst) <$> runDAPBatch v (BatchPolicy.strict 1)
          AggregatorState.empty (.selected [tMeta.reportId, rMeta.reportId]) ()
          [⟨tMeta, m⟩, ⟨rMeta, s⟩]) >>= D) = ProbComp.eval (D (some (m + s))) := by
    have hrun := dap_batch_correct hcorr (BatchPolicy.strict 1) AggregatorState.empty
      ⟨[], [[tMeta.reportId, rMeta.reportId]]⟩ (.selected [tMeta.reportId, rMeta.reportId]) ()
      [⟨tMeta, m⟩, ⟨rMeta, s⟩]
      (by simp [AggregatorState.acceptBatch, AggregatorState.isDisjointFromCollected,
        BatchPolicy.strict, AggregatorState.empty, BatchSelector.matches_selected, tMeta, rMeta])
      (fun _ _ _ => trivial)
    simp [hrun, tMeta, rMeta, pmf_norm]
  let p : ZMod 3 → ℝ := fun x => Game.succProbability (ProbComp.eval (D (some x)))
  have hp0 (x : ZMod 3) : 0 ≤ p x := NNReal.coe_nonneg _
  have hp1 (x : ZMod 3) : p x ≤ 1 := by exact_mod_cast Game.succProbability_le_one _
  have hstep (s : ZMod 3) : |p s - p (1 + s)| = 1 := by
    have hs := hD s
    dsimp only at hs
    rw [hsingle 0 s, hsingle 1 s, zero_add] at hs
    simpa [p, Game.advantage, NNReal.dist_eq] using congrArg (fun x : ℝ≥0 => (x : ℝ)) hs
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hstep 0) with h01 | h01 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      (by simpa [show (1 : ZMod 3) + 1 = 2 by decide] using hstep 1) with h12 | h12 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      (by simpa [show (1 : ZMod 3) + 2 = 0 by decide] using hstep 2) with h20 | h20 <;>
    linarith [hp0 0, hp1 0, hp0 1, hp1 1, hp0 2, hp1 2]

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

/-- Explicit 0-query Phase-1 / 1-query Phase-2 adversary exploiting omitted AAD binding in
`uncheckedNoAadReportConfExperiment`. Independent of `(E, ks, aead, labelBits, targetRole, valid)`,
it chooses `(s₀, s₁)` with challenge `metaBits = [false]`, replays `(enc*, ct*)` under fresh
`metaBits = [true]`, and caps the oracle reply at `s₁.length + 2` bits so any strictly longer `s₀`
having `s₁` as a prefix stays distinguishable from `encSilentOption encBits (some s₁)`. -/
@[expose] def missingAadSplicingAdv (s₀ s₁ : List Bool) : DAPReportConfAdv where
  choose _ := pure ⟨s₀, s₁, [], [false], [], []⟩
  guess _ encStar ctStar := do
    let raw ← List.take (s₁.length + 2) <$>
      ProbOracleComp.query ((), encDAPReportQuery ⟨encStar, [], [true], [], ctStar⟩)
    return raw == encSilentOption encBits (some s₁)

/-- `missingAadSplicingAdv` makes `0` Phase-1 decryption-oracle queries. -/
theorem isQueryBounded_missingAadSplicingAdv_choose (s₀ s₁ : List Bool) :
    ∀ pk, ((missingAadSplicingAdv s₀ s₁).choose pk).IsQueryBounded 0 :=
  fun _ => .pure _ 0

/-- `missingAadSplicingAdv` makes at most `1` Phase-2 decryption-oracle query. -/
theorem isQueryBounded_missingAadSplicingAdv_guess (s₀ s₁ : List Bool) :
    ∀ st enc ct, ((missingAadSplicingAdv s₀ s₁).guess st enc ct).IsQueryBounded 1 := by
  intro st enc ct
  simpa only [missingAadSplicingAdv, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.query ((), encDAPReportQuery ⟨enc, [], [true], [], ct⟩)).bind
      fun _ => .pure _ 0

/-- Uniform strict oracle-PPT certificate for `(missingAadSplicingAdv s₀ s₁).choose` in
`((s₀, s₁), pk)`. -/
theorem isOraclePPTOn_missingAadSplicingAdv_choose_uniform :
    IsOraclePPTOn (encProd (encProd encBits encBits) encBits) encDAPReportChoice
      (fun p => (missingAadSplicingAdv p.1.1 p.1.2).choose p.2) := by
  unfold missingAadSplicingAdv
  realize_ppt

/-- Uniform strict oracle-PPT certificate for `(missingAadSplicingAdv s₀ s₁).guess` in
`((s₀, s₁), (st, enc, ct))`. -/
theorem isOraclePPTOn_missingAadSplicingAdv_guess_uniform :
    IsOraclePPTOn (encProd (encProd encBits encBits) encTripleBits) encBool
      (fun p => (missingAadSplicingAdv p.1.1 p.1.2).guess p.2.1 p.2.2.1 p.2.2.2) := by
  unfold missingAadSplicingAdv
  realize_ppt

/-- Fixed-`(s₀, s₁)` strict oracle-PPT certificate for `(missingAadSplicingAdv s₀ s₁).choose`. -/
theorem isOraclePPTOn_missingAadSplicingAdv_choose (s₀ s₁ : List Bool) :
    IsOraclePPTOn encBits encDAPReportChoice (missingAadSplicingAdv s₀ s₁).choose :=
  isOraclePPTOn_missingAadSplicingAdv_choose_uniform.preprocess
    (prepare := fun pk => ((s₀, s₁), pk)) (by realize_ppt)

/-- Fixed-`(s₀, s₁)` strict oracle-PPT certificate for `(missingAadSplicingAdv s₀ s₁).guess`. -/
theorem isOraclePPTOn_missingAadSplicingAdv_guess (s₀ s₁ : List Bool) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (missingAadSplicingAdv s₀ s₁).guess p.1 p.2.1 p.2.2) :=
  isOraclePPTOn_missingAadSplicingAdv_guess_uniform.preprocess
    (prepare := fun p => ((s₀, s₁), p)) (by realize_ppt)

private lemma take_encSilentOption_ne {s₀ s₁ : List Bool} (hne : s₀ ≠ s₁) :
    (encSilentOption encBits (some s₀)).take (s₁.length + 2) ≠
      encSilentOption encBits (some s₁) := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [encSilentOption_some, encBits_apply, List.length_take, List.length_cons] at hlen
  have hle : s₀.length + 1 ≤ s₁.length + 2 := by omega
  have htake : (encSilentOption encBits (some s₀)).take (s₁.length + 2) =
      encSilentOption encBits (some s₀) :=
    List.take_of_length_le (by simpa only [encSilentOption_some, encBits_apply, List.length_cons]
      using hle)
  rw [htake] at heq
  exact hne (Option.some.inj ((encSilentOption encBits).injective heq))

/-- **Minimal Defensive Missing-AAD Splicing Counterexample (Advantage = 1):**
when `InputShareAad` binding is omitted (`uncheckedNoAadReportConfExperiment`), the explicit
scheme-independent 0-query Phase-1 / 1-query Phase-2 strict oracle-PPT adversary
`missingAadSplicingAdv s₀ s₁` recovers `bit` with exact advantage `1` for any correct KEM `E`,
correct AEAD `aead`, and valid distinct input shares `s₀ ≠ s₁`. -/
theorem uncheckedDAP_missingAAD_splicing_attack
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hAead : aead.Correct)
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool)
    {s₀ s₁ : List Bool} (hval : valid s₀ s₁ = true) (hne : s₀ ≠ s₁) :
    Experiment.advantage
      (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid
        (missingAadSplicingAdv s₀ s₁) false)
      (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid
        (missingAadSplicingAdv s₀ s₁) true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval
        (uncheckedNoAadReportConfExperiment E ks aead labelBits targetRole valid
          (missingAadSplicingAdv s₀ s₁) b) =
        PMF.pure b := by
    intro b
    have hneqQ : ∀ encStar ctStar : List Bool,
        (⟨encStar, [], [true], [], ctStar⟩ : DAPReportQuery) ≠
          ⟨encStar, [], [false], [], ctStar⟩ := by
      intro encStar ctStar h
      have hm := congrArg DAPReportQuery.metaBits h
      cases hm
    simp only [uncheckedNoAadReportConfExperiment, missingAadSplicingAdv, hval, ↓reduceIte,
      pmf_norm, runWith_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun encOut henc => ?_
    have hdec : E.decaps keys.2 encOut.1 = some encOut.2 := hCorr keys hkeys encOut henc
    have hbeqF : ((⟨encOut.1, [], [true], [],
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if b then s₁ else s₀) [] (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩ :
        DAPReportQuery) == ⟨encOut.1, [], [false], [],
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if b then s₁ else s₀) [] (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩) =
        false := beq_false_of_ne (hneqQ _ _)
    simp only [decDAPReportQuery.decode_enc, hbeqF, Bool.false_eq_true, ↓reduceIte, hdec,
      Option.bind_some, pmf_norm]
    rw [hAead]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne (take_encSilentOption_ne hne)]
    · have htake1 : (encSilentOption encBits (some s₁)).take (s₁.length + 2) =
          encSilentOption encBits (some s₁) :=
        List.take_of_length_le (by simp [encSilentOption_some])
      simp only [↓reduceIte, htake1, beq_self_eq_true]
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

/-- **Negative witness for `vidpfSameCtrlPadConsistencyGame` (constant `hProof`):**
with non-degenerate 1-bit proofs (`ν = 1`, `proofCW = [false]`), opposite control bits
(`ctrlL = true`, disabling the same-control-bit pad disjunct), and a non-constant 1-bit `hNode`
separating the two parties' proof shares (`π₀ = [false] ≠ [true] = π₁`):
1. a constant `hProof` (colliding on `[[false]]` and `[[true]]`) lets the explicit constant
   adversary win `vidpfSameCtrlPadConsistencyGame` with probability `1` purely via `π₀ != π₁`; and
2. replacing `hProof` with injective `fun _ m => m` on the exact same submission and `hNode`
   reduces `succProbability` to `0`. -/
theorem vidpfSameCtrlPadConsistencyGame_constantHash_succProbability_one (n : ℕ) :
    let gen : List Bool → List Bool := fun s =>
      [s.headD false, false, false, false, s.headD false, false]
    let hNode : List Bool → List Bool → List Bool := fun _ m =>
      [decide (m = encTripleBits ([false, true], [true], [false]))]
    let sub : VIDPFWordSubmission :=
      { seed₀ := [false]
        seed₁ := [true]
        levels := [{ seedCW := [false], ctrlL := true, ctrlR := false,
                     outCW := [false], proofCW := [false] }]
        queries := [{ depth := 1, path := [false] }] }
    Game.succProbability
      (vidpfSameCtrlPadConsistencyGame gen hNode (fun _ _ => [false])
        (fun _ => 1) (fun _ => 1) (fun _ _ _ => pure sub) n) = 1 ∧
    Game.succProbability
      (vidpfSameCtrlPadConsistencyGame gen hNode (fun _ m => m)
        (fun _ => 1) (fun _ => 1) (fun _ _ _ => pure sub) n) = 0 := by
  intro gen hNode sub
  have hinc : ∀ kNode kProof : List Bool,
      vidpfWordSameCtrlPadInconsistent gen hNode (fun _ _ => [false]) 1 kNode kProof 1 sub =
        true :=
    fun _ _ => rfl
  have hno : ∀ kNode kProof : List Bool,
      vidpfWordSameCtrlPadInconsistent gen hNode (fun _ m => m) 1 kNode kProof 1 sub =
        false :=
    fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [vidpfSameCtrlPadConsistencyGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hinc, PMF.bind_const, Game.succProbability, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  · simp only [vidpfSameCtrlPadConsistencyGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hno, PMF.bind_const, Game.succProbability_pure_false]

-- Contrasting constant-`hNode` witness at non-degenerate `ν = 1` and injective `hProof`:
-- with `ctrlL = false` (equal control bits `false = false` and divergent `outPad`
-- `[false] ≠ [true]`), constant `hNode := fun _ _ => [false]` wins with probability `1` even under
-- injective `hProof`, whereas a separating `hNode` yields probability `0`.
private example (n : ℕ) :
    let gen : List Bool → List Bool := fun s =>
      [s.headD false, false, false, false, s.headD false, false]
    let hNodeSep : List Bool → List Bool → List Bool := fun _ m =>
      [decide (m = encTripleBits ([false, false], [true], [false]))]
    let sub : VIDPFWordSubmission :=
      { seed₀ := [false]
        seed₁ := [true]
        levels := [{ seedCW := [false], ctrlL := false, ctrlR := false,
                     outCW := [false], proofCW := [false] }]
        queries := [{ depth := 1, path := [false] }] }
    Game.succProbability
      (vidpfSameCtrlPadConsistencyGame gen (fun _ _ => [false]) (fun _ m => m)
        (fun _ => 1) (fun _ => 1) (fun _ _ _ => pure sub) n) = 1 ∧
    Game.succProbability
      (vidpfSameCtrlPadConsistencyGame gen hNodeSep (fun _ m => m)
        (fun _ => 1) (fun _ => 1) (fun _ _ _ => pure sub) n) = 0 := by
  intro gen hNodeSep sub
  have hinc : ∀ kNode kProof : List Bool,
      vidpfWordSameCtrlPadInconsistent gen (fun _ _ => [false]) (fun _ m => m) 1 kNode kProof 1 sub
        = true :=
    fun _ _ => rfl
  have hno : ∀ kNode kProof : List Bool,
      vidpfWordSameCtrlPadInconsistent gen hNodeSep (fun _ m => m) 1 kNode kProof 1 sub =
        false :=
    fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [vidpfSameCtrlPadConsistencyGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hinc, PMF.bind_const, Game.succProbability, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  · simp only [vidpfSameCtrlPadConsistencyGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hno, PMF.bind_const, Game.succProbability_pure_false]

-- Positive honest 1-hot witness exercising the word/typed bridge and negative 4-XOR 2-hot boundary
-- witness for `vidpfWordSameCtrlPadInconsistent`:
-- (1) Honest 1-hot keys from `vidpfGenOfSeeds` over `Out = ℤ` encode via
--     `vidpfWordSubmissionWellFormed_ofTyped` and `vidpfVerify_ofTyped_eq_word`, and pass through
--     `vidpfWordSameCtrlPadInconsistent_false_typed` (composed with
--     `vidpf_offPath_zero_of_consistent`) to verify typed `vidpfVerify` and off-path cancellation
--     to `0 : ℤ` on the decoded keys.
-- (2) A well-formed 2-hot submission (activating both depth-1 siblings `ctrl₀ ≠ ctrl₁`) passes
--     `tag₀ = tag₁` under an `hNode` injective on all 4 queried inputs (zero 2-way collisions)
--     and injective `hProof := fun _ m => m`, yet yields
--     `vidpfWordSameCtrlPadInconsistent = false`, witnessing that one-hotness / 4-XOR soundness
--     lies outside `vidpfSameCtrlPadConsistencyGame`.
private example :
    let gen : List Bool → List Bool := fun s =>
      [s.headD false, false, s.headD false, false, s.headD false, s.headD false]
    let x00 := encTripleBits ([false, false], [false], [false])
    let x10 := encTripleBits ([false, true], [true], [true])
    let x01 := encTripleBits ([true, false], [false], [false])
    let hNode : List Bool → List Bool → List Bool := fun _ m =>
      if m == x00 then [false, false]
      else if m == x10 then [false, true]
      else if m == x01 then [true, false]
      else [true, true]
    let hProof : List Bool → List Bool → List Bool := fun _ m => m
    let prg := vidpfPRGOfWord gen 1
    let convert : BitString 1 → ℤ := fun s => if s 0 then 1 else 0
    let nh := vidpfNodeHashOfWord hNode [] 1 2
    let ph := vidpfProofHashOfWord hProof [] 2
    let ks := vidpfGenOfSeeds prg convert nh (fun _ => false) (fun _ => true)
      (fun _ => false) (fun _ => (1 : ℤ))
    let qOn : VIDPFQuery 1 := ⟨0, fun _ => false⟩
    let qOff : VIDPFQuery 1 := ⟨0, fun _ => true⟩
    let qs : List (VIDPFQuery 1) := [qOn, qOff]
    let subHonest := vidpfWordSubmissionOfTyped (fun _ => []) ks.1 ks.2 qs
    let k₀ := vidpfKeyOfWord 1 2 (fun _ => (0 : ℤ)) subHonest.seed₀ subHonest.levels
    let k₁ := vidpfKeyOfWord 1 2 (fun _ => (0 : ℤ)) subHonest.seed₁ subHonest.levels
    let sub2Hot : VIDPFWordSubmission :=
      { seed₀ := [false]
        seed₁ := [true]
        levels := [{ seedCW := [false], ctrlL := true, ctrlR := true,
                     outCW := [], proofCW := [false, true] }]
        queries := [⟨1, [false]⟩, ⟨1, [true]⟩] }
    (vidpfWordSubmissionWellFormed 1 2 subHonest = true ∧
      vidpfVerify prg nh ph ks.1 ks.2 qs = true ∧
      vidpfWordSameCtrlPadInconsistent gen hNode hProof 2 [] [] 1 subHonest = false ∧
      vidpfVerify prg nh ph k₀ k₁ qs = true ∧
      vidpfEvalLevel prg convert false k₀ qOff.path qOff.level +
        vidpfEvalLevel prg convert true k₁ qOff.path qOff.level = 0) ∧
    (vidpfWordSubmissionWellFormed 1 2 sub2Hot = true ∧
      vidpfWordTreeTag gen hNode hProof [] [] 1 false sub2Hot.seed₀ sub2Hot.levels
        sub2Hot.queries =
        vidpfWordTreeTag gen hNode hProof [] [] 1 true sub2Hot.seed₁ sub2Hot.levels
          sub2Hot.queries ∧
      (vidpfWordEvalNode gen 1 false sub2Hot.seed₀ sub2Hot.levels ⟨1, [false]⟩).ctrl ≠
        (vidpfWordEvalNode gen 1 true sub2Hot.seed₁ sub2Hot.levels ⟨1, [false]⟩).ctrl ∧
      (vidpfWordEvalNode gen 1 false sub2Hot.seed₀ sub2Hot.levels ⟨1, [true]⟩).ctrl ≠
        (vidpfWordEvalNode gen 1 true sub2Hot.seed₁ sub2Hot.levels ⟨1, [true]⟩).ctrl ∧
      vidpfWordSameCtrlPadInconsistent gen hNode hProof 2 [] [] 1 sub2Hot = false) := by
  intro gen x00 x10 x01 hNode hProof prg convert nh ph ks qOn qOff qs subHonest k₀ k₁ sub2Hot
  have hgenLen : ∀ s : List Bool, s.length = 1 → 4 * 1 + 2 ≤ (gen s).length := fun _ _ => le_rfl
  have hNodeLen : ∀ m, (hNode [] m).length = 2 := fun m => by
    dsimp only [hNode]; split_ifs <;> rfl
  have hwf : vidpfWordSubmissionWellFormed 1 2 subHonest = true :=
    vidpfWordSubmissionWellFormed_ofTyped (fun _ => []) ks.1 ks.2 qs
  have htagBeq :
      (vidpfWordTreeTag gen hNode hProof [] [] 1 false subHonest.seed₀ subHonest.levels
          subHonest.queries ==
        vidpfWordTreeTag gen hNode hProof [] [] 1 true subHonest.seed₁ subHonest.levels
          subHonest.queries) = true := by
    decide
  have hver : vidpfVerify prg nh ph ks.1 ks.2 qs = true :=
    (vidpfVerify_ofTyped_eq_word gen hNode hProof [] [] hgenLen hNodeLen (fun _ => []) ks.1 ks.2
      rfl qs).trans htagBeq
  have hcons : vidpfWordSameCtrlPadInconsistent gen hNode hProof 2 [] [] 1 subHonest = false := by
    decide
  have hbridge := vidpfWordSameCtrlPadInconsistent_false_typed (Out := ℤ) (fun _ => 0) gen hNode
    hProof [] [] hgenLen hNodeLen subHonest hwf (beq_iff_eq.mp htagBeq) hcons
  have hverDec : vidpfVerify prg nh ph k₀ k₁ qs = true := hbridge.1 qs fun qt hqt => by
    rcases List.mem_cons.mp hqt with rfl | hqt'
    · exact ⟨⟨1, [false]⟩, by decide, le_rfl, le_rfl, by ext i <;> [rfl; (fin_cases i; rfl)]⟩
    · rcases List.mem_singleton.mp hqt' with rfl
      exact ⟨⟨1, [true]⟩, by decide, le_rfl, le_rfl, by ext i <;> [rfl; (fin_cases i; rfl)]⟩
  have hqOffEq : vidpfQueryOfWord subHonest.levels.length ⟨1, [true]⟩ le_rfl le_rfl = qOff := by
    ext i
    · rfl
    · fin_cases i; rfl
  have hctrl : (vidpfEvalNode prg false k₀ qOff.path qOff.level).ctrl =
      (vidpfEvalNode prg true k₁ qOff.path qOff.level).ctrl := by
    decide
  have hpad := ((hbridge.2 ⟨1, [true]⟩ (by decide) le_rfl le_rfl).2 (hqOffEq.symm ▸ hctrl)).1
  have hoffZero := vidpf_offPath_zero_of_consistent prg convert k₀ k₁ rfl qOff.path qOff.level
    hctrl (hqOffEq ▸ hpad)
  exact ⟨⟨hwf, hver, hcons, hverDec, hoffZero⟩, by decide⟩

-- Positive attack and contrasting secure-experiment boundary witness for `missingAadSplicingAdv`:
-- using a concrete AAD-checking AEAD and prefix-overlapping `(s₀ = [false, true], s₁ = [false])`,
-- `missingAadSplicingAdv` achieves advantage `1` on `uncheckedNoAadReportConfExperiment` and
-- advantage `0` on the AAD-bound `dapReportConfExperiment`.
private example (labelBits : List Bool) (targetRole : Role) :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([], []), encaps := fun _ => pure ([], []), decaps := fun _ _ => some [] }
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun _ pt aad _ => encProd encBits encBits (aad, pt)
        decrypt := fun _ ct aad _ =>
          let p := (Decoder.pair Decoder.bits Decoder.bits).decode ct
          if p.1 == aad && ct == encProd encBits encBits p then some p.2 else none }
    let A := missingAadSplicingAdv [false, true] [false]
    Experiment.advantage
      (uncheckedNoAadReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A false)
      (uncheckedNoAadReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A true) = 1 ∧
    Experiment.advantage
      (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A false)
      (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A true) = 0 := by
  intro E aead A
  have hCorr : E.Correct := fun _ _ encOut henc => by
    simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at henc
    subst henc
    rfl
  have hAead : aead.Correct := fun _ pt aad _ => by
    simp only [aead, Decoder.decode_enc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hAdv1 := uncheckedDAP_missingAAD_splicing_attack E hCorr
    (fun _ _ => ([], [])) aead hAead labelBits targetRole (fun _ _ => true)
    (s₀ := [false, true]) (s₁ := [false]) rfl (by decide)
  have hAadNe : dapWordAAD [] [true] [] ≠ dapWordAAD [] [false] [] := fun h => by
    have hm := (dapWordAAD_injective h).2.1
    cases hm
  have hQNe : ∀ ct : List Bool,
      (⟨[], [], [true], [], ct⟩ : DAPReportQuery) ≠ ⟨[], [], [false], [], ct⟩ := fun _ h => by
    have hm := congrArg DAPReportQuery.metaBits h
    cases hm
  have hSec : ∀ b : Bool,
      ProbComp.eval (dapReportConfExperiment E (fun _ _ => ([], [])) aead labelBits targetRole
        (fun _ _ => true) A b) = PMF.pure false := fun b => by
    simp only [dapReportConfExperiment, A, missingAadSplicingAdv, E, ↓reduceIte, pmf_norm,
      runWith_norm, decDAPReportQuery.decode_enc, beq_false_of_ne (hQNe _), Bool.false_eq_true,
      dapReportOpenFn, Option.bind_some, aead, Decoder.decode_enc,
      beq_false_of_ne hAadNe.symm, Bool.false_and, encSilentOption_none, List.take_nil]
    rfl
  exact ⟨hAdv1, by simp only [Experiment.advantage, hSec false, hSec true, Game.advantage_self]⟩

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
