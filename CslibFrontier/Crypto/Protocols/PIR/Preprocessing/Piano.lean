/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Piano client-preprocessing single-server PIR scheme

This module formalizes the Figure 1 `HintTable` client, single-pass chunk streaming, deterministic
availability-conditioned correctness, and ideal-random-set `Preprocessing.Scheme` packaging
(`pianoIdealScheme`) of the Piano client-preprocessing single-server PIR scheme of
[Zhou, Park, Zheng and Shi][ZhouParkZhengShi2024] (Sections 2–3, Figure 1, Appendix A, and
Appendix C). Neither the probabilistic failure-rate bound of Theorem 3.3 nor the computational PRF
privacy reduction of Theorems 3.2 and C.1 is formalized here (#6041).

A database `db : Chunk × Offset → Bool` of size `n` is partitioned into `|Chunk| = √n` chunks of
`|Offset| = √n` elements each. A *chunked set* `S : Chunk → Offset` selects one offset in each
chunk.

* **Offline streaming phase** (`HintTable`, `streamChunk`, `streamPreprocess`): the client samples
  a primary table of `M₁` random chunked sets `primarySets : Fin M₁ → Chunk → Offset` together with
  `M₂` replacement offsets `replOffsets : Chunk → Fin M₂ → Offset` and `M₂` backup sets
  `backupSets : Chunk → Fin M₂ → Chunk → Offset` per chunk. Streaming the database one chunk
  `j : Chunk` at a time via `streamChunk j (fun δ => db (j, δ))`, the client accumulates the full
  parity `setParity db (primarySets i)` of each primary set, the database bit
  `db (j, replOffsets j k)` at each replacement offset, and the punctured parity
  `backupParity db j (backupSets j k)` (excluding chunk `j`) of each backup set.
* **Online query and reconstruction** (`findHint`, `replaceInChunk`, `reconstructBit`,
  `HintTable.onlineStep`, `pianoIdealScheme`): to query `x = (j*, δ*) : Chunk × Offset` while
  `used j* < M₂`, the client consumes entry `k = used j*`, finds the first primary hint
  `i : Fin M₁` such that `primarySets i j* = δ*`, replaces its `j*`-th coordinate with the stored
  replacement offset `r = replOffsets j* k` (`S' = replaceInChunk (primarySets i) j* r`), and sends
  `S'` (or its compacted punctured form `compactedOffsets S' j*` of `√n - 1` offsets) to the server.
  The server returns `q = setParity db S'`, and the client reconstructs
  `β = q + primaryParities i + db (j*, r) = db x`.
* **Online hint refresh** (`refreshParity`, `pianoStepSets`, `HintTable.onlineStep`,
  `pianoIdealScheme`): to restore the primary hint table after consuming entry `i`, the client
  promotes the backup entry `(B, p_bak)` at index `k` for chunk `j*` by setting the new primary set
  at `i` to `replaceInChunk B j* δ*` (forcing it to contain `x`) and the new parity to
  `p_bak + β = setParity db (replaceInChunk B j* δ*)`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.replaceInChunk`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.setParity`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.backupParity`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.reconstructBit`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.refreshParity`: chunked sets and parity
  operations.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.findHint`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.pianoStepSets`: primary hint matching and the
  joint set-refresh / server-query transformation.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.compactedOffsets`: punctured query representation
  dropping the queried chunk `j*` (`√n - 1` offsets).
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.HintTable`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.initHintTable`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.streamChunk`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.streamPreprocess`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.HintTable.onlineStep`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.HintTable.runOnlineSteps`: Figure 1 state,
  single-pass chunk streaming, and deterministic online execution.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.PianoQueryRecord`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.pianoIdealScheme`: the Figure 1 `HintTable`
  client packaged as a `Preprocessing.Scheme` in the ideal-random-set model (truly random sets
  instead of PRF-generated sets, with an online uniform dummy query once a chunk's `M₂` backups are
  exhausted; #6041).

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.reconstructBit_setParity_eq`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.refreshParity_eq_setParity`: algebraic
  correctness of online reconstruction and hint refresh.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.pianoStepSets_involutive`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.uniformOfFintype_bind_bind_pianoStepSets`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_pianoStepSets_uniform`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_pianoRefreshedTable_uniform`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_pianoServerQuery_uniform`: ideal-random-set
  involution and single-step uniformity helpers (steps after Lemma C.2; not Theorem 3.2 or
  computational PRF privacy, #6041).
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_compactedQuery_uniform`: single-query
  uniformity helper for `compactedOffsets` in the ideal-random-set model (Appendix A observation;
  not privacy of the Appendix A scheme, #6041).
* `foldr_streamChunk_univ`, `HintTable.valid_streamPreprocess`,
  `HintTable.valid_of_mem_support_preprocess`, `HintTable.onlineStep_correct_of_canAnswer`,
  `HintTable.runOnlineSteps_correct_of_canAnswerSeq`, `HintTable.eval_step_pianoIdealScheme`,
  `HintTable.eval_runQueriesFrom_pianoIdealScheme`,
  `HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq`:
  offline single-pass chunk streaming and availability-conditioned deterministic correctness for
  `HintTable` and `pianoIdealScheme` under `CanAnswer` / `CanAnswerSeq` (deterministic steps after
  Theorem 3.3; the probabilistic failure-rate bound over `M₁, M₂` is not proved, #6041).
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.HintTable.onlineStep_sets_eq_pianoStepSets`:
  identifies `HintTable.onlineStep`'s server query and refreshed primary table with `pianoStepSets`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.isPerfectlyPrivateWith_pianoIdealScheme`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.isPerfectlyPrivate_pianoIdealScheme`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.privacyAdvantage_pianoIdealScheme_eq_zero`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_queryTranscript_pianoIdealScheme`:
  ideal-random-set multi-query adaptive perfect privacy (Definition 3.1) and non-adaptive transcript
  uniformity for `pianoIdealScheme` (the truly-random-set step after Theorems 3.2 and C.1 `Real*`;
  not computational privacy with PRF-generated sets, #6041).
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.onlineCommunication_fullQuery`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.onlineCommunication_compacted`: per-query online
  bit-count formulas (after Theorem 3.4 online communication).

## Modelling choices

* Replacement and backup entries in each chunk share one per-chunk counter `used : Chunk → ℕ`.
  In `HintTable.onlineStep` and `pianoIdealScheme`, `used x.1` advances on every query to chunk
  `x.1` while `used x.1 < M₂` (even on a primary-hint miss, where the pre-sampled entry's edited
  backup set is sent as a random fallback query), so `used` depends only on the queried chunks and
  never leaks whether `findHint` matched.
* When `used x.1 ≥ M₂` (chunk `x.1`'s `M₂` pre-sampled backup/replacement entries are exhausted),
  `pianoIdealScheme.query` draws a fresh uniform dummy query `ProbComp.uniform (Chunk → Offset)`
  without mutating `HintTable`, and `reconstruct` returns `false`. Privacy therefore holds over any
  number of queries `k`, while correctness is stated under `CanAnswerSeq`, which rules out misses
  and exhaustion.
* `pianoIdealScheme.preprocess` samples truly uniform primary, replacement, and backup sets rather
  than PRF-derived sets (#6041).

## What is not proved

* Pseudorandom sets and the computational PRF reduction of Theorems 3.2 and C.1 are open (#6041):
  privacy here is exact information-theoretic privacy for `pianoIdealScheme` in the ideal-random-set
  model.
* The probabilistic failure-rate bound of Theorem 3.3 (bounding `Pr[¬ CanAnswerSeq]` over random
  preprocessing for `M₁` and `M₂`) is open (#6041): correctness here is deterministic and
  conditioned on `CanAnswer` / `CanAnswerSeq`.
* The restriction to distinct random queries, the pipelining that removes the query bound, the
  Appendix A server algorithm (Figure 3), and the storage and server-time bounds of Theorem 3.4 are
  not formalized (#6041).

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], Sections 2–3, Figure 1, Appendix A, and Appendix C
  (source locators follow the full ePrint version, where the author order is Zhou, Park, Shi, Zheng)
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

open Probability
open scoped ENNReal NNReal

variable {M₁ M₂ : ℕ} {Chunk Offset : Type}

/-! ### Chunked sets and parity identities -/

/-- Replaces the offset selected by `S : Chunk → Offset` in chunk `j` with `δ`, denoted
`S⟨j → δ⟩` in [Zhou, Park, Zheng and Shi, Figure 1][ZhouParkZhengShi2024]. -/
@[expose] def replaceInChunk [DecidableEq Chunk] (S : Chunk → Offset) (j : Chunk) (δ : Offset) :
    Chunk → Offset :=
  Function.update S j δ

@[simp]
theorem replaceInChunk_self [DecidableEq Chunk] (S : Chunk → Offset) (j : Chunk) (δ : Offset) :
    replaceInChunk S j δ j = δ := by
  simp [replaceInChunk]

theorem replaceInChunk_of_ne [DecidableEq Chunk] (S : Chunk → Offset) {j j' : Chunk} (δ : Offset)
    (h : j' ≠ j) : replaceInChunk S j δ j' = S j' := by
  simp [replaceInChunk, h]

@[simp]
theorem replaceInChunk_idem [DecidableEq Chunk] (S : Chunk → Offset) (j : Chunk)
    (δ₁ δ₂ : Offset) :
    replaceInChunk (replaceInChunk S j δ₁) j δ₂ = replaceInChunk S j δ₂ := by
  simp [replaceInChunk]

@[simp]
theorem replaceInChunk_eq_self [DecidableEq Chunk] (S : Chunk → Offset) (j : Chunk) :
    replaceInChunk S j (S j) = S := by
  simp [replaceInChunk]

/-- The full parity `⊕_{j ∈ Chunk} db (j, S j)` of a chunked set `S : Chunk → Offset` against
database `db : Chunk × Offset → Bool`, using the `BooleanRing Bool` addition (XOR). -/
@[expose] def setParity [Fintype Chunk] (db : Chunk × Offset → Bool) (S : Chunk → Offset) : Bool :=
  ∑ j : Chunk, db (j, S j)

/-- The punctured backup parity `⊕_{j ∈ Chunk \ {jStar}} db (j, B j)` of a backup set
`B : Chunk → Offset` belonging to chunk `jStar`
[Zhou, Park, Zheng and Shi, Figure 1][ZhouParkZhengShi2024]. -/
@[expose] def backupParity [Fintype Chunk] [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (jStar : Chunk)
    (B : Chunk → Offset) : Bool :=
  ∑ j ∈ Finset.univ.erase jStar, db (j, B j)

/-- Decomposes the full parity `setParity db S` into the bit in chunk `jStar` plus the punctured
backup parity outside `jStar`. -/
theorem setParity_eq_add_backupParity [Fintype Chunk] [DecidableEq Chunk]
    (db : Chunk × Offset → Bool) (jStar : Chunk) (S : Chunk → Offset) :
    setParity db S = db (jStar, S jStar) + backupParity db jStar S := by
  rw [setParity, backupParity, ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]

/-- Replacing the offset in chunk `jStar` leaves the punctured backup parity for `jStar` unchanged.
-/
@[simp]
theorem backupParity_replaceInChunk_self [Fintype Chunk] [DecidableEq Chunk]
    (db : Chunk × Offset → Bool) (jStar : Chunk) (S : Chunk → Offset) (δ : Offset) :
    backupParity db jStar (replaceInChunk S jStar δ) = backupParity db jStar S :=
  Finset.sum_congr rfl fun j hj =>
    congrArg (fun d => db (j, d)) (replaceInChunk_of_ne _ _ (Finset.ne_of_mem_erase hj))

/-- The full parity of `replaceInChunk S jStar δ` equals `db (jStar, δ)` plus the punctured backup
parity of `S` outside `jStar`. -/
theorem setParity_replaceInChunk [Fintype Chunk] [DecidableEq Chunk]
    (db : Chunk × Offset → Bool) (jStar : Chunk) (S : Chunk → Offset) (δ : Offset) :
    setParity db (replaceInChunk S jStar δ) = db (jStar, δ) + backupParity db jStar S := by
  rw [setParity_eq_add_backupParity db jStar (replaceInChunk S jStar δ),
    replaceInChunk_self, backupParity_replaceInChunk_self]

/-- Client online answer reconstruction `β = q ⊕ p ⊕ v`
([Zhou, Park, Zheng and Shi, Figure 1, Step 1(e)][ZhouParkZhengShi2024]). -/
@[expose] def reconstructBit (q p v : Bool) : Bool :=
  q + p + v

/-- Client online parity refresh `p_new = p_bak ⊕ β`
([Zhou, Park, Zheng and Shi, Figure 1, Step 2][ZhouParkZhengShi2024]). -/
@[expose] def refreshParity (pBak β : Bool) : Bool :=
  pBak + β

private theorem bool_xor_cancel (a b c : Bool) : a + b + (c + b) + a = c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Online reconstruction identity**: if primary set `S` contains `x` (`S x.1 = x.2`), then
combining the server answer `setParity db (replaceInChunk S x.1 r)`, the stored primary parity
`setParity db S`, and the replacement bit `db (x.1, r)` recovers `db x`. -/
theorem reconstructBit_setParity_eq [Fintype Chunk] [DecidableEq Chunk]
    (db : Chunk × Offset → Bool) (S : Chunk → Offset) (x : Chunk × Offset) (r : Offset)
    (hS : S x.1 = x.2) :
    reconstructBit (setParity db (replaceInChunk S x.1 r)) (setParity db S) (db (x.1, r)) =
      db x := by
  rw [reconstructBit, setParity_replaceInChunk, setParity_eq_add_backupParity db x.1 S, hS,
    Prod.mk.eta, bool_xor_cancel]

/-- **Online refresh parity identity**: XORing the punctured backup parity `backupParity db x.1 B`
with `db x` yields the exact full parity `setParity db (replaceInChunk B x.1 x.2)` of the promoted
primary set `replaceInChunk B x.1 x.2`. -/
theorem refreshParity_eq_setParity [Fintype Chunk] [DecidableEq Chunk]
    (db : Chunk × Offset → Bool) (B : Chunk → Offset) (x : Chunk × Offset) :
    refreshParity (backupParity db x.1 B) (db x) = setParity db (replaceInChunk B x.1 x.2) := by
  rw [refreshParity, setParity_replaceInChunk, Prod.mk.eta, add_comm]

/-! ### Primary hint lookup and the set-refresh involution -/

/-- Finds the first primary table index `i : Fin M₁` whose set `T i` contains `x` (`T i x.1 = x.2`),
or returns `none` if no primary hint contains `x`. -/
@[expose] def findHint [DecidableEq Offset] (T : Fin M₁ → Chunk → Offset) (x : Chunk × Offset) :
    Option (Fin M₁) :=
  (List.finRange M₁).find? (fun i => decide (T i x.1 = x.2))

theorem findHint_eq_some [DecidableEq Offset] {T : Fin M₁ → Chunk → Offset}
    {x : Chunk × Offset} {i : Fin M₁} (h : findHint T x = some i) : T i x.1 = x.2 := by
  simpa [findHint] using List.find?_some h

theorem findHint_eq_none_iff [DecidableEq Offset] (T : Fin M₁ → Chunk → Offset)
    (x : Chunk × Offset) :
    findHint T x = none ↔ ∀ i : Fin M₁, T i x.1 ≠ x.2 := by
  simp [findHint, List.find?_eq_none]

theorem findHint_isSome_iff [DecidableEq Offset] (T : Fin M₁ → Chunk → Offset)
    (x : Chunk × Offset) :
    (findHint T x).isSome ↔ ∃ i : Fin M₁, T i x.1 = x.2 := by
  simp [findHint, List.find?_isSome]

/-- Updating the matched primary slot `i` to another set `S'` that still contains `x` preserves
`findHint T x = some i`. -/
theorem findHint_update_self [DecidableEq Offset] (T : Fin M₁ → Chunk → Offset)
    (x : Chunk × Offset) (i : Fin M₁) (S' : Chunk → Offset) (hfind : findHint T x = some i)
    (hS' : S' x.1 = x.2) :
    findHint (Function.update T i S') x = some i := by
  have hpred : (fun k : Fin M₁ => decide (Function.update T i S' k x.1 = x.2)) =
      (fun k : Fin M₁ => decide (T k x.1 = x.2)) :=
    funext fun k => by by_cases hk : k = i <;> simp [hk, findHint_eq_some hfind, hS']
  simpa [findHint, hpred] using hfind

/-- The joint transformation of the primary set table `T : Fin M₁ → Chunk → Offset` and the active
backup/replacement set `B : Chunk → Offset` during an online query for `x : Chunk × Offset`
([Zhou, Park, Zheng and Shi, Figure 1 & Lemma C.2][ZhouParkZhengShi2024]):

* If `findHint T x = some i`, primary slot `i` is refreshed to `replaceInChunk B x.1 x.2` and the
  server receives `replaceInChunk (T i) x.1 (B x.1)`.
* If `findHint T x = none`, the primary table is unchanged (`T`) and the server receives the random
  fallback set `B`. -/
@[expose] def pianoStepSets [DecidableEq Chunk] [DecidableEq Offset] (x : Chunk × Offset)
    (tb : (Fin M₁ → Chunk → Offset) × (Chunk → Offset)) :
    (Fin M₁ → Chunk → Offset) × (Chunk → Offset) :=
  match findHint tb.1 x with
  | some i =>
    (Function.update tb.1 i (replaceInChunk tb.2 x.1 x.2),
     replaceInChunk (tb.1 i) x.1 (tb.2 x.1))
  | none => (tb.1, tb.2)

/-- Algebraic involution step after [Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024]
(not Theorem 3.2 or computational PRF privacy, #6041): `pianoStepSets x` is an involution on
`(Fin M₁ → Chunk → Offset) × (Chunk → Offset)`. -/
theorem pianoStepSets_involutive [DecidableEq Chunk] [DecidableEq Offset] (x : Chunk × Offset) :
    Function.Involutive (pianoStepSets (M₁ := M₁) (Chunk := Chunk) (Offset := Offset) x) := by
  rintro ⟨T, B⟩
  dsimp only [pianoStepSets]
  cases h : findHint T x with
  | none =>
    simp [h]
  | some i =>
    simp only [findHint_update_self T x i _ h (replaceInChunk_self B x.1 x.2)]
    ext1
    · rw [replaceInChunk_idem, ← findHint_eq_some h, replaceInChunk_eq_self, Function.update_idem,
        Function.update_eq_self]
    · simp only [Function.update_self, replaceInChunk_self, replaceInChunk_idem,
        replaceInChunk_eq_self]

/-- `pianoStepSets x` packaged as a permutation (`Equiv.Perm`) of
`(Fin M₁ → Chunk → Offset) × (Chunk → Offset)`. -/
@[expose] def pianoStepSetsEquiv [DecidableEq Chunk] [DecidableEq Offset] (x : Chunk × Offset) :
    Equiv.Perm ((Fin M₁ → Chunk → Offset) × (Chunk → Offset)) :=
  (pianoStepSets_involutive x).toPerm

@[simp]
theorem pianoStepSetsEquiv_apply [DecidableEq Chunk] [DecidableEq Offset] (x : Chunk × Offset)
    (tb : (Fin M₁ → Chunk → Offset) × (Chunk → Offset)) :
    pianoStepSetsEquiv x tb = pianoStepSets x tb :=
  rfl

section IdealUniform

variable [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]

/-- Ideal-random-set resampling invariance step after
[Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024] (not Theorem 3.2 or computational PRF
privacy, #6041): when the primary table `T` and backup set `B` are drawn independently and
uniformly, `pianoStepSets x (T, B)` has the same law as two independent uniform draws `(T', Q)`. -/
theorem uniformOfFintype_bind_bind_pianoStepSets {ε : Type*} (x : Chunk × Offset)
    (f : (Fin M₁ → Chunk → Offset) × (Chunk → Offset) → PMF ε) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Offset)).bind fun B =>
        f (pianoStepSets x (T, B))) =
      (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' =>
        (PMF.uniformOfFintype (Chunk → Offset)).bind fun Q => f (T', Q) := by
  relabel_uniform (pianoStepSetsEquiv x)

/-- Ideal-random-set single-step joint uniformity helper after
[Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024] (not Theorem 3.2 or computational PRF
privacy, #6041): for uniform independent `T` and `B`, `pianoStepSets x (T, B)` is uniformly
distributed on `(Fin M₁ → Chunk → Offset) × (Chunk → Offset)`, independent of `x`. -/
theorem eval_pianoStepSets_uniform (x : Chunk × Offset) :
    ProbComp.eval (do
      let T ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
      let B ← ProbComp.uniform (Chunk → Offset)
      pure (pianoStepSets x (T, B))) =
      PMF.uniformOfFintype ((Fin M₁ → Chunk → Offset) × (Chunk → Offset)) := by
  simp only [pmf_norm, ProbComp.eval_uniform]
  rw [uniformOfFintype_bind_bind_pianoStepSets x PMF.pure, ← PMF.uniformOfFintype_prod]; rfl

/-- Ideal-random-set single-step primary-table uniformity helper after
[Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024] (not Theorem 3.2 or computational PRF
privacy, #6041): starting from uniform independent `T` and `B`, `(pianoStepSets x (T, B)).1` is
uniformly distributed on `Fin M₁ → Chunk → Offset`. -/
theorem eval_pianoRefreshedTable_uniform (x : Chunk × Offset) :
    ProbComp.eval (do
      let T ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
      let B ← ProbComp.uniform (Chunk → Offset)
      pure (pianoStepSets x (T, B)).1) =
      PMF.uniformOfFintype (Fin M₁ → Chunk → Offset) := by
  simp only [pmf_norm, ProbComp.eval_uniform]
  simp [uniformOfFintype_bind_bind_pianoStepSets x (fun p => PMF.pure p.1), PMF.bind_const]

/-- Ideal-random-set single-step server-query uniformity helper after
[Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024] (not Theorem 3.2 or computational PRF
privacy, #6041): starting from uniform independent `T` and `B`, `(pianoStepSets x (T, B)).2` is
uniformly distributed on `Chunk → Offset`, independent of `x`. -/
theorem eval_pianoServerQuery_uniform (x : Chunk × Offset) :
    ProbComp.eval (do
      let T ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
      let B ← ProbComp.uniform (Chunk → Offset)
      pure (pianoStepSets x (T, B)).2) =
      PMF.uniformOfFintype (Chunk → Offset) := by
  simp only [pmf_norm, ProbComp.eval_uniform]
  simp [uniformOfFintype_bind_bind_pianoStepSets x (fun p => PMF.pure p.2), PMF.bind_const]

omit [DecidableEq Offset] in
/-- Overwriting chunk `j` of a uniform set `B : Chunk → Offset` with an independent uniform offset
`r : Offset` produces a uniform set on `Chunk → Offset` (connecting Figure 1's separate replacement
offset `r` to `pianoStepSets`). -/
theorem eval_replaceInChunk_uniform (j : Chunk) :
    ProbComp.eval (do
      let B ← ProbComp.uniform (Chunk → Offset)
      let r ← ProbComp.uniform Offset
      pure (replaceInChunk B j r)) =
      PMF.uniformOfFintype (Chunk → Offset) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, replaceInChunk]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => j) (fun _ _ => rfl) PMF.pure |>.trans (PMF.bind_pure _)

end IdealUniform

/-! ### Compacted punctured queries (`√n - 1` offsets) -/

/-- For a database partitioned into `m + 1` chunks (`Chunk = Fin (m + 1)`), `compactedOffsets` drops
the queried chunk `jStar` from `S : Fin (m + 1) → Offset` via `Fin.succAbove`, leaving the
`m = √n - 1` offsets in chunks `j ≠ jStar`
([Zhou, Park, Zheng and Shi, Appendix A][ZhouParkZhengShi2024]). -/
@[expose] def compactedOffsets {m : ℕ} (S : Fin (m + 1) → Offset) (jStar : Fin (m + 1)) :
    Fin m → Offset :=
  fun k => S (jStar.succAbove k)

/-- Removing chunk `jStar` erases any replacement offset inserted at `jStar`. -/
@[simp]
theorem compactedOffsets_replaceInChunk_self {m : ℕ} (S : Fin (m + 1) → Offset)
    (jStar : Fin (m + 1)) (δ : Offset) :
    compactedOffsets (replaceInChunk S jStar δ) jStar = compactedOffsets S jStar :=
  funext fun k => replaceInChunk_of_ne S δ (Fin.succAbove_ne jStar k)

/-- Whenever `findHint T x = some i`, the compacted punctured server query is the matched hint set
`T i` with the queried chunk's element removed. -/
theorem compactedOffsets_pianoServerQuery_eq {m : ℕ} [DecidableEq Offset]
    (T : Fin M₁ → Fin (m + 1) → Offset) (B : Fin (m + 1) → Offset) (x : Fin (m + 1) × Offset)
    {i : Fin M₁} (h : findHint T x = some i) :
    compactedOffsets (pianoStepSets x (T, B)).2 x.1 = compactedOffsets (T i) x.1 := by
  simp [pianoStepSets, h]

/-- Puncturing a uniform set `S : Fin (m + 1) → Offset` at chunk `jStar` yields a uniform vector
of `m` offsets `Fin m → Offset`. -/
theorem uniformOfFintype_map_compactedOffsets {m : ℕ} [Fintype Offset] [Nonempty Offset]
    (jStar : Fin (m + 1)) :
    (PMF.uniformOfFintype (Fin (m + 1) → Offset)).map (fun S => compactedOffsets S jStar) =
      PMF.uniformOfFintype (Fin m → Offset) := by
  conv_rhs =>
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
      (α := Fin m → Offset) (β := Offset)]
  relabel_uniform
    ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => Offset) jStar).symm.trans
      (Equiv.prodComm Offset (Fin m → Offset)))

/-- Ideal-random-set single-step helper after the compacted-query observation in
[Zhou, Park, Zheng and Shi, Appendix A][ZhouParkZhengShi2024] (not privacy of the Appendix A
scheme, whose client and server algorithms are not formalized, #6041): for any queried index `x`,
puncturing `(pianoStepSets x (T, B)).2` at `x.1` under uniform independent `T` and `B` leaves
`m = √n - 1` offsets uniformly distributed on `Fin m → Offset`, independent of `x`. -/
theorem eval_compactedQuery_uniform {m : ℕ} [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (x : Fin (m + 1) × Offset) :
    ProbComp.eval (do
      let T ← ProbComp.uniform (Fin M₁ → Fin (m + 1) → Offset)
      let B ← ProbComp.uniform (Fin (m + 1) → Offset)
      pure (compactedOffsets (pianoStepSets x (T, B)).2 x.1)) =
      PMF.uniformOfFintype (Fin m → Offset) := by
  rw [← uniformOfFintype_map_compactedOffsets x.1,
    ← eval_pianoServerQuery_uniform (M₁ := M₁) x]
  simp only [pmf_norm]

/-! ### Figure 1 `HintTable`, single-pass chunk streaming, and deterministic correctness -/

/-- The client's local hint table in [Zhou, Park, Zheng and Shi, Figure 1][ZhouParkZhengShi2024],
consisting of:

* `M₁` primary hints `(primarySets i, primaryParities i)`,
* `M₂` replacement entries `(replOffsets j k, replValues j k)` per chunk `j`,
* `M₂` backup entries `(backupSets j k, backupParities j k)` per chunk `j`, and
* the number `used j` of backup/replacement entries consumed so far in each chunk `j`. -/
@[ext]
structure HintTable (M₁ M₂ : ℕ) (Chunk Offset : Type) where
  /-- The `M₁` chunked sets in the primary hint table. -/
  primarySets : Fin M₁ → Chunk → Offset
  /-- The parity bit stored for each primary hint set. -/
  primaryParities : Fin M₁ → Bool
  /-- The `M₂` replacement offsets pre-sampled in each chunk. -/
  replOffsets : Chunk → Fin M₂ → Offset
  /-- The database bit stored for each replacement offset. -/
  replValues : Chunk → Fin M₂ → Bool
  /-- The `M₂` backup sets pre-sampled for each chunk. -/
  backupSets : Chunk → Fin M₂ → Chunk → Offset
  /-- The punctured parity bit stored for each backup set. -/
  backupParities : Chunk → Fin M₂ → Bool
  /-- Per-chunk count of consumed replacement/backup entries. -/
  used : Chunk → ℕ

/-- Initializes a `HintTable` prior to streaming the database, with all parities and replacement
values set to `false` (`0`) and all consumption counters set to `0`
([Zhou, Park, Zheng and Shi, Figure 1, offline preprocessing][ZhouParkZhengShi2024]). -/
@[expose] def initHintTable (primarySets : Fin M₁ → Chunk → Offset)
    (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) : HintTable M₁ M₂ Chunk Offset where
  primarySets := primarySets
  primaryParities := fun _ => false
  replOffsets := replOffsets
  replValues := fun _ _ => false
  backupSets := backupSets
  backupParities := fun _ _ => false
  used := fun _ => 0

/-- Processes a single streamed chunk `j : Chunk` using only the chunk slice
`chunkDB : Offset → Bool` (`fun δ => db (j, δ)`), updating primary parities, chunk `j`'s
replacement values, and the backup parities for all other chunks `j' ≠ j`
([Zhou, Park, Zheng and Shi, Figure 1, offline preprocessing][ZhouParkZhengShi2024]). -/
@[expose] def streamChunk [DecidableEq Chunk] (j : Chunk) (chunkDB : Offset → Bool)
    (t : HintTable M₁ M₂ Chunk Offset) : HintTable M₁ M₂ Chunk Offset where
  primarySets := t.primarySets
  primaryParities := fun i => chunkDB (t.primarySets i j) + t.primaryParities i
  replOffsets := t.replOffsets
  replValues := Function.update t.replValues j (fun k => chunkDB (t.replOffsets j k))
  backupSets := t.backupSets
  backupParities := fun j' k =>
    if j' = j then t.backupParities j' k
    else chunkDB (t.backupSets j' k j) + t.backupParities j' k
  used := t.used

/-- The `HintTable` obtained after streaming the subset of chunks `s : Finset Chunk` of `db`. -/
@[expose] def streamUpTo [DecidableEq Chunk] (db : Chunk × Offset → Bool) (s : Finset Chunk)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) : HintTable M₁ M₂ Chunk Offset where
  primarySets := primarySets
  primaryParities := fun i => ∑ j ∈ s, db (j, primarySets i j)
  replOffsets := replOffsets
  replValues := fun j k => if j ∈ s then db (j, replOffsets j k) else false
  backupSets := backupSets
  backupParities := fun j' k => ∑ j ∈ s.erase j', db (j, backupSets j' k j)
  used := fun _ => 0

/-- Offline preprocessing result after streaming all chunks `Finset.univ` of `db`. -/
@[expose] def streamPreprocess [Fintype Chunk] [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) : HintTable M₁ M₂ Chunk Offset :=
  streamUpTo db Finset.univ primarySets replOffsets backupSets

@[simp]
theorem streamUpTo_empty [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) :
    streamUpTo db ∅ primarySets replOffsets backupSets =
      initHintTable primarySets replOffsets backupSets := by
  ext <;> simp only [streamUpTo, initHintTable, Finset.sum_empty, Finset.notMem_empty, ↓reduceIte,
    Finset.erase_empty] <;> rfl

/-- Streaming a fresh chunk `j ∉ s` via `streamChunk` transitions `streamUpTo db s` to
`streamUpTo db (insert j s)`. -/
theorem streamChunk_streamUpTo [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    {s : Finset Chunk} {j : Chunk} (hj : j ∉ s) (primarySets : Fin M₁ → Chunk → Offset)
    (replOffsets : Chunk → Fin M₂ → Offset) (backupSets : Chunk → Fin M₂ → Chunk → Offset) :
    streamChunk j (fun δ => db (j, δ)) (streamUpTo db s primarySets replOffsets backupSets) =
      streamUpTo db (insert j s) primarySets replOffsets backupSets := by
  ext i j' k
  · rfl
  · simp [streamChunk, streamUpTo, Finset.sum_insert hj]
  · rfl
  · by_cases hjeq : i = j <;> simp [streamChunk, streamUpTo, hjeq]
  · rfl
  · by_cases hjeq : i = j
    · simp [hjeq, streamChunk, streamUpTo, Finset.erase_insert hj, Finset.erase_eq_of_notMem hj]
    · simp [streamChunk, streamUpTo, hjeq, Finset.erase_insert_of_ne (Ne.symm hjeq),
        Finset.sum_insert (mt Finset.mem_of_mem_erase hj)]
  · rfl

/-- Folding `streamChunk` over any duplicate-free list of chunks `js` starting from
`initHintTable` produces `streamUpTo db js.toFinset`. -/
theorem foldr_streamChunk_eq_streamUpTo [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) {js : List Chunk} (hnd : js.Nodup) :
    js.foldr (fun j t => streamChunk j (fun δ => db (j, δ)) t)
      (initHintTable primarySets replOffsets backupSets) =
      streamUpTo db js.toFinset primarySets replOffsets backupSets := by
  induction js with
  | nil =>
    simp only [List.foldr_nil, List.toFinset_nil, streamUpTo_empty]
  | cons j js ih =>
    obtain ⟨hj, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons, ih hnd, List.toFinset_cons,
      streamChunk_streamUpTo db (List.mem_toFinset.not.mpr hj)]

/-- **Offline single-pass streaming correctness**: folding `streamChunk` once over all chunks
`Finset.univ.toList` starting from `initHintTable` produces `streamPreprocess`. -/
theorem foldr_streamChunk_univ [Fintype Chunk] [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) :
    (Finset.univ : Finset Chunk).toList.foldr
      (fun j t => streamChunk j (fun δ => db (j, δ)) t)
      (initHintTable primarySets replOffsets backupSets) =
      streamPreprocess db primarySets replOffsets backupSets := by
  rw [foldr_streamChunk_eq_streamUpTo db primarySets replOffsets backupSets
    (Finset.nodup_toList _), Finset.toList_toFinset, streamPreprocess]

namespace HintTable

/-- Parity validity invariant for a `HintTable` against database `db`:

1. Every primary parity equals the full parity `setParity db (t.primarySets i)`.
2. Every replacement value equals `db (j, t.replOffsets j k)`.
3. Every backup parity equals the punctured parity `backupParity db j (t.backupSets j k)`. -/
structure Valid [Fintype Chunk] [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (t : HintTable M₁ M₂ Chunk Offset) : Prop where
  /-- Each primary parity is the full parity of its primary set. -/
  valid_primary : ∀ i : Fin M₁, t.primaryParities i = setParity db (t.primarySets i)
  /-- Each replacement value is the database bit at its replacement offset. -/
  valid_repl : ∀ (j : Chunk) (k : Fin M₂), t.replValues j k = db (j, t.replOffsets j k)
  /-- Each backup parity is the punctured parity of its backup set. -/
  valid_backup : ∀ (j : Chunk) (k : Fin M₂),
    t.backupParities j k = backupParity db j (t.backupSets j k)

/-- `streamPreprocess` produces a valid `HintTable`. -/
theorem valid_streamPreprocess [Fintype Chunk] [DecidableEq Chunk] (db : Chunk × Offset → Bool)
    (primarySets : Fin M₁ → Chunk → Offset) (replOffsets : Chunk → Fin M₂ → Offset)
    (backupSets : Chunk → Fin M₂ → Chunk → Offset) :
    Valid db (streamPreprocess db primarySets replOffsets backupSets) where
  valid_primary _ := rfl
  valid_repl j _ := by simp [streamPreprocess, streamUpTo]
  valid_backup _ _ := rfl

/-- Deterministic precondition of [Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024]
for answering query `x`: some primary hint contains `x`, and chunk `x.1` has an unconsumed
backup/replacement entry (`t.used x.1 < M₂`). -/
@[expose] def CanAnswer (t : HintTable M₁ M₂ Chunk Offset) (x : Chunk × Offset) : Prop :=
  (∃ i : Fin M₁, t.primarySets i x.1 = x.2) ∧ t.used x.1 < M₂

/-- Deterministic online query-answer-reconstruct-refresh step on `t : HintTable M₁ M₂ Chunk Offset`
([Zhou, Park, Zheng and Shi, Figure 1][ZhouParkZhengShi2024]), returning the refreshed `HintTable`
and the reconstructed database bit `β`. Whenever `t.used x.1 < M₂`, chunk `x.1`'s consumption
counter advances even on a primary-hint miss (`findHint = none`), matching `pianoIdealScheme` so
that `used` depends only on the queried chunks. -/
@[expose] def onlineStep [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset) (x : Chunk × Offset) :
    HintTable M₁ M₂ Chunk Offset × Bool :=
  if hk : t.used x.1 < M₂ then
    let k : Fin M₂ := ⟨t.used x.1, hk⟩
    let used' := Function.update t.used x.1 (t.used x.1 + 1)
    match findHint t.primarySets x with
    | some i =>
      let qSet := replaceInChunk (t.primarySets i) x.1 (t.replOffsets x.1 k)
      let q := setParity db qSet
      let β := reconstructBit q (t.primaryParities i) (t.replValues x.1 k)
      let newSet := replaceInChunk (t.backupSets x.1 k) x.1 x.2
      let newParity := refreshParity (t.backupParities x.1 k) β
      ({ t with
          primarySets := Function.update t.primarySets i newSet
          primaryParities := Function.update t.primaryParities i newParity
          used := used' }, β)
    | none =>
      ({ t with used := used' }, false)
  else
    (t, false)

/-- Deterministic single-query availability-conditioned correctness step after
[Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024]; this is **not** Theorem 3.3, whose
probabilistic failure-rate bound over `M₁` and `M₂` is open (#6041). If `t.Valid db` and
`t.CanAnswer x` (a primary hint contains `x` and chunk `x.1`'s backup group is not exhausted), then
`t.onlineStep db x` reconstructs `db x` and preserves `Valid db`. -/
theorem onlineStep_correct_of_canAnswer [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    {db : Chunk × Offset → Bool} {t : HintTable M₁ M₂ Chunk Offset} {x : Chunk × Offset}
    (hvalid : t.Valid db) (hcan : t.CanAnswer x) :
    (t.onlineStep db x).2 = db x ∧ (t.onlineStep db x).1.Valid db := by
  obtain ⟨hex, hk⟩ := hcan
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((findHint_isSome_iff t.primarySets x).mpr hex)
  simp only [onlineStep, hk, ↓reduceDIte, hi]
  have hβ : reconstructBit
      (setParity db (replaceInChunk (t.primarySets i) x.1 (t.replOffsets x.1 ⟨t.used x.1, hk⟩)))
      (t.primaryParities i) (t.replValues x.1 ⟨t.used x.1, hk⟩) = db x := by
    rw [hvalid.valid_primary i, hvalid.valid_repl x.1 ⟨t.used x.1, hk⟩,
      reconstructBit_setParity_eq db _ x _ (findHint_eq_some hi)]
  refine ⟨hβ, fun i' => ?_, hvalid.valid_repl, hvalid.valid_backup⟩
  by_cases hieq : i' = i
  · simp only [hieq, Function.update_self, hβ, hvalid.valid_backup, refreshParity_eq_setParity]
  · simp only [Function.update_of_ne hieq, hvalid.valid_primary i']

/-- Helper identifying `HintTable.onlineStep`'s primary-set refresh and server query with
`pianoStepSets` (after [Zhou, Park, Zheng and Shi, Figure 1 & Lemma C.2][ZhouParkZhengShi2024]):
when primary hint `i` is the first to contain `x` and chunk `x.1` still has an unconsumed entry
`k = t.used x.1`, letting `B` be `t.backupSets x.1 k` with chunk `x.1` set to `t.replOffsets x.1 k`,
the refreshed primary table and server query are the two components of
`pianoStepSets x (t.primarySets, B)`. -/
theorem onlineStep_sets_eq_pianoStepSets [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset) (x : Chunk × Offset)
    {i : Fin M₁} (hi : findHint t.primarySets x = some i) (hk : t.used x.1 < M₂) :
    (t.onlineStep db x).1.primarySets =
        (pianoStepSets x (t.primarySets, replaceInChunk (t.backupSets x.1 ⟨t.used x.1, hk⟩) x.1
          (t.replOffsets x.1 ⟨t.used x.1, hk⟩))).1 ∧
      replaceInChunk (t.primarySets i) x.1 (t.replOffsets x.1 ⟨t.used x.1, hk⟩) =
        (pianoStepSets x (t.primarySets, replaceInChunk (t.backupSets x.1 ⟨t.used x.1, hk⟩) x.1
          (t.replOffsets x.1 ⟨t.used x.1, hk⟩))).2 := by
  simp [onlineStep, pianoStepSets, hi, hk]

/-- Runs a sequence of deterministic online steps on `xs : List (Chunk × Offset)` starting from
`t`, returning the final `HintTable` and the list of reconstructed bits. -/
@[expose] def runOnlineSteps [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) : HintTable M₁ M₂ Chunk Offset → List (Chunk × Offset) →
      HintTable M₁ M₂ Chunk Offset × List Bool
  | t, [] => (t, [])
  | t, x :: xs =>
    let stepOut := t.onlineStep db x
    let tailOut := runOnlineSteps db stepOut.1 xs
    (tailOut.1, stepOut.2 :: tailOut.2)

/-- Sequential availability predicate over a query list `xs : List (Chunk × Offset)`: at each step,
the current `HintTable` satisfies `CanAnswer` for the next query. -/
@[expose] def CanAnswerSeq [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) : HintTable M₁ M₂ Chunk Offset → List (Chunk × Offset) → Prop
  | _, [] => True
  | t, x :: xs => t.CanAnswer x ∧ CanAnswerSeq db (t.onlineStep db x).1 xs

/-- Deterministic multi-query availability-conditioned correctness step after
[Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024]; this is **not** Theorem 3.3, whose
probabilistic failure-rate bound over `M₁` and `M₂` is open (#6041). Over any query sequence
`xs : List (Chunk × Offset)` for which `t.CanAnswerSeq db xs` holds, `t.runOnlineSteps db xs`
outputs `xs.map db` and preserves `Valid db`. -/
theorem runOnlineSteps_correct_of_canAnswerSeq [Fintype Chunk] [DecidableEq Chunk]
    [DecidableEq Offset] {db : Chunk × Offset → Bool} {t : HintTable M₁ M₂ Chunk Offset}
    {xs : List (Chunk × Offset)} (hvalid : t.Valid db) (hcan : t.CanAnswerSeq db xs) :
    (t.runOnlineSteps db xs).2 = xs.map db ∧ (t.runOnlineSteps db xs).1.Valid db := by
  induction xs generalizing t with
  | nil =>
    exact ⟨rfl, hvalid⟩
  | cons x xs ih =>
    obtain ⟨hβ, hvalid'⟩ := onlineStep_correct_of_canAnswer hvalid hcan.1
    obtain ⟨hβs, hvalid''⟩ := ih hvalid' hcan.2
    exact ⟨by simp [runOnlineSteps, hβ, hβs], hvalid''⟩

end HintTable

/-! ### Ideal-random-set `Preprocessing.Scheme` for `HintTable`: correctness and adaptive privacy

`pianoIdealScheme` packages the Figure 1 `HintTable` client as a single `Preprocessing.Scheme` in
the ideal-random-set model (truly uniform primary, replacement, and backup sets in place of
PRF-generated sets, with a fresh uniform dummy query once a chunk's `M₂` pre-sampled entries are
exhausted). Both availability-conditioned multi-query correctness
(`HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq`) and adaptive multi-query perfect
privacy (`isPerfectlyPrivateWith_pianoIdealScheme`) are proved for this same `Scheme`; the
Theorem 3.3 failure-probability bound and the PRF computational privacy reduction of Theorems 3.2
and C.1 remain open (#6041). -/

/-- Retained per-query client state for `pianoIdealScheme` between `query`, `reconstruct`, and
`refresh`. -/
structure PianoQueryRecord (M₁ : ℕ) (Chunk Offset : Type) where
  /-- Index of the matched primary hint when `used x.1 < M₂`, or `none` on a primary-hint miss or
  exhausted backup group. -/
  matchedHint : Option (Fin M₁)
  /-- Stored parity of the matched primary hint (unused when `matchedHint = none`). -/
  matchedParity : Bool
  /-- Stored database bit `db (x.1, r)` at the consumed replacement offset `r` (unused when
  `matchedHint = none`). -/
  replacementBit : Bool
  /-- Promoted primary set `replaceInChunk B x.1 x.2` used to refresh the matched slot (unused when
  `matchedHint = none`). -/
  promotedSet : Chunk → Offset
  /-- Stored punctured backup parity `backupParity db x.1 B` of the consumed backup set `B` (unused
  when `matchedHint = none`). -/
  backupParityBit : Bool

/-- The Figure 1 `HintTable` client packaged as a `Preprocessing.Scheme` in the ideal-random-set
model (after [Zhou, Park, Zheng and Shi, Figure 1 & Appendix C][ZhouParkZhengShi2024]; not the
PRF-instantiated scheme, #6041).

`preprocess` samples `M₁` uniform primary sets, `M₂` uniform replacement offsets per chunk, and
`M₂` uniform backup sets per chunk, then runs `streamPreprocess`. On query `x = (j*, δ*)`, while
`h.used j* < M₂`, the client consumes entry `k = h.used j*`: if `findHint h.primarySets x = some i`,
it sends `replaceInChunk (h.primarySets i) j* (h.replOffsets j* k)`, reconstructs
`q ⊕ primaryParities i ⊕ replValues j* k`, and refreshes slot `i` to
`replaceInChunk (h.backupSets j* k) j* δ*` with parity `backupParities j* k ⊕ β`; if
`findHint = none`, it sends the random fallback set
`replaceInChunk (h.backupSets j* k) j* (h.replOffsets j* k)`, outputs `false`, and still increments
`used j*` so `used` depends only on the queried chunks. When `h.used j* ≥ M₂`, `query` draws a
fresh uniform dummy set `ProbComp.uniform (Chunk → Offset)` without mutating `h`, and `reconstruct`
outputs `false`.

Both availability-conditioned multi-query correctness
(`HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq`) and adaptive multi-query perfect
privacy (`isPerfectlyPrivateWith_pianoIdealScheme`) hold for this single scheme. The Theorem 3.3
failure-probability bound and the PRF privacy reduction of Theorems 3.2 and C.1 remain open
(#6041). -/
@[expose] noncomputable def pianoIdealScheme (M₁ M₂ : ℕ) (Chunk Offset : Type) [Fintype Chunk]
    [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset] :
    Scheme (Chunk × Offset) (HintTable M₁ M₂ Chunk Offset)
      (PianoQueryRecord M₁ Chunk Offset) (Chunk → Offset) Bool where
  preprocess db := do
    let primarySets ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
    let replOffsets ← ProbComp.uniform (Chunk → Fin M₂ → Offset)
    let backupSets ← ProbComp.uniform (Chunk → Fin M₂ → Chunk → Offset)
    pure (streamPreprocess db primarySets replOffsets backupSets)
  query h x :=
    if hk : h.used x.1 < M₂ then
      let k : Fin M₂ := ⟨h.used x.1, hk⟩
      let r := h.replOffsets x.1 k
      let B := h.backupSets x.1 k
      match findHint h.primarySets x with
      | some i =>
        pure (⟨some i, h.primaryParities i, h.replValues x.1 k,
            replaceInChunk B x.1 x.2, h.backupParities x.1 k⟩,
          replaceInChunk (h.primarySets i) x.1 r)
      | none =>
        pure (⟨none, false, false, B, false⟩, replaceInChunk B x.1 r)
    else do
      let qDummy ← ProbComp.uniform (Chunk → Offset)
      pure (⟨none, false, false, qDummy, false⟩, qDummy)
  answer db qSet := setParity db qSet
  reconstruct rec q :=
    match rec.matchedHint with
    | some _ => reconstructBit q rec.matchedParity rec.replacementBit
    | none => false
  refresh h x rec β :=
    pure (if h.used x.1 < M₂ then
      let used' := Function.update h.used x.1 (h.used x.1 + 1)
      match rec.matchedHint with
      | some i =>
        { h with
          primarySets := Function.update h.primarySets i rec.promotedSet
          primaryParities := Function.update h.primaryParities i
            (refreshParity rec.backupParityBit β)
          used := used' }
      | none => { h with used := used' }
    else h)

namespace HintTable

section IdealSchemeCorrectness

variable [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]

/-- Every initial `HintTable` in the support of
`(pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db` satisfies `HintTable.Valid db`. -/
theorem valid_of_mem_support_preprocess {db : Chunk × Offset → Bool}
    {t : HintTable M₁ M₂ Chunk Offset}
    (hmem : t ∈ (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).support) :
    t.Valid db := by
  simp only [pianoIdealScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨primarySets, -, replOffsets, -, backupSets, -, rfl⟩
  exact valid_streamPreprocess db primarySets replOffsets backupSets

/-- One honest online step of `pianoIdealScheme` evaluates deterministically to `t.onlineStep db x`
for every `db`, `t`, and `x` (including on a primary-hint miss or exhausted backup group). -/
theorem eval_step_pianoIdealScheme (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (x : Chunk × Offset) :
    ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).step db t x) =
      PMF.pure (t.onlineStep db x) := by
  simp only [Scheme.step, pianoIdealScheme, onlineStep]
  split_ifs with hk
  · cases findHint t.primarySets x <;> simp
  · simp only [pmf_norm, PMF.bind_const]

/-- Multi-step honest execution of `pianoIdealScheme` starting from `t` evaluates deterministically
to `t.runOnlineSteps db xs`. -/
theorem eval_runQueriesFrom_pianoIdealScheme (db : Chunk × Offset → Bool)
    (t : HintTable M₁ M₂ Chunk Offset) (xs : List (Chunk × Offset)) :
    ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueriesFrom db t xs) =
      PMF.pure (t.runOnlineSteps db xs) := by
  induction xs generalizing t with
  | nil =>
    simp [Scheme.runQueriesFrom, runOnlineSteps]
  | cons x xs ih =>
    simp only [Scheme.runQueriesFrom, runOnlineSteps, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_step_pianoIdealScheme, PMF.pure_bind, ih]

/-- Availability-conditioned multi-query correctness step for `pianoIdealScheme` after
[Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024]; this is **not** Theorem 3.3, whose
probabilistic failure-rate bound over `M₁` and `M₂` is open (#6041). If `t.Valid db` and
`t.CanAnswerSeq db xs` hold, then `(pianoIdealScheme M₁ M₂ Chunk Offset).IsCorrectFrom db t xs`
holds and every hint table in the support after `xs` remains `Valid db`. -/
theorem isCorrectFrom_pianoIdealScheme_of_canAnswerSeq {db : Chunk × Offset → Bool}
    {t : HintTable M₁ M₂ Chunk Offset} {xs : List (Chunk × Offset)}
    (hvalid : t.Valid db) (hcan : t.CanAnswerSeq db xs) :
    (pianoIdealScheme M₁ M₂ Chunk Offset).IsCorrectFrom db t xs ∧
      ∀ t' βs,
        (t', βs) ∈ (ProbComp.eval
          ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueriesFrom db t xs)).support →
        t'.Valid db := by
  obtain ⟨hbits, hvalid'⟩ := runOnlineSteps_correct_of_canAnswerSeq hvalid hcan
  refine ⟨?_, fun t' βs hmem => ?_⟩
  · simp only [Scheme.IsCorrectFrom, ProbComp.eval_map, eval_runQueriesFrom_pianoIdealScheme,
      PMF.pure_map, hbits]
  · simp only [eval_runQueriesFrom_pianoIdealScheme, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    have ht' : t' = (t.runOnlineSteps db xs).1 := congrArg Prod.fst hmem
    exact ht' ▸ hvalid'

end IdealSchemeCorrectness

end HintTable

section PianoSchemePrivacy

variable [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]

/-- Projected `k`-step adaptive privacy transition for `pianoIdealScheme`, dropping database
parities and replacement values (which never affect server queries, `primarySets`, or `used`). -/
private noncomputable def runProjectedAdaptive {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    (repl : Chunk → Fin M₂ → Offset)
    (bak : Chunk → Fin M₂ → Chunk → Offset) :
    ℕ → (Fin M₁ → Chunk → Offset) → (Chunk → ℕ) → St → PMF St
  | 0, _, _, st => PMF.pure st
  | k + 1, T, u, st =>
    (ProbComp.eval (adv.chooseQuery st)).bind fun p =>
      if hk : u p.2.1 < M₂ then
        let idx : Fin M₂ := ⟨u p.2.1, hk⟩
        let B' := replaceInChunk (bak p.2.1 idx) p.2.1 (repl p.2.1 idx)
        let step := pianoStepSets p.2 (T, B')
        (ProbComp.eval (adv.onQuery p.1 step.2)).bind fun sa =>
          runProjectedAdaptive adv repl bak k step.1 (Function.update u p.2.1 (u p.2.1 + 1)) sa.1
      else
        (PMF.uniformOfFintype (Chunk → Offset)).bind fun q =>
          (ProbComp.eval (adv.onQuery p.1 q)).bind fun sa =>
            runProjectedAdaptive adv repl bak k T u sa.1

private theorem eval_realAdaptiveFrom_pianoIdealScheme {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    (k : ℕ) (h : HintTable M₁ M₂ Chunk Offset) (st : St) :
    ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).realAdaptiveFrom adv k h st) =
      runProjectedAdaptive adv h.replOffsets h.backupSets k h.primarySets h.used st := by
  induction k generalizing h st with
  | zero =>
    simp [Scheme.realAdaptiveFrom, runProjectedAdaptive]
  | succ k ih =>
    simp only [Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, pianoIdealScheme,
      runProjectedAdaptive, pmf_norm]
    congr 1 with p : 1
    split_ifs with hk
    · cases hfind : findHint h.primarySets p.2 with
      | some i =>
        simp only [pmf_norm, pianoStepSets, hfind, replaceInChunk_self, replaceInChunk_idem]
        congr 1 with sa : 1
        exact ih _ sa.1
      | none =>
        simp only [pmf_norm, pianoStepSets, hfind]
        congr 1 with sa : 1
        exact ih _ sa.1
    · simp only [pmf_norm, ProbComp.eval_uniform]
      congr 1 with q : 1
      congr 1 with sa : 1
      exact ih h sa.1

private theorem runProjectedAdaptive_congr {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    {repl₁ repl₂ : Chunk → Fin M₂ → Offset}
    {bak₁ bak₂ : Chunk → Fin M₂ → Chunk → Offset}
    (k : ℕ) (T : Fin M₁ → Chunk → Offset) (u : Chunk → ℕ) (st : St)
    (hrepl : ∀ j (i : Fin M₂), u j ≤ i.val → repl₁ j i = repl₂ j i)
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    runProjectedAdaptive adv repl₁ bak₁ k T u st =
      runProjectedAdaptive adv repl₂ bak₂ k T u st := by
  induction k generalizing T u st with
  | zero => rfl
  | succ k ih =>
    simp only [runProjectedAdaptive]
    congr 1 with p : 1
    split_ifs with hk
    · have hr : repl₁ p.2.1 ⟨u p.2.1, hk⟩ = repl₂ p.2.1 ⟨u p.2.1, hk⟩ :=
        hrepl p.2.1 ⟨u p.2.1, hk⟩ le_rfl
      have hb : bak₁ p.2.1 ⟨u p.2.1, hk⟩ = bak₂ p.2.1 ⟨u p.2.1, hk⟩ :=
        hbak p.2.1 ⟨u p.2.1, hk⟩ le_rfl
      rw [hr, hb]
      congr 1 with sa : 1
      refine ih _ _ _ (fun j i hi => hrepl j i ?_) (fun j i hi => hbak j i ?_)
      · by_cases hj : j = p.2.1
        · subst hj; simp only [Function.update_self] at hi; omega
        · simpa only [Function.update_of_ne hj] using hi
      · by_cases hj : j = p.2.1
        · subst hj; simp only [Function.update_self] at hi; omega
        · simpa only [Function.update_of_ne hj] using hi
    · congr 1 with q : 1
      congr 1 with sa : 1
      exact ih T u sa.1 hrepl hbak

/-- Exchanging a single `(j₀, i₀)` coordinate of a uniform table `Chunk → Fin M₂ → α` with an
independent uniform draw `a : α` when the continuation ignores coordinate `(j₀, i₀)`. -/
private theorem uniformOfFintype_bind_entry {α ε : Type*} [Fintype α] [Nonempty α]
    (j₀ : Chunk) (i₀ : Fin M₂) (f : (Chunk → Fin M₂ → α) → α → PMF ε)
    (hignore : ∀ g a, f (Function.update g j₀ (Function.update (g j₀) i₀ a)) = f g) :
    ((PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g => f g (g j₀ i₀)) =
      (PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g =>
        (PMF.uniformOfFintype α).bind fun a => f g a := by
  let swap : (Chunk → Fin M₂ → α) × α → (Chunk → Fin M₂ → α) × α :=
    fun ga => (Function.update ga.1 j₀ (Function.update (ga.1 j₀) i₀ ga.2), ga.1 j₀ i₀)
  have hswap : Function.Involutive swap := by
    rintro ⟨g, a⟩
    simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
  calc
    ((PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g => f g (g j₀ i₀))
      = (PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g =>
          (PMF.uniformOfFintype α).bind fun a => f g (g j₀ i₀) := by
          simp only [PMF.bind_const]
    _ = (PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g =>
          (PMF.uniformOfFintype α).bind fun a => f (swap (g, a)).1 (swap (g, a)).2 := by
          congr 1 with g : 1
          congr 1 with a : 1
          exact congrFun (hignore g a).symm (g j₀ i₀)
    _ = (PMF.uniformOfFintype (Chunk → Fin M₂ → α)).bind fun g =>
          (PMF.uniformOfFintype α).bind fun a => f g a := by
          relabel_uniform hswap.toPerm

private theorem uniform_runProjectedAdaptive_eq_ideal {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    (k : ℕ) (u : Chunk → ℕ) (st : St) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
        (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
          runProjectedAdaptive adv repl bak k T u st) =
      ProbComp.eval (idealAdaptiveView (ProbComp.uniform (Chunk → Offset)) adv k st) := by
  induction k generalizing u st with
  | zero =>
    simp only [runProjectedAdaptive, idealAdaptiveView, ProbComp.eval_pure, PMF.bind_const]
  | succ k ih =>
    simp only [runProjectedAdaptive, idealAdaptiveView, idealAdaptiveStep, pmf_norm,
      ProbComp.eval_uniform]
    pmf_swap with p
    split_ifs with hk
    · set idx : Fin M₂ := ⟨u p.2.1, hk⟩
      set u' : Chunk → ℕ := Function.update u p.2.1 (u p.2.1 + 1)
      have hne_of_le : ∀ {j : Chunk} {i : Fin M₂}, u' j ≤ i.val → (j = p.2.1 → i ≠ idx) := by
        intro j i hi hj
        subst hj
        simp only [u', Function.update_self] at hi
        intro heq
        subst heq
        simp only [idx] at hi
        omega
      have hrepl_step :
          ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
              (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                (ProbComp.eval (adv.onQuery p.1
                    (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1
                      (repl p.2.1 idx))).2)).bind fun sa =>
                  runProjectedAdaptive adv repl bak k
                    (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1
                      (repl p.2.1 idx))).1 u' sa.1) =
            ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
              (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
                (PMF.uniformOfFintype Offset).bind fun r =>
                  (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                    (ProbComp.eval (adv.onQuery p.1
                        (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).2)).bind
                      fun sa =>
                        runProjectedAdaptive adv repl bak k
                          (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).1
                          u' sa.1) := by
        congr 1 with T : 1
        refine uniformOfFintype_bind_entry p.2.1 idx
          (fun repl r =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
              (ProbComp.eval (adv.onQuery p.1
                  (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).2)).bind
                fun sa =>
                  runProjectedAdaptive adv repl bak k
                    (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).1 u' sa.1) ?_
        intro repl a
        funext r
        congr 1 with bak : 1
        congr 1 with sa : 1
        refine runProjectedAdaptive_congr adv k _ u' sa.1 (fun j i hi => ?_) (fun _ _ _ => rfl)
        by_cases hj : j = p.2.1
        · subst hj
          simp [Function.update_of_ne (hne_of_le hi rfl)]
        · simp [Function.update_of_ne hj]
      rw [hrepl_step]
      have hbak_step :
          ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
              (PMF.uniformOfFintype Offset).bind fun r =>
                (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                  (ProbComp.eval (adv.onQuery p.1
                      (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).2)).bind
                    fun sa =>
                      runProjectedAdaptive adv repl bak k
                        (pianoStepSets p.2 (T, replaceInChunk (bak p.2.1 idx) p.2.1 r)).1
                        u' sa.1) =
            ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
              (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
                (PMF.uniformOfFintype Offset).bind fun r =>
                  (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                    (PMF.uniformOfFintype (Chunk → Offset)).bind fun B =>
                      (ProbComp.eval (adv.onQuery p.1
                          (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).2)).bind fun sa =>
                        runProjectedAdaptive adv repl bak k
                          (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).1 u' sa.1) := by
        congr 1 with T : 1
        congr 1 with repl : 1
        congr 1 with r : 1
        refine uniformOfFintype_bind_entry p.2.1 idx
          (fun bak B =>
            (ProbComp.eval (adv.onQuery p.1
                (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).2)).bind fun sa =>
              runProjectedAdaptive adv repl bak k
                (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).1 u' sa.1) ?_
        intro bak a
        funext B
        congr 1 with sa : 1
        refine runProjectedAdaptive_congr adv k _ u' sa.1 (fun _ _ _ => rfl) (fun j i hi => ?_)
        by_cases hj : j = p.2.1
        · subst hj
          simp [Function.update_of_ne (hne_of_le hi rfl)]
        · simp [Function.update_of_ne hj]
      rw [hbak_step]
      have hreplace_step :
          ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
              (PMF.uniformOfFintype Offset).bind fun r =>
                (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                  (PMF.uniformOfFintype (Chunk → Offset)).bind fun B =>
                    (ProbComp.eval (adv.onQuery p.1
                        (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).2)).bind fun sa =>
                      runProjectedAdaptive adv repl bak k
                        (pianoStepSets p.2 (T, replaceInChunk B p.2.1 r)).1 u' sa.1) =
            ((PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
              (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
                  (PMF.uniformOfFintype (Chunk → Offset)).bind fun B' =>
                    (ProbComp.eval (adv.onQuery p.1 (pianoStepSets p.2 (T, B')).2)).bind fun sa =>
                      runProjectedAdaptive adv repl bak k
                        (pianoStepSets p.2 (T, B')).1 u' sa.1) := by
        pmf_swap with repl bak T
        rw [PMF.bind_comm]
        exact Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
          (fun _ => p.2.1) (fun _ _ => rfl)
          (fun B' =>
            (ProbComp.eval (adv.onQuery p.1 (pianoStepSets p.2 (T, B')).2)).bind fun sa =>
              runProjectedAdaptive adv repl bak k (pianoStepSets p.2 (T, B')).1 u' sa.1)
      rw [hreplace_step]
      have hstep_uniform :
          ((PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
              (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
                (PMF.uniformOfFintype (Chunk → Offset)).bind fun B' =>
                  (ProbComp.eval (adv.onQuery p.1 (pianoStepSets p.2 (T, B')).2)).bind fun sa =>
                    runProjectedAdaptive adv repl bak k (pianoStepSets p.2 (T, B')).1 u' sa.1) =
            ((PMF.uniformOfFintype (Chunk → Offset)).bind fun q =>
              (ProbComp.eval (adv.onQuery p.1 q)).bind fun sa =>
                (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' =>
                  (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).bind fun repl =>
                    (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
                      runProjectedAdaptive adv repl bak k T' u' sa.1) := by
        have hinner : ∀ (repl : Chunk → Fin M₂ → Offset) (bak : Chunk → Fin M₂ → Chunk → Offset),
            ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
              (PMF.uniformOfFintype (Chunk → Offset)).bind fun B' =>
                (ProbComp.eval (adv.onQuery p.1 (pianoStepSets p.2 (T, B')).2)).bind fun sa =>
                  runProjectedAdaptive adv repl bak k (pianoStepSets p.2 (T, B')).1 u' sa.1) =
              ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' =>
                (PMF.uniformOfFintype (Chunk → Offset)).bind fun q =>
                  (ProbComp.eval (adv.onQuery p.1 q)).bind fun sa =>
                    runProjectedAdaptive adv repl bak k T' u' sa.1) :=
          fun repl bak => uniformOfFintype_bind_bind_pianoStepSets p.2
            (fun tq => (ProbComp.eval (adv.onQuery p.1 tq.2)).bind fun sa =>
              runProjectedAdaptive adv repl bak k tq.1 u' sa.1)
        simp only [hinner]
        pmf_swap
      rw [hstep_uniform]
      congr 1 with q : 1
      congr 1 with sa : 1
      exact ih u' sa.1
    · pmf_swap with q sa
      exact ih u sa.1

/-- Ideal-random-set multi-query adaptive perfect privacy step for `pianoIdealScheme` (after
[Zhou, Park, Zheng and Shi, Definition 3.1 & Theorem C.1 `Real*`][ZhouParkZhengShi2024]); this is
**not** computational privacy of the PRF-instantiated scheme (Theorems 3.2 and C.1 remain open,
#6041). Because `pianoIdealScheme` uses truly random primary, replacement, and backup sets and
falls back to a fresh uniform dummy query once `used x.1 ≥ M₂`, it is perfectly private with
simulator `ProbComp.uniform (Chunk → Offset)` against every adaptive malicious server `adv` over
any number of queries `k`. -/
theorem isPerfectlyPrivateWith_pianoIdealScheme :
    (pianoIdealScheme M₁ M₂ Chunk Offset).IsPerfectlyPrivateWith
      (ProbComp.uniform (Chunk → Offset)) := by
  intro St adv db k st₀
  rw [Scheme.realAdaptiveView, ProbComp.eval_bind]
  change ((ProbComp.eval (do
    let primarySets ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
    let replOffsets ← ProbComp.uniform (Chunk → Fin M₂ → Offset)
    let backupSets ← ProbComp.uniform (Chunk → Fin M₂ → Chunk → Offset)
    pure (streamPreprocess db primarySets replOffsets backupSets))).bind fun h =>
      ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).realAdaptiveFrom adv k h st₀)) = _
  simp only [pmf_norm, ProbComp.eval_uniform, eval_realAdaptiveFrom_pianoIdealScheme,
    streamPreprocess, streamUpTo]
  exact uniform_runProjectedAdaptive_eq_ideal adv k (fun _ => 0) st₀

/-- Ideal-random-set existential adaptive perfect privacy step for `pianoIdealScheme` (not
computational privacy Theorems 3.2 / C.1 with PRF-generated sets, #6041). -/
theorem isPerfectlyPrivate_pianoIdealScheme :
    (pianoIdealScheme M₁ M₂ Chunk Offset).IsPerfectlyPrivate :=
  isPerfectlyPrivateWith_pianoIdealScheme.isPerfectlyPrivate

/-- Ideal-random-set zero adaptive-server distinguishing advantage step for `pianoIdealScheme`
(not computational privacy Theorems 3.2 / C.1 with PRF-generated sets, #6041): every adaptive
malicious server with Boolean finalizer `finalize : St → Bool` has zero distinguishing advantage
against `pianoIdealScheme` in the truly-random-set model. -/
theorem privacyAdvantage_pianoIdealScheme_eq_zero {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St) (finalize : St → Bool)
    (db : Chunk × Offset → Bool) (k : ℕ) (st₀ : St) :
    (pianoIdealScheme M₁ M₂ Chunk Offset).privacyAdvantage (ProbComp.uniform (Chunk → Offset))
      adv finalize db k st₀ = 0 :=
  isPerfectlyPrivateWith_pianoIdealScheme.privacyAdvantage_eq_zero adv finalize db k st₀

/-- Non-adaptive query-transcript uniformity follows from adaptive perfect privacy by instantiating
`AdaptiveServer` with a server that feeds a fixed list of queries and records all received messages
while answering honestly via `P.answer db`. -/
private theorem eval_queryTranscript_of_isPerfectlyPrivateWith {ι H R Q A : Type}
    {P : Scheme ι H R Q A} {sim : ProbComp Q} (hpriv : P.IsPerfectlyPrivateWith sim)
    (db : ι → Bool) (xs : List ι) :
    ProbComp.eval (P.queryTranscript db xs) = ProbComp.eval (simTranscript sim xs.length) := by
  cases xs with
  | nil =>
    simp only [Scheme.queryTranscript, Scheme.queryTranscriptFrom, List.length_nil, simTranscript,
      pmf_norm, PMF.bind_const]
  | cons x₀ xs' =>
    let adv : AdaptiveServer ι Q A (List ι × List Q) :=
      { chooseQuery := fun st =>
          match st.1 with
          | y :: ys => pure ((ys, st.2), y)
          | [] => pure (([], st.2), x₀)
        onQuery := fun st q => pure ((st.1, st.2 ++ [q]), P.answer db q) }
    have hreal : ∀ (ys : List ι) (h : H) (acc : List Q),
        (ProbComp.eval (P.realAdaptiveFrom adv ys.length h (ys, acc))).map Prod.snd =
          (ProbComp.eval (P.queryTranscriptFrom db h ys)).map (acc ++ ·) := by
      intro ys
      induction ys with
      | nil =>
        intro h acc
        simp [Scheme.realAdaptiveFrom, Scheme.queryTranscriptFrom]
      | cons y ys ih =>
        intro h acc
        simp only [List.length_cons, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep,
          Scheme.queryTranscriptFrom, Scheme.queryStep, adv, pmf_norm, PMF.map_bind]
        congr 1 with rq : 1
        congr 1 with h' : 1
        rw [ih h' (acc ++ [rq.2])]
        simp only [PMF.map, Function.comp_def, List.append_assoc, List.singleton_append]
    have hideal : ∀ (ys : List ι) (acc : List Q),
        (ProbComp.eval (idealAdaptiveView sim adv ys.length (ys, acc))).map Prod.snd =
          (ProbComp.eval (simTranscript sim ys.length)).map (acc ++ ·) := by
      intro ys
      induction ys with
      | nil =>
        intro acc
        simp [idealAdaptiveView, simTranscript]
      | cons y ys ih =>
        intro acc
        simp only [List.length_cons, idealAdaptiveView, idealAdaptiveStep, simTranscript, adv,
          pmf_norm, PMF.map_bind]
        congr 1 with q : 1
        rw [ih (acc ++ [q])]
        simp only [PMF.map, Function.comp_def, List.append_assoc, List.singleton_append]
    have hview := congrArg (·.map Prod.snd) (hpriv _ adv db (x₀ :: xs').length (x₀ :: xs', []))
    simp only [Scheme.realAdaptiveView, ProbComp.eval_bind, PMF.map_bind, hreal, hideal,
      List.nil_append] at hview
    simpa only [Scheme.queryTranscript, ProbComp.eval_bind,
      show (fun x : List Q => x) = id from rfl, PMF.map_id] using hview

/-- Ideal-random-set multi-query non-adaptive transcript uniformity step for `pianoIdealScheme`
(after [Zhou, Park, Zheng and Shi, Theorem 3.2][ZhouParkZhengShi2024]; not computational privacy
Theorems 3.2 / C.1 with PRF-generated sets, #6041): for every database `db` and fixed query
sequence `xs : List (Chunk × Offset)`, the `xs.length` sets that `pianoIdealScheme` sends to the
server are distributed as `xs.length` independent uniform draws from `Chunk → Offset`, independent
of `db` and `xs`. -/
theorem eval_queryTranscript_pianoIdealScheme (db : Chunk × Offset → Bool)
    (xs : List (Chunk × Offset)) :
    ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).queryTranscript db xs) =
      ProbComp.eval (simTranscript (ProbComp.uniform (Chunk → Offset)) xs.length) :=
  eval_queryTranscript_of_isPerfectlyPrivateWith isPerfectlyPrivateWith_pianoIdealScheme db xs

end PianoSchemePrivacy

/-! ### Online communication cost (Theorem 3.4 online part) -/

/-- For `Chunk = Fin c` and `Offset = Fin b`, a query that sends one offset per chunk
(`Fin c → Fin b`, the edited set `S⟨j* → r⟩` of
[Zhou, Park, Zheng and Shi, Figure 1, Step 1(c)][ZhouParkZhengShi2024]) and receives one parity bit
costs `⌈log₂ (b ^ c)⌉ + 1` bits. -/
theorem onlineCommunication_fullQuery (c b : ℕ) :
    onlineCommunication (Fin c → Fin b) Bool = Nat.clog 2 (b ^ c) + 1 := by
  rw [onlineCommunication_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- With `√n = c` chunks of size `b = 2 ^ ℓ`, each online query of the main scheme communicates
`c * ℓ + 1` bits, the `O(√n)` online communication of
[Zhou, Park, Zheng and Shi, Theorem 3.4][ZhouParkZhengShi2024] (up to the `log` factor of the offset
encoding). -/
theorem onlineCommunication_fullQuery_pow (c ℓ : ℕ) :
    onlineCommunication (Fin c → Fin (2 ^ ℓ)) Bool = c * ℓ + 1 := by
  rw [onlineCommunication_fullQuery, ← pow_mul, mul_comm, Nat.clog_pow _ _ (by decide)]

/-- In the variant of [Zhou, Park, Zheng and Shi, Appendix A][ZhouParkZhengShi2024], the client
sends the compacted offset vector of `m = √n - 1` offsets (`Fin m → Fin b`) and the server returns
one parity for each of the `m + 1 = √n` possible positions of the removed chunk
(`Fin (m + 1) → Bool`, Figure 3). This costs `⌈log₂ (b ^ m)⌉ + (m + 1)` bits. -/
theorem onlineCommunication_compacted (m b : ℕ) :
    onlineCommunication (Fin m → Fin b) (Fin (m + 1) → Bool) =
      Nat.clog 2 (b ^ m) + (m + 1) := by
  rw [onlineCommunication_eq, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Nat.clog_pow _ _ (by decide)]

/-- With offsets in `Fin (2 ^ ℓ)`, the Appendix A variant communicates `m * ℓ + (m + 1)` bits per
online query, for `m = √n - 1`. -/
theorem onlineCommunication_compacted_pow (m ℓ : ℕ) :
    onlineCommunication (Fin m → Fin (2 ^ ℓ)) (Fin (m + 1) → Bool) = m * ℓ + (m + 1) := by
  rw [onlineCommunication_compacted, ← pow_mul, mul_comm, Nat.clog_pow _ _ (by decide)]

end Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
