/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Multi-prefix IND-CPA reduction for subkey-derivation nonce extension

This module proves concrete left-or-right chosen-plaintext (`IND-CPA`) security of
`extendNonceCipher kdf E` over `Cslib.Crypto.NonceCipher` on top of
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic`, leaving direct Turing-machine
encodings and strict oracle-PPT certificates to
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime`.

For any adaptive adversary `A` touching at most `q₁` distinct prefixes `n₁`
(`PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A`):
* `kdfCPAReduction` makes at most `q₁` PRF queries (`isQueryBounded_kdfCPAReduction`) by caching
  derived subkeys per prefix.
* `hybridCPAReduction` makes at most `Q` single-user CPA queries when `A` makes at most `Q` queries
  (`isQueryBounded_hybridCPAReduction`), assigning each distinct prefix an immutable discovery slot
  via `lookupSlot` and routing slot `j` to the single-user `E` challenger while preserving nonce
  uniqueness on slot `j`.
* `cpaAdvantage_extendNonceCipher_le` bounds `(extendNonceCipher kdf E).cpaAdvantage` by the sum
  of the PRF advantages of `kdfCPAReduction` on both challenge bits plus the sum over
  `j ∈ Finset.range q₁` of the single-user `E.cpaAdvantage` of `hybridCPAReduction`.

A concrete finite non-vacuity witness instantiates `cpaAdvantage_extendNonceCipher_le` on a
one-time-pad cipher over `Bool`, proving an explicit upper bound of `0 < 1`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.kdfCPAReduction`: PRF distinguisher reducing IND-CPA of
  `extendNonceCipher kdf E` to PRF security of `kdf`.
* `Cslib.Crypto.Protocols.AEAD.hybridCPAReduction`: single-user IND-CPA hybrid reduction at
  prefix discovery slot `j`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.isQueryBounded_kdfCPAReduction`: `q₁`-query PRF budget for
  `kdfCPAReduction`.
* `Cslib.Crypto.Protocols.AEAD.isQueryBounded_hybridCPAReduction`: `Q`-query preservation for
  `hybridCPAReduction`.
* `Cslib.Crypto.Protocols.AEAD.cpaAdvantage_extendNonceCipher_le`: explicit multi-prefix IND-CPA
  security reduction for `extendNonceCipher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed pp. 201–202) and Section 9.5 (Definition 9.7, printed
  p. 378).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Probability NonceExtension.Internal
open scoped NNReal ENNReal

variable {K K' M D C N₁ N₂ : Type}

/-! ### 1. Internal states and stateful handlers (consumed by `PolyTime`) -/

namespace NonceExtension.Internal

/-- State of the KDF-to-IND-CPA PRF distinguisher `kdfCPAReduction`. -/
structure KdfCPAState (N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.cpaOracle`. -/
  ok : Bool
  /-- Seen full nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Memoized prefix-to-subkey map `(n₁, k')` avoiding redundant PRF oracle queries. -/
  cache : List (N₁ × K')
  deriving DecidableEq

/-- Stateful handler for `kdfCPAReduction`: answers admissible fresh-nonce CPA queries by looking
up or querying the external PRF oracle once per distinct prefix `n₁`. -/
@[expose] def kdfCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') (ProbOracleComp (fun _ : N₁ => K')) (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match st.cache.lookup n₁ with
      | some k' =>
        pure (some (E.encrypt k' (pair.select b) d n₂), ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        (fun k' => (some (E.encrypt k' (pair.select b) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') n₁
    else
      pure (none, ⟨false, st.seen, st.cache⟩)

/-- State of the single-user IND-CPA hybrid reduction `hybridCPAReduction`. Discovered prefixes
are prepended to `slots` in discovery order; `lookupSlot st.slots n₁` recovers the immutable slot
index, with `none` marking slot `j` (delegated to the external single-user oracle) and `some k'`
storing a locally sampled subkey. -/
structure HybridCPAState (N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.cpaOracle`. -/
  ok : Bool
  /-- Seen full nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Discovered prefix slots `(n₁, optKey)` prepended in discovery order. -/
  slots : List (N₁ × Option K')
  deriving DecidableEq

/-- Stateful handler for `hybridCPAReduction` at slot `j`: slots `< j` encrypt with bit `true`,
slot `j` forwards `(pair, d, n₂)` to the single-user `E` CPA oracle, and slots `> j` encrypt with
bit `false`. -/
@[expose] def hybridCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (HybridCPAState N₁ N₂ K')
      (ProbOracleComp (fun _ : MessagePair M × D × N₂ => Option C)) (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.slots n₁ with
      | some (idx, some k') =>
        pure (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.slots⟩)
      | some (_, none) =>
        (fun reply => (reply, ⟨true, (n₁, n₂) :: st.seen, st.slots⟩)) <$>
          ProbOracleComp.query (spec := fun _ : MessagePair M × D × N₂ => Option C) (pair, d, n₂)
      | none =>
        let idx := st.slots.length
        if idx = j then
          (fun reply => (reply, ⟨true, (n₁, n₂) :: st.seen, (n₁, none) :: st.slots⟩)) <$>
            ProbOracleComp.query (spec := fun _ : MessagePair M × D × N₂ => Option C) (pair, d, n₂)
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          return (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, some k') :: st.slots⟩)
    else
      pure (none, ⟨false, st.seen, st.slots⟩)

end NonceExtension.Internal

/-! ### 2. Explicit reductions and query bounds -/

/-- PRF distinguisher reducing IND-CPA (at challenge bit `b`) of `extendNonceCipher kdf E` to PRF
security of `kdf`. Caches derived subkeys per prefix so each distinct prefix `n₁` invokes the PRF
oracle at most once. -/
@[expose] def kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    ProbOracleComp (fun _ : N₁ => K') Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (kdfCPAHandler E valid validN₁ validN₂ b))
      A).run ⟨true, [], []⟩
  return (st.ok && guess)

private def kdfCPASpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) :
    KdfHandlerSpec N₁ K' (MessagePair M × D × (N₁ × N₂)) (Option C) (KdfCPAState N₁ N₂ K') where
  prefixOf := cpaQueryPrefix
  okOf := KdfCPAState.ok
  cacheOf := KdfCPAState.cache
  guard q st := st.ok && valid q.1.msg₀ q.1.msg₁ && validN₁ q.2.2.1 && validN₂ q.2.2.2 &&
    decide ((q.2.2.1, q.2.2.2) ∉ st.seen)
  onHit q st k' := (some (E.encrypt k' (q.1.select b) q.2.1 q.2.2.2),
    ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, st.cache⟩)
  onMiss q st k' := (some (E.encrypt k' (q.1.select b) q.2.1 q.2.2.2),
    ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, (q.2.2.1, k') :: st.cache⟩)
  onFail _ st := (none, ⟨false, st.seen, st.cache⟩)
  handler := kdfCPAHandler E valid validN₁ validN₂ b
  hHandler _ _ := rfl
  hGuardOk _ _ h := by
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1
  hHitCache _ _ _ := rfl
  hMissCache _ _ _ := rfl
  hFailCache _ _ := rfl
  hFailOk _ _ := rfl

private def hybridCPASpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) :
    SlotHandlerSpec N₁ K' (MessagePair M × D × (N₁ × N₂)) (Option C) (MessagePair M × D × N₂)
      (Option C) (HybridCPAState N₁ N₂ K') sampleKey' j where
  prefixOf := cpaQueryPrefix
  queryOf q := (q.1, q.2.1, q.2.2.2)
  slotsOf := HybridCPAState.slots
  guard q st := st.ok && valid q.1.msg₀ q.1.msg₁ && validN₁ q.2.2.1 && validN₂ q.2.2.2 &&
    decide ((q.2.2.1, q.2.2.2) ∉ st.seen)
  onHit q st idx k' := (some (E.encrypt k' (q.1.select (decide (idx < j))) q.2.1 q.2.2.2),
    ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, st.slots⟩)
  onSlotQuery q st reply := (reply, ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, st.slots⟩)
  onNewQuery q st reply :=
    (reply, ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, (q.2.2.1, none) :: st.slots⟩)
  onNewSample q st k' :=
    (some (E.encrypt k' (q.1.select (decide (st.slots.length < j))) q.2.1 q.2.2.2),
      ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, (q.2.2.1, some k') :: st.slots⟩)
  onFail _ st := (none, ⟨false, st.seen, st.slots⟩)
  handler := hybridCPAHandler E valid validN₁ validN₂ sampleKey' j
  hHandler _ _ := rfl

/-- Query bound for `kdfCPAReduction`: if `A` touches at most `q₁` distinct prefixes `n₁`, then
`kdfCPAReduction` makes at most `q₁` PRF queries. -/
theorem isQueryBounded_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (kdfCPAReduction E valid validN₁ validN₂ b A).IsQueryBounded q₁ := by
  let H := kdfCPASpec E valid validN₁ validN₂ b
  exact isQueryBounded_kdfLoop cpaQueryPrefix (fun _ => none) H.okOf H.cacheOf H.guard H.onHit
    H.onMiss H.onFail H.handler (fun guess st => pure (st.ok && guess)) H.hHandler H.hGuardOk
    H.hHitCache H.hMissCache H.hFailOk (fun _ _ _ _ _ _ => .pure _ _) (fun _ _ _ => .pure _ _)
    hA ⟨true, [], []⟩ (by simp)

/-- Single-user IND-CPA hybrid reduction at prefix discovery slot `j`: translates an extended-nonce
CPA adversary `A` into a single-user CPA adversary for `E`, forwarding only queries on the `j`-th
distinct prefix encountered while simulating all other prefixes with fresh local keys from
`sampleKey'`. -/
@[expose] def hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × N₂ => Option C) Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j))
      A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Query preservation for `hybridCPAReduction`: each query of `A` triggers at most one query to
the single-user `E` CPA oracle. -/
theorem isQueryBounded_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) {Q : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hQ : A.IsQueryBounded Q) :
    (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) ?_ hQ
    (⟨true, [], []⟩ : HybridCPAState N₁ N₂ K')).bind_pure
  rintro ⟨pair, d, n₁, n₂⟩ st
  exact isQueryBounded_slotHandler_step
    (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ && decide ((n₁, n₂) ∉ st.seen))
    st.slots n₁ j (pair, d, n₂) sampleKey' _ _ _ _ _

/-! ### 3. Simulation equivalences and hybrid game analysis -/

private theorem eval_run_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (g : N₁ → K')
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfCPAReduction E valid validN₁ validN₂ b A) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
            (validNoncePair validN₁ validN₂) () b q st))
        A (true, [])).map fun (guess, ok, _) => ok && guess := by
  refine eval_run_kdfLoop_eq (kdfCPASpec E valid validN₁ validN₂ b) g (fun st => (st.ok, st.seen))
    (fun q st => ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
      (validNoncePair validN₁ validN₂) () b q st))
    (fun _ _ _ => rfl) ?_ ?_ (fun guess st => pure (st.ok && guess))
    (fun guess s => s.1 && guess) (fun _ _ _ => by simp [OracleComp.interpret_pure, pmf_norm])
    A ⟨true, [], []⟩ rfl
  · rintro ⟨pair, d, n₁, n₂⟩ st hcond
    have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) = true := by
      simpa [kdfCPASpec, Bool.and_assoc] using hcond
    simp only [kdfCPASpec, cpaQueryPrefix_apply, NonceCipher.cpaOracle, validNoncePair,
      extendNonceCipher, hcond', ↓reduceIte, ProbComp.eval_pure]
  · rintro ⟨pair, d, n₁, n₂⟩ st hcond
    have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) = false := by
      simpa [kdfCPASpec, Bool.and_assoc] using hcond
    simp only [kdfCPASpec, NonceCipher.cpaOracle, validNoncePair, hcond',
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private def lazyCPASpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (j : ℕ) :
    LazySlotSpec N₁ K' (MessagePair M × D × (N₁ × N₂)) (Option C) (KdfCPAState N₁ N₂ K') where
  prefixOf := cpaQueryPrefix
  cacheOf := KdfCPAState.cache
  guard q st := st.ok && valid q.1.msg₀ q.1.msg₁ && validN₁ q.2.2.1 && validN₂ q.2.2.2 &&
    decide ((q.2.2.1, q.2.2.2) ∉ st.seen)
  onHit q st idx k' := (some (E.encrypt k' (q.1.select (decide (idx < j))) q.2.1 q.2.2.2),
    ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, st.cache⟩)
  onMiss q st idx k' := (some (E.encrypt k' (q.1.select (decide (idx < j))) q.2.1 q.2.2.2),
    ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, (q.2.2.1, k') :: st.cache⟩)
  onFail _ st := (none, ⟨false, st.seen, st.cache⟩)
  hHitCache _ _ _ _ := rfl
  hMissCache _ _ _ _ := rfl
  hFailCache _ _ := rfl

private theorem decide_lt_ite_eq_of_ne {a j : ℕ} (hne : a ≠ j) (bStar : Bool) :
    decide (a < j) = decide (a < if bStar then j + 1 else j) := by
  cases bStar with
  | false => rfl
  | true => simp [le_iff_lt_or_eq, hne]

private theorem decide_lt_ite_self (j : ℕ) (bStar : Bool) :
    decide (j < if bStar then j + 1 else j) = bStar := by
  cases bStar <;> simp

private def fillHybridCPAState (kStar : K') (st : HybridCPAState N₁ N₂ K') :
    KdfCPAState N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private theorem eval_cpaExperiment_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) (bStar : Bool) :
    ProbComp.eval (E.cpaExperiment sampleKey' valid validN₂
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) bStar) =
      (ProbOracleComp.runWith
        ((lazyCPASpec E valid validN₁ validN₂ (if bStar then j + 1 else j)).oracle
          (ProbComp.eval sampleKey'))
        A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  rw [NonceCipher.eval_cpaExperiment]
  have hperKey (kStar : K') :=
    runWith_slotReduction_eq (hybridCPASpec E valid validN₁ validN₂ sampleKey' j)
      (lazyCPASpec E valid validN₁ validN₂ (if bStar then j + 1 else j)) kStar
      (fillHybridCPAState kStar)
      (fun st single => single.1 = true ∧ SlotListCoupled j st.slots Prod.mk single.2 st.seen)
      (fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s))
      rfl (fun _ _ => rfl) (fun _ => rfl)
      (by
        rintro ⟨pair, d, n₁, n₂⟩ st ⟨ok_s, seen_s⟩ idx k' ⟨rfl, hseen⟩ _ _ hne
        exact ⟨⟨rfl, hseen.cons_ext _⟩, rfl, by simp [hybridCPASpec, lazyCPASpec,
          fillHybridCPAState, decide_lt_ite_eq_of_ne hne bStar]⟩)
      (by
        rintro ⟨pair, d, n₁, n₂⟩ st ⟨ok_s, seen_s⟩ ⟨rfl, hseen⟩ hcond hlook
        simp only [hybridCPASpec, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hfresh₂ : n₂ ∉ seen_s := hseen.not_mem_of_lookupSlot hlook hcond.2
        refine ⟨some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s),
          by simp [hybridCPASpec, NonceCipher.cpaOracle, hcond.1.1.1.2, hcond.1.2, hfresh₂],
          ⟨rfl, hseen.cons_both hlook n₂⟩, rfl, ?_⟩
        simp [hybridCPASpec, lazyCPASpec, fillHybridCPAState, decide_lt_ite_self])
      (by
        rintro ⟨pair, d, n₁, n₂⟩ st ⟨ok_s, seen_s⟩ ⟨rfl, hseen⟩ hcond hlook hlen
        simp only [hybridCPASpec, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hfresh₂ : n₂ ∉ seen_s := hseen.not_mem_of_length_eq hlen n₂
        refine ⟨some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s),
          by simp [hybridCPASpec, NonceCipher.cpaOracle, hcond.1.1.1.2, hcond.1.2, hfresh₂],
          ⟨rfl, hseen.cons_slot_target hlook hlen n₂⟩, rfl, ?_⟩
        simp [hybridCPASpec, lazyCPASpec, fillHybridCPAState, decide_lt_ite_self])
      (by
        rintro ⟨pair, d, n₁, n₂⟩ st ⟨ok_s, seen_s⟩ ⟨rfl, hseen⟩ _ hlook hne k'
        dsimp only [hybridCPASpec] at hne
        exact ⟨⟨rfl, hseen.cons_slot_other hlook (some k') _⟩, rfl, by simp [hybridCPASpec,
          lazyCPASpec, fillHybridCPAState, decide_lt_ite_eq_of_ne hne bStar]⟩)
      (by rintro _ _ ⟨_, _⟩ ⟨rfl, hseen⟩ _; exact ⟨⟨rfl, hseen⟩, rfl, rfl⟩)
      (fun guess st => st.ok && guess) (fun g s => s.1 && g) (fun guess st => st.ok && guess)
      (fun _ _ _ h _ => by simp [h.1, fillHybridCPAState])
      A ⟨true, [], []⟩ (true, []) ⟨rfl, .nil j Prod.mk⟩ rfl
  simp only [hybridCPAReduction, hybridCPASpec, fillHybridCPAState, List.map_nil] at hperKey ⊢
  simp_rw [hperKey, PMF.map]
  exact bind_runWith_preKey_eq_lazy
    (lazyCPASpec E valid validN₁ validN₂ (if bStar then j + 1 else j))
    (ProbComp.eval sampleKey') j (fun guess st => PMF.pure (st.ok && guess))
    (fun _ guess st => PMF.pure (st.ok && guess))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => PMF.bind_const _ _) A ⟨true, [], []⟩ (Nat.zero_le j)

private theorem eval_lazyCPAHybrid_endpoints [DecidableEq N₁] [DecidableEq N₂]
    [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (ProbOracleComp.runWith
      ((lazyCPASpec E valid validN₁ validN₂ 0).oracle (PMF.uniformOfFintype K'))
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ false A)) ∧
    (ProbOracleComp.runWith
      ((lazyCPASpec E valid validN₁ validN₂ q₁).oracle (PMF.uniformOfFintype K'))
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ true A)) := by
  have hwrap (b : Bool) (j : ℕ) (hbit : ∀ idx, idx < q₁ → decide (idx < j) = b) :
      (ProbOracleComp.runWith
        ((lazyCPASpec E valid validN₁ validN₂ j).oracle (PMF.uniformOfFintype K'))
        A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
      ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ b A)) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    have hEq := (eval_lazy_eq_kdfLoop (lazyCPASpec E valid validN₁ validN₂ j)
      (kdfCPASpec E valid validN₁ validN₂ b) (PMF.uniformOfFintype K')
      (memoize fun _ : N₁ => PMF.uniformOfFintype K')
      (fun guess st => PMF.pure (st.ok && guess)) (fun guess st => pure (st.ok && guess))
      id (fun _ => True) q₁ rfl rfl rfl rfl
      (fun cache n₁ h => by
        simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
          memoize_of_none (fun _ : N₁ => PMF.uniformOfFintype K') n₁ cache h)
      (fun _ _ idx _ _ hidx => by simp [lazyCPASpec, kdfCPASpec, hbit idx hidx])
      (fun _ st _ _ hlt => by simp [lazyCPASpec, kdfCPASpec, hbit st.cache.length hlt])
      (fun _ => none)
      (fun _ _ _ _ => ⟨by simp [ProbOracleComp.runWith_pure], fun _ _ => trivial⟩)
      hA ⟨true, [], []⟩ rfl).1
    rw [PMF.map_id] at hEq
    simpa only [PMF.map, Function.comp_def, kdfCPAReduction, kdfCPASpec] using hEq
  exact ⟨hwrap false 0 (fun _ _ => by simp), hwrap true q₁ (fun _ h => decide_eq_true h)⟩

/-- **Multi-prefix IND-CPA security reduction for `extendNonceCipher`**: for any adaptive adversary
`A` touching at most `q₁` distinct prefixes `n₁`, the IND-CPA advantage of `extendNonceCipher kdf E`
is at most the PRF advantage of `kdf` on both challenge bits (`kdfCPAReduction`) plus the sum over
the `q₁` discovery slots of the single-user IND-CPA advantages of `E` (`hybridCPAReduction`). -/
theorem cpaAdvantage_extendNonceCipher_le [Fintype K] [Nonempty K] [Fintype N₁] [DecidableEq N₁]
    [Fintype K'] [Nonempty K'] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (valid : M → M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {q₁ : ℕ} {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (extendNonceCipher kdf E).cpaAdvantage (ProbComp.uniform K) valid
        (validNoncePair validN₁ validN₂) A ≤
      PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
        PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
        ∑ j ∈ Finset.range q₁,
          E.cpaAdvantage sampleKey' valid validN₂
            (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) := by
  have hreal (b : Bool) :
      ProbComp.eval ((extendNonceCipher kdf E).cpaExperiment (ProbComp.uniform K) valid
        (validNoncePair validN₁ validN₂) A b) =
      ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ b A)) := by
    rw [NonceCipher.eval_cpaExperiment, PRF.eval_realExperiment, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun k =>
      (eval_run_kdfCPAReduction E valid validN₁ validN₂ b (kdf k) A).symm)
  let H (j : ℕ) : Game :=
    (ProbOracleComp.runWith
      ((lazyCPASpec E valid validN₁ validN₂ j).oracle (PMF.uniformOfFintype K'))
      A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess
  obtain ⟨hH0, hHq⟩ := eval_lazyCPAHybrid_endpoints E valid validN₁ validN₂ hA
  change H 0 = _ at hH0
  change H q₁ = _ at hHq
  have hstep (j : ℕ) :
      Game.advantage (H j) (H (j + 1)) =
        E.cpaAdvantage sampleKey' valid validN₂
          (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) := by
    simp only [NonceCipher.cpaAdvantage, eval_cpaExperiment_hybridCPAReduction, hSample,
      Bool.false_eq_true, ↓reduceIte, H]
  have hhyb : Game.advantage (H 0) (H q₁) ≤
      ∑ j ∈ Finset.range q₁,
        E.cpaAdvantage sampleKey' valid validN₂
          (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) :=
    (Game.advantage_hybrid_le_sum H q₁).trans (by simp [hstep])
  rw [NonceCipher.cpaAdvantage, hreal false, hreal true]
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ false A)))
    (H 0)
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A)))
  have htri2 := Game.advantage_triangle (H 0) (H q₁)
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A)))
  have hright : Game.advantage (H q₁)
      (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A))) =
      PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) := by
    rw [hHq, Game.advantage_comm]
  rw [hH0] at htri1
  rw [hright] at htri2
  calc Game.advantage _ _
      ≤ PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
          (PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
            Game.advantage (H 0) (H q₁)) := by
        refine htri1.trans (add_le_add le_rfl ?_)
        rw [← hH0]
        simpa only [add_comm] using htri2
    _ = PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
          PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
          Game.advantage (H 0) (H q₁) := (add_assoc _ _ _).symm
    _ ≤ _ := add_le_add le_rfl hhyb

/-! ### 4. Concrete finite IND-CPA non-vacuity witness -/

section NonVacuity

/-- One-time-pad `NonceCipher` on `Bool` with singleton nonce space `Unit`: every adversary makes
at most one admitted encryption query, so its IND-CPA advantage is identically `0`. -/
private def otpCipher : NonceCipher Bool Bool Unit Bool Unit where
  encrypt k m _ _ := xor m k
  decrypt k c _ _ := some (xor c k)

private theorem otpCipher_correct : otpCipher.Correct := by
  intro k m _ _
  cases k <;> cases m <;> rfl

private theorem runWith_otpCipher_of_mem_seen (k b ok : Bool) (seen : List Unit) (hseen : () ∈ seen)
    (prog : ProbOracleComp (fun _ : MessagePair Bool × Unit × Unit => Option Bool) Bool) :
    ProbOracleComp.runWith
        (fun q s => ProbComp.eval (otpCipher.cpaOracle (fun _ _ => true) (fun _ => true) k b q s))
        prog (ok, seen) =
      ProbOracleComp.runWith (fun _ s => PMF.pure (none, (false, s.2))) prog (ok, seen) := by
  induction prog using ProbOracleComp.induction generalizing ok seen with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r ok seen hseen)
  | query_bind q _ ih =>
    rcases q with ⟨_, _, ⟨⟩⟩
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, NonceCipher.cpaOracle,
      hseen, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind]
    exact ih none false seen hseen

private theorem cpaAdvantage_otpCipher_eq_zero
    (B : ProbOracleComp (fun _ : MessagePair Bool × Unit × Unit => Option Bool) Bool) :
    otpCipher.cpaAdvantage (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true) B = 0 := by
  have hgen : ∀ prog : ProbOracleComp (fun _ : MessagePair Bool × Unit × Unit => Option Bool) Bool,
      ((PMF.uniformOfFintype Bool).bind fun k =>
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval (otpCipher.cpaOracle (fun _ _ => true) (fun _ => true)
            k false q s)) prog (true, [])) =
      ((PMF.uniformOfFintype Bool).bind fun k =>
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval (otpCipher.cpaOracle (fun _ _ => true) (fun _ => true)
            k true q s)) prog (true, [])) := by
    intro prog
    induction prog using ProbOracleComp.induction with
    | pure _ => rfl
    | sample_bind _ _ ih =>
      simp only [ProbOracleComp.runWith_sample_bind]
      rw [PMF.bind_comm]
      symm
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun r => (ih r).symm)
    | query_bind q cont _ =>
      rcases q with ⟨pair, ⟨⟩, ⟨⟩⟩
      let tail (c : Bool) :=
        ProbOracleComp.runWith (fun _ s => PMF.pure (none, (false, s.2))) (cont (some c))
          (true, [()])
      have hside (b : Bool) :
          ((PMF.uniformOfFintype Bool).bind fun k =>
            ProbOracleComp.runWith
              (fun q' s => ProbComp.eval (otpCipher.cpaOracle (fun _ _ => true) (fun _ => true)
                k b q' s)) (ProbOracleComp.query (pair, (), ()) >>= cont) (true, [])) =
            (PMF.uniformOfFintype Bool).bind tail := by
        have hstep (k : Bool) :
            ProbOracleComp.runWith
              (fun q' s => ProbComp.eval (otpCipher.cpaOracle (fun _ _ => true) (fun _ => true)
                k b q' s)) (ProbOracleComp.query (pair, (), ()) >>= cont) (true, []) =
              tail (xor (pair.select b) k) := by
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            NonceCipher.cpaOracle, otpCipher, List.not_mem_nil, not_false_eq_true, decide_true,
            Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
          exact runWith_otpCipher_of_mem_seen k b true [()] List.mem_cons_self (cont _)
        simp_rw [hstep]
        let e : Bool ≃ Bool :=
          ⟨xor (pair.select b), xor (pair.select b),
            fun x => by cases pair.select b <;> cases x <;> rfl,
            fun x => by cases pair.select b <;> cases x <;> rfl⟩
        have hmap : (PMF.uniformOfFintype Bool).map e = PMF.uniformOfFintype Bool :=
          PMF.uniformOfFintype_map_equiv e
        conv_rhs => rw [← hmap, PMF.bind_map]
        rfl
      rw [hside false, hside true]
  have hexp :
      ProbComp.eval (otpCipher.cpaExperiment (ProbComp.uniform Bool) (fun _ _ => true)
        (fun _ => true) B false) =
      ProbComp.eval (otpCipher.cpaExperiment (ProbComp.uniform Bool) (fun _ _ => true)
        (fun _ => true) B true) := by
    simp only [NonceCipher.eval_cpaExperiment, ProbComp.eval_uniform]
    rw [← PMF.map_bind, ← PMF.map_bind, hgen B]
  rw [NonceCipher.cpaAdvantage, hexp, Game.advantage_self]

/-- Non-vacuity witness exercising `correct_extendNonceCipher`,
`PrefixBudgeted.of_queriesSatisfy_finset`, and `cpaAdvantage_extendNonceCipher_le` on the
one-time-pad cipher `otpCipher` over `Bool`, yielding an explicit upper bound of `0 < 1` for every
single-prefix adversary. -/
private example :
    let kdf : (Bool → Bool) → Bool → Bool := fun f n₁ => f n₁
    (extendNonceCipher kdf otpCipher).Correct ∧
    ∀ (A : ProbOracleComp (fun _ : MessagePair Bool × Unit × (Bool × Unit) => Option Bool) Bool),
      A.QueriesSatisfy (fun q => cpaQueryPrefix q ∈ ({false} : Finset Bool)) →
      let rhs :=
        PRF.advantage kdf (kdfCPAReduction otpCipher (fun _ _ => true) (fun _ => true)
            (fun _ => true) false A) +
          PRF.advantage kdf (kdfCPAReduction otpCipher (fun _ _ => true) (fun _ => true)
            (fun _ => true) true A) +
          ∑ j ∈ Finset.range 1,
            otpCipher.cpaAdvantage (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true)
              (hybridCPAReduction otpCipher (fun _ _ => true) (fun _ => true) (fun _ => true)
                (ProbComp.uniform Bool) j A)
      (extendNonceCipher kdf otpCipher).cpaAdvantage (ProbComp.uniform (Bool → Bool))
          (fun _ _ => true) (validNoncePair (fun _ => true) (fun _ => true)) A ≤ rhs ∧
        rhs < 1 := by
  intro kdf
  have hprf0 (D : PRF.Adversary Bool Bool) : PRF.advantage kdf D = 0 := by
    have heq :
        ProbComp.eval (PRF.realExperiment kdf D) = ProbComp.eval (PRF.idealExperiment D) := by
      simp [PRF.eval_realExperiment, PRF.eval_idealExperiment, kdf]
    rw [PRF.advantage, heq, Game.advantage_self]
  refine ⟨correct_extendNonceCipher otpCipher_correct, fun A hS => ?_⟩
  have hbud := PrefixBudgeted.of_queriesSatisfy_finset cpaQueryPrefix (fun _ => none)
    ({false} : Finset Bool) hS (fun _ _ _ h => by cases h)
  have hle := cpaAdvantage_extendNonceCipher_le kdf otpCipher (fun _ _ => true)
    (fun _ => true) (fun _ => true) (ProbComp.eval_uniform Bool) hbud
  refine ⟨hle, ?_⟩
  simp [hprf0, cpaAdvantage_otpCipher_eq_zero]

end NonVacuity

end Cslib.Crypto.Protocols.AEAD

