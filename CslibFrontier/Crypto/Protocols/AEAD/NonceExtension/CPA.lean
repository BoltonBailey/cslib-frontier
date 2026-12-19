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
import CslibFrontier.Probability.PMF.Bind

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

/-- Query bound for `kdfCPAReduction`: if `A` touches at most `q₁` distinct prefixes `n₁`, then
`kdfCPAReduction` makes at most `q₁` PRF queries. -/
theorem isQueryBounded_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (kdfCPAReduction E valid validN₁ validN₂ b A).IsQueryBounded q₁ := by
  exact isQueryBounded_kdfLoop cpaQueryPrefix (fun _ => none) KdfCPAState.ok KdfCPAState.cache
    (fun q st => st.ok && valid q.1.msg₀ q.1.msg₁ && validN₁ q.2.2.1 && validN₂ q.2.2.2 &&
      decide ((q.2.2.1, q.2.2.2) ∉ st.seen))
    (fun q st k' => (some (E.encrypt k' (q.1.select b) q.2.1 q.2.2.2),
      ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, st.cache⟩))
    (fun q st k' => (some (E.encrypt k' (q.1.select b) q.2.1 q.2.2.2),
      ⟨true, (q.2.2.1, q.2.2.2) :: st.seen, (q.2.2.1, k') :: st.cache⟩))
    (fun _ st => (none, ⟨false, st.seen, st.cache⟩))
    (kdfCPAHandler E valid validN₁ validN₂ b)
    (fun guess st => pure (st.ok && guess))
    (fun _ _ => rfl)
    (fun _ _ h => by simp only [Bool.and_eq_true] at h; exact h.1.1.1.1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => .pure _ _) (fun _ _ _ => .pure _ _)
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

private theorem kdfCPAHandler_step_inv [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (g : N₁ → K')
    (q : MessagePair M × D × (N₁ × N₂)) (st : KdfCPAState N₁ N₂ K')
    (hinv : ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁) :
    (∀ a st',
      (a, st') ∈ (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfCPAHandler E valid validN₁ validN₂ b q st)).support →
      ∀ n₁ k', st'.cache.lookup n₁ = some k' → k' = g n₁) ∧
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfCPAHandler E valid validN₁ validN₂ b q st)).map (fun (a, st') => (a, st'.ok, st'.seen)) =
      ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
        (validNoncePair validN₁ validN₂) () b q (st.ok, st.seen)) := by
  rcases q with ⟨pair, d, n₁, n₂⟩
  unfold kdfCPAHandler NonceCipher.cpaOracle
  dsimp only [validNoncePair, extendNonceCipher]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) = true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', ↓reduceIte]
    cases hlook : st.cache.lookup n₁ with
    | some k' =>
      rw [hinv n₁ k' hlook]
      simp only [OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, PMF.pure_map]
      exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩
    | none =>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
        ProbComp.eval_pure, PMF.monad_map_eq_map, PMF.pure_map, PMF.mem_support_pure_iff]
      exact ⟨fun _ _ heq => by cases heq; exact lookup_cons_eq_g hinv, trivial⟩
  · have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) ≠ true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, PMF.pure_map]
    exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩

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
  have hrun := eval_run_interpret_deterministic g (kdfCPAHandler E valid validN₁ validN₂ b) A
    ⟨true, [], []⟩
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q st => OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfCPAHandler E valid validN₁ validN₂ b q st))
    (fun q st => ProbComp.eval
      ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
        (validNoncePair validN₁ validN₂) () b q st))
    (fun st => (st.ok, st.seen))
    (fun st => ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁)
    (fun q st h => (kdfCPAHandler_step_inv E valid validN₁ validN₂ b g q st h).1)
    (fun q st h => (kdfCPAHandler_step_inv E valid validN₁ validN₂ b g q st h).2)
    A ⟨true, [], []⟩ (by simp)
  simp only [kdfCPAReduction, OracleComp.interpret_bind, OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hrun]
  rw [← PMF.bind_pure_comp, ← hsim, PMF.bind_map]
  rfl

private noncomputable def lazyCPAHybridOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') PMF (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (idx, k') =>
        PMF.pure (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        let idx := st.cache.length
        keyLaw.map fun k' =>
          (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.cache⟩)

private noncomputable def preKeyCPAHybridOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K') (bStar : Bool)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') PMF (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      let bitOf (idx : ℕ) : Bool := if idx = j then bStar else decide (idx < j)
      match lookupSlot st.cache n₁ with
      | some (idx, k') =>
        PMF.pure (some (E.encrypt k' (pair.select (bitOf idx)) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        let idx := st.cache.length
        if idx = j then
          PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, kStar) :: st.cache⟩)
        else
          keyLaw.map fun k' =>
            (some (E.encrypt k' (pair.select (bitOf idx)) d n₂),
              ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.cache⟩)

private theorem bitOf_eq_decide (j : ℕ) (bStar : Bool) (idx : ℕ) :
    (if idx = j then bStar else decide (idx < j)) =
      decide (idx < if bStar then j + 1 else j) := by
  cases bStar with
  | false => by_cases h : idx = j <;> simp [h]
  | true => by_cases h : idx = j <;> simp [h, le_iff_lt_or_eq]

private theorem decide_lt_ite_eq_of_ne {a j : ℕ} (hne : a ≠ j) (bStar : Bool) :
    decide (a < j) = decide (a < if bStar then j + 1 else j) := by
  cases bStar with
  | false => rfl
  | true => simp [le_iff_lt_or_eq, hne]

private theorem decide_lt_ite_self (j : ℕ) (bStar : Bool) :
    decide (j < if bStar then j + 1 else j) = bStar := by
  cases bStar <;> simp

private theorem runWith_preKeyCPA_eq_of_gt [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K') (bStar : Bool)
    (prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool)
    (st : KdfCPAState N₁ N₂ K') (hgt : j < st.cache.length) :
    ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ keyLaw j kStar bStar) prog st =
      ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ keyLaw (if bStar then j + 1 else j))
        prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hgt)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨pair, d, n₁, n₂⟩
    conv_lhs => arg 1; unfold preKeyCPAHybridOracle
    conv_rhs => arg 1; unfold lazyCPAHybridOracle
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache n₁ with
      | some val =>
        rcases val with ⟨idx, k'⟩
        simp only [bitOf_eq_decide, PMF.pure_bind]
        exact ih _ _ hgt
      | none =>
        have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
        simp only [hne, ↓reduceIte, decide_lt_ite_eq_of_ne hne bStar, PMF.bind_map,
          Function.comp_def]
        exact congrArg (PMF.bind keyLaw) (funext fun k' =>
          ih _ ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩ (Nat.lt_succ_of_lt hgt))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hgt

private theorem bind_preKeyCPA_eq_lazyCPA [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (bStar : Bool)
    (prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool)
    (st : KdfCPAState N₁ N₂ K') (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar =>
      ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ keyLaw j kStar bStar) prog st) =
    ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ keyLaw (if bStar then j + 1 else j))
      prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hle)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨pair, d, n₁, n₂⟩
    conv_lhs => arg 2; ext kStar; arg 1; unfold preKeyCPAHybridOracle
    conv_rhs => arg 1; unfold lazyCPAHybridOracle
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache n₁ with
      | some val =>
        rcases val with ⟨idx, k'⟩
        simp only [bitOf_eq_decide, PMF.pure_bind]
        exact ih _ _ hle
      | none =>
        by_cases heq : st.cache.length = j
        · simp only [heq, ↓reduceIte, decide_lt_ite_self, PMF.pure_bind, PMF.bind_map,
            Function.comp_def]
          refine congrArg (PMF.bind keyLaw) (funext fun kStar => ?_)
          exact runWith_preKeyCPA_eq_of_gt E valid validN₁ validN₂ keyLaw j kStar bStar _
            ⟨true, (n₁, n₂) :: st.seen, (n₁, kStar) :: st.cache⟩ (by simp [heq])
        · have hlt : st.cache.length < j := Nat.lt_of_le_of_ne hle heq
          simp only [heq, ↓reduceIte, decide_lt_ite_eq_of_ne heq bStar, PMF.bind_map,
            Function.comp_def]
          rw [PMF.bind_comm]
          exact congrArg (PMF.bind keyLaw) (funext fun k' =>
            ih _ ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩ hlt)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hle

private def fillHybridCPAState (kStar : K') (st : HybridCPAState N₁ N₂ K') :
    KdfCPAState N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private def HybridCPACoupling [DecidableEq N₁] (j : ℕ)
    (st : HybridCPAState N₁ N₂ K') (single : Bool × List N₂) : Prop :=
  single.1 = true ∧
  (∀ n₁ idx optK, lookupSlot st.slots n₁ = some (idx, optK) → (optK = none ↔ idx = j)) ∧
  (∀ n₂, n₂ ∈ single.2 → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧ (n₁, n₂) ∈ st.seen)

private theorem hybridCPA_step_existing [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K') (bStar : Bool)
    (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂)
    (st : HybridCPAState N₁ N₂ K') (seen_s : List N₂)
    (hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    {idx : ℕ} {optK : Option K'} (hlook : lookupSlot st.slots n₁ = some (idx, optK)) :
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let step := (ProbOracleComp.runWith oSingle
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j (pair, d, (n₁, n₂)) st)
      (true, seen_s)).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → HybridCPACoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
      preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
        (pair, d, (n₁, n₂)) (fillHybridCPAState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook]
  cases optK with
  | none =>
    have hidx : idx = j := (hnone n₁ idx none hlook).mp rfl
    subst hidx
    have hfresh₂ : n₂ ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', hpair⟩ := hseen n₂ hm
      exact hparts.2 ((lookupSlot_inj hlook hn₁').1 ▸ hpair)
    have hcpa : ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar (pair, d, n₂) (true, seen_s)) =
        PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s)) := by
      simp [NonceCipher.cpaOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hcpa, PMF.pure_map,
      Prod.map_apply, id_eq, PMF.mem_support_pure_iff, Option.map_some, Option.getD_none,
      ↓reduceIte]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · exact ⟨n₁, hlook, List.mem_cons_self⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
      exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
  | some k' =>
    have hne : idx ≠ j := fun heq => by cases (hnone n₁ idx (some k') hlook).mpr heq
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Option.map_some, Option.getD_some, hne, ↓reduceIte]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_⟩
    obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
    exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩

private theorem hybridCPA_step_fresh [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K') (bStar : Bool)
    (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂)
    (st : HybridCPAState N₁ N₂ K') (seen_s : List N₂)
    (hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlook : lookupSlot st.slots n₁ = none) :
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let step := (ProbOracleComp.runWith oSingle
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j (pair, d, (n₁, n₂)) st)
      (true, seen_s)).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → HybridCPACoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
      preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
        (pair, d, (n₁, n₂)) (fillHybridCPAState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook, Option.map_none, List.length_map]
  by_cases hidx : st.slots.length = j
  · have hfresh₂ : n₂ ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', _⟩ := hseen n₂ hm
      have hlt := lookupSlot_lt hn₁'
      omega
    have hcpa : ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar (pair, d, n₂) (true, seen_s)) =
        PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s)) := by
      simp [NonceCipher.cpaOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      hcpa, PMF.pure_map, Prod.map_apply, id_eq, PMF.mem_support_pure_iff, List.map_cons,
      Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, lookupSlot_cons_none_iff hnone (by simp [hidx]), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · exact ⟨n₁, hidx ▸ lookupSlot_cons_self n₁ none st.slots, List.mem_cons_self⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
      exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
  · simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map]
    refine ⟨fun _ _ hmem => ?_, ?_⟩
    · obtain ⟨k', -, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      rw [PMF.mem_support_pure_iff] at heq
      cases heq
      refine ⟨rfl, lookupSlot_cons_none_iff hnone (by simp [hidx]), fun x hx => ?_⟩
      obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
      exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rw [PMF.map]
      simp only [List.map_cons, Option.getD_some, Function.comp_def]

private theorem hybridCPA_step [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K') (bStar : Bool)
    (q : MessagePair M × D × (N₁ × N₂)) (s : HybridCPAState N₁ N₂ K' × (Bool × List N₂))
    (hs : HybridCPACoupling j s.1 s.2) :
    let oSingle := fun q' s' => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q' s')
    let joint := (ProbOracleComp.runWith oSingle
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q s.1) s.2).map
      fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ joint.support → HybridCPACoupling j s'.1 s'.2) ∧
    joint.map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
      preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
        q (fillHybridCPAState kStar s.1) := by
  rcases q with ⟨pair, d, n₁, n₂⟩
  rcases s with ⟨st, ok_s, seen_s⟩
  rcases hs with ⟨rfl, hnone, hseen⟩
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · cases hlook : lookupSlot st.slots n₁ with
    | some _ =>
      exact hybridCPA_step_existing E valid validN₁ validN₂ sampleKey' j kStar bStar pair d
        n₁ n₂ st seen_s hcond hnone hseen hlook
    | none =>
      exact hybridCPA_step_fresh E valid validN₁ validN₂ sampleKey' j kStar bStar pair d
        n₁ n₂ st seen_s hcond hnone hseen hlook
  · dsimp only [hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨fun _ _ heq => by cases heq; exact ⟨rfl, hnone, hseen⟩, trivial⟩

private theorem eval_cpaExperiment_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) (bStar : Bool) :
    ProbComp.eval (E.cpaExperiment sampleKey' valid validN₂
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) bStar) =
      (ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey')
          (if bStar then j + 1 else j))
        A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  rw [NonceCipher.eval_cpaExperiment]
  have hperKey (kStar : K') :
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s))
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) (true, [])).map
          (fun (guess, ok_s, _) => ok_s && guess) =
      (ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar)
        A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let joint (q : MessagePair M × D × (N₁ × N₂))
        (s : HybridCPAState N₁ N₂ K' × (Bool × List N₂)) :=
      (ProbOracleComp.runWith oSingle
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q s.1) s.2).map
        fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    have hstep := hybridCPA_step E valid validN₁ validN₂ sampleKey' j kStar bStar
    have hinit : HybridCPACoupling (N₁ := N₁) (N₂ := N₂) (K' := K') j ⟨true, [], []⟩ (true, []) :=
      ⟨rfl, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_map_state_of_invariant joint
      (preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar)
      (fun s => fillHybridCPAState kStar s.1) (fun s => HybridCPACoupling j s.1 s.2)
      (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2) A
      (⟨true, [], []⟩, (true, [])) hinit
    have hinv_end : ∀ res ∈ (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).support,
        res.2.2.1 = true := fun res hres =>
      (ProbOracleComp.runWith_invariant joint (fun s => HybridCPACoupling j s.1 s.2)
        (fun q s hs => (hstep q s hs).1) A (⟨true, [], []⟩, (true, [])) hinit res.1 res.2 hres).1
    simp only [hybridCPAReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_run_interpret]
    change (((ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).map
        fun ⟨guess, st, s₂⟩ => ((guess, st), s₂)).bind
        fun ⟨⟨guess, st⟩, s₂⟩ => PMF.pure (st.ok && guess, s₂)).map
        (fun (g, ok_s, _) => ok_s && g) = _
    rw [PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_def, PMF.pure_map]
    have heq : (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).bind
        (fun res => PMF.pure (res.2.2.1 && (res.2.1.ok && res.1))) =
      (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).map
        (fun res => (fillHybridCPAState kStar res.2.1).ok && res.1) := by
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
      simp [hinv_end res hres, fillHybridCPAState]
    simp only [fillHybridCPAState, List.map_nil] at hsim
    rw [heq, ← hsim, PMF.map_comp]
    rfl
  simp_rw [hperKey, ← PMF.map_bind]
  rw [bind_preKeyCPA_eq_lazyCPA E valid validN₁ validN₂ (ProbComp.eval sampleKey') j bStar A
    ⟨true, [], []⟩ (Nat.zero_le j)]

private theorem decide_lt_eq_of_endpoint {b : Bool} {idx j : ℕ}
    (hj : if b then True else j = 0) (hlt : b = true → idx < j) :
    decide (idx < j) = b := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hj
    subst hj
    simp
  | true => exact decide_eq_true (hlt rfl)

private theorem eval_lazyCPAHybrid_step_eq [DecidableEq N₁] [DecidableEq N₂]
    [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (j : ℕ) (hj : if b then True else j = 0)
    (q : MessagePair M × D × (N₁ × N₂)) (cont : Option C →
      ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool)
    (st : KdfCPAState N₁ N₂ K')
    (hstep : ∀ r st',
      (st'.ok = true →
        (st.ok = true ∧ q.2.2.1 ∈ st.cache.map Prod.fst ∧ st'.cache = st.cache) ∨
        ∃ k', st.ok = true ∧ lookupSlot st.cache q.2.2.1 = none ∧
          st'.cache = (q.2.2.1, k') :: st.cache) →
      (ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
        (cont r) st').map (fun (guess, s) => s.ok && guess) =
      (ProbOracleComp.runWith
        (fun q' (s : KdfCPAState N₁ N₂ K' × List (N₁ × K')) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfCPAHandler E valid validN₁ validN₂ b q' s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        (cont r) (st', st'.cache)).map (fun (guess, s₁, _) => s₁.ok && guess))
    (hboundHit : st.ok = true → b = true → st.cache.length ≤ j)
    (hboundMiss : st.ok = true → lookupSlot st.cache q.2.2.1 = none → b = true →
      st.cache.length < j) :
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
      (ProbOracleComp.query q >>= cont) st).map (fun (guess, st') => st'.ok && guess) =
    (ProbOracleComp.runWith
      (fun q' (s : KdfCPAState N₁ N₂ K' × List (N₁ × K')) =>
        (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
          (kdfCPAHandler E valid validN₁ validN₂ b q' s.1) s.2).map
          fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
      (ProbOracleComp.query q >>= cont) (st, st.cache)).map
        (fun (guess, s₁, _) => s₁.ok && guess) := by
  rcases q with ⟨pair, d, n₁, n₂⟩
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, PMF.map_bind, PMF.map_bind]
  conv_lhs => arg 1; unfold lazyCPAHybridOracle
  conv_rhs => arg 1; unfold kdfCPAHandler
  dsimp only
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · have hok : st.ok = true := by
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1.1.1.1
    simp only [hcond, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
    cases hlook : lookupSlot st.cache n₁ with
    | some val =>
      rcases val with ⟨idx, k'⟩
      have hbit : decide (idx < j) = b :=
        decide_lt_eq_of_endpoint hj fun hb => (lookupSlot_lt hlook).trans_le (hboundHit hok hb)
      simp only [Option.map_some, hbit, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      exact hstep _ _ fun _ => Or.inl ⟨hok, mem_fst_of_lookupSlot_eq_some hlook, rfl⟩
    | none =>
      have hbit : decide (st.cache.length < j) = b :=
        decide_lt_eq_of_endpoint hj fun hb => hboundMiss hok hlook hb
      have hlookM : st.cache.lookup n₁ = none := by
        rw [← lookupSlot_snd_eq_lookup, hlook]
        rfl
      simp only [Option.map_none, hbit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
        Prod.map_apply, id_eq, Function.comp_def]
      refine congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k' => ?_)
      exact hstep _ _ fun _ => Or.inr ⟨k', hok, hlook, rfl⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind]
    exact hstep _ _ fun h => Bool.noConfusion h

private theorem eval_lazyCPAHybrid_eq_kdf [DecidableEq N₁] [DecidableEq N₂]
    [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (j : ℕ) (hj : if b then True else j = 0)
    {seen : List N₁} {budget : ℕ}
    {prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hbud : PrefixBudgeted cpaQueryPrefix (fun _ => none) seen budget prog)
    (st : KdfCPAState N₁ N₂ K')
    (hinv : st.ok = true → (∀ p ∈ seen, p ∈ st.cache.map Prod.fst) ∧
      (b = true → st.cache.length + budget ≤ j)) :
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
      prog st).map (fun (guess, st') => st'.ok && guess) =
    (ProbOracleComp.runWith
      (fun q (s : KdfCPAState N₁ N₂ K' × List (N₁ × K')) =>
        (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
          (kdfCPAHandler E valid validN₁ validN₂ b q s.1) s.2).map
          fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
      prog (st, st.cache)).map (fun (guess, s₁, _) => s₁.ok && guess) := by
  induction hbud generalizing st with
  | pureSeen _ => simp [ProbOracleComp.runWith_pure]
  | pureFresh => simp [ProbOracleComp.runWith_pure]
  | sample _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hinv)
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    refine eval_lazyCPAHybrid_step_eq E valid validN₁ validN₂ b j hj q _ st
      (fun r st' htr => ih r st' fun hok' => ?_)
      (fun hok hb => by have := (hinv hok).2 hb; omega)
      (fun hok hnone _ => absurd hnone (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 _ hmem)))
    rcases htr hok' with ⟨hok, _, hcache⟩ | ⟨_, hok, hnone, _⟩
    · rw [hcache]
      exact hinv hok
    · exact absurd hnone (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 _ hmem))
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    refine eval_lazyCPAHybrid_step_eq E valid validN₁ validN₂ b j hj q _ st
      (fun r st' htr => ih r st' fun hok' => ?_)
      (fun hok hb => by have := (hinv hok).2 hb; omega)
      (fun hok _ hb => by have := (hinv hok).2 hb; omega)
    rcases htr hok' with ⟨hok, hmemQ, hcache⟩ | ⟨k', hok, _, hcache⟩
    · refine ⟨fun p hp => ?_, fun hb => by rw [hcache]; have := (hinv hok).2 hb; omega⟩
      rw [hcache]
      rcases List.mem_cons.mp hp with rfl | htail
      · exact hmemQ
      · exact (hinv hok).1 p htail
    · refine ⟨fun p hp => ?_, fun hb => by rw [hcache]; have := (hinv hok).2 hb; simp; omega⟩
      rw [hcache]
      rcases List.mem_cons.mp hp with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((hinv hok).1 p htail)

private theorem eval_lazyCPAHybrid_endpoints [DecidableEq N₁] [DecidableEq N₂]
    [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') 0)
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ false A)) ∧
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') q₁)
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ true A)) := by
  have hwrap (b : Bool) (j : ℕ) (hj : if b then True else j = 0)
      (hle : b = true → q₁ ≤ j) :
      (ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
        A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
      ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ b A)) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [kdfCPAReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp, PMF.bind_map]
    dsimp only [StateT.run]
    simpa only [PMF.map, Function.comp_def] using
      eval_lazyCPAHybrid_eq_kdf E valid validN₁ validN₂ b j hj hA ⟨true, [], []⟩
        (fun _ => ⟨by simp, fun hb => by simpa using hle hb⟩)
  exact ⟨hwrap false 0 rfl (by simp), hwrap true q₁ trivial (fun _ => le_rfl)⟩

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
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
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

