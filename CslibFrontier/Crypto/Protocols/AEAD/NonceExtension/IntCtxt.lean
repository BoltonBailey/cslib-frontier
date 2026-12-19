/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind

/-!
# Multi-prefix INT-CTXT reduction for subkey-derivation nonce extension

This module proves concrete nonce-based ciphertext-integrity (`INT-CTXT`, [BonehShoup2023],
Section 9.5, Attack Game 9.3, printed p. 379) security of `extendNonceCipher kdf E` over
`Cslib.Crypto.NonceCipher` on top of `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic`,
leaving direct Turing-machine encodings and strict oracle-PPT certificates to
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime`.

For any adaptive adversary `A` touching at most `q₁` distinct prefixes `n₁` across its encryption
queries and candidate forgery (`PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A`):
* `kdfIntCtxtReduction` makes at most `q₁` PRF queries (`isQueryBounded_kdfIntCtxtReduction`) by
  caching derived subkeys across encryption queries and final forgery verification.
* `slotIntCtxtReduction` makes at most `Q` single-user encryption queries when `A` makes at most
  `Q` queries (`isQueryBounded_slotIntCtxtReduction`), guessing the forgery prefix's discovery slot
  `j` (including the fresh-prefix case where the forgery's prefix was never encrypted).
* `intCtxtAdvantage_extendNonceCipher_le` bounds `(extendNonceCipher kdf E).intCtxtAdvantage` by
  the PRF advantage of `kdfIntCtxtReduction` plus the sum over `j ∈ Finset.range q₁` of the
  single-user `E.intCtxtAdvantage` of `slotIntCtxtReduction`.

A concrete finite non-vacuity witness instantiates `PrefixBudgeted.of_queriesSatisfy_finset`
(with `S = {false}`, `S.card = 1`) and `intCtxtAdvantage_extendNonceCipher_le` on a one-time MAC
cipher over `Bool`, proving an explicit upper bound of at most `1 / 2 < 1`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.kdfIntCtxtReduction`: PRF distinguisher reducing INT-CTXT of
  `extendNonceCipher kdf E` to PRF security of `kdf`.
* `Cslib.Crypto.Protocols.AEAD.slotIntCtxtReduction`: single-user INT-CTXT reduction at prefix
  discovery slot `j`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.isQueryBounded_kdfIntCtxtReduction`: `q₁`-query PRF budget for
  `kdfIntCtxtReduction`.
* `Cslib.Crypto.Protocols.AEAD.isQueryBounded_slotIntCtxtReduction`: `Q`-query preservation for
  `slotIntCtxtReduction`.
* `Cslib.Crypto.Protocols.AEAD.intCtxtAdvantage_extendNonceCipher_le`: explicit multi-prefix
  INT-CTXT security reduction for `extendNonceCipher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.5 (Attack Game 9.3 and Definition 9.8, printed p. 379).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Probability NonceExtension.Internal
open scoped NNReal ENNReal

variable {K K' M D C N₁ N₂ : Type}

/-! ### 1. Internal states, handlers, and finishers (consumed by `PolyTime`) -/

namespace NonceExtension.Internal

/-- State of the KDF-to-INT-CTXT PRF distinguisher `kdfIntCtxtReduction`. -/
structure KdfIntCtxtState (C D N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.intCtxtOracle`. -/
  ok : Bool
  /-- Seen full encryption nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Admitted encryption reply log `(ct, ad, (n₁, n₂))`. -/
  log : List (NonceCipher.Forgery C D (N₁ × N₂))
  /-- Memoized prefix-to-subkey map `(n₁, k')`. -/
  cache : List (N₁ × K')
  deriving DecidableEq

/-- Stateful encryption handler for `kdfIntCtxtReduction`: queries the external PRF oracle at most
once per distinct prefix `n₁`. -/
@[expose] def kdfIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') (ProbOracleComp (fun _ : N₁ => K')) (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match st.cache.lookup n₁ with
      | some k' =>
        let c := E.encrypt k' q.msg q.ad n₂
        pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        (fun k' =>
          let c := E.encrypt k' q.msg q.ad n₂
          (some c,
            ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') n₁
    else
      pure (none, ⟨false, st.seen, st.log, st.cache⟩)

/-- Final forgery-verification step of `kdfIntCtxtReduction`. -/
@[expose] def kdfIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : ProbOracleComp (fun _ : N₁ => K') Bool :=
  match out with
  | none => pure false
  | some f =>
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) then
      match st.cache.lookup f.nonce.1 with
      | some k' => pure (E.decrypt k' f.ct f.ad f.nonce.2).isSome
      | none =>
        (fun k' => (E.decrypt k' f.ct f.ad f.nonce.2).isSome) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') f.nonce.1
    else
      pure false

/-- State of the single-user INT-CTXT slot reduction `slotIntCtxtReduction`. -/
structure SlotIntCtxtState (C D N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.intCtxtOracle`. -/
  ok : Bool
  /-- Seen full encryption nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Admitted encryption reply log `(ct, ad, (n₁, n₂))`. -/
  log : List (NonceCipher.Forgery C D (N₁ × N₂))
  /-- Discovered prefix slots `(n₁, optKey)` prepended in discovery order (`none` at slot `j`). -/
  slots : List (N₁ × Option K')
  deriving DecidableEq

/-- Stateful encryption handler for `slotIntCtxtReduction` at slot `j`. -/
@[expose] def slotIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (SlotIntCtxtState C D N₁ N₂ K')
      (ProbOracleComp (fun _ : NonceCipher.EncQuery M D N₂ => Option C)) (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.slots n₁ with
      | some (_, some k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.slots⟩)
      | some (_, none) =>
        (fun reply =>
          match reply with
          | some c => (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.slots⟩)
          | none => (none, ⟨false, st.seen, st.log, st.slots⟩)) <$>
          ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D N₂ => Option C)
            ⟨q.msg, q.ad, n₂⟩
      | none =>
        if st.slots.length = j then
          (fun reply =>
            match reply with
            | some c =>
              (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log,
                (n₁, none) :: st.slots⟩)
            | none => (none, ⟨false, st.seen, st.log, st.slots⟩)) <$>
            ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D N₂ => Option C)
              ⟨q.msg, q.ad, n₂⟩
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          let c := E.encrypt k' q.msg q.ad n₂
          return (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log,
            (n₁, some k') :: st.slots⟩)
    else
      pure (none, ⟨false, st.seen, st.log, st.slots⟩)

/-- Candidate-forgery projection for `slotIntCtxtReduction` at slot `j`: emits
`some ⟨c*, d*, n₂*⟩` iff `A`'s candidate forgery is admissible, fresh, and targets discovery slot
`j`. -/
@[expose] def slotIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (j : ℕ)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂))) (st : SlotIntCtxtState C D N₁ N₂ K') :
    Option (NonceCipher.Forgery C D N₂) :=
  match out with
  | none => none
  | some f =>
    let targetIdx :=
      match lookupSlot st.slots f.nonce.1 with
      | some (idx, _) => idx
      | none => st.slots.length
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) &&
        decide (targetIdx = j) then
      some ⟨f.ct, f.ad, f.nonce.2⟩
    else
      none

end NonceExtension.Internal

/-! ### 2. Explicit reductions and query bounds -/

/-- PRF distinguisher reducing INT-CTXT of `extendNonceCipher kdf E` to PRF security of `kdf`.
Caches derived subkeys across encryption queries and the final forgery verification. -/
@[expose] def kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbOracleComp (fun _ : N₁ => K') Bool := do
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (kdfIntCtxtHandler E validMsg validN₁ validN₂))
      A).run ⟨true, [], [], []⟩
  kdfIntCtxtFinish E validN₁ validN₂ out st

/-- Query bound for `kdfIntCtxtReduction`: if `A` touches at most `q₁` distinct prefixes across its
encryption queries and candidate forgery, then `kdfIntCtxtReduction` makes at most `q₁` PRF queries.
-/
theorem isQueryBounded_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (kdfIntCtxtReduction E validMsg validN₁ validN₂ A).IsQueryBounded q₁ := by
  refine isQueryBounded_kdfLoop encQueryPrefix forgeryPrefix KdfIntCtxtState.ok
    KdfIntCtxtState.cache
    (fun q st => st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen))
    (fun q st k' =>
      let c := E.encrypt k' q.msg q.ad q.nonce.2
      (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
        ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.cache⟩))
    (fun q st k' =>
      let c := E.encrypt k' q.msg q.ad q.nonce.2
      (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
        ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩))
    (fun _ st => (none, ⟨false, st.seen, st.log, st.cache⟩))
    (kdfIntCtxtHandler E validMsg validN₁ validN₂)
    (kdfIntCtxtFinish E validN₁ validN₂)
    (fun _ _ => rfl)
    (fun _ _ h => by simp only [Bool.and_eq_true] at h; exact h.1.1.1.1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun a st seen budget ha hinv => by
      cases a with
      | none => exact .pure _ _
      | some f =>
        dsimp only [kdfIntCtxtFinish]
        split_ifs with hcond
        · have hok : st.ok = true := by
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1.1.1
          cases hlook : st.cache.lookup f.nonce.1 with
          | none =>
            exact absurd hlook (lookup_ne_none_of_mem_fst (hinv hok f.nonce.1 (ha _ rfl)))
          | some _ => exact .pure _ _
        · exact .pure _ _)
    (fun a st budget => by
      cases a with
      | none => exact .pure _ _
      | some f =>
        dsimp only [kdfIntCtxtFinish]
        split_ifs
        · cases st.cache.lookup f.nonce.1 with
          | some _ => exact .pure _ _
          | none =>
            exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)).mono (Nat.le_add_left 1 budget)
        · exact .pure _ _)
    hA ⟨true, [], [], []⟩ (by simp)

/-- Single-user INT-CTXT reduction at prefix discovery slot `j`: routes queries on the `j`-th
distinct prefix encountered to the single-user `E` encryption oracle, simulates all other prefixes
with local keys from `sampleKey'`, and emits the projected candidate forgery via
`slotIntCtxtFinish`. -/
@[expose] def slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D N₂ => Option C)
      (Option (NonceCipher.Forgery C D N₂)) := do
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j))
      A).run ⟨true, [], [], []⟩
  return slotIntCtxtFinish validN₁ validN₂ j out st

/-- Query preservation for `slotIntCtxtReduction`: each encryption query of `A` triggers at most
one query to the single-user `E` encryption oracle. -/
theorem isQueryBounded_slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) {Q : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hQ : A.IsQueryBounded Q) :
    (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) ?_ hQ
    (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K')).bind_pure
  intro q st
  exact isQueryBounded_slotHandler_step
    (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen))
    st.slots q.nonce.1 j (⟨q.msg, q.ad, q.nonce.2⟩ : NonceCipher.EncQuery M D N₂) sampleKey'
      _ _ _ _ _

/-! ### 3. Simulation equivalences and slot decomposition -/

private theorem kdfIntCtxtHandler_step_inv [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (g : N₁ → K') (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K')
    (hinv : ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁) :
    (∀ a st',
      (a, st') ∈ (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)).support →
      ∀ n₁ k', st'.cache.lookup n₁ = some k' → k' = g n₁) ∧
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)).map
        (fun (a, st') =>
          (a, (⟨st'.ok, st'.seen, st'.log⟩ : NonceCipher.IntCtxtState C D (N₁ × N₂)))) =
      ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle validMsg
        (validNoncePair validN₁ validN₂) () q ⟨st.ok, st.seen, st.log⟩) := by
  unfold kdfIntCtxtHandler NonceCipher.intCtxtOracle
  dsimp only [validNoncePair, extendNonceCipher]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) = true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', ↓reduceIte]
    cases hlook : st.cache.lookup q.nonce.1 with
    | some k' =>
      rw [hinv q.nonce.1 k' hlook]
      simp only [OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, PMF.pure_map]
      exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩
    | none =>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
        ProbComp.eval_pure, PMF.monad_map_eq_map, PMF.pure_map, PMF.mem_support_pure_iff]
      exact ⟨fun _ _ heq => by cases heq; exact lookup_cons_eq_g hinv, trivial⟩
  · have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) ≠ true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, PMF.pure_map]
    exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩

private theorem eval_run_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (g : N₁ → K')
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfIntCtxtReduction E validMsg validN₁ validN₂ A) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle validMsg
            (validNoncePair validN₁ validN₂) () q st))
        A ⟨true, [], []⟩).map fun (out, st) =>
          (extendNonceCipher (fun (_ : Unit) => g) E).intCtxtWins
            (validNoncePair validN₁ validN₂) () out st := by
  let inv : KdfIntCtxtState C D N₁ N₂ K' → Prop :=
    fun st => ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁
  let proj : KdfIntCtxtState C D N₁ N₂ K' → NonceCipher.IntCtxtState C D (N₁ × N₂) :=
    fun st => ⟨st.ok, st.seen, st.log⟩
  let step := fun q st => OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
    (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)
  have hrun := eval_run_interpret_deterministic g (kdfIntCtxtHandler E validMsg validN₁ validN₂)
    A ⟨true, [], [], []⟩
  have hsim := ProbOracleComp.runWith_map_state_of_invariant step
    (fun q st => ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle
      validMsg (validNoncePair validN₁ validN₂) () q st))
    proj inv
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).1)
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).2)
    A ⟨true, [], [], []⟩ (by simp [inv])
  simp only [kdfIntCtxtReduction, OracleComp.interpret_bind, PMF.monad_bind_eq_bind, hrun]
  rw [← hsim, PMF.map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ hmem => ?_
  have hinv_st := ProbOracleComp.runWith_invariant step inv
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).1) A
    ⟨true, [], [], []⟩ (by simp [inv]) out st hmem
  cases out with
  | none => simp [kdfIntCtxtFinish, OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
  | some f =>
    dsimp only [Function.comp_def, proj, kdfIntCtxtFinish, NonceCipher.intCtxtWins, validNoncePair,
      extendNonceCipher]
    by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
          decide (f ∉ st.log)) = true := by simpa [Bool.and_assoc] using hc
      simp only [hc, ↓reduceIte, hc', Bool.true_and]
      cases hlook : st.cache.lookup f.nonce.1 with
      | some k' =>
        rw [hinv_st f.nonce.1 k' hlook]
        simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
      | none =>
        simp [OracleComp.interpret_map, ProbOracleComp.interpret_query, PMF.monad_map_eq_map,
          PMF.pure_map]
    · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
          decide (f ∉ st.log)) = false := by
        simpa [Bool.and_assoc] using Bool.eq_false_iff.mpr hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hc', Bool.false_and, OracleComp.interpret_pure,
        PMF.monad_pure_eq_pure]

private noncomputable def lazyIntCtxtOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') PMF (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (_, k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        PMF.pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        keyLaw.map fun k' =>
          let c := E.encrypt k' q.msg q.ad n₂
          (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩)

private noncomputable def preKeyIntCtxtOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') PMF (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (_, k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        PMF.pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        if st.cache.length = j then
          let c := E.encrypt kStar q.msg q.ad n₂
          PMF.pure (some c,
            ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, kStar) :: st.cache⟩)
        else
          keyLaw.map fun k' =>
            let c := E.encrypt k' q.msg q.ad n₂
            (some c,
              ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩)

private theorem lazyIntCtxtOracle_apply [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K') :
    lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw q st =
      if st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen) then
        match lookupSlot st.cache q.nonce.1 with
        | some (_, k') =>
          let c := E.encrypt k' q.msg q.ad q.nonce.2
          PMF.pure (some c,
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
              ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.cache⟩)
        | none =>
          keyLaw.map fun k' =>
            let c := E.encrypt k' q.msg q.ad q.nonce.2
            (some c,
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)
      else
        PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩) := rfl

private theorem preKeyIntCtxtOracle_apply [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : KdfIntCtxtState C D N₁ N₂ K') :
    preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar q st =
      if st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen) then
        match lookupSlot st.cache q.nonce.1 with
        | some (_, k') =>
          let c := E.encrypt k' q.msg q.ad q.nonce.2
          PMF.pure (some c,
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
              ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.cache⟩)
        | none =>
          if st.cache.length = j then
            let c := E.encrypt kStar q.msg q.ad q.nonce.2
            PMF.pure (some c,
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, kStar) :: st.cache⟩)
          else
            keyLaw.map fun k' =>
              let c := E.encrypt k' q.msg q.ad q.nonce.2
              (some c,
                ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                  ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)
      else
        PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩) := rfl

private theorem lookupSlot_cons_slot_key [DecidableEq N₁] {cache : List (N₁ × K')} {j : ℕ}
    {p : N₁} {k' kStar : K'}
    (hhead : cache.length = j → k' = kStar)
    (htail : ∀ x y, lookupSlot cache x = some (j, y) → y = kStar) :
    ∀ x y, lookupSlot ((p, k') :: cache) x = some (j, y) → y = kStar := by
  intro x y hxy
  by_cases hx : x = p
  · subst hx
    rw [lookupSlot_cons_self] at hxy
    cases hxy
    exact hhead rfl
  · rw [lookupSlot_cons_ne hx] at hxy
    exact htail x y hxy

private noncomputable def lazyIntCtxtWinSlot [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (keyLaw : PMF K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : PMF (Option ℕ) :=
  match out with
  | none => PMF.pure none
  | some f =>
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) then
      match lookupSlot st.cache f.nonce.1 with
      | some (idx, k') =>
        PMF.pure (if (E.decrypt k' f.ct f.ad f.nonce.2).isSome then some idx else none)
      | none =>
        keyLaw.map fun k' =>
          if (E.decrypt k' f.ct f.ad f.nonce.2).isSome then some st.cache.length else none
    else
      PMF.pure none

private def preKeyWinsAtSlot [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : Bool :=
  match out with
  | none => false
  | some f =>
    let targetIdx :=
      match lookupSlot st.cache f.nonce.1 with
      | some (idx, _) => idx
      | none => st.cache.length
    st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) &&
      decide (targetIdx = j) && (E.decrypt kStar f.ct f.ad f.nonce.2).isSome

private theorem preKeyWinsAtSlot_eq_lazy_of_gt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (keyLaw : PMF K') (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hgt : j < st.cache.length)
    (hk : ∀ n₁ k', lookupSlot st.cache n₁ = some (j, k') → k' = kStar) :
    PMF.pure (preKeyWinsAtSlot E validN₁ validN₂ j kStar out st) =
      (lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st).map
        (fun opt => decide (opt = some j)) := by
  dsimp only [preKeyWinsAtSlot, lazyIntCtxtWinSlot]
  cases out with
  | none => simp
  | some f =>
    by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache f.nonce.1 with
      | some val =>
        rcases val with ⟨idx, k'⟩
        by_cases hidx : idx = j
        · subst hidx
          rw [hk f.nonce.1 k' hlook]
          cases hdec : E.decrypt kStar f.ct f.ad f.nonce.2 <;> simp [hdec]
        · cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hdec, hidx]
      | none =>
        have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
        simp only [Bool.true_and, decide_eq_false hne, Bool.false_and, PMF.map_comp,
          Function.comp_def]
        rw [← PMF.map_const keyLaw false]
        refine congrArg (PMF.map · keyLaw) (funext fun k' => ?_)
        cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hne]
    · have hf : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
          decide (f ∉ st.log)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      rfl

private theorem runWith_preKeyIntCtxt_eq_of_gt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K')
    (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hgt : j < st.cache.length)
    (hk : ∀ n₁ k', lookupSlot st.cache n₁ = some (j, k') → k' = kStar) :
    (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar) prog st).map
        (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') =
      ((ProbOracleComp.runWith
        (lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw) prog st).bind
        fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st').map
        (fun opt => decide (opt = some j)) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
    exact preKeyWinsAtSlot_eq_lazy_of_gt E validN₁ validN₂ keyLaw j kStar out st hgt hk
  | sample_bind _ _ ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind,
      PMF.bind_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hgt hk)
  | query_bind q _ ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_bind, PMF.map_bind,
      preKeyIntCtxtOracle_apply, lazyIntCtxtOracle_apply]
    by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | some _ =>
        simp only [PMF.pure_bind]
        exact ih _ _ hgt hk
      | none =>
        have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
        simp only [hne, ↓reduceIte, PMF.bind_map, Function.comp_def]
        exact congrArg (PMF.bind keyLaw) (funext fun k' =>
          ih _ ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
            ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
            (q.nonce.1, k') :: st.cache⟩ (Nat.lt_succ_of_lt hgt)
            (lookupSlot_cons_slot_key (fun h => absurd h hne) hk))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hgt hk

private theorem bind_preKeyWinsAtSlot_eq_lazy_of_le [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂))) (st : KdfIntCtxtState C D N₁ N₂ K')
    (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar => PMF.pure (preKeyWinsAtSlot E validN₁ validN₂ j kStar out st)) =
      (lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st).map
        (fun opt => decide (opt = some j)) := by
  dsimp only [preKeyWinsAtSlot, lazyIntCtxtWinSlot]
  cases out with
  | none => simp [PMF.bind_const]
  | some f =>
    by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache f.nonce.1 with
      | some val =>
        rcases val with ⟨idx, k'⟩
        have hne : idx ≠ j := Nat.ne_of_lt ((lookupSlot_lt hlook).trans_le hle)
        simp only [Bool.true_and, decide_eq_false hne, Bool.false_and, PMF.bind_const]
        cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hne]
      | none =>
        by_cases heq : st.cache.length = j
        · simp only [Bool.true_and, heq, decide_true, PMF.map, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def]
          refine congrArg (PMF.bind keyLaw) (funext fun k' => ?_)
          cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp
        · simp only [Bool.true_and, decide_eq_false heq, Bool.false_and, PMF.bind_const,
            PMF.map_comp, Function.comp_def]
          rw [← PMF.map_const keyLaw false]
          refine congrArg (PMF.map · keyLaw) (funext fun k' => ?_)
          cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [heq]
    · have hf : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
          decide (f ∉ st.log)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.bind_const]
      rfl

private theorem bind_preKeyIntCtxt_eq_lazyIntCtxt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar =>
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar) prog st).map
        (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st')) =
    ((ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw) prog st).bind
      fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st').map
      (fun opt => decide (opt = some j)) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
    exact bind_preKeyWinsAtSlot_eq_lazy_of_le E validN₁ validN₂ keyLaw j out st hle
  | sample_bind _ _ ih =>
    simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [← PMF.map_bind]
    exact ih r st hle
  | query_bind q _ ih =>
    conv_lhs =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        preKeyIntCtxtOracle_apply]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind,
      lazyIntCtxtOracle_apply]
    by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | some _ =>
        simp only [PMF.pure_bind]
        exact ih _ _ hle
      | none =>
        by_cases heq : st.cache.length = j
        · simp only [heq, ↓reduceIte, PMF.pure_bind, PMF.bind_map, Function.comp_def]
          exact congrArg (PMF.bind keyLaw) (funext fun kStar =>
            runWith_preKeyIntCtxt_eq_of_gt E validMsg validN₁ validN₂ keyLaw j kStar _
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
                (q.nonce.1, kStar) :: st.cache⟩ (by simp [heq])
              (lookupSlot_cons_slot_key (fun _ => rfl) fun _ _ h =>
                absurd (lookupSlot_lt h) (by omega)))
        · have hltj : st.cache.length < j := Nat.lt_of_le_of_ne hle heq
          simp only [heq, ↓reduceIte, PMF.bind_map, Function.comp_def]
          rw [PMF.bind_comm]
          exact congrArg (PMF.bind keyLaw) (funext fun k' =>
            ih _ ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
              ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              (q.nonce.1, k') :: st.cache⟩ hltj)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hle

private def fillSlotIntCtxtState (kStar : K') (st : SlotIntCtxtState C D N₁ N₂ K') :
    KdfIntCtxtState C D N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.log, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private def SlotIntCtxtCoupling [DecidableEq N₁]
    (j : ℕ) (st : SlotIntCtxtState C D N₁ N₂ K') (single : NonceCipher.IntCtxtState C D N₂) :
    Prop :=
  single.ok = true ∧
  (∀ n₁ idx optK, lookupSlot st.slots n₁ = some (idx, optK) → (optK = none ↔ idx = j)) ∧
  (∀ n₂, n₂ ∈ single.seen → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧ (n₁, n₂) ∈ st.seen) ∧
  (∀ f, f ∈ single.log → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧
    ⟨f.ct, f.ad, (n₁, f.nonce)⟩ ∈ st.log)

private theorem slotIntCtxt_step_existing [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (seen_s : List N₂) (log_s : List (NonceCipher.Forgery C D N₂))
    (hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlog : ∀ f, f ∈ log_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧
      ⟨f.ct, f.ad, (n, f.nonce)⟩ ∈ st.log)
    {idx : ℕ} {optK : Option K'} (hlook : lookupSlot st.slots q.nonce.1 = some (idx, optK)) :
    let oSingle := fun q' s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q' s)
    let step := (ProbOracleComp.runWith oSingle
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st)
      ⟨true, seen_s, log_s⟩).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
      preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
        q (fillSlotIntCtxtState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook]
  cases optK with
  | none =>
    have hidx : idx = j := (hnone q.nonce.1 idx none hlook).mp rfl
    subst hidx
    have hfresh₂ : q.nonce.2 ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', hpair⟩ := hseen q.nonce.2 hm
      exact hparts.2 ((lookupSlot_inj hlook hn₁').1 ▸ hpair)
    have hor : ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar ⟨q.msg, q.ad, q.nonce.2⟩
        ⟨true, seen_s, log_s⟩) =
        PMF.pure (some (E.encrypt kStar q.msg q.ad q.nonce.2),
          ⟨true, q.nonce.2 :: seen_s,
            ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, q.nonce.2⟩ :: log_s⟩) := by
      simp [NonceCipher.intCtxtOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hor, PMF.pure_map,
      Prod.map_apply, id_eq, PMF.mem_support_pure_iff, Option.map_some, Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨q.nonce.1, hlook, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
        exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
    · rcases List.mem_cons.mp hf with rfl | htail
      · exact ⟨q.nonce.1, hlook, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f htail
        exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
  | some k' =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Option.map_some, Option.getD_some]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_, fun f hf => ?_⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
      exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hlog f hf
      exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩

private theorem slotIntCtxt_step_fresh [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (seen_s : List N₂) (log_s : List (NonceCipher.Forgery C D N₂))
    (hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlog : ∀ f, f ∈ log_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧
      ⟨f.ct, f.ad, (n, f.nonce)⟩ ∈ st.log)
    (hlook : lookupSlot st.slots q.nonce.1 = none) :
    let oSingle := fun q' s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q' s)
    let step := (ProbOracleComp.runWith oSingle
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st)
      ⟨true, seen_s, log_s⟩).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
      preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
        q (fillSlotIntCtxtState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook, Option.map_none, List.length_map]
  by_cases hidx : st.slots.length = j
  · have hfresh₂ : q.nonce.2 ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', _⟩ := hseen q.nonce.2 hm
      have hlt := lookupSlot_lt hn₁'
      omega
    have hor : ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar ⟨q.msg, q.ad, q.nonce.2⟩
        ⟨true, seen_s, log_s⟩) =
        PMF.pure (some (E.encrypt kStar q.msg q.ad q.nonce.2),
          ⟨true, q.nonce.2 :: seen_s,
            ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, q.nonce.2⟩ :: log_s⟩) := by
      simp [NonceCipher.intCtxtOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      hor, PMF.pure_map, Prod.map_apply, id_eq, PMF.mem_support_pure_iff, List.map_cons,
      Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, lookupSlot_cons_none_iff hnone (by simp [hidx]), fun x hx => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨q.nonce.1, hidx ▸ lookupSlot_cons_self _ none st.slots, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rcases List.mem_cons.mp hf with rfl | htail
      · exact ⟨q.nonce.1, hidx ▸ lookupSlot_cons_self _ none st.slots, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f htail
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
  · simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map]
    refine ⟨fun _ _ hmem => ?_, ?_⟩
    · obtain ⟨k', -, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      rw [PMF.mem_support_pure_iff] at heq
      cases heq
      refine ⟨rfl, lookupSlot_cons_none_iff hnone (by simp [hidx]), fun x hx => ?_, fun f hf => ?_⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f hf
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rw [PMF.map]
      simp only [List.map_cons, Option.getD_some, Function.comp_def]

private theorem slotIntCtxt_step [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (s : SlotIntCtxtState C D N₁ N₂ K' × NonceCipher.IntCtxtState C D N₂)
    (hs : SlotIntCtxtCoupling j s.1 s.2) :
    let oSingle := fun q' s' => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q' s')
    let joint := (ProbOracleComp.runWith oSingle
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q s.1) s.2).map
      fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ joint.support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
    joint.map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
      preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
        q (fillSlotIntCtxtState kStar s.1) := by
  rcases s with ⟨st, ⟨ok_s, seen_s, log_s⟩⟩
  rcases hs with ⟨hok_s, hnone, hseen, hlog⟩
  dsimp only at hok_s
  subst hok_s
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · cases hlook : lookupSlot st.slots q.nonce.1 with
    | some _ =>
      exact slotIntCtxt_step_existing E validMsg validN₁ validN₂ sampleKey' j kStar q st
        seen_s log_s hcond hnone hseen hlog hlook
    | none =>
      exact slotIntCtxt_step_fresh E validMsg validN₁ validN₂ sampleKey' j kStar q st
        seen_s log_s hcond hnone hseen hlog hlook
  · dsimp only [slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨fun _ _ heq => by cases heq; exact ⟨rfl, hnone, hseen, hlog⟩, trivial⟩

private theorem slotIntCtxtFinish_wins_eq [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : SlotIntCtxtState C D N₁ N₂ K') (single : NonceCipher.IntCtxtState C D N₂)
    (hc : SlotIntCtxtCoupling j st single) :
    E.intCtxtWins validN₂ kStar (slotIntCtxtFinish validN₁ validN₂ j out st) single =
      preKeyWinsAtSlot E validN₁ validN₂ j kStar out (fillSlotIntCtxtState kStar st) := by
  rcases hc with ⟨hok_s, _, _, hlog⟩
  cases out with
  | none => simp [slotIntCtxtFinish, preKeyWinsAtSlot]
  | some f =>
    rcases f with ⟨ct, ad, n₁, n₂⟩
    let tidx := match lookupSlot st.slots n₁ with
      | some (idx, _) => idx
      | none => st.slots.length
    have hidxEq : (match lookupSlot (fillSlotIntCtxtState kStar st).cache n₁ with
        | some (idx, _) => idx | none => (fillSlotIntCtxtState kStar st).cache.length) = tidx := by
      simp only [tidx, fillSlotIntCtxtState, lookupSlot_map_getD, List.length_map]
      cases lookupSlot st.slots n₁ <;> rfl
    dsimp only [preKeyWinsAtSlot, fillSlotIntCtxtState, slotIntCtxtFinish] at hidxEq ⊢
    rw [hidxEq]
    change E.intCtxtWins validN₂ kStar
        (if st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
            decide (tidx = j) then some ⟨ct, ad, n₂⟩ else none) single = _
    by_cases hcond : (st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
        decide (tidx = j)) = true
    · simp only [hcond, ↓reduceIte, NonceCipher.intCtxtWins_some, Bool.true_and, hok_s]
      have hparts := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
      have hfreshS : (⟨ct, ad, n₂⟩ : NonceCipher.Forgery C D N₂) ∉ single.log := by
        intro hm
        obtain ⟨n₁', hn₁', hmemL⟩ := hlog _ hm
        cases hlook : lookupSlot st.slots n₁ with
        | none =>
          have ht : tidx = st.slots.length := by simp [tidx, hlook]
          rw [ht] at hparts
          have hlt := lookupSlot_lt hn₁'
          omega
        | some val =>
          rcases val with ⟨idx, _⟩
          have ht : tidx = idx := by simp [tidx, hlook]
          rw [ht] at hparts
          have hne := (lookupSlot_inj (hparts.2 ▸ hlook) hn₁').1
          subst hne
          exact hparts.1.2 hmemL
      simp [hparts.1.1.2, hfreshS]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, NonceCipher.intCtxtWins_none,
        Bool.false_and]

private theorem eval_intCtxtExperiment_slotIntCtxtReduction [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool)
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbComp.eval (E.intCtxtExperiment sampleKey' validMsg validN₂
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A)) =
      ((ProbOracleComp.runWith
        (lazyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey'))
        A ⟨true, [], [], []⟩).bind
        fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (ProbComp.eval sampleKey') out st).map
        (fun opt => decide (opt = some j)) := by
  rw [NonceCipher.eval_intCtxtExperiment]
  have hperKey (kStar : K') :
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s))
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) ⟨true, [], []⟩).map
          (fun (out, st_s) => E.intCtxtWins validN₂ kStar out st_s) =
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar)
        A ⟨true, [], [], []⟩).map
          (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') := by
    let oSingle := fun q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s)
    let joint (q : NonceCipher.EncQuery M D (N₁ × N₂))
        (s : SlotIntCtxtState C D N₁ N₂ K' × NonceCipher.IntCtxtState C D N₂) :=
      (ProbOracleComp.runWith oSingle
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q s.1) s.2).map
        fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    have hstep := slotIntCtxt_step E validMsg validN₁ validN₂ sampleKey' j kStar
    have hinit : SlotIntCtxtCoupling (C := C) (D := D) (N₁ := N₁) (N₂ := N₂) (K' := K') j
        ⟨true, [], [], []⟩ ⟨true, [], []⟩ := ⟨rfl, by simp, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_map_state_of_invariant joint
      (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar)
      (fun s => fillSlotIntCtxtState kStar s.1) (fun s => SlotIntCtxtCoupling j s.1 s.2)
      (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2) A
      (⟨true, [], [], []⟩, ⟨true, [], []⟩) hinit
    simp only [slotIntCtxtReduction, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_run_interpret]
    change (((ProbOracleComp.runWith joint A (⟨true, [], [], []⟩, ⟨true, [], []⟩)).map
        fun ⟨out, st, s₂⟩ => ((out, st), s₂)).bind
        fun ⟨⟨out, st⟩, s₂⟩ => ProbOracleComp.runWith oSingle
          (pure (slotIntCtxtFinish validN₁ validN₂ j out st)) s₂).map
        (fun x => E.intCtxtWins validN₂ kStar x.1 x.2) =
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar) A
        (fillSlotIntCtxtState kStar (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K'))).map
        (fun x => preKeyWinsAtSlot E validN₁ validN₂ j kStar x.1 x.2)
    rw [← hsim, PMF.map_comp, PMF.map_bind, PMF.bind_map, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st, single⟩ hmem => ?_
    have hc := ProbOracleComp.runWith_invariant joint
      (fun s => SlotIntCtxtCoupling j s.1 s.2) (fun q s hs => (hstep q s hs).1) A
      (⟨true, [], [], []⟩, ⟨true, [], []⟩) hinit out (st, single) hmem
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_def]
    exact congrArg PMF.pure
      (slotIntCtxtFinish_wins_eq E validN₁ validN₂ j kStar out st single hc)
  simp_rw [hperKey]
  exact bind_preKeyIntCtxt_eq_lazyIntCtxt E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j A
    ⟨true, [], [], []⟩ (Nat.zero_le j)

private theorem lazyIntCtxtWinSlot_eq_kdfFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (q₁ : ℕ)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂))) (st : KdfIntCtxtState C D N₁ N₂ K')
    (hHit : st.ok = true → st.cache.length ≤ q₁)
    (hMiss : ∀ f, out = some f → st.ok = true → lookupSlot st.cache f.nonce.1 = none →
      st.cache.length < q₁) :
    let μ := lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st
    μ.map Option.isSome =
      (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
        (kdfIntCtxtFinish E validN₁ validN₂ out st) st.cache).map Prod.fst ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  dsimp only [lazyIntCtxtWinSlot, kdfIntCtxtFinish]
  cases out with
  | none => simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | some f =>
    by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · have hok : st.ok = true := by
        simp only [Bool.and_eq_true] at hc
        exact hc.1.1.1
      simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
      cases hlook : lookupSlot st.cache f.nonce.1 with
      | some val =>
        rcases val with ⟨idx, k'⟩
        have hidx : idx < q₁ := (lookupSlot_lt hlook).trans_le (hHit hok)
        cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;>
          simp [hdec, ProbOracleComp.runWith_pure, PMF.pure_map, hidx]
      | none =>
        have hlt : st.cache.length < q₁ := hMiss f rfl hok hlook
        have hlookM : st.cache.lookup f.nonce.1 = none := by
          rw [← lookupSlot_snd_eq_lookup, hlook]
          rfl
        simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
        refine ⟨by
          rw [PMF.map]
          exact congrArg (PMF.bind _) (funext fun k' => by
            cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hdec]), fun idx hmem => ?_⟩
        obtain ⟨k', -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
        by_cases hd : (E.decrypt k' f.ct f.ad f.nonce.2).isSome = true
        · simp only [hd, ↓reduceIte, Option.some.injEq] at heq
          omega
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heq
          cases heq
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      simp

private theorem kdfIntCtxtHandler_apply [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K') :
    kdfIntCtxtHandler E validMsg validN₁ validN₂ q st =
      if st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen) then
        match st.cache.lookup q.nonce.1 with
        | some k' =>
          let c := E.encrypt k' q.msg q.ad q.nonce.2
          pure (some c,
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen, ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              st.cache⟩)
        | none =>
          (fun k' =>
            let c := E.encrypt k' q.msg q.ad q.nonce.2
            (some c,
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)) <$>
            ProbOracleComp.query (spec := fun _ : N₁ => K') q.nonce.1
      else
        pure (none, ⟨false, st.seen, st.log, st.cache⟩) := rfl

private theorem eval_lazyIntCtxt_step_eq [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q₁ : ℕ) (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (cont : Option C → ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (st : KdfIntCtxtState C D N₁ N₂ K')
    (hstep : ∀ r st',
      (st'.ok = true →
        (st.ok = true ∧ q.nonce.1 ∈ st.cache.map Prod.fst ∧ st'.cache = st.cache) ∨
        ∃ k', st.ok = true ∧ lookupSlot st.cache q.nonce.1 = none ∧
          st'.cache = (q.nonce.1, k') :: st.cache) →
      let μ := (ProbOracleComp.runWith
        (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
        (cont r) st').bind
        fun (out, s) => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out s
      μ.map Option.isSome =
        ((ProbOracleComp.runWith
          (fun q' (s : KdfIntCtxtState C D N₁ N₂ K' × List (N₁ × K')) =>
            (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
              (kdfIntCtxtHandler E validMsg validN₁ validN₂ q' s.1) s.2).map
              fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
          (cont r) (st', st'.cache)).bind fun (out, s₁, c) =>
            (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
              (kdfIntCtxtFinish E validN₁ validN₂ out s₁) c).map Prod.fst) ∧
      ∀ idx, some idx ∈ μ.support → idx < q₁) :
    let μ := (ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
      (ProbOracleComp.query q >>= cont) st).bind
      fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st'
    μ.map Option.isSome =
      ((ProbOracleComp.runWith
        (fun q' (s : KdfIntCtxtState C D N₁ N₂ K' × List (N₁ × K')) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtHandler E validMsg validN₁ validN₂ q' s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        (ProbOracleComp.query q >>= cont) (st, st.cache)).bind fun (out, s₁, c) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtFinish E validN₁ validN₂ out s₁) c).map Prod.fst) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  dsimp only
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind, PMF.bind_bind,
    lazyIntCtxtOracle_apply, kdfIntCtxtHandler_apply]
  dsimp only
  by_cases hc : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · have hok : st.ok = true := by
      simp only [Bool.and_eq_true] at hc
      exact hc.1.1.1.1
    simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
    cases hlook : lookupSlot st.cache q.nonce.1 with
    | some _ =>
      simp only [Option.map_some, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      exact hstep _ _ fun _ => Or.inl ⟨hok, mem_fst_of_lookupSlot_eq_some hlook, rfl⟩
    | none =>
      have hlookM : st.cache.lookup q.nonce.1 = none := by
        rw [← lookupSlot_snd_eq_lookup, hlook]
        rfl
      simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
        Prod.map_apply, id_eq, Function.comp_def]
      have hkStep (k' : K') :=
        hstep (some (E.encrypt k' q.msg q.ad q.nonce.2))
          ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
            ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
            (q.nonce.1, k') :: st.cache⟩
          fun _ => Or.inr ⟨k', hok, hlook, rfl⟩
      refine ⟨congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k' => by
          rw [← PMF.map_bind]
          exact (hkStep k').1), fun idx hmem => ?_⟩
      obtain ⟨k', -, hk'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      exact (hkStep k').2 idx hk'
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind]
    exact hstep _ _ fun h => Bool.noConfusion h

private theorem eval_lazyIntCtxt_eq_kdf [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q₁ : ℕ) {seen : List N₁} {budget : ℕ}
    {prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hbud : PrefixBudgeted encQueryPrefix forgeryPrefix seen budget prog)
    (st : KdfIntCtxtState C D N₁ N₂ K')
    (hinv : st.ok = true →
      (∀ p ∈ seen, p ∈ st.cache.map Prod.fst) ∧ st.cache.length + budget ≤ q₁) :
    let μ := (ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K')) prog st).bind
      fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st'
    μ.map Option.isSome =
      ((ProbOracleComp.runWith
        (fun q (s : KdfIntCtxtState C D N₁ N₂ K' × List (N₁ × K')) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtHandler E validMsg validN₁ validN₂ q s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        prog (st, st.cache)).bind fun (out, s₁, c) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtFinish E validN₁ validN₂ out s₁) c).map Prod.fst) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  induction hbud generalizing st with
  | pureSeen ha =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    refine lazyIntCtxtWinSlot_eq_kdfFinish E validN₁ validN₂ q₁ _ st
      (fun hok => by have := (hinv hok).2; omega) fun f hf hok hnone => ?_
    exact absurd hnone
      (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 f.nonce.1 (ha _ (by simp [hf]))))
  | pureFresh =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact lazyIntCtxtWinSlot_eq_kdfFinish E validN₁ validN₂ q₁ _ st
      (fun hok => by have := (hinv hok).2; omega)
      (fun _ _ hok _ => by have := (hinv hok).2; omega)
  | sample _ ih =>
    dsimp only
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.bind_bind, PMF.map_bind, PMF.bind_bind]
    refine ⟨congrArg (PMF.bind _) (funext fun r => (ih r st hinv).1), fun idx hmem => ?_⟩
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    exact (ih r st hinv).2 idx hr
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    refine eval_lazyIntCtxt_step_eq E validMsg validN₁ validN₂ q₁ q _ st fun r st' htr =>
      ih r st' fun hok' => ?_
    rcases htr hok' with ⟨hok, _, hcache⟩ | ⟨_, hok, hnone, _⟩
    · rw [hcache]
      exact hinv hok
    · exact absurd hnone (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 _ hmem))
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    refine eval_lazyIntCtxt_step_eq E validMsg validN₁ validN₂ q₁ q _ st fun r st' htr =>
      ih r st' fun hok' => ?_
    rcases htr hok' with ⟨hok, hmemQ, hcache⟩ | ⟨k', hok, _, hcache⟩
    · refine ⟨fun p hp => ?_, by rw [hcache]; have := (hinv hok).2; omega⟩
      rw [hcache]
      rcases List.mem_cons.mp hp with rfl | htail
      · exact hmemQ
      · exact (hinv hok).1 p htail
    · refine ⟨fun p hp => ?_, by rw [hcache]; have := (hinv hok).2; simp; omega⟩
      rw [hcache]
      rcases List.mem_cons.mp hp with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((hinv hok).1 p htail)

private theorem eval_lazyIntCtxt_eq_ideal [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    let μ := (ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
      A ⟨true, [], [], []⟩).bind
      fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st
    μ.map Option.isSome =
      ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  obtain ⟨heq, hsupp⟩ := eval_lazyIntCtxt_eq_kdf E validMsg validN₁ validN₂ q₁ hA
    ⟨true, [], [], []⟩ (by simp)
  refine ⟨heq.trans ?_, hsupp⟩
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [kdfIntCtxtReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    PMF.map_bind, PMF.bind_map]
  rfl

private theorem succProbability_isSome_eq_sum (μ : PMF (Option ℕ)) (q₁ : ℕ)
    (hsupp : ∀ idx, some idx ∈ μ.support → idx < q₁) :
    Game.succProbability (μ.map Option.isSome) =
      ∑ j ∈ Finset.range q₁, Game.succProbability (μ.map fun opt => decide (opt = some j)) := by
  have henn : (μ.map Option.isSome) true =
      ∑ j ∈ Finset.range q₁, (μ.map fun opt => decide (opt = some j)) true := by
    have hpt (j : ℕ) : (μ.map fun opt => decide (opt = some j)) true = μ (some j) := by
      simp [PMF.map_apply]
    simp_rw [hpt]
    rw [PMF.map_apply, tsum_option_eq]
    simp only [Option.isSome_none, ↓reduceIte, Option.isSome_some]
    rw [tsum_eq_sum fun idx hnot => by
      by_contra hnz
      exact hnot (Finset.mem_range.mpr (hsupp idx ((PMF.mem_support_iff μ (some idx)).mpr hnz)))]
    simp
  apply NNReal.eq
  simp only [Game.coe_succProbability, NNReal.coe_sum, henn,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]

/-- **Multi-prefix INT-CTXT security reduction for `extendNonceCipher`**: for any adaptive adversary
`A` touching at most `q₁` distinct prefixes `n₁` across its encryption queries and candidate
forgery, the INT-CTXT forgery probability of `extendNonceCipher kdf E` is at most the `q₁`-query
PRF advantage of `kdf` (`kdfIntCtxtReduction`) plus the sum over the `q₁` discovery slots of the
single-user INT-CTXT forgery probabilities of `E` (`slotIntCtxtReduction`). -/
theorem intCtxtAdvantage_extendNonceCipher_le [Fintype K] [Nonempty K] [Fintype N₁]
    [DecidableEq N₁] [Fintype K'] [Nonempty K'] [DecidableEq C] [DecidableEq D] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (validMsg : M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (extendNonceCipher kdf E).intCtxtAdvantage (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A ≤
      PRF.advantage kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A) +
        ∑ j ∈ Finset.range q₁,
          E.intCtxtAdvantage sampleKey' validMsg validN₂
            (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) := by
  have hreal :
      ProbComp.eval ((extendNonceCipher kdf E).intCtxtExperiment (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A) =
      ProbComp.eval
        (PRF.realExperiment kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) := by
    rw [NonceCipher.eval_intCtxtExperiment, PRF.eval_realExperiment, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun k =>
      (eval_run_kdfIntCtxtReduction E validMsg validN₁ validN₂ (kdf k) A).symm)
  obtain ⟨hideal, hsupp⟩ := eval_lazyIntCtxt_eq_ideal E validMsg validN₁ validN₂ hA
  have hslot (j : ℕ) :
      E.intCtxtAdvantage sampleKey' validMsg validN₂
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) =
      Game.succProbability
        (((ProbOracleComp.runWith
          (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
          A ⟨true, [], [], []⟩).bind
          fun (out, st) =>
            lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st).map
          fun opt => decide (opt = some j)) := by
    simp only [NonceCipher.intCtxtAdvantage, eval_intCtxtExperiment_slotIntCtxtReduction, hSample]
  have hpart :
      Game.succProbability
          (ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A))) =
        ∑ j ∈ Finset.range q₁,
          E.intCtxtAdvantage sampleKey' validMsg validN₂
            (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) := by
    simp_rw [hslot, ← hideal]
    exact succProbability_isSome_eq_sum _ q₁ hsupp
  rw [NonceCipher.intCtxtAdvantage, hreal, ← hpart]
  have htri := Game.advantage_triangle
    (ProbComp.eval (PRF.realExperiment kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)))
    (ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)))
    (PMF.pure false)
  simpa only [Game.advantage_pure_false, PRF.advantage] using htri

/-! ### 4. Concrete single-prefix INT-CTXT non-vacuity witness -/

section NonVacuity

/-- One-time MAC `NonceCipher` on `Bool` with singleton message and nonce spaces `Unit`: an
adversary making zero queries guesses the uniform tag with probability `1 / 2`, while any query
logs the unique valid tag `⟨k, (), ()⟩` and prevents any fresh forgery. -/
private def macCipher : NonceCipher Bool Unit Unit Bool Unit where
  encrypt k _ _ _ := k
  decrypt k c _ _ := if c == k then some () else none

private theorem macCipher_correct : macCipher.Correct := by
  intro k m _ _
  cases m
  simp [macCipher]

private theorem runWith_macCipher_logged (k : Bool) (st : NonceCipher.IntCtxtState Bool Unit Unit)
    (hlog : (⟨k, (), ()⟩ : NonceCipher.Forgery Bool Unit Unit) ∈ st.log)
    (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery Unit Unit Unit => Option Bool)
      (Option (NonceCipher.Forgery Bool Unit Unit))) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (macCipher.intCtxtOracle (fun _ => true) (fun _ => true) k q s))
      prog st).map (fun (out, st') => macCipher.intCtxtWins (fun _ => true) k out st') =
      PMF.pure false := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    cases out with
    | none => rfl
    | some f =>
      rcases f with ⟨c, ⟨⟩, ⟨⟩⟩
      by_cases hck : c = k
      · subst hck
        simp [NonceCipher.intCtxtWins, hlog]
      · simp [NonceCipher.intCtxtWins, macCipher, hck]
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    simp_rw [ih _ st hlog]
    exact PMF.bind_const _ _
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
      NonceCipher.intCtxtOracle]
    split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
    · exact ih _ _ (List.mem_cons_of_mem _ hlog)
    · exact ih _ _ hlog

private theorem intCtxtAdvantage_macCipher_le_half
    (B : ProbOracleComp (fun _ : NonceCipher.EncQuery Unit Unit Unit => Option Bool)
      (Option (NonceCipher.Forgery Bool Unit Unit))) :
    macCipher.intCtxtAdvantage (ProbComp.uniform Bool) (fun _ => true) (fun _ => true) B ≤
      (1 : ℝ≥0) / 2 := by
  have hbind : ∀ prog : ProbOracleComp (fun _ : NonceCipher.EncQuery Unit Unit Unit => Option Bool)
      (Option (NonceCipher.Forgery Bool Unit Unit)),
      ((PMF.uniformOfFintype Bool).bind fun k =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (macCipher.intCtxtOracle (fun _ => true) (fun _ => true) k q s))
          prog ⟨true, [], []⟩).map
            (fun (out, st') => macCipher.intCtxtWins (fun _ => true) k out st')) true ≤
        (1 : ℝ≥0∞) / 2 := by
    intro prog
    induction prog using ProbOracleComp.induction with
    | pure out =>
      cases out with
      | none => simp [ProbOracleComp.runWith_pure]
      | some f =>
        rcases f with ⟨c, ⟨⟩, ⟨⟩⟩
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, NonceCipher.intCtxtWins_some,
          List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_self, Bool.true_and,
          macCipher, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool,
          Nat.cast_ofNat, tsum_bool]
        cases c <;> simp [one_div]
    | sample_bind k _ ih =>
      simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [PMF.bind_comm, PMF.bind_apply]
      calc ∑' r : Fin (k + 1), (ProbComp.unifFin k).eval r * _
          ≤ ∑' r : Fin (k + 1), (ProbComp.unifFin k).eval r * ((1 : ℝ≥0∞) / 2) :=
            tsum_le_tsum fun r => mul_le_mul_right (ih r) _
        _ = (∑' r : Fin (k + 1), (ProbComp.unifFin k).eval r) * ((1 : ℝ≥0∞) / 2) :=
            ENNReal.tsum_mul_right
        _ = (1 : ℝ≥0∞) / 2 := by rw [PMF.tsum_coe, one_mul]
    | query_bind q cont _ =>
      rcases q with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
      have hstep (k : Bool) :
          (ProbOracleComp.runWith
            (fun q' s => ProbComp.eval
              (macCipher.intCtxtOracle (fun _ => true) (fun _ => true) k q' s))
            (ProbOracleComp.query ⟨(), (), ()⟩ >>= cont) ⟨true, [], []⟩).map
              (fun (out, st') => macCipher.intCtxtWins (fun _ => true) k out st') =
            PMF.pure false := by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          NonceCipher.intCtxtOracle, macCipher, List.not_mem_nil, not_false_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        exact runWith_macCipher_logged k _ List.mem_cons_self (cont _)
      simp_rw [hstep]
      simp [PMF.bind_const]
  rw [NonceCipher.intCtxtAdvantage, NonceCipher.eval_intCtxtExperiment, ProbComp.eval_uniform]
  have hle := hbind B
  rw [← NNReal.coe_le_coe]
  simp only [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  exact (ENNReal.toReal_mono (by simp) hle).trans_eq (by simp)

/-- Concrete single-prefix (`S = {false}`, `S.card = 1`) non-vacuity witness exercising
`correct_extendNonceCipher`, `PrefixBudgeted.of_queriesSatisfy_finset` (with reachable outputs
restricted via `OracleComp.support`), and `intCtxtAdvantage_extendNonceCipher_le` on `macCipher`,
yielding a strictly nontrivial explicit upper bound `≤ 1 / 2 < 1`. -/
private example :
    let kdf : (Bool → Bool) → Bool → Bool := fun f n₁ => f n₁
    let A : ProbOracleComp (fun _ : NonceCipher.EncQuery Unit Unit (Bool × Unit) => Option Bool)
        (Option (NonceCipher.Forgery Bool Unit (Bool × Unit))) := do
      let _ ← ProbOracleComp.query
        (spec := fun _ : NonceCipher.EncQuery Unit Unit (Bool × Unit) => Option Bool)
        ⟨(), (), (false, ())⟩
      return some ⟨true, (), (false, ())⟩
    (extendNonceCipher kdf macCipher).Correct ∧
    let rhs :=
      PRF.advantage kdf (kdfIntCtxtReduction macCipher (fun _ => true) (fun _ => true)
          (fun _ => true) A) +
        ∑ j ∈ Finset.range 1,
          macCipher.intCtxtAdvantage (ProbComp.uniform Bool) (fun _ => true) (fun _ => true)
            (slotIntCtxtReduction macCipher (fun _ => true) (fun _ => true) (fun _ => true)
              (ProbComp.uniform Bool) j A)
    (extendNonceCipher kdf macCipher).intCtxtAdvantage (ProbComp.uniform (Bool → Bool))
        (fun _ => true) (validNoncePair (fun _ => true) (fun _ => true)) A ≤ rhs ∧
      rhs ≤ (1 : ℝ≥0) / 2 ∧ rhs < 1 := by
  intro kdf A
  have hprf0 (D : PRF.Adversary Bool Bool) : PRF.advantage kdf D = 0 := by
    have heq :
        ProbComp.eval (PRF.realExperiment kdf D) = ProbComp.eval (PRF.idealExperiment D) := by
      simp [PRF.eval_realExperiment, PRF.eval_idealExperiment, kdf]
    rw [PRF.advantage, heq, Game.advantage_self]
  have hq : A.QueriesSatisfy fun q => encQueryPrefix q ∈ ({false} : Finset Bool) :=
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simp, fun _ => .pure _⟩
  have hout : ∀ a ∈ OracleComp.support A, ∀ p, forgeryPrefix a = some p →
      p ∈ ({false} : Finset Bool) := by
    intro a ha p hp
    obtain ⟨_, -, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
    simp only [forgeryPrefix_some, Option.some.injEq] at hp
    simp [← hp]
  have hbud : PrefixBudgeted encQueryPrefix forgeryPrefix [] 1 A :=
    PrefixBudgeted.of_queriesSatisfy_finset encQueryPrefix forgeryPrefix ({false} : Finset Bool)
      hq hout
  have hle := intCtxtAdvantage_extendNonceCipher_le kdf macCipher (fun _ => true)
    (fun _ => true) (fun _ => true) (ProbComp.eval_uniform Bool) hbud
  have hrhs : PRF.advantage kdf (kdfIntCtxtReduction macCipher (fun _ => true) (fun _ => true)
        (fun _ => true) A) +
      ∑ j ∈ Finset.range 1,
        macCipher.intCtxtAdvantage (ProbComp.uniform Bool) (fun _ => true) (fun _ => true)
          (slotIntCtxtReduction macCipher (fun _ => true) (fun _ => true) (fun _ => true)
            (ProbComp.uniform Bool) j A) ≤ (1 : ℝ≥0) / 2 := by
    simpa [hprf0] using intCtxtAdvantage_macCipher_le_half _
  refine ⟨correct_extendNonceCipher macCipher_correct, hle, hrhs,
    lt_of_le_of_lt hrhs (by norm_num)⟩

end NonVacuity

end Cslib.Crypto.Protocols.AEAD
