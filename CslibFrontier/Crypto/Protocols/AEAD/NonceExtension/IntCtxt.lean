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

private def kdfIntCtxtSpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) :
    KdfHandlerSpec N₁ K' (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (KdfIntCtxtState C D N₁ N₂ K') where
  prefixOf := encQueryPrefix
  okOf := KdfIntCtxtState.ok
  cacheOf := KdfIntCtxtState.cache
  guard q st := st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
    decide ((q.nonce.1, q.nonce.2) ∉ st.seen)
  onHit q st k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.cache⟩)
  onMiss q st k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)
  onFail _ st := (none, ⟨false, st.seen, st.log, st.cache⟩)
  handler := kdfIntCtxtHandler E validMsg validN₁ validN₂
  hHandler _ _ := rfl
  hGuardOk _ _ h := by
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1
  hHitCache _ _ _ := rfl
  hMissCache _ _ _ := rfl
  hFailCache _ _ := rfl
  hFailOk _ _ := rfl

private def slotIntCtxtSpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) :
    SlotHandlerSpec N₁ K' (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.EncQuery M D N₂) (Option C) (SlotIntCtxtState C D N₁ N₂ K') sampleKey' j where
  prefixOf := encQueryPrefix
  queryOf q := ⟨q.msg, q.ad, q.nonce.2⟩
  slotsOf := SlotIntCtxtState.slots
  guard q st := st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
    decide ((q.nonce.1, q.nonce.2) ∉ st.seen)
  onHit q st _ k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.slots⟩)
  onSlotQuery q st reply :=
    match reply with
    | some c =>
      (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
        ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.slots⟩)
    | none => (none, ⟨false, st.seen, st.log, st.slots⟩)
  onNewQuery q st reply :=
    match reply with
    | some c =>
      (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
        ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, none) :: st.slots⟩)
    | none => (none, ⟨false, st.seen, st.log, st.slots⟩)
  onNewSample q st k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, some k') :: st.slots⟩)
  onFail _ st := (none, ⟨false, st.seen, st.log, st.slots⟩)
  handler := slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j
  hHandler _ _ := rfl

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
  let H := kdfIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂
  refine isQueryBounded_kdfLoop encQueryPrefix forgeryPrefix H.okOf H.cacheOf H.guard H.onHit
    H.onMiss H.onFail H.handler (kdfIntCtxtFinish E validN₁ validN₂) H.hHandler H.hGuardOk
    H.hHitCache H.hMissCache H.hFailOk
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
  refine eval_run_kdfLoop_eq (kdfIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂) g
    (fun st => ⟨st.ok, st.seen, st.log⟩)
    (fun q st => ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle validMsg
      (validNoncePair validN₁ validN₂) () q st))
    (fun _ _ _ => rfl) ?_ ?_ (kdfIntCtxtFinish E validN₁ validN₂)
    ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtWins (validNoncePair validN₁ validN₂) ())
    ?_ A ⟨true, [], [], []⟩ rfl
  · intro q st hcond
    have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) = true := by
      simpa [kdfIntCtxtSpec, Bool.and_assoc] using hcond
    simp only [kdfIntCtxtSpec, encQueryPrefix, NonceCipher.intCtxtOracle, validNoncePair,
      extendNonceCipher, hcond', ↓reduceIte, ProbComp.eval_pure]
  · intro q st hcond
    have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) = false := by
      simpa [kdfIntCtxtSpec, Bool.and_assoc] using hcond
    simp only [kdfIntCtxtSpec, NonceCipher.intCtxtOracle, validNoncePair, hcond',
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · intro out st hinv_st
    cases out with
    | none => simp [kdfIntCtxtFinish, OracleComp.interpret_pure, pmf_norm]
    | some f =>
      dsimp only [kdfIntCtxtFinish, NonceCipher.intCtxtWins, validNoncePair, extendNonceCipher]
      by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
      · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
            decide (f ∉ st.log)) = true := by simpa [Bool.and_assoc] using hc
        simp only [hc, ↓reduceIte, hc', Bool.true_and]
        cases hlook : st.cache.lookup f.nonce.1 with
        | some k' =>
          rw [hinv_st f.nonce.1 k' hlook]
          simp [OracleComp.interpret_pure, pmf_norm]
        | none =>
          simp [OracleComp.interpret_map, ProbOracleComp.interpret_query, pmf_norm]
      · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
            decide (f ∉ st.log)) = false := by
          simpa [Bool.and_assoc] using Bool.eq_false_iff.mpr hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hc', Bool.false_and,
          OracleComp.interpret_pure, pmf_norm]

private def lazyIntCtxtSpec [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) :
    LazySlotSpec N₁ K' (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (KdfIntCtxtState C D N₁ N₂ K') where
  prefixOf := encQueryPrefix
  cacheOf := KdfIntCtxtState.cache
  guard q st := st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
    decide ((q.nonce.1, q.nonce.2) ∉ st.seen)
  onHit q st _ k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, st.cache⟩)
  onMiss q st _ k' :=
    let c := E.encrypt k' q.msg q.ad q.nonce.2
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)
  onFail _ st := (none, ⟨false, st.seen, st.log, st.cache⟩)
  hHitCache _ _ _ _ := rfl
  hMissCache _ _ _ _ := rfl
  hFailCache _ _ := rfl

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

private def fillSlotIntCtxtState (kStar : K') (st : SlotIntCtxtState C D N₁ N₂ K') :
    KdfIntCtxtState C D N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.log, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private theorem slotIntCtxtFinish_wins_eq [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : SlotIntCtxtState C D N₁ N₂ K') (single : NonceCipher.IntCtxtState C D N₂)
    (hok_s : single.ok = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hlog : SlotListCoupled j st.slots (fun n₁ f => ⟨f.ct, f.ad, (n₁, f.nonce)⟩)
      single.log st.log) :
    E.intCtxtWins validN₂ kStar (slotIntCtxtFinish validN₁ validN₂ j out st) single =
      preKeyWinsAtSlot E validN₁ validN₂ j kStar out (fillSlotIntCtxtState kStar st) := by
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
        cases hlook : lookupSlot st.slots n₁ with
        | none => exact hlog.not_mem_of_length_eq (by simpa [tidx, hlook] using hparts.2) _
        | some val =>
          rcases val with ⟨idx, optK⟩
          have hidx : idx = j := by simpa [tidx, hlook] using hparts.2
          have hopt : optK = none := (hnone n₁ idx optK hlook).mpr hidx
          exact hlog.not_mem_of_lookupSlot (hidx ▸ hopt ▸ hlook) hparts.1.2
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
        ((lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂).oracle
          (ProbComp.eval sampleKey'))
        A ⟨true, [], [], []⟩).bind
        fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (ProbComp.eval sampleKey') out st).map
        (fun opt => decide (opt = some j)) := by
  rw [NonceCipher.eval_intCtxtExperiment, PMF.map_bind]
  let liftF (n₁ : N₁) (f : NonceCipher.Forgery C D N₂) : NonceCipher.Forgery C D (N₁ × N₂) :=
    ⟨f.ct, f.ad, (n₁, f.nonce)⟩
  have hperKey (kStar : K') :=
    runWith_slotReduction_eq
      (slotIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂ sampleKey' j)
      (lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂) kStar
      (fillSlotIntCtxtState kStar)
      (fun st (single : NonceCipher.IntCtxtState C D N₂) =>
        single.ok = true ∧ SlotListCoupled j st.slots Prod.mk single.seen st.seen ∧
        SlotListCoupled j st.slots liftF single.log st.log)
      (fun q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s))
      rfl (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ _ ⟨hok, hseen, hlog⟩ _ _ _ =>
        ⟨⟨hok, hseen.cons_ext _, hlog.cons_ext _⟩, rfl, rfl⟩)
      (by
        rintro q st ⟨ok_s, seen_s, log_s⟩ ⟨rfl, hseen, hlog⟩ hcond hlook
        simp only [slotIntCtxtSpec, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hfresh₂ : q.nonce.2 ∉ seen_s := hseen.not_mem_of_lookupSlot hlook hcond.2
        let c := E.encrypt kStar q.msg q.ad q.nonce.2
        refine ⟨some c, ⟨true, q.nonce.2 :: seen_s, ⟨c, q.ad, q.nonce.2⟩ :: log_s⟩,
          by simp [slotIntCtxtSpec, NonceCipher.intCtxtOracle, hcond.1.1.1.2, hcond.1.2, hfresh₂,
            c],
          ⟨rfl, hseen.cons_both hlook q.nonce.2, hlog.cons_both hlook ⟨c, q.ad, q.nonce.2⟩⟩,
          rfl, rfl⟩)
      (by
        rintro q st ⟨ok_s, seen_s, log_s⟩ ⟨rfl, hseen, hlog⟩ hcond hlook hlen
        simp only [slotIntCtxtSpec, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hfresh₂ : q.nonce.2 ∉ seen_s := hseen.not_mem_of_length_eq hlen q.nonce.2
        let c := E.encrypt kStar q.msg q.ad q.nonce.2
        refine ⟨some c, ⟨true, q.nonce.2 :: seen_s, ⟨c, q.ad, q.nonce.2⟩ :: log_s⟩,
          by simp [slotIntCtxtSpec, NonceCipher.intCtxtOracle, hcond.1.1.1.2, hcond.1.2, hfresh₂,
            c],
          ⟨rfl, hseen.cons_slot_target hlook hlen q.nonce.2,
            hlog.cons_slot_target hlook hlen ⟨c, q.ad, q.nonce.2⟩⟩,
          rfl, by simp [slotIntCtxtSpec, lazyIntCtxtSpec, fillSlotIntCtxtState, c]⟩)
      (fun _ _ _ ⟨hok, hseen, hlog⟩ _ hlook _ k' =>
        ⟨⟨hok, hseen.cons_slot_other hlook (some k') _, hlog.cons_slot_other hlook (some k') _⟩,
          rfl, by simp [slotIntCtxtSpec, lazyIntCtxtSpec, fillSlotIntCtxtState]⟩)
      (fun _ _ _ ⟨hok, hseen, hlog⟩ _ => ⟨⟨hok, hseen, hlog⟩, rfl, rfl⟩)
      (slotIntCtxtFinish validN₁ validN₂ j)
      (fun out single => E.intCtxtWins validN₂ kStar out single)
      (fun out st => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st)
      (fun out st single hc hnone =>
        slotIntCtxtFinish_wins_eq E validN₁ validN₂ j kStar out st single hc.1 hnone hc.2.2)
      A ⟨true, [], [], []⟩ ⟨true, [], []⟩ ⟨rfl, .nil j Prod.mk, .nil j liftF⟩ rfl
  simp only [slotIntCtxtReduction, slotIntCtxtSpec, fillSlotIntCtxtState, List.map_nil] at hperKey ⊢
  simp_rw [hperKey, PMF.map]
  exact bind_runWith_preKey_eq_lazy (lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂)
    (ProbComp.eval sampleKey') j
    (fun out st => (lazyIntCtxtWinSlot E validN₁ validN₂ (ProbComp.eval sampleKey') out st).map
      fun opt => decide (opt = some j))
    (fun kStar out st => PMF.pure (preKeyWinsAtSlot E validN₁ validN₂ j kStar out st))
    (fun kStar out st hgt hk =>
      preKeyWinsAtSlot_eq_lazy_of_gt E validN₁ validN₂ (ProbComp.eval sampleKey') j kStar out st
        hgt hk)
    (fun out st hle =>
      bind_preKeyWinsAtSlot_eq_lazy_of_le E validN₁ validN₂ (ProbComp.eval sampleKey') j out st hle)
    A ⟨true, [], [], []⟩ (Nat.zero_le j)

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

private theorem eval_lazyIntCtxt_eq_ideal [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    let μ := (ProbOracleComp.runWith
      ((lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂).oracle
        (PMF.uniformOfFintype K'))
      A ⟨true, [], [], []⟩).bind
      fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st
    μ.map Option.isSome =
      ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  obtain ⟨heq, hsupp⟩ := eval_lazy_eq_kdfLoop
    (lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂)
    (kdfIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂)
    (PMF.uniformOfFintype K') (memoize fun _ : N₁ => PMF.uniformOfFintype K')
    (lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K'))
    (kdfIntCtxtFinish E validN₁ validN₂) Option.isSome (fun opt => ∀ idx, opt = some idx → idx < q₁)
    q₁ rfl rfl rfl rfl
    (fun cache n₁ h => by
      simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
        memoize_of_none (fun _ : N₁ => PMF.uniformOfFintype K') n₁ cache h)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) forgeryPrefix
    (fun out st hHit hMiss => by
      obtain ⟨h1, h2⟩ := lazyIntCtxtWinSlot_eq_kdfFinish E validN₁ validN₂ q₁ out st hHit
        (fun f hf hok hnone => hMiss f.nonce.1 (by simp [hf]) hok hnone)
      exact ⟨h1, fun opt hmem idx hopt => h2 idx (hopt ▸ hmem)⟩)
    hA ⟨true, [], [], []⟩ rfl
  refine ⟨heq.trans (PRF.eval_idealExperiment_eq_runWith_memoize _).symm,
    fun idx hmem => hsupp (some idx) hmem idx rfl⟩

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
          ((lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂).oracle
            (PMF.uniformOfFintype K'))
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
