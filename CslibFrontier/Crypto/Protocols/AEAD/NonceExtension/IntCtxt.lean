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
  have hfin (a st b)
      (hm : ∀ f, a = some f → st.ok = true → st.cache.lookup f.nonce.1 = none → 1 ≤ b) :
      (kdfIntCtxtFinish E validN₁ validN₂ a st).IsQueryBounded b := by
    rcases a with _ | f
    · exact .pure _ _
    · dsimp only [kdfIntCtxtFinish]
      split_ifs with hc
      · rcases hl : st.cache.lookup f.nonce.1 with _ | _
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
            (hm f rfl (by simp_all) hl)
        · exact .pure _ _
      · exact .pure _ _
  exact (kdfIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂).isQueryBounded forgeryPrefix
    (kdfIntCtxtFinish E validN₁ validN₂)
    (fun a st seen b ha hinv => hfin a st b fun f hf hok hl =>
      absurd hl (lookup_ne_none_of_mem_fst (hinv hok _ (ha _ (by simp [hf])))))
    (fun a st b => hfin a st (b + 1) fun _ _ _ _ => Nat.le_add_left 1 b) hA ⟨true, [], [], []⟩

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
    (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A).IsQueryBounded Q :=
  (slotIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂ sampleKey' j).isQueryBounded_run
    (slotIntCtxtFinish validN₁ validN₂ j) hQ ⟨true, [], [], []⟩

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
  · rintro ⟨m, d, n₁, n₂⟩ st hcond
    simp only [kdfIntCtxtSpec, encQueryPrefix, NonceCipher.intCtxtOracle, validNoncePair,
      extendNonceCipher, Bool.and_assoc] at hcond ⊢
    simp only [hcond, ↓reduceIte, ProbComp.eval_pure]
  · rintro ⟨m, d, n₁, n₂⟩ st hcond
    simp only [kdfIntCtxtSpec, NonceCipher.intCtxtOracle, validNoncePair, Bool.and_assoc] at hcond ⊢
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · rintro (_ | f) st hinv_st
    · simp [kdfIntCtxtFinish, OracleComp.interpret_pure, pmf_norm]
    · dsimp only [kdfIntCtxtFinish, NonceCipher.intCtxtWins, validNoncePair, extendNonceCipher]
      rw [← Bool.and_assoc st.ok (validN₁ f.nonce.1)]
      cases st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)
      · simp [OracleComp.interpret_pure, pmf_norm]
      · simp only [↓reduceIte, Bool.true_and]
        rcases hlook : st.cache.lookup f.nonce.1 with _ | k'
        · simp [OracleComp.interpret_map, ProbOracleComp.interpret_query, pmf_norm]
        · simp [hinv_st _ _ hlook, OracleComp.interpret_pure, pmf_norm]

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

private theorem decide_ite_some_eq_some {b : Bool} {a j : ℕ} :
    decide ((if b then some a else none) = some j) = (b && decide (a = j)) := by
  cases b <;> simp

private theorem isSome_ite_some {b : Bool} {a : ℕ} :
    (if b then some a else none).isSome = b := by
  cases b <;> rfl

private theorem eq_of_ite_some_eq_some {b : Bool} {a idx : ℕ}
    (h : (if b then some a else none) = some idx) : idx = a := by
  cases b <;> simp_all

private theorem preKeyWinsAtSlot_eq_lazy_of_gt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (keyLaw : PMF K') (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hgt : j < st.cache.length)
    (hk : ∀ n₁ k', lookupSlot st.cache n₁ = some (j, k') → k' = kStar) :
    PMF.pure (preKeyWinsAtSlot E validN₁ validN₂ j kStar out st) =
      (lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st).map
        (fun opt => decide (opt = some j)) := by
  rcases out with _ | f
  · simp [preKeyWinsAtSlot, lazyIntCtxtWinSlot]
  · dsimp only [preKeyWinsAtSlot, lazyIntCtxtWinSlot]
    cases st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)
    · simp
    · rcases hlook : lookupSlot st.cache f.nonce.1 with _ | ⟨idx, k'⟩
      · simp only [↓reduceIte, decide_eq_false (Nat.ne_of_gt hgt), Bool.false_and, PMF.map_comp,
          Function.comp_def, decide_ite_some_eq_some, Bool.and_false, ← PMF.map_const keyLaw false,
          Function.const_def]
      · by_cases hidx : idx = j
        · simp only [↓reduceIte, hidx, decide_true, Bool.true_and, PMF.pure_map,
            decide_ite_some_eq_some, Bool.and_true, hk f.nonce.1 k' (hidx ▸ hlook)]
        · simp only [↓reduceIte, decide_eq_false hidx, Bool.false_and, PMF.pure_map,
            decide_ite_some_eq_some, Bool.and_false]

private theorem bind_preKeyWinsAtSlot_eq_lazy_of_le [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂))) (st : KdfIntCtxtState C D N₁ N₂ K')
    (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar => PMF.pure (preKeyWinsAtSlot E validN₁ validN₂ j kStar out st)) =
      (lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st).map
        (fun opt => decide (opt = some j)) := by
  rcases out with _ | f
  · simp [preKeyWinsAtSlot, lazyIntCtxtWinSlot, PMF.bind_const]
  · dsimp only [preKeyWinsAtSlot, lazyIntCtxtWinSlot]
    cases st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)
    · simp [PMF.bind_const]
    · rcases hlook : lookupSlot st.cache f.nonce.1 with _ | ⟨idx, k'⟩
      · simp only [↓reduceIte, Bool.true_and, PMF.map, pmf_norm, decide_ite_some_eq_some,
          Bool.and_comm]
      · simp only [↓reduceIte, decide_eq_false (Nat.ne_of_lt ((lookupSlot_lt hlook).trans_le hle)),
          Bool.false_and, PMF.bind_const, PMF.pure_map, decide_ite_some_eq_some, Bool.and_false]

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
  rcases out with _ | ⟨ct, ad, n₁, n₂⟩
  · simp [slotIntCtxtFinish, preKeyWinsAtSlot]
  · dsimp only [preKeyWinsAtSlot, fillSlotIntCtxtState, slotIntCtxtFinish]
    rw [lookupSlot_map_getD, List.length_map]
    rcases hlook : lookupSlot st.slots n₁ with _ | ⟨idx, o⟩
    · simp only [Option.map_none]
      cases hc : st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
          decide (st.slots.length = j)
      · simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp [hok_s, hc.1.1.2, hlog.not_mem_of_length_eq hc.2]
    · simp only [Option.map_some]
      cases hc : st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
          decide (idx = j)
      · simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp [hok_s, hc.1.1.2, hlog.not_mem_of_lookupSlot (x := ⟨ct, ad, n₂⟩)
          (hc.2 ▸ (hnone n₁ idx o hlook).mpr hc.2 ▸ hlook) hc.1.2]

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
  refine bind_runWith_slotReduction_eq_lazy
    (slotIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂ sampleKey' j)
    (lazyIntCtxtSpec (C := C) (D := D) E validMsg validN₁ validN₂) fillSlotIntCtxtState
    (fun st (s : NonceCipher.IntCtxtState C D N₂) => s.ok = true ∧
      SlotListCoupled j st.slots Prod.mk s.seen st.seen ∧
      SlotListCoupled j st.slots liftF s.log st.log)
    (fun kStar q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s))
    rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ ⟨hok, hs, hl⟩ _ _ _ => ⟨⟨hok, hs.cons_ext _, hl.cons_ext _⟩, rfl, rfl⟩)
    ?_ ?_
    (fun _ _ _ _ ⟨hok, hs, hl⟩ _ hlook _ k' =>
      ⟨⟨hok, hs.cons_slot_other hlook (some k') _, hl.cons_slot_other hlook (some k') _⟩, rfl, rfl⟩)
    (fun _ _ _ _ h _ => ⟨h, rfl, rfl⟩)
    (slotIntCtxtFinish validN₁ validN₂ j) (fun kStar => E.intCtxtWins validN₂ kStar)
    (preKeyWinsAtSlot E validN₁ validN₂ j)
    (fun out st => (lazyIntCtxtWinSlot E validN₁ validN₂ (ProbComp.eval sampleKey') out st).map
      fun opt => decide (opt = some j))
    (fun kStar out st s hc hn =>
      slotIntCtxtFinish_wins_eq E validN₁ validN₂ j kStar out st s hc.1 hn hc.2.2)
    (preKeyWinsAtSlot_eq_lazy_of_gt E validN₁ validN₂ (ProbComp.eval sampleKey') j)
    (bind_preKeyWinsAtSlot_eq_lazy_of_le E validN₁ validN₂ (ProbComp.eval sampleKey') j)
    A ⟨true, [], [], []⟩ ⟨true, [], []⟩ ⟨true, [], [], []⟩
    ⟨rfl, .nil j Prod.mk, .nil j liftF⟩ rfl (fun _ => rfl) rfl
  · rintro kStar q st ⟨_, ss, ls⟩ ⟨rfl, hs, hl⟩ hc hlook
    simp only [slotIntCtxtSpec, Bool.and_eq_true, decide_eq_true_eq] at hc
    let c := E.encrypt kStar q.msg q.ad q.nonce.2
    exact ⟨some c, ⟨true, q.nonce.2 :: ss, ⟨c, q.ad, q.nonce.2⟩ :: ls⟩,
      by simp [slotIntCtxtSpec, NonceCipher.intCtxtOracle, hc.1.1.1.2, hc.1.2,
        hs.not_mem_of_lookupSlot hlook hc.2, c],
      ⟨rfl, hs.cons_both hlook _, hl.cons_both hlook _⟩, rfl, rfl⟩
  · rintro kStar q st ⟨_, ss, ls⟩ ⟨rfl, hs, hl⟩ hc hlook hlen
    simp only [slotIntCtxtSpec, Bool.and_eq_true, decide_eq_true_eq] at hc
    let c := E.encrypt kStar q.msg q.ad q.nonce.2
    exact ⟨some c, ⟨true, q.nonce.2 :: ss, ⟨c, q.ad, q.nonce.2⟩ :: ls⟩,
      by simp [slotIntCtxtSpec, NonceCipher.intCtxtOracle, hc.1.1.1.2, hc.1.2,
        hs.not_mem_of_length_eq hlen _, c],
      ⟨rfl, hs.cons_slot_target hlook hlen _, hl.cons_slot_target hlook hlen _⟩, rfl, rfl⟩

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
  rcases out with _ | f
  · simp [lazyIntCtxtWinSlot, kdfIntCtxtFinish, runWith_norm]
  · dsimp only [lazyIntCtxtWinSlot, kdfIntCtxtFinish]
    cases hc : st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)
    · simp [runWith_norm, pmf_norm]
    · have hok : st.ok = true := by simp_all
      simp only [↓reduceIte, ← lookupSlot_snd_eq_lookup]
      rcases hlook : lookupSlot st.cache f.nonce.1 with _ | ⟨idx, k'⟩
      · have hlookM := (lookupSlot_snd_eq_lookup st.cache f.nonce.1).symm.trans (congrArg _ hlook)
        simp only [Option.map_none, runWith_norm, memoize_of_none _ _ _ hlookM,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pmf_norm]
        exact ⟨by simp only [PMF.map, pmf_norm, isSome_ite_some], fun idx hmem =>
          let ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          eq_of_ite_some_eq_some heq ▸ hMiss f rfl hok hlook⟩
      · exact ⟨by simp only [Option.map_some, runWith_norm, pmf_norm, isSome_ite_some],
          fun idx hmem => eq_of_ite_some_eq_some ((PMF.mem_support_pure_iff _ _).mp hmem).symm ▸
            (lookupSlot_lt hlook).trans_le (hHit hok)⟩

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
    (fun out st hHit hMiss =>
      let ⟨h1, h2⟩ := lazyIntCtxtWinSlot_eq_kdfFinish E validN₁ validN₂ q₁ out st hHit
        (fun f hf hok hnone => hMiss f.nonce.1 (by simp [hf]) hok hnone)
      ⟨h1, fun _ hmem idx hopt => h2 idx (hopt ▸ hmem)⟩)
    hA ⟨true, [], [], []⟩ rfl
  exact ⟨heq.trans (PRF.eval_idealExperiment_eq_runWith_memoize _).symm,
    fun idx hmem => hsupp (some idx) hmem idx rfl⟩

private theorem succProbability_isSome_eq_sum (μ : PMF (Option ℕ)) (q₁ : ℕ)
    (hsupp : ∀ idx, some idx ∈ μ.support → idx < q₁) :
    Game.succProbability (μ.map Option.isSome) =
      ∑ j ∈ Finset.range q₁, Game.succProbability (μ.map fun opt => decide (opt = some j)) := by
  apply NNReal.eq
  simp only [Game.coe_succProbability, NNReal.coe_sum, PMF.map_apply, eq_comm (a := true),
    decide_eq_true_eq, tsum_ite_eq]
  rw [tsum_option_eq, ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, zero_add]
  congr 1
  exact tsum_eq_sum fun idx hnot => Classical.byContradiction fun hnz =>
    hnot (Finset.mem_range.mpr (hsupp idx ((PMF.mem_support_iff μ (some idx)).mpr hnz)))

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
  obtain ⟨hideal, hsupp⟩ := eval_lazyIntCtxt_eq_ideal E validMsg validN₁ validN₂ hA
  rw [NonceCipher.intCtxtAdvantage,
    show ProbComp.eval ((extendNonceCipher kdf E).intCtxtExperiment (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A) =
      ProbComp.eval (PRF.realExperiment kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) from
      by simp only [NonceCipher.eval_intCtxtExperiment, PRF.eval_realExperiment,
           ProbComp.eval_uniform, eval_run_kdfIntCtxtReduction]
         rfl,
    ← Game.advantage_pure_false]
  refine (Game.advantage_triangle _
    (ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)))
    _).trans_eq ?_
  simp only [Game.advantage_pure_false, PRF.advantage, ← hideal,
    succProbability_isSome_eq_sum _ q₁ hsupp, NonceCipher.intCtxtAdvantage,
    eval_intCtxtExperiment_slotIntCtxtReduction, hSample]

/-! ### 4. Concrete single-prefix INT-CTXT non-vacuity witness -/

section NonVacuity

/-- One-time MAC `NonceCipher` on `Bool` with singleton message and nonce spaces `Unit`: an
adversary making zero queries guesses the uniform tag with probability `1 / 2`, while any query
logs the unique valid tag `⟨k, (), ()⟩` and prevents any fresh forgery. -/
private def macCipher : NonceCipher Bool Unit Unit Bool Unit where
  encrypt k _ _ _ := k
  decrypt k c _ _ := if c == k then some () else none

private theorem macCipher_correct : macCipher.Correct :=
  fun k ⟨⟩ _ _ => by simp [macCipher]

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
    rcases out with _ | ⟨c, ⟨⟩, ⟨⟩⟩
    · simp [runWith_norm]
    · by_cases hck : c = k <;> simp [runWith_norm, NonceCipher.intCtxtWins, macCipher, hck, hlog]
  | sample_bind _ _ ih =>
    simp only [runWith_norm, pmf_norm, ih _ st hlog, PMF.bind_const]
  | query_bind _ _ ih =>
    simp only [runWith_norm, pmf_norm, NonceCipher.intCtxtOracle]
    split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
    · exact ih _ _ (.tail _ hlog)
    · exact ih _ _ hlog

private theorem intCtxtAdvantage_macCipher_le_half
    (B : ProbOracleComp (fun _ : NonceCipher.EncQuery Unit Unit Unit => Option Bool)
      (Option (NonceCipher.Forgery Bool Unit Unit))) :
    macCipher.intCtxtAdvantage (ProbComp.uniform Bool) (fun _ => true) (fun _ => true) B ≤
      (1 : ℝ≥0) / 2 := by
  rw [NonceCipher.intCtxtAdvantage, NonceCipher.eval_intCtxtExperiment, ProbComp.eval_uniform,
    ← NNReal.coe_le_coe, Game.coe_succProbability]
  refine (ENNReal.toReal_mono (by simp) (?_ : _ ≤ (1 : ℝ≥0∞) / 2)).trans_eq (by simp)
  induction B using ProbOracleComp.induction with
  | pure out =>
    rcases out with _ | ⟨c, ⟨⟩, ⟨⟩⟩
    · simp [runWith_norm]
    · simp only [runWith_norm, pmf_norm, NonceCipher.intCtxtWins_some, List.not_mem_nil,
        not_false_eq_true, decide_true, Bool.and_self, Bool.true_and, macCipher, PMF.bind_apply,
        PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
      cases c <;> simp [one_div]
  | sample_bind _ _ ih =>
    simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_apply]
    exact (tsum_le_tsum fun r => mul_le_mul_right (ih r) _).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  | query_bind q cont _ =>
    rcases q with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
    have hstep (k : Bool) : ProbComp.eval
        (macCipher.intCtxtOracle (fun _ => true) (fun _ => true) k ⟨(), (), ()⟩ ⟨true, [], []⟩) =
        PMF.pure (some k, ⟨true, [()], [⟨k, (), ()⟩]⟩) := by
      simp [NonceCipher.intCtxtOracle, macCipher]
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind]
    simp [fun k => runWith_macCipher_logged k ⟨true, [()], [⟨k, (), ()⟩]⟩ List.mem_cons_self
      (cont (some k)), PMF.bind_const]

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
