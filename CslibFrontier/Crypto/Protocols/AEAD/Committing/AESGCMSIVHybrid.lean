/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.MRAE
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 8452 AES-GCM-SIV Per-Nonce Key-Derivation and Multi-Nonce MRAE Hybrid Reductions

This module proves the per-nonce key-derivation (`mraeKdfReduction`) and multi-nonce independent-key
hybrid (`mraeSingleNonceHybrid`) `NonceBased.MRAE` reductions for RFC 8452 `AEAD_AES_128_GCM_SIV`
and `AEAD_AES_256_GCM_SIV`.

## Exact scope and tracked follow-up

* `mraeAdvantage_gcmSivCipher128_le_indepKey` and `mraeAdvantage_gcmSivCipher256_le_indepKey` reduce
  multi-nonce `MRAE` of `gcmSivCipher128` / `gcmSivCipher256` to master-key PRP advantage plus the
  exact `(4 * Q).choose 2 / 2 ^ 128` (resp. `(6 * Q).choose 2 / 2 ^ 128`) KDF switching term plus
  the idealized independent-per-nonce-key MRAE game `mraeIndepKeyRealExperiment`.
* `mraeIndepKeyAdvantage_le_sum_single` reduces `mraeIndepKeyRealExperiment` over any finite
  injective `u`-nonce schedule `nonces : Fin u ↪ N` (covering every `validNonce`) to the sum of `u`
  single-nonce MRAE advantages via `mraeSingleNonceHybrid`.
* Combining both steps yields `mraeAdvantage_gcmSivCipher128_le_sum_singleNonce` and
  `mraeAdvantage_gcmSivCipher256_le_sum_singleNonce`, which stop at the sum of `u` single-nonce
  `gcmSivSingleKeyCipher` MRAE advantages. Reducing single-nonce `gcmSivSingleKeyCipher` MRAE
  further to per-nonce PRP security and `prob_gcmSivTagInput_collision_le` is left as a follow-up
  tracked under issue `#18414`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeIndepKeyRealExperiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfHandler`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfReduction`: concrete MRAE advantage, independent
  per-nonce key experiment, and explicit KDF PRF reduction.
* `Cslib.Crypto.Protocols.AEAD.Committing.nonceIdx`: decidable lookup of a nonce index in a finite
  injective schedule `Fin u ↪ N`.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeMultiNonceHybridOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeMultiNonceHybridExperiment`: `j`-th hybrid MRAE
  oracle and experiment interpolating between `mraeIndepKeyRealExperiment` and
  `mraeIdealExperiment`.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHandler`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHybrid`: explicit `j`-th single-nonce
  MRAE hybrid reduction.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isQueryBounded_mraeKdfReduction`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_derivedKeyCipher_le_indepKey`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher128_le_indepKey`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher256_le_indepKey`: per-nonce
  KDF MRAE reduction steps.
* `Cslib.Crypto.Protocols.AEAD.Committing.isQueryBounded_mraeSingleNonceHybrid`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeIndepKeyAdvantage_le_sum_single`: multi-nonce
  independent-key hybrid reduction to the sum of `u` single-nonce MRAE advantages.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher128_le_sum_singleNonce`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher256_le_sum_singleNonce`:
  combined KDF + multi-nonce hybrid bounds reducing `gcmSivCipher128` / `gcmSivCipher256` MRAE to
  master-key PRP, KDF switching, and `u` single-nonce `gcmSivSingleKeyCipher` MRAE advantages.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 1. Per-nonce key-derivation `NonceBased.MRAE` reduction -/

section MRAEReduction

variable {K K' M D C N : Type}

/-- Concrete MRAE distinguishing advantage between `NonceCipher.mraeRealExperiment` and
`NonceCipher.mraeIdealExperiment`. -/
@[expose]
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
noncomputable def mraeAdvantage [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (E.mraeRealExperiment sampleKey validMsg validNonce adversary))
    (ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary))

/-- Idealized per-nonce independent-key MRAE real experiment: draws an independent uniform subkey
`keys n ← Uniform K'` for every nonce `n` and evaluates `inner` under `keys n`. -/
@[expose]
-- negative-witness: exempt (intermediate hybrid game inside multi-nonce MRAE reduction)
noncomputable def mraeIndepKeyRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ProbComp Bool :=
  (derivedKeyCipher (fun (f : N → K') n => f n) inner).mraeRealExperiment
    (ProbComp.uniform (N → K')) validMsg validNonce adversary

/-- Stateful MRAE-to-KDF PRF handler: on each admissible encryption or decryption query with nonce
`n`, queries the external KDF oracle `N → K'` for the per-nonce subkey and runs `inner`. -/
@[expose]
def mraeKdfHandler [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) (ProbOracleComp (fun _ : N => K'))
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        (fun k' =>
          let ct := inner.encrypt k' q.msg q.ad q.nonce
          (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N => K') q.nonce
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        (fun k' => (inner.decrypt k' q.ct q.ad q.nonce, st)) <$>
          ProbOracleComp.query (spec := fun _ : N => K') q.nonce
      else
        pure (none, st)

/-- Explicit KDF PRF distinguisher reducing MRAE of `derivedKeyCipher kdf inner` to PRF security
of `kdf`. -/
@[expose]
def mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbOracleComp (fun _ : N => K') Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (mraeKdfHandler inner validMsg validNonce))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `mraeKdfReduction` makes at most `1` KDF query per MRAE query (`Q` MRAE queries → `≤ Q` KDF
queries). -/
theorem isQueryBounded_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool} {Q : ℕ}
    (hQ : adversary.IsQueryBounded Q) :
    (mraeKdfReduction inner validMsg validNonce adversary).IsQueryBounded Q := by
  have hstep : ∀ (q : EncQuery M D N ⊕ DecQuery C D N) (st : MRAEState M D C N),
      (mraeKdfHandler inner validMsg validNonce q st).IsQueryBounded 1 := fun q st => by
    cases q <;> simp only [mraeKdfHandler] <;> split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact OracleComp.IsCostBounded.pure _ 1
  unfold mraeKdfReduction
  exact OracleComp.IsCostBounded.bind_pure
    (ProbOracleComp.IsCostBounded.run_interpret hstep hQ ⟨true, [], []⟩)

private theorem run_mraeKdfReduction_eq {K : Type} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (kdf : K → N → K') (inner : NonceCipher K' M D C N) (validMsg : M → Bool)
    (validNonce : N → Bool) (k : K)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval
        ((mraeKdfReduction inner validMsg validNonce adversary).run (fun n => pure (kdf k n))) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((derivedKeyCipher kdf inner).mraeRealOracle validMsg validNonce k q st))
        adversary ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeKdfReduction, runWith_norm, pmf_norm]
  rw [PMF.map]
  congr 1
  congr 1
  funext q st
  cases q <;> simp only [StateT.run, mraeKdfHandler, mraeRealOracle, derivedKeyCipher] <;>
    split_ifs <;> simp [runWith_norm, pmf_norm]

/-- Against `PRF.realExperiment kdf`, `mraeKdfReduction` reproduces `(derivedKeyCipher kdf
inner).mraeRealExperiment` identically. -/
theorem eval_prfRealExperiment_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K] [Nonempty K] (kdf : K → N → K')
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (PRF.realExperiment kdf (mraeKdfReduction inner validMsg validNonce adversary)) =
      ProbComp.eval ((derivedKeyCipher kdf inner).mraeRealExperiment (ProbComp.uniform K)
        validMsg validNonce adversary) := by
  simp only [PRF.realExperiment, eval_mraeRealExperiment, ProbComp.eval_bind]
  exact congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform K)))
    (funext fun k => run_mraeKdfReduction_eq kdf inner validMsg validNonce k adversary)

/-- Against `PRF.idealExperiment`, `mraeKdfReduction` reproduces `mraeIndepKeyRealExperiment`
identically. -/
theorem eval_prfIdealExperiment_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (PRF.idealExperiment (mraeKdfReduction inner validMsg validNonce adversary)) =
      ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) := by
  simp only [PRF.idealExperiment, mraeIndepKeyRealExperiment, eval_mraeRealExperiment,
    ProbComp.eval_bind]
  exact congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (N → K'))))
    (funext fun f => run_mraeKdfReduction_eq (fun (g : N → K') n => g n) inner validMsg
      validNonce f adversary)

/-- **Per-nonce KDF MRAE hop**: reducing `(derivedKeyCipher kdf inner).mraeAdvantage` to the KDF's
PRF advantage plus the idealized per-nonce independent-key MRAE advantage. -/
theorem mraeAdvantage_derivedKeyCipher_le_indepKey [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K] [Nonempty K] [Fintype N] [Fintype K'] [Nonempty K']
    (kdf : K → N → K') (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    mraeAdvantage (derivedKeyCipher kdf inner) (ProbComp.uniform K) sampleCt validMsg validNonce
        adversary ≤
      PRF.advantage kdf (mraeKdfReduction inner validMsg validNonce adversary) +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary))
          (ProbComp.eval
            (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary)) := by
  unfold mraeAdvantage PRF.advantage
  rw [eval_prfRealExperiment_mraeKdfReduction, eval_prfIdealExperiment_mraeKdfReduction]
  exact Game.advantage_triangle _ _ _

/-- **Per-nonce KDF step for RFC 8452 `AEAD_AES_128_GCM_SIV` MRAE**: bounds `gcmSivCipher128` MRAE
advantage by the master-key PRP advantage of `gcmSivKdf128ToBlockCipher (mraeKdfReduction ... A)`,
the exact `(4 * Q).choose 2 / 2 ^ 128` KDF switching term, and the idealized independent-per-nonce-
key `mraeIndepKeyRealExperiment` advantage (single-nonce SIV MRAE tracked under `#18414`). -/
theorem mraeAdvantage_gcmSivCipher128_le_indepKey
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher128 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 16))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf128ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((4 * Q).choose 2 : ℝ) / 2 ^ 128 +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            validMsg validNonce adversary))
          (ProbComp.eval (mraeIdealExperiment (D := List Byte) sampleCt validMsg validNonce
            adversary)) := by
  have h1 := NNReal.coe_le_coe.mpr (mraeAdvantage_derivedKeyCipher_le_indepKey
    (gcmSivDeriveKeys128 (fun k => ⇑(P k))) (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
    sampleCt validMsg validNonce adversary)
  have h2 := prfAdvantage_gcmSivDeriveKeys128_le P
    (isQueryBounded_mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
      validMsg validNonce hQ)
  rw [NNReal.coe_add] at h1
  exact h1.trans (add_le_add h2 le_rfl)

/-- **Per-nonce KDF step for RFC 8452 `AEAD_AES_256_GCM_SIV` MRAE**: same per-nonce key-derivation
reduction with 6 block-cipher calls per nonce and switching term `(6 * Q).choose 2 / 2 ^ 128`
(single-nonce SIV MRAE tracked under `#18414`). -/
theorem mraeAdvantage_gcmSivCipher256_le_indepKey
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher256 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 32))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf256ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((6 * Q).choose 2 : ℝ) / 2 ^ 128 +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            validMsg validNonce adversary))
          (ProbComp.eval (mraeIdealExperiment (D := List Byte) sampleCt validMsg validNonce
            adversary)) := by
  have h1 := NNReal.coe_le_coe.mpr (mraeAdvantage_derivedKeyCipher_le_indepKey
    (gcmSivDeriveKeys256 (fun k => ⇑(P k))) (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
    sampleCt validMsg validNonce adversary)
  have h2 := prfAdvantage_gcmSivDeriveKeys256_le P
    (isQueryBounded_mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
      validMsg validNonce hQ)
  rw [NNReal.coe_add] at h1
  exact h1.trans (add_le_add h2 le_rfl)

end MRAEReduction

/-! ### 2. Multi-nonce hybrid over independent per-nonce SIV keys -/

section MultiNonceHybrid

variable {K' M D C N : Type}

/-- Decidable lookup of the index `i : Fin u` of a nonce in a finite injective schedule `nonces`. -/
@[expose]
def nonceIdx {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (n : N) : Option (Fin u) :=
  (List.finRange u).find? fun i => decide (nonces i = n)

/-- `nonceIdx nonces n = some i` iff `nonces i = n`. -/
@[simp, scoped grind =]
theorem nonceIdx_eq_some_iff {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (n : N) (i : Fin u) :
    nonceIdx nonces n = some i ↔ nonces i = n := by
  constructor
  · intro h
    have hs := List.find?_some (by simpa [nonceIdx] using h)
    exact of_decide_eq_true hs
  · intro h
    cases hf : nonceIdx nonces n with
    | none =>
      simp only [nonceIdx, List.find?_eq_none, decide_eq_true_eq] at hf
      exact absurd h (hf i (List.mem_finRange i))
    | some j =>
      have hs := List.find?_some (by simpa [nonceIdx] using hf)
      exact congrArg some (nonces.injective ((of_decide_eq_true hs).trans h.symm))

/-- Looking up `nonces i` returns `some i`. -/
@[simp, scoped grind =]
theorem nonceIdx_apply {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (i : Fin u) :
    nonceIdx nonces (nonces i) = some i :=
  (nonceIdx_eq_some_iff nonces (nonces i) i).mpr rfl

/-- `j`-th hybrid multi-nonce MRAE oracle: nonces with index `< j` are answered ideally
(`sampleCt` / `none`), and nonces with index `≥ j` use independent uniform keys `keys i`. -/
@[expose]
def mraeMultiNonceHybridOracle {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : ℕ)
    (keys : Fin u → K') (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j then do
            let ct ← sampleCt q.msg
            return (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
          else
            let ct := inner.encrypt (keys i) q.msg q.ad q.nonce
            pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
        | none =>
          pure (none, ⟨false, st.seenQueries, st.log⟩)
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j then pure (none, st)
          else pure (inner.decrypt (keys i) q.ct q.ad q.nonce, st)
        | none => pure (none, st)
      else pure (none, st)

/-- `j`-th hybrid experiment interpolating between `mraeIndepKeyRealExperiment` (`j = 0`) and
`mraeIdealExperiment` (`j = u`). -/
@[expose]
-- negative-witness: exempt (intermediate hybrid game inside multi-nonce MRAE reduction)
noncomputable def mraeMultiNonceHybridExperiment {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : ℕ)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ProbComp Bool := do
  let keys ← ProbComp.uniform (Fin u → K')
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces j keys))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Stateful handler for the `j`-th single-nonce hybrid reduction: answers nonce indices `< j`
ideally, forwards nonce `nonces j` to the external single-key MRAE challenger, and answers nonce
indices `> j` with locally sampled independent keys `keys i`. -/
@[expose]
def mraeSingleNonceHandler {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N)
      (ProbOracleComp
        (Sum.elim (fun _ : EncQuery M D N => Option C) (fun _ : DecQuery C D N => Option M)))
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j.val then
            (fun ct => (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)) <$>
              ProbOracleComp.sample (sampleCt q.msg)
          else if i = j then
            (fun opt =>
              match opt with
              | some ct => (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
              | none => (none, ⟨false, st.seenQueries, st.log⟩)) <$>
              ProbOracleComp.query
                (spec := Sum.elim (fun _ : EncQuery M D N => Option C)
                  (fun _ : DecQuery C D N => Option M)) (Sum.inl q)
          else
            let ct := inner.encrypt (keys i) q.msg q.ad q.nonce
            pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
        | none =>
          pure (none, ⟨false, st.seenQueries, st.log⟩)
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j.val then pure (none, st)
          else if i = j then
            (fun opt => (opt, st)) <$>
              ProbOracleComp.query
                (spec := Sum.elim (fun _ : EncQuery M D N => Option C)
                  (fun _ : DecQuery C D N => Option M)) (Sum.inr q)
          else pure (inner.decrypt (keys i) q.ct q.ad q.nonce, st)
        | none => pure (none, st)
      else pure (none, st)

/-- Explicit `j`-th single-nonce MRAE hybrid reduction: interpolates between hybrid `j` and hybrid
`j + 1` by embedding the external single-key MRAE challenger at nonce `nonces j`. -/
@[expose]
noncomputable def mraeSingleNonceHybrid {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool := do
  let keys ← ProbOracleComp.sample (ProbComp.uniform (Fin u → K'))
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `mraeSingleNonceHybrid` forwards at most `1` external query per MRAE query of `adversary`. -/
theorem isQueryBounded_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool} {Q : ℕ}
    (hQ : adversary.IsQueryBounded Q) :
    (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary).IsQueryBounded
      Q := by
  have hstep : ∀ (keys : Fin u → K') (q : EncQuery M D N ⊕ DecQuery C D N)
      (st : MRAEState M D C N),
      (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q st).IsQueryBounded
        1 := fun keys q st => by
    cases q with
    | inl eq =>
      simp only [mraeSingleNonceHandler]
      split_ifs
      · cases nonceIdx nonces eq.nonce with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some i =>
          dsimp only
          split_ifs
          · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
          · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)
          · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
    | inr dq =>
      simp only [mraeSingleNonceHandler]
      split_ifs
      · cases nonceIdx nonces dq.nonce with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some i =>
          dsimp only
          split_ifs
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)
          · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
  unfold mraeSingleNonceHybrid
  exact ProbOracleComp.isCostBounded_sample_bind fun keys =>
    OracleComp.IsCostBounded.bind_pure
      (ProbOracleComp.IsCostBounded.run_interpret (hstep keys) hQ ⟨true, [], []⟩)

/-- Hybrid `0` of `mraeMultiNonceHybridExperiment` equals `mraeIndepKeyRealExperiment`. -/
theorem eval_mraeMultiNonceHybridExperiment_zero {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces 0
        adversary) =
      ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) := by
  simp only [mraeMultiNonceHybridExperiment, mraeIndepKeyRealExperiment, eval_mraeRealExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, runWith_norm]
  rw [← PMF.uniformOfFintype_map_comp_dep (R := fun _ => K') nonces.injective, PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (N → K'))) (funext fun f => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.map]
  congr 1
  congr 1
  funext q st
  cases q with
  | inl eq =>
    simp only [mraeMultiNonceHybridOracle, mraeRealOracle, derivedKeyCipher]
    split_ifs with hcond
    · obtain ⟨i, hi⟩ := hvalid eq.nonce (by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2)
      simp [(nonceIdx_eq_some_iff nonces eq.nonce i).mpr hi, hi]
    · rfl
  | inr dq =>
    simp only [mraeMultiNonceHybridOracle, mraeRealOracle, derivedKeyCipher]
    split_ifs with hcond
    · obtain ⟨i, hi⟩ := hvalid dq.nonce (by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2)
      simp [(nonceIdx_eq_some_iff nonces dq.nonce i).mpr hi, hi]
    · rfl

/-- Hybrid `u` of `mraeMultiNonceHybridExperiment` equals `mraeIdealExperiment`. -/
theorem eval_mraeMultiNonceHybridExperiment_u {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces u
        adversary) =
      ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) := by
  simp only [mraeMultiNonceHybridExperiment, eval_mraeIdealExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have hfixed (keys : Fin u → K') :
      (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces u keys q st))
          adversary ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
          adversary ⟨true, []⟩).map (fun (guess, st) => st.ok && guess) := by
    let proj : MRAEState M D C N → MRAEIdealState M D N := fun st => ⟨st.ok, st.seenQueries⟩
    have hsim := ProbOracleComp.runWith_map_state
      (fun q st => ProbComp.eval
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces u keys q st))
      (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
      proj (fun q st => by
        cases q with
        | inl eq =>
          simp only [mraeMultiNonceHybridOracle, mraeIdealOracle, proj]
          split_ifs with hcond
          · obtain ⟨i, hi⟩ := hvalid eq.nonce
              (by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2)
            simp [(nonceIdx_eq_some_iff nonces eq.nonce i).mpr hi, i.isLt, pmf_norm,
              Function.comp_def]
          · simp [pmf_norm]
        | inr dq =>
          simp only [mraeMultiNonceHybridOracle, mraeIdealOracle, proj]
          split_ifs with hcond
          · obtain ⟨i, hi⟩ := hvalid dq.nonce
              (by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2)
            simp [(nonceIdx_eq_some_iff nonces dq.nonce i).mpr hi, i.isLt, pmf_norm]
          · simp [pmf_norm])
      adversary ⟨true, [], []⟩
    simpa only [PMF.map_comp, Function.comp_def, proj] using
      congrArg (PMF.map fun p : Bool × MRAEIdealState M D N => p.2.ok && p.1) hsim
  trans (PMF.uniformOfFintype (Fin u → K')).bind fun _ =>
    (ProbOracleComp.runWith
      (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
      adversary ⟨true, []⟩).map fun (guess, st) => st.ok && guess
  · exact congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K')))
      (funext fun keys => by
        rw [ProbOracleComp.eval_run_interpret_eq_runWith]
        exact hfixed keys)
  · exact PMF.bind_const _ _

/-- Shared simulation engine for `mraeSingleNonceHandler` against any external single-nonce oracle
`extOracle` (instantiated for both the real oracle at hybrid `j` and the ideal oracle at `j + 1`):
handles every non-`j` branch once and asks only for invariant/step agreement at `i = j`. -/
private theorem runWith_mraeSingleNonceHandler_eq {u : ℕ} {ESt : Type}
    [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys keys' : Fin u → K') (thresh : ℕ)
    (hkeys_ne : ∀ i : Fin u, i ≠ j → keys' i = keys i)
    (hlt_iff : ∀ i : Fin u, i ≠ j → (i.val < thresh ↔ i.val < j.val))
    (extOracle : (q : EncQuery M D N ⊕ DecQuery C D N) → StateT ESt PMF
      (Sum.elim (fun _ => Option C) (fun _ => Option M) q))
    (extOk : ESt → Bool) (inv : MRAEState M D C N → ESt → Prop) (est₀ : ESt)
    (hinv₀ : inv ⟨true, [], []⟩ est₀)
    (hinv_ok : ∀ lst est, inv lst est → extOk est = true)
    (hinv_mono : ∀ lst est eq ct, inv lst est →
      inv ⟨true, eq :: lst.seenQueries, ⟨ct, eq.ad, eq.nonce⟩ :: lst.log⟩ est)
    (hinv_fail : ∀ lst est, inv lst est → inv ⟨false, lst.seenQueries, lst.log⟩ est)
    (hEncJ_inv : ∀ eq lst est opt est', inv lst est →
      (lst.ok && validMsg eq.msg && validNonce eq.nonce && decide (eq ∉ lst.seenQueries)) = true →
      eq.nonce = nonces j → (opt, est') ∈ (extOracle (Sum.inl eq) est).support →
      inv (match opt with
        | some ct => ⟨true, eq :: lst.seenQueries, ⟨ct, eq.ad, eq.nonce⟩ :: lst.log⟩
        | none => ⟨false, lst.seenQueries, lst.log⟩) est')
    (hEncJ_step : ∀ eq lst est, inv lst est →
      (lst.ok && validMsg eq.msg && validNonce eq.nonce && decide (eq ∉ lst.seenQueries)) = true →
      eq.nonce = nonces j →
      ((extOracle (Sum.inl eq) est).map fun (opt, est') =>
        (opt, (match opt with
          | some ct =>
            ⟨extOk est' && true, eq :: lst.seenQueries, ⟨ct, eq.ad, eq.nonce⟩ :: lst.log⟩
          | none => ⟨extOk est' && false, lst.seenQueries, lst.log⟩ : MRAEState M D C N))) =
        if j.val < thresh then
          (ProbComp.eval (sampleCt eq.msg)).map fun ct =>
            (some ct, (⟨true, eq :: lst.seenQueries,
              ⟨ct, eq.ad, eq.nonce⟩ :: lst.log⟩ : MRAEState M D C N))
        else
          PMF.pure (some (inner.encrypt (keys' j) eq.msg eq.ad eq.nonce),
            (⟨true, eq :: lst.seenQueries,
              ⟨inner.encrypt (keys' j) eq.msg eq.ad eq.nonce, eq.ad, eq.nonce⟩ :: lst.log⟩ :
                MRAEState M D C N)))
    (hDecJ_inv : ∀ dq lst est opt est', inv lst est →
      (lst.ok && validNonce dq.nonce && decide (dq ∉ lst.log)) = true →
      dq.nonce = nonces j → (opt, est') ∈ (extOracle (Sum.inr dq) est).support → inv lst est')
    (hDecJ_step : ∀ dq lst est, inv lst est →
      (lst.ok && validNonce dq.nonce && decide (dq ∉ lst.log)) = true →
      dq.nonce = nonces j →
      ((extOracle (Sum.inr dq) est).map fun (opt, est') =>
          (opt, (⟨extOk est' && lst.ok, lst.seenQueries, lst.log⟩ : MRAEState M D C N))) =
        if j.val < thresh then PMF.pure (none, lst)
        else PMF.pure (inner.decrypt (keys' j) dq.ct dq.ad dq.nonce, lst))
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    (ProbOracleComp.runWith extOracle
        (do
          let res ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys))
            adversary).run ⟨true, [], []⟩
          return (res.2.ok && res.1)) est₀).map (fun (b, est) => extOk est && b) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces thresh keys' q st))
        adversary ⟨true, [], []⟩).map (fun (b, st) => st.ok && b) := by
  let rep : MRAEState M D C N → ESt → MRAEState M D C N :=
    fun lst est => ⟨extOk est && lst.ok, lst.seenQueries, lst.log⟩
  have hInvStep : ∀ q lst est, inv lst est → ∀ a lst' est',
      ((a, lst'), est') ∈
        (ProbOracleComp.runWith extOracle
          ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
          est).support →
      inv lst' est' := fun q lst est hinv a lst' est' hmem => by
    cases q with
    | inl eq =>
      simp only [StateT.run, mraeSingleNonceHandler] at hmem
      split_ifs at hmem with hcond
      · cases hidx : nonceIdx nonces eq.nonce with
        | none =>
          supp_cases hmem [hidx, runWith_norm, pmf_norm]
          exact hinv_fail _ _ hinv
        | some i =>
          by_cases heq : i = j
          · subst heq
            supp_cases hmem [hidx, Nat.lt_irrefl, ↓reduceIte, runWith_norm, pmf_norm] with
              ⟨⟨opt, est''⟩, hsup, he⟩
            obtain rfl : est'' = est' := congrArg Prod.snd he
            cases opt <;>
              exact (by simpa using congrArg (Prod.snd ∘ Prod.fst) he : _ = lst') ▸
                hEncJ_inv eq lst est _ est'' hinv hcond
                  ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm hsup
          · simp only [hidx, heq, ↓reduceIte] at hmem
            split_ifs at hmem <;> supp_cases hmem [runWith_norm, pmf_norm] <;>
              exact hinv_mono _ _ eq _ hinv
      · supp_cases hmem [runWith_norm, pmf_norm]
        exact hinv_fail _ _ hinv
    | inr dq =>
      simp only [StateT.run, mraeSingleNonceHandler] at hmem
      split_ifs at hmem with hcond
      · cases hidx : nonceIdx nonces dq.nonce with
        | none =>
          supp_cases hmem [hidx, runWith_norm, pmf_norm]
          exact hinv
        | some i =>
          by_cases heq : i = j
          · subst heq
            supp_cases hmem [hidx, Nat.lt_irrefl, ↓reduceIte, runWith_norm, pmf_norm] with
              ⟨⟨_, est''⟩, hsup, he⟩
            rcases he with ⟨⟨rfl, rfl⟩, rfl⟩
            exact hDecJ_inv dq lst est a est'' hinv hcond
              ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm hsup
          · simp only [hidx, heq, ↓reduceIte] at hmem
            split_ifs at hmem <;> supp_cases hmem [runWith_norm, pmf_norm] <;> exact hinv
      · supp_cases hmem [runWith_norm, pmf_norm]
        exact hinv
  have hStepEq : ∀ q lst est, inv lst est →
      (ProbOracleComp.runWith extOracle
          ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
          est).map (fun ((a, lst'), est') => (a, rep lst' est')) =
        ProbComp.eval
          (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces thresh keys' q
            (rep lst est)) := fun q lst est hinv => by
    have hok := hinv_ok lst est hinv
    rw [show rep lst est = lst by simp [rep, hok]]
    cases q <;>
      simp only [StateT.run, mraeSingleNonceHandler, mraeMultiNonceHybridOracle] <;>
      split_ifs with hcond
    · cases hidx : nonceIdx nonces _ with
      | none => simp [rep, hok, runWith_norm, pmf_norm]
      | some i =>
        by_cases heq : i = j
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, runWith_norm, pmf_norm, Function.comp_def, rep]
          refine (congrArg (fun f => PMF.map f (extOracle (Sum.inl _) est))
            (funext fun ⟨opt, _⟩ => by cases opt <;> rfl)).trans
            ((hEncJ_step _ lst est hinv hcond ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm).trans ?_)
          split_ifs <;> simp [pmf_norm, ProbComp.eval_pure]
        · simp only [heq, ↓reduceIte, hlt_iff i heq, hkeys_ne i heq]
          split_ifs <;> simp [rep, hok, runWith_norm, pmf_norm, Function.comp_def]
    · simp [rep, hok, runWith_norm, pmf_norm]
    · cases hidx : nonceIdx nonces _ with
      | none => simp [rep, hok, runWith_norm, pmf_norm]
      | some i =>
        by_cases heq : i = j
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, runWith_norm, pmf_norm, Function.comp_def, rep]
          refine (hDecJ_step _ lst est hinv hcond
            ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm).trans ?_
          split_ifs <;> simp [ProbComp.eval_pure]
        · simp only [heq, ↓reduceIte, hlt_iff i heq, hkeys_ne i heq]
          split_ifs <;> simp [rep, hok, runWith_norm, pmf_norm]
    · simp [rep, hok, runWith_norm, pmf_norm]
  have hmap := congrArg (PMF.map fun p : Bool × MRAEState M D C N => p.2.ok && p.1)
    (ProbOracleComp.runWith_run_interpret_map_state_of_invariant
      (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys) extOracle
      (fun q st => ProbComp.eval
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces thresh keys' q st))
      rep inv hInvStep hStepEq adversary ⟨true, [], []⟩ est₀ hinv₀)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
    PMF.map_comp, Function.comp_def, rep, Bool.and_assoc, hinv_ok _ _ hinv₀, Bool.true_and]
    at hmap ⊢
  simpa only [PMF.map, Function.comp_def] using hmap

/-- Running `mraeSingleNonceHybrid` in the single-nonce real MRAE experiment reproduces hybrid `j`
of `mraeMultiNonceHybridExperiment`. -/
theorem eval_mraeRealExperiment_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M]
    [DecidableEq C] [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (inner.mraeRealExperiment (ProbComp.uniform K') validMsg
        (fun n => decide (n = nonces j))
        (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary)) =
      ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces j.val
        adversary) := by
  simp only [eval_mraeRealExperiment, mraeSingleNonceHybrid, mraeMultiNonceHybridExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [← PMF.uniformOfFintype_update j, PMF.bind_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k => ?_)
  rw [PMF.bind_map, ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K'))) (funext fun keys => ?_)
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  let inv (lst est : MRAEState M D C N) : Prop :=
    est.ok = true ∧ (∀ q ∈ est.seenQueries, q ∈ lst.seenQueries) ∧ (∀ d ∈ est.log, d ∈ lst.log)
  exact runWith_mraeSingleNonceHandler_eq inner sampleCt validMsg validNonce nonces j keys
    (Function.update keys j k) j.val
    (fun i hi => Function.update_of_ne hi k keys) (fun _ _ => Iff.rfl)
    (fun q st => ProbComp.eval
      (inner.mraeRealOracle validMsg (fun n => decide (n = nonces j)) k q st))
    MRAEState.ok inv ⟨true, [], []⟩ ⟨rfl, fun _ h => h, fun _ h => h⟩
    (fun _ _ h => h.1)
    (fun _ _ _ _ ⟨h1, h2, h3⟩ =>
      ⟨h1, fun _ hx => List.mem_cons_of_mem _ (h2 _ hx),
        fun _ hx => List.mem_cons_of_mem _ (h3 _ hx)⟩)
    (fun _ _ h => h)
    (fun eq lst est opt est' ⟨hok, hseen, hlog⟩ hcond hqn hmem => by
      have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces j) &&
          decide (eq ∉ est.seenQueries)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
      simp only [mraeRealOracle, hcond', ↓reduceIte, pmf_norm] at hmem
      supp_cases hmem
      exact ⟨rfl, fun _ hx => (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self)
          (fun ht => List.mem_cons_of_mem _ (hseen _ ht)),
        fun _ hx => (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self)
          (fun ht => List.mem_cons_of_mem _ (hlog _ ht))⟩)
    (fun eq lst est ⟨hok, hseen, _⟩ hcond hqn => by
      have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces j) &&
          decide (eq ∉ est.seenQueries)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
      simp only [mraeRealOracle, hcond', ↓reduceIte, Nat.lt_irrefl, pmf_norm, Function.update_self,
        Bool.true_and, ProbComp.eval_pure])
    (fun dq lst est opt est' ⟨hok, hseen, hlog⟩ _ _ hmem => by
      simp only [mraeRealOracle, pmf_norm] at hmem
      split_ifs at hmem <;> supp_cases hmem <;> exact ⟨hok, hseen, hlog⟩)
    (fun dq lst est ⟨hok, _, hlog⟩ hcond hqn => by
      have hcond' : (est.ok && decide (dq.nonce = nonces j) && decide (dq ∉ est.log)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨⟨hok, hqn⟩, fun hm => hcond.2 (hlog dq hm)⟩
      simp only [mraeRealOracle, hcond', ↓reduceIte, Nat.lt_irrefl, pmf_norm, Function.update_self]
      simp [hok])
    adversary

/-- Running `mraeSingleNonceHybrid` in the single-nonce ideal MRAE experiment reproduces hybrid
`j + 1` of `mraeMultiNonceHybridExperiment`. -/
theorem eval_mraeIdealExperiment_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M]
    [DecidableEq C] [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg
        (fun n => decide (n = nonces j))
        (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary)) =
      ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces
        (j.val + 1) adversary) := by
  simp only [eval_mraeIdealExperiment, mraeSingleNonceHybrid, mraeMultiNonceHybridExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K'))) (funext fun keys => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  let inv (lst : MRAEState M D C N) (est : MRAEIdealState M D N) : Prop :=
    est.ok = true ∧ (∀ q ∈ est.seenQueries, q ∈ lst.seenQueries)
  exact runWith_mraeSingleNonceHandler_eq inner sampleCt validMsg validNonce nonces j keys keys
    (j.val + 1) (fun _ _ => rfl)
    (fun i hi => ⟨fun h => lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun he => hi (Fin.ext he)),
      Nat.lt_succ_of_lt⟩)
    (fun q st => ProbComp.eval
      (mraeIdealOracle (D := D) sampleCt validMsg (fun n => decide (n = nonces j)) q st))
    MRAEIdealState.ok inv ⟨true, []⟩ ⟨rfl, fun _ h => h⟩
    (fun _ _ h => h.1)
    (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1, fun _ hx => List.mem_cons_of_mem _ (h2 _ hx)⟩)
    (fun _ _ h => h)
    (fun eq lst est opt est' ⟨hok, hseen⟩ hcond hqn hmem => by
      have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces j) &&
          decide (eq ∉ est.seenQueries)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
      simp only [mraeIdealOracle, hcond', ↓reduceIte, pmf_norm] at hmem
      supp_cases hmem
      exact ⟨rfl, fun _ hx => (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self)
        (fun ht => List.mem_cons_of_mem _ (hseen _ ht))⟩)
    (fun eq lst est ⟨hok, hseen⟩ hcond hqn => by
      have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces j) &&
          decide (eq ∉ est.seenQueries)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
      simp only [mraeIdealOracle, hcond', ↓reduceIte, Nat.lt_succ_self, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm, Bool.true_and, PMF.map, Function.comp_def])
    (fun dq lst est opt est' ⟨hok, hseen⟩ _ _ hmem => by
      supp_cases hmem [mraeIdealOracle, pmf_norm]
      exact ⟨hok, hseen⟩)
    (fun dq lst est ⟨hok, _⟩ _ _ => by simp [mraeIdealOracle, hok, pmf_norm])
    adversary

/-- **Multi-nonce independent-key MRAE hybrid bound**: when all admissible nonces belong to a
finite injective schedule `nonces : Fin u ↪ N`, the idealized per-nonce independent-key MRAE
advantage is at most the sum of the `u` single-nonce MRAE advantages of `mraeSingleNonceHybrid`. -/
theorem mraeIndepKeyAdvantage_le_sum_single {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    Game.advantage
        (ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary))
        (ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary)) ≤
      ∑ j : Fin u,
        mraeAdvantage inner (ProbComp.uniform K') sampleCt validMsg
          (fun n => decide (n = nonces j))
          (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary) := by
  let H : ℕ → PMF Bool := fun j =>
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces j
      adversary)
  have h0 : H 0 = ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) :=
    eval_mraeMultiNonceHybridExperiment_zero inner sampleCt validMsg validNonce nonces hvalid
      adversary
  have hu : H u =
      ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) :=
    eval_mraeMultiNonceHybridExperiment_u inner sampleCt validMsg validNonce nonces hvalid
      adversary
  rw [← h0, ← hu]
  refine (Game.advantage_hybrid_le_sum H u).trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => Game.advantage (H j) (H (j + 1)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [H, mraeAdvantage, eval_mraeRealExperiment_mraeSingleNonceHybrid,
    eval_mraeIdealExperiment_mraeSingleNonceHybrid]

/-- **Per-nonce KDF + multi-nonce hybrid reduction for RFC 8452 `AEAD_AES_128_GCM_SIV` MRAE**:
reduces `gcmSivCipher128 (fun k => ⇑(P k))` MRAE advantage over a static `u`-nonce schedule
`nonces : Fin u ↪ FixedBytes 12` to master-key PRP advantage, the exact `(4 * Q).choose 2 / 2 ^ 128`
KDF switching term, and the sum of `u` single-nonce `gcmSivSingleKeyCipher` MRAE advantages.
Reducing single-nonce `gcmSivSingleKeyCipher` MRAE further to per-nonce PRP + `POLYVAL` AXU is
tracked under `#18414`. -/
theorem mraeAdvantage_gcmSivCipher128_le_sum_singleNonce {u : ℕ}
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (nonces : Fin u ↪ FixedBytes 12)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher128 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 16))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf128ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((4 * Q).choose 2 : ℝ) / 2 ^ 128 +
        ∑ j : Fin u,
          (mraeAdvantage (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            (ProbComp.uniform (FixedBytes 16 × FixedBytes 16)) sampleCt validMsg
            (fun n => decide (n = nonces j))
            (mraeSingleNonceHybrid (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg
              validNonce nonces j adversary) : ℝ) := by
  have h1 := mraeAdvantage_gcmSivCipher128_le_indepKey P sampleCt validMsg validNonce hQ
  have h2 := NNReal.coe_le_coe.mpr (mraeIndepKeyAdvantage_le_sum_single
    (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg validNonce nonces hvalid adversary)
  rw [NNReal.coe_sum] at h2
  exact h1.trans (add_le_add le_rfl h2)

/-- **Per-nonce KDF + multi-nonce hybrid reduction for RFC 8452 `AEAD_AES_256_GCM_SIV` MRAE**:
same KDF + multi-nonce hybrid reduction with 6 block-cipher KDF calls per nonce and switching term
`(6 * Q).choose 2 / 2 ^ 128` (single-nonce SIV MRAE tracked under `#18414`). -/
theorem mraeAdvantage_gcmSivCipher256_le_sum_singleNonce {u : ℕ}
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (nonces : Fin u ↪ FixedBytes 12)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher256 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 32))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf256ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((6 * Q).choose 2 : ℝ) / 2 ^ 128 +
        ∑ j : Fin u,
          (mraeAdvantage (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            (ProbComp.uniform (FixedBytes 16 × FixedBytes 32)) sampleCt validMsg
            (fun n => decide (n = nonces j))
            (mraeSingleNonceHybrid (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg
              validNonce nonces j adversary) : ℝ) := by
  have h1 := mraeAdvantage_gcmSivCipher256_le_indepKey P sampleCt validMsg validNonce hQ
  have h2 := NNReal.coe_le_coe.mpr (mraeIndepKeyAdvantage_le_sum_single
    (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg validNonce nonces hvalid adversary)
  rw [NNReal.coe_sum] at h2
  exact h1.trans (add_le_add le_rfl h2)

end MultiNonceHybrid

end Cslib.Crypto.Protocols.AEAD.Committing
