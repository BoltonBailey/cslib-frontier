/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BatchVerify.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-End Computational Security of Word-Level Batch Verification

This module establishes adaptive chosen-message existential unforgeability coupled with randomized
batch verification for the word-level Schnorr and shared-public-key BLS batch verifiers defined in
`CslibFrontier.Crypto.Computational.BatchVerify.Scheme`, with **zero new hardness assumptions** and
**zero uncertified reductions**.

For any uniform oracle-PPT batch forger `A` interacting adaptively with the signing and random
oracles and outputting a list of candidate entries:

1. **All entries canonical and individually valid (Case 1):** the reduction
   `batchToSingleSchnorrForger` (resp. `batchToSingleBLSForger`) resolves the batch random-oracle
   points, picks a uniform index `i < entries.length` via `ProbComp.sampleUniformInterval` (one
   dyadic attempt succeeds at each index with probability at least `(2 * entries.length)⁻¹`), and
   outputs `(entries[i].msg, entries[i].sig)`. Because `A` has polynomially bounded encoded output
   length `entries.length ≤ bound n`, this breaks single-signature native ROM EUF-CMA with at most
   polynomial loss `2 * bound n`, contradicting `DiscreteLog.eufCma_schnorrNativeROMScheme` (resp.
   `CoCDH.eufCma_blsNativeROMScheme`).
2. **Some entry non-canonical or individually invalid (Case 2):** the conditioned soundness bounds
   `eval_batchSchnorrCheck_small_le_inv_q_add_inv`, `eval_batchSchnorrCheck_sampleExp_le_inv_q`,
   and `eval_batchBLSCheckShared_le_inv_q` bound batch false acceptance by `q⁻¹ + (2 ^ ℓ)⁻¹`,
   `q⁻¹ + entries.length / 2 ^ n`, and `q⁻¹ + entries.length / 2 ^ n` respectively (with `q⁻¹`
   negligible under `CoCDH` via `hCoCDH.cdh.negligible_inv_order`, and under `DiscreteLog` via
   `2 ^ width ≤ q`).

## Scope

* Adaptive chosen-message batch security in the shared classical random-oracle model for
  `batchVerifySchnorrWordSmall`, `batchVerifySchnorrWord`, and `batchVerifyBLSWordShared`, targeting
  the existing native schemes `PrimeOrderGroupFamily.schnorrNativeROMScheme` and
  `DecodablePairingGroupFamily.blsNativeROMScheme`.
* Same-public-key batch EUF-CMA for Schnorr (all batch entries claim the challenger's public key
  `pk`, with at least one fresh message); shared-public-key BLS shares `pk` across the whole batch.
* Arbitrary deterministic per-parameter group descriptions `description n` with polynomially bounded
  encoding lengths (randomized group-generation setups and distinct-key cross-user rogue-key
  aggregation are out of scope here).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame`: adaptive batch EUF-CMA +
  small-exponent batch verification game for Schnorr.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrGame`: adaptive batch EUF-CMA +
  `sampleExp` batch verification game for Schnorr.
* `Cslib.Crypto.BiDecodablePairingGroupFamily.batchBLSGame`: adaptive batch EUF-CMA + shared-PK
  `2`-pairing BLS batch verification game.
* `Cslib.Crypto.batchToSingleSchnorrForger`: uniform oracle-PPT reduction from Schnorr batch
  forgery to single-signature EUF-CMA.
* `Cslib.Crypto.batchToSingleBLSForger`: uniform oracle-PPT reduction from shared-PK BLS batch
  forgery to single-signature EUF-CMA.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_batchSchnorrSmallGame_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_batchSchnorrGame_le`,
  `Cslib.Crypto.BiDecodablePairingGroupFamily.succProbability_batchBLSGame_le`: pointwise concrete
  batch-to-single EUF-CMA reductions with explicit batch-length cap `bound` and soundness error.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSmallSecure`: computational
  security of `batchVerifySchnorrWordSmall` from `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSecure`: computational
  security of `batchVerifySchnorrWord` from `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.batchVerifyBLSWordSharedSecure`: computational
  security of `batchVerifyBLSWordShared` from `CoCDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1 (BLS) and 19.2.2 (Schnorr).
* Historical background on small-exponent randomized batch verification: Bellare, Garay, and Rabin
  (1998) — cited for context only; no theorem-level equivalence with specific print bounds is
  claimed.
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Shared PMF, logging, and batch-to-single reduction helpers -/

private theorem succProbability_le_of_pmf_le {g₁ g₂ : Game} {C ε : ℝ≥0}
    (h : g₁ true ≤ (C : ℝ≥0∞) * g₂ true + (ε : ℝ≥0∞)) :
    Game.succProbability g₁ ≤ C * Game.succProbability g₂ + ε := by
  rw [Game.succProbability_le_iff_apply_true_le]
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal] using h

private theorem half_div_nat_le_eval_sampleUniformInterval {m B i : ℕ}
    (hB : m ≤ B) (hi : i < m) :
    ((2 * B : ℕ) : ℝ≥0∞)⁻¹ ≤
      ProbComp.eval (Cslib.ProbComp.sampleUniformInterval m 1) (some i) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h1 := Cslib.ProbComp.le_eval_sampleUniformInterval_some hm 1 hi
  have hcast : ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ 1) / (m : ℕ)) = ((2 * m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (1 / 2 : ℝ) ^ 1) / (m : ℝ) = ((2 * m : ℕ) : ℝ)⁻¹ by push_cast; ring]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.mul_pos two_pos hm),
      ENNReal.ofReal_natCast]
  rw [hcast] at h1
  exact le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.mul_le_mul_left 2 hB)) h1

private theorem one_le_two_mul_bound_sampleUniformInterval_bind {Entry : Type}
    (entries : List Entry) (default : Entry) {bound : ℕ} (hlen : entries.length ≤ bound)
    (idx : Fin entries.length) (k : Entry → PMF Bool) (hk : (k entries[idx]) true = 1) :
    (1 : ℝ≥0∞) ≤ ((2 * bound : ℕ) : ℝ≥0∞) *
      ((ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
        fun idxOpt => k (entries.getD (idxOpt.getD 0) default)) true := by
  have hsing : ((2 * bound : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
        fun idxOpt => k (entries.getD (idxOpt.getD 0) default)) true := by
    refine (half_div_nat_le_eval_sampleUniformInterval hlen idx.isLt).trans ?_
    rw [PMF.bind_apply]
    have hterm : ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)
        (some idx.val) = ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)
          (some idx.val) * (k (entries.getD ((some idx.val).getD 0) default)) true := by
      rw [show entries.getD ((some idx.val).getD 0) default = entries[idx] by
        simp [List.getD_eq_getElem?_getD], hk, mul_one]
    exact hterm.trans_le (le_tsum (fun idxOpt =>
      ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1) idxOpt *
        (k (entries.getD (idxOpt.getD 0) default)) true) (some idx.val))
  have hmpos : 0 < 2 * bound :=
    Nat.mul_pos two_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt idx.isLt) hlen)
  have hmul := mul_le_mul_of_nonneg_left (a := ((2 * bound : ℕ) : ℝ≥0∞)) hsing zero_le
  rwa [ENNReal.mul_inv_cancel (a := ((2 * bound : ℕ) : ℝ≥0∞))
    (by exact_mod_cast hmpos.ne') (ENNReal.natCast_ne_top (2 * bound))] at hmul

private theorem runWith_wordLogged_mapM_hash {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (sk : SK) (qs : List (List Bool))
    (pairs : List (List Bool × List Bool)) (cache : List (List Bool × Digest)) :
    ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme sk)
      (qs.mapM fun q => List.take 0 <$> ProbOracleComp.query (true, q)) (pairs, cache) =
      ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).map
        fun (ds, cache') => (ds.map (fun _ => ([] : List Bool)), (pairs, cache')) := by
  induction qs generalizing cache with
  | nil => simp [runWith_norm, pmf_norm]
  | cons q qs ih =>
    rw [List.mapM_cons]
    simp only [runWith_norm, pmf_norm, wordLoggedHandler, List.take_zero, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, List.mapM_cons,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨d, c1⟩ _ => ?_
    simp only [ih c1, PMF.bind_map, Function.comp_def, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
    rfl

/-- Resolve all batch hash keys against the random oracle (discarding replies) and sample a
uniformly random candidate entry `(msg, sig)`. -/
@[expose] noncomputable def queryAndPickEntry {Entry : Type} (default : Entry)
    (msg sig key : Entry → List Bool) (entries : List Entry) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) default
  return (msg chosen, sig chosen)

/-- `queryAndPickEntry` is strict oracle-PPT whenever `msg`, `sig`, and `key` are computable in
polynomial time on `encEntry`. -/
theorem isOraclePPTOn_queryAndPickEntry {Entry : Type} (encEntry : Entry ↪ List Bool)
    (default : Entry) (msg sig key : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits)
    (hkey : ComputableInPolyTime key encEntry encBits) :
    IsOraclePPTOn (encList encEntry) (encProd encBits encBits)
      (queryAndPickEntry default msg sig key) := by
  have hkeys : ComputableInPolyTime (fun entries : List Entry => entries.map key)
      (encList encEntry) (encList encBits) := by realize_ppt
  have _ : IsOraclePPTOn (encList encEntry) (encList encBits)
      (fun entries : List Entry => entries.mapM fun e =>
        List.take 0 <$> ProbOracleComp.query (true, key e)) :=
    (IsOraclePPTOn.mapM_query_take true hkeys (.const 0)).congr fun _ _ _ _ => by
      simp only [List.mapM_map, Function.comp_def]
  have _ : IsPPTOn (encList encEntry) (encOption encUnary)
      (fun l => Cslib.ProbComp.sampleUniformInterval l.length 1) :=
    Cslib.Probability.isPPTOn_sampleUniformInterval (by realize_ppt) (.const 1)
  realize_ppt [queryAndPickEntry]

private theorem wordEufCmaGame_batchToSingle {Entry SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (default : Entry) (msg sig key : Entry → List Bool)
    (forger : List Bool → FunctionOracleComp Bool (List Entry)) :
    wordEufCmaGame digestEnc scheme
      (fun pk => forger pk >>= queryAndPickEntry default msg sig key) =
      scheme.keyGen.bind fun k =>
        (ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme k.2) (forger k.1) ([], [])).bind
          fun (entries, pairs, cache) =>
            ((interpret (oracle Digest) ((entries.map key).mapM OracleComp.query)).run cache).bind
              fun (_, cache') =>
                (ProbComp.eval (Cslib.ProbComp.sampleUniformInterval entries.length 1)).bind
                  fun idxOpt =>
                    let chosen := entries.getD (idxOpt.getD 0) default
                    ((interpret (oracle Digest)
                      (scheme.verify k.1 (msg chosen) (sig chosen))).run cache').map
                        fun (verified, _) =>
                          verified && !(pairs.map Prod.fst).contains (msg chosen) := by
  simp only [wordEufCmaGame, worldGame, eval_world_worldRealize, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  rw [runWith_runLogged_routeWordProgram]
  simp only [queryAndPickEntry, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨entries, pairs, cache⟩ _ => ?_
  rw [show (fun e : Entry =>
        List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (true, key e)) =
      (fun x => List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : Bool × List Bool => List Bool) (true, x)) ∘ key from rfl,
    ← List.mapM_map, runWith_wordLogged_mapM_hash, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp only [runWith_norm, pmf_norm]; rfl

private theorem list_mapM_oracle_lookup {Query Digest : Type} [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (qs : List Query) {cache cache' : List (Query × Digest)} {ds : List Digest}
    (h : (ds, cache') ∈
        ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).support) :
    ∃ hlen : ds.length = qs.length,
      ∀ i : Fin qs.length, cache'.lookup qs[i] = some ds[i.cast hlen.symm] := by
  induction qs generalizing cache ds with
  | nil =>
    simp only [List.mapM_nil, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, _⟩
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | cons q qs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨d, c1⟩, hd, hrest⟩ := h
    simp only [OracleComp.interpret_pure, StateT.run_pure] at hrest
    obtain ⟨⟨ds', c2⟩, hds', hEq⟩ := hrest
    simp only [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    obtain ⟨hlen, hrestL⟩ := ih hds'
    refine ⟨by simp [hlen], fun i => ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [OracleComp.interpret_query, oracle] at hd
      have hc1 : c1.lookup q = some d :=
        (RandomOracle.mem_support_memoize_lookup _ q hd).1
      have hmono :=
        (RandomOracle.mem_support_run_memoize_lookup _ (qs.mapM OracleComp.query) hds').1
      simpa using hmono q d hc1
    · simpa using hrestL j

private theorem runWith_mapM_query_take {Digest : Type} [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool) (limit : ℕ)
    (hlim : ∀ d : Digest, (digestEnc d).length ≤ limit)
    (qs : List (List Bool)) (cache : List (List Bool × Digest)) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((oracle Digest q.2).run st).map (Prod.map digestEnc id))
      (qs.mapM fun q => List.take limit <$> ProbOracleComp.query ((), q)) cache =
      ((interpret (oracle Digest) (qs.mapM OracleComp.query)).run cache).map
        fun (ds, cache') => (ds.map digestEnc, cache') := by
  induction qs generalizing cache with
  | nil => simp [runWith_norm, pmf_norm]
  | cons q qs ih =>
    rw [List.mapM_cons]
    simp only [runWith_norm, pmf_norm, List.mapM_cons, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨d, c1⟩ _ => ?_
    simp only [List.take_of_length_le (hlim d), ih c1, PMF.bind_map, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
    rfl

private theorem forger_entries_length_le {Entry : Type} (encEntry : Entry ↪ List Bool)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Entry)}
    (hforger : IsOraclePPT (encList encEntry) forger)
    {keyPoly : ℕ → ℕ} (hkeyPoly : PolynomiallyBounded keyPoly)
    {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEnc : ∀ n, Digest n ↪ List Bool} {SK : Type}
    {scheme : ∀ n,
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    (hkeyLen : ∀ n keys, keys ∈ (scheme n).keyGen.support → keys.1.length ≤ keyPoly n) :
    ∃ bound : ℕ → ℕ, PolynomiallyBounded bound ∧
      ∀ n keys entries st,
        keys ∈ (scheme n).keyGen.support →
        (entries, st) ∈ (ProbOracleComp.runWith
          (wordLoggedHandler (digestEnc n) (scheme n) keys.2) (forger n keys.1) ([], [])).support →
        entries.length ≤ bound n := by
  obtain ⟨c, d, hlen⟩ := hforger.on.length_le
  refine ⟨fun n => c * (2 * n + keyPoly n + 2) ^ d, by fun_prop,
    fun n keys entries st hk hsupp => ?_⟩
  have h1 := hlen (n, keys.1) _ (wordLoggedHandler (digestEnc n) (scheme n) keys.2)
    ([], []) st entries hsupp
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at h1
  have h2 := (length_le_length_encList encEntry entries).trans h1
  have hk2 := hkeyLen n keys hk
  exact h2.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- Shared game-flattening helper: rewrites any logged-forger + batch-verifier game into explicit
`wordLoggedHandler`, random-oracle batch query resolution, and `PMF.map` over weight sampling. -/
private theorem batchGame_eq_core {Entry SK Digest W : Type} [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (limit : ℕ) (hlim : ∀ d : Digest, (digestEnc d).length ≤ limit)
    (key : Entry → List Bool)
    (guard : List Bool → List Entry → Bool)
    (sample : List Bool → List Entry → ProbComp W)
    (check : List Bool → List Entry → List (List Bool) → W → Bool)
    (hguard : ∀ pk entries cs ws, guard pk entries = false → check pk entries cs ws = false)
    (post : List Bool → List Entry → List (List Bool × List Bool) → Bool → Bool)
    (hpostFalse : ∀ pk entries pairs, post pk entries pairs false = false)
    (forger : List Bool → FunctionOracleComp Bool (List Entry)) :
    (scheme.keyGen.bind fun keys =>
      (ProbOracleComp.runWith (forgerWorldImpl scheme keys.2)
        (runLoggedForger (routeWordProgram digestEnc (forger keys.1))) []).bind
        fun ((entries, pairs), cache) =>
        (ProbOracleComp.runWith
          (fun (q : Unit × List Bool) st =>
            ((oracle Digest q.2).run st).map (Prod.map digestEnc id))
          (if guard keys.1 entries then do
            let cs ← entries.mapM fun e => List.take limit <$> ProbOracleComp.query ((), key e)
            let ws ← ProbOracleComp.sample (sample keys.1 entries)
            return check keys.1 entries cs ws
          else
            pure false) cache).bind fun (verified, _) =>
          PMF.pure (post keys.1 entries pairs verified)) =
      scheme.keyGen.bind fun keys =>
        (ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme keys.2)
          (forger keys.1) ([], [])).bind fun (entries, pairs, cache) =>
          ((interpret (oracle Digest)
            ((entries.map key).mapM OracleComp.query)).run cache).bind fun (ds, _) =>
            ((ProbComp.eval (sample keys.1 entries)).map
              fun ws => check keys.1 entries (ds.map digestEnc) ws).map fun verified =>
              post keys.1 entries pairs verified := by
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [runWith_runLogged_routeWordProgram, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨entries, pairs, cache⟩ _ => ?_
  dsimp only [Function.comp_def]
  cases hg : guard keys.1 entries
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
      hpostFalse]
    symm
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨ds, _⟩ _ => ?_).trans
      (PMF.bind_const _ _)
    have hchk : ∀ ws, check keys.1 entries (ds.map digestEnc) ws = false := fun ws =>
      hguard keys.1 entries (ds.map digestEnc) ws hg
    simp only [hchk, Function.comp_def, PMF.map, PMF.bind_const, PMF.pure_bind, hpostFalse]
  · simp only [↓reduceIte]
    rw [ProbOracleComp.runWith_bind,
      show (fun e : Entry =>
          List.take limit <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), key e)) =
        (fun x => List.take limit <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), x)) ∘ key from rfl,
      ← List.mapM_map, runWith_mapM_query_take digestEnc limit hlim (entries.map key) cache,
      PMF.bind_map, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ds, _⟩ _ => ?_
    simp only [runWith_norm, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]

/-- Shared Case 1 (all-valid batch extraction to `wordEufCmaGame`) / Case 2 (invalid-entry soundness
bound) reduction covering both Schnorr and BLS batch verification games. -/
private theorem batchCore_le_wordEufCma {Entry SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEnc : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (default : Entry) (msg sig key : Entry → List Bool)
    (forger : List Bool → FunctionOracleComp Bool (List Entry))
    (extraCond : List Bool → List Entry → Bool)
    (entryValid : List Bool → Entry → Digest → Prop)
    (checkPMF : List Bool → List Entry → List Digest → PMF Bool)
    {bound : ℕ} {ε : ℝ≥0∞}
    (hbound : ∀ keys ∈ scheme.keyGen.support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler digestEnc scheme keys.2) (forger keys.1) ([], [])).support →
        entries.length ≤ bound)
    (hsingle : ∀ keys ∈ scheme.keyGen.support,
      ∀ (entries : List Entry) (cache' : List (List Bool × Digest)) (i : Fin entries.length)
        (d : Digest),
        extraCond keys.1 entries = true →
        entryValid keys.1 entries[i] d →
        @List.lookup (List Bool) Digest instBEqOfDecidableEq (key entries[i]) cache' = some d →
        (interpret (oracle Digest)
          (scheme.verify keys.1 (msg entries[i]) (sig entries[i]))).run cache' =
            PMF.pure (true, cache'))
    (hbad : ∀ keys ∈ scheme.keyGen.support,
      ∀ (entries : List Entry) (ds : List Digest),
        entries.length ≤ bound → ∀ hlen : ds.length = entries.length,
        (∃ i : Fin entries.length, ¬ entryValid keys.1 entries[i] ds[i.cast hlen.symm]) →
        (checkPMF keys.1 entries ds) true ≤ ε) :
    (scheme.keyGen.bind fun keys =>
      (ProbOracleComp.runWith (wordLoggedHandler digestEnc scheme keys.2)
        (forger keys.1) ([], [])).bind fun (entries, pairs, cache) =>
        ((interpret (oracle Digest)
          ((entries.map key).mapM OracleComp.query)).run cache).bind fun (ds, _) =>
          (checkPMF keys.1 entries ds).map fun verified =>
            verified && extraCond keys.1 entries &&
              entries.any (fun e => !(pairs.map Prod.fst).contains (msg e))) true ≤
      ((2 * bound : ℕ) : ℝ≥0∞) *
        (wordEufCmaGame digestEnc scheme
          (fun pk => forger pk >>= queryAndPickEntry default msg sig key)) true + ε := by
  rw [wordEufCmaGame_batchToSingle]
  refine PMF.bind_apply_le_mul_bind_apply_add_on_support _ fun keys hkeys => ?_
  refine PMF.bind_apply_le_mul_bind_apply_add_on_support _ fun ⟨entries, pairs, cache⟩ hent => ?_
  have hlenBound := hbound keys hkeys entries (pairs, cache) hent
  refine PMF.bind_apply_le_mul_bind_apply_add_on_support _ fun ⟨ds, cache'⟩ hds => ?_
  obtain ⟨hdsLen, hlookup⟩ := list_mapM_oracle_lookup (entries.map key) hds
  have hdsLen' : ds.length = entries.length := by simpa using hdsLen
  by_cases hextra : extraCond keys.1 entries = true
  · by_cases hfresh : entries.any (fun e => !(pairs.map Prod.fst).contains (msg e)) = true
    · by_cases hall : ∀ i : Fin entries.length,
          entryValid keys.1 entries[i] ds[i.cast hdsLen'.symm]
      · obtain ⟨e₀, he₀Mem, he₀Fresh⟩ := List.any_eq_true.mp hfresh
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp he₀Mem
        let idx : Fin entries.length := ⟨i₀, hi₀⟩
        have hlook0 : @List.lookup (List Bool) Digest instBEqOfDecidableEq
            (key entries[idx]) cache' = some ds[idx.cast hdsLen'.symm] := by
          simpa [idx, List.getElem_map] using hlookup ⟨i₀, by simpa using hi₀⟩
        refine ((PMF.coe_le_one _ true).trans
          (one_le_two_mul_bound_sampleUniformInterval_bind entries default hlenBound idx
            (fun chosen => ((interpret (oracle Digest)
              (scheme.verify keys.1 (msg chosen) (sig chosen))).run cache').map
                fun (verified, _) =>
                  verified && !(pairs.map Prod.fst).contains (msg chosen)) ?_)).trans
          (le_add_right le_rfl)
        rw [hsingle keys hkeys entries cache' idx ds[idx.cast hdsLen'.symm]
          hextra (hall idx) hlook0]
        simp only [PMF.pure_map, Bool.true_and, idx, Fin.getElem_fin, he₀Fresh, PMF.pure_apply_self]
      · have hinv : ∃ i : Fin entries.length,
            ¬ entryValid keys.1 entries[i] ds[i.cast hdsLen'.symm] := not_forall.mp hall
        refine (PMF.map_true_mono (checkPMF keys.1 entries ds) (F := id)
          fun _ _ hv =>
            (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hv).1).1).trans ?_
        rw [PMF.map_id]
        exact le_add_left (hbad keys hkeys entries ds hlenBound hdsLen' hinv)
    · rw [Bool.eq_false_iff.mpr hfresh]
      simp
  · rw [Bool.eq_false_iff.mpr hextra]
    simp

/-! ### 1. Word-level Schnorr batch security (`DiscreteLog`) -/

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- **Small-exponent word-level Schnorr batch EUF-CMA game**: the adversary adaptively queries the
native Schnorr signing oracle and shared random oracle, then outputs a batch of
`(pk, msg, sig)` entries. The adversary wins iff:
1. `batchVerifySchnorrWordSmall` accepts against the shared random oracle;
2. every entry uses the challenger's public key `pk`; and
3. at least one entry's message was never queried to the signing oracle. -/
@[expose] noncomputable def batchSchnorrSmallGame (n : ℕ) (d : F.Desc) (m ℓ : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
    (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
    (F.batchVerifySchnorrWordSmall d m ℓ entries) cache
  return verified && entries.all (fun e => e.pk == keys.1) &&
    entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

/-- **Full-scalar word-level Schnorr batch EUF-CMA game**: identical to `batchSchnorrSmallGame`
except verification uses `batchVerifySchnorrWord` (`sampleExp n d` weights). -/
@[expose] noncomputable def batchSchnorrGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
    (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
    (F.batchVerifySchnorrWord n d m entries) cache
  return verified && entries.all (fun e => e.pk == keys.1) &&
    entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

end DecodablePrimeOrderGroupFamily

/-- Uniform oracle-PPT reduction turning any Schnorr batch forger into a single-signature EUF-CMA
forger: executes `forger n pk`, resolves every `(e.msg, R)` batch hash point into the shared
random-oracle cache, samples an index with one dyadic attempt of
`sampleUniformInterval entries.length 1`, and outputs that entry. -/
@[expose] noncomputable def batchToSingleSchnorrForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let entries ← forger n pk
  let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, e.hashKey)
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) ⟨[], [], []⟩
  return (chosen.msg, chosen.sig)

/-- `batchToSingleSchnorrForger` preserves uniform strict oracle-PPT efficiency. -/
theorem isOraclePPT_batchToSingleSchnorrForger
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    IsOraclePPT (encProd encBits encBits) (batchToSingleSchnorrForger forger) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hqp := isOraclePPTOn_queryAndPickEntry encWordSchnorrBatchEntry ⟨[], [], []⟩
    WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    (by realize_ppt) (by realize_ppt) (by realize_ppt [WordSchnorrBatchEntry.hashKey])
  refine (hforger.on.bind hqp).congr fun _ _ _ _ => ?_
  dsimp only [batchToSingleSchnorrForger, queryAndPickEntry]

private theorem schnorr_keyGen_length_poly (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length) :
    ∃ keyPoly : ℕ → ℕ, PolynomiallyBounded keyPoly ∧
      ∀ n keys, keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support →
        keys.1.length ≤ keyPoly n := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨cD, kD, hcD⟩ := polynomiallyBounded_iff_le.mp hdescription
  refine ⟨fun n => genC * (2 * n + cD * (n + 1) ^ kD + 2) ^ genD, by fun_prop, fun n keys hk => ?_⟩
  have h1 := (length_le_encProd_left encBits encBits keys).trans
    (hgenLength (n, description n) keys hk)
  simp only [length_encProd, encUnary_apply, List.length_replicate] at h1
  have hd := hcD n
  exact h1.trans (Nat.mul_le_mul_left genC (Nat.pow_le_pow_left (by omega) genD))

namespace DecodablePrimeOrderGroupFamily

private theorem succProbability_batchSchnorr_le_of_weights {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound)
    (sample : List WordSchnorrBatchEntry → ProbComp α) (toWeights : α → List ℕ)
    (game : Game)
    (hgame : game =
      (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun keys =>
        (ProbOracleComp.runWith
          (forgerWorldImpl (F.schnorrNativeROMScheme n d m) keys.2)
          (runLoggedForger (routeWordProgram (encBitString m) (forger keys.1))) []).bind
          fun ((entries, pairs), cache) =>
          (ProbOracleComp.runWith
            (fun (q : Unit × List Bool) st =>
              ((oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
            (if entries.all (F.isValidSchnorrBatchEntry d) then do
              let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
              let ws ← ProbOracleComp.sample (sample entries)
              return F.batchSchnorrCheck d entries cs (toWeights ws)
            else
              pure false) cache).bind
            fun (verified, _) =>
            PMF.pure (verified && entries.all (fun e => e.pk == keys.1) &&
              entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)))
    (ε : ℝ≥0)
    (hbad : ∀ (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)),
      entries.length ≤ bound → ∀ hcs : cs.length = entries.length,
      (∃ i : Fin entries.length,
        F.isValidSchnorrBatchEntry d entries[i] = false ∨
        F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
          (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) →
      ((ProbComp.eval (sample entries)).map
        fun w => F.batchSchnorrCheck d entries cs (toWeights w)) true ≤ (ε : ℝ≥0∞)) :
    Game.succProbability game ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) + ε := by
  refine succProbability_le_of_pmf_le ?_
  have hflat := batchGame_eq_core (encBitString m) (F.schnorrNativeROMScheme n d m) m
    (fun _ => by simp) WordSchnorrBatchEntry.hashKey
    (fun _ entries => entries.all (F.isValidSchnorrBatchEntry d))
    (fun _ => sample)
    (fun _ entries cs w => F.batchSchnorrCheck d entries cs (toWeights w))
    (fun _ entries cs w hg => by
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, hg, Bool.and_false,
        Bool.false_and])
    (fun pk entries pairs verified => verified && entries.all (fun e => e.pk == pk) &&
      entries.any (fun e => !(pairs.map Prod.fst).contains e.msg))
    (fun _ _ _ => by simp) forger
  rw [hgame.trans hflat]
  have hcore := batchCore_le_wordEufCma (encBitString m) (F.schnorrNativeROMScheme n d m)
    ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    forger (fun pk entries => entries.all (fun e => e.pk == pk))
    (fun _ e c => F.isValidSchnorrBatchEntry d e = true ∧
      F.schnorrSigVerifyBits (d, e.pk, e.msg,
        (Decoder.bits.pair Decoder.bits).decode e.sig, List.ofFn c) = true)
    (fun _ entries ds => (ProbComp.eval (sample entries)).map fun w =>
      F.batchSchnorrCheck d entries (ds.map (encBitString m)) (toWeights w))
    (bound := bound) (ε := (ε : ℝ≥0∞)) hbound
    (fun keys _ entries cache' i _ hpkAll hval hlook => by
      have hpk0 : entries[i].pk = keys.1 := by
        simpa using List.all_eq_true.mp hpkAll entries[i] (List.getElem_mem i.isLt)
      simp only [PrimeOrderGroupFamily.schnorrNativeROMScheme,
        PrimeOrderGroupFamily.schnorrEncodedROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map]
      change (_ <$> (oracle (BitString m) entries[i].hashKey).run cache') = _
      rw [run_oracle_of_lookup_eq_some hlook]
      simp only [PMF.monad_map_eq_map, PMF.pure_map, ← hpk0, hval.2])
    (fun _ _ entries ds hlen hdsLen ⟨i, hi⟩ =>
      hbad entries (ds.map (encBitString m)) hlen (by simpa using hdsLen)
        ⟨i, by simpa only [not_and_or, Bool.not_eq_true, Fin.getElem_fin, List.getElem_map,
          Fin.val_cast, encBitString_apply] using hi⟩)
  exact hcore.trans_eq (by
    rw [show batchToSingleSchnorrForger (fun _ => forger) n =
      fun pk => forger pk >>= queryAndPickEntry ⟨[], [], []⟩ WordSchnorrBatchEntry.msg
        WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey from rfl]
    simp only [ENNReal.coe_natCast])

/-- **Concrete small-exponent Schnorr batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchSchnorrSmallGame`
reduces to winning `wordEufCmaGame` via `batchToSingleSchnorrForger` with loss `2 * bound` and
additive soundness error `(F.order d)⁻¹ + (2 ^ ℓ)⁻¹`. -/
theorem succProbability_batchSchnorrSmallGame_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ℓ bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (F.batchSchnorrSmallGame n d m ℓ forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) +
        ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹) := by
  refine F.succProbability_batchSchnorr_le_of_weights n d m bound forger hbound
    (fun entries => OracleComp.replicate entries.length (BitString.sampleList ℓ))
    (List.map ofBits) (F.batchSchnorrSmallGame n d m ℓ forger)
    (by
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame,
        DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure])
    ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹)
    fun entries cs _ hcs hbad => by
      simpa [ENNReal.coe_add, ENNReal.coe_inv, Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero,
        pow_ne_zero] using F.eval_batchSchnorrCheck_small_le_inv_q_add_inv d ℓ entries cs hcs hbad

/-- **Concrete full-scalar Schnorr batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchSchnorrGame` reduces to
winning `wordEufCmaGame` via `batchToSingleSchnorrForger` with loss `2 * bound` and additive
soundness error `(F.order d)⁻¹ + bound / 2 ^ n`. -/
theorem succProbability_batchSchnorrGame_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m bound : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (F.batchSchnorrGame n d m forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
          (batchToSingleSchnorrForger (fun _ => forger) n)) +
        ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  refine F.succProbability_batchSchnorr_le_of_weights n d m bound forger hbound
    (fun entries => OracleComp.replicate entries.length (F.sampleExp n d)) id
    (F.batchSchnorrGame n d m forger)
    (by
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrGame,
        DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, id])
    ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0))
    fun entries cs hlen hcs hbad => by
      have hev := F.eval_batchSchnorrCheck_sampleExp_le_inv_q n d entries cs hcs hbad
      have hlen' : (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
          (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)
      refine hev.trans ((add_le_add le_rfl hlen').trans_eq ?_)
      simp [ENNReal.coe_add, ENNReal.coe_inv, Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero]

end DecodablePrimeOrderGroupFamily

private theorem batchVerifySchnorr_secure_of_concrete
    (F : DecodablePrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger)
    (game : ℕ → Game) (ε : ℕ → ℕ → ℝ≥0)
    (hεNeg : ∀ bound : ℕ → ℕ, PolynomiallyBounded bound → Negligible fun n => ε n (bound n))
    (hconc : ∀ n bound,
      (∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
        ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
          (wordLoggedHandler (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n)) keys.2)
          (forger n keys.1) ([], [])).support → entries.length ≤ bound) →
      Game.succProbability (game n) ≤
        ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
          (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n))
            (batchToSingleSchnorrForger forger n)) + ε n bound) :
    Negligible fun n => Game.succProbability (game n) := by
  have hsingNeg := (PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge).negligible
    (batchToSingleSchnorrForger forger) (isOraclePPT_batchToSingleSchnorrForger hforger)
  obtain ⟨keyPoly, hkeyPoly, hkeyLen⟩ := schnorr_keyGen_length_poly F hdescription
  obtain ⟨bound, hboundPoly, hboundEntries⟩ := forger_entries_length_le encWordSchnorrBatchEntry
    hforger hkeyPoly (scheme := fun n => F.schnorrNativeROMScheme n (description n) (width n))
    (digestEnc := fun n => encBitString (width n)) hkeyLen
  have hε := hεNeg bound hboundPoly
  have h2b : PolynomiallyBounded fun n => 2 * bound n := by fun_prop
  negligible using fun n => hconc n (bound n) fun keys hk entries st hent =>
    hboundEntries n keys entries st hk hent

/-- **Asymptotic adaptive EUF-CMA security of small-exponent word-level Schnorr batch
verification (`batchVerifySchnorrWordSmall`) under `DiscreteLog`**. -/
theorem PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSmallSecure
    (F : DecodablePrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width weightBits : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (hweight : Negligible fun n => (1 / 2 ^ weightBits n : ℝ≥0))
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability
        (F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (forger n)) :=
  batchVerifySchnorr_secure_of_concrete F hDL hdescription hwidth hwq hchallenge forger hforger
    (fun n => F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (forger n))
    (fun n _ => (1 / 2 ^ width n : ℝ≥0) + 1 / 2 ^ weightBits n)
    (fun _ _ => by negligible)
    fun n bound hbound => by
      have hle := F.succProbability_batchSchnorrSmallGame_le n (description n) (width n)
        (weightBits n) bound (forger n) hbound
      have hinvq : (F.order (description n) : ℝ≥0)⁻¹ ≤ 1 / 2 ^ width n := by
        simpa [one_div] using
          inv_anti₀ (by positivity : (0 : ℝ≥0) < 2 ^ width n) (by exact_mod_cast hwq n)
      exact hle.trans (add_le_add le_rfl (add_le_add hinvq (by simp [one_div])))

/-- **Asymptotic adaptive EUF-CMA security of full-scalar word-level Schnorr batch verification
(`batchVerifySchnorrWord`) under `DiscreteLog`**. -/
theorem PrimeOrderGroupFamily.DiscreteLog.batchVerifySchnorrWordSecure
    (F : DecodablePrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    (hforger : IsOraclePPT (encList encWordSchnorrBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability
        (F.batchSchnorrGame n (description n) (width n) (forger n)) :=
  batchVerifySchnorr_secure_of_concrete F hDL hdescription hwidth hwq hchallenge forger hforger
    (fun n => F.batchSchnorrGame n (description n) (width n) (forger n))
    (fun n b => (1 / 2 ^ width n : ℝ≥0) + (b : ℝ≥0) / 2 ^ n)
    (fun bound hbound => by
      have hdiv : Negligible fun n => (bound n : ℝ≥0) / 2 ^ n :=
        Negligible.polynomiallyBounded_div hbound negligible_inv_two_pow
      negligible)
    fun n bound hbound => by
      have hle := F.succProbability_batchSchnorrGame_le n (description n) (width n) bound
        (forger n) hbound
      have hinvq : (F.order (description n) : ℝ≥0)⁻¹ ≤ 1 / 2 ^ width n := by
        simpa [one_div] using
          inv_anti₀ (by positivity : (0 : ℝ≥0) < 2 ^ width n) (by exact_mod_cast hwq n)
      exact hle.trans (add_le_add le_rfl (add_le_add hinvq le_rfl))

/-! ### 2. Word-level shared-PK BLS batch security (`CoCDH`) -/

namespace BiDecodablePairingGroupFamily

variable (P : BiDecodablePairingGroupFamily)

/-- **Shared-public-key word-level BLS batch EUF-CMA game**: the adversary adaptively queries the
native BLS signing oracle and shared `G₀` random oracle, then outputs a batch of
`(msg, sig)` entries under the challenger's public key `pk`. -/
@[expose] noncomputable def batchBLSGame (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (limit : ℕ) (forger : List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) :
    Game := do
  let keys ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let ((entries, pairs), cache) ← ProbOracleComp.runWith
    (forgerWorldImpl (P.blsNativeROMScheme n d) keys.2)
    (runLoggedForger
      (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (forger keys.1)))
    []
  let (verified, _) ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      ((oracle (P.G₀.Carrier d) q.2).run st).map (Prod.map (P.G₀.encode d) id))
    (P.batchVerifyBLSWordShared n d limit keys.1 entries) cache
  return verified && entries.any (fun e => !(pairs.map Prod.fst).contains e.msg)

end BiDecodablePairingGroupFamily

/-- Uniform oracle-PPT reduction turning any shared-PK BLS batch forger into a single-signature
EUF-CMA forger. -/
@[expose] noncomputable def batchToSingleBLSForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let entries ← forger n pk
  let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, e.msg)
  let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
  let chosen := entries.getD (idxOpt.getD 0) ⟨[], []⟩
  return (chosen.msg, chosen.sig)

/-- `batchToSingleBLSForger` preserves uniform strict oracle-PPT efficiency. -/
theorem isOraclePPT_batchToSingleBLSForger
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)}
    (hforger : IsOraclePPT (encList encWordBLSBatchEntry) forger) :
    IsOraclePPT (encProd encBits encBits) (batchToSingleBLSForger forger) := by
  have hqp := isOraclePPTOn_queryAndPickEntry encWordBLSBatchEntry ⟨[], []⟩
    WordBLSBatchEntry.msg WordBLSBatchEntry.sig WordBLSBatchEntry.msg
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  refine (hforger.on.bind hqp).congr fun _ _ _ _ => ?_
  dsimp only [batchToSingleBLSForger, queryAndPickEntry]

private theorem bls_keyGen_mem_support (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {keys : List Bool × List Bool} (hk : keys ∈ (P.blsNativeROMScheme n d).keyGen.support) :
    ∃ u : P.G₁.Carrier d, P.G₁.encode d u = keys.1 := by
  dsimp only [DecodablePairingGroupFamily.blsNativeROMScheme] at hk
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hk
  obtain ⟨α, _, hEq⟩ := hk
  exact ⟨α • P.G₁.generator d, congrArg Prod.fst hEq⟩

namespace BiDecodablePairingGroupFamily

/-- **Concrete shared-public-key BLS batch-to-single EUF-CMA reduction**: for any batch forger
`forger` producing at most `bound` entries on supported keys, winning `batchBLSGame` reduces to
winning `wordEufCmaGame` via `batchToSingleBLSForger` with loss `2 * bound` and additive soundness
error `(P.G₀.order d)⁻¹ + bound / 2 ^ n`. -/
theorem succProbability_batchBLSGame_le (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (limit bound : ℕ)
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (forger : List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (hbound : ∀ keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).support,
      ∀ entries st, (entries, st) ∈ (ProbOracleComp.runWith
        (wordLoggedHandler ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
          (P.blsNativeROMScheme n d) keys.2)
        (forger keys.1) ([], [])).support → entries.length ≤ bound) :
    Game.succProbability (P.batchBLSGame n d limit forger) ≤
      ((2 * bound : ℕ) : ℝ≥0) * Game.succProbability
        (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
          (batchToSingleBLSForger (fun _ => forger) n)) +
        ((P.G₀.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  refine succProbability_le_of_pmf_le ?_
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  rw [show P.batchBLSGame n d limit forger = _ from
    batchGame_eq_core digestEnc (P.blsNativeROMScheme n d) limit hlim WordBLSBatchEntry.msg
      (fun pk _ => P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0))
      (fun _ es => OracleComp.replicate es.length (P.G₀.sampleExp n d))
      (P.batchBLSCheckShared d)
      (fun pk es cs ws hg => by
        simp only [BiDecodablePairingGroupFamily.batchBLSCheckShared, hg, Bool.false_eq_true,
          ↓reduceIte])
      (fun _ es pairs v => v && es.any (fun e => !(pairs.map Prod.fst).contains e.msg))
      (fun _ _ _ => by simp) forger]
  have hcore := batchCore_le_wordEufCma digestEnc (P.blsNativeROMScheme n d) ⟨[], []⟩
    WordBLSBatchEntry.msg WordBLSBatchEntry.sig WordBLSBatchEntry.msg forger (fun _ _ => true)
    (fun pk e h => P.isElem₀ (d, e.sig) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, pk) =
        P.pairEncoded (d, e.sig, P.G₁.encode d (P.G₁.generator d)))
    (fun pk es ds => (ProbComp.eval (OracleComp.replicate es.length (P.G₀.sampleExp n d))).map
      fun ws => P.batchBLSCheckShared d pk es (ds.map digestEnc) ws)
    (bound := bound)
    (ε := (P.G₀.order d : ℝ≥0∞)⁻¹ + (((bound : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    hbound
    (fun keys _ entries cache' i _ _ hval hlook => by
      simp only [DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map]
      change (_ <$> (oracle (P.G₀.Carrier d) entries[i].msg).run cache') = _
      rw [run_oracle_of_lookup_eq_some hlook]
      simp only [PMF.monad_map_eq_map, PMF.pure_map, hval.1, hval.2, decide_true, Bool.and_self])
    (fun keys hkeys entries ds hlen hdsLen hinv => by
      obtain ⟨u, hu⟩ := bls_keyGen_mem_support P.toDecodablePairingGroupFamily n d hkeys
      let hFn : Fin entries.length → P.G₀.Carrier d := fun i => ds[i.cast hdsLen.symm]
      rw [← hu, show ds.map digestEnc = List.ofFn fun i => P.G₀.encode d (hFn i) from
        List.ext_getElem (by simp [hdsLen]) fun _ _ _ => by simp [hFn, digestEnc]]
      exact (P.eval_batchBLSCheckShared_le_inv_q n d u entries hFn (by
        simpa only [not_and_or, Bool.not_eq_true, ← hu, hFn] using hinv)).trans
        (add_le_add le_rfl (by
          exact_mod_cast div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity))))
  simp only [Bool.and_true] at hcore
  exact hcore.trans_eq (by
    rw [show batchToSingleBLSForger (fun _ => forger) n =
      fun pk => forger pk >>= queryAndPickEntry ⟨[], []⟩ WordBLSBatchEntry.msg
        WordBLSBatchEntry.sig WordBLSBatchEntry.msg from rfl]
    simp only [ENNReal.coe_add, ENNReal.coe_natCast,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)]
    rfl)

end BiDecodablePairingGroupFamily

/-- **Asymptotic adaptive EUF-CMA security of shared-public-key word-level BLS batch verification
(`batchVerifyBLSWordShared`) under `CoCDH`**. -/
theorem PrimeOrderGroupFamily.CoCDH.batchVerifyBLSWordSharedSecure
    (P : BiDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {limit : ℕ → ℕ}
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    (hforger : IsOraclePPT (encList encWordBLSBatchEntry) forger) :
    Negligible fun n =>
      Game.succProbability (P.batchBLSGame n (description n) (limit n) (forger n)) := by
  have hsingNeg := (PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme
    P.toDecodablePairingGroupFamily hCoCDH hdescription).negligible (batchToSingleBLSForger forger)
    (isOraclePPT_batchToSingleBLSForger hforger)
  have hinvOrder := hCoCDH.cdh.negligible_inv_order
  obtain ⟨keyC, keyD, hkeyLenG₁⟩ :=
    DecodablePairingGroupFamily.exists_keyLenBound_G₁ P.toPairingGroupFamily _ hdescription
  obtain ⟨bound, hboundPoly, hboundEntries⟩ := forger_entries_length_le encWordBLSBatchEntry
    hforger (keyPoly := fun n => keyC * (n + 1) ^ keyD) (by fun_prop)
    (scheme := fun n => P.blsNativeROMScheme n (description n))
    (digestEnc := fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
    fun n _ hk =>
      let ⟨u, hu⟩ := bls_keyGen_mem_support P.toDecodablePairingGroupFamily n (description n) hk
      hu ▸ hkeyLenG₁ n u
  have h2b : PolynomiallyBounded fun n => 2 * bound n := by fun_prop
  have hdiv : Negligible fun n => (bound n : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div hboundPoly negligible_inv_two_pow
  negligible using fun n =>
    P.succProbability_batchBLSGame_le n (description n) (limit n) (bound n) (hlim n) (forger n)
      fun keys hk entries st hent => hboundEntries n keys entries st hk hent

end Cslib.Crypto
