/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Probability.IID.Marked
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# The BLS signature scheme in the random-oracle model

This module formalizes the Boneh–Lynn–Shacham (BLS) signature scheme ([BonehShoup2023],
Section 15.5.1, pp. 627–629) in the random-oracle model, together with:

* `DecodablePairingGroupFamily` (defined in `CslibFrontier.Crypto.Computational.Pairing.Decodable`):
  a `PairingGroupFamily` whose first source group `G₀` admits a canonical polynomial-time
  recognizable encoding (`DecodablePrimeOrderGroupFamily`), enabling native word-level verification
  that rejects non-canonical group encodings without stand-in validity predicates.
* **Typed BLS (`PairingGroupFamily.blsTypedROMScheme`)**: keys `(α • g₁, α)` for uniform `α`,
  signing `σ := α • H(m)`, and verification `e(H(m), pk) = e(σ, g₁)`, proved correct
  (`blsTypedROMScheme_correct`), uniquely verifiable (`blsTypedROMScheme_unique`, yielding
  `sufCmaGame_blsTypedROMScheme_eq_eufCmaGame`), and bounded in the random-oracle EUF-CMA game via
  Coron's biased-coin co-CDH reduction (`succProbability_eufCmaGame_blsTypedROMScheme_le`, matching
  [BonehShoup2023], Theorem 15.1, eq. (15.9), `2.72 · (Q_s + 1)`).
* **Native word BLS (`DecodablePairingGroupFamily.blsNativeROMScheme`, `blsWordSign`,
  `blsWordVerify`)**: native strict-PPT key generation (`P.G₁.toFamily.schnorrSigKeyGen n d`),
  word-level signing and verification, canonical uniqueness
  (`blsNativeROMScheme_unique_of_canonical`), and equality of `wordSufCmaGame` and `wordEufCmaGame`
  (`wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`).

Notice that `succProbability_eufCmaGame_blsTypedROMScheme_le` bounds a distribution-level reduction
for an explicit typed call-bounded forger with ideal key generation, while
`succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw` generalizes the exponent distribution
`expLaw` of `blsBankedReduction` to any law `CloseTo` uniform modulo the group order. The full
asymptotic `ROMSignature.EUFCMA` and `ROMSignature.SUFCMA` theorems with explicit uniform
strict-PPT co-CDH reductions and exact law equality are proved in
`CslibFrontier.Crypto.Computational.Pairing.BLSSecurity`.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme`: typed ROM BLS scheme.
* `Cslib.Crypto.PairingGroupFamily.blsCoreHandler`, `Cslib.Crypto.PairingGroupFamily.bankStep`,
  `Cslib.Crypto.PairingGroupFamily.bankStepIndexed`,
  `Cslib.Crypto.PairingGroupFamily.bankStepHandler`, `Cslib.Crypto.PairingGroupFamily.BankInv`,
  `Cslib.Crypto.PairingGroupFamily.runBankedForge`,
  `Cslib.Crypto.PairingGroupFamily.blsBankedReduction`: shared presampled banked-oracle layer and
  Coron co-CDH reduction parameterized by coin law `coin` and exponent law `expLaw` (defaulting to
  uniform on `ZMod q`).
* `Cslib.Crypto.PairingGroupFamily.blsLoggedWordHandler`: logged BLS word-channel handler matching
  `ROMSignature.runLoggedForger` over `blsNativeROMScheme`.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsWordSign`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsWordVerify`: native word-level BLS scheme and
  strict oracle-PPT algorithms.

## Main results

* `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme_correct`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme_unique`,
  `Cslib.Crypto.PairingGroupFamily.sufCmaGame_blsTypedROMScheme_eq_eufCmaGame`: correctness and
  unique signatures for typed BLS.
* `Cslib.Crypto.PairingGroupFamily.coron_banked_succProbability_le`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`: shared
  banked Coron probabilistic decoupling step and quantitative co-CDH bound ([BonehShoup2023],
  Theorem 15.1, eq. (15.9)).
* `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw`:
  helper generalizing the exponent law of
  `succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked` within statistical distance `δ` of
  uniform (`(Qs + Qro + 1) * δ` loss; library infrastructure, not a source inequality).
* `Cslib.Crypto.DecodablePairingGroupFamily.isOraclePPTOn_blsWordSign`,
  `Cslib.Crypto.DecodablePairingGroupFamily.isOraclePPTOn_blsWordVerify`,
  `Cslib.Crypto.DecodablePairingGroupFamily.runWith_runLogged_routeWord_blsNativeROMScheme`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme_correct`,
  `Cslib.Crypto.DecodablePairingGroupFamily.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`:
  efficiency, correctness, and strong/existential equivalence for native word BLS.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.4.1 (Lemma 13.6, p. 543) and Section 15.5.1
  (pp. 627–629, Theorem 15.1).
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared unique-signature helper -/

/-- Generic `sufCma = eufCma` bridge for deterministic-verification unique-signature ROM schemes:
whenever `verify` checks `pred d sig` at the single hash query `m`, every `sign sk m` leaves `(m,
sig)` verifying against `m`'s cached digest, and at most one signature verifies per digest,
`sufCma` and `eufCma` coincide on `worldRealize`. -/
private theorem sufCma_worldRealize_eq_eufCma_of_unique {PK SK M Sig Digest : Type}
    [DecidableEq M] [DecidableEq Sig] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig M Digest)
    (pk : PK) (sk : SK) (pred : Digest → Sig → Bool)
    (hverify : ∀ m σ, scheme.verify pk m σ = (fun d => pred d σ) <$> OracleComp.query m)
    (hsign : ∀ m coins cache res,
      coins ∈ (scheme.signCoins sk m).support →
      res ∈ ((interpret (oracle Digest) (scheme.sign sk m coins)).run cache).support →
        ∃ d, res.2.lookup m = some d ∧ pred d res.1 = true)
    (hunique : ∀ d σ₁ σ₂, pred d σ₁ = true → pred d σ₂ = true → σ₁ = σ₂)
    (forger : ProbOracleComp (ForgerSpec M M Sig Digest) (M × Sig)) :
    Interactive.World.eval (world scheme sk) (worldRealize scheme pk forger
      (fun verified msig pairs => verified && !pairs.contains msig)) =
    Interactive.World.eval (world scheme sk) (worldRealize scheme pk forger
      (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)) := by
  rw [eval_world_worldRealize, eval_world_worldRealize]
  simp only [pmf_norm]
  have hlogged :
      ∀ res ∈ (ProbOracleComp.runWith (forgerWorldImpl scheme sk)
          (runLoggedForger forger) []).support,
        ∀ p ∈ res.1.2, ∃ d, res.2.lookup p.1 = some d ∧ pred d p.2 = true := by
    intro res hres
    supp_cases hres [runLoggedForger, ProbOracleComp.runWith_run_interpret] with
      ⟨⟨msig, pairs, cache⟩, hmem, rfl⟩
    refine ProbOracleComp.runWith_invariant _
      (fun st : List (M × Sig) × List (M × Digest) =>
        ∀ p ∈ st.1, ∃ d, st.2.lookup p.1 = some d ∧ pred d p.2 = true)
      (fun q state hs a st' hstep => ?_) forger ([], []) (fun _ h => by cases h)
      msig (pairs, cache) hmem
    rcases q with m | x
    · supp_cases hstep [logSigning, StateT.run, forgerWorldImpl, runWith_norm] with
        ⟨_, ⟨⟨sig, cache₁⟩, ⟨coins, hcoins, hsig⟩, rfl⟩, ⟨rfl, rfl⟩⟩
      rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hsign m coins state.2 (sig, cache₁) hcoins hsig
      · obtain ⟨d, hd, hpred⟩ := hs p hp
        exact ⟨d, (RandomOracle.mem_support_run_memoize_lookup _ _ hsig).1 _ _ hd, hpred⟩
    · supp_cases hstep [logSigning, StateT.run, forgerWorldImpl, sumHandler, runWith_norm] with
        ⟨_, ⟨⟨d, cache₁⟩, hd, rfl⟩, ⟨rfl, rfl⟩⟩
      exact fun p hp => let ⟨dp, hdp, hpred⟩ := hs p hp
        ⟨dp, (RandomOracle.mem_support_memoize_lookup _ _ hd).2.1 _ _ hdp, hpred⟩
  peel_binds x verified
  rcases x with ⟨⟨⟨msg, sig⟩, pairs⟩, cache⟩
  supp_cases verified_mem [hverify, interp_norm] with ⟨⟨d, cache'⟩, hd, rfl⟩
  cases hpred : pred d sig
  · rfl
  · simp only [Bool.true_and]
    congr 2
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, Prod.exists]
    refine ⟨fun hm => ⟨msg, sig, hm, rfl⟩, ?_⟩
    rintro ⟨m', sig₀, hpMem, rfl⟩
    obtain ⟨d₀, hd₀, hpred₀⟩ := hlogged _ x_mem (m', sig₀) hpMem
    supp_cases hd [run_oracle_of_lookup_eq_some hd₀]
    simpa only [hunique d sig sig₀ hpred hpred₀] using hpMem

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Canonical `Fintype` instance on `P.G₀.Carrier d`, matching `ZMod (P.G₀.order d)` via
`P.G₀.smul_generator_bijective d`. -/
@[instance_reducible]
noncomputable def fintypeG₀ (d : P.G₀.Desc) : Fintype (P.G₀.Carrier d) :=
  Fintype.ofBijective _ (P.G₀.smul_generator_bijective d)

/-! ### Typed BLS scheme in the random-oracle model -/

/-- The typed BLS signature scheme ([BonehShoup2023], Section 15.5.1, pp. 627–628) over `P` and
fixed parameters `d : P.G₀.Desc`, with `H : List Bool → P.G₀.Carrier d` modeled as a random
oracle returning uniform elements of `G₀`. -/
@[expose] noncomputable def blsTypedROMScheme (d : P.G₀.Desc) :
    ROMSignature.Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  keyGen := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign α msg _ := (fun h => α • h) <$> OracleComp.query msg
  verify u msg σ :=
    (fun h => decide (P.pair d h u = P.pair d σ (P.G₁.generator d))) <$> OracleComp.query msg

/-- **Correctness** of the typed BLS signature scheme: every honest signature verifies. -/
theorem blsTypedROMScheme_correct (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    (P.blsTypedROMScheme d).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [blsTypedROMScheme] with ⟨α, -, rfl⟩
  supp_cases hsigned [blsTypedROMScheme, interp_norm, oracle] with ⟨⟨h, cache₁⟩, hr, rfl⟩
  supp_cases hverified [blsTypedROMScheme, interp_norm,
    run_oracle_of_lookup_eq_some
      (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hr).1]
  simp only [map_smul, LinearMap.smul_apply, decide_true]

/-- **Unique signatures** for typed BLS: for any public key `u`, hash point `h`, and candidate
signatures `σ₁, σ₂`, if both satisfy the verification equation for `(u, h)` then `σ₁ = σ₂`. -/
theorem blsTypedROMScheme_unique (d : P.G₀.Desc) (u : P.G₁.Carrier d) (h σ₁ σ₂ : P.G₀.Carrier d)
    (h₁ : P.pair d h u = P.pair d σ₁ (P.G₁.generator d))
    (h₂ : P.pair d h u = P.pair d σ₂ (P.G₁.generator d)) :
    σ₁ = σ₂ :=
  P.pair_right_generator_injective d (h₁.symm.trans h₂)

/-- **Strong = existential unforgeability for typed BLS**: because signatures are unique per `(u,
m, H(m))`, `sufCmaGame` and `eufCmaGame` define the exact same distribution for every forger. -/
theorem sufCmaGame_blsTypedROMScheme_eq_eufCmaGame (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d)) :
    sufCmaGame (P.blsTypedROMScheme d) A = eufCmaGame (P.blsTypedROMScheme d) A := by
  rw [eufCmaGame_eq_worldGame]
  unfold sufCmaGame
  peel_binds keys s
  supp_cases keys_mem [blsTypedROMScheme] with ⟨α, -, rfl⟩
  refine sufCma_worldRealize_eq_eufCma_of_unique (P.blsTypedROMScheme d) (α • P.G₁.generator d) α
    (fun h σ => decide (P.pair d h (α • P.G₁.generator d) = P.pair d σ (P.G₁.generator d)))
    (fun _ _ => rfl) (fun m _ cache res _ hres => ?_)
    (fun h σ₁ σ₂ h₁ h₂ => P.blsTypedROMScheme_unique d (α • P.G₁.generator d) h σ₁ σ₂
      (decide_eq_true_eq.mp h₁) (decide_eq_true_eq.mp h₂)) _
  supp_cases hres [blsTypedROMScheme, interp_norm, oracle] with ⟨⟨h, cache₁⟩, hr, rfl⟩
  exact ⟨h,
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hr).1,
    by simp only [map_smul, LinearMap.smul_apply, decide_true]⟩

/-! ### Banked Coron reduction and typed Theorem 15.1 bound -/

/-- Shared handler collapsing signing and hash calls in `blsRunCore` and aggregate-signature
banked reductions. -/
def blsCoreHandler (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool)) (OracleComp (fun _ : List Bool => P.G₀.Carrier d))
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun signed =>
    (fun h => (α • h, m :: signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
  | .inr q => fun signed =>
    (fun h => (h, signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) q

/-- Running `blsCoreHandler` on a `(Qs, Qro)`-call-bounded program makes at most `Qs + Qro`
random-oracle hash queries. -/
theorem isQueryBounded_blsCoreHandler {γ : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ}
    {Qs Qro : ℕ} (hs : prog.IsCostBounded signingCost Qs)
    (hh : prog.IsCostBounded hashCost Qro) (signed : List (List Bool)) :
    ((OracleComp.interpret (P.blsCoreHandler d α) prog).run signed).IsQueryBounded (Qs + Qro) := by
  have htotal : prog.IsQueryBounded (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [signingCost, hashCost]
  exact IsCostBounded.run_interpret (cost' := fun _ => 1)
    (fun q _ => by cases q <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _))
    htotal signed

/-- Running `blsCoreHandler` under `ROMSignature.oracle` agrees with running the
`ROMSignature.handler` of `blsTypedROMScheme` (reassociating `(res, signed)` and `cache`). -/
theorem run_interpret_blsCoreHandler {γ : Type} (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (cache : List (List Bool × P.G₀.Carrier d)) (signed : List (List Bool)) :
    (interpret (oracle (P.G₀.Carrier d))
      ((interpret (P.blsCoreHandler d α) prog).run signed)).run cache =
    ((interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, signed)).map
      fun ⟨res, c', s'⟩ => ((res, s'), c') := by
  induction prog using OracleComp.induction generalizing cache signed with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q <;> (
      simp only [interp_norm, blsCoreHandler, handler, blsTypedROMScheme]
      dsimp only [StateT.run]
      simp only [interp_norm]
      dsimp only [Functor.map, StateT.map]
      simp only [pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun hc _ => ih _ hc.2 _)

/-- Collapse a typed `Forger` run and its final verification query into a single program over
`List Bool → P.G₀.Carrier d`. -/
private def blsRunCore (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      ((List Bool × P.G₀.Carrier d) × List (List Bool) × P.G₀.Carrier d) := do
  let res ← (OracleComp.interpret (P.blsCoreHandler d α) prog).run []
  let hstar ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) res.1.1
  return (res.1, res.2, hstar)

private theorem isQueryBounded_blsRunCore (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)}
    {Qs Qro : ℕ} (hs : prog.IsCostBounded signingCost Qs)
    (hh : prog.IsCostBounded hashCost Qro) :
    (P.blsRunCore d α prog).IsQueryBounded (Qs + Qro + 1) :=
  (IsCostBounded.bind (P.isQueryBounded_blsCoreHandler d α hs hh []) fun _ =>
    IsCostBounded.bind (IsCostBounded.query _) fun _ => IsCostBounded.pure _ 0).mono (by omega)

private theorem run_interpret_blsRunCore (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (oracle (P.G₀.Carrier d)) (P.blsRunCore d α prog)).run cache).map
        (fun ((msig, signed, hstar), _) =>
          decide (P.pair d hstar (α • P.G₁.generator d) =
            P.pair d msig.2 (P.G₁.generator d)) && !(signed.contains msig.1)) =
      (do
        let forged ← (interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])
        let verified ← (interpret (oracle (P.G₀.Carrier d))
          ((P.blsTypedROMScheme d).verify (α • P.G₁.generator d) forged.1.1 forged.1.2)).run
            forged.2.1
        return verified.1 && !(forged.2.2.contains forged.1.1)) := by
  simp only [blsRunCore, blsTypedROMScheme, interp_norm, pmf_norm,
    P.run_interpret_blsCoreHandler d α prog cache []]

/-- One step of the indexed banked oracle given a fresh candidate value `val`. -/
@[expose] def bankStep {Val H : Type} (proj : Val → H) (val : Val) (q : List Bool)
    (st : List (List Bool × (Val × ℕ)) × ℕ) : H × (List (List Bool × (Val × ℕ)) × ℕ) :=
  match st.1.lookup q with
  | some entry => (proj entry.1, (st.1, st.2 + 1))
  | none => (proj val, ((q, (val, st.2)) :: st.1, st.2 + 1))

/-- Indexed banked step over a fixed list `vals : List Val` and projection `proj : Val → H`,
consuming one step index per query (cache hit or miss) and inserting `(q, (val, step))` on cache
miss. -/
@[expose] def bankStepIndexed {Val H : Type} (proj : Val → H) (fallback : Val)
    (vals : List Val) (q : List Bool) (st : List (List Bool × (Val × ℕ)) × ℕ) :
    H × (List (List Bool × (Val × ℕ)) × ℕ) :=
  bankStep proj (vals.getD st.2 fallback) q st

/-- Stateful `Id` oracle handler running `bankStepIndexed`. -/
@[expose] def bankStepHandler {Val H : Type} (proj : Val → H) (fallback : Val)
    (vals : List Val) (q : List Bool) :
    StateT (List (List Bool × (Val × ℕ)) × ℕ) Id H :=
  fun st => bankStepIndexed proj fallback vals q st

/-- Table invariant for `bankStepIndexed`: stored indices are `< count`, stored values match
`vals.getD i fallback`, and distinct keys never share an index. -/
@[expose] def BankInv {Val : Type} (fallback : Val) (vals : List Val)
    (table : List (List Bool × (Val × ℕ))) (count : ℕ) : Prop :=
  (∀ q v i, (q, (v, i)) ∈ table → i < count ∧ v = vals.getD i fallback) ∧
    (∀ q₁ v₁ q₂ v₂ i, table.lookup q₁ = some (v₁, i) →
      table.lookup q₂ = some (v₂, i) → q₁ = q₂)

/-- `bankStepIndexed` preserves every previously cached table lookup. -/
theorem bankStepIndexed_lookup_mono {Val H : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (x : List Bool)
    (st : List (List Bool × (Val × ℕ)) × ℕ) :
    let ⟨_, table', _⟩ := bankStepIndexed proj fallback vals x st
    ∀ q e, st.1.lookup q = some e → table'.lookup q = some e := by
  rcases st with ⟨table, count⟩
  dsimp only [bankStepIndexed, bankStep]
  cases hlook : table.lookup x with
  | some _ => exact fun _ _ hq => hq
  | none =>
    intro q e hq
    have hne : q ≠ x := fun h => by simp [h, hlook] at hq
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hq]

/-- One step of `bankStepIndexed` preserves `BankInv`, records `x` at an index `< count + 1`, and
increments the step counter by `1`. -/
theorem bankStepIndexed_step_inv {Val H : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (x : List Bool)
    {st : List (List Bool × (Val × ℕ)) × ℕ}
    (hinv : BankInv fallback vals st.1 st.2) :
    let ⟨h, table', count'⟩ := bankStepIndexed proj fallback vals x st
    let vstar := match st.1.lookup x with
      | some (v, _) => v
      | none => vals.getD st.2 fallback
    BankInv fallback vals table' count' ∧
      (∃ i, table'.lookup x = some (vstar, i) ∧ h = proj vstar ∧ i < st.2 + 1) ∧
      count' = st.2 + 1 := by
  rcases st with ⟨table, count⟩
  dsimp only [bankStepIndexed, bankStep]
  cases hlook : table.lookup x with
  | some entry =>
    have hlt := (hinv.1 x entry.1 entry.2 (List.mem_of_lookup_eq_some hlook)).1
    exact ⟨⟨fun q v i h => ⟨Nat.lt_succ_of_lt (hinv.1 q v i h).1, (hinv.1 q v i h).2⟩, hinv.2⟩,
      ⟨entry.2, hlook, rfl, Nat.lt_succ_of_lt hlt⟩, rfl⟩
  | none =>
    refine ⟨⟨?_, ?_⟩, ⟨count, by simp, rfl, Nat.lt_succ_self _⟩, rfl⟩
    · rintro q v i h
      rcases List.mem_cons.mp h with ⟨rfl, rfl, rfl⟩ | htail
      · exact ⟨Nat.lt_succ_self _, rfl⟩
      · exact ⟨Nat.lt_succ_of_lt (hinv.1 q v i htail).1, (hinv.1 q v i htail).2⟩
    · intro q₁ v₁ q₂ v₂ i h1 h2
      rw [List.lookup_cons_eq_ite] at h1 h2
      split_ifs at h1 h2 with eq1 eq2 eq2
      · exact eq1.trans eq2.symm
      · cases h1
        exact absurd (hinv.1 _ _ _ (List.mem_of_lookup_eq_some h2)).1 (lt_irrefl _)
      · cases h2
        exact absurd (hinv.1 _ _ _ (List.mem_of_lookup_eq_some h1)).1 (lt_irrefl _)
      · exact hinv.2 _ _ _ _ _ h1 h2

private theorem bankStepIndexed_eq_withSampleList {Val H : Type} (proj : Val → H)
    (fallback : Val) (all : List Val) {γ : Type}
    (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : List (List Bool × (Val × ℕ))) (k : ℕ) :
    PMF.pure ((OracleComp.interpret (bankStepHandler proj fallback all) prog).run (table, k)) =
      ((OracleComp.interpret (withSampleList (spec := fun _ : List Bool => H) (m := PMF)
          fallback fun val q st => PMF.pure (bankStep proj val q st))
        prog).run ((table, k), all.drop k)).map fun (a, st, _) => (a, st) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp only [interp_norm, pmf_norm]; rfl
  | query_bind q cont ih =>
    have hhead : (all.drop k).headD fallback = all.getD k fallback := by
      rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [interp_norm]
    dsimp only [bankStepHandler, withSampleList, StateT.run, bankStepIndexed]
    simp only [pmf_norm, hhead, List.tail_drop]
    cases hlook : table.lookup q <;>
      simp only [bankStep, hlook, pmf_norm] <;> exact ih _ _ _

/-- Online `(bankStep id)` with fresh uniform draws reproduces `oracle H` on projected caches. -/
private theorem interpret_online_bankStep_eq_oracle {H γ : Type} [Fintype H] [Nonempty H]
    (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : List (List Bool × (H × ℕ))) (k : ℕ) :
    ((interpret (m := StateT (List (List Bool × (H × ℕ)) × ℕ) PMF)
        (fun q st => (PMF.uniformOfFintype H).bind fun val => PMF.pure (bankStep id val q st))
        prog).run (table, k)).map
      (fun (a, st) => (a, st.1.map fun (key, v, _) => (key, v))) =
      (interpret (oracle H) prog).run (table.map fun (key, v, _) => (key, v)) := by
  refine OracleComp.run_interpret_map_state _ _ (fun st => st.1.map fun (key, v, _) => (key, v))
    (fun q ⟨table, k⟩ => ?_) prog (table, k)
  have hlook := (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq q _).symm.trans
    (List.lookup_map_snd table Prod.fst q)
  cases htab : table.lookup q <;> simp only [htab] at hlook
  · rw [show oracle H q _ = (oracle H q).run _ from rfl, run_oracle_of_lookup_eq_none hlook]
    simp [bankStep, htab, pmf_norm]
  · rw [show oracle H q _ = (oracle H q).run _ from rfl, run_oracle_of_lookup_eq_some hlook]
    simp [bankStep, htab, pmf_norm, PMF.bind_const]

/-- Presampling `K` uniform digests reproduces `oracle H` for any `K`-query-bounded program. -/
theorem run_interpret_oracle_map_fst_eq_iid_bankStep {H γ : Type} [Fintype H] [Nonempty H]
    (fallback : H) {prog : OracleComp (fun _ : List Bool => H) γ} {K : ℕ}
    (hprog : prog.IsQueryBounded K) :
    ((interpret (oracle H) prog).run []).map Prod.fst =
      (PMF.iid (PMF.uniformOfFintype H) K).map fun hs =>
        ((OracleComp.interpret (bankStepHandler id fallback (List.ofFn hs)) prog).run
          ([], 0)).1 := by
  have hon := congrArg (PMF.map Prod.fst) (interpret_online_bankStep_eq_oracle prog [] 0)
  have hpre := congrArg (PMF.map Prod.fst) (hprog.run_interpret_presample
    (PMF.uniformOfFintype H) fallback (fun val q st => PMF.pure (bankStep id val q st)) ([], 0))
  simp only [List.map_nil, pmf_norm] at hon hpre
  rw [← hon, ← hpre]
  refine PMF.bind_congr_on_support _ _ _ fun hs _ => ?_
  have hdet := congrArg (PMF.map Prod.fst)
    (bankStepIndexed_eq_withSampleList id fallback (List.ofFn hs) prog [] 0)
  simpa only [List.drop_zero, pmf_norm] using hdet.symm

/-- Mapping values through `proj` commutes with `bankStepHandler`. -/
theorem interpret_bankStepHandler_map {Val H γ : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (p : OracleComp (fun _ : List Bool => H) γ)
    (t : List (List Bool × (Val × ℕ))) (cnt : ℕ) :
    (OracleComp.interpret (bankStepHandler id (proj fallback) (vals.map proj)) p).run
        (t.map fun e => (e.1, Prod.map proj id e.2), cnt) =
      let ⟨a, table', count'⟩ :=
        (OracleComp.interpret (bankStepHandler proj fallback vals) p).run (t, cnt)
      (a, (table'.map fun e => (e.1, Prod.map proj id e.2), count')) := by
  induction p using OracleComp.induction generalizing t cnt with
  | pure a => simp only [interp_norm, pmf_norm]; rfl
  | query_bind q cont ih =>
    have hget : (vals.map proj).getD cnt (proj fallback) = proj (vals.getD cnt fallback) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vals[cnt]? <;> rfl
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [interp_norm]
    dsimp only [bankStepHandler, StateT.run, bankStepIndexed, bankStep, id_eq]
    rw [List.lookup_map_snd]
    cases t.lookup q with
    | some e => exact ih (proj e.1) t (cnt + 1)
    | none =>
      simp only [Option.map_none, hget]
      exact ih (proj (vals.getD cnt fallback)) ((q, (vals.getD cnt fallback, cnt)) :: t) (cnt + 1)

/-- Deterministic banked handler simulating BLS signing and hash queries over `vals` projected
via `proj`. -/
private def runBankedHandler {Val : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool)) (StateT (List (List Bool × (Val × ℕ)) × ℕ) Id)
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun s st =>
    let r := bankStepIndexed proj fallback vals m st
    ((α • r.1, m :: s), r.2)
  | .inr q => fun s st =>
    let r := bankStepIndexed proj fallback vals q st
    ((r.1, s), r.2)

/-- Run a typed BLS-oracle program `prog` with `bankStepIndexed` over `vals : List Val` projected
via `proj : Val → P.G₀.Carrier d`. -/
def runBankedForge {Val γ : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    (γ × List (List Bool)) × (List (List Bool × (Val × ℕ)) × ℕ) :=
  ((OracleComp.interpret (P.runBankedHandler d α proj fallback vals) prog).run signed).run
    (table, count)

/-- Interpreting `blsCoreHandler` under `bankStepHandler` equals `runBankedForge`. -/
theorem runBankedForge_eq_interpret_blsCoreHandler {Val γ : Type} (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
      ((OracleComp.interpret (P.blsCoreHandler d α) prog).run signed)).run (table, count) =
      runBankedForge P d α proj fallback vals prog signed table count := by
  induction prog using OracleComp.induction generalizing signed table count with
  | pure a => simp only [interp_norm, pmf_norm]; rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q <;> (
      simp only [runBankedForge, runBankedHandler, blsCoreHandler, interp_norm]
      exact ih _ _ _ _)

private theorem interpret_bankStep_blsRunCore {Val : Type} (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
        (P.blsRunCore d α prog)).run ([], 0) =
      let f := P.runBankedForge d α proj fallback vals prog [] [] 0
      let last := bankStepIndexed proj fallback vals f.1.1.1 f.2
      ((f.1.1, f.1.2, last.1), last.2) := by
  simp only [blsRunCore, interp_norm, P.runBankedForge_eq_interpret_blsCoreHandler]
  rfl

private theorem runBankedForge_step {Val γ : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (q : List Bool ⊕ List Bool)
    (cont : ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q →
      OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    runBankedForge P d α proj fallback vals (PFunctor.FreeM.liftBind q cont) signed table count =
      match q, cont with
      | .inl m, cont =>
        let ⟨h, t', c'⟩ := bankStepIndexed proj fallback vals m (table, count)
        runBankedForge P d α proj fallback vals (cont (α • h)) (m :: signed) t' c'
      | .inr x, cont =>
        let ⟨h, t', c'⟩ := bankStepIndexed proj fallback vals x (table, count)
        runBankedForge P d α proj fallback vals (cont h) signed t' c' := by
  have hbind : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
  rcases q with m | x <;>
    (simp only [hbind, runBankedForge, runBankedHandler, interp_norm]; rfl)

private theorem runBankedForge_mono {Val γ : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    let res := runBankedForge P d α proj fallback vals prog signed table count
    (∀ q e, table.lookup q = some e → res.2.1.lookup q = some e) ∧
      (∀ m ∈ signed, m ∈ res.1.2) := by
  induction prog generalizing signed table count with
  | pure a => exact ⟨fun _ _ h => h, fun _ h => h⟩
  | liftBind q cont ih =>
    rcases q with q | q <;> (
      rw [P.runBankedForge_step]
      dsimp only
      rcases hr : bankStepIndexed proj fallback vals q (table, count) with ⟨h, t', c'⟩
      have hmono := hr ▸ bankStepIndexed_lookup_mono proj fallback vals q (table, count)
      refine ⟨fun q' e hq => ?_, fun q' hq => ?_⟩
      · exact (ih _ _ t' c').1 q' e (hmono q' e hq)
      · exact (ih _ _ t' c').2 q' (by simp [hq]))

/-- Signing/query count bounds and `BankInv` preservation for `runBankedForge`. -/
theorem runBankedForge_bounds {Val γ : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ}
    {Qs Qro : ℕ} (hs : prog.IsCostBounded signingCost Qs)
    (hh : prog.IsCostBounded hashCost Qro)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ)
    (hinv : BankInv fallback vals table count) :
    let ⟨⟨_, signed'⟩, table', count'⟩ :=
      runBankedForge P d α proj fallback vals prog signed table count
    signed'.length ≤ signed.length + Qs ∧ count' ≤ count + Qs + Qro ∧
      BankInv fallback vals table' count' := by
  induction prog generalizing Qs Qro signed table count with
  | pure a =>
    exact ⟨Nat.le_add_right _ _, (Nat.le_add_right count Qs).trans (Nat.le_add_right _ Qro), hinv⟩
  | liftBind q cont ih =>
    obtain ⟨hQs, hcontS⟩ := IsCostBounded.liftBind_iff.mp hs
    obtain ⟨hQro, hcontH⟩ := IsCostBounded.liftBind_iff.mp hh
    rcases q with q | q <;> (
      rw [P.runBankedForge_step]
      simp only [signingCost, hashCost, Nat.sub_zero] at hQs hQro hcontS hcontH
      dsimp only
      rcases hr : bankStepIndexed proj fallback vals q (table, count) with ⟨h, t', c'⟩
      have hstep := hr ▸ bankStepIndexed_step_inv proj fallback vals q hinv
      refine ⟨?_, ?_, ?_⟩
      · exact le_trans (ih _ (hcontS _) (hcontH _) _ t' c' hstep.1).1
          (by (try simp only [List.length_cons]); omega)
      · exact le_trans (ih _ (hcontS _) (hcontH _) _ t' c' hstep.1).2.1
          (by rw [hstep.2.2]; omega)
      · exact (ih _ (hcontS _) (hcontH _) _ t' c' hstep.1).2.2)

/-- Challenge element represented by a Coron sample `(c, ρ) : Bool × ZMod q` relative to
`v₀ : G₀`: `v₀ + ρ • g₀` when `c = true`, and `ρ • g₀` when `c = false`. -/
@[expose] def coronSampleElem (d : P.G₀.Desc) (v₀ : P.G₀.Carrier d)
    (x : Bool × ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  if x.1 then v₀ + x.2 • P.G₀.generator d else x.2 • P.G₀.generator d

@[simp] private theorem coronSampleElem_default (d : P.G₀.Desc) (v₀ : P.G₀.Carrier d) :
    P.coronSampleElem d v₀ (false, 0) = 0 := by
  simp [coronSampleElem]

/-- Presampled Coron co-CDH step: maintains `(table, aborted, count)` where each new hash point
draws the next `(c, ρ)` from `samples` (`(false, 0)` beyond `samples`). Hash queries return
`coronSampleElem d v₀ (c, ρ)`; signing queries return `ρ • u₀` when `c = false` and mark
`aborted = true` when `c = true`. -/
@[expose] noncomputable def blsBankedReductionStep (d : P.G₀.Desc) (u₀ v₀ : P.G₀.Carrier d)
    (samples : List (Bool × ZMod (P.G₀.order d))) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ) Id
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun (table, aborted, count) =>
    match table.lookup m with
    | some ((c, ρ), _) =>
      if c then (0, (table, true, count + 1))
      else (ρ • u₀, (table, aborted, count + 1))
    | none =>
      let val := samples.getD count (false, 0)
      let table' := (m, (val, count)) :: table
      if val.1 then (0, (table', true, count + 1))
      else (val.2 • u₀, (table', aborted, count + 1))
  | .inr q => fun (table, aborted, count) =>
    match table.lookup q with
    | some (sample, _) => (P.coronSampleElem d v₀ sample, (table, aborted, count + 1))
    | none =>
      let val := samples.getD count (false, 0)
      let table' := (q, (val, count)) :: table
      (P.coronSampleElem d v₀ val, (table', aborted, count + 1))

/-- Finish the banked Coron co-CDH reduction after the forger outputs `msig`. -/
@[expose] def blsBankedReductionFinish (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d)
    (samples : List (Bool × ZMod (P.G₀.order d)))
    (msig : List Bool × P.G₀.Carrier d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else
      let (cstar, rhostar) :=
        match table.lookup msig.1 with
        | some (sample, _) => sample
        | none => samples.getD count (false, 0)
      if cstar then msig.2 - rhostar • u₀ else 0

/-- Distribution-level banked Coron co-CDH reduction for an arbitrary typed `Forger`,
parameterized by the Bernoulli coin law `coin` and exponent law `expLaw` (defaulting to exact
uniform on `ZMod (P.G₀.order d)`). -/
@[expose] noncomputable def blsBankedReduction (d : P.G₀.Desc)
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid expLaw K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        P.blsBankedReductionFinish d u₀ samples res.1 res.2

/-- Exact deterministic agreement between `runBankedForge` and `blsBankedReductionStep` whenever
every signed message ends up in `table_final` with coin `false`. -/
theorem blsBankedReductionStep_eq_runBankedForge {γ : Type} (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d))
    (samples : List (Bool × ZMod (P.G₀.order d)))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (signed0 : List (List Bool))
    (table0 : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (count0 : ℕ) :
    let ⟨⟨out, signed'⟩, table', count'⟩ :=
      runBankedForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0
    (∀ m ∈ signed', ∀ c ρ i, table'.lookup m = some ((c, ρ), i) → c = false) →
    (OracleComp.interpret
        (P.blsBankedReductionStep d (α • P.G₀.generator d) (β • P.G₀.generator d) samples)
        prog).run (table0, false, count0) =
      (out, (table', false, count')) := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  have hsig (ρ : ZMod (P.G₀.order d)) : ρ • (α • P.G₀.generator d) = α • proj (false, ρ) := by
    simp [proj, coronSampleElem, smul_smul, mul_comm]
  induction prog generalizing signed0 table0 count0 with
  | pure a => exact fun _ => rfl
  | liftBind q cont ih =>
    rw [P.runBankedForge_step]
    have hbind : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    simp only [interp_norm]
    dsimp only [blsBankedReductionStep, StateT.run, bankStepIndexed, bankStep]
    rcases q with m | x
    · intro havoid
      have hfalse {cm : Bool} {ρm : ZMod (P.G₀.order d)} {i' t1}
          (hl : t1.lookup m = some ((cm, ρm), i')) :
          let r := P.runBankedForge d α proj (false, 0) samples
            (cont (α • proj (cm, ρm))) (m :: signed0) t1 (count0 + 1)
          (∀ q ∈ r.1.2, ∀ c ρ i, r.2.1.lookup q = some ((c, ρ), i) → c = false) →
            cm = false := fun h =>
        let ⟨hp, hm⟩ := P.runBankedForge_mono d α proj (false, 0) samples _ _ t1 (count0 + 1)
        h m (hm m List.mem_cons_self) cm ρm i' (hp m _ hl)
      cases hlook : table0.lookup m with
      | some e =>
        rcases e with ⟨⟨cm, ρm⟩, i'⟩
        simp only [hlook, bind] at havoid ⊢
        have hc := hfalse hlook havoid
        subst hc
        simpa only [Bool.false_eq_true, ↓reduceIte, hsig, StateT.run, runBankedForge,
          OracleComp.interpret] using ih _ _ _ _ havoid
      | none =>
        rcases hv : samples.getD count0 (false, 0) with ⟨cm, ρm⟩
        simp only [hlook, hv, bind] at havoid ⊢
        have hc := hfalse (t1 := (m, ((cm, ρm), count0)) :: table0) (i' := count0) (by simp) havoid
        subst hc
        simpa only [Bool.false_eq_true, ↓reduceIte, hsig, StateT.run, runBankedForge,
          OracleComp.interpret] using ih _ _ _ _ havoid
    · cases hlook : table0.lookup x <;>
        simpa only [hlook, bind, StateT.run] using ih _ signed0 _ _

private theorem map_coronSampleElem_uniform (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (v₀ : P.G₀.Carrier d) (c : Bool) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun ρ => P.coronSampleElem d v₀ (c, ρ)) =
      PMF.uniformOfFintype (P.G₀.Carrier d) := by
  have hbi : Function.Bijective fun ρ => P.coronSampleElem d v₀ (c, ρ) := by
    cases c
    · simpa [coronSampleElem] using P.G₀.smul_generator_bijective d
    · simpa [coronSampleElem] using
        (Equiv.addLeft v₀).bijective.comp (P.G₀.smul_generator_bijective d)
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbi)

/-- Shared Coron probabilistic decoupling and co-CDH transfer step for banked typed-ROM reductions:
given a presampled winning predicate `won`, target slot `idx`, avoid set `avoid`, and reduction
output `red` whose pointwise extraction succeeds whenever `won = true`, `cs idx = true`, and
`cs i = false` on `avoid`, the winning probability is at most `2.72 * a` times the co-CDH success
probability of `red`. -/
theorem coron_banked_succProbability_le {Coins : Type} (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (coinDist : PMF Coins) {K : ℕ} (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹)
    (won : ZMod (P.G₀.order d) → Coins → (Fin K → P.G₀.Carrier d) → Bool)
    (idx : ZMod (P.G₀.order d) → Coins → (Fin K → P.G₀.Carrier d) → Fin K)
    (avoid : ZMod (P.G₀.order d) → Coins → (Fin K → P.G₀.Carrier d) → Finset (Fin K))
    (red : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → Coins →
      (Fin K → Bool) → (Fin K → ZMod (P.G₀.order d)) → P.G₀.Carrier d)
    (hmarked : ∀ α s hs, won α s hs = true →
      idx α s hs ∉ avoid α s hs ∧ ((avoid α s hs).card : ℝ) + 1 ≤ a)
    (hpointwise : ∀ α β s cs rhos,
      let hs := fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)
      won α s hs = true → cs (idx α s hs) = true → (∀ i ∈ avoid α s hs, cs i = false) →
        red α β s cs rhos = (α * β) • P.G₀.generator d) :
    (Game.succProbability
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        coinDist.bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (won α s)) : ℝ) ≤
      2.72 * a * (Game.succProbability
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            coinDist.bind fun s =>
              (PMF.iid coin K).bind fun cs =>
                (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map fun rhos =>
                  decide (red α β s cs rhos = (α * β) • P.G₀.generator d)) : ℝ) := by
  rcases (inv_nonneg.mp (hcoin ▸ ENNReal.toReal_nonneg)).eq_or_lt with rfl | ha_pos
  · have hfalse : ∀ α s hs, won α s hs = false := fun α s hs => Bool.eq_false_iff.mpr fun h =>
      absurd (hmarked α s hs h).2 (not_le.mpr (by positivity))
    simp [Game.coe_succProbability, hfalse]
  let good α s hs (cs : Fin K → Bool) : Bool :=
    won α s hs && decide (cs (idx α s hs) = true ∧ ∀ i ∈ avoid α s hs, cs i = false)
  have henn :
      ENNReal.ofReal (1 / (2.72 * a)) *
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
            coinDist.bind fun s =>
              (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (won α s)) true ≤
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            coinDist.bind fun s =>
              (PMF.iid coin K).bind fun cs =>
                (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map fun rhos =>
                  decide (red α β s cs rhos = (α * β) • P.G₀.generator d)) true := by
    refine PMF.mul_bind_apply_le _ fun α => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      (coinDist.bind fun s => (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (won α s))]
    refine PMF.mul_bind_apply_le _ fun β => PMF.mul_bind_apply_le _ fun s => ?_
    calc ENNReal.ofReal (1 / (2.72 * a)) *
            ((PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (won α s)) true
        ≤ ((PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).bind fun hs =>
            (PMF.iid coin K).map (good α s hs)) true := by
          refine PMF.mul_bind_apply_le _ fun hs => ?_
          by_cases hwon : won α s hs = true
          · obtain ⟨hnot, hcard⟩ := hmarked α s hs hwon
            have hle := ENNReal.ofReal_le_of_le_toReal
              (Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin
                (avoid α s hs) hcard hnot)
            simp only [Function.comp_apply, hwon, PMF.pure_apply_self, mul_one]
            rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
            exact hle.trans_eq (congrArg _ (by ext cs; simp [good, hwon]))
          · simp [hwon]
      _ = ((PMF.iid coin K).bind fun cs =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map fun hs =>
              good α s hs cs) true :=
          congrArg (· true) (PMF.bind_comm _ _ _)
      _ ≤ _ := by
          refine PMF.bind_apply_mono_on_support _ true fun cs _ => ?_
          have hiid : (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map
              (fun rhos i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)) =
              PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K := by
            rw [← PMF.piFin_const,
              ← PMF.piFin_map (fun _ : Fin K => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
                (fun j ρ => P.coronSampleElem d (β • P.G₀.generator d) (cs j, ρ))]
            simp only [P.map_coronSampleElem_uniform, PMF.piFin_const]
          rw [← hiid, PMF.map_comp]
          refine PMF.map_true_mono _ fun rhos _ hpred => ?_
          simp only [Function.comp_apply, good, Bool.and_eq_true, decide_eq_true_eq] at hpred
          exact decide_eq_true_eq.mpr (hpointwise α β s cs rhos hpred.1 hpred.2.1 hpred.2.2)
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ true) henn
  ennreal_to_real at hreal
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hreal
  simpa only [Game.coe_succProbability, mul_comm (2.72 * a)] using hreal

/-- **Quantitative Coron bound for typed BLS (`blsTypedROMScheme`)**: for any typed call-bounded
forger `A` (`Qs` signing calls, `Qro` hash calls) and any Bernoulli coin `coin` with
`(coin true).toReal = a⁻¹` and `Qs + 1 ≤ a`, the EUF-CMA success probability is at most
`2.72 * a` times the co-CDH success probability of `P.blsBankedReduction d A (Qs + Qro + 1) coin`.
-/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹)
    (ha : (Qs + 1 : ℝ) ≤ a) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  let K := Qs + Qro + 1
  let resFn (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) :=
    (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
      (P.blsRunCore d α (A.forge (α • P.G₁.generator d) s))).run ([], 0)
  let wonPred (α : ZMod (P.G₀.order d))
      (x : (List Bool × P.G₀.Carrier d) × List (List Bool) × P.G₀.Carrier d) : Bool :=
    decide (P.pair d x.2.2 (α • P.G₁.generator d) = P.pair d x.1.2 (P.G₁.generator d)) &&
      !(x.2.1.contains x.1.1)
  let wonFn α s hs := wonPred α (resFn α s hs).1
  let RFn α s hs : Finset (Fin K) := ((resFn α s hs).1.2.1.filterMap fun m =>
    ((resFn α s hs).2.1.lookup m).bind fun e =>
      if h : e.2 < K then some ⟨e.2, h⟩ else none).toFinset
  let idxFn α s hs : Fin K := match (resFn α s hs).2.1.lookup (resFn α s hs).1.1.1 with
    | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, Nat.succ_pos _⟩
    | none => ⟨0, Nat.succ_pos _⟩
  have heuf_eq :
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          A.coins.bind fun s =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (wonFn α s) := by
    unfold ROMSignature.eufCmaGame
    rw [show (P.blsTypedROMScheme d).keyGen =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α) from rfl]
    simp only [pmf_norm]
    peel_binds α s
    simp only [← @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _]
    have hcore := P.run_interpret_blsRunCore d α (A.forge (α • P.G₁.generator d) s) []
    simp only [pmf_norm] at hcore
    rw [← hcore]
    simpa only [pmf_norm] using congrArg (PMF.map (wonPred α))
      (run_interpret_oracle_map_fst_eq_iid_bankStep 0
        (P.isQueryBounded_blsRunCore d α
          (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2))
  let redFn (α β : ZMod (P.G₀.order d)) (s : A.Coins) (cs : Fin K → Bool)
      (rhos : Fin K → ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
    let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
    let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
      (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
    P.blsBankedReductionFinish d (α • P.G₀.generator d) samples res.1 res.2
  have hpointwise (α β : ZMod (P.G₀.order d)) (s : A.Coins)
      (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) :
      let hs := fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)
      wonFn α s hs = true → cs (idxFn α s hs) = true → (∀ i ∈ RFn α s hs, cs i = false) →
        redFn α β s cs rhos = (α * β) • P.G₀.generator d := by
    intro hs hwon hcsStar hcsR
    let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
    let proj := P.coronSampleElem d (β • P.G₀.generator d)
    have hr := interpret_bankStepHandler_map proj (false, 0) samples
      (P.blsRunCore d α (A.forge (α • P.G₁.generator d) s)) [] 0
    rw [show proj (false, 0) = 0 from P.coronSampleElem_default d _,
      show samples.map proj = List.ofFn hs from by
        simp [samples, hs, List.map_ofFn, proj, Function.comp_def],
      List.map_nil, P.interpret_bankStep_blsRunCore d α proj (false, 0) samples] at hr
    rcases hf1 : P.runBankedForge d α proj (false, 0) samples
      (A.forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨msig, signed⟩, tab, cnt⟩
    have ⟨_, _, hinv1⟩ := hf1 ▸ P.runBankedForge_bounds d α proj (false, 0) samples
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
    rcases hlast : bankStepIndexed proj (false, 0) samples msig.1 (tab, cnt) with
      ⟨hlast_v, last_tab, last_cnt⟩
    simp only [hf1, hlast] at hr
    have ⟨hinvLast, ⟨iStar, hlast_look, hlast_val, hiStar_lt⟩, _⟩ :=
      hlast ▸ bankStepIndexed_step_inv proj (false, 0) samples msig.1 hinv1
    have hiK : iStar < K := by omega
    have havoid : ∀ m ∈ signed, ∀ c ρ i, tab.lookup m = some ((c, ρ), i) → c = false := by
      intro m hm c ρ i hmLook
      have ⟨_, hval⟩ := hinv1.1 m (c, ρ) i (List.mem_of_lookup_eq_some hmLook)
      have hpres := hlast ▸ bankStepIndexed_lookup_mono proj (false, 0) samples msig.1 (tab, cnt)
      exact (Prod.mk.inj (hval.trans (List.getD_ofFn_of_lt _ (by omega) _))).1.trans
        (hcsR ⟨i, by omega⟩ (by
          simp only [RFn, resFn, hr, List.mem_toFinset, List.mem_filterMap]
          exact ⟨m, hm, by simp [List.lookup_map_snd, hpres m _ hmLook, show i < K by omega]⟩))
    have hred := P.blsBankedReductionStep_eq_runBankedForge d α β samples
      (A.forge (α • P.G₁.generator d) s) [] [] 0
    simp only [proj, hf1] at hred
    dsimp only [redFn, samples] at hred ⊢
    rw [hred havoid]
    simp only [blsBankedReductionFinish, Bool.false_eq_true, ↓reduceIte]
    have hidx_eq : idxFn α s hs = ⟨iStar, hiK⟩ := by
      simp only [idxFn, resFn, hr, List.lookup_map_snd, hlast_look, Option.map_some,
        Prod.map_apply, id_eq, hiK, ↓reduceDIte]
    have hstar := (hinvLast.1 _ _ _ (List.mem_of_lookup_eq_some hlast_look)).2.trans
      (List.getD_ofFn_of_lt _ hiK _)
    rw [← hidx_eq, hcsStar] at hstar
    simp only [wonFn, wonPred, resFn, hr, Bool.and_eq_true, decide_eq_true_eq] at hwon
    rw [(P.pair_right_generator_injective d
      (by simpa [map_smul] using hwon.1) : α • hlast_v = msig.2).symm, hlast_val]
    cases hfl : tab.lookup msig.1 <;> (
      simp only [hfl] at hstar ⊢
      rw [hstar]
      simp [proj, coronSampleElem, smul_add, ← mul_smul, smul_comm α (rhos _)])
  have hmarked (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
      (hwon : wonFn α s hs = true) :
      idxFn α s hs ∉ RFn α s hs ∧ ((RFn α s hs).card : ℝ) + 1 ≤ a := by
    have hcore0 := P.interpret_bankStep_blsRunCore d α id 0 (List.ofFn hs)
      (A.forge (α • P.G₁.generator d) s)
    rcases hf0 : P.runBankedForge d α id 0 (List.ofFn hs)
      (A.forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨msig, signed⟩, tab, cnt⟩
    have ⟨hlen0, _, hinv0⟩ := hf0 ▸ P.runBankedForge_bounds d α id 0 (List.ofFn hs)
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
    rcases hlast0 : bankStepIndexed id 0 (List.ofFn hs) msig.1 (tab, cnt) with
      ⟨hlast_v, last_tab, last_cnt⟩
    simp only [hf0, hlast0] at hcore0
    have ⟨hinvLast, ⟨iStar, hlookStar, _, hiStar_lt⟩, _⟩ :=
      hlast0 ▸ bankStepIndexed_step_inv id 0 (List.ofFn hs) msig.1 hinv0
    have hnotMem : msig.1 ∉ signed := fun hm => by
      simp only [wonFn, wonPred, resFn, hcore0, List.contains_iff_mem.mpr hm, Bool.not_true,
        Bool.and_false, Bool.false_eq_true] at hwon
    refine ⟨fun hmem => ?_, ?_⟩
    · simp only [RFn, resFn, hcore0, idxFn, hlookStar, show iStar < K by omega, ↓reduceDIte,
        List.mem_toFinset, List.mem_filterMap, Option.bind_eq_some_iff] at hmem
      obtain ⟨m, hm_signed, ⟨v, j⟩, hml, hj⟩ := hmem
      split_ifs at hj
      rw [← Fin.mk.inj (Option.some.inj hj)] at hlookStar
      exact hnotMem (hinvLast.2 m v msig.1 _ j hml hlookStar ▸ hm_signed)
    · simp only [RFn, resFn, hcore0]
      exact le_trans (by exact_mod_cast Nat.succ_le_succ ((List.toFinset_card_le _).trans
        ((List.length_filterMap_le _ _).trans (by simpa using hlen0)))) ha
  rw [heuf_eq]
  simpa only [blsBankedReduction, pmf_norm, PMF.map] using
    P.coron_banked_succProbability_le d A.coins coin hcoin wonFn idxFn RFn redFn
      hmarked hpointwise

/-- Helper generalizing the exponent law of
`succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked` to any `expLaw` within statistical
distance `δ` of uniform on `ZMod (P.G₀.order d)`: incurs `(Qs + Qro + 1) * δ` additional loss
inside the `2.72 * a` factor (library infrastructure, not a source inequality). -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹)
    (ha : (Qs + 1 : ℝ) ≤ a)
    (expLaw : PMF (ZMod (P.G₀.order d))) {δ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))) expLaw δ) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d)) +
        ((Qs + Qro + 1 : ℕ) : ℝ) * (δ : ℝ)) := by
  have hunif := P.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked
    d A hA coin hcoin ha
  have hclose : CloseTo
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d))
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d))
      (((Qs + Qro + 1 : ℕ) * δ : ℝ≥0)) := by
    simp only [blsBankedReduction, pmf_norm]
    peel_binds
    simpa only [← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      (hexp.iid (Qs + Qro + 1)).bind_left _
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hadv
  exact hunif.trans (mul_le_mul_of_nonneg_left hadv
    (mul_nonneg (by norm_num) (by linarith only [ha, Nat.cast_nonneg (α := ℝ) Qs])))

/-- **Quantitative Coron co-CDH bound for typed BLS** ([BonehShoup2023], Theorem 15.1, eq. (15.9),
p. 629): for any typed call-bounded forger `A` making at most `Qs` signing queries and `Qro` hash
queries, `succProbability (eufCmaGame (P.blsTypedROMScheme d) A) ≤ 2.72 * (Qs + 1) * ...` for
`P.blsBankedReduction`. -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  refine P.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked d A hA
    ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
    (a := (Qs + 1 : ℝ)) ?_ le_rfl
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := ⟨0, Nat.succ_pos _⟩) (b := true) rfl
    fun _ _ h => Fin.ext (of_decide_eq_true h)]
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_succ]

/-- Logged BLS word-channel handler on `(pairs, cache)` matching `ROMSignature.runLoggedForger`
over `DecodablePairingGroupFamily.blsNativeROMScheme` at secret scalar `α`: `(false, m)` signs `m`
with `α` and logs `(m, σ)` in `pairs`, while `(true, m)` queries the `G₀` random oracle and
encodes the digest. -/
@[expose] noncomputable def blsLoggedWordHandler (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) :
    Bool × List Bool →
      StateT (List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d)) PMF (List Bool)
  | (false, m), (pairs, cache) =>
      (ROMSignature.oracle (P.G₀.Carrier d) m cache).map fun p =>
        (P.G₀.encode d (α • p.1), ((m, P.G₀.encode d (α • p.1)) :: pairs, p.2))
  | (true, m), (pairs, cache) =>
      (ROMSignature.oracle (P.G₀.Carrier d) m cache).map fun p =>
        (P.G₀.encode d p.1, (pairs, p.2))

end PairingGroupFamily

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-! ### Native word-level BLS algorithms and scheme -/

/-- Native BLS signing on encoded hash digests: query `msg`, reading at most `limit` reply
bits, then scalar-multiply the encoded digest in `G₀` by `ofBits sk`. -/
@[expose] def blsWordSign (d : P.G₀.Desc) (limit : ℕ) (sk msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let hBits ← List.take limit <$> ProbOracleComp.query ((), msg)
  return P.G₀.smul (d, ofBits sk, hBits)

/-- Native BLS verification on bit-string signatures: query `msg`, reading at most `limit` reply
bits, test `P.isElem₀ (d, sig)`, and check
`P.pairEncoded (d, hBits, pk) = P.pairEncoded (d, sig, encode g₁)`. -/
@[expose] def blsWordVerify (d : P.G₀.Desc) (limit : ℕ) (pk msg sig : List Bool) :
    FunctionOracleComp Unit Bool := do
  let hBits ← List.take limit <$> ProbOracleComp.query ((), msg)
  return P.isElem₀ (d, sig) &&
    decide (P.pairEncoded (d, hBits, pk) =
      P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))

/-- `blsWordSign` is uniformly strict oracle-PPT in the description, unary reply limit, secret key
and message. -/
theorem isOraclePPTOn_blsWordSign :
    IsOraclePPTOn (encProd P.G₀.encDesc (encProd encUnary (encProd encBits encBits))) encBits
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool =>
        P.blsWordSign p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  ppt [DecodablePairingGroupFamily.blsWordSign]

/-- `blsWordVerify` is uniformly strict oracle-PPT in the description, unary reply limit, public
key, message and signature. -/
theorem isOraclePPTOn_blsWordVerify :
    IsOraclePPTOn
      (encProd P.G₀.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool × List Bool =>
        P.blsWordVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  ppt [DecodablePairingGroupFamily.blsWordVerify]

/-- **The native word-level BLS signature scheme in the random-oracle model**
([BonehShoup2023], Section 15.5.1, pp. 627–628) at security parameter `n` and group parameters
`d`. Key generation samples `sk ← P.G₁.toFamily.sampleExp n d` and sets `pk := encode (sk • g₁)`
via `P.G₁.toFamily.schnorrSigKeyGen n d`. Verification rejects non-canonical signature words via
`P.isElem₀`. -/
@[expose] noncomputable def blsNativeROMScheme (n : ℕ) (d : P.G₀.Desc) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (P.G₀.Carrier d) where
  keyGen := ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign sk msg _ :=
    (fun h => P.G₀.smul (d, ofBits sk, P.G₀.encode d h)) <$> OracleComp.query msg
  verify pk msg sig :=
    (fun h => P.isElem₀ (d, sig) &&
      decide (P.pairEncoded (d, P.G₀.encode d h, pk) =
        P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))) <$>
      OracleComp.query msg

/-- Exact joint realization of `blsWordSign` against any stateful `G₀` oracle whenever every
canonical digest encoding has length at most `limit`. -/
theorem runWith_blsWordSign (n : ℕ) (d : P.G₀.Desc) {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    {Store : Type} (reply : List Bool → StateT Store PMF (P.G₀.Carrier d))
    (sk msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map (P.G₀.encode d) id))
        (P.blsWordSign d limit sk msg) state =
      OracleComp.runWith reply ((P.blsNativeROMScheme n d).sign sk msg ()) state := by
  simp only [blsWordSign, blsNativeROMScheme, runWith_norm, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by simp [List.take_of_length_le (hlim h)]

/-- Exact joint realization of `blsWordVerify` against any stateful `G₀` oracle whenever every
canonical digest encoding has length at most `limit`. -/
theorem runWith_blsWordVerify (n : ℕ) (d : P.G₀.Desc) {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    {Store : Type} (reply : List Bool → StateT Store PMF (P.G₀.Carrier d))
    (pk msg sig : List Bool) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map (P.G₀.encode d) id))
        (P.blsWordVerify d limit pk msg sig) state =
      OracleComp.runWith reply ((P.blsNativeROMScheme n d).verify pk msg sig) state := by
  simp only [blsWordVerify, blsNativeROMScheme, runWith_norm, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by simp [List.take_of_length_le (hlim h)]

private theorem ofBits_encScalar_eq (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
  (congrArg (Nat.cast : ℕ → ZMod _) (Turing.MultiTapeTM.Decoder.nat.decode_enc α.val)).trans
    (ZMod.natCast_zmod_val α)

/-- Running `ROMSignature.runLoggedForger (routeWordProgram digestEnc prog)` in the native BLS
signing world at `sk = P.G₁.toFamily.encScalar d α` agrees with running `prog` directly against
`P.blsLoggedWordHandler d α` (reassociating `(a, pairs, cache)` to `((a, pairs), cache)`). -/
theorem runWith_runLogged_routeWord_blsNativeROMScheme (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    (prog : FunctionOracleComp Bool (List Bool × List Bool)) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
        (runLoggedForger (routeWordProgram digestEnc prog)) [] =
      (ProbOracleComp.runWith (P.blsLoggedWordHandler d α) prog ([], [])).map
        fun (a, pairs, cache) => ((a, pairs), cache) := by
  intro digestEnc
  simp only [runLoggedForger, ProbOracleComp.runWith_run_interpret]
  congr 1
  rw [run_interpret_routeWordProgram]
  refine congrArg (ProbOracleComp.runWith · prog ([], [])) ?_
  funext ⟨op, word⟩ ⟨pairs, cache⟩
  cases op <;> (
    simp only [PairingGroupFamily.blsLoggedWordHandler, wordQuery, logSigning, forgerWorldImpl,
      blsNativeROMScheme, OracleComp.interpret_map, OracleComp.interpret_query, runWith_norm,
      interp_norm, pmf_norm, StateT.run, P.G₀.smul_encode, P.ofBits_encScalar_eq]
    simp only [Functor.map, StateT.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
    rfl)

private theorem blsNativeROMScheme_sign_verifies (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d)) (m : List Bool)
    (cache : List (List Bool × P.G₀.Carrier d))
    (res : List Bool × List (List Bool × P.G₀.Carrier d))
    (hres : res ∈ ((interpret (oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).sign (P.G₁.toFamily.encScalar d α) m ())).run cache).support) :
    ∃ h, @List.lookup _ _ instBEqOfDecidableEq m res.2 = some h ∧
      (P.isElem₀ (d, res.1) &&
        decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
          P.pairEncoded (d, res.1, P.G₁.encode d (P.G₁.generator d)))) = true := by
  supp_cases hres [blsNativeROMScheme, interp_norm, oracle] with ⟨⟨h, cache₁⟩, hr, rfl⟩
  refine ⟨h,
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hr).1, ?_⟩
  simp only [isElem₀, P.G₀.smul_encode, P.ofBits_encScalar_eq, P.pairEncoded_encode, map_smul,
    LinearMap.smul_apply, decide_true, Bool.and_true]
  exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (α • h)

/-- **Correctness** of `blsNativeROMScheme`: every generated key pair and signature verifies. -/
theorem blsNativeROMScheme_correct (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    (P.blsNativeROMScheme n d).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  obtain ⟨h, hlookup, hver⟩ := P.blsNativeROMScheme_sign_verifies n d α m cache signed hsigned
  supp_cases hverified [blsNativeROMScheme, interp_norm, run_oracle_of_lookup_eq_some hlookup]
  exact hver

/-- **Canonical unique signatures** for native BLS verification under a canonical `G₁` public key
`P.G₁.encode d u`: checking `P.isElem₀` and the pairing equation determines `sig : List Bool`
uniquely. -/
theorem blsNativeROMScheme_unique_of_canonical (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (h : P.G₀.Carrier d) (sig₁ sig₂ : List Bool)
    (h₁ : P.isElem₀ (d, sig₁) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d u) =
        P.pairEncoded (d, sig₁, P.G₁.encode d (P.G₁.generator d)))
    (h₂ : P.isElem₀ (d, sig₂) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d u) =
        P.pairEncoded (d, sig₂, P.G₁.encode d (P.G₁.generator d))) :
    sig₁ = sig₂ := by
  obtain ⟨σ₁, _, hσ₁⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h₁.1
  obtain ⟨σ₂, _, hσ₂⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h₂.1
  change P.G₀.Carrier d at σ₁ σ₂
  dsimp only [toDecodableG₀] at hσ₁ hσ₂
  rw [← hσ₁] at h₁ ⊢
  rw [← hσ₂] at h₂ ⊢
  simp only [P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at h₁ h₂
  exact congrArg _ (P.blsTypedROMScheme_unique d u h σ₁ σ₂ h₁.2 h₂.2)

/-- **Strong = existential unforgeability for native BLS**: for every word forger, `wordSufCmaGame`
and `wordEufCmaGame` coincide. -/
theorem wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordSufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d) forger =
      wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        forger := by
  unfold wordSufCmaGame wordEufCmaGame worldGame
  peel_binds keys
  supp_cases keys_mem [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  change ZMod (P.G₀.order d) at α
  have hcontains := @List.contains_beq_congr (List Bool × List Bool)
    (@instBEqProd _ _ List.instBEq List.instBEq) _
    (@instBEqProd _ _ instBEqOfDecidableEq instBEqOfDecidableEq) _
  have hcontainsMsg := @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _
  simpa only [hcontains, hcontainsMsg] using sufCma_worldRealize_eq_eufCma_of_unique
    (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) (P.G₁.toFamily.encScalar d α)
    (fun h sig => P.isElem₀ (d, sig) &&
      decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
        P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d))))
    (fun _ _ => rfl)
    (fun m _ cache res _ hres => P.blsNativeROMScheme_sign_verifies n d α m cache res hres)
    (fun h sig₁ sig₂ h₁ h₂ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      exact P.blsNativeROMScheme_unique_of_canonical d (α • P.G₁.generator d) h sig₁ sig₂ h₁ h₂)
    (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (forger (P.G₁.encode d (α • P.G₁.generator d))))

/-- **Native BLS SUF-CMA ↔ EUF-CMA**: strong unforgeability and existential unforgeability coincide
in the random-oracle model. -/
theorem sufCma_iff_eufCma_blsNativeROMScheme (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] :
    ROMSignature.SUFCMA (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) ↔
    ROMSignature.EUFCMA (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  ⟨ROMSignature.SUFCMA.eufCma, fun hEuf => ROMSignature.SUFCMA.of_negligible fun prog hprog => by
    simpa only [wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame] using
      hEuf.negligible prog hprog⟩

end DecodablePairingGroupFamily

end Cslib.Crypto
