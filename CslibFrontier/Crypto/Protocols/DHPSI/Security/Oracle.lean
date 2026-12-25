/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.Defs
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Random-oracle collision, commutation, replay, and simulator primitives for `DH-PSI`

Provides the shared random-oracle and simulator infrastructure consumed by the chronological DDH
hybrid engine (`CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid`) and the protocol security
bridges (`CslibFrontier.Crypto.Protocols.DHPSI.Security.PeerBridge`):

* Birthday collision bounds for `dhpsiROOracle` and `dhpsiPrefixComp` via `CloseTo.bind_of_eq_on`.
* Cache invariants `dhpsiROInv` and exact collision-free finalization
  (`dhpsiPrefixComp_noCol_finalize`).
* Order-independence and deduplication of `dhpsiQueryHashes` against `dhpsiROOracle`.
* Double-blind replay (`dhpsiReplayDoubleBlind`), random group-element sampling
  (`dhpsiSampleRandElems`), and certified uniform strict oracle-PPT simulators for 2-message and
  3-message client and server corruption.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.dhpsiPrefixComp`: combined adaptive-choose and hash-query prefix.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiROInv`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiHasZeroOutput`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCacheFunc`: cache invariant, zero-output predicate, and
  recovered group-valued oracle function.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiSimBlindWord`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiSimBlindWords`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiSimDoubleBlindWords`: total word/set blinding helpers on
  internal random-oracle cache entries and DDH challenge group elements.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiReplayDoubleBlind`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiSampleRandElems`: replay table lookup and uniform element
  sampling.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiPeerSimCore`, `Cslib.Crypto.Protocols.DHPSI.dhpsiClient2Sim`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClient3Sim`, `Cslib.Crypto.Protocols.DHPSI.dhpsiServer2Sim`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServer3Sim`: certified simulators.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.advantage_bind_noCollision_le`: birthday collision game hop.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiPrefixComp_noCol_finalize`: collision-free finalization
  correctness.
* `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiROOracle_queryHashes_comm_pairs`,
  `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiROOracle_queryHashes_filter_of_pairs`: commutation
  and deduplication of random-oracle hash queries.
* `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiClient2Sim`,
  `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiClient3Sim`,
  `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiServer2Sim`,
  `Cslib.Crypto.Protocols.DHPSI.isOraclePPTOn_dhpsiServer3Sim`: strict oracle-PPT certificates.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Cslib.Interactive Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### `dhpsiQueryHashes` execution helpers -/

private noncomputable abbrev dhpsiHashListComp (limit : ℕ) (ls : List (List Bool)) :
    FunctionOracleComp Unit (List (List Bool × List Bool)) :=
  ls.mapM fun x => (x, ·) <$> (List.take limit <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))

/-- Querying the empty list with `dhpsiQueryHashes` does not modify the oracle state. -/
@[simp]
theorem runWith_dhpsiROOracle_queryHashes_nil (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : List ((Unit × List Bool) × List Bool)) :
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) []) c =
      PMF.pure ([], c) := by
  simp [dhpsiQueryHashes, dhpsiCanonWords, runWith_norm]

/-- `dhpsiQueryHashes` issues at most `(dhpsiCanonWords xs).length` oracle queries. -/
theorem dhpsiQueryHashes_isQueryBounded (limit : ℕ) (xs : List (List Bool)) :
    (dhpsiQueryHashes limit xs).IsQueryBounded (dhpsiCanonWords xs).length := by
  suffices h : ∀ ls : List (List Bool), (dhpsiHashListComp limit ls).IsQueryBounded ls.length from
    h (dhpsiCanonWords xs)
  intro ls
  induction ls with
  | nil => simpa using IsCostBounded.pure ([] : List (List Bool × List Bool)) 0
  | cons x ls ih =>
    rw [dhpsiHashListComp, List.mapM_cons, List.length_cons, Nat.add_comm]
    have hx : ProbOracleComp.IsQueryBounded ((x, ·) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.isCostBounded_map_iff _ _ _).mpr (by
        simpa [ProbOracleComp.query] using
          IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr ((), x))))
    exact hx.bind fun _ => Nat.add_zero ls.length ▸ ih.bind fun _ => IsCostBounded.pure _ 0

/-! ### ZMod-valued RO representation, birthday collisions, and prefix program -/

private noncomputable def dhpsiZModOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    Unit × List Bool →
      StateT (List ((Unit × List Bool) × ZMod (F.order d))) PMF (ZMod (F.order d)) :=
  memoize fun _ => PMF.uniformOfFintype (ZMod (F.order d))

private noncomputable def dhpsiEncodeCache (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : List ((Unit × List Bool) × ZMod (F.order d))) : List ((Unit × List Bool) × List Bool) :=
  c.map fun p => (p.1, F.encode d (p.2 • F.generator d))

private noncomputable def dhpsiLiftZMod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp (fun _ : Unit × List Bool => ZMod (F.order d)) α :=
  OracleComp.interpret (sumHandler
    (fun m => ProbOracleComp.sample (spec := fun _ : Unit × List Bool => ZMod (F.order d))
      (ProbComp.unifFin m))
    (fun q : Unit × List Bool => (fun t : ZMod (F.order d) =>
      F.encode d (t • F.generator d)) <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => ZMod (F.order d)) q)) program

private theorem runWith_dhpsiZModOracle_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (program : FunctionOracleComp Unit α)
    (c : List ((Unit × List Bool) × ZMod (F.order d))) :
    (ProbOracleComp.runWith (dhpsiZModOracle F d) (dhpsiLiftZMod F d program) c).map
      (fun p => (p.1, dhpsiEncodeCache F d p.2)) =
      ProbOracleComp.runWith (dhpsiROOracle F d) program (dhpsiEncodeCache F d c) := by
  refine ProbOracleComp.runWith_map_response_state
    (fun _ t => F.encode d (t • F.generator d)) (dhpsiZModOracle F d) (dhpsiROOracle F d)
    (dhpsiEncodeCache F d) ?_ program c
  intro q s
  have hlu := List.lookup_map_snd s (fun t : ZMod (F.order d) => F.encode d (t • F.generator d)) q
  rcases h : s.lookup q with _ | t <;>
    simp [dhpsiZModOracle, dhpsiROOracle, dhpsiEncodeCache, memoize, hlu, h, pmf_norm]

/-- Combined adaptive input-selection and canonical hash-query prefix program. -/
@[expose] noncomputable def dhpsiPrefixComp (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (includeB : Bool) (n : ℕ)
    (d : F.Desc) :
    FunctionOracleComp Unit
      (DHPSIChoice × List (List Bool × List Bool) × List (List Bool × List Bool)) := do
  let choice ← choose n d
  let hA ← dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords choice.clientSet)
  if includeB then
    let hB ← dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords choice.serverSet)
    return (choice, hA, hB)
  else
    return (choice, hA, [])

private theorem hasOutputCollision_dhpsiEncodeCache_iff (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (c : List ((Unit × List Bool) × ZMod (F.order d))) :
    HasOutputCollision (dhpsiEncodeCache F d c) ↔ HasOutputCollision c := by
  have hinj : Function.Injective fun t : ZMod (F.order d) => F.encode d (t • F.generator d) :=
    (F.encode_injective d).comp (F.smul_generator_injective d)
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, hne, heq⟩
    rcases List.mem_map.mp he₁ with ⟨p₁, hp₁, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨p₂, hp₂, rfl⟩
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hinj heq⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
    exact ⟨_, List.mem_map_of_mem hp₁, _, List.mem_map_of_mem hp₂, hne,
      congrArg (fun t => F.encode d (t • F.generator d)) heq⟩

private theorem dhpsiLiftZMod_spec (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {α : Type}
    {program : FunctionOracleComp Unit α} {q : ℕ} (hq : program.IsQueryBounded q) :
    (dhpsiLiftZMod F d program).IsQueryBounded q ∧
      ProbOracleComp.runWith (dhpsiROOracle F d) program [] =
        (ProbOracleComp.runWith (dhpsiZModOracle F d) (dhpsiLiftZMod F d program) []).map
          (fun p => (p.1, dhpsiEncodeCache F d p.2)) := by
  refine ⟨hq.interpret fun op => ?_, by
    simpa [dhpsiEncodeCache] using (runWith_dhpsiZModOracle_eq F d program []).symm⟩
  cases op with
  | inl m => simpa using ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin m)
  | inr r => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (by
      simpa [ProbOracleComp.query] using
        IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr r))

private theorem toOuterMeasure_hasOutputCollision_dhpsiROOracle_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {α : Type}
    {program : FunctionOracleComp Unit α} {q : ℕ} (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) program []).toOuterMeasure
        {x | HasOutputCollision x.2} ≤ (q.choose 2 : ℝ≥0∞) / F.order d := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hqb, hrun⟩ := dhpsiLiftZMod_spec F d hq
  rw [hrun, PMF.toOuterMeasure_map_apply,
    show (fun p : α × List ((Unit × List Bool) × ZMod (F.order d)) =>
        (p.1, dhpsiEncodeCache F d p.2)) ⁻¹' {x | HasOutputCollision x.2} =
      {x | HasOutputCollision x.2} from Set.ext fun ⟨_, c⟩ =>
        hasOutputCollision_dhpsiEncodeCache_iff F d c]
  simpa only [dhpsiZModOracle, ZMod.card] using
    toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le
      (Query := Unit × List Bool) (Digest := ZMod (F.order d)) hqb

/-- Predicate asserting that some cached random-oracle output equals `F.encode d 0`. -/
@[expose] def dhpsiHasZeroOutput (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) : Prop :=
  ∃ e ∈ s, e.2 = F.encode d 0

private theorem dhpsiHasZeroOutput_encodeCache_iff (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (c : List ((Unit × List Bool) × ZMod (F.order d))) :
    dhpsiHasZeroOutput F d (dhpsiEncodeCache F d c) ↔
      (0 : ZMod (F.order d)) ∈ c.map Prod.snd := by
  simp only [dhpsiHasZeroOutput, dhpsiEncodeCache, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, heq⟩
    have h0 : p.2 • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
      simpa using F.encode_injective d heq
    exact ⟨p, hp, F.smul_generator_injective d h0⟩
  · rintro ⟨p, hp, hp0⟩
    exact ⟨(p.1, F.encode d (p.2 • F.generator d)), ⟨p, hp, rfl⟩, by simp [hp0]⟩

private theorem toOuterMeasure_dhpsiHasZeroOutput_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {α : Type} {program : FunctionOracleComp Unit α} {q : ℕ}
    (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) program []).toOuterMeasure
        {x | dhpsiHasZeroOutput F d x.2} ≤ (q : ℝ≥0∞) / F.order d := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hqb, hrun⟩ := dhpsiLiftZMod_spec F d hq
  rw [hrun, PMF.toOuterMeasure_map_apply,
    show (fun p : α × List ((Unit × List Bool) × ZMod (F.order d)) =>
        (p.1, dhpsiEncodeCache F d p.2)) ⁻¹' {x | dhpsiHasZeroOutput F d x.2} =
      {x | (0 : ZMod (F.order d)) ∈ x.2.map Prod.snd} from Set.ext fun ⟨_, c⟩ =>
        dhpsiHasZeroOutput_encodeCache_iff F d c]
  have hstep : ∀ (key : Unit × List Bool) (c : List ((Unit × List Bool) × ZMod (F.order d))),
      (0 : ZMod (F.order d)) ∉ c.map Prod.snd →
      (dhpsiZModOracle F d key c).toOuterMeasure
        {x | (0 : ZMod (F.order d)) ∈ x.2.map Prod.snd} ≤
        (1 : ℕ) * (F.order d : ℝ≥0∞)⁻¹ := fun key c hgood => by
    cases hlu : c.lookup key with
    | some v =>
      rw [dhpsiZModOracle, memoize_of_some _ _ _ _ hlu]
      simp only [PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood,
        ↓reduceIte, zero_le]
    | none =>
      rw [dhpsiZModOracle, memoize_of_none _ _ _ hlu]
      change ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun t => (t, (key, t) :: c)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      have hset : (fun t : ZMod (F.order d) => (t, (key, t) :: c)) ⁻¹'
          {x | (0 : ZMod (F.order d)) ∈ x.2.map Prod.snd} = {(0 : ZMod (F.order d))} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_cons, List.mem_cons, hgood,
          or_false, Set.mem_singleton_iff, eq_comm]
      rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card,
        Nat.cast_one, one_mul]
  simpa only [mul_zero, add_zero, div_eq_mul_inv] using
    ProbOracleComp.toOuterMeasure_bad_le
      (bad := fun c : List ((Unit × List Bool) × ZMod (F.order d)) =>
        (0 : ZMod (F.order d)) ∈ c.map Prod.snd)
      (fun _ => 1) (fun _ => (F.order d : ℝ≥0∞)⁻¹) 0 hstep
      (fun _ _ _ _ _ _ => by simp) hqb hqb (s := []) (by simp)

/-- Two continuations that agree on every collision-free and zero-free `dhpsiROOracle` cache state
have distinguishing advantage bounded by `(q + 1).choose 2 / F.order d`. -/
theorem advantage_bind_noCollision_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (program : FunctionOracleComp Unit α) {q : ℕ} (hq : program.IsQueryBounded q)
    (k₁ k₂ : α → List ((Unit × List Bool) × List Bool) → Game)
    (heq : ∀ r st, (r, st) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) program []).support →
      ¬ HasOutputCollision st → ¬ dhpsiHasZeroOutput F d st → k₁ r st = k₂ r st) :
    Game.advantage
      ((ProbOracleComp.runWith (dhpsiROOracle F d) program []).bind fun p => k₁ p.1 p.2)
      ((ProbOracleComp.runWith (dhpsiROOracle F d) program []).bind fun p => k₂ p.1 p.2) ≤
      ((q + 1).choose 2 : ℝ≥0) / F.order d := by
  let μ := ProbOracleComp.runWith (dhpsiROOracle F d) program []
  have hub : μ.toOuterMeasure {p | HasOutputCollision p.2 ∨ dhpsiHasZeroOutput F d p.2} ≤
      ((q + 1).choose 2 : ℝ≥0∞) / F.order d :=
    calc μ.toOuterMeasure ({p | HasOutputCollision p.2} ∪ {p | dhpsiHasZeroOutput F d p.2})
        ≤ μ.toOuterMeasure {p | HasOutputCollision p.2} +
            μ.toOuterMeasure {p | dhpsiHasZeroOutput F d p.2} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (q.choose 2 : ℝ≥0∞) / F.order d + (q : ℝ≥0∞) / F.order d :=
          add_le_add (toOuterMeasure_hasOutputCollision_dhpsiROOracle_le F d hq)
            (toOuterMeasure_dhpsiHasZeroOutput_le F d hq)
      _ = ((q + 1).choose 2 : ℝ≥0∞) / F.order d := by
          simp only [div_eq_mul_inv, ← add_mul, ← Nat.cast_add]
          rw [Nat.choose_succ_succ' q 1, Nat.choose_one_right, add_comm]
  refine Game.closeTo_iff_advantage_le.mp <|
    (CloseTo.bind_of_eq_on μ _ _ {p | HasOutputCollision p.2 ∨ dhpsiHasZeroOutput F d p.2}
      fun ⟨r, st⟩ hm hgood => heq r st hm (fun hc => hgood (Or.inl hc))
        (fun hz => hgood (Or.inr hz))).mono (hub.trans_eq ?_)
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- Polynomial query bound for `dhpsiPrefixComp` given a PPT `choose` stage and polynomially
bounded group descriptions. -/
theorem dhpsiPrefixComp_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice)
    (hchoose : IsOraclePPTOn (encDHPSISetupInput F.encDesc) encDHPSIChoice
      fun p => choose p.1 p.2)
    (includeB : Bool) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
      ∀ n, ∀ d ∈ (setup n).support,
        (dhpsiPrefixComp F choose includeB n d).IsQueryBounded (q n) := by
  have hppt : IsOraclePPTOn (encDHPSISetupInput F.encDesc)
      (encProd encDHPSIChoice (encProd encDHPSIHashPairs encDHPSIHashPairs))
      (fun p => dhpsiPrefixComp F choose includeB p.1 p.2) := by
    unfold dhpsiPrefixComp
    refine hchoose.bind_with ((isOraclePPTOn_dhpsiQueryHashes
      (encIn := encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice)
      (by polytime) (by polytime)).bind_with ?_)
    cases includeB <;> simp only [↓reduceIte, Bool.false_eq_true]
    · ppt
    · exact (isOraclePPTOn_dhpsiQueryHashes (by polytime) (by polytime)).bind_with (by ppt)
  obtain ⟨c, k, hqb⟩ := hppt.query_bounds
  obtain ⟨c_d, k_d, hd_b⟩ := hdesc
  let q (n : ℕ) := c * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k
  refine ⟨q, by
      dsimp [q]
      fun_prop, fun n d hd => ?_⟩
  have hlin : (encDHPSISetupInput F.encDesc (n, d)).length ≤ 2 * n + 2 + c_d * (n + 1) ^ k_d := by
    have := hd_b n d hd
    dsimp [encDHPSISetupInput]
    enc_len
  exact (hqb (n, d)).1.mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlin 1) _))

/-! ### Cache invariant `dhpsiROInv` and exact collision-free finalization -/

/-- Invariant of the lazy `dhpsiROOracle` cache: keys are duplicate-free and every stored value
encodes a group element `t • F.generator d`. -/
@[expose] def dhpsiROInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) : Prop :=
  (s.map Prod.fst).Nodup ∧ ∀ p ∈ s, ∃ t : ZMod (F.order d), p.2 = F.encode d (t • F.generator d)

/-- The empty cache trivially satisfies `dhpsiROInv`. -/
theorem dhpsiROInv_nil (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    dhpsiROInv F d [] :=
  ⟨by simp, fun _ h => by cases h⟩

private theorem dhpsiROInv_step (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (q : Unit × List Bool) (s : List ((Unit × List Bool) × List Bool)) (hs : dhpsiROInv F d s) :
    ∀ r ∈ (dhpsiROOracle F d q s).support,
      dhpsiROInv F d r.2 ∧ (q, r.1) ∈ r.2 ∧ (∀ p ∈ s, p ∈ r.2) := by
  intro ⟨w, s'⟩ hmem
  cases hl : s.lookup q with
  | some v =>
    simp only [dhpsiROOracle, memoize, hl] at hmem
    supp_cases hmem
    exact ⟨hs, List.mem_of_lookup_eq_some hl, fun _ hp => hp⟩
  | none =>
    simp only [dhpsiROOracle, memoize, hl] at hmem
    supp_cases hmem with ⟨_, ⟨t, rfl⟩, rfl, rfl⟩
    have hqn : q ∉ s.map Prod.fst := fun hq => by
      rcases List.mem_map.mp hq with ⟨⟨k, v⟩, hkv, rfl⟩
      exact absurd (List.lookup_eq_none_iff.mp hl (k, v) hkv) (by simp)
    exact ⟨⟨by simp [hqn, hs.1], fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => ⟨t, h ▸ rfl⟩) (hs.2 p)⟩,
      List.mem_cons_self, fun _ hp => List.mem_cons_of_mem _ hp⟩

/-- Running any oracle program against `dhpsiROOracle` preserves `dhpsiROInv` and cache
membership. -/
theorem dhpsiROInv_runWith (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (p : FunctionOracleComp Unit α) {s s' : List ((Unit × List Bool) × List Bool)}
    {res : α} (hs : dhpsiROInv F d s)
    (hmem : (res, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) p s).support) :
    dhpsiROInv F d s' ∧ ∀ e ∈ s, e ∈ s' :=
  ProbOracleComp.runWith_invariant (dhpsiROOracle F d)
    (fun s' => dhpsiROInv F d s' ∧ ∀ e ∈ s, e ∈ s')
    (fun q st ⟨hinv, hsub⟩ w smid hw =>
      let ⟨hinv', _, hstep⟩ := dhpsiROInv_step F d q st hinv (w, smid) hw
      ⟨hinv', fun e he => hstep e (hsub e he)⟩)
    p s ⟨hs, fun _ he => he⟩ res s' hmem

/-- Support specification for `dhpsiQueryHashes` against `dhpsiROOracle`. -/
theorem dhpsiQueryHashes_support_spec (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (xs : List (List Bool)) {s s' : List ((Unit × List Bool) × List Bool)}
    {pairs : List (List Bool × List Bool)} (hs : dhpsiROInv F d s)
    (hmem : (pairs, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) xs) s).support) :
    dhpsiROInv F d s' ∧ (∀ e ∈ s, e ∈ s') ∧ pairs.map Prod.fst = dhpsiCanonWords xs ∧
      ∀ p ∈ pairs, (((), p.1), p.2) ∈ s' := by
  suffices h : ∀ (ls : List (List Bool)) {s s' pairs}, dhpsiROInv F d s →
      (pairs, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiHashListComp (dhpsiHashLen F d) ls) s).support →
      dhpsiROInv F d s' ∧ (∀ e ∈ s, e ∈ s') ∧ pairs.map Prod.fst = ls ∧
        ∀ p ∈ pairs, (((), p.1), p.2) ∈ s' from h (dhpsiCanonWords xs) hs hmem
  intro ls
  induction ls with
  | nil =>
    intro s s' pairs hs hmem
    simp only [dhpsiHashListComp, List.mapM_nil, runWith_norm] at hmem
    supp_cases hmem
    exact ⟨hs, fun _ he => he, rfl, fun _ h => by cases h⟩
  | cons x ls ih =>
    intro s s' pairs hs hmem
    simp only [dhpsiHashListComp, List.mapM_cons, Functor.map_map, runWith_norm] at hmem
    supp_cases hmem with ⟨_, ⟨⟨w, smid⟩, hw, rfl⟩, ⟨pairs', s''⟩, hrest, hpeq, hseq⟩
    obtain ⟨hsmid, hmem_x, hsub1⟩ := dhpsiROInv_step F d ((), x) s hs (w, smid) hw
    obtain ⟨t, ht⟩ := hsmid.2 (((), x), w) hmem_x
    dsimp only at ht
    have htake : List.take (dhpsiHashLen F d) w = w :=
      List.take_of_length_le (ht ▸ length_encode_le_dhpsiHashLen F d (t • F.generator d))
    obtain ⟨hs'inv, hsub2, hmap, hpairs'⟩ := ih hsmid (by simpa [dhpsiHashListComp] using hrest)
    subst hpeq
    subst hseq
    exact ⟨hs'inv, fun e he => hsub2 e (hsub1 e he), by simp [hmap], fun p hp =>
      (List.mem_cons.mp hp).elim (fun h => by
        subst h
        simpa [htake] using hsub2 _ hmem_x)
        (hpairs' p)⟩

/-- Recover the group-valued function represented by a `dhpsiROOracle` cache. -/
@[expose] noncomputable def dhpsiCacheFunc (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) (x : List Bool) : F.Carrier d :=
  (F.decode d ((s.lookup ((), x)).getD (F.encode d 0))).getD 0

/-- Encoding `dhpsiCacheFunc` on any cached query recovers the cached word. -/
theorem dhpsiCacheFunc_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {s : List ((Unit × List Bool) × List Bool)} (hs : dhpsiROInv F d s)
    {x w : List Bool} (hx : (((), x), w) ∈ s) :
    F.encode d (dhpsiCacheFunc F d s x) = w := by
  rw [dhpsiCacheFunc, (List.lookup_eq_some_iff_mem hs.1).mpr hx, Option.getD_some]
  obtain ⟨t, rfl⟩ := hs.2 (((), x), w) hx
  rw [F.decode_encode, Option.getD_some]

/-- Under `dhpsiROInv`, queried hash pairs equal the canonical map through `dhpsiCacheFunc`. -/
theorem dhpsiQueryHashes_pairs_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (xs : List (List Bool)) {s' : List ((Unit × List Bool) × List Bool)}
    {pairs : List (List Bool × List Bool)} (hs : dhpsiROInv F d s')
    (hfst : pairs.map Prod.fst = dhpsiCanonWords xs)
    (hmem : ∀ p ∈ pairs, (((), p.1), p.2) ∈ s') :
    pairs = (dhpsiCanonWords xs).map fun x => (x, F.encode d (dhpsiCacheFunc F d s' x)) := by
  rw [← hfst, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, Function.comp_apply]
  exact Prod.ext rfl (dhpsiCacheFunc_encode F d hs (hmem _ (List.getElem_mem hi))).symm

/-- Re-expressing `pairs.map get` as a list lookup on a duplicate-free cache. -/
theorem pairs_eq_map_lookup_of_nodup {α : Type}
    {s : List ((Unit × List Bool) × List Bool)} (hnod : (s.map Prod.fst).Nodup)
    {pairs : List (List Bool × α)} {xs : List (List Bool)} (hfst : pairs.map Prod.fst = xs)
    (get : List Bool × α → List Bool) (hget : ∀ p ∈ pairs, (((), p.1), get p) ∈ s) :
    pairs.map get = xs.map fun x => (s.lookup ((), x)).getD [] := by
  rw [← hfst, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < pairs.length := by simpa [← hfst] using hi
  simp only [List.getElem_map, Function.comp_apply]
  rw [(List.lookup_eq_some_iff_mem hnod).mpr (hget _ (List.getElem_mem hi')), Option.getD_some]

/-! ### Internal simulator/hybrid blinding helpers -/

section SimBlinding

variable (F : DecodablePrimeOrderGroupFamily)

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_encode_zero

/-- Total word blinding on internal random-oracle cache entries and DDH challenge group elements,
defined as `(dhpsiBlindWord F d e w).getD (F.encode d 0)`. -/
@[expose] def dhpsiSimBlindWord (d : F.Desc) (e : ℕ) (w : List Bool) : List Bool :=
  (dhpsiBlindWord F d e w).getD (F.encode d 0)

/-- `dhpsiSimBlindWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiSimBlindWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiSimBlindWord F (d c) (e c) (w c)) encIn encBits := by
  polytime [dhpsiSimBlindWord]

/-- On a canonical group encoding `F.encode d x`, `dhpsiSimBlindWord` computes
`F.encode d ((e : ZMod (F.order d)) • x)`. -/
@[simp] theorem dhpsiSimBlindWord_encode (d : F.Desc) (e : ℕ) (x : F.Carrier d) :
    dhpsiSimBlindWord F d e (F.encode d x) = F.encode d ((e : ZMod (F.order d)) • x) := by
  rw [dhpsiSimBlindWord, dhpsiBlindWord_encode]
  by_cases hx : x = 0 <;> by_cases he : (e : ZMod (F.order d)) = 0 <;> simp [hx, he]

/-- Repeated total simulator word blinding multiplies exponents. -/
@[simp] theorem dhpsiSimBlindWord_mul (d : F.Desc) (e₁ e₂ : ℕ) (w : List Bool) :
    dhpsiSimBlindWord F d e₁ (dhpsiSimBlindWord F d e₂ w) =
      dhpsiSimBlindWord F d (e₁ * e₂) w := by
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    simp only [dhpsiSimBlindWord_encode, smul_smul]
    push_cast
    rfl
  · simp [dhpsiSimBlindWord, dhpsiBlindWord, dhpsiIsValidElemWord, h]

/-- Total simulator word blinding depends on the exponent only modulo `F.order d`. -/
@[simp] theorem dhpsiSimBlindWord_mod (d : F.Desc) (e : ℕ) (w : List Bool) :
    dhpsiSimBlindWord F d (e % F.order d) w = dhpsiSimBlindWord F d e w := by
  simp [dhpsiSimBlindWord]

/-- Total canonicalized list blinding on internal random-oracle cache entries. -/
@[expose] def dhpsiSimBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    List (List Bool) :=
  dhpsiCanonWords (ws.map (dhpsiSimBlindWord F d e))

/-- `dhpsiSimBlindWords` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiSimBlindWords {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiSimBlindWords F (d c) (e c) (ws c))
      encIn (encList encBits) := by
  polytime [dhpsiSimBlindWords]

/-- Total simulator list blinding depends on the exponent only modulo `F.order d`. -/
@[simp] theorem dhpsiSimBlindWords_mod (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    dhpsiSimBlindWords F d (e % F.order d) ws = dhpsiSimBlindWords F d e ws := by
  unfold dhpsiSimBlindWords
  congr 1
  exact List.map_congr_left fun w _ => dhpsiSimBlindWord_mod F d e w

/-- Total double-blinding on internal random-oracle cache entries. -/
@[expose] def dhpsiSimDoubleBlindWords (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    List DHPSIDoubleBlindedWord :=
  (dhpsiCanonWords ws).map fun u => ⟨u, dhpsiSimBlindWord F d e u⟩

/-- `dhpsiSimDoubleBlindWords` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiSimDoubleBlindWords
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {e : γ → ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc) (he : ComputableInPolyTime e encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiSimDoubleBlindWords F (d c) (e c) (ws c))
      encIn (encList encDHPSIDoubleBlindedWord) := by
  polytime [dhpsiSimDoubleBlindWords]

/-- Total simulator double-blinding depends on the exponent only modulo `F.order d`. -/
@[simp] theorem dhpsiSimDoubleBlindWords_mod (d : F.Desc) (e : ℕ) (ws : List (List Bool)) :
    dhpsiSimDoubleBlindWords F d (e % F.order d) ws = dhpsiSimDoubleBlindWords F d e ws :=
  List.map_congr_left fun u _ => DHPSIDoubleBlindedWord.ext rfl (dhpsiSimBlindWord_mod F d e u)

private theorem all_blindCond_of_nonzero (d : F.Desc) (u : (ZMod (F.order d))ˣ)
    {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x) :
    (ws.all fun w => dhpsiIsValidElemWord F d w &&
      (F.smul (d, (u : ZMod (F.order d)).val, w) != F.encode d 0)) = true := by
  rw [List.all_eq_true]
  intro w hw
  obtain ⟨x, hx0, rfl⟩ := hws w hw
  have hbw : dhpsiBlindWord F d (u : ZMod (F.order d)).val (F.encode d x) =
      some (F.encode d (((u : ZMod (F.order d)).val : ZMod (F.order d)) • x)) := by
    rw [dhpsiBlindWord_encode]; simp [hx0]
  dsimp only [dhpsiBlindWord] at hbw
  split_ifs at hbw with hcond
  exact hcond

private theorem dhpsiBlindWords_eq_some_sim_of_nonzero (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x) :
    dhpsiBlindWords F d (u : ZMod (F.order d)).val ws =
      some (dhpsiSimBlindWords F d (u : ZMod (F.order d)).val ws) := by
  simp only [dhpsiBlindWords, all_blindCond_of_nonzero F d u hws, ↓reduceIte, dhpsiSimBlindWords,
    Option.some.injEq]
  refine congrArg dhpsiCanonWords (List.map_congr_left fun w hw => ?_)
  obtain ⟨x, _, rfl⟩ := hws w hw
  simp [F.smul_encode]

private theorem dhpsiDoubleBlindWords_eq_some_sim_of_nonzero (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x) :
    dhpsiDoubleBlindWords F d (u : ZMod (F.order d)).val ws =
      some (dhpsiSimDoubleBlindWords F d (u : ZMod (F.order d)).val ws) := by
  simp only [dhpsiDoubleBlindWords, all_blindCond_of_nonzero F d u hws, ↓reduceIte,
    dhpsiSimDoubleBlindWords, Option.some.injEq]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨x, _, rfl⟩ := hws w (mem_dhpsiCanonWords.mp hw)
  simp [F.smul_encode]

private theorem nonzero_encode_of_mem_simBlindWords (d : F.Desc) (u : (ZMod (F.order d))ˣ)
    {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x) :
    ∀ w ∈ dhpsiSimBlindWords F d (u : ZMod (F.order d)).val ws,
      ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x := fun w hw => by
  rcases List.mem_map.mp (mem_dhpsiCanonWords.mp hw) with ⟨w₀, hw₀, rfl⟩
  obtain ⟨x₀, hx₀, rfl⟩ := hws w₀ hw₀
  exact ⟨u • x₀, fun h0 => hx₀ (by simpa using congrArg (u⁻¹ • ·) h0),
    by simp [dhpsiSimBlindWord, dhpsiBlindWord_encode, hx₀, Units.smul_def]⟩

end SimBlinding

private theorem dhpsiCacheSet_blinding_spec (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (X : List (List Bool)) {s' : List ((Unit × List Bool) × List Bool)}
    {hX : List (List Bool × List Bool)} (u₁ u₂ : (ZMod (F.order d))ˣ)
    (hs : dhpsiROInv F d s') (hnz : ¬ dhpsiHasZeroOutput F d s')
    (hfst : hX.map Prod.fst = dhpsiCanonWords X)
    (hmem : ∀ p ∈ hX, (((), p.1), p.2) ∈ s') :
    (∀ x ∈ X, ∃ w, (((), x), w) ∈ s' ∧ dhpsiCacheFunc F d s' x ≠ 0) ∧
      hX = (dhpsiCanonWords X).map (fun x => (x, F.encode d (dhpsiCacheFunc F d s' x))) ∧
      dhpsiBlindWords F d (u₁ : ZMod (F.order d)).val (hX.map Prod.snd) =
        some (dhpsiSimBlindWords F d (u₁ : ZMod (F.order d)).val (hX.map Prod.snd)) ∧
      dhpsiBlindWords F d (u₁ : ZMod (F.order d)).val
        ((dhpsiCanonWords X).map fun x => F.encode d (dhpsiCacheFunc F d s' x)) =
        some (dhpsiSimBlindWords F d (u₁ : ZMod (F.order d)).val (hX.map Prod.snd)) ∧
      dhpsiDoubleBlindWords F d (u₂ : ZMod (F.order d)).val
        (dhpsiSimBlindWords F d (u₁ : ZMod (F.order d)).val (hX.map Prod.snd)) =
        some (dhpsiSimDoubleBlindWords F d (u₂ : ZMod (F.order d)).val
          (dhpsiSimBlindWords F d (u₁ : ZMod (F.order d)).val (hX.map Prod.snd))) := by
  have hX0 : ∀ x ∈ X, ∃ w, (((), x), w) ∈ s' ∧ dhpsiCacheFunc F d s' x ≠ 0 := fun x hx => by
    rcases List.mem_map.mp (hfst ▸ mem_dhpsiCanonWords.mpr hx) with ⟨p, hp, rfl⟩
    exact ⟨p.2, hmem p hp, fun h0 =>
      hnz ⟨_, hmem p hp, by rw [← dhpsiCacheFunc_encode F d hs (hmem p hp), h0]⟩⟩
  have hpair := dhpsiQueryHashes_pairs_eq F d X hs hfst hmem
  have hwX : ∀ w ∈ hX.map Prod.snd, ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x := by
    rw [hpair, List.map_map]
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
    exact ⟨dhpsiCacheFunc F d s' x, (hX0 x (mem_dhpsiCanonWords.mp hx)).choose_spec.2, rfl⟩
  have hbw := dhpsiBlindWords_eq_some_sim_of_nonzero F d u₁ hwX
  refine ⟨hX0, hpair, hbw, by simpa only [hpair, List.map_map, Function.comp_def] using hbw,
    dhpsiDoubleBlindWords_eq_some_sim_of_nonzero F d u₂
      (nonzero_encode_of_mem_simBlindWords F d u₁ hwX)⟩

private theorem dhpsiNoCollision_finalize_inter (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (A B : List (List Bool))
    {s' : List ((Unit × List Bool) × List Bool)} {hA hB : List (List Bool × List Bool)}
    {α β : (ZMod (F.order d))ˣ}
    (hs : dhpsiROInv F d s') (hnc : ¬ HasOutputCollision s')
    (hnz : ¬ dhpsiHasZeroOutput F d s')
    (hAfst : hA.map Prod.fst = dhpsiCanonWords A)
    (hAmem : ∀ p ∈ hA, (((), p.1), p.2) ∈ s')
    (hBfst : hB.map Prod.fst = dhpsiCanonWords B)
    (hBmem : ∀ p ∈ hB, (((), p.1), p.2) ∈ s') :
    let eα := (α : ZMod (F.order d)).val
    let eβ := (β : ZMod (F.order d)).val
    let msg₁ := (dhpsiBlindWords F d eα (hA.map Prod.snd)).getD []
    let resp : DHPSIServerResponseWord :=
      ((dhpsiDoubleBlindWords F d eβ msg₁).bind fun echoed =>
        (dhpsiBlindWords F d eβ (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)).getD
        ⟨[], []⟩
    let echoed₂ := (dhpsiClientRound3Word F d eα resp).getD []
    msg₁ = dhpsiSimBlindWords F d eα (hA.map Prod.snd) ∧
      resp = ⟨dhpsiSimDoubleBlindWords F d eβ (dhpsiSimBlindWords F d eα (hA.map Prod.snd)),
        dhpsiSimBlindWords F d eβ (hB.map Prod.snd)⟩ ∧
      echoed₂ = dhpsiSimDoubleBlindWords F d eα (dhpsiSimBlindWords F d eβ (hB.map Prod.snd)) ∧
      (dhpsiClientFinalizeWord F d eα hA resp).getD [] = dhpsiCanonInter A B ∧
      (dhpsiServerFinalizeWord F d eβ hB echoed₂ msg₁).getD [] = dhpsiCanonInter A B := by
  obtain ⟨hA0, hpairA, hm1, hm1', hdb1⟩ :=
    dhpsiCacheSet_blinding_spec F d A α β hs hnz hAfst hAmem
  obtain ⟨hB0, hpairB, hsb, hsb', hdb2⟩ :=
    dhpsiCacheSet_blinding_spec F d B β α hs hnz hBfst hBmem
  have hinj : ∀ x ∈ A, ∀ y ∈ B, dhpsiCacheFunc F d s' x = dhpsiCacheFunc F d s' y → x = y := by
    intro x hx y hy heq
    rcases hA0 x hx with ⟨wx, hwx, _⟩
    rcases hB0 y hy with ⟨wy, hwy, _⟩
    by_contra hxy
    exact hnc ⟨_, hwx, _, hwy, fun h => hxy (Prod.ext_iff.mp h).2,
      by rw [← dhpsiCacheFunc_encode F d hs hwx, ← dhpsiCacheFunc_encode F d hs hwy, heq]⟩
  have hnotbad : ¬ ((∃ x ∈ A, dhpsiCacheFunc F d s' x = 0) ∨
      (∃ y ∈ B, dhpsiCacheFunc F d s' y = 0)) := by
    rintro (⟨x, hx, h0⟩ | ⟨y, hy, h0⟩)
    · exact (hA0 x hx).choose_spec.2 h0
    · exact (hB0 y hy).choose_spec.2 h0
  have h1 := dhpsiClientFinalizeWord_eq_inter F d (dhpsiCacheFunc F d s') α β A B hinj
  have h2 := dhpsiServerFinalizeWord_eq_inter F d (dhpsiCacheFunc F d s') α β A B hinj
  rw [← hpairA] at h1
  rw [← hpairB] at h2
  simp only [hnotbad, ↓reduceIte, Option.bind_eq_bind, hm1', hsb', hdb1, dhpsiClientRound3Word,
    hdb2, Option.bind_some] at h1 h2
  dsimp only
  simp only [hm1, hsb, hdb1, dhpsiClientRound3Word, hdb2, Option.bind_some, Option.map_some,
    Option.getD_some, h1, h2, and_self]

/-- On any collision-free and zero-free execution of `dhpsiPrefixComp` with nonzero exponents,
real protocol messages coincide with total simulator blinding and both 2-message client
finalization and 3-message server finalization equal `dhpsiCanonInter A₀ B₀`. -/
theorem dhpsiPrefixComp_noCol_finalize (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (n : ℕ) (d : F.Desc)
    {ch : DHPSIChoice} {hA hB : List (List Bool × List Bool)}
    {st₂ : List ((Unit × List Bool) × List Bool)} {α β : ℕ}
    (hmem : ((ch, hA, hB), st₂) ∈
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F choose true n d) []).support)
    (hnc : ¬ HasOutputCollision st₂)
    (hnz : ¬ dhpsiHasZeroOutput F d st₂)
    (hα : α ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support)
    (hβ : β ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    let msg₁ := (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []
    let resp : DHPSIServerResponseWord :=
      ((dhpsiDoubleBlindWords F d β msg₁).bind fun echoed =>
        (dhpsiBlindWords F d β (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)).getD
        ⟨[], []⟩
    let echoed₂ := (dhpsiClientRound3Word F d α resp).getD []
    msg₁ = dhpsiSimBlindWords F d α (hA.map Prod.snd) ∧
      resp = ⟨dhpsiSimDoubleBlindWords F d β (dhpsiSimBlindWords F d α (hA.map Prod.snd)),
        dhpsiSimBlindWords F d β (hB.map Prod.snd)⟩ ∧
      echoed₂ = dhpsiSimDoubleBlindWords F d α (dhpsiSimBlindWords F d β (hB.map Prod.snd)) ∧
      (dhpsiClientFinalizeWord F d α hA resp).getD [] =
        dhpsiCanonInter ch.clientSet ch.serverSet ∧
      (dhpsiServerFinalizeWord F d β hB echoed₂ msg₁).getD [] =
        dhpsiCanonInter ch.clientSet ch.serverSet := by
  simp only [dhpsiPrefixComp, ↓reduceIte, runWith_norm] at hmem
  supp_cases hmem with ⟨⟨ch, st₀⟩, hm₀, ⟨hA', st₁⟩, hm₁, ⟨hB', st₂'⟩, hm₂, ⟨rfl, rfl, rfl⟩, rfl⟩
  have hinv₀ := (dhpsiROInv_runWith F d (choose n d) (dhpsiROInv_nil F d) hm₀).1
  obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
  obtain ⟨hinv₂, hsub₂, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
  have mkUnit : ∀ e ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
      ∃ u : (ZMod (F.order d))ˣ, (u : ZMod (F.order d)).val = e := fun e he => by
    obtain ⟨he1, helt⟩ := F.mem_support_sampleNonzeroExp n d he
    have hcop : e.Coprime (F.order d) := ((F.prime_order d).coprime_iff_not_dvd.mpr fun hdvd =>
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)).symm
    exact ⟨ZMod.unitOfCoprime e hcop, by simpa using ZMod.val_natCast_of_lt helt⟩
  obtain ⟨αu, hαeq⟩ := mkUnit α hα
  obtain ⟨βu, hβeq⟩ := mkUnit β hβ
  have H := @dhpsiNoCollision_finalize_inter F d ch.clientSet ch.serverSet st₂
    hA hB αu βu hinv₂ hnc hnz (by simpa using hAfst) (fun p hp => hsub₂ _ (hAmem p hp))
    (by simpa using hBfst) hBmem
  dsimp only at H ⊢
  rw [hαeq, hβeq] at H
  exact H

/-! ### Random-oracle query commutation and deduplication -/

private theorem lookup_cons_cons_comm {Query Digest : Type} [BEq Query] [LawfulBEq Query]
    {q q' : Query} (hne : q' ≠ q) (v w : Digest) (c : List (Query × Digest)) :
    ∀ k, ((q, v) :: (q', w) :: c).lookup k = ((q', w) :: (q, v) :: c).lookup k := fun k => by
  by_cases h1 : k = q
  · subst h1
    simp [List.lookup, beq_false_of_ne hne.symm]
  · by_cases h2 : k = q'
    · subst h2
      simp [List.lookup, beq_false_of_ne hne]
    · simp [List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

private theorem memoize_bind_comm_lookup {Query Digest γ : Type} [BEq Query] [LawfulBEq Query]
    (ν : Query → PMF Digest) (q₁ q₂ : Query) (c : List (Query × Digest))
    (k : List (Query × Digest) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((memoize ν q₁ c).bind fun r => (memoize ν q₂ r.2).bind fun s => k s.2) =
      ((memoize ν q₂ c).bind fun r => (memoize ν q₁ r.2).bind fun s => k s.2) := by
  by_cases h12 : q₁ = q₂
  · subst h12
    rfl
  · have h21 : q₂ ≠ q₁ := Ne.symm h12
    rcases h₁ : c.lookup q₁ with _ | v₁ <;> rcases h₂ : c.lookup q₂ with _ | v₂
    · simp only [memoize, h₁, h₂, List.lookup_cons_of_ne h21, List.lookup_cons_of_ne h12, pmf_norm]
      pmf_swap with w v
      exact hk _ _ (lookup_cons_cons_comm h12 w v c)
    · simp only [memoize, h₁, h₂, List.lookup_cons_of_ne h21, pmf_norm]
    · simp only [memoize, h₁, h₂, List.lookup_cons_of_ne h12, pmf_norm]
    · simp only [memoize, h₁, h₂, pmf_norm]

private theorem runWith_dhpsiROOracle_hashList_cons_snd (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (x : List Bool) (ls : List (List Bool))
    (c : List ((Unit × List Bool) × List Bool)) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) (x :: ls))
        c).map Prod.snd =
      (dhpsiROOracle F d ((), x) c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) ls)
          r.2).map Prod.snd := by
  simp_rw [← PMF.bind_pure_comp]
  simp only [dhpsiHashListComp, List.mapM_cons, runWith_norm, pmf_norm, Prod.map, id_def]

private theorem runWith_dhpsiROOracle_queryOne_comm_list (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (q : Unit × List Bool) (l : List (List Bool))
    (c : List ((Unit × List Bool) × List Bool)) {γ : Type}
    (k : List ((Unit × List Bool) × List Bool) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((dhpsiROOracle F d q c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) l)
          r.2).bind fun s => k s.2) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) l) c).bind
        fun s => (dhpsiROOracle F d q s.2).bind fun r => k r.2) := by
  induction l generalizing c with
  | nil => simp [dhpsiHashListComp, runWith_norm]
  | cons y ys ih =>
    simp only [dhpsiHashListComp, List.mapM_cons, runWith_norm, pmf_norm, Prod.map, id_def]
    have hswap := memoize_bind_comm_lookup (fun _ : Unit × List Bool =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun t => F.encode d (t • F.generator d))
      q ((), y) c (fun st => (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiHashListComp (dhpsiHashLen F d) ys) st).bind fun s => k s.2)
      (fun _ _ h =>
        RandomOracle.runWith_memoize_lookup_congr_gen _ _ (fun _ c => k c) (fun _ => hk) h)
    exact hswap.trans (congrArg (PMF.bind (dhpsiROOracle F d ((), y) c)) (funext fun r => ih r.2))

private theorem runWith_dhpsiROOracle_queryHashes_comm (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (xs ys : List (List Bool)) (c : List ((Unit × List Bool) × List Bool))
    {γ : Type} (k : List ((Unit × List Bool) × List Bool) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) xs) c).bind
        fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) ys) r.2).bind fun s => k s.2) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) ys) c).bind
        fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) xs) r.2).bind fun s => k s.2) := by
  suffices h : ∀ l₁ c,
      ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) l₁) c).bind
        fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiHashListComp (dhpsiHashLen F d) (dhpsiCanonWords ys)) r.2).bind fun s => k s.2) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiHashListComp (dhpsiHashLen F d) (dhpsiCanonWords ys)) c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) l₁)
          r.2).bind fun s => k s.2) from h (dhpsiCanonWords xs) c
  intro l₁
  induction l₁ with
  | nil =>
    intro c
    simp [dhpsiHashListComp, runWith_norm]
  | cons x l₁ ih =>
    intro c
    simp only [dhpsiHashListComp, List.mapM_cons, runWith_norm, pmf_norm, Prod.map, id_def]
    simp_rw [ih]
    exact runWith_dhpsiROOracle_queryOne_comm_list F d ((), x) (dhpsiCanonWords ys) c _
      (fun _ _ h =>
        RandomOracle.runWith_memoize_lookup_congr_gen _ _ (fun _ c => k c) (fun _ => hk) h)

/-- Two consecutive `dhpsiQueryHashes` calls on canonicalized sets commute before any continuation
depending on both hash lists and on the final RO cache up to `lookup`. -/
theorem runWith_dhpsiROOracle_queryHashes_comm_pairs (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (X Y : List (List Bool)) {st₀ : List ((Unit × List Bool) × List Bool)}
    (hinv₀ : dhpsiROInv F d st₀) {γ : Type}
    (k : List (List Bool) → List (List Bool) → List ((Unit × List Bool) × List Bool) → PMF γ)
    (hk : ∀ xs ys c₁ c₂, (∀ q, c₁.lookup q = c₂.lookup q) → k xs ys c₁ = k xs ys c₂) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords X)) st₀).bind fun (hX, st₁) =>
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords Y)) st₁).bind fun (hY, st₂) =>
        k (hX.map Prod.snd) (hY.map Prod.snd) st₂) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords Y)) st₀).bind fun (hY, st₁) =>
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords X)) st₁).bind fun (hX, st₂) =>
        k (hX.map Prod.snd) (hY.map Prod.snd) st₂) := by
  let kSt (st₂ : List ((Unit × List Bool) × List Bool)) :=
    k ((dhpsiCanonWords X).map fun x => (st₂.lookup ((), x)).getD [])
      ((dhpsiCanonWords Y).map fun y => (st₂.lookup ((), y)).getD []) st₂
  have hkSt : ∀ c₁ c₂, (∀ q, c₁.lookup q = c₂.lookup q) → kSt c₁ = kSt c₂ := fun c₁ c₂ hl => by
    have hX : (dhpsiCanonWords X).map (fun x => (c₁.lookup ((), x)).getD []) =
        (dhpsiCanonWords X).map (fun x => (c₂.lookup ((), x)).getD []) :=
      List.map_congr_left fun x _ => by rw [hl ((), x)]
    have hY : (dhpsiCanonWords Y).map (fun y => (c₁.lookup ((), y)).getD []) =
        (dhpsiCanonWords Y).map (fun y => (c₂.lookup ((), y)).getD []) :=
      List.map_congr_left fun y _ => by rw [hl ((), y)]
    dsimp only [kSt]
    rw [hX, hY]
    exact hk _ _ c₁ c₂ hl
  have hpair : ∀ (A B : List (List Bool)) hA st₁ hB st₂,
      (hA, st₁) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords A)) st₀).support →
      (hB, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords B)) st₁).support →
      hA.map Prod.snd = (dhpsiCanonWords A).map (fun x => (st₂.lookup ((), x)).getD []) ∧
        hB.map Prod.snd = (dhpsiCanonWords B).map (fun y => (st₂.lookup ((), y)).getD []) :=
    fun A B hA st₁ hB st₂ hm₁ hm₂ => by
      obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
      obtain ⟨hinv₂, hsub, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
      rw [dhpsiCanonWords_idem] at hAfst hBfst
      exact ⟨pairs_eq_map_lookup_of_nodup hinv₂.1 hAfst Prod.snd fun p hp => hsub _ (hAmem p hp),
        pairs_eq_map_lookup_of_nodup hinv₂.1 hBfst Prod.snd hBmem⟩
  trans ((ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords X)) st₀).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords Y)) r.2).bind fun s => kSt s.2)
  · exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hX, st₁⟩ hm₁ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hY, st₂⟩ hm₂ => by
        obtain ⟨h1, h2⟩ := hpair X Y hX st₁ hY st₂ hm₁ hm₂
        dsimp only [kSt]
        rw [h1, h2]
  · rw [runWith_dhpsiROOracle_queryHashes_comm F d _ _ st₀ kSt hkSt]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hY, st₁⟩ hm₁ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hX, st₂⟩ hm₂ => by
        obtain ⟨h1, h2⟩ := hpair Y X hY st₁ hX st₂ hm₁ hm₂
        dsimp only [kSt]
        rw [h1, h2]

/-- Querying `dhpsiCanonWords xs` produces the same cache-state marginal as querying only the
elements not already cached in `keep`. -/
theorem runWith_dhpsiROOracle_queryHashes_filter_of_pairs (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (keep xs : List (List Bool)) {hPairs : List (List Bool × List Bool)}
    {st : List ((Unit × List Bool) × List Bool)}
    (hnod : (st.map Prod.fst).Nodup) (hfst : hPairs.map Prod.fst = keep)
    (hmem : ∀ p ∈ hPairs, (((), p.1), p.2) ∈ st) :
    (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords xs)) st).map Prod.snd =
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonDiff (dhpsiCanonWords xs) keep))
        st).map Prod.snd := by
  have hc : ∀ x ∈ keep, (st.lookup ((), x)).isSome := fun x hx => by
    rcases List.mem_map.mp (hfst ▸ hx) with ⟨p, hp, rfl⟩
    rw [(List.lookup_eq_some_iff_mem hnod).mpr (hmem p hp)]
    rfl
  unfold dhpsiQueryHashes
  rw [dhpsiCanonWords_idem, show dhpsiCanonWords (dhpsiCanonDiff (dhpsiCanonWords xs) keep) =
      dhpsiCanonDiff (dhpsiCanonWords xs) keep from dhpsiCanonWords_idem _,
    dhpsiCanonDiff_eq_filter]
  suffices h : ∀ ls c, (∀ x ∈ keep, (c.lookup ((), x)).isSome) →
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d) ls) c).map
          Prod.snd =
        (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiHashListComp (dhpsiHashLen F d)
          (ls.filter fun x => !decide (x ∈ keep))) c).map Prod.snd from h (dhpsiCanonWords xs) st hc
  intro ls
  induction ls with
  | nil =>
    intro c _
    simp [dhpsiHashListComp, runWith_norm]
  | cons x ls ih =>
    intro c hc
    by_cases hx : x ∈ keep
    · rcases Option.isSome_iff_exists.mp (hc x hx) with ⟨v, hv⟩
      simp only [List.filter_cons, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runWith_dhpsiROOracle_hashList_cons_snd,
        show dhpsiROOracle F d ((), x) c = PMF.pure (v, c) by simp [dhpsiROOracle, memoize, hv],
        PMF.pure_bind]
      exact ih c hc
    · simp only [List.filter_cons, hx, decide_false, Bool.not_false, ↓reduceIte]
      rw [runWith_dhpsiROOracle_hashList_cons_snd, runWith_dhpsiROOracle_hashList_cons_snd]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨w, st'⟩ hm => ih st' fun z hz => ?_
      rcases hlu : c.lookup ((), x) with _ | v <;> simp only [dhpsiROOracle, memoize, hlu] at hm
      · supp_cases hm with ⟨_, _, rfl, rfl⟩
        by_cases hzx : ((), z) = ((), x)
        · simp [hzx, List.lookup]
        · simpa [List.lookup, beq_false_of_ne hzx] using hc z hz
      · supp_cases hm
        exact hc z hz

/-! ### Canonical partitions, double-blind replay, random sampling, and simulators -/

/-- Blinding `B₀` splits into blinding `A₀ ∩ B₀` and blinding `B₀ \ A₀`. -/
theorem dhpsiBlindWords_eq_inter_diff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (H : List Bool → List Bool) (A B : List (List Bool)) :
    dhpsiSimBlindWords F d e ((dhpsiCanonWords B).map H) =
      dhpsiCanonWords
        (dhpsiSimBlindWords F d e
            (((dhpsiCanonWords A).filter fun x => decide (x ∈ dhpsiCanonInter A B)).map H) ++
          (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).map fun y =>
            dhpsiSimBlindWord F d e (H y)) := by
  unfold dhpsiSimBlindWords
  refine dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun w => ?_)
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, mem_dhpsiCanonWords,
    List.mem_filter, decide_eq_true_eq, mem_dhpsiCanonInter, mem_dhpsiCanonDiff]
  constructor
  · rintro ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
    by_cases hyA : y ∈ A
    · exact Or.inl ⟨H y, ⟨y, ⟨hyA, hyA, hyB⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hyB, hyA⟩, rfl⟩
  · rintro (⟨_, ⟨y, ⟨_, -, hyB⟩, rfl⟩, rfl⟩ | ⟨y, ⟨hyB, _⟩, rfl⟩) <;>
      exact ⟨H y, ⟨y, hyB, rfl⟩, rfl⟩

/-- Replays double-blinded pairs by looking up each input word in a precomputed pair table. -/
@[expose] def dhpsiReplayDoubleBlind (pairs : List DHPSIDoubleBlindedWord)
    (xs : List (List Bool)) : List DHPSIDoubleBlindedWord :=
  xs.map fun u => (pairs.find? fun p => p.inputWord == u).getD ⟨u, []⟩

/-- `dhpsiReplayDoubleBlind` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dhpsiReplayDoubleBlind {γ : Type}
    {encIn : γ ↪ List Bool} {pairs : γ → List DHPSIDoubleBlindedWord}
    {xs : γ → List (List Bool)}
    (hp : ComputableInPolyTime pairs encIn encDHPSIDoubleBlindedWords)
    (hx : ComputableInPolyTime xs encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiReplayDoubleBlind (pairs c) (xs c))
      encIn encDHPSIDoubleBlindedWords := by
  polytime [dhpsiReplayDoubleBlind]

/-- Replaying double-blinded words from keep entries recovers `dhpsiSimDoubleBlindWords`. -/
theorem dhpsiReplayDoubleBlind_keepEntries_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (e₁ e₂ : ℕ) (hPairs : List (List Bool × List Bool)) :
    let entries := hPairs.map fun p =>
      (p.1, p.2, dhpsiSimBlindWord F d e₂ p.2, dhpsiSimBlindWord F d (e₁ * e₂) p.2)
    let peerMsg := dhpsiSimBlindWords F d e₁ (hPairs.map Prod.snd)
    dhpsiReplayDoubleBlind (entries.map fun (_, h, _, db) =>
        (⟨dhpsiSimBlindWord F d e₁ h, db⟩ : DHPSIDoubleBlindedWord))
        (dhpsiCanonWords peerMsg) =
      dhpsiSimDoubleBlindWords F d e₂ peerMsg := by
  unfold dhpsiReplayDoubleBlind dhpsiSimDoubleBlindWords
  refine List.map_congr_left fun u hu => ?_
  simp only [dhpsiSimBlindWords, dhpsiCanonWords_idem, mem_dhpsiCanonWords, List.mem_map] at hu
  rcases hu with ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
  let pairs := (hPairs.map fun p =>
    (p.1, p.2, dhpsiSimBlindWord F d e₂ p.2, dhpsiSimBlindWord F d (e₁ * e₂) p.2)).map
      fun (_, h, _, db) => (⟨dhpsiSimBlindWord F d e₁ h, db⟩ : DHPSIDoubleBlindedWord)
  have hne : (pairs.find? fun q => q.inputWord == dhpsiSimBlindWord F d e₁ p₀.2).isSome :=
    List.find?_isSome.mpr ⟨⟨dhpsiSimBlindWord F d e₁ p₀.2, dhpsiSimBlindWord F d (e₁ * e₂) p₀.2⟩,
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p₀, hp₀, rfl⟩, rfl⟩, beq_self_eq_true _⟩
  rcases Option.isSome_iff_exists.mp hne with ⟨q, hq⟩
  rw [hq, Option.getD_some]
  have hqin : q.inputWord = dhpsiSimBlindWord F d e₁ p₀.2 :=
    beq_iff_eq.mp (List.find?_some (p := fun q : DHPSIDoubleBlindedWord =>
      q.inputWord == dhpsiSimBlindWord F d e₁ p₀.2) hq)
  rcases List.mem_map.mp (List.mem_of_find?_eq_some hq) with ⟨_, hmem, rfl⟩
  rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
  exact DHPSIDoubleBlindedWord.ext hqin (by
    dsimp only at hqin ⊢
    rw [← hqin, dhpsiSimBlindWord_mul, Nat.mul_comm e₂ e₁])

/-- Samples `count` nearly uniform encoded group elements using `F.sampleExp`. -/
@[expose] noncomputable def dhpsiSampleRandElems (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (count : ℕ) : ProbComp (List (List Bool)) :=
  OracleComp.replicate count
    ((fun t => dhpsiSimBlindWord F d t (F.encode d (F.generator d))) <$> F.sampleExp n d)

private theorem isPPTOn_dhpsiSampleRandElems (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {count : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcnt : ComputableInPolyTime count encIn encUnary) :
    IsPPTOn encIn (encList encBits)
      (fun c => dhpsiSampleRandElems F (n c) (d c) (count c)) := by
  unfold dhpsiSampleRandElems
  exact IsPPTOn.replicate ((F.isPPTOn_sampleExp hn hd).map_with (by polytime)) hcnt

/-- Replacing `dhpsiSampleRandElems` with exact i.i.d. uniform encoded group elements incurs
statistical distance at most `count / 2 ^ n`. -/
theorem advantage_bind_dhpsiSampleRandElems_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (count : ℕ) (k : List (List Bool) → Game) :
    Game.advantage ((ProbComp.eval (dhpsiSampleRandElems F n d count)).bind k)
      ((PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
          fun t : ZMod (F.order d) => F.encode d (t • F.generator d)) count).bind
        fun f => k (List.ofFn f)) ≤ (count : ℝ≥0) / 2 ^ n := by
  have h1 : ProbComp.eval (dhpsiSampleRandElems F n d count) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) count).map fun f =>
        List.ofFn fun i => F.encode d ((f i : ZMod (F.order d)) • F.generator d) := by
    unfold dhpsiSampleRandElems
    rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.map_comp]
    simp only [Function.comp_def, dhpsiSimBlindWord_encode]
  rw [h1, PMF.iid_map, PMF.bind_map, PMF.bind_map]
  exact F.advantage_bind_iid_sampleExp_le n d count fun f =>
    k (List.ofFn fun i => F.encode d (f i • F.generator d))

section Simulators

variable (F : DecodablePrimeOrderGroupFamily)

private abbrev encDHPSIPeerSimOut :
    (List (List Bool) × ℕ × ℕ × List DHPSIDoubleBlindedWord × List (List Bool)) ↪ List Bool :=
  encProd (encList encBits) (encProd encNat (encProd encNat
    (encProd encDHPSIDoubleBlindedWords (encList encBits))))

/-- Shared corrupted-party simulator core for 2-message client and 3-message server views. -/
@[expose] noncomputable def dhpsiPeerSimCore (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit
      (List (List Bool) × ℕ × ℕ × List DHPSIDoubleBlindedWord × List (List Bool)) := do
  let e₁ ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let e₂ ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let S₀ := dhpsiCanonWords x.clientSet
  let inter₀ := dhpsiCanonInter S₀ (dhpsiCanonWords x.intersection)
  let hS ← dhpsiQueryHashes (dhpsiHashLen F x.groupParameters) S₀
  let selfMsg := dhpsiSimBlindWords F x.groupParameters e₁ (hS.map Prod.snd)
  let echoed := dhpsiSimDoubleBlindWords F x.groupParameters e₂ selfMsg
  let interHashes := (hS.filter fun p => decide (p.1 ∈ inter₀)).map Prod.snd
  let randElems ← ProbOracleComp.sample
    (dhpsiSampleRandElems F x.secParam x.groupParameters (x.peerCard - inter₀.length))
  let peerMsg := dhpsiCanonWords
    (dhpsiSimBlindWords F x.groupParameters e₂ interHashes ++ randElems)
  return (S₀, e₁, e₂, echoed, peerMsg)

private theorem isOraclePPTOn_dhpsiPeerSimCore :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIPeerSimOut (dhpsiPeerSimCore F) := by
  unfold dhpsiPeerSimCore
  refine IsOraclePPTOn.bind_with ((F.isPPTOn_sampleNonzeroExp (by polytime)
    (by polytime)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with ((F.isPPTOn_sampleNonzeroExp (by polytime)
    (by polytime)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_dhpsiQueryHashes (by polytime) (by polytime)) ?_
  refine IsOraclePPTOn.bind_with
    ((isPPTOn_dhpsiSampleRandElems F (by polytime) (by polytime) (by polytime)).isOraclePPTOn
      (Operation := Unit)) ?_
  ppt

/-- Corrupted-client simulator for 2-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiClient2Sim (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit DHPSIClientView2 :=
  (fun (A₀, α, _, echoed, serverBlinded) => ⟨A₀, α, ⟨echoed, serverBlinded⟩⟩) <$>
    dhpsiPeerSimCore F x

/-- `dhpsiClient2Sim` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_dhpsiClient2Sim :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView2 (dhpsiClient2Sim F) :=
  (isOraclePPTOn_dhpsiPeerSimCore F).map (by polytime)

/-- Corrupted-client simulator for 3-message `DH-PSI`, derived deterministically from
`dhpsiClient2Sim`. -/
@[expose] noncomputable def dhpsiClient3Sim (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit DHPSIClientView3 := do
  let view₂ ← dhpsiClient2Sim F x
  return ⟨view₂.clientSet, view₂.keyExp, view₂.response,
    (dhpsiClientRound3Word F x.groupParameters view₂.keyExp view₂.response).getD []⟩

/-- `dhpsiClient3Sim` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_dhpsiClient3Sim :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView3 (dhpsiClient3Sim F) :=
  (isOraclePPTOn_dhpsiClient2Sim F).bind_with (by ppt)

/-- Corrupted-server simulator for 2-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiServer2Sim (x : DHPSIServerSimInput2 F.Desc) :
    FunctionOracleComp Unit DHPSIServerView2 := do
  let β ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let randElems ← ProbOracleComp.sample
    (dhpsiSampleRandElems F x.secParam x.groupParameters x.peerCard)
  return ⟨dhpsiCanonWords x.serverSet, β, dhpsiCanonWords randElems⟩

/-- `dhpsiServer2Sim` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_dhpsiServer2Sim :
    IsOraclePPTOn (encDHPSIServerSimInput2 F.encDesc) encDHPSIServerView2 (dhpsiServer2Sim F) := by
  unfold dhpsiServer2Sim
  refine IsOraclePPTOn.bind_with ((F.isPPTOn_sampleNonzeroExp (by polytime)
    (by polytime)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with
    ((isPPTOn_dhpsiSampleRandElems F (by polytime) (by polytime) (by polytime)).isOraclePPTOn
      (Operation := Unit)) ?_
  ppt

/-- Corrupted-server simulator for 3-message `DH-PSI`, reusing `dhpsiPeerSimCore`. -/
@[expose] noncomputable def dhpsiServer3Sim (x : DHPSIServerSimInput3 F.Desc) :
    FunctionOracleComp Unit DHPSIServerView3 :=
  (fun (B₀, β, _, echoed₂, msg₁) => ⟨B₀, β, msg₁, echoed₂⟩) <$>
    dhpsiPeerSimCore F ⟨x.secParam, x.groupParameters, x.serverSet, x.intersection, x.peerCard⟩

/-- `dhpsiServer3Sim` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_dhpsiServer3Sim :
    IsOraclePPTOn (encDHPSIServerSimInput3 F.encDesc) encDHPSIServerView3 (dhpsiServer3Sim F) :=
  ((isOraclePPTOn_dhpsiPeerSimCore F).preprocess (by polytime)).map (by polytime)

end Simulators

end Cslib.Crypto.Protocols.DHPSI
