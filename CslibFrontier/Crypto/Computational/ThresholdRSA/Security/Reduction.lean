/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Security.ShareSim
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Static-corruption threshold RSA EUF-CMA game, PPT reduction, and hybrid proof

Defines `staticUnverifiedThreshRSAEufCmaGame`, `StaticUnverifiedThreshRSAEUFCMA`, the uniform
strict-PPT reduction `staticUnverifiedThreshRSAToUnitRSA` to `rsaUnitInversionGame`, and the
pointwise bound `succProbability_staticUnverifiedThreshRSAEufCmaGame_le`.

## References

* [V. Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, §4.1–4.2][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA
open Cslib.Crypto.Protocols.Threshold
open scoped BigOperators ENNReal NNReal

/-! ### 1. Static-corruption ROM threshold EUF-CMA game -/

/-- Two-stage adversary against static-corruption threshold RSA in the random-oracle model:
stage 1 selects a corrupted subset `corrupt n pk` of `< threshold` parties, and stage 2 runs
against channel `true` (random oracle) and channel `false` (partial signing oracle) to output a
forged `(message, signature)` pair. -/
structure ThresholdForger where
  /-- Stage 1: statically choose corrupted party indices given `(n, pk)`. -/
  corrupt : ℕ → ThresholdRSAPublicKey → ProbComp ThresholdCoalition
  /-- Stage 2: adaptive signing (`false`) and hashing (`true`) oracle-machine forger. -/
  forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)

/-- Uniform PPT / oracle-PPT efficiency requirement on `ThresholdForger`. -/
@[expose] def ThresholdForger.IsPPT (A : ThresholdForger) : Prop :=
  IsPPTOn (encProd encUnary encThresholdRSAPublicKey) encThresholdCoalition
    (fun p => A.corrupt p.1 p.2) ∧
  IsOraclePPT (encProd encBits encThresholdRSASig) A.forge

private def signReqDecoder : Decoder (encProd encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

/-- Lazy random-oracle lookup on `(ZMod N)ˣ` cached in `cache`. -/
@[expose] noncomputable def realHashLookup {N : ℕ} [NeZero N] (msg : List Bool)
    (cache : List (List Bool × (ZMod N)ˣ)) :
    PMF ((ZMod N)ˣ × List (List Bool × (ZMod N)ˣ)) :=
  match cache.find? fun e => e.1 == msg with
  | some e => PMF.pure (e.2, cache)
  | none => do
    let d ← PMF.uniformOfFintype (ZMod N)ˣ
    return (d, (msg, d) :: cache)

/-- On an empty cache, `realHashLookup` samples a fresh uniform unit and caches `(msg, d)`. -/
@[simp]
theorem realHashLookup_nil {N : ℕ} [NeZero N] (msg : List Bool) :
    realHashLookup (N := N) msg [] =
      (PMF.uniformOfFintype (ZMod N)ˣ).bind fun d => PMF.pure (d, [(msg, d)]) := by
  simp [realHashLookup, pmf_norm]

/-- Real static-corruption ROM (`true`) and partial-signing (`false`) oracle handler for
`staticUnverifiedThreshRSAEufCmaGame`. -/
@[expose] noncomputable def realThresholdOracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool))) :=
  match req.1 with
  | true => do
    let (d, cache') ← realHashLookup req.2 st.1
    return (encNat (d : ZMod pk.rsa.N).val, (cache', st.2))
  | false =>
    let (i, msg) := (Decoder.pair Decoder.unary Decoder.bits).decode req.2
    if i < pk.parties then do
      let (d, cache') ← realHashLookup msg st.1
      let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
      let psig := thresholdPartialSignWord pk sk (d : ZMod pk.rsa.N).val
      let signed' := if rawC.contains i then st.2 else msg :: st.2
      return (encThresholdPartialSig psig, (cache', signed'))
    else
      PMF.pure ([], st)

/-- On channel `true`, `realThresholdOracle` performs a random-oracle lookup without changing the
signed-message log. -/
@[simp]
theorem realThresholdOracle_true (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (msg : List Bool)
    (st : List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool)) :
    realThresholdOracle pk rawC f m (true, msg) st =
      (realHashLookup msg st.1).bind fun r =>
        PMF.pure (encNat (r.1 : ZMod pk.rsa.N).val, (r.2, st.2)) := by
  simp [realThresholdOracle, pmf_norm]

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA game for the core
Shoup `2Δ`-scaled threshold RSA scheme (a step toward `[Shoup2000Threshold]`, Theorem 1; `#5293`):
draws `desc ← gen n`, runs `rawC ← A.corrupt n pk` (`rawC` valid with `< threshold` parties, no
auxiliary state passed to `A.forge`), deals Shamir shares modulo `safePrimeM desc`, runs `A.forge`
with adaptive `(ZMod N)ˣ`-valued ROM (`true`) and unverified partial-signing (`false`, omitting
verification keys `VK_i` and Chaum–Pedersen NIZK proofs) oracles, and accepts iff
`thresholdVerifyWord pk digest σ = true` on a message `msg` never submitted to any uncorrupted
server (`!signed.contains msg`). -/
@[expose] noncomputable def staticUnverifiedThreshRSAEufCmaGame (gen : RSAGen)
    (parties threshold : ℕ) (A : ThresholdForger) (n : ℕ) : Game := do
  let desc ← gen n
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let rawC ← ProbComp.eval (A.corrupt n pk)
  if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
      rawC.indices.length < threshold) then
    return false
  else
    let m := safePrimeM desc
    if hm0 : m = 0 then
      return false
    else
      have : NeZero m := ⟨hm0⟩
      let coeffs ← PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)
      let f := shamirPoly desc.d coeffs
      let corruptedShares : List ThresholdKeyShare :=
        rawC.indices.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩
      let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (pk, corruptedShares)
      let (out, (cache, signed)) ← ProbOracleComp.runWith
        (fun req st => realThresholdOracle pk rawC.indices f m req st)
        (A.forge n input) ([], [])
      let (digest, _) ← realHashLookup out.1 cache
      return thresholdVerifyWord pk (digest : ZMod desc.modulus).val out.2 &&
        !signed.contains out.1

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security predicate for
the core Shoup `2Δ`-scaled threshold RSA scheme (a step toward `[Shoup2000Threshold]`, Theorem 1;
omitted verification keys, NIZK proofs, threshold-quota freshness, stateful `corrupt → forge`, and
`n`-dependent `(parties, threshold)` remain open under `#5293`). -/
@[expose] def StaticUnverifiedThreshRSAEUFCMA (gen : RSAGen) (parties threshold : ℕ) : Prop :=
  ∀ A : ThresholdForger, A.IsPPT →
    Negligible fun n =>
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n)

/-- Explicit upper bound on the encoded `(pk, corruptedShares)` input length for `ThresholdForger`
in terms of `parties`, `threshold`, and `keyBound`. -/
@[expose] def threshForgeInputBound (parties threshold keyBound : ℕ) : ℕ :=
  2 * (2 * keyBound + 2 * parties + threshold + 6) +
    threshold * (4 * parties + 2 * keyBound + 8) + 8

/-! ### 2. Layer-A lazy-lookup, two-channel oracle, and state-transport combinators -/

private theorem bind_apply_le_mul_add_on_support {α β : Type*} (μ : PMF α)
    {f g : α → PMF β} (b : β) {c d : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, f a b ≤ c * g a b + d) :
    μ.bind f b ≤ c * μ.bind g b + d := by
  simp only [PMF.bind_apply, ← Probability.PMF.tsum_mul_affine]
  exact Probability.PMF.tsum_mul_mono_support μ h

-- Generic bounded lazy-table RO lookup.
private noncomputable def lazyLookup {Entry Val : Type}
    (key : Entry → List Bool) (val : Entry → Val) (mkEntry : List Bool → Val → Entry)
    (fallback : Val) (capped : ℕ → Bool) (sampleNew : ℕ → PMF Val)
    (msg : List Bool) (tbl : List Entry) : PMF (Val × List Entry) :=
  match tbl.find? fun e => key e == msg with
  | some e => PMF.pure (val e, tbl)
  | none =>
    if capped tbl.length then PMF.pure (fallback, tbl)
    else (sampleNew tbl.length).bind fun v => PMF.pure (v, mkEntry msg v :: tbl)

private theorem lazyLookup_map {E₁ E₂ V₁ V₂ : Type}
    {key₁ : E₁ → List Bool} {val₁ : E₁ → V₁} {mk₁ : List Bool → V₁ → E₁} {fb₁ : V₁}
    {cap₁ : ℕ → Bool} {s₁ : ℕ → PMF V₁}
    {key₂ : E₂ → List Bool} {val₂ : E₂ → V₂} {mk₂ : List Bool → V₂ → E₂} {fb₂ : V₂}
    {cap₂ : ℕ → Bool} {s₂ : ℕ → PMF V₂}
    (mapE : E₁ → E₂) (mapV : V₁ → V₂) (msg : List Bool) (tbl : List E₁)
    (hkey : ∀ e, key₂ (mapE e) = key₁ e) (hval : ∀ e, val₂ (mapE e) = mapV (val₁ e))
    (hmk : ∀ m v, mapE (mk₁ m v) = mk₂ m (mapV v))
    (hcap₁ : cap₁ tbl.length = false) (hcap₂ : cap₂ tbl.length = false)
    (hsamp : (s₁ tbl.length).map mapV = s₂ tbl.length) :
    (lazyLookup key₁ val₁ mk₁ fb₁ cap₁ s₁ msg tbl).map (Prod.map mapV (List.map mapE)) =
      lazyLookup key₂ val₂ mk₂ fb₂ cap₂ s₂ msg (tbl.map mapE) := by
  unfold lazyLookup
  rw [List.find?_map, show ((fun e => key₂ e == msg) ∘ mapE) = (fun e => key₁ e == msg) from
    funext fun e => by simp [hkey]]
  cases tbl.find? fun e => key₁ e == msg with
  | some e => simp [hval]
  | none =>
    simp only [Option.map_none, List.length_map, hcap₁, hcap₂, Bool.false_eq_true, ↓reduceIte]
    rw [← hsamp]; simp only [pmf_norm, Prod.map_apply, List.map_cons, hmk]

-- Generic two-channel threshold oracle dispatcher.
private noncomputable def mkThresholdOracle {σ α : Type} (parties : ℕ)
    (lookup : List Bool → σ → PMF (α × σ)) (hashResp : α → List Bool)
    (signStep : ℕ → List Bool → α → σ → PMF (List Bool × σ))
    (req : Bool × List Bool) (st : σ) : PMF (List Bool × σ) :=
  match req.1 with
  | true => (lookup req.2 st).bind fun r => PMF.pure (hashResp r.1, r.2)
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < parties then (lookup msg st).bind fun r => signStep i msg r.1 r.2
    else PMF.pure ([], st)

private theorem mkThresholdOracle_support_inv {σ α : Type} (parties : ℕ)
    {lk : List Bool → σ → PMF (α × σ)} {hr : α → List Bool}
    {ss : ℕ → List Bool → α → σ → PMF (List Bool × σ)}
    {req : Bool × List Bool} {st : σ} {P' : σ → Prop} {Q : List Bool → α → σ → Prop}
    (hlk : ∀ msg a s', msg.length ≤ req.2.length → (a, s') ∈ (lk msg st).support → Q msg a s')
    (hhash : ∀ msg a s', Q msg a s' → P' s')
    (hsign : ∀ i msg a s' ans s'', i < parties → Q msg a s' →
      (ans, s'') ∈ (ss i msg a s').support → P' s'')
    (hnoop : P' st) {ans : List Bool} {st' : σ}
    (hsupp : (ans, st') ∈ (mkThresholdOracle parties lk hr ss req st).support) : P' st' := by
  unfold mkThresholdOracle at hsupp
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨⟨a, _⟩, ha, _, rfl⟩
    exact hhash req.2 a st' (hlk req.2 a st' le_rfl ha)
  | false =>
    simp only [hq1] at hsupp
    by_cases hi : (signReqDecoder.decode req.2).1 < parties
    · simp only [hi, ↓reduceIte, PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨⟨a, s'⟩, ha, hs⟩
      have hlen : (signReqDecoder.decode req.2).2.length ≤ req.2.length :=
        (Nat.le_add_left _ _).trans (length_undelimit_add_dropDelimited_le req.2)
      exact hsign _ _ a s' ans st' hi (hlk _ a s' hlen ha) hs
    · simp only [hi, ↓reduceIte] at hsupp; supp_cases hsupp; exact hnoop

/-- Budget-indexed state representation and post-state invariant for `ProbOracleComp.runWith`. -/
private theorem runWith_map_state_and_inv {Query α σ₁ σ₂ : Type} {spec : Query → Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q)) (h₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (rep : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (hweaken : ∀ r s, inv (r + 1) s → inv r s)
    (hstep : ∀ rem q s, inv (rem + 1) s →
      (h₁ q s).map (Prod.map id rep) = h₂ q (rep s) ∧
      ∀ ans s', (ans, s') ∈ (h₁ q s).support → inv rem s')
    {program : ProbOracleComp spec α} {rem : ℕ} (hq : program.IsQueryBounded rem)
    {s : σ₁} (hs : inv rem s) :
    (ProbOracleComp.runWith h₁ program s).map (Prod.map id rep) =
      ProbOracleComp.runWith h₂ program (rep s) ∧
    ∀ res s', (res, s') ∈ (ProbOracleComp.runWith h₁ program s).support → inv 0 s' := by
  have hcomm := hq.run_interpret_bind_comm_of_invariant h₁ (fun _ : Unit => h₂)
    (fun _ => PMF.pure ()) rep inv hweaken
    (fun rem q s' hinv => ⟨by
        have hst := congrArg (PMF.map fun p => ((), p.1, p.2)) (hstep rem q s' hinv).1
        simp only [pmf_norm, PMF.map] at hst ⊢; convert hst using 2; funext ⟨_, _⟩; rfl,
      (hstep rem q s' hinv).2⟩) hs
  refine ⟨?_, fun res s' hmem =>
    hcomm.2 res s' (by rwa [← ProbOracleComp.runWith_eq_run_interpret])⟩
  have h1 := congrArg (PMF.map fun t => (t.2.1, t.2.2)) hcomm.1
  simp only [pmf_norm, ← ProbOracleComp.runWith_eq_run_interpret] at h1
  rw [← h1.trans (PMF.map_id _)]; simp only [PMF.map]; congr 1

/-! ### 3. Strict PPT reduction `staticUnverifiedThreshRSAToUnitRSA` -/

private structure SimLookupVal where
  idx : ℕ
  rand : ℕ
  digest : ℕ

private enc_structure encSimLookupVal : SimLookupVal where
  idx : encUnary, rand : encNat, digest : encNat

private structure SimEntry where
  msg : List Bool
  val : SimLookupVal

private enc_structure encSimEntry : SimEntry where
  msg : encBits, val : encSimLookupVal

private abbrev encSimEntryList : List SimEntry ↪ List Bool := encList encSimEntry

private structure SimOracleState where
  aborted : Bool
  table : List SimEntry

private enc_structure encSimOracleState : SimOracleState where
  aborted : encBool, table : encSimEntryList

private abbrev encKeyShareList : List ThresholdKeyShare ↪ List Bool :=
  encList encThresholdKeyShare

private structure SimOracleCtx where
  pk : ThresholdRSAPublicKey
  challenge : ℕ
  secParam : ℕ
  qBound : ℕ
  rawC : List ℕ
  simShares : List ThresholdKeyShare
  jStar : ℕ

private enc_structure encSimOracleCtx : SimOracleCtx where
  pk : encThresholdRSAPublicKey, challenge : encNat, secParam : encUnary, qBound : encUnary,
  rawC : encUnaryList, simShares : encKeyShareList, jStar : encUnary

private abbrev validCoalition (parties threshold : ℕ) (C : List ℕ) : Bool :=
  C.Nodup && C.all (· < parties) && C.length < threshold

private theorem validCoalition_eq_true_iff (parties threshold : ℕ) (C : List ℕ) :
    validCoalition parties threshold C = true ↔
      C.Nodup ∧ (∀ c ∈ C, c < parties) ∧ C.length < threshold := by
  simp [validCoalition, Bool.and_eq_true, List.all_eq_true, and_assoc]

private abbrev threshPK (parties threshold : ℕ) (desc : RSADesc) : ThresholdRSAPublicKey :=
  ⟨desc.publicKey, parties, threshold⟩

private abbrev encodeForgeInput (pk : ThresholdRSAPublicKey)
    (shares : List ThresholdKeyShare) : List Bool :=
  encProd encThresholdRSAPublicKey (encList encThresholdKeyShare) (pk, shares)

private abbrev simCorruptedShares (rawC C' rawShares : List ℕ) : List ThresholdKeyShare :=
  rawC.map fun c => ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩

private abbrev simQueryBound (qC qD n : ℕ) (input : List Bool) : ℕ :=
  qC * (n + input.length + 2) ^ qD + 1

private noncomputable def simUnitSampler (k N : ℕ) : ProbComp ℕ :=
  ProbComp.sampleModNat (k + (encNat N).length) N

private noncomputable def simHashLookup (ctx : SimOracleCtx) (msg : List Bool)
    (table : List SimEntry) : ProbComp (SimLookupVal × List SimEntry) :=
  match table.find? fun entry => entry.msg == msg with
  | some entry => pure (entry.val, table)
  | none =>
    if ctx.qBound ≤ table.length then pure (⟨0, 1 % ctx.pk.rsa.N, 1 % ctx.pk.rsa.N⟩, table)
    else do
      let idx := table.length
      let r0 ← simUnitSampler ctx.secParam ctx.pk.rsa.N
      let r := unitOrOne ctx.pk.rsa.N r0
      let rPow := powMod ctx.pk.rsa.N r ctx.pk.rsa.e
      let val : SimLookupVal :=
        ⟨idx, r, if idx == ctx.jStar then rPow * ctx.challenge % ctx.pk.rsa.N else rPow⟩
      return (val, ⟨msg, val⟩ :: table)

private noncomputable def simThresholdHandler (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) : ProbComp (List Bool × SimOracleState) :=
  if !(1 < ctx.pk.rsa.N) || (!req.1 && st.aborted) then pure ([], st)
  else if req.1 then do
    let (lk, tbl') ← simHashLookup ctx req.2 st.table
    return (encNat lk.digest, ⟨st.aborted, tbl'⟩)
  else
    let (i, msg) := signReqDecoder.decode req.2
    if i < ctx.pk.parties then do
      let (lk, tbl') ← simHashLookup ctx msg st.table
      if ctx.rawC.contains i then
        return (encThresholdPartialSig (thresholdPartialSignWord ctx.pk
          ⟨i, findKeyShareVal ctx.simShares i⟩ lk.digest), ⟨false, tbl'⟩)
      else if lk.idx == ctx.jStar then return ([], ⟨true, tbl'⟩)
      else return (encThresholdPartialSig
        (thresholdSimPartialWord ctx.pk ctx.simShares lk.digest lk.rand i), ⟨false, tbl'⟩)
    else pure ([], st)

private noncomputable def simOracleRun
    (forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (ctx : SimOracleCtx) : ProbComp ((List Bool × ThresholdRSASig) × SimOracleState) :=
  let forgeInput := encodeForgeInput ctx.pk
    (ctx.rawC.map fun c => ⟨c, findKeyShareVal ctx.simShares c⟩)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (simThresholdHandler ctx))
    (forge ctx.secParam forgeInput)).run ⟨false, []⟩

private noncomputable def simRunAndExtract
    (forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (ctx : SimOracleCtx) : ProbComp ℕ := do
  let ((msgStar, sigStar), st) ← simOracleRun forge ctx
  if st.aborted then return 0
  else do
    let (lk, _) ← simHashLookup ctx msgStar st.table
    if thresholdVerifyWord ctx.pk lk.digest sigStar && lk.idx == ctx.jStar then
      return sigStar.value * BinaryGcd.modInv lk.rand ctx.pk.rsa.N % ctx.pk.rsa.N
    else return 0

private noncomputable def sampleSimCtx (parties threshold qC qD : ℕ)
    (x : RSAInput) (rawC : ThresholdCoalition) : ProbComp SimOracleCtx := do
  let pk : ThresholdRSAPublicKey := ⟨x.publicKey, parties, threshold⟩
  let C' := extendCorruptList parties (threshold - 1) rawC.indices
  let rawShares ← OracleComp.replicate (threshold - 1)
    (ProbComp.sampleModNat (x.secParam + (encNat (x.publicKey.N / 4)).length) (x.publicKey.N / 4))
  let simShares : List ThresholdKeyShare := (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
  let corruptedShares : List ThresholdKeyShare :=
    rawC.indices.map fun c => ⟨c, findKeyShareVal simShares c⟩
  let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  let qBound := qC * (x.secParam + forgeInput.length + 2) ^ qD + 1
  let jStar ← ProbComp.sampleDyadicIndex qBound
  return ⟨pk, x.challenge.val, x.secParam, qBound, rawC.indices, simShares, jStar⟩

/-- Strict PPT reduction `staticUnverifiedThreshRSAToUnitRSA` from a static-corruption
`ThresholdForger` `A` to an `RSAInverter` solving `rsaUnitInversionGame`: given `(n, rsaPk, y)`,
guesses a target random oracle query `j*`, programs `h_{j*} = r^e * y` and `h_j = r^e`, answers
partial-signing queries on `j ≠ j*` via `thresholdSimPartialWord`, and extracts
`σ* * r_{j*}⁻¹ mod N` from `A`'s forgery. -/
noncomputable def staticUnverifiedThreshRSAToUnitRSA (parties threshold qC qD : ℕ)
    (A : ThresholdForger) : RSAInverter :=
  fun n rsaPk y => do
    if rsaPk.N ≤ 1 then return ⟨0, y.pos⟩
    else
      let rawC ← A.corrupt n ⟨rsaPk, parties, threshold⟩
      if !validCoalition parties threshold rawC.indices then return ⟨0, y.pos⟩
      else
        let ctx ← sampleSimCtx parties threshold qC qD ⟨n, rsaPk, y⟩ rawC
        let ans ← simRunAndExtract A.forge ctx
        return ⟨ans % rsaPk.N, Nat.mod_lt _ y.pos⟩

private noncomputable def realUnitPMF (k N : ℕ) : PMF ℕ := ProbComp.eval (simUnitSampler k N)

private noncomputable def simHashLookupPMF (sampleUnit : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx) :
    List Bool → List SimEntry → PMF (SimLookupVal × List SimEntry) :=
  lazyLookup SimEntry.msg SimEntry.val SimEntry.mk ⟨0, 1 % ctx.pk.rsa.N, 1 % ctx.pk.rsa.N⟩
    (fun k => decide (ctx.qBound ≤ k))
    (fun k => (sampleUnit ctx.secParam ctx.pk.rsa.N).map fun r0 =>
      let r := unitOrOne ctx.pk.rsa.N r0; let rPow := powMod ctx.pk.rsa.N r ctx.pk.rsa.e
      ⟨k, r, if k == ctx.jStar then rPow * ctx.challenge % ctx.pk.rsa.N else rPow⟩)

private noncomputable def simThresholdHandlerPMF (sampleUnit : ℕ → ℕ → PMF ℕ)
    (ctx : SimOracleCtx) (req : Bool × List Bool) (st : SimOracleState) :
    PMF (List Bool × SimOracleState) :=
  if !(1 < ctx.pk.rsa.N) || (!req.1 && st.aborted) then PMF.pure ([], st)
  else mkThresholdOracle ctx.pk.parties
    (fun msg s => (simHashLookupPMF sampleUnit ctx msg s.table).map fun r =>
      (r.1, ⟨s.aborted, r.2⟩))
    (fun lk => encNat lk.digest)
    (fun i _ lk s' =>
      if ctx.rawC.contains i then
        PMF.pure (encThresholdPartialSig (thresholdPartialSignWord ctx.pk
          ⟨i, findKeyShareVal ctx.simShares i⟩ lk.digest), ⟨false, s'.table⟩)
      else if lk.idx == ctx.jStar then PMF.pure ([], ⟨true, s'.table⟩)
      else PMF.pure (encThresholdPartialSig
        (thresholdSimPartialWord ctx.pk ctx.simShares lk.digest lk.rand i), ⟨false, s'.table⟩))
    req st

private theorem simHashLookup_eval_eq (ctx : SimOracleCtx) (msg : List Bool)
    (table : List SimEntry) :
    ProbComp.eval (simHashLookup ctx msg table) = simHashLookupPMF realUnitPMF ctx msg table := by
  unfold simHashLookup simHashLookupPMF lazyLookup realUnitPMF
  cases table.find? fun entry => entry.msg == msg with
  | some _ => simp
  | none => by_cases hlen : ctx.qBound ≤ table.length <;> simp [hlen, pmf_norm, PMF.map]

private theorem simThresholdHandler_eval_eq (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) :
    ProbComp.eval (simThresholdHandler ctx req st) =
      simThresholdHandlerPMF realUnitPMF ctx req st := by
  unfold simThresholdHandler simThresholdHandlerPMF mkThresholdOracle
  by_cases hstop : (!(1 < ctx.pk.rsa.N) || (!req.1 && st.aborted)) = true
  · simp [hstop]
  · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
    cases req.1 with
    | true => simp [pmf_norm, simHashLookup_eval_eq, PMF.map]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi : (signReqDecoder.decode req.2).1 < ctx.pk.parties
      · simp only [hi, ↓reduceIte, pmf_norm, simHashLookup_eval_eq]
        exact PMF.bind_congr_on_support _ _ _ fun _ _ => by split_ifs <;> simp [pmf_norm]
      · simp [hi, pmf_norm]

private def SimValInv (ctx : SimOracleCtx) (v : SimLookupVal) : Prop :=
  v.idx < ctx.qBound ∧ v.rand < ctx.pk.rsa.N ∧ v.rand.Coprime ctx.pk.rsa.N ∧
    v.digest < ctx.pk.rsa.N ∧ v.digest =
      if v.idx == ctx.jStar then powMod ctx.pk.rsa.N v.rand ctx.pk.rsa.e * ctx.challenge %
        ctx.pk.rsa.N
      else powMod ctx.pk.rsa.N v.rand ctx.pk.rsa.e

-- Unified support characterization for `simHashLookupPMF realUnitPMF`.
private theorem simHashLookupPMF_real_support {ctx : SimOracleCtx} (hN : 1 < ctx.pk.rsa.N)
    {msg : List Bool} {tbl : List SimEntry} {v : SimLookupVal} {tbl' : List SimEntry}
    (hsupp : (v, tbl') ∈ (simHashLookupPMF realUnitPMF ctx msg tbl).support) :
    (tbl' = tbl ∧ ((∃ ent ∈ tbl, ent.val = v) ∨
        (ctx.qBound ≤ tbl.length ∧ v = ⟨0, 1 % ctx.pk.rsa.N, 1 % ctx.pk.rsa.N⟩))) ∨
      (tbl.length < ctx.qBound ∧ tbl' = ⟨msg, v⟩ :: tbl ∧ SimValInv ctx v) := by
  unfold simHashLookupPMF lazyLookup realUnitPMF simUnitSampler at hsupp
  split at hsupp
  · next ent h =>
    supp_cases hsupp; exact Or.inl ⟨rfl, Or.inl ⟨ent, List.mem_of_find?_eq_some h, rfl⟩⟩
  · by_cases hq : ctx.qBound ≤ tbl.length
    · simp only [hq, decide_true, ↓reduceIte] at hsupp; supp_cases hsupp
      exact Or.inl ⟨rfl, Or.inr ⟨hq, rfl⟩⟩
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, ⟨r0, hr0, rfl⟩, hv_eq, rfl⟩
      have hd_lt : (if tbl.length == ctx.jStar then
          powMod ctx.pk.rsa.N (unitOrOne ctx.pk.rsa.N r0) ctx.pk.rsa.e * ctx.challenge %
            ctx.pk.rsa.N
        else powMod ctx.pk.rsa.N (unitOrOne ctx.pk.rsa.N r0) ctx.pk.rsa.e) < ctx.pk.rsa.N := by
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · rw [powMod_of_ne_zero (by omega)]; exact Nat.mod_lt _ (by omega)
      have hr_lt : unitOrOne ctx.pk.rsa.N r0 < ctx.pk.rsa.N := by
        have hr0_lt := ProbComp.lt_of_mem_support_sampleModNat (by omega) hr0
        unfold unitOrOne
        split_ifs <;> omega
      refine Or.inr ⟨by omega, hv_eq ▸ rfl, hv_eq ▸ ⟨by dsimp only; omega,
        hr_lt, coprime_unitOrOne _ _, hd_lt, rfl⟩⟩

private theorem simThresholdHandlerPMF_support_inv {sampleUnit : ℕ → ℕ → PMF ℕ}
    {ctx : SimOracleCtx} {req : Bool × List Bool} {st : SimOracleState}
    {P : SimOracleState → Prop}
    (hlk : ∀ msg v tbl', msg.length ≤ req.2.length →
      (v, tbl') ∈ (simHashLookupPMF sampleUnit ctx msg st.table).support → ∀ b', P ⟨b', tbl'⟩)
    (hnoop : P st) {ans : List Bool} {st' : SimOracleState}
    (hsupp : (ans, st') ∈ (simThresholdHandlerPMF sampleUnit ctx req st).support) : P st' := by
  unfold simThresholdHandlerPMF at hsupp
  split_ifs at hsupp
  · supp_cases hsupp; exact hnoop
  · refine mkThresholdOracle_support_inv ctx.pk.parties (P' := P)
      (Q := fun _ _ s₁ => ∀ b', P ⟨b', s₁.table⟩)
      (fun msg _ s₁ hmsg ha => by
        rcases (PMF.mem_support_map_iff _ _ _).mp ha with ⟨⟨v, tbl'⟩, hv, hEq⟩
        dsimp only at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hlk msg v tbl' hmsg hv)
      (fun _ _ s₁ h => h s₁.aborted)
      (fun _ _ _ _ _ _ _ h hss => by split_ifs at hss <;> (supp_cases hss; exact h _))
      hnoop hsupp

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'
  computableInPolyTime_unitOrOne isPPTOn_sampleModNat isPPTOn_sampleDyadicIndex

private theorem isPPTOn_sampleSimCtx (parties threshold qC qD : ℕ) :
    IsPPTOn (encProd encRSAInput encThresholdCoalition) encSimOracleCtx
      (fun p => sampleSimCtx parties threshold qC qD p.1 p.2) := by
  realize_ppt [sampleSimCtx]

@[local fun_prop]
private theorem isPPTOn_simHashLookup {α : Type} {enc : α ↪ List Bool}
    {ctx : α → SimOracleCtx} {msg : α → List Bool} {table : α → List SimEntry}
    (hctx : ComputableInPolyTime ctx enc encSimOracleCtx)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (htbl : ComputableInPolyTime table enc (encList encSimEntry)) :
    IsPPTOn enc (encProd encSimLookupVal (encList encSimEntry))
      (fun a => simHashLookup (ctx a) (msg a) (table a)) := by
  realize_ppt [simHashLookup, simUnitSampler]

private theorem isPPTOn_simThresholdHandler :
    IsPPTOn (encHandlerCall encSimOracleCtx encBool encSimOracleState)
      (encProd encBits encSimOracleState)
      (fun ⟨ctx, req, st⟩ => simThresholdHandler ctx req st) := by
  have hdec := signReqDecoder.computableInPolyTime
  realize_ppt [simThresholdHandler]

private def SimSizeInv (ctx : SimOracleCtx) (tbl : List SimEntry) : Prop :=
  tbl.length ≤ ctx.qBound ∧
    ∀ ent ∈ tbl, ent.val.idx ≤ ctx.qBound ∧ ent.val.rand < ctx.pk.rsa.N ∧
      ent.val.digest < ctx.pk.rsa.N

private abbrev simGrowth (ctx : SimOracleCtx) (w : List Bool) : ℕ :=
  4 * w.length + 8 * ctx.qBound + 6 * (encNat ctx.pk.rsa.N).length + 2 * ctx.pk.parties + 16

private theorem simThresholdHandler_preserve (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) (hinv : SimSizeInv ctx st.table)
    {res : List Bool × SimOracleState}
    (hsupp : res ∈ (ProbComp.eval (simThresholdHandler ctx req st)).support) :
    SimSizeInv ctx res.2.table ∧
      (encSimOracleState res.2).length ≤ (encSimOracleState st).length + simGrowth ctx req.2 := by
  rw [simThresholdHandler_eval_eq] at hsupp
  by_cases hN : 1 < ctx.pk.rsa.N
  · refine simThresholdHandlerPMF_support_inv
      (P := fun s' => SimSizeInv ctx s'.table ∧
        (encSimOracleState s').length ≤ (encSimOracleState st).length + simGrowth ctx req.2)
      (fun msg v tbl' hmsg hv b' => by
        have hb1 : (encBool b').length = 1 := by cases b' <;> rfl
        have hbs : (encBool st.aborted).length = 1 := by cases st.aborted <;> rfl
        rcases simHashLookupPMF_real_support hN hv with ⟨rfl, _⟩ | ⟨hlt, rfl, hvi⟩
        · exact ⟨hinv, by enc_len [encSimOracleState_apply, encSimOracleStateFields,
            encSimEntryList]⟩
        · have hidx := hvi.1
          have h1 := length_encNat_mono hvi.2.1.le
          have h2 := length_encNat_mono hvi.2.2.2.1.le
          have he : (encSimEntry ⟨msg, v⟩).length ≤
              2 * msg.length + 4 * ctx.qBound + 3 * (encNat ctx.pk.rsa.N).length + 4 := by
            enc_len [encSimEntry_apply, encSimEntryFields, encSimLookupVal_apply,
              encSimLookupValFields]
          refine ⟨⟨by simp; omega, fun ent hent => ?_⟩, by
            enc_len [simGrowth, encSimOracleState_apply, encSimOracleStateFields, encSimEntryList]⟩
          rcases List.mem_cons.mp hent with rfl | h0
          · exact ⟨hidx.le, hvi.2.1, hvi.2.2.2.1⟩
          · exact hinv.2 ent h0)
      ⟨hinv, Nat.le_add_right _ _⟩ hsupp
  · unfold simThresholdHandlerPMF at hsupp; rw [ite_eq_left (by simp [hN])] at hsupp
    supp_cases hsupp; exact ⟨hinv, Nat.le_add_right _ _⟩

private theorem isPPTOn_simOracle_run
    {forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)}
    (hforge : IsOraclePPT (encProd encBits encThresholdRSASig) forge) :
    IsPPTOn encSimOracleCtx
      (encProd (encProd encBits encThresholdRSASig) encSimOracleState) (simOracleRun forge) := by
  let prepare : SimOracleCtx → ℕ × List Bool := fun ctx =>
    (ctx.secParam, encodeForgeInput ctx.pk
      (ctx.rawC.map fun c => ⟨c, findKeyShareVal ctx.simShares c⟩))
  exact hforge.run_interpret_preprocess_of_bounded_growth (operationEncoding := encBool)
    (prepare := prepare) (initial := fun _ => (⟨false, []⟩ : SimOracleState)) (growth := simGrowth)
    (by realize_ppt [prepare]) isPPTOn_simThresholdHandler
    (ComputableInPolyTime.const (⟨false, []⟩ : SimOracleState))
    (fun ctx st => SimSizeInv ctx st.table) (fun _ => by simp [SimSizeInv])
    (by realize_ppt [simGrowth] : ComputableInPolyTime
      (fun p : SimOracleCtx × List Bool => simGrowth p.1 p.2)
      (encProd encSimOracleCtx encBits) encUnary).polyBounded
    fun ctx req st hinv _ hsupp => simThresholdHandler_preserve ctx req st hinv hsupp

/-- `staticUnverifiedThreshRSAToUnitRSA` is a uniform strict PPT `RSAInverter` whenever `A`
is PPT. -/
theorem isPPT_staticUnverifiedThreshRSAToUnitRSA (parties threshold qC qD : ℕ)
    {A : ThresholdForger} (hA : A.IsPPT) :
    (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A).IsPPT := by
  have hcorr : IsPPTOn encRSAInput encThresholdCoalition
      (fun x : RSAInput => A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩) :=
    hA.1.preprocess (show ComputableInPolyTime
      (fun x : RSAInput => (x.secParam, (⟨x.publicKey, parties, threshold⟩ :
        ThresholdRSAPublicKey))) encRSAInput (encProd encUnary encThresholdRSAPublicKey) by
      realize_ppt)
  have hsimExtract : IsPPTOn encSimOracleCtx encNat (simRunAndExtract A.forge) :=
    (isPPTOn_simOracle_run hA.2).bind_with (by realize_ppt)
  have hrunPost : IsPPTOn (encProd (encProd encRSAInput encThresholdCoalition) encSimOracleCtx)
      encNat (fun q => simRunAndExtract A.forge q.2 >>= fun ans =>
        pure (ans % q.1.1.publicKey.N)) :=
    (hsimExtract.preprocess (show ComputableInPolyTime Prod.snd
      (encProd (encProd encRSAInput encThresholdCoalition) encSimOracleCtx) encSimOracleCtx by
      realize_ppt)).bind_with (by realize_ppt)
  let body : RSAInput × ThresholdCoalition → ProbComp ℕ := fun p =>
    if !validCoalition parties threshold p.2.indices then pure 0
    else sampleSimCtx parties threshold qC qD p.1 p.2 >>= fun ctx =>
      simRunAndExtract A.forge ctx >>= fun ans => pure (ans % p.1.publicKey.N)
  have hbody : IsPPTOn (encProd encRSAInput encThresholdCoalition) encNat body :=
    IsPPTOn.cond (by
        have _ := ComputableInPolyTime.decide_nodup (by realize_ppt : ComputableInPolyTime
          (fun p : RSAInput × ThresholdCoalition => p.2.indices)
          (encProd encRSAInput encThresholdCoalition) encUnaryList)
        realize_ppt)
      (ComputableInPolyTime.const 0).isPPTOn
      ((isPPTOn_sampleSimCtx parties threshold qC qD).bind_with hrunPost)
  have hmain : IsPPTOn encRSAInput encNat (fun x : RSAInput =>
      if decide (x.publicKey.N ≤ 1) then pure 0
      else A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩ >>= fun rawC => body (x, rawC)) :=
    IsPPTOn.cond (ComputableInPolyTime.binary_le' (by realize_ppt) (.const 1))
      (ComputableInPolyTime.const 0).isPPTOn (hcorr.bind_with hbody)
  refine hmain.congr fun x => congrArg ProbComp.eval ?_
  unfold staticUnverifiedThreshRSAToUnitRSA; dsimp only [body]
  by_cases hle : x.publicKey.N ≤ 1
  · simp [hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, map_bind]
    exact congrArg (A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩ >>= ·) <|
      funext fun _ => by split_ifs <;> simp [map_bind, map_pure]

private theorem forgeInput_len_of_rawShares {parties threshold keyBound : ℕ} {desc : RSADesc}
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    {rawC C' : List ℕ} (hC_lt : ∀ c ∈ rawC, c < parties) (hC_len : rawC.length < threshold)
    {rawShares : List ℕ} (hrs : ∀ r ∈ rawShares, r < desc.modulus / 4) :
    (encodeForgeInput (threshPK parties threshold desc)
      (simCorruptedShares rawC C' rawShares)).length ≤
      threshForgeInputBound parties threshold keyBound := by
  have hN_len : (encNat desc.modulus).length ≤ keyBound := by
    have : 2 * (encNat desc.modulus).length + 1 + (encNat desc.e).length ≤
        (encRSAPublicKey desc.publicKey).length := by
      enc_len [encRSAPublicKey_apply, encRSAPublicKeyFields, RSADesc.publicKey]
    omega
  have hl_bound : (encList encThresholdKeyShare (simCorruptedShares rawC C' rawShares)).length ≤
      threshold * (4 * parties + 2 * keyBound + 8) :=
    (length_encList_le_mul encThresholdKeyShare (n := threshold) (b := 2 * parties + keyBound + 2)
      (by simp; omega) fun s hs => by
        rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
        have hb := findKeyShareVal_simSharesOf_bounds C' rawShares
          (fun r hr => le_of_lt (lt_of_lt_of_le (hrs r hr) (Nat.div_le_self _ _))) c
        have := hC_lt c hc
        have : (findKeyShareVal (simSharesOf C' rawShares) c).natAbs.bits.length ≤ keyBound :=
          (length_encNat_mono hb.2).trans hN_len
        enc_len [encThresholdKeyShare_apply, encThresholdKeyShareFields, encIntBin_apply]).trans
      (Nat.mul_le_mul_left _ (by omega))
  unfold threshForgeInputBound
  enc_len [encThresholdRSAPublicKey_apply, encThresholdRSAPublicKeyFields]

/-! ### 4. Hybrid games and reduction hops -/

section Hybrid

private noncomputable def rawSharesPMF (desc : RSADesc) (threshold n : ℕ) : PMF (List ℕ) :=
  ProbComp.eval (OracleComp.replicate (threshold - 1)
    (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length) (desc.modulus / 4)))

private noncomputable def realEufCmaBody (parties threshold : ℕ) (desc : RSADesc)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : Game :=
  let pk := threshPK parties threshold desc
  (ProbOracleComp.runWith (realThresholdOracle pk rawC f (safePrimeM desc))
      (A.forge n (encodeForgeInput pk corruptedShares)) ([], [])).bind fun x =>
    (realHashLookup x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1)

private noncomputable def rawSharesCont {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) : Game :=
  if hrs : rawShares.length = threshold - 1 then
    realEufCmaBody parties threshold desc A n rawC
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs)
      (simCorruptedShares rawC C' rawShares)
  else PMF.pure false

private theorem realSubGame_eq_rawSharesCont {parties threshold m : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero m]
    [NeZero (w.p' * w.q')] (hm : m = w.p' * w.q')
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') :
    ((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)).bind fun coeffs =>
      let f := shamirPoly desc.d coeffs
      realEufCmaBody parties threshold desc A n rawC f
        (rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩)) =
      ((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map
        fun g => List.ofFn fun j => (g j).val).bind
        (rawSharesCont w A n rawC C' hC'_nodup hC'_lt hlen) := by
  subst hm
  let ev := Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)
  relabel_uniform ← ev.symm with g
  have hrs : (List.ofFn fun j => (g j).val).length = threshold - 1 := List.length_ofFn
  dsimp only [rawSharesCont]
  simp only [hrs, ↓reduceDIte]
  have hf_eq : shamirPolyOf w C' hC'_nodup hC'_lt hlen (List.ofFn fun j => (g j).val) hrs =
      shamirPoly desc.d (ev.symm g) := by
    simp only [shamirPolyOf, show (fun j : Fin (threshold - 1) =>
      ((List.ofFn fun i => (g i).val)[j.val]'(by omega) : ZMod (w.p' * w.q'))) = g from
      funext fun j => by simp]
    rfl
  rw [hf_eq]
  congr 1
  refine List.map_congr_left fun c hc => congrArg (ThresholdKeyShare.mk c) ?_
  rw [findKeyShareVal_simSharesOf_eq_emod w C' hC'_nodup hC'_lt hlen _ hrs
    (fun r hr => by rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩; exact ZMod.val_lt _) (hsub c hc),
    hf_eq]

private abbrev G1Val (N : ℕ) := ℕ × (ZMod N)ˣ × (ZMod N)ˣ
private abbrev G1Entry (N : ℕ) := List Bool × G1Val N
private abbrev G1State (N : ℕ) := Bool × List (G1Entry N) × List (List Bool)

private noncomputable def g1HashLookup (N e qBound jStar : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    List Bool → List (G1Entry N) → PMF (G1Val N × List (G1Entry N)) :=
  lazyLookup Prod.fst Prod.snd Prod.mk (0, 1, 1) (fun k => decide (qBound ≤ k))
    (fun k => (PMF.uniformOfFintype (ZMod N)ˣ).map fun r =>
      (k, r, (if k == jStar then r * u else r) ^ e))

-- Flagged signing oracle programming query `jStar` with `(r * u) ^ e`.
private noncomputable def g1Oracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (e qBound jStar : ℕ) (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) :
    Bool × List Bool → G1State pk.rsa.N → PMF (List Bool × G1State pk.rsa.N) :=
  mkThresholdOracle pk.parties
    (fun msg s => (g1HashLookup pk.rsa.N e qBound jStar u msg s.2.1).map fun r =>
      (r.1, (s.1, r.2, s.2.2)))
    (fun v => encNat (v.2.2 : ZMod pk.rsa.N).val)
    (fun i msg v s' =>
      let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
      let psig := thresholdPartialSignWord pk sk (v.2.2 : ZMod pk.rsa.N).val
      PMF.pure (encThresholdPartialSig psig,
        (s'.1 || (!rawC.contains i && v.1 == jStar), s'.2.1,
          if rawC.contains i then s'.2.2 else msg :: s'.2.2)))

private def G1TblInv (N e jStar : ℕ) (u : (ZMod N)ˣ) (tbl : List (G1Entry N)) : Prop :=
  (tbl.map Prod.fst).Nodup ∧
  (∀ (j : ℕ) (hj : j < tbl.reverse.length), (tbl.reverse[j]'hj).2.1 = j) ∧
  (∀ ent ∈ tbl, ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e)

private theorem G1TblInv.uniq_idx {N e jStar : ℕ} {u : (ZMod N)ˣ} {tbl : List (G1Entry N)}
    (h : G1TblInv N e jStar u tbl) {e₁ e₂ : G1Entry N} (h1 : e₁ ∈ tbl) (h2 : e₂ ∈ tbl)
    (heq : e₁.2.1 = e₂.2.1) : e₁.1 = e₂.1 := by
  obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h1)
  obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h2)
  rw [h.2.1 j₁ hj₁, h.2.1 j₂ hj₂] at heq; subst heq; rfl

private theorem findIdx_reverse_eq_idx {N e jStar : ℕ} {u : (ZMod N)ˣ} {tbl : List (G1Entry N)}
    (h : G1TblInv N e jStar u tbl) {ent : G1Entry N} (hent : ent ∈ tbl) :
    (tbl.map fun x => (x.1, x.2.2.2)).reverse.findIdx (fun x => x.1 == ent.1) = ent.2.1 := by
  rw [← List.map_reverse, List.findIdx_map]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hent)
  rw [h.2.1 j hj, List.findIdx_eq hj]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [Function.comp_def, beq_eq_false_iff_ne, ne_eq]
  intro heq
  have hnd : (tbl.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]; exact List.nodup_reverse.mpr h.1
  have hget : (⟨i, by rw [List.length_map]; exact hi.trans hj⟩ :
      Fin (tbl.reverse.map Prod.fst).length) = ⟨j, by rw [List.length_map]; exact hj⟩ :=
    List.nodup_iff_injective_getElem.mp hnd (by simpa only [List.getElem_map] using heq)
  exact absurd (congrArg Fin.val hget) hi.ne

private theorem g1HashLookup_support_inv {N e qBound jStar : ℕ} [NeZero N] {u : (ZMod N)ˣ}
    {msg : List Bool} {tbl : List (G1Entry N)} (hlt : tbl.length < qBound)
    (hinv : G1TblInv N e jStar u tbl) {res : G1Val N} {tbl' : List (G1Entry N)}
    (hmem : (res, tbl') ∈ (g1HashLookup N e qBound jStar u msg tbl).support) :
    G1TblInv N e jStar u tbl' ∧ tbl'.length ≤ tbl.length + 1 ∧ (msg, res) ∈ tbl' ∧
      (∀ ent ∈ tbl, ent ∈ tbl') ∧
      res.2.2 = (if res.1 == jStar then res.2.1 * u else res.2.1) ^ e := by
  unfold g1HashLookup lazyLookup at hmem
  split at hmem
  · next ent he =>
    supp_cases hmem
    have hme := List.mem_of_find?_eq_some he
    have hke : ent.1 = msg := by simpa using List.find?_some he
    exact ⟨hinv, by omega, by rwa [← hke], fun _ h => h, hinv.2.2 ent hme⟩
  · next hnone =>
    simp only [hlt.not_ge, decide_false, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, ⟨r, _, rfl⟩, rfl, rfl⟩
    have hnotmem : msg ∉ tbl.map Prod.fst := fun hm => by
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have hne := List.find?_eq_none.mp hnone e he
      simp at hne
    refine ⟨⟨List.nodup_cons.mpr ⟨hnotmem, hinv.1⟩, ?_, ?_⟩, by simp,
      List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, rfl⟩
    · intro j hj
      simp only [List.reverse_cons, List.length_append, List.length_singleton] at hj
      simp only [List.reverse_cons]
      by_cases hltj : j < tbl.reverse.length
      · exact (List.getElem_append_left hltj) ▸ hinv.2.1 j hltj
      · have hjeq : j = tbl.reverse.length := by omega
        subst hjeq
        simp [List.getElem_append_right]
    · intro ent he
      rcases List.mem_cons.mp he with rfl | h0
      · rfl
      · exact hinv.2.2 ent h0

private theorem g1Oracle_support_inv {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {e qBound jStar : ℕ} (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ)
    (f : Polynomial ℤ) (m : ℕ) {req : Bool × List Bool} {st : G1State pk.rsa.N}
    (hlt : st.2.1.length < qBound) (hinv : G1TblInv pk.rsa.N e jStar u st.2.1)
    {ans : List Bool} {st' : G1State pk.rsa.N}
    (hsupp : (ans, st') ∈ (g1Oracle pk e qBound jStar u rawC f m req st).support) :
    G1TblInv pk.rsa.N e jStar u st'.2.1 ∧ st'.2.1.length ≤ st.2.1.length + 1 ∧
      ((st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1) →
        st'.1 = true → ∃ msg ∈ st'.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st'.2.1) := by
  unfold g1Oracle at hsupp
  refine mkThresholdOracle_support_inv pk.parties
    (P' := fun st' : G1State pk.rsa.N =>
      G1TblInv pk.rsa.N e jStar u st'.2.1 ∧ st'.2.1.length ≤ st.2.1.length + 1 ∧
      ((st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1) →
        st'.1 = true → ∃ msg ∈ st'.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st'.2.1))
    (Q := fun msg v (s₁ : G1State pk.rsa.N) =>
      G1TblInv pk.rsa.N e jStar u s₁.2.1 ∧ s₁.2.1.length ≤ st.2.1.length + 1 ∧ s₁.1 = st.1 ∧
        s₁.2.2 = st.2.2 ∧ (msg, v) ∈ s₁.2.1 ∧ (∀ ent ∈ st.2.1, ent ∈ s₁.2.1))
    (fun msg _ _ _ ha => by
      rcases (PMF.mem_support_map_iff _ _ _).mp ha with ⟨⟨v, tbl'⟩, hlk, hEq⟩
      dsimp only at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have ⟨h1, h2, h3, h4, _⟩ := g1HashLookup_support_inv hlt hinv hlk
      exact ⟨h1, h2, rfl, rfl, h3, h4⟩)
    (fun _ _ _ ⟨hg, hlen, h1, h2, _, hsub⟩ => ⟨hg, hlen, fun hab hs => by
      rcases hab (h1 ▸ hs) with ⟨m, hm1, r0, d0, hm2⟩; exact ⟨m, h2 ▸ hm1, r0, d0, hsub _ hm2⟩⟩)
    (fun i msg a _ _ _ _ ⟨hg, hlen, h1, h2, hmem, hsub⟩ hss => by
      supp_cases hss
      refine ⟨hg, hlen, fun hab hs' => ?_⟩
      simp only [h1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs'
      rcases hs' with hs | ⟨hnc, rfl⟩
      · rcases hab hs with ⟨m, hm1, r0, d0, hm2⟩
        exact ⟨m, by by_cases hct : i ∈ rawC <;> simp [hct, h2, hm1], r0, d0, hsub _ hm2⟩
      · exact ⟨msg, by simp [show i ∉ rawC by simpa [List.contains_iff_mem] using hnc],
          a.2.1, a.2.2, hmem⟩)
    ⟨hinv, Nat.le_succ _, id⟩ hsupp

private theorem realThresholdOracle_eq_mk (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool)) :
    realThresholdOracle pk rawC f m req st =
      mkThresholdOracle pk.parties
        (fun msg s => (realHashLookup msg s.1).map fun r => (r.1, (r.2, s.2)))
        (fun d => encNat (d : ZMod pk.rsa.N).val)
        (fun i msg d s' => PMF.pure (encThresholdPartialSig (thresholdPartialSignWord pk
          ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩ (d : ZMod pk.rsa.N).val),
          (s'.1, if rawC.contains i then s'.2 else msg :: s'.2))) req st := by
  unfold realThresholdOracle mkThresholdOracle signReqDecoder
  cases req.1 <;> (dsimp only; try split_ifs) <;> simp only [pmf_norm]

/-- Real EUF-CMA execution paired with the 0-based first-query index of `out.1` in `cache'`. -/
private noncomputable def realIdxBody (parties threshold : ℕ) (desc : RSADesc)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : PMF (Bool × ℕ) :=
  let pk := threshPK parties threshold desc
  (ProbOracleComp.runWith (realThresholdOracle pk rawC f (safePrimeM desc))
      (A.forge n (encodeForgeInput pk corruptedShares)) ([], [])).bind fun x =>
    (realHashLookup x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1, y.2.reverse.findIdx fun e => e.1 == x.1.1)

private noncomputable def g1Game (parties threshold qBound jStar : ℕ) (desc : RSADesc)
    (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (unabortedOnly : Bool) : Game :=
  let pk := threshPK parties threshold desc
  (ProbOracleComp.runWith (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc))
      (A.forge n (encodeForgeInput pk corruptedShares)) (false, [], [])).bind fun x =>
    (g1HashLookup desc.modulus desc.e qBound jStar u x.1.1 x.2.2.1).bind fun res =>
      PMF.pure (thresholdVerifyWord pk (res.1.2.2 : ZMod desc.modulus).val x.1.2 &&
        (if unabortedOnly then !x.2.1 else !x.2.2.2.contains x.1.1) && decide (res.1.1 = jStar))

section
variable {parties threshold : ℕ} {desc : RSADesc}

private theorem realIdxBody_coupling {qBound jStar : ℕ} (hq : 1 ≤ qBound)
    (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encodeForgeInput (threshPK parties threshold desc)
      corruptedShares)).IsQueryBounded (qBound - 1)) :
    ((realIdxBody parties threshold desc A n rawC f corruptedShares).map
        fun x => x.1 && decide (x.2 = jStar)) =
      g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false ∧
    ∀ b idx, (b, idx) ∈
      (realIdxBody parties threshold desc A n rawC f corruptedShares).support → idx < qBound := by
  let pk := threshPK parties threshold desc
  let mapE : G1Entry desc.modulus → List Bool × (ZMod desc.modulus)ˣ := fun e => (e.1, e.2.2.2)
  let rep : G1State desc.modulus → List (List Bool × (ZMod desc.modulus)ˣ) × List (List Bool) :=
    fun s => (s.2.1.map mapE, s.2.2)
  have hlk_real : ∀ msg (tbl : List (G1Entry desc.modulus)), tbl.length < qBound →
      (g1HashLookup desc.modulus desc.e qBound jStar u msg tbl).map
          (Prod.map (fun v : G1Val desc.modulus => v.2.2) (List.map mapE)) =
        realHashLookup msg (tbl.map mapE) := by
    intro msg tbl hlt
    rw [show realHashLookup (N := desc.modulus) msg (tbl.map mapE) =
        lazyLookup Prod.fst Prod.snd Prod.mk 1 (fun _ => false)
          (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ) msg _ by
      unfold realHashLookup lazyLookup
      cases List.find? _ _ <;> simp [pmf_norm]]
    refine lazyLookup_map mapE (fun v : G1Val desc.modulus => v.2.2) msg tbl
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp [hlt.not_ge]) rfl ?_
    let eqv := (if tbl.length == jStar then Equiv.mulRight u else Equiv.refl _).trans
      (Equiv.ofBijective _ (rsaEval_bijective_units desc))
    relabel_uniform eqv with r
    by_cases h : tbl.length = jStar <;> simp [eqv, h]
  have ⟨hrun, hinv⟩ := runWith_map_state_and_inv
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc))
    (realThresholdOracle pk rawC f (safePrimeM desc)) rep
    (fun rem st => st.2.1.length + rem ≤ qBound - 1 ∧ G1TblInv desc.modulus desc.e jStar u st.2.1)
    (fun _ _ h => ⟨by omega, h.2⟩)
    (fun _ req st hst => ⟨by
        rw [g1Oracle, realThresholdOracle_eq_mk]
        unfold mkThresholdOracle
        cases req.1
        · dsimp only
          by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
          · simp only [hi, ↓reduceIte, ← hlk_real _ st.2.1 (by omega), pmf_norm, rep]
            exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp [pmf_norm]
          · simp [hi, pmf_norm, Prod.map_apply]
        · simp only [← hlk_real req.2 st.2.1 (by omega), pmf_norm, rep]
          exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp [pmf_norm],
      fun _ _ hsupp =>
        have hi := g1Oracle_support_inv (pk := pk) u rawC f _ (by omega) hst.2 hsupp
        ⟨by omega, hi.1⟩⟩)
    hb (s := (false, [], [])) ⟨by simp, by simp, by simp, by simp⟩
  have heq_body : realIdxBody parties threshold desc A n rawC f corruptedShares =
      (ProbOracleComp.runWith (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc))
          (A.forge n (encodeForgeInput pk corruptedShares)) (false, [], [])).bind fun x =>
        (g1HashLookup desc.modulus desc.e qBound jStar u x.1.1 x.2.2.1).bind fun res =>
          PMF.pure (thresholdVerifyWord pk (res.1.2.2 : ZMod desc.modulus).val x.1.2 &&
            !x.2.2.2.contains x.1.1, res.1.1) := by
    simp only [pk, rep, List.map_nil] at hrun
    simp only [realIdxBody, ← hrun, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ hx => ?_
    have hst0 := hinv out st hx
    simp only [Prod.map_apply, id_eq, ← hlk_real out.1 st.2.1 (by omega), pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨v, tbl'⟩ hlk => ?_
    have hres := g1HashLookup_support_inv (by omega) hst0.2 hlk
    simp only [Prod.map_apply, mapE, findIdx_reverse_eq_idx hres.1 hres.2.2.1, pk]
  refine ⟨by
      simp only [heq_body, g1Game, Bool.false_eq_true, ↓reduceIte, pmf_norm, pk],
    fun b idx hmem => ?_⟩
  rw [heq_body] at hmem
  supp_cases hmem
  rename_i x hrun' res hlk
  have hst0 := hinv x.1 x.2 hrun'
  have hres := g1HashLookup_support_inv (by omega) hst0.2 hlk
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hres.2.2.1)
  have hjv : res.1.1 = j := by simpa [hget] using hres.1.2.1 j hj
  have hlen_rev : res.2.reverse.length = res.2.length := List.length_reverse
  omega

private theorem g1Game_false_le_true {qBound jStar : ℕ} (hq : 1 ≤ qBound)
    (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encodeForgeInput (threshPK parties threshold desc)
      corruptedShares)).IsQueryBounded (qBound - 1)) :
    (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false) true ≤
      (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares true) true := by
  let pk := threshPK parties threshold desc
  have hinv := hb.run_interpret_invariant
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc))
    (fun rem st => st.2.1.length + rem ≤ qBound - 1 ∧ G1TblInv desc.modulus desc.e jStar u st.2.1 ∧
      (st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1))
    (fun _ _ hs => ⟨by omega, hs.2⟩)
    (fun _ _ _ hs _ _ hsupp =>
      have hi := g1Oracle_support_inv (pk := pk) u rawC f _ (by omega) hs.2.1 hsupp
      ⟨by omega, hi.1, hi.2.2 hs.2.2⟩)
    (s := (false, [], [])) ⟨by simp, ⟨by simp, by simp, by simp⟩, by simp⟩
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st'⟩ hmem => ?_
  rcases hinv out st' (by rwa [← ProbOracleComp.runWith_eq_run_interpret]) with ⟨hlen, htbl, hab⟩
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨⟨idx, r, d⟩, tbl'⟩ hlk => ?_
  have hres := g1HashLookup_support_inv (by omega) htbl hlk
  cases hs1 : st'.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, PMF.pure_apply]
    cases thresholdVerifyWord pk (d : ZMod desc.modulus).val out.2 <;>
      cases st'.2.2.contains out.1 <;> cases decide (idx = jStar) <;> simp
  · rcases hab hs1 with ⟨msg, hm1, r0, d0, hm2⟩
    have hneq : (!st'.2.2.contains out.1 && decide (idx = jStar)) = false := by
      by_contra hc; rw [Bool.not_eq_false] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have heq := hres.1.uniq_idx hres.2.2.1 (hres.2.2.2.1 _ hm2) (by simpa using hc.2)
      rw [heq] at hc; simp [hm1] at hc
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_and]
    rw [Bool.and_assoc, hneq, Bool.and_false]

private noncomputable def simGamePMF (sampleUnit : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) : Game :=
  (ProbOracleComp.runWith (simThresholdHandlerPMF sampleUnit ctx) prog ⟨false, []⟩).bind fun x =>
    if x.2.aborted then PMF.pure false
    else (simHashLookupPMF sampleUnit ctx x.1.1 x.2.table).bind fun lk =>
      PMF.pure (thresholdVerifyWord ctx.pk lk.1.digest x.1.2 && lk.1.idx == ctx.jStar)

private noncomputable def idealUnitPMF (_ N : ℕ) : PMF ℕ :=
  if hN : 0 < N then
    have : NeZero N := ⟨hN.ne'⟩
    (PMF.uniformOfFintype (ZMod N)ˣ).map fun r : (ZMod N)ˣ => (r : ZMod N).val
  else PMF.pure 0

private noncomputable def g1ToSimVal {N : ℕ} (v : G1Val N) : SimLookupVal :=
  ⟨v.1, (v.2.1 : ZMod N).val, (v.2.2 : ZMod N).val⟩

private noncomputable def g1ToSimEntry {N : ℕ} (e : G1Entry N) : SimEntry := ⟨e.1, g1ToSimVal e.2⟩

private theorem g1HashLookup_to_idealSim {ctx : SimOracleCtx} [NeZero ctx.pk.rsa.N]
    (hN : 0 < ctx.pk.rsa.N) (u : (ZMod ctx.pk.rsa.N)ˣ)
    (hch : ctx.challenge = ((u ^ ctx.pk.rsa.e : (ZMod ctx.pk.rsa.N)ˣ) : ZMod ctx.pk.rsa.N).val)
    (msg : List Bool) (tbl : List (G1Entry ctx.pk.rsa.N)) (hlt : tbl.length < ctx.qBound) :
    (g1HashLookup ctx.pk.rsa.N ctx.pk.rsa.e ctx.qBound ctx.jStar u msg tbl).map
        (Prod.map g1ToSimVal (List.map g1ToSimEntry)) =
      simHashLookupPMF idealUnitPMF ctx msg (tbl.map g1ToSimEntry) := by
  refine lazyLookup_map g1ToSimEntry g1ToSimVal msg tbl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (by simp [hlt.not_ge]) (by simp [hlt.not_ge]) ?_
  simp only [idealUnitPMF, hN, hch, ↓reduceDIte, pmf_norm, g1ToSimVal]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  have hun := unitOrOne_val_coe_unit r
  have hpow : powMod ctx.pk.rsa.N (r : ZMod ctx.pk.rsa.N).val ctx.pk.rsa.e =
      ((r ^ ctx.pk.rsa.e : (ZMod ctx.pk.rsa.N)ˣ) : ZMod ctx.pk.rsa.N).val := by
    rw [powMod_of_ne_zero hN.ne', ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val,
      Units.val_pow_eq_pow_val]
  cases tbl.length == ctx.jStar
  · simp [hun, hpow]
  · simp only [hun, hpow, ↓reduceIte, mul_pow]
    congr 1
    rw [← ZMod.val_natCast ctx.pk.rsa.N (((r ^ ctx.pk.rsa.e : (ZMod ctx.pk.rsa.N)ˣ) :
      ZMod ctx.pk.rsa.N).val * ((u ^ ctx.pk.rsa.e : (ZMod ctx.pk.rsa.N)ˣ) :
        ZMod ctx.pk.rsa.N).val), Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl

private theorem g1Oracle_to_idealSim_step {qBound jStar n : ℕ}
    (w : SafePrimeRSAWitness parties threshold desc) (u : (ZMod desc.modulus)ˣ)
    {rawC C' : List ℕ} (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (hsub : ∀ c ∈ rawC, c ∈ C')
    {rawShares : List ℕ} (hrs : rawShares.length = threshold - 1)
    (req : Bool × List Bool) {st₁ : G1State desc.modulus}
    (hlt : st₁.2.1.length < qBound) (htbl : G1TblInv desc.modulus desc.e jStar u st₁.2.1)
    (hb1 : st₁.1 = false) :
    let pk := threshPK parties threshold desc
    let ctx : SimOracleCtx := ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val,
      n, qBound, rawC, simSharesOf C' rawShares, jStar⟩
    (g1Oracle pk desc.e qBound jStar u rawC
        (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs) (safePrimeM desc) req st₁).map
        (fun x =>
          (if x.2.1 then [] else x.1, (⟨x.2.1, x.2.2.1.map g1ToSimEntry⟩ : SimOracleState))) =
      simThresholdHandlerPMF idealUnitPMF ctx req ⟨st₁.1, st₁.2.1.map g1ToSimEntry⟩ := by
  intro pk ctx
  have hN1 := desc.modulus_gt_one
  unfold g1Oracle simThresholdHandlerPMF mkThresholdOracle
  rw [ite_eq_right (by simp [ctx, pk, hb1]; omega)]
  cases req.1 with
  | true =>
    have hlk := g1HashLookup_to_idealSim (ctx := ctx) (by dsimp only [ctx, pk]; omega) u rfl
      req.2 st₁.2.1 hlt
    simp only [ctx, pk, hb1, Bool.false_eq_true, ↓reduceIte, ← hlk, pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _, _⟩, _⟩ _ => rfl
  | false =>
    dsimp only
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · have hlk := g1HashLookup_to_idealSim (ctx := ctx) (by dsimp only [ctx, pk]; omega) u rfl
        (signReqDecoder.decode req.2).2 st₁.2.1 hlt
      simp only [hi, ↓reduceIte, ctx, pk, hb1, ← hlk, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idx, r, d⟩, tbl'⟩ hx => ?_
      have hd_eq := (g1HashLookup_support_inv hlt htbl hx).2.2.2.2
      simp only [Prod.map_apply, g1ToSimVal]
      by_cases hc : rawC.contains (signReqDecoder.decode req.2).1
      · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_or,
          Bool.false_eq_true]
        congr 3; rw [w.m_eq]
        exact partialSignWord_eq_of_modEq w pk rfl rfl (signReqDecoder.decode req.2).1
          ((Int.mod_modEq _ _).trans (findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen
            rawShares hrs (hsub _ (List.contains_iff_mem.mp hc))).symm) d
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_or]
        by_cases hidx : idx = jStar
        · simp [hidx]
        · have hbeq : (idx == jStar) = false := beq_false_of_ne hidx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; congr 3; rw [w.m_eq]
          exact (simPartialWord_eq_partialSignWord w pk rfl rfl C' hC'_nodup hC'_lt hlen
            rawShares hrs r d (by simpa [hbeq] using hd_eq.symm)
            (signReqDecoder.decode req.2).1).symm
    · simp [hi, ctx, hb1, pmf_norm]

private theorem g1Game_true_eq_simGame_ideal {qBound jStar : ℕ} (hq : 1 ≤ qBound)
    (w : SafePrimeRSAWitness parties threshold desc) (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ)
    {rawC C' : List ℕ} (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (hsub : ∀ c ∈ rawC, c ∈ C')
    {rawShares : List ℕ} (hrs : rawShares.length = threshold - 1)
    (hb : (A.forge n (encodeForgeInput (threshPK parties threshold desc)
      (simCorruptedShares rawC C' rawShares))).IsQueryBounded (qBound - 1)) :
    let pk := threshPK parties threshold desc
    let ctx : SimOracleCtx := ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val,
      n, qBound, rawC, simSharesOf C' rawShares, jStar⟩
    g1Game parties threshold qBound jStar desc u A n rawC
        (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs)
        (simCorruptedShares rawC C' rawShares) true =
      simGamePMF idealUnitPMF ctx
        (A.forge n (encodeForgeInput pk (simCorruptedShares rawC C' rawShares))) := by
  intro pk ctx
  have hN1 := desc.modulus_gt_one
  let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
  let rep : G1State desc.modulus → SimOracleState := fun s => ⟨s.1, s.2.1.map g1ToSimEntry⟩
  refine ProbOracleComp.runWith_bisim_bind
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc))
    (simThresholdHandlerPMF idealUnitPMF ctx)
    (fun rem st₁ st₂ => st₁.1 = st₂.aborted ∧ (st₁.1 = false →
      st₁.2.1.length + rem ≤ qBound - 1 ∧ G1TblInv desc.modulus desc.e jStar u st₁.2.1 ∧
        st₂.table = st₁.2.1.map g1ToSimEntry))
    (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, fun hf => ⟨Nat.le_trans (Nat.le_succ _) (h2 hf).1, (h2 hf).2⟩⟩)
    Prod.fst SimOracleState.aborted (fun _ _ _ h => h.1)
    (fun _ _ hs _ hx => by
      unfold g1Oracle at hx
      exact mkThresholdOracle_support_inv pk.parties
        (Q := fun _ _ (s₁ : G1State desc.modulus) => s₁.1 = true)
        (fun _ _ _ _ ha => by
          supp_cases ha
          exact hs)
        (fun _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h hss => by
          supp_cases hss
          simp [h])
        hs hx)
    (fun req _ hs _ hx => by
      unfold simThresholdHandlerPMF at hx
      split_ifs at hx with hstop
      · supp_cases hx
        exact hs
      · have hq1 : req.1 = true := by
          by_contra h
          simp [Bool.eq_false_iff.mpr h, hs] at hstop
        simp only [mkThresholdOracle, hq1] at hx
        supp_cases hx
        exact hs)
    (fun _ req st₁ st₂ ⟨hst12, hinv⟩ hb1 _ => by
      rcases hinv hb1 with ⟨hlen1, htbl, hrep⟩
      have hst2_eq : st₂ = rep st₁ := by
        cases st₂
        simpa [rep] using ⟨hst12.symm, hrep⟩
      refine ⟨(g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₁).map
          (fun x => (x, (if x.2.1 then [] else x.1, rep x.2))),
        (PMF.map_comp ..).trans (PMF.map_id _),
        hst2_eq ▸ by simpa only [pmf_norm] using
          g1Oracle_to_idealSim_step w u hC'_nodup hC'_lt hlen hsub hrs req (by omega) htbl hb1,
        fun _ _ _ _ hx => by
          supp_cases hx with ⟨y, hy, rfl, rfl, rfl⟩
          have hi := g1Oracle_support_inv (pk := pk) u rawC f _ (by omega) htbl hy
          exact ⟨⟨rfl, fun _ => ⟨by omega, hi.1, rfl⟩⟩, fun h => by simp [h]⟩⟩)
    (err := PMF.pure false)
    (fun _ _ h => by simp [h, PMF.bind_const])
    (fun _ _ h => by simp [h])
    (fun out st₁ st₂ ⟨_, hinv⟩ hb1 hb2 => by
      rcases hinv hb1 with ⟨hlen1, _, hrep⟩
      have hlk := g1HashLookup_to_idealSim (ctx := ctx)
        (Nat.lt_trans Nat.zero_lt_one hN1) u rfl out.1 st₁.2.1
        (Nat.lt_of_le_of_lt hlen1 (Nat.sub_lt hq Nat.zero_lt_one))
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
        hrep, ctx, pk, ← hlk, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _, _⟩, _⟩ _ => by congr 2)
    hb ⟨rfl, fun _ => ⟨by simp, ⟨by simp, by simp, by simp⟩, rfl⟩⟩

private theorem simGame_ideal_le_sample {n qBound : ℕ} (hq : 1 ≤ qBound) {desc : RSADesc}
    (hps : n ≤ desc.p.size) (hqs : n ≤ desc.q.size)
    (ctx : SimOracleCtx) (hctxN : ctx.pk.rsa.N = desc.modulus) (hctxn : ctx.secParam = n)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (hb : prog.IsQueryBounded (qBound - 1)) :
    (simGamePMF idealUnitPMF ctx prog) true ≤
      (simGamePMF realUnitPMF ctx prog) true + ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  let realU : ℕ → ℕ → PMF ℕ := fun k N => (realUnitPMF k N).map (unitOrOne N)
  have hunit : CloseTo (idealUnitPMF ctx.secParam ctx.pk.rsa.N)
      (realU ctx.secParam ctx.pk.rsa.N) ((5 : ℝ≥0∞) / 2 ^ n) := by
    rw [hctxn, hctxN]
    simp only [idealUnitPMF, realU, realUnitPMF, simUnitSampler, desc.modulus_pos, ↓reduceDIte]
    simpa [ENNReal.coe_div (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))] using
      (closeTo_sampleModNat_unitOrOne desc.hp desc.hq desc.hpq hps hqs).symm
  have hlk_close : ∀ msg tbl, CloseTo (simHashLookupPMF idealUnitPMF ctx msg tbl)
      (simHashLookupPMF realU ctx msg tbl) ((5 : ℝ≥0∞) / 2 ^ n) := fun msg tbl => by
    unfold simHashLookupPMF lazyLookup
    cases tbl.find? fun e => e.msg == msg with
    | some _ => exact (CloseTo.refl _).mono bot_le
    | none =>
      split_ifs
      · exact (CloseTo.refl _).mono bot_le
      · exact CloseTo.bind_left (hunit.map _) _
  have hrun : CloseTo (ProbOracleComp.runWith (simThresholdHandlerPMF idealUnitPMF ctx) prog
        ⟨false, []⟩)
      (ProbOracleComp.runWith (simThresholdHandlerPMF realU ctx) prog ⟨false, []⟩)
      (((qBound - 1 : ℕ) : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n)) := by
    refine OracleComp.IsCostBounded.closeTo_runWith hb (fun q st => ?_)
      (⟨false, []⟩ : SimOracleState)
    rcases q with _ | req
    · simpa only [Sum.elim_inl, Nat.cast_zero, zero_mul] using CloseTo.refl _
    · simp only [Sum.elim_inr, Nat.cast_one, one_mul, OracleComp.sumHandler]
      unfold simThresholdHandlerPMF mkThresholdOracle
      split_ifs
      · exact (CloseTo.refl _).mono bot_le
      · cases req.1 with
        | true => exact CloseTo.bind_left ((hlk_close req.2 st.table).map _) _
        | false =>
          dsimp only
          by_cases hi : (signReqDecoder.decode req.2).1 < ctx.pk.parties
          · simpa only [hi, ↓reduceIte] using CloseTo.bind_left ((hlk_close _ st.table).map _) _
          · simpa only [hi, ↓reduceIte] using (CloseTo.refl _).mono bot_le
  have hlk_idem : ∀ msg tbl,
      simHashLookupPMF realU ctx msg tbl = simHashLookupPMF realUnitPMF ctx msg tbl := fun m t => by
    have huidem : ∀ r, unitOrOne ctx.pk.rsa.N (unitOrOne ctx.pk.rsa.N r) =
        unitOrOne ctx.pk.rsa.N r := fun r => ite_eq_left (coprime_unitOrOne _ r)
    unfold simHashLookupPMF lazyLookup realU
    cases t.find? fun e => e.msg == m with
    | some _ => rfl
    | none => by_cases hlen : ctx.qBound ≤ t.length <;> simp [hlen, pmf_norm, huidem]
  have hgame : CloseTo (simGamePMF idealUnitPMF ctx prog) (simGamePMF realUnitPMF ctx prog)
      (((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    rw [show simGamePMF realUnitPMF ctx prog = simGamePMF realU ctx prog from by
      unfold simGamePMF
      rw [show simThresholdHandlerPMF realUnitPMF ctx = simThresholdHandlerPMF realU ctx from by
        funext _ _
        simp only [simThresholdHandlerPMF, hlk_idem]]
      exact PMF.bind_congr_on_support _ _ _ fun _ _ => by split_ifs <;> simp [hlk_idem]]
    refine (hrun.bind (δ := (5 : ℝ≥0∞) / 2 ^ n) fun x _ => by
      split_ifs
      · exact (CloseTo.refl _).mono bot_le
      · exact CloseTo.bind_left (hlk_close x.1.1 x.2.table) _).mono ?_
    rw [← add_one_mul,
      show ((qBound - 1 : ℕ) : ℝ≥0∞) + 1 = qBound by exact_mod_cast Nat.sub_add_cancel hq,
      Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  simpa using hgame {true}

private noncomputable def unitInvAfterRawShares (parties threshold qC qD : ℕ)
    (desc : RSADesc) (A : ThresholdForger) (n : ℕ) (rawC C' rawShares : List ℕ)
    (u : (ZMod desc.modulus)ˣ) : Game :=
  let pk := threshPK parties threshold desc
  let qBound := simQueryBound qC qD n (encodeForgeInput pk (simCorruptedShares rawC C' rawShares))
  let yFin := desc.publicKey.eval (desc.unitResidue u)
  (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
    (ProbComp.eval (simRunAndExtract A.forge
      ⟨pk, yFin.val, n, qBound, rawC, simSharesOf C' rawShares, jStar⟩)).bind fun ans =>
      PMF.pure (decide (⟨ans % desc.modulus, Nat.mod_lt _ yFin.pos⟩ = desc.unitResidue u))

private theorem simGame_real_le_unitInversion (qC qD : ℕ)
    (A : ThresholdForger) (n : ℕ) (rawC C' rawShares : List ℕ) (u : (ZMod desc.modulus)ˣ)
    (hb : (A.forge n (encodeForgeInput (threshPK parties threshold desc)
      (simCorruptedShares rawC C' rawShares))).IsQueryBounded
      (simQueryBound qC qD n (encodeForgeInput (threshPK parties threshold desc)
        (simCorruptedShares rawC C' rawShares)) - 1)) :
    let pk := threshPK parties threshold desc
    let input := encodeForgeInput pk (simCorruptedShares rawC C' rawShares)
    let qBound := simQueryBound qC qD n input
    let yVal := ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
    ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      simGamePMF realUnitPMF ⟨pk, yVal, n, qBound, rawC, simSharesOf C' rawShares, jStar⟩
        (A.forge n input)) true ≤
      (unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true := by
  intro pk input qBound yVal
  have hyFin : (desc.publicKey.eval (desc.unitResidue u)).val = yVal := by
    dsimp only [RSAPublicKey.eval, RSADesc.publicKey, rsaEval, RSADesc.unitResidue, yVal]
    rw [← ZMod.val_natCast desc.modulus _, Nat.cast_pow, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val]
  simp only [unitInvAfterRawShares, hyFin]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun jStar _ => ?_
  set ctx : SimOracleCtx := ⟨pk, yVal, n, qBound, rawC, simSharesOf C' rawShares, jStar⟩
  have hlk_inv : ∀ {msg tbl v tbl'}, tbl.length < qBound →
      (∀ e ∈ tbl, SimValInv ctx e.val) →
      (v, tbl') ∈ (simHashLookupPMF realUnitPMF ctx msg tbl).support →
      SimValInv ctx v ∧ tbl'.length ≤ tbl.length + 1 ∧ ∀ e ∈ tbl', SimValInv ctx e.val := by
    intro msg tbl v tbl' hlt hall hsupp
    rcases simHashLookupPMF_real_support (ctx := ctx) desc.modulus_gt_one hsupp with
      ⟨rfl, ⟨ent, hent, rfl⟩ | ⟨hq, _⟩⟩ | ⟨_, rfl, hvi⟩
    · exact ⟨hall ent hent, by omega, hall⟩
    · exact absurd hlt (Nat.not_lt.mpr hq)
    · refine ⟨hvi, by simp, fun e he => (List.mem_cons.mp he).elim (· ▸ hvi) (hall e)⟩
  let I rem (st : SimOracleState) :=
    st.table.length + rem ≤ qBound - 1 ∧ ∀ e ∈ st.table, SimValInv ctx e.val
  have hinv := hb.run_interpret_invariant (simThresholdHandlerPMF realUnitPMF ctx) I
    (fun _ _ hs => ⟨by omega, hs.2⟩)
    (fun rem req s hs _ _ hsupp => simThresholdHandlerPMF_support_inv (P := I rem)
      (fun _ _ _ _ hv _ => by
        have hi := hlk_inv (by omega) hs.2 hv
        exact ⟨by dsimp only; omega, hi.2.2⟩)
      ⟨by omega, hs.2⟩ hsupp)
    (s := ⟨false, []⟩) ⟨by simpa only [List.length_nil, zero_add] using le_rfl, by simp⟩
  have hrun_eq : ProbComp.eval (simOracleRun A.forge ctx) =
      ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx) (A.forge n input)
        ⟨false, []⟩ := by
    simp only [simOracleRun, runWith_norm, ctx, pk, input]
    exact congrArg (ProbOracleComp.runWith · _ _)
      (funext fun req => funext fun st => simThresholdHandler_eval_eq ctx req st)
  simp only [simGamePMF, simRunAndExtract, pmf_norm, hrun_eq]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ hmem => ?_
  have hst := hinv out st (by rwa [← ProbOracleComp.runWith_eq_run_interpret])
  cases st.aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, simHashLookup_eval_eq, pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨lk, tbl'⟩ hlk => ?_
    have hlt_st : st.table.length < qBound := by
      have h1 := hst.1
      dsimp only [qBound, simQueryBound] at h1 ⊢
      omega
    have hlk' := hlk_inv hlt_st hst.2 hlk
    cases hvis : thresholdVerifyWord pk lk.digest out.2 && (lk.idx == jStar)
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hvis
      have hinv_eq := verify_unit_inversion lk.rand hlk'.1.2.1 hlk'.1.2.2.1 u
        (by simpa [ctx, hvis.2, yVal, Units.val_pow_eq_pow_val] using hlk'.1.2.2.2.2) hvis.1
      simpa only [ctx, pk, ↓reduceIte, pmf_norm, Nat.mod_mod, hinv_eq, decide_true] using le_rfl
  · simp

private theorem rawSharesCont_le_unitInv (qC qD : ℕ)
    (w : SafePrimeRSAWitness parties threshold desc)
    (n keyBound : ℕ) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound) (A : ThresholdForger)
    (hq : ∀ input, (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD))
    {rawC C' : List ℕ} (hval : rawC.Nodup ∧ (∀ c ∈ rawC, c < parties) ∧ rawC.length < threshold)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hC'_len : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℕ)
    (hrs_supp : rawShares ∈ (rawSharesPMF desc threshold n).support) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    (rawSharesCont w A n rawC C' hC'_nodup hC'_lt hC'_len rawShares) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true +
      ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax
  obtain ⟨hrs_len, hrs_mem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hrs_supp
  simp only [rawSharesCont, hrs_len, ↓reduceDIte]
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hC'_len rawShares hrs_len
  set cs := simCorruptedShares rawC C' rawShares
  set qBound := simQueryBound qC qD n (encodeForgeInput (threshPK parties threshold desc) cs)
  let U := PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let inv := unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares
  let hit (j : ℕ) := (realIdxBody parties threshold desc A n rawC f cs).map
    fun x => x.1 && decide (x.2 = j)
  have hq1 : 1 ≤ qBound := Nat.le_add_left 1 _
  have hb' : (A.forge n (encodeForgeInput (threshPK parties threshold desc) cs)).IsQueryBounded
      (qBound - 1) := by simpa only [qBound, Nat.add_sub_cancel] using hq _
  have hqBound_le : qBound ≤ qMax := by
    have hlen_in := forgeInput_len_of_rawShares (C' := C') hkey hval.2.1 hval.2.2
      (fun r hr => ProbComp.lt_of_mem_support_sampleModNat w.modulus_div_four_pos (hrs_mem r hr))
    dsimp only [qBound, qMax, simQueryBound]
    gcongr
  have : NeZero (dyadicSize qBound) := ⟨(dyadicSize_pos qBound).ne'⟩
  have hfst : (realIdxBody parties threshold desc A n rawC f cs).map Prod.fst =
      realEufCmaBody parties threshold desc A n rawC f cs := by
    simp only [realIdxBody, realEufCmaBody, pmf_norm]
  rw [← hfst, ProbComp.uniformFin_hit_factor (M := dyadicSize qBound) _
      (fun b idx hx => ((realIdxBody_coupling (jStar := 0) hq1 1 A n rawC f cs hb').2
        b idx hx).trans (lt_dyadicSize qBound)),
    show ((PMF.uniformOfFintype (Fin (dyadicSize qBound))).bind fun j => hit j.val) true =
      (U.bind fun _ => (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind hit) true by
      simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_const, Function.comp_def]]
  have hu_le : (U.bind fun _ =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind hit) true ≤
      (U.bind inv) true + ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    refine (Probability.PMF.bind_apply_le_add_const_on_support _ true fun u _ =>
      (Probability.PMF.bind_apply_le_add_const_on_support _ true fun jStar _ => by
        rw [show hit jStar = _ from (realIdxBody_coupling hq1 u A n rawC f cs hb').1]
        refine (g1Game_false_le_true hq1 u A n rawC f cs hb').trans ?_
        rw [g1Game_true_eq_simGame_ideal hq1 w u A n hC'_nodup hC'_lt hC'_len hsub hrs_len hb']
        exact simGame_ideal_le_sample hq1 (w.p_size_ge hp') (w.q_size_ge hq')
          _ rfl rfl _ hb').trans
        (add_le_add (simGame_real_le_unitInversion qC qD A n
          rawC C' rawShares u hb') le_rfl)).trans (add_le_add le_rfl (by gcongr))
  calc (dyadicSize qBound : ℝ≥0∞) * _
      ≤ (2 * (qMax + 1) : ℝ≥0∞) * ((U.bind inv) true + ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n) :=
        mul_le_mul' (by exact_mod_cast le_trans (dyadicSize_le qBound) (by gcongr)) hu_le
    _ = (2 * (qMax + 1) : ℝ≥0∞) * (U.bind inv) true +
        ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
        rw [mul_add, ← mul_div_assoc]
        congr 2
        push_cast
        ring

private theorem rsaUnitInversionGame_threshold_eq (qC qD : ℕ) (hnot_N1 : ¬ desc.publicKey.N ≤ 1)
    (A : ThresholdForger) (n : ℕ) :
    (do let u ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
        let x' ← ProbComp.eval (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A n
          desc.publicKey (desc.publicKey.eval (desc.unitResidue u)))
        pure (decide (x' = desc.unitResidue u))) =
      (ProbComp.eval (A.corrupt n (threshPK parties threshold desc))).bind fun rawC =>
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          if !validCoalition parties threshold rawC.indices then
            PMF.pure (decide (⟨0, (desc.publicKey.eval (desc.unitResidue u)).pos⟩ =
              desc.unitResidue u))
          else (rawSharesPMF desc threshold n).bind fun rawShares =>
            unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices
              (extendCorruptList parties (threshold - 1) rawC.indices) rawShares u := by
  unfold staticUnverifiedThreshRSAToUnitRSA
  simp only [hnot_N1, ↓reduceIte, pmf_norm]
  peel_binds u rawC
  split_ifs
  · simp only [pmf_norm]
  · simp only [sampleSimCtx, rawSharesPMF, unitInvAfterRawShares, simSharesOf, pmf_norm]; rfl

end

end Hybrid

/-- Pointwise security reduction from `staticUnverifiedThreshRSAEufCmaGame` to
`rsaUnitInversionGame` of `staticUnverifiedThreshRSAToUnitRSA`. -/
theorem succProbability_staticUnverifiedThreshRSAEufCmaGame_le (gen : RSAGen)
    (parties threshold qC qD : ℕ) (A : ThresholdForger) (n keyBound : ℕ)
    (hw : ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (hq : ∀ input,
      (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
      (2 * (qMax + 1) : ℝ≥0) *
        Game.succProbability (rsaUnitInversionGame gen
          (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) n) +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
  intro qMax
  rw [Game.succProbability_le_iff_apply_true_le, ENNReal.coe_add, ENNReal.coe_mul,
    Game.coe_succProbability_ennreal, ENNReal.coe_div (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))]
  simp only [ENNReal.coe_natCast, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ENNReal.coe_one]
  rw [staticUnverifiedThreshRSAEufCmaGame, rsaUnitInversionGame_eq]
  refine bind_apply_le_mul_add_on_support (gen n) true fun desc hdesc => ?_
  rcases hw desc hdesc with ⟨w, hp', hq'⟩
  rw [rsaUnitInversionGame_threshold_eq qC qD (Nat.not_le.mpr desc.modulus_gt_one) A n]
  refine bind_apply_le_mul_add_on_support _ true fun rawC _ => ?_
  by_cases hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold
  · have hvc : validCoalition parties threshold rawC.indices = true :=
      (validCoalition_eq_true_iff ..).mpr hval
    simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, w.m_ne_zero, ↓reduceDIte]
    have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
    have : NeZero (safePrimeM desc) := ⟨w.m_ne_zero⟩
    set C' := extendCorruptList parties (threshold - 1) rawC.indices
    have hC'_nodup : C'.Nodup := extendCorruptList_nodup hval.1
    have hC'_lt : ∀ c ∈ C', c < parties := fun _ hj => extendCorruptList_lt hval.2.1 hj
    have hC'_len : C'.length = threshold - 1 :=
      extendCorruptList_length (Nat.le_trans (Nat.sub_le _ _) w.hthreshold_le) (by omega)
    let cont := rawSharesCont w A n rawC.indices C' hC'_nodup hC'_lt hC'_len
    change ((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (safePrimeM desc))).bind fun coeffs =>
      let f := shamirPoly desc.d coeffs
      realEufCmaBody parties threshold desc A n rawC.indices f
        (rawC.indices.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (safePrimeM desc : ℤ)⟩)) true ≤ _
    rw [realSubGame_eq_rawSharesCont w w.m_eq A n rawC.indices C' hC'_nodup hC'_lt hC'_len
      fun _ hc => List.mem_append_left _ hc]
    have hcl : (((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map
          fun g => List.ofFn fun j => (g j).val).bind cont) true ≤
        ((rawSharesPMF desc threshold n).bind cont) true +
          (((threshold - 1 : ℕ) : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) := by
      simpa [rawSharesPMF, ENNReal.coe_div (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))] using
        ((closeTo_uniform_replicate_sampleModNat w hp' hq' (threshold - 1)).bind_left cont) {true}
    rw [PMF.bind_comm]
    refine hcl.trans ((add_le_add (bind_apply_le_mul_add_on_support _ true fun rawShares hrs =>
      rawSharesCont_le_unitInv qC qD w n keyBound hp' hq' (hkey desc hdesc) A hq hval
        hC'_nodup hC'_lt hC'_len (fun _ hc => List.mem_append_left _ hc) rawShares hrs)
      le_rfl).trans_eq ?_)
    rw [add_assoc, ← mul_div_assoc, ← ENNReal.add_div]
    congr 2
    dsimp only [qMax]
    push_cast
    ring
  · have hvc : validCoalition parties threshold rawC.indices = false :=
      Bool.eq_false_iff.mpr fun h => hval ((validCoalition_eq_true_iff ..).mp h)
    simp only [hvc, Bool.not_false, ↓reduceIte, pmf_norm, PMF.pure_apply, Bool.true_eq_false,
      zero_le]

end Cslib.Crypto.ThresholdRSA
