/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Scheme
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# One-more unforgeability of FDH Chaum blind RSA in the random oracle model

This module formalizes asymptotic one-more unforgeability (`OMUFSecure`, following the one-more
unforgeability notion of `[PointchevalStern2000]`) of Full-Domain-Hash Chaum blind RSA over
`(ZMod N)ˣ` in the random oracle model, and proves that it follows from a uniform strict
oracle-PPT chosen-target one-more RSA inversion assumption (`OMRSAHard`), following the RSA-CTI
problem and Chaum blind RSA security reduction of Bellare–Namprempre–Pointcheval–Semanko
(FC 2001 / J. Cryptology 2003; not in `references.bib`).

* **Chosen-target one-more RSA (`OMRSAHard`):** an oracle-PPT adversary `B` receiving `(1ⁿ, pk)`
  with access to a uniform unit target oracle `(ZMod N)ˣ` (channel `false`) and an RSA inversion
  oracle `(· ^ d mod N)` (channel `true`) outputs `k` distinct-index `(targetIndex, root)` claims
  verifying under `pk` after making strictly fewer than `k` inversion queries.
* **Chaum blind RSA one-more unforgeability (`OMUFSecure`):** an oracle-PPT adversary `A` receiving
  `(1ⁿ, pk)` with access to a blind-signing oracle (channel `false`) and a full-domain random
  oracle `H : List Bool → (ZMod N)ˣ` (channel `true`) outputs `k` distinct-message `Claim`s
  verifying against `H` after making strictly fewer than `k` blind-signing queries.
* **Certified uniform reduction (`omufToOMRSA`):** `omufToOMRSA A` simulates `H` on cache misses
  using `OMRSA`'s target oracle via `Cslib.memoize`, forwards blind-signing queries to `OMRSA`'s
  inversion oracle, lazily resolves any unqueried claim messages, and maps each claim to its
  chronological target index. It carries a direct `IsOraclePPT` certificate
  (`isOraclePPT_omufToOMRSA`) and exact zero-loss reduction bound (`succProbability_omufGame_le`).

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.OMRSAClaim`, `Cslib.Crypto.ChaumBlindRSA.encOMRSAClaim`:
  target-index/root claim and its canonical binary encoding.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAAdversary`, `Cslib.Crypto.ChaumBlindRSA.omrsaGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMRSAHard`: one-more RSA adversary, game, and assumption.
* `Cslib.Crypto.ChaumBlindRSA.OMUFAdversary`, `Cslib.Crypto.ChaumBlindRSA.omufGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMUFSecure`: FDH-ROM one-more unforgeability adversary, game, and
  security predicate.
* `Cslib.Crypto.ChaumBlindRSA.omufToOMRSA`: certified uniform strict oracle-PPT reduction.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.isOraclePPT_omufToOMRSA`: `omufToOMRSA A` is strict oracle-PPT
  whenever `A` is.
* `Cslib.Crypto.ChaumBlindRSA.isQueryBounded_omufToOMRSA`: query-and-claim-count bound `q + m`
  for `omufToOMRSA A`.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_le`: per-parameter bound
  `Pr[omufGame gen A n] ≤ Pr[omrsaGame gen (omufToOMRSA A) n]`.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAHard.omufSecure`: `OMRSAHard gen → OMUFSecure gen`.

## References

* `[PointchevalStern2000]`, D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures
  and Blind Signatures*, J. Cryptology 13(3), 2000 (one-more unforgeability notion).
* M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, *The One-More-RSA-Inversion Problems and
  the Security of Chaum's Blind Signature Scheme*, J. Cryptology 16(3), 2003 (FC 2001) (RSA-CTI
  assumption and Chaum blind RSA reduction; not in `references.bib`, primary locators not
  consulted).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2 (`RSAUnitOneWay`, p. 416).
-/

public section

namespace Cslib.Crypto.ChaumBlindRSA

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- A claim `(targetIndex, root)` output in the one-more RSA inversion game, pairing a
chronological `0`-based index into the issued target log with a candidate `e`-th root modulo `N`.
-/
structure OMRSAClaim where
  /-- Chronological `0`-based index of the challenged target in the issued target log. -/
  targetIndex : ℕ
  /-- Candidate `e`-th root modulo `N`. -/
  root : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of an `OMRSAClaim`. -/
enc_structure encOMRSAClaim : OMRSAClaim where
  targetIndex : encNat, root : encNat

/-- Adaptive word-level adversary for the chosen-target one-more RSA inversion game: channel
`false` requests a fresh uniform unit target modulo `N`; channel `true` queries `(· ^ d mod N)`. -/
abbrev OMRSAAdversary := ℕ → List Bool → FunctionOracleComp Bool (List OMRSAClaim)

/-- Adaptive word-level adversary for Chaum blind RSA one-more unforgeability in the FDH random
oracle model: channel `false` queries the blind-signing oracle; channel `true` queries the random
oracle `H : List Bool → (ZMod N)ˣ`. -/
abbrev OMUFAdversary := ℕ → List Bool → FunctionOracleComp Bool (List Claim)

/-- Uniform unit residue sampler modulo `desc.modulus` in `[0, N)`. -/
@[expose] noncomputable def sampleUnitResidue (desc : RSADesc) : PMF ℕ :=
  (fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ)) <$>
    PMF.uniformOfFintype (ZMod desc.modulus)ˣ

theorem mem_support_sampleUnitResidue {desc : RSADesc} {y : ℕ}
    (hy : y ∈ (sampleUnitResidue desc).support) :
    y < desc.modulus ∧ Nat.Coprime y desc.modulus := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact ⟨(desc.unitResidue u).isLt, ZMod.val_coe_unit_coprime u⟩

/-- Deterministic word-level blind-signing / RSA inversion answer: if `arg` is a canonical unit
word modulo `desc.modulus`, returns `encNat (blindSign (signingKeyOfDesc desc) z)`, else `[]`. -/
@[expose] def signWordAnswer (desc : RSADesc) (arg : List Bool) : List Bool :=
  if isCanonicalUnitWord desc.modulus arg then
    encNat (blindSign (signingKeyOfDesc desc) (Decoder.nat.decode arg))
  else []

/-! ### Chosen-target one-more RSA inversion (`OMRSAHard`) -/

/-- Stateful PMF oracle for `omrsaExperiment`: channel `false` appends a fresh uniform unit target
to the chronological target log (`List ℕ`); channel `true` increments the inversion counter and
returns `signWordAnswer desc arg`. -/
@[expose] noncomputable def omrsaOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List ℕ × ℕ) PMF (List Bool)
  | (false, _) => fun st => do
      let y ← sampleUnitResidue desc
      PMF.pure (encNat y, (st.1 ++ [y], st.2))
  | (true, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))

/-- Winning condition for the chosen-target one-more RSA game: all claimed `targetIndex` values are
pairwise distinct, strictly more claims are output than inversion queries made, and every claim
verifies under `pk` against the corresponding target challenge. -/
@[expose] def omrsaAccept (pk : RSAPublicKey) (targets : List ℕ) (invCount : ℕ)
    (claims : List OMRSAClaim) : Bool :=
  decide ((claims.map OMRSAClaim.targetIndex).Nodup ∧ invCount < claims.length) &&
    claims.all fun c =>
      match targets[c.targetIndex]? with
      | some y => verify pk y c.root
      | none => false

/-- Single-instance chosen-target one-more RSA inversion experiment for `desc : RSADesc`. -/
@[expose] noncomputable def omrsaExperiment (desc : RSADesc) (B : OMRSAAdversary) (n : ℕ) : Game :=
  do
    let (claims, targets, invCount) ←
      ProbOracleComp.runWith (omrsaOracle desc) (B n (encRSAPublicKey desc.publicKey)) ([], 0)
    PMF.pure (omrsaAccept desc.publicKey targets invCount claims)

/-- Asymptotic chosen-target one-more RSA inversion game for RSA key generator `gen`. -/
@[expose] noncomputable def omrsaGame (gen : RSAGen) (B : OMRSAAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omrsaExperiment desc B n

/-- **Uniform chosen-target one-more RSA inversion assumption (`OMRSAHard`)**, novel to this
library: for RSA key generator `gen`, every uniform strict oracle-PPT adversary `B` querying a
fresh uniform unit target oracle (`false`) and an RSA inversion oracle `(· ^ d mod N)` (`true`)
outputs strictly more verified `(targetIndex, root)` pairs with distinct target indices than
inversion queries made with only negligible probability.

Formalizes a uniform strict oracle-PPT counterpart of the chosen-target one-more RSA inversion
(RSA-CTI) problem of Bellare–Namprempre–Pointcheval–Semanko (FC 2001 / J. Cryptology 2003; not in
`references.bib`) over an arbitrary `RSAGen`. Compared to standard `[BonehShoup2023]`
`RSAUnitOneWay` (§10.6.2, p. 416), `OMRSAHard` is strictly stronger, granting both adaptive uniform
unit target generation and adaptive RSA inversion queries (formal implication to `RSAUnitOneWay` is
not yet formalized here).

**Plausibility:** For standard large-prime RSA key generators with `e > 1`, target challenges are
independent uniform units in `(ZMod N)ˣ`; although RSA is multiplicatively homomorphic, no known
polynomial-time algorithm without factoring `N` can exploit `q` adaptive inversion queries to
extract `q + 1` distinct `e`-th roots of independently sampled random targets. The assumption fails
on degenerate generators such as fixed keys or `e = 1` (witnessed by `not_omrsaHard_const` and
`not_omrsaHard_const_eOne` in `ChaumBlindRSASecurity.lean`). -/
@[expose] def OMRSAHard (gen : RSAGen) : Prop :=
  ∀ B : OMRSAAdversary, IsOraclePPT (encList encOMRSAClaim) B →
    Negligible fun n => Game.succProbability (omrsaGame gen B n)

/-! ### FDH-ROM Chaum blind RSA one-more unforgeability (`OMUFSecure`) -/

/-- Stateful PMF oracle for `omufExperiment`: channel `false` increments the blind-signing counter
and returns `signWordAnswer desc arg`; channel `true` lazily samples a uniform unit digest in
`(ZMod N)ˣ` per distinct message word in `cache` and returns `encNat y`. -/
@[expose] noncomputable def omufOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List (List Bool × ℕ) × ℕ) PMF (List Bool)
  | (false, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))
  | (true, msg) => fun st => do
      let res ← memoize (fun _ => sampleUnitResidue desc) msg st.1
      PMF.pure (encNat res.1, (res.2, st.2))

/-- Lazily evaluate the random oracle along `claims`, returning `true` iff every `(c.message,
c.signature)` verifies under `desc.publicKey` against the shared random oracle cache. -/
@[expose] noncomputable def omufVerifyClaims (desc : RSADesc) :
    List Claim → StateT (List (List Bool × ℕ)) PMF Bool
  | [] => fun cache => PMF.pure (true, cache)
  | c :: cs => fun cache => do
      let res ← memoize (fun _ => sampleUnitResidue desc) c.message cache
      let rest ← omufVerifyClaims desc cs res.2
      PMF.pure (verify desc.publicKey res.1 c.signature && rest.1, rest.2)

/-- Single-instance FDH-ROM Chaum blind RSA one-more unforgeability experiment for
`desc : RSADesc`. -/
@[expose] noncomputable def omufExperiment (desc : RSADesc) (A : OMUFAdversary) (n : ℕ) : Game := do
  let (claims, cache, signCount) ←
    ProbOracleComp.runWith (omufOracle desc) (A n (encRSAPublicKey desc.publicKey)) ([], 0)
  if (claims.map Claim.message).Nodup ∧ signCount < claims.length then
    (Prod.fst <$> omufVerifyClaims desc claims cache)
  else
    PMF.pure false

/-- Asymptotic FDH-ROM Chaum blind RSA one-more unforgeability game for RSA key generator
`gen`. -/
@[expose] noncomputable def omufGame (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omufExperiment desc A n

/-- Uniform strict oracle-PPT one-more unforgeability (`OMUFSecure`) of FDH Chaum blind RSA over
`(ZMod N)ˣ` against adaptive blind-signing and random-oracle adversaries. -/
@[expose] def OMUFSecure (gen : RSAGen) : Prop :=
  ∀ A : OMUFAdversary, IsOraclePPT (encList encClaim) A →
    Negligible fun n => Game.succProbability (omufGame gen A n)

/-! ### Certified reduction from `OMUF` to `OMRSA` -/

private abbrev SimCache := List (List Bool × List Bool)

private def simStep (caller : ℕ × List Bool) (req : Bool × List Bool) (cache : SimCache) :
    FunctionOracleComp Bool (List Bool × SimCache) :=
  if !req.1 then do
    let reply ← List.take caller.2.length <$> ProbOracleComp.query (true, req.2)
    pure (reply, cache)
  else
    memoize (fun _ => List.take caller.2.length <$> ProbOracleComp.query (false, [])) req.2 cache

private def resolveStep (caller : ℕ × List Bool) (st : List Claim × SimCache) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  if st.1.isEmpty then
    pure ([], st.2)
  else do
    let (_, cache') ← simStep caller (true, (st.1.headD ⟨[], 0⟩).message) st.2
    pure (st.1.tail, cache')

private def runSimPhase (A : OMUFAdversary) (caller : ℕ × List Bool) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (simStep caller))
    (A caller.1 caller.2)).run []

private def resolveClaimsPhase (caller : ℕ × List Bool) (init : List Claim × SimCache) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  OracleComp.iterate init.1.length (resolveStep caller) init

/-- Certified reduction turning an FDH-ROM Chaum blind RSA adversary `A` into a chosen-target
one-more RSA adversary `omufToOMRSA A`: simulates random-oracle calls with cached draws from
OMRSA's target oracle via `Cslib.memoize`, forwards blind-signing calls to OMRSA's inversion
oracle, lazily resolves any unqueried claim messages, and maps each claim message to its
chronological target index. -/
def omufToOMRSA (A : OMUFAdversary) : OMRSAAdversary := fun n pkBits => do
  let res ← runSimPhase A (n, pkBits)
  let resolved ← resolveClaimsPhase (n, pkBits) res
  let keys := resolved.2.reverse.map Prod.fst
  return res.1.map fun c => ⟨keys.idxOf c.message, c.signature⟩

/-! ### Uniform strict oracle-PPT certificate for `omufToOMRSA` -/

private theorem isOraclePPTOn_simStep :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encMemoCache encBits encBits))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p => simStep p.1 p.2.1 p.2.2) := by
  realize_ppt [simStep]

private theorem simStep_bounds (caller : ℕ × List Bool) (req : Bool × List Bool)
    (cache : SimCache) (hcache : ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (res : List Bool × SimCache) (hres : res ∈ OracleComp.support (simStep caller req cache)) :
    (∀ e ∈ res.2, e.2.length ≤ caller.2.length) ∧
      res.1.length ≤ 4 * req.2.length + 2 * caller.2.length + 3 ∧
      (encMemoCache encBits encBits res.2).length ≤
        (encMemoCache encBits encBits cache).length +
          (4 * req.2.length + 2 * caller.2.length + 3) := by
  unfold simStep at hres
  split_ifs at hres
  · supp_cases hres
    exact ⟨hcache, (List.length_take_le _ _).trans (by omega), Nat.le_add_right _ _⟩
  · obtain ⟨hv, hcache', hgrow⟩ := ProbOracleComp.memoize_call_size_le encBits encBits _
      req.2 cache caller.2.length hcache
      (fun _ hv => by
        supp_cases hv
        exact List.length_take_le _ _)
      hres
    exact ⟨hcache', hv.trans (by omega), by simpa [encMemoCache, Nat.add_assoc] using hgrow⟩

private theorem isOraclePPTOn_runSimPhase {A : OMUFAdversary}
    (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encList encClaim) (encMemoCache encBits encBits)) (runSimPhase A) :=
  (hA.run_interpret_preprocess_open (operationEncoding := encBool)
    (stateEncoding := encMemoCache encBits encBits) (handler := simStep)
    (resources := fun caller reqWord => 4 * reqWord.length + 2 * caller.2.length + 3)
    ComputableInPolyTime.id' isOraclePPTOn_simStep (ComputableInPolyTime.const [])
    (fun caller cache => ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (fun _ _ h => absurd h List.not_mem_nil) (by realize_ppt) simStep_bounds).of_eq fun _ => rfl

private theorem isOraclePPTOn_resolveStep :
    IsOraclePPTOn
      (encProd
        (encProd (encProd encUnary encBits)
          (encProd (encList encClaim) (encMemoCache encBits encBits)))
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun pair => resolveStep pair.1.1 pair.2) := by
  have _ : ComputableInPolyTime (fun q : List Claim => q.headD ⟨[], 0⟩)
      (encList encClaim) encClaim :=
    ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (by realize_ppt)
  realize_ppt [resolveStep, simStep]

private theorem resolveStep_growth (p : (ℕ × List Bool) × (List Claim × SimCache))
    (st next : List Claim × SimCache) (hnext : next ∈ OracleComp.support (resolveStep p.1 st)) :
    (encProd (encList encClaim) (encMemoCache encBits encBits) next).length ≤
      (encProd (encList encClaim) (encMemoCache encBits encBits) st).length +
        (2 * p.1.2.length + 3) := by
  rcases st with ⟨_ | ⟨c, cs⟩, cache⟩
  · simp only [resolveStep, List.isEmpty_nil, ↓reduceIte] at hnext
    supp_cases hnext
    exact Nat.le_add_right _ _
  · simp only [resolveStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, simStep, Bool.not_true] at hnext
    supp_cases hnext with ⟨res, hres, rfl⟩
    rcases ProbOracleComp.mem_support_memoize _ c.message cache hres with
      ⟨_, heq⟩ | ⟨_, hv, heq⟩
    · rw [heq]
      enc_len [encClaim_apply, encMemoCache]
    · supp_cases hv with ⟨raw0, -, htakeEq⟩
      have := List.length_take_le p.1.2.length raw0
      rw [heq, ← htakeEq]
      enc_len [encClaim_apply, encMemoCache]

private theorem isOraclePPTOn_resolveClaimsPhase :
    IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun p => resolveClaimsPhase p.1 p.2) :=
  IsOraclePPTOn.iterateWith_of_bounded_growth (by fun_prop) (by fun_prop)
    isOraclePPTOn_resolveStep
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [one_mul, pow_one]
      enc_len [encMemoCache])
    resolveStep_growth

/-- `omufToOMRSA A` is uniform strict oracle-PPT whenever `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_omufToOMRSA {A : OMUFAdversary} (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPT (encList encOMRSAClaim) (omufToOMRSA A) := by
  have _ := isOraclePPTOn_runSimPhase hA
  have _ := isOraclePPTOn_resolveClaimsPhase
  have _ : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.idxOf p.2)
      (encProd (encList encBits) encBits) encNat := by
    rw [show (fun p : List (List Bool) × List Bool => p.1.idxOf p.2) =
        fun p => @List.idxOf (List Bool) instBEqOfDecidableEq p.2 p.1 from
      funext fun p => List.idxOf_beq_congr inferInstance instBEqOfDecidableEq p.2 p.1]
    exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.idxOf encBits)
  realize_ppt [omufToOMRSA]

private theorem isQueryBounded_simStep (caller : ℕ × List Bool) (req : Bool × List Bool)
    (cache : SimCache) : ProbOracleComp.IsQueryBounded (simStep caller req cache) 1 := by
  rcases req with ⟨_ | _, arg⟩
  · exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
  · unfold simStep memoize
    cases cache.lookup arg with
    | some _ => exact .pure _ 1
    | none => exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- Exact query-and-claim-count bound for `omufToOMRSA`: if `A n pkBits` makes at most `q` oracle
queries and returns claim lists of length at most `m`, then `omufToOMRSA A n pkBits` makes at most
`q + m` external queries. -/
theorem isQueryBounded_omufToOMRSA {A : OMUFAdversary} {n : ℕ} {pkBits : List Bool} {q m : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (A n pkBits) q)
    (hm : ∀ claims ∈ OracleComp.support (A n pkBits), claims.length ≤ m) :
    ProbOracleComp.IsQueryBounded (omufToOMRSA A n pkBits) (q + m) := by
  have hfst : ∀ {p : FunctionOracleComp Bool (List Claim)} {cache res},
      res ∈ ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (simStep (n, pkBits))) p).run cache).support → res.1 ∈ p.support := by
    intro p
    induction p using OracleComp.induction with
    | pure _ =>
      intro _ _ h
      supp_cases h [interp_norm]
      rfl
    | query_bind req _ ih =>
      rintro _ _ h
      rcases req with _ | _ <;>
        (supp_cases h [interp_norm, PFunctor.FreeM.bind_eq_bind] with ⟨⟨a, _⟩, _, hrest⟩) <;>
        exact OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨a, by simp, ih a hrest⟩
  exact OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.IsCostBounded.run_interpret (fun op s => isQueryBounded_simStep _ op s) hq [])
    fun res hres => ((OracleComp.IsCostBounded.iterate (c := 1) (fun st => by
      unfold resolveStep
      split_ifs
      · exact .pure _ 1
      · exact (isQueryBounded_simStep (n, pkBits) _ st.2).bind_pure) res.1.length res).mono
      (by simpa only [mul_one] using hm res.1 (hfst hres))).bind_pure

/-! ### Exact lockstep correspondence between `omufGame` and `omrsaGame` -/

private noncomputable def omrsaSimOracle (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) : PMF (List Bool × SimCache × (List ℕ × ℕ)) :=
  (ProbOracleComp.runWith (omrsaOracle desc)
    (simStep (n, encRSAPublicKey desc.publicKey) q st.1) st.2).map fun x =>
      (x.1.1, x.1.2, x.2)

private def simRel (desc : RSADesc) (st : SimCache × (List ℕ × ℕ)) : Prop :=
  (st.1.map Prod.fst).Nodup ∧
    (∀ e ∈ st.1, ∃ y < desc.modulus, Nat.Coprime y desc.modulus ∧ e.2 = encNat y) ∧
    st.1.reverse.map (fun e => Decoder.nat.decode e.2) = st.2.1

private def reprState (st : SimCache × (List ℕ × ℕ)) : List (List Bool × ℕ) × ℕ :=
  (st.1.map fun e => (e.1, Decoder.nat.decode e.2), st.2.2)

private theorem simStep_preserves_simRel (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) (a : List Bool)
    (st' : SimCache × (List ℕ × ℕ))
    (hst' : (a, st') ∈ (omrsaSimOracle desc n q st).support) :
    simRel desc st' := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨_ | _, arg⟩
  · supp_cases hst' [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, omrsaOracle,
      runWith_norm, pmf_norm]
    exact hs
  · cases hlook : cache.lookup arg with
    | some _ =>
      supp_cases hst' [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        memoize, hlook, runWith_norm, pmf_norm]
      exact hs
    | none =>
      supp_cases hst' [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        memoize, hlook, omrsaOracle, runWith_norm, pmf_norm] with ⟨y, hy, -, rfl⟩
      obtain ⟨hyLt, hyCop⟩ := mem_support_sampleUnitResidue hy
      rw [List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyLt)]
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hs.1⟩, fun e he => ?_,
        by simp only [List.reverse_cons, List.map_append, List.map_singleton,
          Decoder.nat.decode_enc, hs.2.2]⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact absurd rfl (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlook e he))
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨y, hyLt, hyCop, rfl⟩
        · exact hs.2.1 e he

private theorem omrsaSimOracle_commutes (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) :
    (omrsaSimOracle desc n q st).map (fun (a, s') => (a, reprState s')) =
      omufOracle desc q (reprState st) := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨_ | _, arg⟩
  · have htake : (signWordAnswer desc arg).take (encRSAPublicKey desc.publicKey).length =
        signWordAnswer desc arg :=
      List.take_of_length_le (by
        unfold signWordAnswer
        split_ifs
        · exact length_encNat_le_encRSAPublicKey desc.publicKey (Nat.mod_lt _ desc.modulus_pos)
        · exact Nat.zero_le _)
    simp only [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, omrsaOracle, omufOracle,
      reprState, runWith_norm, pmf_norm, htake]
  · cases hlook : cache.lookup arg with
    | some w =>
      obtain ⟨y, -, -, rfl⟩ := hs.2.1 (arg, w) (List.mem_of_lookup_eq_some hlook)
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, omufOracle,
        reprState, memoize, List.lookup_map_snd, hlook, Option.map_some, Decoder.nat.decode_enc,
        runWith_norm, pmf_norm]
    | none =>
      simp only [omrsaSimOracle, simStep, memoize, hlook, List.lookup_map_snd, Option.map_none,
        omrsaOracle, omufOracle, reprState, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        runWith_norm, pmf_norm]
      refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
      simp only [List.take_of_length_le
        (length_encNat_le_encRSAPublicKey desc.publicKey (mem_support_sampleUnitResidue hy).1),
        List.map_cons, Decoder.nat.decode_enc]

private theorem omrsaAccept_of_simRel (desc : RSADesc) (claims : List Claim)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hdone : ∀ c ∈ claims, ∃ y, (reprState st).1.lookup c.message = some y ∧
      verify desc.publicKey y c.signature = true)
    (hnodup : (claims.map Claim.message).Nodup) (hlt : st.2.2 < claims.length) :
    omrsaAccept desc.publicKey st.2.1 st.2.2
      (claims.map fun c => ⟨(st.1.reverse.map Prod.fst).idxOf c.message, c.signature⟩) = true := by
  have hmem {c} (hc : c ∈ claims) : c.message ∈ st.1.reverse.map Prod.fst := by
    obtain ⟨_, hly, -⟩ := hdone c hc
    obtain ⟨e, he, hEq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some hly)
    exact List.mem_map.mpr ⟨e, List.mem_reverse.mpr he, (Prod.mk.inj hEq).1⟩
  simp only [omrsaAccept, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.map_map,
    Function.comp_def, hlt, and_true, List.all_map, List.all_eq_true]
  refine ⟨(by
    simpa only [List.map_map, Function.comp_def] using
      hnodup.map_on (f := (st.1.reverse.map Prod.fst).idxOf) fun _ ha _ _ h => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact (List.idxOf_inj (hmem hc)).mp h), fun c hc => ?_⟩
  obtain ⟨y, hly, hver⟩ := hdone c hc
  obtain ⟨e, he, hEq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some hly)
  have hltM := List.idxOf_lt_length_of_mem (hmem hc)
  have hlt' : (st.1.reverse.map Prod.fst).idxOf c.message < st.1.reverse.length := by
    simpa only [List.length_map] using hltM
  have heq_e := List.inj_on_of_nodup_map hs.1 (List.mem_reverse.mp (List.getElem_mem hlt')) he
    (by simpa only [List.getElem_map, (Prod.mk.inj hEq).1] using List.getElem_idxOf hltM)
  rwa [← hs.2.2, List.getElem?_eq_getElem (by simpa only [List.length_map] using hlt'),
    List.getElem_map, heq_e, (Prod.mk.inj hEq).2]

private theorem resolveClaimsPhase_mono (desc : RSADesc) (n : ℕ) (claims : List Claim)
    (hnodup : (claims.map Claim.message).Nodup)
    (cs : List Claim) (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hdone : ∀ d ∈ claims, d ∈ cs ∨
      ∃ y, (reprState st).1.lookup d.message = some y ∧ verify desc.publicKey y d.signature = true)
    (hlt : st.2.2 < claims.length) :
    ((omufVerifyClaims desc cs (reprState st).1).map Prod.fst) true ≤
      ((ProbOracleComp.runWith (omrsaOracle desc)
        (resolveClaimsPhase (n, encRSAPublicKey desc.publicKey) (cs, st.1)) st.2).map
        fun ((_, c'), (t', inv')) =>
          omrsaAccept desc.publicKey t' inv'
            (claims.map fun c => ⟨(c'.reverse.map Prod.fst).idxOf c.message, c.signature⟩))
      true := by
  let run (qs : List Claim) (s : SimCache × (List ℕ × ℕ)) :=
    (ProbOracleComp.runWith (omrsaOracle desc)
      (resolveClaimsPhase (n, encRSAPublicKey desc.publicKey) (qs, s.1)) s.2).map fun x =>
        omrsaAccept desc.publicKey x.2.1 x.2.2
          (claims.map fun d : Claim => ⟨(x.1.2.reverse.map Prod.fst).idxOf d.message, d.signature⟩)
  change _ ≤ (run cs st) true
  induction cs generalizing st with
  | nil =>
    simp only [run, resolveClaimsPhase, List.length_nil, OracleComp.iterate_zero,
      omufVerifyClaims, runWith_norm, pmf_norm, PMF.pure_apply,
      omrsaAccept_of_simRel desc claims st hs
        (fun d hd => (hdone d hd).resolve_left List.not_mem_nil) hnodup hlt,
      ↓reduceIte, le_refl]
  | cons c cs ih =>
    have hcomm := omrsaSimOracle_commutes desc n (true, c.message) st hs
    have hL : (omufVerifyClaims desc (c :: cs) (reprState st).1).map Prod.fst =
        (omufOracle desc (true, c.message) (reprState st)).bind fun x =>
          (omufVerifyClaims desc cs x.2.1).map fun rest =>
            verify desc.publicKey (Decoder.nat.decode x.1) c.signature && rest.1 := by
      simp only [omufVerifyClaims, omufOracle, PMF.map, pmf_norm, Decoder.nat.decode_enc]
    rw [hL, ← hcomm, PMF.bind_map, show run (c :: cs) st =
        (omrsaSimOracle desc n (true, c.message) st).bind (fun x => run cs x.2) by
      simp [run, resolveClaimsPhase, omrsaSimOracle, resolveStep, OracleComp.iterate_succ_bind,
        runWith_norm, pmf_norm]]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨a, st'⟩ hst' => ?_
    have hsupp : (a, reprState st') ∈ (omufOracle desc (true, c.message) (reprState st)).support :=
      hcomm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, st'), hst', rfl⟩
    supp_cases hsupp [omufOracle] with ⟨⟨y, c₁⟩, hyc, hEq⟩
    obtain ⟨rfl, hc₁, hinv⟩ : a = encNat y ∧ (reprState st').1 = c₁ ∧ st'.2.2 = st.2.2 := by
      simpa [reprState, Prod.ext_iff, eq_comm] using hEq
    have ⟨hlk_c, hlk_mono, _⟩ :=
      RandomOracle.mem_support_memoize_lookup (fun _ => sampleUnitResidue desc) c.message hyc
    dsimp only [Function.comp_apply]
    rw [Decoder.nat.decode_enc]
    cases hver : verify desc.publicKey y c.signature with
    | false => simp
    | true =>
      simpa only [Bool.true_and] using
        ih st' (simStep_preserves_simRel desc n (true, c.message) st hs _ st' hst')
          (fun d hd => (hdone d hd).elim
            (fun hdc => (List.mem_cons.mp hdc).elim
              (fun h => Or.inr ⟨y, h ▸ hc₁.symm ▸ hlk_c, h ▸ hver⟩) Or.inl)
            (fun ⟨z, hz, hv⟩ => Or.inr ⟨z, hc₁.symm ▸ hlk_mono d.message z hz, hv⟩))
          (hinv.symm ▸ hlt)

/-- **Per-parameter one-more security reduction bound:** at every security parameter `n`, the
success probability of `A` in `omufGame` is at most that of `omufToOMRSA A` in `omrsaGame`. -/
theorem succProbability_omufGame_le (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) :
    Game.succProbability (omufGame gen A n) ≤
      Game.succProbability (omrsaGame gen (omufToOMRSA A) n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    (Probability.PMF.bind_apply_mono_on_support (gen n) true fun desc _ => ?_)
  have hsim0 : simRel desc ([], ([], 0)) :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
  have hmap := ProbOracleComp.runWith_map_state_of_invariant (omrsaSimOracle desc n)
    (omufOracle desc) reprState (simRel desc) (simStep_preserves_simRel desc n)
    (omrsaSimOracle_commutes desc n) (A n (encRSAPublicKey desc.publicKey)) ([], ([], 0)) hsim0
  simp only [omufExperiment, omrsaExperiment, omufToOMRSA, runSimPhase, runWith_norm, pmf_norm]
  rw [← (by simpa [reprState] using hmap : _ = ProbOracleComp.runWith (omufOracle desc) _ ([], 0))]
  simp only [pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨claims, st⟩ hst => ?_
  split_ifs with hcond
  · exact resolveClaimsPhase_mono desc n claims hcond.1 claims st
      (ProbOracleComp.runWith_invariant (omrsaSimOracle desc n) (simRel desc)
        (simStep_preserves_simRel desc n) (A n (encRSAPublicKey desc.publicKey)) ([], ([], 0))
        hsim0 claims st hst) (fun _ => Or.inl) hcond.2
  · simp

/-- Chosen-target one-more RSA inversion hardness (`OMRSAHard`) implies adaptive one-more
unforgeability (`OMUFSecure`) of FDH Chaum blind RSA in the random oracle model. -/
theorem OMRSAHard.omufSecure {gen : RSAGen} (h : OMRSAHard gen) : OMUFSecure gen :=
  fun A hA =>
    negligible_of_le (h (omufToOMRSA A) (isOraclePPT_omufToOMRSA hA))
      (succProbability_omufGame_le gen A)

end Cslib.Crypto.ChaumBlindRSA
