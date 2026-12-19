/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and SUF/EUF separation for word-RO signatures

This module complements `CslibFrontier.Crypto.Computational.Signature.WordRandomOracle` with:

* `succWithin_wordEufCmaGame_of_wordSufCmaGame`: concrete `Game.SuccWithin` transfer showing that
  concrete strong unforgeability (`wordSufCmaGame`) implies concrete existential unforgeability
  (`wordEufCmaGame`) for any resource predicate `Within` and error surface `ε`.
* `tweakForger`: an explicit 1-signing-query malleability forger that queries `msg n` on the
  signing channel (reading up to `replyBound n` bits) and outputs `(msg n, tweak n pk sig)`. It
  unconditionally gives `wordEufCmaGame = PMF.pure false` while achieving `wordSufCmaGame =
  PMF.pure true` whenever `tweak` yields a distinct accepting signature from the signing call's
  fresh-cache execution, giving both concrete (`Game.SuccWithin`) and asymptotic (`¬ SUFCMA`)
  separations.
* `concreteRawProg` and `concreteForkRun`: shared concrete query-capped fork-pass runner backed by
  `MultiTapePTM.runCoins`, together with its `concreteCoinForger` factorization
  (`concreteCoinForger_forge_eq_interpret_concreteRawProg`), query bound
  (`isQueryBounded_concreteRawProg`), uniform strict PPT certificate (`isPPTOn_concreteForkRun`),
  and program-level interpretation equality (`concreteForkRun_eq_run_interpret`) used across
  concrete ROM forking signature reductions.

## Main definitions

* `Cslib.Crypto.Protocols.ROMSignature.tweakForger`: 1-signing-query signature-tweaking
  word forger.
* `Cslib.Crypto.Protocols.ROMSignature.concreteRawProg`: length-guarded, query-capped raw-word
  oracle computation matching `concreteCoinForger`.
* `Cslib.Crypto.Protocols.ROMSignature.concreteForkRun`: length-guarded concrete fork-pass runner
  backed by `MultiTapePTM.runCoins`.

## Main results

* `Cslib.Crypto.Protocols.ROMSignature.succWithin_wordEufCmaGame_of_wordSufCmaGame`: concrete
  `wordSufCmaGame` security implies concrete `wordEufCmaGame` security.
* `Cslib.Crypto.Protocols.ROMSignature.withinAllQueries_tweakForger`: `tweakForger` makes at most
  `1` external query on every public key.
* `Cslib.Crypto.Protocols.ROMSignature.isOraclePPT_tweakForger`: `tweakForger` is uniformly
  strict oracle PPT when `replyBound`, `msg`, and `tweak` are polynomial-time computable.
* `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_tweakForger`: `tweakForger` always loses
  `wordEufCmaGame` (`PMF.pure false`).
* `Cslib.Crypto.Protocols.ROMSignature.wordSufCmaGame_tweakForger_eq_one`: `tweakForger` wins
  `wordSufCmaGame` with probability `1` (`PMF.pure true`) under verifiable distinct signature
  tweaking.
* `Cslib.Crypto.Protocols.ROMSignature.not_succWithin_wordSufCmaGame_of_malleable`: concrete
  `Game.SuccWithin` SUF-CMA refutation for any resource predicate satisfied by `tweakForger` and
  bound strictly below `1`.
* `Cslib.Crypto.Protocols.ROMSignature.not_sufCma_of_malleable`: asymptotic `¬ SUFCMA` separation
  from frequently malleable signatures.
* `Cslib.Crypto.Protocols.ROMSignature.concreteCoinForger_forge_eq_interpret_concreteRawProg`,
  `Cslib.Crypto.Protocols.ROMSignature.isQueryBounded_concreteRawProg`: `concreteCoinForger`
  factorization through `concreteRawProg` and unconditional `q`-query bound.
* `Cslib.Crypto.Protocols.ROMSignature.isPPTOn_concreteForkRun`: uniform strict PPT certificate
  for `concreteForkRun` under invariant-preserving polynomial state growth.
* `Cslib.Crypto.Protocols.ROMSignature.concreteForkRun_eq_run_interpret`: program equality
  identifying `concreteForkRun` with uncapped interpretation of `concreteRawProg`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Games 13.1–13.2 and Definitions 13.2–13.3.
-/

public section

namespace Cslib.Crypto.Protocols.ROMSignature

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete SUF-CMA to EUF-CMA implication -/

/-- Concrete SUF-CMA security implies concrete EUF-CMA security for any resource predicate `Within`
and concrete error bound `ε`: every EUF-CMA forgery is already a fresh-pair SUF-CMA forgery. -/
theorem succWithin_wordEufCmaGame_of_wordSufCmaGame {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type} {Resource : Type*}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsuf : Game.SuccWithin
      (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε) :
    Game.SuccWithin
      (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε :=
  fun n r forger hw =>
    (succProbability_wordEufCmaGame_le_wordSufCmaGame (digestEncoding n) (scheme n)
      (forger n)).trans (hsuf n r forger hw)

/-! ### 1-query SUF-CMA vs. EUF-CMA separation witness -/

/-- A 1-signing-query word forger that requests a signature on `msg n` (reading up to
`replyBound n` bits) and outputs the tweaked candidate `(msg n, tweak n pk sig)`. It makes `1`
signing query and `0` hash queries. -/
@[expose] def tweakForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query (false, msg n)
    return (msg n, tweak n pk sig)

/-- `tweakForger` makes at most `1` external query on every public key (`Game.WithinAllQueries`). -/
theorem withinAllQueries_tweakForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (tweakForger replyBound msg tweak) := by
  intro pk
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (false, msg n))).bind fun _ => .pure _ 0

/-- `tweakForger` is uniformly strict oracle PPT whenever `replyBound`, `msg`, and `tweak` are
polynomial-time computable. -/
theorem isOraclePPT_tweakForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    {msg : ℕ → List Bool} (hmsg : ComputableInPolyTime msg encUnary encBits)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    IsOraclePPT (encProd encBits encBits) (tweakForger replyBound msg tweak) := by
  realize_ppt [tweakForger]

private theorem run_logSigning_inl_nil {Digest : Type} (msg : List Bool) :
    (logSigning (M := List Bool) (Query := List Bool) (Sig := List Bool) (Digest := Digest)
      (.inl msg)).run [] =
      (ProbOracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
        (.inl msg)) >>= fun sig => pure (sig, [(msg, sig)]) := rfl

private theorem eval_worldGame_tweakForger_eq_pure {Digest SK : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (accept : Bool → List Bool × List Bool → List (List Bool × List Bool) → Bool)
    (b : Bool)
    (hb : ∀ keys ∈ scheme.keyGen.support,
      ∀ sc ∈ (scheme.signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 (msg n) sc)).run []).support,
      ∀ ver ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.verify keys.1 (msg n) (tweak n keys.1 (out.1.take (replyBound n))))).run
          out.2).support,
        accept ver.1 (msg n, tweak n keys.1 (out.1.take (replyBound n))) [(msg n, out.1)] = b) :
    worldGame scheme (fun pk => routeWordProgram digestEncoding
        (tweakForger replyBound msg tweak n pk)) accept = PMF.pure b := by
  unfold worldGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [eval_world_worldRealize]
  simp only [routeWordProgram, tweakForger, runLoggedForger, liftOracleForger,
    wordQuery, ProbOracleComp.query, interp_norm, pmf_norm]
  rw [run_logSigning_inl_nil]
  simp only [runWith_norm, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    forgerWorldImpl, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sc hsc => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ver hver => ?_
  exact congrArg PMF.pure (hb (pk, sk) hkeys sc hsc out hout ver hver)

/-- `tweakForger` never wins `wordEufCmaGame` (`PMF.pure false`) because its output message `msg n`
was queried to the signing oracle. -/
theorem wordEufCmaGame_tweakForger {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    wordEufCmaGame digestEncoding scheme (tweakForger replyBound msg tweak n) = PMF.pure false :=
  eval_worldGame_tweakForger_eq_pure digestEncoding scheme replyBound msg tweak n _ false
    fun _ _ _ _ _ _ _ _ => by simp [List.contains_eq_mem]

/-- `tweakForger` wins `wordSufCmaGame` with probability `1` (`PMF.pure true`) whenever for every
supported keypair `(pk, sk)` and every reachable fresh-cache signing execution `(sig, cache')` on
`msg n`, `sig.length ≤ replyBound n`, `tweak n pk sig ≠ sig`, and `scheme.verify pk (msg n)
(tweak n pk sig)` returns `true` from `cache'`. -/
theorem wordSufCmaGame_tweakForger_eq_one {Digest SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (htweak : ∀ keys ∈ scheme.keyGen.support,
      ∀ sc ∈ (scheme.signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle Digest)
        (scheme.sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle Digest)
          (scheme.verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true) :
    wordSufCmaGame digestEncoding scheme (tweakForger replyBound msg tweak n) = PMF.pure true :=
  eval_worldGame_tweakForger_eq_pure digestEncoding scheme replyBound msg tweak n _ true
    fun keys hkeys sc hsc out hout ver hver => by
      obtain ⟨hlen, hne, hv⟩ := htweak keys hkeys sc hsc out hout
      have htake : out.1.take (replyBound n) = out.1 := List.take_of_length_le hlen
      rw [htake] at hver ⊢
      simp [hv ver hver, hne, List.contains_eq_mem]

/-- Concrete SUF-CMA non-security from malleable signatures: for any resource predicate `Within`
satisfied by `tweakForger replyBound msg tweak` at some `(n, r)` with `ε n r < 1` where
`tweakForger` tweaks honest signatures on `msg n` into distinct valid ones, `Game.SuccWithin`
fails for `wordSufCmaGame`. -/
theorem not_succWithin_wordSufCmaGame_of_malleable {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type} {Resource : Type*}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    {replyBound : ℕ → ℕ} {msg : ℕ → List Bool} {tweak : ℕ → List Bool → List Bool → List Bool}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (tweakForger replyBound msg tweak))
    (htweak : ∀ keys ∈ (scheme n).keyGen.support,
      ∀ sc ∈ ((scheme n).signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle (Digest n))
        ((scheme n).sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle (Digest n))
          ((scheme n).verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (tweakForger replyBound msg tweak) hwithin ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (wordSufCmaGame_tweakForger_eq_one (digestEncoding n) (scheme n) replyBound msg tweak n htweak)]

/-- Asymptotic `¬ SUFCMA` separation from polynomial-time computable signature tweaking: if
`replyBound`, `msg`, and `tweak` are polynomial-time computable and frequently produce a valid
distinct signature from fresh-cache signing executions, the scheme family is not `SUFCMA`. -/
theorem not_sufCma_of_malleable {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool) (tweak : ℕ → List Bool → List Bool → List Bool)
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (htweakPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (scheme n).keyGen.support,
      ∀ sc ∈ ((scheme n).signCoins keys.2 (msg n)).support,
      ∀ out ∈ ((OracleComp.interpret (oracle (Digest n))
        ((scheme n).sign keys.2 (msg n) sc)).run []).support,
      out.1.length ≤ replyBound n ∧
        tweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (oracle (Digest n))
          ((scheme n).verify keys.1 (msg n) (tweak n keys.1 out.1))).run out.2).support,
          ver.1 = true) :
    ¬ SUFCMA digestEncoding scheme := by
  intro hsuf
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsuf.negligible (tweakForger replyBound msg tweak)
      (isOraclePPT_tweakForger hbound hmsg htweakPoly))
  exact htweak.mono fun n hn => (Game.succProbability_eq_one_iff.mpr
    (wordSufCmaGame_tweakForger_eq_one (digestEncoding n) (scheme n) replyBound msg tweak n hn)).ge

/-! ### Concrete query-capped fork-pass runner -/

section ConcreteForkRun

open _root_.Turing _root_.Turing.MultiTapePTM

/-- Query-capped wrapper around a deterministic stateful step handler: while `used st < q`,
forward to `step req st`; once `q` queries have been served, return `([], st)`. -/
private def capForkStep {S : Type} (used : S → ℕ)
    (step : Bool × List Bool → S → List Bool × S) (q : ℕ)
    (req : Bool × List Bool) (st : S) : List Bool × S :=
  if used st < q then step req st else ([], st)

/-- Length-guarded, query-capped raw-word oracle computation matching `concreteCoinForger`: on
public keys with `pk.length ≤ pkLen`, decodes the output of `capRawWord q (machine.runCoins ...)`
into a `(message, signature)` pair; otherwise returns `([], [])` without issuing oracle queries. -/
noncomputable def concreteRawProg {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen q n : ℕ) (pk coins : List Bool) :
    OracleComp RawWordSpec (List Bool × List Bool) :=
  if pk.length ≤ pkLen then
    (Decoder.bits.pair Decoder.bits).decode <$>
      capRawWord q (machine.runCoins (fun op word =>
        OracleComp.query (spec := RawWordSpec) (op, word))
        coins (encProd encUnary encBits (n, pk)))
  else pure ([], [])

/-- `concreteCoinForger.forge` factors unconditionally as interpreting `concreteRawProg` through
`wordQuery`. -/
theorem concreteCoinForger_forge_eq_interpret_concreteRawProg {Digest : Type} {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (digestEncoding : Digest ↪ List Bool) (pkLen clock q n : ℕ) (pk coins : List Bool) :
    (concreteCoinForger machine digestEncoding pkLen clock q n).forge pk coins =
      OracleComp.interpret (fun req => wordQuery digestEncoding req.1 req.2)
        (concreteRawProg machine pkLen q n pk coins) := by
  dsimp only [concreteCoinForger, concreteRawProg]
  split_ifs
  · exact (OracleComp.interpret_map _ _ _).symm
  · exact (OracleComp.interpret_pure _ _).symm

/-- `concreteRawProg` makes at most `q` external oracle calls unconditionally. -/
theorem isQueryBounded_concreteRawProg {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen q n : ℕ) (pk coins : List Bool) :
    (concreteRawProg machine pkLen q n pk coins).IsQueryBounded q := by
  unfold concreteRawProg
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_capRawWord q _)
  · exact .pure _ q

/-- Key-length-unguarded raw concrete fork-pass execution: runs `machine.runCoins` on
`tape.take clock` and `(n, pk)` against `capForkStep used step q`, starting from `init`. -/
private noncomputable def concreteForkRunRaw {S : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (used : S → ℕ)
    (step : Bool × List Bool → S → List Bool × S) (init : S)
    (clock q n : ℕ) (pk tape : List Bool) : ProbComp (List Bool × S) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      fun req st => pure (capForkStep used step q req st))
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      (tape.take clock) (encProd encUnary encBits (n, pk)))).run init

/-- Length-guarded concrete fork-pass execution: on keys with `pk.length ≤ pkLen`, runs
`concreteForkRunRaw` and decodes the raw output word as a `(message, signature)` pair; otherwise
returns `(([], []), init)`. -/
noncomputable def concreteForkRun {S : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (used : S → ℕ)
    (step : Bool × List Bool → S → List Bool × S) (init : S)
    (pkLen clock q n : ℕ) (pk tape : List Bool) :
    ProbComp ((List Bool × List Bool) × S) :=
  if pk.length ≤ pkLen then
    (fun (raw, st) => ((Decoder.bits.pair Decoder.bits).decode raw, st)) <$>
      concreteForkRunRaw machine used step init clock q n pk tape
  else pure (([], []), init)

/-- Uniform strict PPT certificate for the length-guarded concrete fork-pass execution
`concreteForkRun`: given a finite-control oracle machine `machine`, polynomial-time projections
`(pkLen, clock, q, n, pk, tape)`, a polynomial-time counter `used` and uncapped deterministic step
handler `step`, and an invariant preserved by `step` under polynomially bounded additive state
growth `C * (|input a| + |req.2| + 1) ^ D`, `concreteForkRun` is `IsPPTOn`. -/
theorem isPPTOn_concreteForkRun {Caller S : Type} {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool)
    {input : Caller ↪ List Bool} {stateEncoding : S ↪ List Bool}
    {used : S → ℕ} {step : Caller → Bool × List Bool → S → List Bool × S} {init : S}
    {pkLen clock q n : Caller → ℕ} {pk tape : Caller → List Bool}
    (hused : ComputableInPolyTime used stateEncoding encUnary)
    (hstep : ComputableInPolyTime (fun ⟨a, req, st⟩ => step a req st)
      (encHandlerCall input encBool stateEncoding) (encProd encBits stateEncoding))
    (hpkLen : ComputableInPolyTime pkLen input encUnary)
    (hclock : ComputableInPolyTime clock input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (htape : ComputableInPolyTime tape input encBits)
    (invariant : Caller → S → Prop) (hinit : ∀ a, invariant a init)
    (C D : ℕ)
    (hpreserve : ∀ a req st, invariant a st →
      invariant a (step a req st).2 ∧
        (stateEncoding (step a req st).2).length ≤
          (stateEncoding st).length + C * ((input a).length + req.2.length + 1) ^ D) :
    IsPPTOn input (encProd (encProd encBits encBits) stateEncoding)
      (fun a => concreteForkRun machine used (step a) init (pkLen a) (clock a) (q a) (n a)
        (pk a) (tape a)) := by
  have hcap : ComputableInPolyTime (fun ⟨a, req, st⟩ => capForkStep used (step a) (q a) req st)
      (encHandlerCall input encBool stateEncoding) (encProd encBits stateEncoding) := by
    realize_ppt [capForkStep, encHandlerCall]
  have _ : IsPPTOn input (encProd encBits stateEncoding)
      (fun a => concreteForkRunRaw machine used (step a) init (clock a) (q a) (n a)
        (pk a) (tape a)) := by
    refine machine.isOraclePPTOn_runCoins.run_interpret_preprocess_of_bounded_growth
      (input := input) (operationEncoding := encBool) (stateEncoding := stateEncoding)
      (handler := fun a req st => pure (capForkStep used (step a) (q a) req st))
      (prepare := fun a => ((tape a).take (clock a), encProd encUnary encBits (n a, pk a)))
      (initial := fun _ => init)
      (growth := fun a w => C * ((input a).length + w.length + 1) ^ D)
      (by realize_ppt) hcap.isPPTOn (ComputableInPolyTime.const init) invariant hinit
      ⟨fun m => C * (m + 1) ^ D, by fun_prop, fun ⟨a, w⟩ =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) D)⟩ ?_
    intro a req st hst result hresult
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    subst hresult
    by_cases hlt : used st < q a
    · simpa only [capForkStep, hlt, ↓reduceIte] using hpreserve a req st hst
    · simp only [capForkStep, hlt, ↓reduceIte, hst, Nat.le_add_right, and_self]
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  realize_ppt [concreteForkRun]

/-- Program equality for `concreteForkRun`: when `tape.length ≤ clock`, `used init = 0`, and every
handled step increments `used` by `1`, `concreteForkRun` equals running the uncapped pure step
handler on `concreteRawProg` from `init`. -/
theorem concreteForkRun_eq_run_interpret {S : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (used : S → ℕ)
    (step : Bool × List Bool → S → List Bool × S)
    (hused : ∀ req st, used (step req st).2 = used st + 1)
    {init : S} (hinit : used init = 0)
    (pkLen clock q n : ℕ) (pk tape : List Bool) (htape : tape.length ≤ clock) :
    concreteForkRun machine used step init pkLen clock q n pk tape =
      (OracleComp.interpret (m := StateT S ProbComp)
        (fun req st => pure (step req st))
        (concreteRawProg machine pkLen q n pk tape)).run init := by
  unfold concreteForkRun concreteRawProg
  split_ifs
  · have htake : tape.take clock = tape := List.take_of_length_le htape
    simp only [concreteForkRunRaw, capForkStep, htake, interpret_sumHandler_runCoins,
      run_interpret_capStep_eq_capRawWord used step hused q _ init, hinit, Nat.sub_zero,
      OracleComp.interpret_map, StateT.run_map]
  · simp only [OracleComp.interpret_pure, StateT.run_pure]

end ConcreteForkRun

end Cslib.Crypto.Protocols.ROMSignature
