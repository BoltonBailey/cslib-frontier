/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.AggregateMAC.Scheme
public import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Fixed-sender signing-only XOR aggregate MAC security

This module proves a **restricted** fixed-sender-count, signing-only, fixed-width, list-batch,
odd-multiplicity XOR aggregate-MAC security theorem from `PseudorandomFunction` in both the
single-key (`AggMacEUFCMA`) and constant-`t`-sender multi-key (`AggMacMultiEUFCMA`) settings.

This is a restricted step and **not** Theorem 1 of [KatzLindell2008] (p. 6 of the full version),
which remains open (#5293, #640). The additive XOR tag aggregation follows Construction 1 there
(p. 6), while the security model and theorem proved here differ materially from Definition 2
(pp. 4–5) and Theorem 1:

* **Batch representation and freshness:** Definition 2 uses a set of distinct sender/message
  pairs and requires an unqueried pair in that set; our games accept list batches
  (`AggMacForgery`) under the odd-multiplicity freshness predicate `hasOddFreshEntry`.
* **Oracle access:** Definition 2 allows adaptive key corruption; our games provide signing-only
  oracle access (no corruption oracle).
* **Sender count:** Definition 2 quantifies over a polynomially varying number of senders;
  `AggMacMultiEUFCMA family t` fixes a constant sender count `t : ℕ` (matching
  `PseudorandomFunction.multiKey_constantCount`).
* **Message width and base primitive:** Construction 1 and Theorem 1 allow variable-length
  messages and start from any adaptively secure deterministic MAC; our formalization restricts
  messages and tags to fixed width `n` and builds individual tags directly from a
  `PseudorandomFunction` via `prfOracle` (the PRF example of the source is on p. 5).

The signing oracles and the query-logging handler of the reductions are the shared ones of
`CslibFrontier.Crypto.Computational.MAC`: `macSigningOracleOn` for one key,
`macChannelSigningOracleOn` for `t` senders, and `macChannelLogHandlerOn` with its strict
oracle-PPT certificate, query bound and real-run law.

## Main definitions

* `Cslib.Crypto.AggregateMAC.AggMacForger`, `aggMacEufCmaGame`, `AggMacEUFCMA`: restricted
  single-key, signing-only, fixed-width, list-batch odd-multiplicity XOR aggregate-MAC game and
  security notion.
* `Cslib.Crypto.AggregateMAC.MultiAggMacForger`, `aggMacMultiSigningOracle`,
  `aggMacMultiEufCmaGame`, `AggMacMultiEUFCMA`: restricted fixed-sender-count `t`, signing-only,
  fixed-width, list-batch odd-multiplicity multi-key XOR aggregate-MAC game and security notion.
* `Cslib.Crypto.AggregateMAC.prfToAggMacDistinguisher`, `prfToAggMacMultiDistinguisher`: the PRF
  distinguishers reducing aggregate-MAC forgery to real-vs-ideal PRF distinction. Their common
  channel-indexed core is private; they are used through the certificates below.

## Main results

* `Cslib.Crypto.AggregateMAC.isOraclePPT_prfToAggMacDistinguisher`,
  `isOraclePPT_prfToAggMacMultiDistinguisher`: strict `IsOraclePPT` certificates for both
  reductions.
* `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacDistinguisher`,
  `isQueryBounded_prfToAggMacMultiDistinguisher`: explicit query-count bounds `Q + L`.
* `Cslib.Crypto.AggregateMAC.eval_prfRealGame_prfToAggMacDistinguisher`,
  `eval_prfMultiRealGame_prfToAggMacMultiDistinguisher`,
  `succProbability_prfIdealGame_prfToAggMacDistinguisher_le`,
  `succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le`: exact real-game reduction
  equalities and adaptive `1 / 2 ^ n` ideal random-function bounds.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_le`,
  `Cslib.Crypto.PseudorandomFunction.aggMacEufCma`: concrete `Adv_PRF + 1 / 2 ^ n` and asymptotic
  restricted single-key signing-only XOR aggregate-MAC security theorems.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacMultiEufCmaGame_le`,
  `Cslib.Crypto.PseudorandomFunction.aggMacMultiEufCma`: concrete `t`-hybrid
  `∑ j < t, Adv_PRF + 1 / 2 ^ n` and asymptotic restricted fixed-sender-count signing-only XOR
  aggregate-MAC security theorems.
* `Cslib.Crypto.AggregateMAC.aggMac_dup_forgery_succProbability`, `aggMac_xor_cancel_forgery`,
  `aggMac_subset_xor_forgery`, `aggMac_zero_width_boundary`, `not_aggMacEufCma_constZero`,
  `not_aggMacMultiEufCma_constZero`, `aggMacMultiEufCma_zero`: sharpness counterexamples for odd
  multiplicity, unqueried entry freshness, zero-bit tags and the empty sender set (`t = 0`), and
  an insecure family: the constant-zero family is computable in polynomial time and
  length-preserving, yet is forged with probability `1` for every positive sender count, so
  these two properties of a `PseudorandomFunction` do not imply security without
  pseudorandomness.

## Scope

All theorems here are restricted to signing-only queries, fixed-width `n`-bit words, list batches
under `hasOddFreshEntry`, fixed constant sender count `t : ℕ`, and `PseudorandomFunction` tagging.
The full statement of [KatzLindell2008], Theorem 1 (p. 6), for the notion of Definition 2
(pp. 4–5: set-based distinct pairs, adaptive corruption, polynomially varying sender counts,
variable-length messages, and arbitrary deterministic MACs) remains open (#5293, #640).

## References

* [KatzLindell2008]: Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*,
  CT-RSA 2008. Locators follow the authors' full version: Definition 2 on pp. 4–5, Section 3 on
  pp. 5–7, with the PRF example on p. 5 and Construction 1 and Theorem 1 on p. 6. The restricted
  fixed-sender, signing-only, fixed-width, PRF-based security theorems proved here are distinct
  from Theorem 1.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateMAC

open Turing.MultiTapeTM
open Cslib.Probability
open Cslib.Crypto.Primitives.AggregateMAC
open scoped NNReal ENNReal

/-! ### Games and adversary interfaces -/

/-- A restricted single-key, signing-only adaptive XOR aggregate-MAC forger with access to a
`Unit`-indexed signing oracle, outputting an `AggMacForgery (List Bool)`. -/
abbrev AggMacForger :=
  ℕ → List Bool → FunctionOracleComp Unit (AggMacForgery (List Bool))

/-- Restricted single-key, signing-only, fixed-width, list-batch XOR aggregate-MAC unforgeability
game (`AggMacEUFCMA`): sample a uniform `n`-bit key, run the forger with the signing oracle
`macSigningOracleOn` for the tags `prfOracle family n key` on `n`-bit messages (a message of
another length is answered `[]` and not logged), and accept iff the returned `AggMacForgery`
verifies and satisfies odd-multiplicity freshness (`hasOddFreshEntry`). This is a restricted
variant, not Definition 2 of [KatzLindell2008] (pp. 4–5 of the full version; #5293, #640). -/
noncomputable def aggMacEufCmaGame (family : List Bool → List Bool → List Bool)
    (adversary : AggMacForger) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  let (attempt, queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n key))
    (adversary n [])).run []
  pure (aggMacVerifyWord family n key attempt && hasOddFreshEntry queried attempt.batch)

/-- Restricted single-key, signing-only, fixed-width, list-batch odd-multiplicity XOR
aggregate-MAC security against all strict `IsOraclePPT` forgers. This is not Definition 2 of
[KatzLindell2008] (no corruption oracle, single fixed sender, fixed-width words, list batches;
#5293, #640). -/
def AggMacEUFCMA (family : List Bool → List Bool → List Bool) : Prop :=
  ∀ adversary : AggMacForger, IsOraclePPT encAggForgery adversary →
    Negligible (fun n => Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)))

/-- A restricted `t`-sender, signing-only adaptive XOR aggregate-MAC forger with oracle channels
`Fin t`, outputting an `AggMacForgery (Entry (Fin t) (List Bool))`. -/
abbrev MultiAggMacForger (t : ℕ) :=
  ℕ → List Bool → FunctionOracleComp (Fin t) (AggMacForgery (Entry (Fin t) (List Bool)))

/-- Signing-only multi-key oracle at security parameter `n` under concatenated `n`-bit sender keys
`keys`, an instance of `macChannelSigningOracleOn`: a query `(i, msg)` with `msg` of `n` bits is
answered with `aggMacMultiTagWord` and logged as `Entry.mk i msg`; all other queries return `[]`
without logging. -/
noncomputable def aggMacMultiSigningOracle (family : List Bool → List Bool → List Bool)
    {t : ℕ} (n : ℕ) (keys : List Bool) :
    Fin t × List Bool → StateT (List (Entry (Fin t) (List Bool))) ProbComp (List Bool) :=
  macChannelSigningOracleOn (fun n msg => msg.length == n)
    (fun request => aggMacMultiTagWord family n keys (Function.uncurry Entry.mk request))
    (Function.uncurry Entry.mk) n

/-- Restricted fixed-sender-count (`t`), signing-only, fixed-width, list-batch XOR aggregate-MAC
unforgeability game (`AggMacMultiEUFCMA`). This is not Definition 2 of [KatzLindell2008] (no
adaptive corruption, fixed constant sender count `t`, fixed-width words, list batches under
`hasOddFreshEntry`; #5293, #640). -/
noncomputable def aggMacMultiEufCmaGame (family : List Bool → List Bool → List Bool)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) : ProbComp Bool := do
  let keys ← BitString.sampleList (t * n)
  let (attempt, queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (aggMacMultiSigningOracle family n keys))
    (adversary n [])).run []
  pure (aggMacMultiVerifyWord family n keys attempt && hasOddFreshEntry queried attempt.batch)

/-- Restricted fixed-sender-count (`t`), signing-only, fixed-width, list-batch odd-multiplicity
XOR aggregate-MAC security against all strict `IsOraclePPT` forgers. This is not Definition 2 of
[KatzLindell2008] (which permits adaptive corruption, polynomially varying sender counts,
variable-length messages, and set-based distinct-pair batches; #5293, #640). -/
def AggMacMultiEUFCMA (family : List Bool → List Bool → List Bool) (t : ℕ) : Prop :=
  ∀ adversary : MultiAggMacForger t, IsOraclePPT (encMultiAggForgery t) adversary →
    Negligible (fun n =>
      Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)))

/-! ### Shared channel-indexed PRF reduction -/

/-- Channel-indexed PRF distinguisher core: runs `adversary n aux` through the shared log handler
`macChannelLogHandlerOn`, which forwards `n`-bit signing queries and records them as
`Entry K (List Bool)`; then checks `hasOddFreshEntry` and the declared word widths, and verifies
the aggregate tag by re-querying each batch entry on the external oracle and combining with
`Cslib.BitString.listXor`. -/
private noncomputable def aggMacChannelCore {K : Type} [DecidableEq K]
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool))))
    (n : ℕ) (aux : List Bool) : FunctionOracleComp K Bool := do
  let (attempt, queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk) n))
    (adversary n aux)).run []
  if attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
      hasOddFreshEntry queried attempt.batch then
    let tags ← attempt.batch.mapM (fun e => List.take n <$> ProbOracleComp.query (e.key, e.msg))
    pure (Cslib.BitString.listXor n tags == attempt.tag)
  else
    pure false

/-- Embed a single-key `AggMacForger` into the `Unit`-channel interface expected by
`aggMacChannelCore`. -/
private def singleToChannelForger (adversary : AggMacForger) :
    ℕ → List Bool → FunctionOracleComp Unit (AggMacForgery (Entry Unit (List Bool))) :=
  fun n aux => (fun f => ⟨f.batch.map (Entry.mk ()), f.tag⟩) <$> adversary n aux

/-- PRF distinguisher induced by a single-key `AggMacForger`: it runs the forger, answering and
logging its `n`-bit signing queries through the PRF oracle, and accepts when the forgery is
well formed, fresh in the sense of `hasOddFreshEntry`, and the XOR of the oracle's answers on the
batch is the candidate tag. Its certificates are `isOraclePPT_prfToAggMacDistinguisher`,
`isQueryBounded_prfToAggMacDistinguisher`, `eval_prfRealGame_prfToAggMacDistinguisher` and
`succProbability_prfIdealGame_prfToAggMacDistinguisher_le`. -/
@[no_expose] noncomputable def prfToAggMacDistinguisher (adversary : AggMacForger) :
    OracleDistinguisher :=
  aggMacChannelCore (singleToChannelForger adversary)

/-- Multi-key PRF distinguisher induced by a `t`-sender `MultiAggMacForger t`, built like
`prfToAggMacDistinguisher` on the oracle channels `Fin t`. -/
@[no_expose] noncomputable def prfToAggMacMultiDistinguisher (t : ℕ)
    (adversary : MultiAggMacForger t) : MultiKeyDistinguisher t :=
  aggMacChannelCore adversary

/-! ### Strict oracle PPT and query-count certificates -/

private theorem isOraclePPT_singleToChannelForger {adversary : AggMacForger}
    (hadversary : IsOraclePPT encAggForgery adversary) :
    IsOraclePPT (encAggMacForgery (encAggEntry encUnit)) (singleToChannelForger adversary) := by
  realize_ppt [singleToChannelForger]

private theorem isOraclePPTOn_phase1 {K : Type} [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))}
    (hadversary : IsOraclePPT (encAggMacForgery (encAggEntry encK)) adversary) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encAggMacForgery (encAggEntry encK)) (encList (encAggEntry encK)))
      (fun caller => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk)
            caller.1))
        (adversary caller.1 caller.2)).run []) :=
  isOraclePPTOn_run_macChannelLogHandlerOn (by fun_prop) ComputableInPolyTime.id' encK
    (record := Function.uncurry Entry.mk) (encL := encAggEntry encK)
    (encAggEntry_mk_polyTime encK (.fst _ _) (.snd _ _)) hadversary
    (aux := id) ComputableInPolyTime.id'

private structure ChannelVerifyInput (K : Type) where
  param : ℕ
  attempt : AggMacForgery (Entry K (List Bool))
  queried : List (Entry K (List Bool))

private enc_structure encChannelVerifyInput (K : Type) (encK : K ↪ List Bool) :
    ChannelVerifyInput K where
  param : encUnary, attempt : (encAggMacForgery (encAggEntry encK)),
  queried : (encList (encAggEntry encK))

private theorem isOraclePPTOn_phase1_packed {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))}
    (hadversary : IsOraclePPT (encAggMacForgery (encAggEntry encK)) adversary) :
    IsOraclePPTOn (encProd encUnary encBits) (encChannelVerifyInput K encK) (fun caller => do
      let (attempt, queried) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk)
            caller.1))
        (adversary caller.1 caller.2)).run []
      pure (⟨caller.1, attempt, queried⟩ : ChannelVerifyInput K)) := by
  have _ := isOraclePPTOn_phase1 encK hadversary
  realize_ppt

private theorem isOraclePPTOn_aggMacChannelCore_true {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool) :
    IsOraclePPTOn (encChannelVerifyInput K encK) encBool
      (fun v : ChannelVerifyInput K => do
        let tags ← v.attempt.batch.mapM
          (fun e => List.take v.param <$> ProbOracleComp.query (e.key, e.msg))
        pure (Cslib.BitString.listXor v.param tags == v.attempt.tag)) := by
  realize_oracle_ppt

private theorem isOraclePPTOn_aggMacChannelCore {K : Type} [Finite K] [DecidableEq K]
    (encK : K ↪ List Bool)
    {adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))}
    (hadversary : IsOraclePPT (encAggMacForgery (encAggEntry encK)) adversary) :
    IsOraclePPT encBool (aggMacChannelCore adversary) := by
  have hcond : ComputableInPolyTime
      (fun v : ChannelVerifyInput K =>
        v.attempt.batch.all (fun e => e.msg.length == v.param) &&
          (v.attempt.tag.length == v.param) &&
          hasOddFreshEntry v.queried v.attempt.batch)
      (encChannelVerifyInput K encK) encBool := by
    realize_ppt
  have _ := isOraclePPTOn_phase1_packed encK hadversary
  have _ := isOraclePPTOn_aggMacChannelCore_true encK
  have heq : (fun caller : ℕ × List Bool => aggMacChannelCore adversary caller.1 caller.2) =
      (fun caller => (do
        let v ← (do
          let (attempt, queried) ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (macChannelLogHandlerOn (fun n msg => msg.length == n) id
                (Function.uncurry Entry.mk) caller.1))
            (adversary caller.1 caller.2)).run []
          pure (⟨caller.1, attempt, queried⟩ : ChannelVerifyInput K))
        if v.attempt.batch.all (fun e => e.msg.length == v.param) &&
            (v.attempt.tag.length == v.param) &&
            hasOddFreshEntry v.queried v.attempt.batch then
          let tags ← v.attempt.batch.mapM
            (fun e => List.take v.param <$> ProbOracleComp.query (e.key, e.msg))
          pure (Cslib.BitString.listXor v.param tags == v.attempt.tag)
        else
          pure false)) := by
    funext ⟨n, aux⟩
    simp only [aggMacChannelCore, bind_assoc, pure_bind]
  rw [IsOraclePPT, heq]
  realize_ppt

/-- `prfToAggMacDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_prfToAggMacDistinguisher {adversary : AggMacForger}
    (hadversary : IsOraclePPT encAggForgery adversary) :
    IsOraclePPT encBool (prfToAggMacDistinguisher adversary) :=
  isOraclePPTOn_aggMacChannelCore encUnit (isOraclePPT_singleToChannelForger hadversary)

/-- `prfToAggMacMultiDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_prfToAggMacMultiDistinguisher {t : ℕ} {adversary : MultiAggMacForger t}
    (hadversary : IsOraclePPT (encMultiAggForgery t) adversary) :
    IsOraclePPT encBool (prfToAggMacMultiDistinguisher t adversary) :=
  isOraclePPTOn_aggMacChannelCore (encFinEnum (Fin t)) hadversary

private theorem support_run_interpret_first {K α σ : Type}
    (handler : (K × List Bool) → StateT σ (FunctionOracleComp K) (List Bool))
    (prog : FunctionOracleComp K α) (s₀ : σ) {out : α × σ}
    (hmem : out ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        handler)
      prog).run s₀).support) :
    out.1 ∈ prog.support := by
  induction prog using OracleComp.induction generalizing s₀ with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.support,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp [OracleComp.support]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    rcases q with m | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, OracleComp.support,
        OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨⟨a, s₁⟩, ⟨x, -, ha⟩, hrest⟩ := hmem
      obtain ⟨rfl, rfl⟩ := ha
      have hcont := ih _ _ hrest
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_query]
      exact ⟨_, Set.mem_univ _, hcont⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hmem
      obtain ⟨⟨r, s₁⟩, _, hrest⟩ := hmem
      have hcont := ih r s₁ hrest
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_query]
      exact ⟨r, Set.mem_univ _, hcont⟩

private theorem isQueryBounded_aggMacChannelCore {K : Type} [DecidableEq K]
    {adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ f ∈ (adversary n aux).support, f.batch.length ≤ L) :
    (aggMacChannelCore adversary n aux).IsQueryBounded (Q + L) := by
  have hphase1 : ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk) n))
      (adversary n aux)).run []).IsQueryBounded Q :=
    ProbOracleComp.IsCostBounded.run_interpret
      (isQueryBounded_macChannelLogHandlerOn (fun n msg => msg.length == n) id
        (Function.uncurry Entry.mk) n) hQ []
  refine OracleComp.IsCostBounded.bind_on_support hphase1 fun ⟨attempt, queried⟩ hmem => ?_
  have hblen : attempt.batch.length ≤ L := hL attempt (support_run_interpret_first _ _ [] hmem)
  dsimp only
  split_ifs
  · have hstep : ∀ e ∈ attempt.batch, (List.take n <$> ProbOracleComp.query
        (spec := fun _ : K × List Bool => List Bool) (e.key, e.msg)).IsQueryBounded 1 := fun e _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : K × List Bool => List Bool)
          (e.key, e.msg))
    have hmap := OracleComp.IsCostBounded.mapM hstep
    exact (hmap.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact (OracleComp.IsCostBounded.pure false L).mono (by omega)

/-- Query-count bound for `prfToAggMacDistinguisher`: `Q` signing queries plus at most `L`
verification queries for output batches of length `≤ L`. -/
theorem isQueryBounded_prfToAggMacDistinguisher {adversary : AggMacForger}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ f ∈ (adversary n aux).support, f.batch.length ≤ L) :
    (prfToAggMacDistinguisher adversary n aux).IsQueryBounded (Q + L) := by
  have hQ' : (singleToChannelForger adversary n aux).IsQueryBounded Q :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hQ
  have hL' : ∀ f ∈ (singleToChannelForger adversary n aux).support, f.batch.length ≤ L := by
    intro f hf
    simp only [singleToChannelForger, OracleComp.support, OracleComp.mem_supportWith_map_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    simpa using hL g hg
  exact isQueryBounded_aggMacChannelCore hQ' hL'

/-- Query-count bound for `prfToAggMacMultiDistinguisher`: `Q` signing queries plus at most `L`
verification queries for output batches of length `≤ L`. -/
theorem isQueryBounded_prfToAggMacMultiDistinguisher {t : ℕ} {adversary : MultiAggMacForger t}
    {n Q L : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q)
    (hL : ∀ f ∈ (adversary n aux).support, f.batch.length ≤ L) :
    (prfToAggMacMultiDistinguisher t adversary n aux).IsQueryBounded (Q + L) :=
  isQueryBounded_aggMacChannelCore hQ hL

/-! ### Real-game reduction equalities -/

private theorem eval_run_mapM_query_take {K : Type} (oracle : K × List Bool → List Bool)
    (n : ℕ) (batch : List (Entry K (List Bool))) (hbatch : ∀ e ∈ batch, e.msg.length = n)
    (hlen : ∀ request, request.2.length = n → (oracle request).length = n) :
    ProbComp.eval ((batch.mapM fun e => List.take n <$>
      ProbOracleComp.query (spec := fun _ : K × List Bool => List Bool) (e.key, e.msg)).run
        fun request => pure (oracle request)) =
      PMF.pure (batch.map fun e => oracle (e.key, e.msg)) := by
  induction batch with
  | nil => simp
  | cons e es ih =>
    have hes := ih fun x hx => hbatch x (List.mem_cons_of_mem e hx)
    have htake : List.take n (oracle (e.key, e.msg)) = oracle (e.key, e.msg) :=
      List.take_of_length_le (hlen (e.key, e.msg) (hbatch e List.mem_cons_self)).le
    rw [List.mapM_cons, ProbOracleComp.run_bind, ProbComp.eval_bind]
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, htake]
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, hes, PMF.pure_bind]
    simp [ProbOracleComp.run_pure, ProbComp.eval_pure]

/-- Against a deterministic oracle with `n`-bit answers on `n`-bit requests, the core outputs the
verification bit of the forgery under that oracle together with freshness, after a run of the
forger against the corresponding signing oracle (`eval_run_macChannelLogHandlerOn`). -/
private theorem eval_aggMacChannelCore_real_eq {K : Type} [DecidableEq K]
    (oracle : K × List Bool → List Bool) (n : ℕ)
    (hlen : ∀ request, request.2.length = n → (oracle request).length = n)
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))) :
    ProbComp.eval ((aggMacChannelCore adversary n []).run fun request =>
        pure (oracle request)) =
      ProbComp.eval (do
        let (attempt, queried) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (macChannelSigningOracleOn (fun n msg => msg.length == n) oracle
              (Function.uncurry Entry.mk) n))
          (adversary n [])).run []
        pure (aggMacVerifyWith (fun e => e.msg) (fun e => oracle (e.key, e.msg)) n attempt &&
          hasOddFreshEntry queried attempt.batch)) := by
  dsimp only [aggMacChannelCore]
  simp only [ProbOracleComp.run_bind, ProbComp.eval_bind]
  rw [show ProbComp.eval (ProbOracleComp.run ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk) n))
      (adversary n [])).run []) fun request => pure (oracle request)) = _ from
    eval_run_macChannelLogHandlerOn (Function.uncurry Entry.mk) n oracle
      (fun request hv => (hlen request (beq_iff_eq.mp hv)).le) (adversary n []) []]
  refine congrArg (PMF.bind _) (funext fun ⟨attempt, queried⟩ => ?_)
  by_cases hcond : (attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
      hasOddFreshEntry queried attempt.batch) = true
  · simp only [hcond, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure]
    have hbatch : ∀ e ∈ attempt.batch, e.msg.length = n := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1
    rw [eval_run_mapM_query_take oracle n attempt.batch hbatch hlen, PMF.pure_bind]
    simp only [Bool.and_eq_true] at hcond
    simp [aggMacVerifyWith, hcond]
  · have hcond_f : (attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
        hasOddFreshEntry queried attempt.batch) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
    refine congrArg PMF.pure (Eq.symm ?_)
    simp only [aggMacVerifyWith, Bool.and_eq_false_iff] at hcond_f ⊢
    rcases hcond_f with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inr h3

private theorem hasOddFreshEntry_map_unit (queried batch : List (List Bool)) :
    hasOddFreshEntry (queried.map (Entry.mk ())) (batch.map (Entry.mk ())) =
      hasOddFreshEntry queried batch := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasOddFreshEntry_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hnot, hodd⟩
    refine ⟨e, he, fun hm => hnot ⟨e, hm, rfl⟩, ?_⟩
    rw [List.countP_map] at hodd
    simpa [Function.comp_def] using hodd
  · rintro ⟨e, he, hnot, hodd⟩
    refine ⟨Entry.mk () e, ⟨e, he, rfl⟩, fun ⟨x, hx, hxe⟩ => hnot (by cases hxe; exact hx), ?_⟩
    rw [List.countP_map]
    simpa [Function.comp_def] using hodd

/-- The `Unit`-channel run of the embedded single-key forger is the single-key run with the
forgery and the log mapped entrywise, by the state simulation `ProbOracleComp.runWith_map_state`. -/
private theorem eval_run_singleToChannelForger
    (family : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool)
    (prog : FunctionOracleComp Unit (AggMacForgery (List Bool))) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (macChannelSigningOracleOn (fun n msg => msg.length == n)
          (fun request : Unit × List Bool => prfOracle family n key request.2)
          (Function.uncurry Entry.mk) n))
      ((fun f => (⟨f.batch.map (Entry.mk ()), f.tag⟩ : AggMacForgery (Entry Unit (List Bool)))) <$>
        prog)).run []) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n key))
        prog).run [])).map
          fun (attempt, queried) =>
            ((⟨attempt.batch.map (Entry.mk ()), attempt.tag⟩ :
              AggMacForgery (Entry Unit (List Bool))), queried.map (Entry.mk ())) := by
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun request s =>
      (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n key request s).eval)
    (oracle' := fun request s =>
      (macChannelSigningOracleOn (fun n msg => msg.length == n)
        (fun request : Unit × List Bool => prfOracle family n key request.2)
        (Function.uncurry Entry.mk) n request s).eval)
    (represent := List.map (Entry.mk ()))
    (step := fun request queried => by
      unfold macSigningOracleOn macChannelSigningOracleOn
      by_cases hv : (request.2.length == n) = true <;>
        simp [hv, ProbComp.eval_pure, Function.uncurry])
    prog []
  rw [List.map_nil] at hsim
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, ← hsim, PMF.map_comp]
  rfl

/-- In `prfRealGame id family`, `prfToAggMacDistinguisher adversary` computes the exact
distribution of `aggMacEufCmaGame family adversary n` whenever `family` preserves bit lengths. -/
theorem eval_prfRealGame_prfToAggMacDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : AggMacForger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n) =
      ProbComp.eval (aggMacEufCmaGame family adversary n) := by
  simp only [prfRealGame, prfToAggMacDistinguisher, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, aggMacEufCmaGame]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hklen := BitString.length_of_mem_support_uniformList hkey
  have horacle : ∀ request : Unit × List Bool, request.2.length = n →
      (prfOracle family n key request.2).length = n := by
    intro request he
    simp only [prfOracle, he, ↓reduceIte]
    simpa only [hklen] using hlen key request.2 (he.trans hklen.symm)
  rw [eval_aggMacChannelCore_real_eq (fun request => prfOracle family n key request.2) n horacle]
  simp only [ProbComp.eval_bind, singleToChannelForger]
  rw [eval_run_singleToChannelForger family n key (adversary n []), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rcases x with ⟨attempt, queried⟩
  dsimp only [Function.comp_apply]
  apply congrArg PMF.pure
  apply Bool.eq_iff_iff.mpr
  simp only [aggMacVerifyWord, aggMacVerifyWith, hasOddFreshEntry_map_unit, id_eq,
    List.all_map, List.map_map, Function.comp_def, Bool.and_eq_true]

/-- In `prfMultiRealGame family t`, `prfToAggMacMultiDistinguisher t adversary` computes the exact
distribution of `aggMacMultiEufCmaGame family t adversary n` whenever `family` preserves bit
lengths. -/
theorem eval_prfMultiRealGame_prfToAggMacMultiDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n) =
      ProbComp.eval (aggMacMultiEufCmaGame family t adversary n) := by
  simp only [prfMultiRealGame, prfToAggMacMultiDistinguisher, ProbComp.eval_bind,
    BitString.eval_sampleList, aggMacMultiEufCmaGame]
  unfold aggMacMultiSigningOracle
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hklen := BitString.length_of_mem_support_uniformList hkeys
  have horacle : ∀ request : Fin t × List Bool, request.2.length = n →
      (aggMacMultiTagWord family n keys (Function.uncurry Entry.mk request)).length = n := by
    intro request he
    have hblen := length_keyBlock hklen request.1.isLt
    simp only [aggMacMultiTagWord, Function.uncurry, prfOracle, he, ↓reduceIte]
    simpa only [hblen] using hlen (keyBlock n request.1 keys) request.2 (he.trans hblen.symm)
  have hfun : (fun req : Fin t × List Bool =>
      (pure (prfOracle family n (keyBlock n req.1 keys) req.2) : ProbComp (List Bool))) =
      fun request => pure (aggMacMultiTagWord family n keys (Function.uncurry Entry.mk request)) :=
    rfl
  rw [hfun, eval_aggMacChannelCore_real_eq
    (fun request => aggMacMultiTagWord family n keys (Function.uncurry Entry.mk request)) n horacle]
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rcases x with ⟨attempt, queried⟩
  rfl

/-! ### Ideal random-function bound (`1 / 2 ^ n`) -/

private noncomputable def idealChannelGame {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (program : FunctionOracleComp K Bool) : ProbComp Bool := do
  let tables ← ProbComp.uniform (K → BitString n → BitString n)
  program.run fun request => pure (randomFunctionOracle n (tables request.1) request.2)

private noncomputable def idealPhase1Word {K : Type}
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool))))
    (n : ℕ) :
    FunctionOracleComp K (AggMacForgery (Entry K (List Bool)) × List (Entry K (List Bool))) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk) n))
    (adversary n [])).run []

private def idealChannelPost {K : Type} [DecidableEq K] (n : ℕ)
    (table : K × BitString n → BitString n)
    (out : AggMacForgery (Entry K (List Bool)) × List (Entry K (List Bool))) : Bool :=
  let (attempt, queried) := out
  if attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
      hasOddFreshEntry queried attempt.batch then
    decide (aggVerify (fun u : Entry K (BitString n) => table (u.key, u.msg))
      (fun i : Fin attempt.batch.length =>
        ⟨attempt.batch[i].key, BitString.ofList n attempt.batch[i].msg⟩)
      (BitString.ofList n attempt.tag))
  else false

/-- The verification bit against the random tables is `idealChannelPost`, by the shared bridge
`aggMacVerifyWith_iff_aggVerify`. -/
private theorem idealChannelPost_eq {K : Type} [DecidableEq K] (n : ℕ)
    (table : K × BitString n → BitString n)
    (out : AggMacForgery (Entry K (List Bool)) × List (Entry K (List Bool))) :
    (match out with
      | (attempt, queried) =>
        aggMacVerifyWith (fun e => e.msg)
            (fun e => randomFunctionOracle n (fun m => table (e.key, m)) e.msg) n attempt &&
          hasOddFreshEntry queried attempt.batch) =
      idealChannelPost n table out := by
  rcases out with ⟨attempt, queried⟩
  dsimp only [idealChannelPost]
  by_cases hbatch : ∀ e ∈ attempt.batch, e.msg.length = n
  · by_cases htag : attempt.tag.length = n
    · have hall : attempt.batch.all (fun e => e.msg.length == n) = true :=
        List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
      have hbridge := aggMacVerifyWith_iff_aggVerify (msgOf := fun e => e.msg)
        (tagOf := fun e => randomFunctionOracle n (fun m => table (e.key, m)) e.msg)
        (fun e => e.key) (fun u : Entry K (BitString n) => table (u.key, u.msg)) hbatch htag
        fun e he => by simp [randomFunctionOracle, hbatch e he]
      by_cases hfresh : hasOddFreshEntry queried attempt.batch = true
      · simp only [hall, beq_iff_eq.mpr htag, hfresh, Bool.and_self, Bool.and_true, ↓reduceIte]
        exact Bool.eq_iff_iff.mpr (hbridge.trans decide_eq_true_iff.symm)
      · simp [Bool.eq_false_iff.mpr hfresh]
    · simp [aggMacVerifyWith, beq_false_of_ne htag]
  · have hall : attempt.batch.all (fun e => e.msg.length == n) = false :=
      Bool.eq_false_iff.mpr fun h =>
        hbatch fun e he => beq_iff_eq.mp (List.all_eq_true.mp h e he)
    simp [aggMacVerifyWith, hall]

private theorem eval_idealChannelGame_bind_complete {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))) :
    let d : (K × BitString n) → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
    let c := OracleCodec.withOp K (OracleCodec.bitString n)
    ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) =
      (RandomOracle.complete d fun _ => none).bind fun table =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun q => PMF.pure (table q)) (c.adapt (idealPhase1Word adversary n))).map
            (idealChannelPost n table) := by
  intro d c
  have hunif : PMF.uniformOfFintype (K → BitString n → BitString n) =
      (RandomOracle.complete d fun _ => none).map Function.curry := by
    rw [RandomOracle.complete_empty, Probability.PMF.pi_uniformOfFintype]
    exact (Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.curry K (BitString n) (BitString n))).symm
  have hlen : ∀ table : K × BitString n → BitString n, ∀ request : K × List Bool,
      request.2.length = n →
        (randomFunctionOracle n (fun m => table (request.1, m)) request.2).length = n := by
    intro table request he
    simp [randomFunctionOracle, he]
  simp only [idealChannelGame, ProbComp.eval_bind, ProbComp.eval_uniform, hunif, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  unfold Function.curry
  dsimp only [Function.comp_apply]
  rw [eval_aggMacChannelCore_real_eq
    (fun request => randomFunctionOracle n (fun m => table (request.1, m)) request.2) n
    (hlen table)]
  have hrun : ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (macChannelSigningOracleOn (fun n msg => msg.length == n)
          (fun request => randomFunctionOracle n (fun m => table (request.1, m)) request.2)
          (Function.uncurry Entry.mk) n))
      (adversary n [])).run []) =
      ProbComp.eval ((idealPhase1Word adversary n).run fun req =>
        pure (randomFunctionOracle n (fun m => table (req.1, m)) req.2)) :=
    (eval_run_macChannelLogHandlerOn (Function.uncurry Entry.mk) n
      (fun request => randomFunctionOracle n (fun m => table (request.1, m)) request.2)
      (fun request hv => (hlen table request (beq_iff_eq.mp hv)).le) (adversary n []) []).symm
  have hword : c.functionOracle (m := ProbComp) (fun q => pure (table q)) =
      fun req => pure (randomFunctionOracle n (fun m => table (req.1, m)) req.2) := by
    funext ⟨k, msg⟩
    rw [OracleCodec.functionOracle_withOp]
    by_cases hm : msg.length = n <;>
      simp [OracleCodec.functionOracle, OracleCodec.bitString, randomFunctionOracle, hm]
  rw [ProbComp.eval_bind, hrun]
  have hadapt := congrArg ProbComp.eval (c.run_adapt (idealPhase1Word adversary n)
    fun q => pure (table q))
  rw [hword] at hadapt
  rw [← hadapt, ← ProbOracleComp.interpret_pure_eq_eval_run]
  have hmap_pure : ∀ (m : PMF (AggMacForgery (Entry K (List Bool)) × List (Entry K (List Bool))))
      (f : _ → Bool), m.bind (fun a => PMF.pure (f a)) = m.map f := fun _ _ => rfl
  simp only [ProbComp.eval_pure, hmap_pure]
  exact congrArg (fun g => PMF.map g _) (funext fun out => idealChannelPost_eq n table out)

private theorem eval_idealChannelGame_eq_adapted {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))) :
    ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) =
      (do
        let (out, cache') ← ProbOracleComp.runWith
          (RandomOracle.answer fun _ : K × BitString n => PMF.uniformOfFintype (BitString n))
          ((OracleCodec.withOp K (OracleCodec.bitString n)).adapt
            (idealPhase1Word adversary n)) (fun _ => none)
        (RandomOracle.complete (fun _ : K × BitString n => PMF.uniformOfFintype (BitString n))
          cache').map (fun t => idealChannelPost n t out)) := by
  let d : (K × BitString n) → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let c := OracleCodec.withOp K (OracleCodec.bitString n)
  rw [eval_idealChannelGame_bind_complete n adversary]
  have hcomp := congrArg (fun p : PMF ((AggMacForgery (Entry K (List Bool)) ×
      List (Entry K (List Bool))) × (K × BitString n → BitString n)) =>
      p.map fun z => idealChannelPost n z.2 z.1)
    (RandomOracle.run_interpret_answer_complete_prob d (c.adapt (idealPhase1Word adversary n))
      fun _ => none)
  simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hcomp.symm

private theorem answer_cache_mem_step {K : Type} [DecidableEq K] (n : ℕ)
    (d : K × BitString n → PMF (BitString n))
    (queried : List (Entry K (List Bool)))
    (cache c₁ : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (hinv : ∀ q : K × BitString n, (cache q).isSome → Entry.mk q.1 (List.ofFn q.2) ∈ queried)
    {req : K × List Bool} (hlen : req.2.length = n) {r : BitString n}
    (hc₁ : (r, c₁) ∈ (RandomOracle.answer d (req.1, BitString.ofList n req.2) cache).support) :
    ∀ q' : K × BitString n, (c₁ q').isSome →
      Entry.mk q'.1 (List.ofFn q'.2) ∈ Entry.mk req.1 req.2 :: queried := by
  intro q' hq'
  by_cases hqq : q' = (req.1, BitString.ofList n req.2)
  · subst hqq
    simp [BitString.ofFn_ofList hlen]
  · have hcache : c₁ q' = cache q' := by
      dsimp only [RandomOracle.answer] at hc₁
      cases hcq : cache (req.1, BitString.ofList n req.2) with
      | none =>
        simp only [hcq, PMF.mem_support_map_iff] at hc₁
        obtain ⟨_, _, hce⟩ := hc₁
        obtain ⟨_, rfl⟩ := Prod.mk.inj hce
        exact Function.update_of_ne hqq _ _
      | some _ =>
        simp only [hcq, PMF.mem_support_pure_iff] at hc₁
        obtain ⟨_, rfl⟩ := Prod.mk.inj hc₁
        rfl
    rw [hcache] at hq'
    exact List.mem_cons_of_mem _ (hinv q' hq')

/-- Every filled coordinate of the lazy random oracle's cache is a logged request: the joint
execution of the log handler and the cache is one `runWith`
(`OracleCodec.runWith_adapt`, `ProbOracleComp.runWith_run_interpret`), and the property is an
invariant of its steps (`ProbOracleComp.runWith_invariant`). -/
private theorem runWith_answer_phase1_cache_mem {K α : Type} [DecidableEq K] (n : ℕ)
    (d : K × BitString n → PMF (BitString n))
    (prog : FunctionOracleComp K α) (queried : List (Entry K (List Bool)))
    (cache : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (hinv : ∀ q : K × BitString n, (cache q).isSome → Entry.mk q.1 (List.ofFn q.2) ∈ queried)
    {out : α × List (Entry K (List Bool))}
    {cache' : RandomOracle.Cache (fun _ : K × BitString n => BitString n)}
    (hmem : (out, cache') ∈ (ProbOracleComp.runWith (RandomOracle.answer d)
      ((OracleCodec.withOp K (OracleCodec.bitString n)).adapt
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk)
              n))
          prog).run queried)) cache).support) :
    ∀ q : K × BitString n, (cache' q).isSome → Entry.mk q.1 (List.ofFn q.2) ∈ out.2 := by
  rw [OracleCodec.runWith_adapt, ProbOracleComp.runWith_run_interpret,
    PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨a, log, c⟩, hjoint, hpair⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  refine ProbOracleComp.runWith_invariant _
    (fun s : List (Entry K (List Bool)) ×
        RandomOracle.Cache (fun _ : K × BitString n => BitString n) =>
      ∀ q : K × BitString n, (s.2 q).isSome → Entry.mk q.1 (List.ofFn q.2) ∈ s.1)
    ?_ prog (queried, cache) hinv a (log, c) hjoint
  rintro request ⟨log₀, c₀⟩ hstate reply ⟨log₁, c₁⟩ hstep
  dsimp only [macChannelLogHandlerOn, StateT.run] at hstep
  by_cases hlen : request.2.length = n
  · have hdec : (OracleCodec.bitString n).decodeQuery ((), request.2) =
        some (BitString.ofList n request.2) := by
      simp [OracleCodec.bitString, hlen]
    simp only [beq_iff_eq.mpr hlen, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.mem_support_map_iff] at hstep
    obtain ⟨_, ⟨_, ⟨⟨w, cNew⟩, hw, rfl⟩, rfl⟩, hfin⟩ := hstep
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, rfl⟩ := hfin
    rw [OracleCodec.functionOracle_withOp] at hw
    unfold OracleCodec.functionOracle at hw
    rw [hdec] at hw
    dsimp only [Functor.map, StateT.map] at hw
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hw
    obtain ⟨⟨r, c'⟩, hc₁, hEq⟩ := hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj hEq
    exact answer_cache_mem_step n d log₀ c₀ _ hstate hlen hc₁
  · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hstep
    obtain ⟨-, rfl, rfl⟩ := hstep
    exact hstate

private theorem complete_resample_none {Q : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q]
    [∀ q, Finite (R q)] (d : (q : Q) → PMF (R q)) (cache : RandomOracle.Cache R) (qStar : Q)
    (hnone : cache qStar = none) :
    RandomOracle.complete d cache =
      (RandomOracle.complete d cache).bind fun base =>
        (d qStar).map (Function.update base qStar) := by
  let p : (q : Q) → PMF (R q) := fun q => (cache q).elim (d q) PMF.pure
  have hpq : (p qStar).bind (fun _ => d qStar) = p qStar := by
    rw [PMF.bind_const]; simp [p, hnone]
  have h := Probability.PMF.pi_bind_update_coord p qStar (fun _ => d qStar)
  rw [hpq, Function.update_eq_self] at h
  exact h.symm

private theorem aggVerify_at_point_prob {K : Type} [DecidableEq K] (n : ℕ)
    (base : K × BitString n → BitString n) (qStar : K × BitString n)
    {m : ℕ} (entries : Fin m → Entry K (BitString n)) (tag : BitString n)
    (hodd : entryCount entries ⟨qStar.1, qStar.2⟩ % 2 = 1) :
    ((PMF.uniformOfFintype (BitString n)).map fun v =>
      decide (aggVerify
        (fun u : Entry K (BitString n) => Function.update base qStar v (u.key, u.msg))
        entries tag)) true = (2 ^ n : ℝ≥0∞)⁻¹ := by
  have hcop : Nat.Coprime
      (entryCount entries ⟨qStar.1, qStar.2⟩) (Fintype.card (BitString n)) := by
    rw [BitString.card]
    refine Nat.Coprime.pow_right n ?_
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rw [Nat.dvd_iff_mod_eq_zero, hodd]; decide)).symm
  have heval : ∀ v : BitString n,
      (fun u : Entry K (BitString n) => Function.update base qStar v (u.key, u.msg)) =
        Function.update (fun u : Entry K (BitString n) => base (u.key, u.msg))
          ⟨qStar.1, qStar.2⟩ v := by
    intro v; funext u
    by_cases hu : u = ⟨qStar.1, qStar.2⟩
    · subst hu; simp
    · have hne : (u.key, u.msg) ≠ qStar := by
        intro h
        apply hu
        cases u
        rcases qStar with ⟨qk, qm⟩
        cases h
        rfl
      simp [Function.update_of_ne hne, Function.update_of_ne hu]
  have hprob := eval_aggVerify_update_uniform
    (fun u : Entry K (BitString n) => base (u.key, u.msg)) ⟨qStar.1, qStar.2⟩ entries tag hcop
  rw [show (2 ^ n : ℝ≥0∞) = ((2 ^ n : ℕ) : ℝ≥0∞) by norm_cast, ← BitString.card (n := n), ← hprob]
  simp only [heval]
  exact Probability.PMF.bind_pure_decide_apply_true _ _

private theorem count_entry_eq_countP {K : Type} [DecidableEq K] (n : ℕ)
    {batch : List (Entry K (List Bool))} (hbatch : ∀ e ∈ batch, e.msg.length = n)
    {eStar : Entry K (List Bool)} (heLen : eStar.msg.length = n) :
    entryCount (fun i : Fin batch.length => ⟨batch[i].key, BitString.ofList n batch[i].msg⟩)
        ⟨eStar.key, BitString.ofList n eStar.msg⟩ =
      batch.countP (fun x => decide (x = eStar)) := by
  rw [entryCount]
  conv_rhs =>
    rw [show batch = List.ofFn (fun i : Fin batch.length => batch[i]) from by simp,
      List.countP_ofFn]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  have hilen := hbatch batch[i] (List.getElem_mem i.isLt)
  have hiff : (⟨batch[i].key, BitString.ofList n batch[i].msg⟩ : Entry K (BitString n)) =
      ⟨eStar.key, BitString.ofList n eStar.msg⟩ ↔ batch[i] = eStar := by
    constructor
    · intro h
      have h1 : batch[i].key = eStar.key := congrArg (Entry.key (M := BitString n)) h
      have h2 : BitString.ofList n batch[i].msg = BitString.ofList n eStar.msg :=
        congrArg (Entry.msg (M := BitString n)) h
      have h2' := BitString.ofList_injOn _ hilen heLen h2
      cases hbi : batch[i]
      cases eStar
      simp only [hbi] at h1 h2'
      cases h1; cases h2'; rfl
    · intro h; simp [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hiff]

private theorem idealPost_true_prob_le {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (cache' : RandomOracle.Cache (fun _ : K × BitString n => BitString n))
    (out : AggMacForgery (Entry K (List Bool)) × List (Entry K (List Bool)))
    (hinv : ∀ q : K × BitString n, (cache' q).isSome → Entry.mk q.1 (List.ofFn q.2) ∈ out.2) :
    ((RandomOracle.complete
      (fun _ : K × BitString n => PMF.uniformOfFintype (BitString n)) cache').map
        (fun t => idealChannelPost n t out)) true ≤ (2 ^ n : ℝ≥0∞)⁻¹ := by
  let d : K × BitString n → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  rcases out with ⟨attempt, queried⟩
  dsimp only [idealChannelPost]
  by_cases hcond : (attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
      hasOddFreshEntry queried attempt.batch) = true
  · simp only [hcond, ↓reduceIte]
    have hbatch : ∀ e ∈ attempt.batch, e.msg.length = n := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond; exact hcond.1.1
    have hfresh : hasOddFreshEntry queried attempt.batch = true := by
      simp only [Bool.and_eq_true] at hcond; exact hcond.2
    obtain ⟨eStar, heMem, heNotQ, heOdd⟩ := (hasOddFreshEntry_iff queried attempt.batch).mp hfresh
    have heLen : eStar.msg.length = n := hbatch eStar heMem
    let qStar : K × BitString n := (eStar.key, BitString.ofList n eStar.msg)
    have hnone : cache' qStar = none := by
      cases hc : cache' qStar with
      | none => rfl
      | some _ =>
        have hmemq := hinv qStar (by simp [hc])
        have hof : Entry.mk qStar.1 (List.ofFn qStar.2) = eStar := by
          cases eStar; simp [qStar, BitString.ofFn_ofList heLen]
        exact False.elim (heNotQ (hof ▸ hmemq))
    have hcount : entryCount
        (fun i : Fin attempt.batch.length =>
          ⟨attempt.batch[i].key, BitString.ofList n attempt.batch[i].msg⟩)
        ⟨qStar.1, qStar.2⟩ % 2 = 1 := by
      rw [count_entry_eq_countP n hbatch heLen]; exact heOdd
    rw [complete_resample_none d cache' qStar hnone, PMF.map_bind]
    refine (Probability.PMF.bind_apply_of_forall _ fun base => ?_).le
    rw [PMF.map_comp]
    exact aggVerify_at_point_prob n base qStar _ _ hcount
  · simp [Bool.eq_false_iff.mpr hcond]

private theorem succProbability_idealChannelGame_le {K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp K (AggMacForgery (Entry K (List Bool)))) :
    Game.succProbability (ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n []))) ≤
      1 / 2 ^ n := by
  let d : K × BitString n → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let c := OracleCodec.withOp K (OracleCodec.bitString n)
  let p1 := ProbOracleComp.runWith (RandomOracle.answer d)
    (c.adapt (idealPhase1Word adversary n)) (fun _ => none)
  rw [eval_idealChannelGame_eq_adapted]
  have henn : (p1.bind fun z => (RandomOracle.complete d z.2).map
      (fun t => idealChannelPost n t z.1)) true ≤ (2 ^ n : ℝ≥0∞)⁻¹ :=
    Probability.PMF.bind_apply_le_on_support _ fun z hz =>
      idealPost_true_prob_le n z.2 z.1
        (runWith_answer_phase1_cache_mem n d (adversary n []) [] (fun _ => none)
          (fun q h => by simp at h) hz)
  ennreal_to_nnreal [Game.succProbability, one_div] using henn

/-- In `prfIdealGame id id`, `prfToAggMacDistinguisher adversary` outputs `true` with
probability at most `1 / 2 ^ n`. -/
theorem succProbability_prfIdealGame_prfToAggMacDistinguisher_le (adversary : AggMacForger)
    (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) ≤
      1 / 2 ^ n := by
  have heq : ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n) =
      ProbComp.eval
        (idealChannelGame n (aggMacChannelCore (singleToChannelForger adversary) n [])) := by
    simp only [prfIdealGame, prfToAggMacDistinguisher, idealChannelGame, id_eq, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    relabel_uniform (Equiv.funUnique Unit _)
  rw [heq]
  exact succProbability_idealChannelGame_le n (singleToChannelForger adversary)

/-- In `prfMultiIdealGame t`, `prfToAggMacMultiDistinguisher t adversary` outputs `true` with
probability at most `1 / 2 ^ n`. -/
theorem succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le (t : ℕ)
    (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) ≤
      1 / 2 ^ n := by
  have heq : ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n) =
      ProbComp.eval (idealChannelGame n (aggMacChannelCore adversary n [])) := by
    simp only [prfMultiIdealGame, prfToAggMacMultiDistinguisher, idealChannelGame,
      ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [heq]
  exact succProbability_idealChannelGame_le n adversary

/-! ### Main quantitative and asymptotic restricted security theorems -/

/-- Quantitative bound for the restricted single-key, signing-only, fixed-width, list-batch XOR
aggregate-MAC game: any forger's success probability in `aggMacEufCmaGame` is at most the PRF
distinguishing advantage of `prfToAggMacDistinguisher` plus `1 / 2 ^ n`. This is a restricted
step, not Theorem 1 of [KatzLindell2008] (p. 6), which remains open (#5293, #640). -/
theorem succProbability_aggMacEufCmaGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : AggMacForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        1 / 2 ^ n := by
  rw [← eval_prfRealGame_prfToAggMacDistinguisher hlen adversary n]
  calc Game.succProbability
        (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
      = Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (PMF.pure false) := (Game.advantage_pure_false _).symm
    _ ≤ Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        Game.advantage
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ Game.advantage
          (ProbComp.eval (prfRealGame id family (prfToAggMacDistinguisher adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) +
        1 / 2 ^ n := by
          rw [Game.advantage_pure_false]
          exact add_le_add_right
            (succProbability_prfIdealGame_prfToAggMacDistinguisher_le adversary n) _

/-- Restricted single-key, signing-only, fixed-width, list-batch odd-multiplicity XOR
aggregate-MAC security from a `PseudorandomFunction` (`AggMacEUFCMA`). This is **not** Theorem 1
of [KatzLindell2008] (p. 6 of the full version), which remains open (#5293, #640): the XOR
aggregation follows Construction 1 there (p. 6), while this theorem restricts to a single key,
signing-only access (no corruption), fixed-width `n`-bit words, list batches under
`hasOddFreshEntry`, and PRF-based tagging. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.aggMacEufCma
    {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family) : AggMacEUFCMA family := by
  intro adversary hadv
  have hprf := hfamily.secure (prfToAggMacDistinguisher adversary)
    (isOraclePPT_prfToAggMacDistinguisher hadv)
  negligible using succProbability_aggMacEufCmaGame_le hfamily.length_eq adversary

/-- Quantitative bound for the restricted fixed-sender-count (`t`), signing-only, fixed-width,
list-batch XOR aggregate-MAC game: any forger's success probability in `aggMacMultiEufCmaGame` is
at most the `t`-hybrid PRF distinguishing bound plus `1 / 2 ^ n`. This is a restricted step, not
Theorem 1 of [KatzLindell2008] (p. 6), which remains open (#5293, #640). -/
theorem succProbability_aggMacMultiEufCmaGame_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)) ≤
      (∑ j ∈ Finset.range t,
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (prfMultiReduction family t j (prfToAggMacMultiDistinguisher t adversary)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction family t j (prfToAggMacMultiDistinguisher t adversary)) n))) +
        1 / 2 ^ n := by
  rw [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hlen t adversary n]
  calc Game.succProbability
        (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
      = Game.advantage
          (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
          (PMF.pure false) := (Game.advantage_pure_false _).symm
    _ ≤ Game.advantage
          (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) +
        Game.advantage
          (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ (∑ j ∈ Finset.range t, _) + 1 / 2 ^ n := by
          rw [Game.advantage_pure_false]
          exact add_le_add
            (advantage_prfMultiRealGame_prfMultiIdealGame_le hlen
              (prfToAggMacMultiDistinguisher t adversary) n)
            (succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n)

/-- Restricted fixed-sender-count (`t : ℕ`), signing-only, fixed-width, list-batch
odd-multiplicity XOR aggregate-MAC security from a `PseudorandomFunction` (`AggMacMultiEUFCMA`).
This is **not** Theorem 1 of [KatzLindell2008] (p. 6 of the full version), which remains open
(#5293, #640): the XOR aggregation follows Construction 1 there (p. 6), while this theorem fixes a
constant sender count `t`, restricts to signing-only queries (no adaptive corruption), fixed-width
`n`-bit words, list batches under `hasOddFreshEntry`, and PRF-based tagging. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.aggMacMultiEufCma
    {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family) (t : ℕ) : AggMacMultiEUFCMA family t := by
  intro adversary hadv
  have hmulti := hfamily.multiKey_constantCount t (prfToAggMacMultiDistinguisher t adversary)
    (isOraclePPT_prfToAggMacMultiDistinguisher hadv)
  negligible using fun n => by
    have h := Game.advantage_triangle
      (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
      (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n))
      (PMF.pure false)
    rewrite [Game.advantage_pure_false, Game.advantage_pure_false] at h
    rewrite [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hfamily.length_eq t adversary n]
    exact h.trans (add_le_add le_rfl
      (succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n))

/-! ### Structural boundaries and an insecure family -/

/-- Even without any oracle queries, duplicating an arbitrary message `[msg, msg]` with the zero
tag passes `aggMacVerifyWord` with probability `1` for any function family (no output-length
assumption needed), whereas `hasOddFreshEntry [] [msg, msg]` rejects it (`= false`). -/
theorem aggMac_dup_forgery_succProbability (family : List Bool → List Bool → List Bool)
    {n : ℕ} {msg : List Bool} (hmsg : msg.length = n) :
    hasOddFreshEntry [] [msg, msg] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let (attempt, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n
              key))
          (pure ⟨[msg, msg], List.replicate msg.length false⟩)).run []
        pure (aggMacVerifyWord family n key attempt))) = 1 := by
  refine ⟨by simp [hasOddFreshEntry], ?_⟩
  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, BitString.eval_sampleList]
  have h1 : ∀ key : List Bool,
      aggMacVerifyWord family n key ⟨[msg, msg], List.replicate msg.length false⟩ = true := by
    intro key
    have hzero : Cslib.BitString.listXor n
        [prfOracle family n key msg, prfOracle family n key msg] =
        List.replicate n false := by
      rw [Cslib.BitString.listXor_pair, BitString.add_self]
      exact List.ext_getElem (by simp) fun _ _ _ => by
        simp only [List.getElem_ofFn, Pi.zero_apply, List.getElem_replicate]
        rfl
    simp [aggMacVerifyWord, aggMacVerifyWith, hmsg, hzero]
  simp_rw [h1, PMF.bind_const]
  simp [Game.succProbability]

private theorem verify_cancel_middle (family : List Bool → List Bool → List Bool)
    {n : ℕ} {key m₁ m₂ : List Bool} (hklen : key.length = n)
    (hm₁ : m₁.length = n) (hm₂ : m₂.length = n)
    (hlen : ∀ k q, q.length = k.length → (family k q).length = k.length) :
    aggMacVerifyWord family n key ⟨[m₁, m₂, m₂], prfOracle family n key m₁⟩ = true := by
  have hfl₁ : (prfOracle family n key m₁).length = n := by
    simp only [prfOracle, hm₁, ↓reduceIte]
    simpa only [hklen] using hlen key m₁ (hm₁.trans hklen.symm)
  have hfl₂ : (prfOracle family n key m₂).length = n := by
    simp only [prfOracle, hm₂, ↓reduceIte]
    simpa only [hklen] using hlen key m₂ (hm₂.trans hklen.symm)
  have hentries : [prfOracle family n key m₁, prfOracle family n key m₂,
      prfOracle family n key m₂] =
      List.ofFn fun i : Fin 3 =>
        List.ofFn (BitString.ofList n (prfOracle family n key ([m₁, m₂, m₂][i]))) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    rcases i with _ | _ | _ | i <;> simp [BitString.ofFn_ofList hfl₁, BitString.ofFn_ofList hfl₂]
  have hxor : Cslib.BitString.listXor n [prfOracle family n key m₁,
      prfOracle family n key m₂, prfOracle family n key m₂] =
      prfOracle family n key m₁ := by
    rw [hentries, Cslib.BitString.listXor_eq_ofFn_sum, Fin.sum_univ_three]
    simp only [BitString.ofList_ofFn]
    change List.ofFn
      (BitString.ofList n (prfOracle family n key m₁) +
        BitString.ofList n (prfOracle family n key m₂) +
        BitString.ofList n (prfOracle family n key m₂)) =
      prfOracle family n key m₁
    rw [add_assoc, BitString.add_self, add_zero, BitString.ofFn_ofList hfl₁]
  simp [aggMacVerifyWord, aggMacVerifyWith, hm₁, hm₂, hfl₁, hxor]

/-- Querying `m₁` alone and outputting `[m₁, m₂, m₂]` with `m₁`'s tag passes `aggMacVerifyWord`
with probability `1`, even when `m₂ ≠ m₁` so `m₂` was never queried (`m₂ ∉ [m₁]`);
`hasOddFreshEntry` rejects because `m₁` was queried and any other `m₂` has even multiplicity
`2`. -/
theorem aggMac_xor_cancel_forgery (family : List Bool → List Bool → List Bool)
    {n : ℕ} {m₁ m₂ : List Bool} (hm₁ : m₁.length = n) (hm₂ : m₂.length = n)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    hasOddFreshEntry [m₁] [m₁, m₂, m₂] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let (attempt, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n
              key))
          (do let t₁ ← ProbOracleComp.query ((), m₁); pure ⟨[m₁, m₂, m₂], t₁⟩)).run []
        pure (aggMacVerifyWord family n key attempt))) = 1 := by
  have hfresh : hasOddFreshEntry [m₁] [m₁, m₂, m₂] = false := by
    by_cases h : m₂ = m₁
    · subst h; simp [hasOddFreshEntry]
    · simp [hasOddFreshEntry, h, Ne.symm h]
  refine ⟨hfresh, ?_⟩
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, macSigningOracleOn, macChannelSigningOracleOn]
  simp only [beq_iff_eq.mpr hm₁, ↓reduceIte, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  have hconst : ((BitString.uniformList n).bind fun key =>
      PMF.pure (aggMacVerifyWord family n key ⟨[m₁, m₂, m₂], prfOracle family n key m₁⟩)) =
      PMF.pure true :=
    (PMF.bind_congr_on_support _ _ _ fun key hkey => congrArg PMF.pure
      (verify_cancel_middle family (BitString.length_of_mem_support_uniformList hkey)
        hm₁ hm₂ hlen)).trans (PMF.bind_const _ _)
  rw [hconst]
  simp [Game.succProbability]

/-- Querying `m₁` and `m₂` individually lets any forger assemble a valid aggregate MAC for the
previously unsubmitted batch `[m₁, m₂]` with probability `1`; hence requiring an unqueried entry
(`hasOddFreshEntry`) is essential. -/
theorem aggMac_subset_xor_forgery (family : List Bool → List Bool → List Bool)
    {n : ℕ} {m₁ m₂ : List Bool} (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) :
    hasOddFreshEntry [m₂, m₁] [m₁, m₂] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList n
        let (attempt, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n
              key))
          (do
            let t₁ ← ProbOracleComp.query ((), m₁)
            let t₂ ← ProbOracleComp.query ((), m₂)
            pure ⟨[m₁, m₂], Cslib.BitString.listXor n [t₁, t₂]⟩)).run []
        pure (aggMacVerifyWord family n key attempt))) = 1 := by
  refine ⟨by simp [hasOddFreshEntry], ?_⟩
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, macSigningOracleOn, macChannelSigningOracleOn]
  simp only [beq_iff_eq.mpr hm₁, beq_iff_eq.mpr hm₂, ↓reduceIte, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  have h1 : ∀ key : List Bool,
      aggMacVerifyWord family n key
        ⟨[m₁, m₂],
          Cslib.BitString.listXor n [prfOracle family n key m₁, prfOracle family n key m₂]⟩ =
        true := fun key => aggMacVerifyWith_combine_tags (batch := [m₁, m₂])
    (fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption)
  simp_rw [h1, PMF.bind_const]
  simp [Game.succProbability]

/-- At tag width `n = 0`, the trivial 0-query forgery `⟨[[]], []⟩` succeeds with probability `1`,
matching the `1 / 2 ^ 0 = 1` ideal bound. -/
theorem aggMac_zero_width_boundary (family : List Bool → List Bool → List Bool) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family
      (fun _ _ => pure ⟨[[]], []⟩) 0)) = 1 := by
  simp only [aggMacEufCmaGame, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList,
    BitString.uniformList_zero]
  have hverify : aggMacVerifyWord family 0 [] ⟨[[]], []⟩ = true := by
    simp [aggMacVerifyWord, aggMacVerifyWith, Cslib.BitString.listXor]
  have hfresh : hasOddFreshEntry ([] : List (List Bool)) [[]] = true := by decide
  simp [hverify, hfresh, Game.succProbability]

private theorem listXor_singleton_zero (n : ℕ) :
    Cslib.BitString.listXor n [List.replicate n false] = List.replicate n false := by
  have heq : [List.replicate n false] =
      List.ofFn (fun _ : Fin 1 => List.ofFn (0 : BitString n)) := by
    have hz : List.ofFn (0 : BitString n) = List.replicate n false :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [show (0 : Bool) = false from rfl]
    simp [hz]
  rw [heq, Cslib.BitString.listXor_eq_ofFn_sum]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [show (0 : Bool) = false from rfl]

private theorem isOraclePPT_constZeroSingletonForger {K α : Type} [Finite K] [DecidableEq K]
    {encα : α ↪ List Bool} (mkEntry : List Bool → α)
    (hmk : ComputableInPolyTime mkEntry encBits encα) :
    IsOraclePPT (encAggMacForgery encα)
      (fun (n : ℕ) (_ : List Bool) =>
        (pure ⟨[mkEntry (List.replicate n false)], List.replicate n false⟩ :
          FunctionOracleComp K (AggMacForgery α))) := by
  realize_ppt

private theorem not_negligible_constZero_singleton {α : Type} [DecidableEq α]
    (keyLen : ℕ → ℕ) (extractKey : ℕ → List Bool → List Bool)
    (hkeyLen : ∀ n keys, keys.length = keyLen n → (extractKey n keys).length = n)
    (entry : ℕ → α) (verify : ℕ → List Bool → Bool)
    (hverify : ∀ n keys, verify n keys =
      (Cslib.BitString.listXor n
        [prfOracle (fun key _ => List.replicate key.length false) n
          (extractKey n keys) (List.replicate n false)] == List.replicate n false)) :
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval (do
      let keys ← BitString.sampleList (keyLen n)
      pure (verify n keys && hasOddFreshEntry [] [entry n])))) := by
  have hwin : ∀ n, Game.succProbability (ProbComp.eval (do
      let keys ← BitString.sampleList (keyLen n)
      pure (verify n keys && hasOddFreshEntry [] [entry n]))) = 1 := by
    intro n
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    have h1 : ∀ keys ∈ (BitString.uniformList (keyLen n)).support,
        verify n keys && hasOddFreshEntry [] [entry n] = true := by
      intro keys hkeys
      have hkl := hkeyLen n keys (BitString.length_of_mem_support_uniformList hkeys)
      have hxor : Cslib.BitString.listXor n
          [prfOracle (fun key _ => List.replicate key.length false) n
            (extractKey n keys) (List.replicate n false)] = List.replicate n false := by
        simpa only [prfOracle, List.length_replicate, ↓reduceIte, hkl] using
          listXor_singleton_zero n
      simp [hverify n keys, hxor, hasOddFreshEntry]
    have hconst : ((BitString.uniformList (keyLen n)).bind fun keys =>
        PMF.pure (verify n keys && hasOddFreshEntry [] [entry n])) = PMF.pure true :=
      (PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
        congrArg PMF.pure (h1 keys hkeys)).trans (PMF.bind_const _ _)
    rw [hconst]
    simp [Game.succProbability]
  intro hneg
  have hfun : (fun n => Game.succProbability (ProbComp.eval (do
      let keys ← BitString.sampleList (keyLen n)
      pure (verify n keys && hasOddFreshEntry [] [entry n])))) = fun _ => 1 := funext hwin
  rw [hfun] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Efficiency and length preservation do not give security.** The constant-zero family is
computable in polynomial time and length-preserving, and it violates `AggMacEUFCMA`. So the
pseudorandomness part of the `PseudorandomFunction` hypothesis of
`PseudorandomFunction.aggMacEufCma` cannot be dropped. -/
theorem not_aggMacEufCma_constZero :
    ComputableInPolyTime (fun p : List Bool × List Bool => List.replicate p.1.length false)
        (encProd encBits encBits) encBits ∧
      (∀ key query : List Bool, query.length = key.length →
        (List.replicate key.length false).length = key.length) ∧
      ¬ AggMacEUFCMA (fun key _ => List.replicate key.length false) := by
  refine ⟨by realize_ppt, fun key _ _ => List.length_replicate, fun heuf => ?_⟩
  let adv : AggMacForger := fun n _ => pure ⟨[List.replicate n false], List.replicate n false⟩
  have hadv : IsOraclePPT encAggForgery adv :=
    isOraclePPT_constZeroSingletonForger id ComputableInPolyTime.id'
  have hneg := heuf adv hadv
  simp only [aggMacEufCmaGame, adv, OracleComp.interpret_pure, StateT.run_pure, pure_bind] at hneg
  exact not_negligible_constZero_singleton id (fun _ k => k) (fun _ _ h => h)
    (fun n => List.replicate n false)
    (fun n key => aggMacVerifyWord (fun key _ => List.replicate key.length false) n key
      ⟨[List.replicate n false], List.replicate n false⟩)
    (fun n key => by simp [aggMacVerifyWord, aggMacVerifyWith]) hneg

/-- **Efficiency and length preservation do not give security, for every positive sender
count.** The polynomial-time, length-preserving constant-zero family violates
`AggMacMultiEUFCMA _ t` for every `0 < t`, so the pseudorandomness part of the hypothesis of
`PseudorandomFunction.aggMacMultiEufCma` cannot be dropped. -/
theorem not_aggMacMultiEufCma_constZero {t : ℕ} (ht : 0 < t) :
    ¬ AggMacMultiEUFCMA (fun key _ => List.replicate key.length false) t := by
  intro heuf
  let s0 : Fin t := ⟨0, ht⟩
  let adv : MultiAggMacForger t :=
    fun n _ => pure ⟨[⟨s0, List.replicate n false⟩], List.replicate n false⟩
  have hadv : IsOraclePPT (encMultiAggForgery t) adv :=
    isOraclePPT_constZeroSingletonForger (encα := encMultiAggEntry t) (Entry.mk s0)
      (encAggEntry_mk_polyTime (encFinEnum (Fin t))
        (ComputableInPolyTime.const s0) ComputableInPolyTime.id')
  have hneg := heuf adv hadv
  simp only [aggMacMultiEufCmaGame, adv, OracleComp.interpret_pure, StateT.run_pure,
    pure_bind] at hneg
  exact not_negligible_constZero_singleton (fun n => t * n)
    (fun n keys => keyBlock n s0 keys) (fun _ _ h => length_keyBlock h ht)
    (fun n => Entry.mk s0 (List.replicate n false))
    (fun n keys => aggMacMultiVerifyWord (fun key _ => List.replicate key.length false) n keys
      ⟨[⟨s0, List.replicate n false⟩], List.replicate n false⟩)
    (fun n keys => by simp [aggMacMultiVerifyWord, aggMacVerifyWith, aggMacMultiTagWord]) hneg

/-- With `t = 0` senders, `AggMacMultiEUFCMA family 0` holds vacuously for every `family` because
no nonempty batch of `Entry (Fin 0) (List Bool)` exists (matching the `0 < t` sharpness boundary of
`not_aggMacMultiEufCma_constZero`). -/
theorem aggMacMultiEufCma_zero (family : List Bool → List Bool → List Bool) :
    AggMacMultiEUFCMA family 0 := by
  intro adversary _
  have hzero : ∀ n, Game.succProbability
      (ProbComp.eval (aggMacMultiEufCmaGame family 0 adversary n)) = 0 := by
    intro n
    have hfalse : ∀ x : AggMacForgery (Entry (Fin 0) (List Bool)) ×
        List (Entry (Fin 0) (List Bool)),
        hasOddFreshEntry x.2 x.1.batch = false := by
      rintro ⟨⟨batch, _⟩, _⟩
      cases batch with
      | nil => simp [hasOddFreshEntry]
      | cons e _ => exact Fin.elim0 e.key
    have hev : ProbComp.eval (aggMacMultiEufCmaGame family 0 adversary n) = PMF.pure false := by
      simp only [aggMacMultiEufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
      have hinner : ∀ keys : List Bool,
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (aggMacMultiSigningOracle family n keys))
            (adversary n [])).run [])).bind
              (fun x => PMF.pure (aggMacMultiVerifyWord family n keys x.1 &&
                hasOddFreshEntry x.2 x.1.batch)) = PMF.pure false := by
        intro keys
        simp_rw [hfalse, Bool.and_false, PMF.bind_const]
      simp_rw [hinner, PMF.bind_const]
    simp [hev, Game.succProbability]
  simp [hzero, negligible_zero]

end Cslib.Crypto.AggregateMAC
