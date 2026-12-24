/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildRouting
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# The single-key PRF game for adjacent cascade hybrids

The cascade reduction encodes child-channel queries onto the single word port, routes the client
at a chosen depth, and forwards one sampled child channel to the external PRF game. For an aligned
prefix-free client, the resulting single-key advantage, multiplied by the size of the sampled
range, is exactly the gap between two adjacent cascade hybrids.

## Main definitions

* `Cslib.Crypto.encodedCascadeChildRouter`: single-port encoded wrapper for the adaptive router.
* `Cslib.Crypto.cascadeChildDistinguisherAt`: fixed-depth, fixed-channel single-key reduction.
* `Cslib.Crypto.cascadeChildDistinguisher`: a function-oracle distinguisher for one adjacent step.
* `Cslib.Crypto.cascadeDistinguisher`: the uniform reduction over depths and channels.

## Main results

* `Cslib.Crypto.isOraclePPTOn_encodedCascadeChildRouter`: strict oracle PPT for the encoded router.
* `Cslib.Crypto.isQueryBounded_cascadeChildDistinguisherAt`,
  `Cslib.Crypto.isOraclePPTOn_cascadeChildDistinguisherAt`,
  `Cslib.Crypto.isOraclePPT_cascadeChildDistinguisherAt`: query-budget, index-uniform advised
  strict oracle-PPT, and fixed-constant strict oracle-PPT certificates for
  `cascadeChildDistinguisherAt`.
* `Cslib.Crypto.advantage_cascadePrefixHybridGame_succ_eq`: exact advantage for an adjacent
  step.
* `Cslib.Crypto.isOraclePPT_cascadeChildDistinguisher`: strict oracle PPT for the explicit
  single-key reduction used in the adjacent step.
* `Cslib.Crypto.isQueryBounded_cascadeDistinguisher`,
  `Cslib.Crypto.isOraclePPT_cascadeDistinguisher`: query-budget and strict oracle-PPT certificates
  for the uniform reduction.
* `Cslib.Crypto.advantage_cascade_eq_dyadic`: exact advantage identity for the uniform reduction,
  incurring fair-coin dyadic sampling factor `dyadicSize (hops n) * dyadicSize (count n)` (at most
  `4 * hops n * count n` for positive caps, attaining `4x` when both caps are powers of two).
* `Cslib.Crypto.advantage_cascade_le_sum`: `∃`-free double-sum hybrid bound over
  `Finset.range hops` and `Finset.range count` via `cascadeChildDistinguisherAt`.
* `Cslib.Crypto.advantage_cascade_le_pointwise`: non-uniform (per-`n`,
  `O(log (hops * count))`-bit-advised) pointwise corollary of `advantage_cascade_le_sum`,
  attaining the exact `hops * count` factor in (6.15) at a maximizing `(depth, channel)` chosen
  after `(family, adversary, n)`.
* `Cslib.Crypto.PseudorandomFunctionOver.prefixFree_cascade`: the asymptotic security
  conclusion of Theorem 6.4.

## References

* [BonehShoup2023], v0.6, Sections 4.6.1 (printed pp. 152–154) and 6.4.2 (printed pp. 229–230),
  for the adjacent-hybrid argument.
-/

public section

namespace Cslib.Crypto

/-! ## Strict polynomial time for encoded child routing -/

section ChildRoutingPPT

open Probability Turing.MultiTapeTM

/-- Use the existing adaptive router with each child query sent as an encoded word to the
single external port. -/
@[expose]
noncomputable def encodedCascadeChildRouter (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (program : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate
    (fun request => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encMultiKeyRequest request))
    (cascadeChildRouter valid inLen family n depth program)

/-- Framed parent list, followed by the short-word memoization cache. -/
private enc_structure encRouterState : CascadeChildRouterState where
  parents : (encList encBits), shortLabels : (encMemoCache encBits encBits)

private abbrev RouterCaller := (ℕ × List Bool) × ℕ

/-- Framed security parameter and auxiliary word, followed by unary depth. -/
private abbrev encRouterCaller : RouterCaller ↪ List Bool :=
  encProd (encProd encUnary encBits) encUnary

/-- Input bundle for one cascade child router handler call. -/
private structure RouterCall where
  /-- Caller data `((security, aux), depth)`. -/
  caller : RouterCaller
  /-- Incoming unit port and query word. -/
  request : Unit × List Bool
  /-- Current router state. -/
  state : CascadeChildRouterState

/-- Encoding of `RouterCall`, encoding `(caller, request, state)` in field order as
`encHandlerCall encRouterCaller (encFinEnum Unit) encRouterState`. -/
private enc_structure encRouterCall : RouterCall where
  caller : encRouterCaller,
  request : (encProd (encFinEnum Unit) encBits),
  state : encRouterState

private abbrev forwardChild (request : ℕ × List Bool) : FunctionOracleComp Unit (List Bool) :=
  ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
    ((), encMultiKeyRequest request)

private theorem encodedRouter_eq_interpret (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (program : FunctionOracleComp Unit Bool) :
    encodedCascadeChildRouter valid inLen family n depth program =
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (fun request state => ProbOracleComp.simulate forwardChild
            (cascadeChildRoute valid inLen family n depth request.2 state)))
        program).run ⟨[], []⟩ := by
  have hom : IsMonadHom (FunctionOracleComp ℕ) (FunctionOracleComp Unit)
      (fun {_} => ProbOracleComp.simulate forwardChild) :=
    .mk' (ProbOracleComp.simulate_pure _) (ProbOracleComp.simulate_bind _)
  unfold encodedCascadeChildRouter cascadeChildRouter
  rw [ProbOracleComp.simulate_map, OracleComp.map_run_interpret hom]
  congr 3 with request state : 2
  cases request with
  | inl k =>
    change ProbOracleComp.simulate forwardChild
      (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)) state) = _
    simp [StateT.lift]
  | inr q => rfl

private theorem isOraclePPTOn_route
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hCascade : ComputableInPolyTime (fun p : List Bool × List Bool =>
      cascadeFamily inLen family p.1 p.2) (encProd encBits encBits) encBits) :
    IsOraclePPTOn encRouterCall (encProd encBits encRouterState)
      (fun x : RouterCall => ProbOracleComp.simulate forwardChild
        (cascadeChildRoute (valid x.caller.1.1) inLen family x.caller.1.1 x.caller.2
          x.request.2 x.state)) := by
  have hchannel : ComputableInPolyTime (fun x : RouterCall =>
      x.state.parents.idxOf (x.request.2.take (x.caller.2 * inLen x.caller.1.1)))
      encRouterCall encUnary := by
    rw [lawful_beq_subsingleton (List.instBEq : BEq (List Bool)) instBEqOfDecidableEq]
    exact ComputableInPolyTime.idxOfWithInput (by realize_ppt) (by realize_ppt)
  let cut (x : RouterCall) := x.caller.2 * inLen x.caller.1.1
  let parent (x : RouterCall) := x.request.2.take (cut x)
  let req (x : RouterCall) := encMultiKeyRequest
    (x.state.parents.idxOf (parent x), (x.request.2.drop (cut x)).take (inLen x.caller.1.1))
  let finish (x : RouterCall) (reply : List Bool) :=
    (cascadeFamily inLen family reply ((x.request.2.drop (cut x)).drop (inLen x.caller.1.1)),
      { x.state with
        parents := if x.state.parents.idxOf (parent x) = x.state.parents.length then
          x.state.parents ++ [parent x] else x.state.parents })
  have _ : IsOraclePPTOn encRouterCall (encProd encBits encRouterState) fun x =>
      (fun a => finish x (a.take x.caller.1.1)) <$> ProbOracleComp.query ((), req x) := by
    simpa only [Functor.map_map, Function.comp_def] using
      (IsOraclePPTOn.query_take (input := encRouterCall) () (request := req)
        (limit := fun x => x.caller.1.1) (by realize_ppt [req, parent, cut])
        (by realize_ppt)).map_with (f := finish) (by realize_ppt [finish, parent, cut])
  simp only [cascadeChildRoute, apply_ite, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample,
    forwardChild, cachedRandomFunctionOracle, cachedSamplerOracle, ↓reduceIte, bind_pure_comp]
  realize_ppt

private theorem route_bounds (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ) (query : List Bool)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (state : CascadeChildRouterState) (result : List Bool × CascadeChildRouterState)
    (hwidth : ∀ entry ∈ state.shortLabels, entry.2.length ≤ n)
    (hresult : result ∈ OracleComp.support (ProbOracleComp.simulate forwardChild
      (cascadeChildRoute valid inLen family n depth query state))) :
    (∀ entry ∈ result.2.shortLabels, entry.2.length ≤ n) ∧ result.1.length ≤ n ∧
      (encRouterState result.2).length ≤
        (encRouterState state).length + 4 * query.length + 2 * n + 3 := by
  simp only [cascadeChildRoute, apply_ite, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample]
    at hresult
  split at hresult
  · split at hresult
    · obtain ⟨reply, _, hreply⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hreply
      subst result
      refine ⟨hwidth, (length_cascadeFamily hLen _ _).trans_le (List.length_take_le _ _), ?_⟩
      split
      · have h := List.length_take_le' (depth * inLen n) query
        enc_len [encRouterState_apply, encList_append]
      · change (encRouterState state).length ≤ _
        omega
    · obtain ⟨⟨label, cache⟩, hcache, hreply⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hreply
      subst result
      change (label, cache) ∈ OracleComp.support (ProbOracleComp.sample (spec :=
        fun _ : Unit × List Bool => List Bool)
          (cachedRandomFunctionOracle (fun _ => true) n query state.shortLabels)) at hcache
      rw [ProbOracleComp.support_sample, eval_cachedSamplerOracle,
        BitString.eval_sampleList] at hcache
      simp only [cachedDistOracle, ↓reduceIte] at hcache
      obtain ⟨hlabel, hwidth', hgrowth⟩ := memoize_call_size_le encBits encBits
        (fun _ => BitString.uniformList n) query state.shortLabels n
        (by simpa only [encBits_apply] using hwidth)
        (fun word hw => by simpa only [encBits_apply] using
          (BitString.length_of_mem_support_uniformList hw).le) (label, cache) hcache
      simp only [encBits_apply] at hlabel hwidth'
      refine ⟨hwidth', hlabel, ?_⟩
      enc_len [encRouterState_apply] at hgrowth ⊢
  · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hresult
    subst result
    refine ⟨hwidth, Nat.zero_le _, ?_⟩
    change (encRouterState state).length ≤ _
    omega

/-- The encoded router is strict oracle PPT, uniformly in the security parameter, auxiliary word
and cut depth. The base family is polynomial-time and preserves key width on full blocks. -/
theorem isOraclePPTOn_encodedCascadeChildRouter
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encProd (encProd encUnary encBits) encUnary) encBool
      (fun p : (ℕ × List Bool) × ℕ =>
        encodedCascadeChildRouter (valid p.1.1) inLen family p.1.1 p.2
          (adversary p.1.1 p.1.2)) := by
  have hrun := hA.run_interpret_preprocess_open
    (input := encRouterCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encRouterState)
    (handler := fun (p : RouterCaller) q state => ProbOracleComp.simulate forwardChild
      (cascadeChildRoute (valid p.1.1) inLen family p.1.1 p.2 q.2 state))
    (prepare := Prod.fst) (initial := fun _ => ⟨[], []⟩)
    (resources := fun p query => 4 * query.length + 2 * p.1.1 + 3)
    (by realize_ppt)
    ((isOraclePPTOn_route hvalid hIn (computableInPolyTime_cascadeFamily hIn hLen hEval)).preprocess
      (prepare := fun p : RouterCaller × (Unit × List Bool) × CascadeChildRouterState =>
        ⟨p.1, p.2.1, p.2.2⟩) (by realize_ppt [encHandlerCall]))
    (by realize_ppt) (fun p state => ∀ entry ∈ state.shortLabels, entry.2.length ≤ p.1.1)
    (fun _ => by simp) (by realize_ppt)
    (fun p q state hwidth result hs => by
      obtain ⟨hcache, hreply, hgrowth⟩ :=
        route_bounds (valid p.1.1) inLen family p.1.1 p.2 q.2 hLen state result hwidth hs
      exact ⟨hcache, by omega, by omega⟩)
  refine (hrun.map (f := Prod.fst) (by realize_ppt)).congr ?_
  intro p State oracle s
  rw [encodedRouter_eq_interpret]

end ChildRoutingPPT

/-! ## Adjacent-hybrid PRF reduction and security -/

section AdjacentPRF

open Probability Turing.MultiTapeTM

/-- Route the client at a fixed block depth `depth` and forward a fixed child channel `channel`
among `count` channels to the external single-key PRF oracle. -/
@[expose]
noncomputable def cascadeChildDistinguisherAt (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (depth count channel : ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  prfMultiReductionWithIndex family n (inLen n) n count channel
    (encodedCascadeChildRouter (valid n) inLen family n depth (adversary n aux))

/-- Route the client at `depth n` and use one external PRF challenge among `count n` child
channels. The selection uses `indexBits n` fair bits and rejects unused indices. -/
@[expose]
noncomputable def cascadeChildDistinguisher (valid : ℕ → List Bool → Bool)
    (inLen depth count indexBits : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  prfMultiSampledReduction family n (inLen n) n (count n) (indexBits n)
    (encodedCascadeChildRouter (valid n) inLen family n (depth n) (adversary n aux))

private theorem isQueryBounded_encodedCascadeChildRouter
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n depth : ℕ) {program : FunctionOracleComp Unit Bool} {budget : ℕ}
    (h : program.IsQueryBounded budget) :
    (encodedCascadeChildRouter valid inLen family n depth program).IsQueryBounded budget :=
  ProbOracleComp.isCostBounded_simulate (fun _ => ProbOracleComp.IsQueryBounded.query _)
    (isQueryBounded_cascadeChildRouter valid inLen family n depth h)

/-- Routing at a fixed depth and forwarding a fixed child channel preserves the client's
external query budget. -/
theorem isQueryBounded_cascadeChildDistinguisherAt
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ} {depth count channel : ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    {n : ℕ} {aux : List Bool} {budget : ℕ}
    (hbudget : (adversary n aux).IsQueryBounded budget) :
    (cascadeChildDistinguisherAt valid inLen depth count channel family adversary n
      aux).IsQueryBounded budget :=
  isQueryBounded_prfMultiReductionWithIndex family n (inLen n) n count channel
    (isQueryBounded_encodedCascadeChildRouter (valid n) inLen family n depth hbudget)

/-- The adjacent-step reduction runs in strict oracle polynomial time in the security parameter
and auxiliary word. It uses a polynomial-time validity test and base family evaluation, and
polynomial-time unary block widths, cut depths, channel counts and sampling widths. -/
theorem isOraclePPT_cascadeChildDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen depth count indexBits : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hbits : ComputableInPolyTime indexBits encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeChildDistinguisher valid inLen depth count indexBits family
      adversary) :=
  isOraclePPTOn_prfMultiSampledReduction hEval
    ((isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA).preprocess
      (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => (p, depth p.1)) (by polytime))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

/-- `cascadeChildDistinguisherAt` runs in strict oracle polynomial time uniformly over any
encoded input type `α` supplying unary security parameter, raw auxiliary word, unary cut depth
and channel count, and binary challenge channel. -/
theorem isOraclePPTOn_cascadeChildDistinguisherAt {α : Type} {input : α ↪ List Bool}
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    {secParam depth count channel : α → ℕ} {aux : α → List Bool}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary)
    (hsec : ComputableInPolyTime secParam input encUnary)
    (haux : ComputableInPolyTime aux input encBits)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hchannel : ComputableInPolyTime channel input encNat) :
    IsOraclePPTOn input encBool (fun a =>
      cascadeChildDistinguisherAt valid inLen (depth a) (count a) (channel a) family adversary
        (secParam a) (aux a)) :=
  isOraclePPTOn_prfMultiReductionWithIndex hEval
    ((isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA).preprocess
      (input := input) (prepare := fun a => ((secParam a, aux a), depth a)) (by polytime))
    hsec (hIn.comp hsec) hsec hcount hchannel

/-- For any fixed (`n`-independent) constants `depth`, `count`, and `channel`,
`cascadeChildDistinguisherAt` runs in strict oracle polynomial time uniformly in the security
parameter and auxiliary word.

This specialization hardwires `depth`, `count`, and `channel` as machine constants, so its
machine description size and time polynomial depend on those constants. It does not certify an
`n`-varying witness selected inside a per-`n` existential such as `advantage_cascade_le_pointwise`;
use `isOraclePPTOn_cascadeChildDistinguisherAt` for the single index-uniform advised machine. -/
theorem isOraclePPT_cascadeChildDistinguisherAt
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ} (depth count channel : ℕ)
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeChildDistinguisherAt valid inLen depth count channel family
      adversary) :=
  isOraclePPTOn_cascadeChildDistinguisherAt hvalid hIn hLen hEval hA
    (by polytime) (by polytime) (.const depth) (.const count) (.const channel)

private noncomputable def keyedChildFunctionLaw (family : List Bool → List Bool → List Bool)
    (width n : ℕ) : PMF (BitString width → BitString n) :=
  (PMF.uniformOfFintype (BitString n)).map fun key block =>
    BitString.ofList n (family (List.ofFn key) (List.ofFn block))

private theorem eval_cascadeReduction_games (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (reduction : OracleDistinguisher) (n : ℕ)
    (hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = n) :
    let run (challenge : BitString (inLen n) → BitString n) :=
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle (inLen n) challenge req.2)))
        (reduction n [])
    ProbComp.eval (prfRealGame inLen family reduction n) =
      (keyedChildFunctionLaw family (inLen n) n).bind run ∧
    ProbComp.eval (prfIdealGame inLen id reduction n) =
      (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).bind run := by
  constructor
  · simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList,
      ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure, keyedChildFunctionLaw,
      PMF.bind_map, Function.comp_def, randomFunctionOracle_keyed hfixedLen]
  · simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, id_eq,
      ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure]

/-- On aligned queries within the remaining budget, `cascadeChildRoute` always visits channels in
first-use order (`channel ≤ parents.length < count`) and forwards full `inLen n`-bit blocks, so the
first-use cursor of `cascadeChildFiniteOracle` matches the stateless length-checking oracle. -/
private theorem runWith_cascadeChildFiniteOracle_route {count n depth rem : ℕ}
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (halign : ∀ query, valid query = true → inLen n ∣ query.length)
    (table : Fin count → BitString (inLen n) → BitString n)
    {program : FunctionOracleComp Unit Bool} (hbudget : program.IsQueryBounded rem)
    (state : CascadeChildRouterState) (hstate : state.parents.length + rem ≤ count) :
    let routed := (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (fun req s => cascadeChildRoute valid inLen family n depth req.2 s))
      program).run state
    (ProbOracleComp.runWith (cascadeChildFiniteOracle table) routed state.parents.length).map
        Prod.fst =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun req : ℕ × List Bool =>
        PMF.pure (if h : req.1 < count then randomFunctionOracle (inLen n) (table ⟨req.1, h⟩) req.2
          else []))) routed := by
  induction hbudget generalizing state with
  | pure a _ =>
    simp [runWith_norm, PMF.pure_map]
  | liftBind q cont m _ ih =>
    rcases q with k | ⟨⟨⟩, query⟩
    · simp only [Sum.elim_inl, add_zero] at hstate
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, OracleComp.evalWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg _ (funext fun b => ih b state hstate)
    · simp only [Sum.elim_inr] at hstate
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [StateT.run]
      by_cases hv : valid query = true
      · by_cases hcut : depth * inLen n < query.length
        · simp only [cascadeChildRoute, hv, hcut, ↓reduceIte, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.evalWith_bind,
            ProbOracleComp.evalWith_sumHandler_query, cascadeChildFiniteOracle,
            randomFunctionOracle]
          set parent := query.take (depth * inLen n)
          set ch := state.parents.idxOf parent
          have hchLe : ch ≤ state.parents.length := List.idxOf_le_length
          have hchLt : ch < count := by omega
          have hblen : ((query.drop (depth * inLen n)).take (inLen n)).length = inLen n := by
            have := add_width_le_of_dvd (halign query hv) hcut
            simp only [List.length_take, List.length_drop]
            omega
          simp only [hchLt, hchLe, and_self, ↓reduceDIte, hblen, ↓reduceIte, PMF.pure_bind]
          set nextParents :=
            if ch = state.parents.length then state.parents ++ [parent] else state.parents
          have hnextLen : max state.parents.length (ch + 1) = nextParents.length := by
            dsimp only [nextParents]
            split_ifs <;> simp [List.length_append] <;> omega
          rw [hnextLen]
          exact ih _ { state with parents := nextParents } (by
            dsimp only
            rw [← hnextLen]
            omega)
        · simp only [cascadeChildRoute, hv, hcut, ↓reduceIte, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, OracleComp.evalWith_bind,
            ProbOracleComp.evalWith_sumHandler_unifOracle_sample, PMF.map_bind, PMF.bind_map,
            Function.comp_def]
          exact congrArg _ (funext fun p =>
            ih p.1 { state with shortLabels := p.2 } (by
              dsimp only
              omega))
      · simp only [cascadeChildRoute, hv]
        exact ih [] state (by omega)

private theorem runWith_cascadeChildFiniteOracle_eq_encoded {count n depth : ℕ}
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (halign : ∀ query, valid query = true → inLen n ∣ query.length)
    (table : Fin count → BitString (inLen n) → BitString n)
    {program : FunctionOracleComp Unit Bool} (hbudget : program.IsQueryBounded count) :
    (ProbOracleComp.runWith (cascadeChildFiniteOracle table)
        (cascadeChildRouter valid inLen family n depth program) 0).map Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun req : Unit × List Bool =>
        let d := decodeMultiKeyRequest req.2
        PMF.pure (if h : d.1 < count then randomFunctionOracle (inLen n) (table ⟨d.1, h⟩) d.2
          else [])))
        (encodedCascadeChildRouter valid inLen family n depth program) := by
  have h := congrArg (PMF.map Prod.fst)
    (runWith_cascadeChildFiniteOracle_route (depth := depth) valid inLen family halign table hbudget
      ⟨[], []⟩ (by simp))
  rw [encodedCascadeChildRouter, ProbOracleComp.interpret_simulate]
  simp only [ProbOracleComp.interpret_query, decodeMultiKeyRequest_encode]
  rw [← OracleComp.evalWith_eq_interpret, cascadeChildRouter, ProbOracleComp.runWith_map,
    OracleComp.evalWith_map]
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, List.length_nil] using h

private theorem eval_cascadePrefixHybridGame_eq_polyMulti (valid : ℕ → List Bool → Bool)
    (inLen depth count : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (hwidth : 0 < inLen n)
    (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n)) :
    let routerAdv : OracleDistinguisher := fun m aux =>
      encodedCascadeChildRouter (valid m) inLen family m (depth m) (adversary m aux)
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n)) =
      ProbComp.eval (prfPolyMultiRealGame inLen count family routerAdv n) ∧
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1)) =
      ProbComp.eval (prfPolyMultiIdealGame inLen id count routerAdv n) := by
  classical
  let _ := (List.finite_length_le Bool (depth n * inLen n)).fintype
  have hrb := isQueryBounded_cascadeChildRouter (valid n) inLen family n (depth n) hbudget
  have hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = n := fun key block hk hb =>
    (hlength key block (by rw [hk, hb])).trans hk
  constructor
  · have hpi : (PMF.uniformOfFintype (BitString (depth n * inLen n) → BitString n)).map
        (fun keys parent block =>
          BitString.ofList n (family (List.ofFn (keys parent)) (List.ofFn block))) =
        PMF.pi (fun _ => keyedChildFunctionLaw family (inLen n) n) := by
      simp only [keyedChildFunctionLaw, PMF.pi_map, PMF.pi_uniformOfFintype]
    rw [eval_cascadePrefixHybridGame_eq_childTables_real valid inLen family adversary n (depth n)
        hwidth halign hlength hpf, hpi,
      ← cascadeChildPrefixGame_eq_childTableGame, ← runWith_cascadeChildRouter_eq_prefixGame,
      runWith_cascadeChildChannelOracle_eq_finite _ hrb, eval_prfPolyMultiRealGame]
    simp only [keyedChildFunctionLaw, PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map,
      Function.comp_def]
    congr 1 with keys : 1
    rw [runWith_cascadeChildFiniteOracle_eq_encoded (valid n) inLen family halign _ hbudget]
    congr 2 with req : 1
    simp only [randomFunctionOracle_keyed hfixedLen]
  · rw [eval_cascadePrefixHybridGame_succ_eq_childTables_ideal valid inLen family adversary n
        (depth n) hwidth halign,
      ← PMF.pi_uniformOfFintype, ← cascadeChildPrefixGame_eq_childTableGame,
      ← runWith_cascadeChildRouter_eq_prefixGame,
      runWith_cascadeChildChannelOracle_eq_finite _ hrb]
    simp only [PMF.pi_uniformOfFintype, prfPolyMultiIdealGame, id_eq, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure]
    exact congrArg _ (funext fun table =>
      runWith_cascadeChildFiniteOracle_eq_encoded (valid n) inLen family halign table hbudget)

/-- Signed adjacent-hybrid gap for the sampled single-key distinguisher. Keeping the sign
allows further averaging across depths before taking the absolute value. -/
private theorem succProbability_cascadePrefixHybridGame_succ_eq
    (valid : ℕ → List Bool → Bool) (inLen depth count indexBits : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n))
    (hcapacity : count n ≤ 2 ^ indexBits n) :
    let reduction := cascadeChildDistinguisher valid inLen depth count indexBits family adversary
    (Game.succProbability
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n))) : ℝ) -
    Game.succProbability
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1))) =
      (↑(2 ^ indexBits n : ℕ) : ℝ) *
        ((Game.succProbability (ProbComp.eval (prfRealGame inLen family reduction n)) : ℝ) -
          Game.succProbability (ProbComp.eval (prfIdealGame inLen id reduction n))) := by
  have hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = id n := fun key block hk hb =>
    (hlength key block (by rw [hk, hb])).trans hk
  obtain ⟨hbefore, hafter⟩ := eval_cascadePrefixHybridGame_eq_polyMulti valid inLen depth count
    family adversary n hwidth halign hlength hpf hbudget
  dsimp only at hbefore hafter ⊢
  rw [hbefore, hafter]
  exact succProbability_prfPolyMulti_sub_eq (outLen := id) hfixedLen
    (fun m aux => encodedCascadeChildRouter (valid m) inLen family m (depth m) (adversary m aux))
    indexBits hcapacity

/-- The adjacent cascade advantage equals the single-key advantage times the sampled channel
range, for an aligned prefix-free client whose query bound fits in that range. -/
theorem advantage_cascadePrefixHybridGame_succ_eq
    (valid : ℕ → List Bool → Bool) (inLen depth count indexBits : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n))
    (hcapacity : count n ≤ 2 ^ indexBits n) :
    let reduction := cascadeChildDistinguisher valid inLen depth count indexBits family adversary
    Game.advantage
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n)))
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1))) =
      (2 ^ indexBits n : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  exact Game.advantage_eq_mul_of_sub_eq <| by
    simpa only [NNReal.coe_natCast] using
      succProbability_cascadePrefixHybridGame_succ_eq valid inLen depth count indexBits family
        adversary n hwidth halign hlength hpf hbudget hcapacity

/-- Sample a depth with fair bits, then run the sampled child challenge at that depth.
An unused depth or child index rejects. -/
@[expose]
noncomputable def cascadeDistinguisher (valid : ℕ → List Bool → Bool)
    (inLen hops count : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux => do
  let depth ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops n))
  if depth < hops n then
    prfMultiSampledReduction family n (inLen n) n (count n) (Nat.log 2 (count n) + 1)
      (encodedCascadeChildRouter (valid n) inLen family n depth (adversary n aux))
  else pure false

/-- Sampling the depth and child channel preserves the client's external query budget. -/
theorem isQueryBounded_cascadeDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    {n : ℕ} {aux : List Bool} {budget : ℕ}
    (hbudget : (adversary n aux).IsQueryBounded budget) :
    (cascadeDistinguisher valid inLen hops count family adversary n aux).IsQueryBounded budget := by
  unfold cascadeDistinguisher
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := budget) fun depth => ?_).mono
    (by simp)
  split
  · exact isQueryBounded_prfMultiSampledReduction family n (inLen n) n (count n) _
      (isQueryBounded_encodedCascadeChildRouter (valid n) inLen family n depth hbudget)
  · exact .pure _ _

/-- The uniform two-index reduction runs in strict oracle polynomial time. The numerical
functions provide the block width, depth bound and channel budget on unary inputs. -/
theorem isOraclePPT_cascadeDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hhops : ComputableInPolyTime hops encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeDistinguisher valid inLen hops count family adversary) := by
  have hrouter := isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA
  have hchild := isOraclePPTOn_prfMultiSampledReduction hEval hrouter
    (keyWidth := fun p => p.1.fst) (inWidth := fun p => inLen p.1.fst)
    (outWidth := fun p => p.1.fst) (count := fun p => count p.1.fst)
    (indexBits := fun p => Nat.log 2 (count p.1.fst) + 1)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact ((isPPTOn_sampleDyadicIndex (bound := fun p : ℕ × List Bool => hops p.1)
    (by polytime)).isOraclePPTOn (Operation := Unit)).bind_with
    (IsOraclePPTOn.ite (by polytime) hchild
      ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn))

/-- The uniform reduction has exact loss equal to the product of its two fair-bit sampling
ranges, `dyadicSize (hops n) * dyadicSize (count n)`. Every rejected index contributes the same
result on both sides. By `dyadicSize bound = 2 ^ (Nat.log 2 bound + 1)`, this factor is at most
`4 * hops n * count n` for positive `hops n` and `count n`, and equals `4 * hops n * count n`
when both `hops n` and `count n` are powers of two. -/
theorem advantage_cascade_eq_dyadic
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher} (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ query, valid n query = true → query.length ≤ hops n * inLen n)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n)) :
    let reduction := cascadeDistinguisher valid inLen hops count family adversary
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
      (ProbComp.eval (prfIdealGameOn valid id adversary n)) =
    (↑(dyadicSize (hops n) * dyadicSize (count n)) : NNReal) *
      Game.advantage (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  let reduction := cascadeDistinguisher valid inLen hops count family adversary
  let bits k := Nat.log 2 (count k) + 1
  let atDepth i := cascadeChildDistinguisher valid inLen (fun _ => i) count bits family adversary
  let run (B : OracleDistinguisher) (challenge : BitString (inLen n) → BitString n) :=
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
      (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle (inLen n) challenge req.2)))
      (B n [])
  let mix (games : ℕ → Game) :=
    (PMF.uniformOfFintype (Fin (dyadicSize (hops n)))).bind fun i =>
      if i.val < hops n then games i.val else PMF.pure false
  have hmix (source : PMF (BitString (inLen n) → BitString n)) :
      source.bind (run reduction) = mix (fun i => source.bind (run (atDepth i))) := by
    simp only [run, reduction, cascadeDistinguisher, OracleComp.evalWith_bind,
      ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map, Function.comp_def, mix]
    rw [PMF.bind_comm source]
    congr 1 with i : 1
    split_ifs
    · rfl
    · simp only [OracleComp.evalWith_pure, PMF.bind_const]
  have hfixedLen (key block : List Bool) (hk : key.length = n) (hb : block.length = inLen n) :
      (family key block).length = n :=
    (hlength key block (by rw [hk, hb])).trans hk
  obtain ⟨hreal, hideal⟩ := eval_cascadeReduction_games inLen family reduction n hfixedLen
  have hrealMix : ProbComp.eval (prfRealGame inLen family reduction n) =
      mix (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n)) :=
    hreal.trans ((hmix _).trans (congrArg mix (funext fun i =>
      (eval_cascadeReduction_games inLen family (atDepth i) n hfixedLen).1.symm)))
  have hidealMix : ProbComp.eval (prfIdealGame inLen id reduction n) =
      mix (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n)) :=
    hideal.trans ((hmix _).trans (congrArg mix (funext fun i =>
      (eval_cascadeReduction_games inLen family (atDepth i) n hfixedLen).2.symm)))
  have hsigned := Game.succProbability_hybrid_reduction
    (fun i => ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n i))
    (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n))
    (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n))
    (hops n) (dyadicSize (hops n)) (lt_dyadicSize _).le (dyadicSize (count n) : ℝ)
    (fun i _ => succProbability_cascadePrefixHybridGame_succ_eq valid inLen (fun _ => i)
      count bits family adversary n hwidth halign hlength hpf hbudget (lt_dyadicSize _).le)
  change _ = _ * ((Game.succProbability
    (mix (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n))) : ℝ) -
    Game.succProbability (mix (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n))))
    at hsigned
  rw [← hrealMix, ← hidealMix, eval_cascadePrefixHybridGame_zero,
    eval_cascadePrefixHybridGame_eq_ideal family adversary hcut] at hsigned
  exact Game.advantage_eq_mul_of_sub_eq
    (by simpa only [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul] using hsigned)

/-- Boneh–Shoup's prefix-free cascade security, [BonehShoup2023], v0.6, Theorem 6.4
(printed p. 229), on a polynomial-time decidable domain of aligned words with a unary
polynomial-time block cap. The base PRF's key and output widths are both `n` bits. A
single strict fair-coin reduction samples both indices from dyadic ranges whose product
is polynomially bounded. Block width need only be positive eventually. -/
theorem PseudorandomFunctionOver.prefixFree_cascade
    {valid : ℕ → List Bool → Bool} {inLen hops : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver inLen id family)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hhops : ComputableInPolyTime hops encUnary encUnary)
    (hwidth : ∀ᶠ n in Filter.atTop, 0 < inLen n)
    (halign : ∀ n query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ n query, valid n query = true → query.length ≤ hops n * inLen n) :
    PrefixFreePseudorandomFunctionOn valid id (cascadeFamily inLen family) := by
  refine ⟨computableInPolyTime_cascadeFamily hIn hF.length_eq hF.polyTime,
    fun key query _ => length_cascadeFamily hF.length_eq key query, ?_⟩
  intro adversary hA
  obtain ⟨count, hcount, _, hbudget⟩ := hA.1.exists_computable_queryBound
  let reduction := cascadeDistinguisher valid inLen hops count family adversary
  have hppt := isOraclePPT_cascadeDistinguisher hvalid hIn hhops hcount
    hF.length_eq hF.polyTime hA.1
  have _ := hF.secure reduction hppt
  negligible eventually (hwidth.mono fun n hn => by
    have hq : (adversary n []).IsQueryBounded (count n) := by
      simpa only [List.length_nil, Nat.add_zero] using (hbudget n []).1
    exact (advantage_cascade_eq_dyadic n hn (halign n) (hcut n) hF.length_eq (hA.2 n) hq).le)

/-- Existential-free double-sum hybrid bound for the prefix-free cascade at a fixed security
parameter `n`: for positive block width `inLen n`, a prefix-free client making at most `count`
queries on aligned words of at most `hops` blocks has cascade advantage at most the sum over
`depth ∈ Finset.range hops` and `channel ∈ Finset.range count` of the single-key PRF advantage of
`cascadeChildDistinguisherAt`. Each grid point preserves the query budget
(`isQueryBounded_cascadeChildDistinguisherAt`), and `isOraclePPTOn_cascadeChildDistinguisherAt`
certifies a single index-uniform strict oracle-PPT machine when `(depth, count, channel)` are
supplied as explicit input/advice. -/
theorem advantage_cascade_le_sum
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (n hops count : ℕ) (hwidth : 0 < inLen n)
    (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ query, valid n query = true → query.length ≤ hops * inLen n)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded count) :
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
      (ProbComp.eval (prfIdealGameOn valid id adversary n)) ≤
    ∑ depth ∈ Finset.range hops, ∑ channel ∈ Finset.range count,
      let reduction :=
        cascadeChildDistinguisherAt valid inLen depth count channel family adversary
      Game.advantage
        (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  have hfixedLen (key block : List Bool) (hk : key.length = n) (hb : block.length = inLen n) :
      (family key block).length = n :=
    (hlength key block (by rw [hk, hb])).trans hk
  rw [← eval_cascadePrefixHybridGame_zero, ← eval_cascadePrefixHybridGame_eq_ideal family
    adversary hcut]
  refine (Game.advantage_hybrid_le_sum
    (fun d => ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n d)) hops).trans
    (Finset.sum_le_sum fun depth _ => ?_)
  obtain ⟨hbefore, hafter⟩ := eval_cascadePrefixHybridGame_eq_polyMulti valid inLen (fun _ => depth)
    (fun _ => count) family adversary n hwidth halign hlength hpf hbudget
  rw [hbefore, hafter]
  exact advantage_prfPolyMulti_le_sum (outLen := id) (count := fun _ => count) hfixedLen
    (fun m aux => encodedCascadeChildRouter (valid m) inLen family m depth (adversary m aux))

/-- Non-uniform (per-`n`, `O(log (hops * count))`-bit-advised) pointwise corollary of
`advantage_cascade_le_sum`, achieving the exact `hops * count` factor of [BonehShoup2023], v0.6,
Theorem 6.4, equation (6.15) (printed p. 229) at a fixed security parameter `n`.

Unlike the single uniform elementary wrapper `B` in Boneh-Shoup (6.15), this statement chooses
`(depth, channel)` after `(family, adversary, n)` by maximizing over `Fin hops × Fin count`.
Because the maximizing indices may vary with `n` (and are not proved computable in polynomial time
from `n`), it does not yield a single uniform `OracleDistinguisher` across `n` and cannot feed
`PseudorandomFunctionOver.secure` or `Game.IndistinguishableWithin.of_reduction`. Use
`isOraclePPTOn_cascadeChildDistinguisherAt` as the single index-uniform advised strict oracle-PPT
certificate (taking `(depth, count, channel)` as explicit input/advice); constant-index
`isOraclePPT_cascadeChildDistinguisherAt` certifies fixed `n`-independent indices only and does not
certify an `n`-varying argmax. For a single uniform strict oracle-PPT reduction across all `n`, use
`cascadeDistinguisher` with `advantage_cascade_eq_dyadic` (paying up to a `4x` fair-coin dyadic
sampling factor). -/
theorem advantage_cascade_le_pointwise
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (n hops count : ℕ) (hhops : 0 < hops) (hcount : 0 < count)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ query, valid n query = true → query.length ≤ hops * inLen n)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded count) :
    ∃ depth < hops, ∃ channel < count,
      let reduction :=
        cascadeChildDistinguisherAt valid inLen depth count channel family adversary
      Game.advantage
        (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
        (ProbComp.eval (prfIdealGameOn valid id adversary n)) ≤
      (hops * count : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  let advantage (p : Fin hops × Fin count) :=
    let reduction :=
      cascadeChildDistinguisherAt valid inLen p.1.val count p.2.val family adversary
    Game.advantage (ProbComp.eval (prfRealGame inLen family reduction n))
      (ProbComp.eval (prfIdealGame inLen id reduction n))
  have : Nonempty (Fin hops × Fin count) := ⟨(⟨0, hhops⟩, ⟨0, hcount⟩)⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ advantage Finset.univ_nonempty
  refine ⟨p.1.val, p.1.isLt, p.2.val, p.2.isLt, ?_⟩
  refine (advantage_cascade_le_sum n hops count hwidth halign hcut hlength hpf hbudget).trans ?_
  calc _ ≤ ∑ _depth ∈ Finset.range hops, ∑ _channel ∈ Finset.range count, advantage p :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun c hc =>
          hp (⟨d, Finset.mem_range.mp hd⟩, ⟨c, Finset.mem_range.mp hc⟩) (Finset.mem_univ _)
    _ = (hops * count : ℕ) * advantage p := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end AdjacentPRF

end Cslib.Crypto
