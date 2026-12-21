/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Protocols.HashChainAuth
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.RepeatedInversion.SlotBound
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational security of Lamport / S/KEY hash-chain authentication

This module upgrades the algebraic hash-chain core in `Cslib.Crypto.Protocols.HashChainAuth`
to asymptotic and concrete computational security on bit strings (`List Bool`).

1. **Polynomial-time S/KEY algorithms (`encVerifierState`, `computableInPolyTime_otp`,
   `computableInPolyTime_initState`, `computableInPolyTime_verifyNext`,
   `computableInPolyTime_advanceNext`, `computableInPolyTime_verifySkip`)**:
   when `f : List Bool → List Bool` is deterministic polynomial time and length-preserving, word
   key derivation (`otp`), initial verifier setup (`initState`), single-step verification
   (`verifyNext`), state advancement (`advanceNext`), and skip verification (`verifySkip` with
   unary skip bound) are all computable in deterministic polynomial time.
2. **Adaptive S/KEY chain authentication (`hashChainAuthGame`, `hashChainInverter`,
   `OneWayPermutation.hashChainAuth_secure`)**: for a chain length schedule `d : ℕ → ℕ`, the
   challenger samples a uniform `n`-bit seed, initializes `st := initState f seed (d n)`, gives the
   forger `st.current = otp f seed (d n) 0`, answers adaptive token-reveal queries `i ∈ [1, d n]`
   with `otp f seed (d n) i`, and accepts any `(skip, tok)` passing `verifySkip f st skip tok`
   such that every revealed step `r ∈ [1, d n]` satisfies `r < skip`. Modeling `f` as a
   `OneWayPermutation` is essential: arbitrary `OneWay` functions can collapse after two steps
   (`CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample`), whereas a one-way
   permutation keeps every intermediate chain value uniform on `{0,1}ⁿ` (via
   `BitString.uniformList_map_of_bijective`, applying equally to TESLA keys `otp f seed n k`) and
   embeds directly into `RepeatedInversion.SlotBound` with concrete loss factor `dyadicSize (d n)`
   via the certified strict-PPT reduction `hashChainInverter` (`isPPT_hashChainInverter`).
3. **Single-state skip unforgeability (`hashChainStateGame`, `hashChainStateInverter`,
   `OneWayPermutation.hashChainState_secure`)**: at any fixed polynomial-time step schedule
   `s n < d n`, bridging `Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment` gives
   an exact factor-`1` reduction from forging on `⟨otp f seed (d n) (s n), s n, d n⟩` to inverting
   a `OneWayPermutation`.

## Main definitions

* `Cslib.Crypto.encVerifierState`: word encoding of `Protocols.HashChainAuth.VerifierState`.
* `Cslib.Crypto.hashChainAuthGame`, `Cslib.Crypto.hashChainInverter`: adaptive S/KEY chain
  authentication game and its certified strict-PPT reduction to inverting `f`.
* `Cslib.Crypto.hashChainStateGame`, `Cslib.Crypto.hashChainStateInverter`: fixed-state
  `verifySkip` game and its factor-`1` strict-PPT reduction.

## Main results

* `Cslib.Crypto.succProbability_hashChainAuthGame_eq_zero_of_zero`,
  `Cslib.Crypto.succProbability_hashChainAuthGame_le`,
  `Cslib.Crypto.OneWayPermutation.hashChainAuth_secure`: degenerate `d n = 0` vanishing, concrete
  `dyadicSize (d n)` bound (for any length-preserving bijection), and asymptotic adaptive security
  of S/KEY hash-chain authentication from any `OneWayPermutation`.
* `Cslib.Crypto.succProbability_hashChainStateGame_le`,
  `Cslib.Crypto.OneWayPermutation.hashChainState_secure`: exact factor-`1` concrete bound (for any
  length-preserving bijection) and asymptotic security for fixed-state `verifySkip` verification.

## References

* [BonehShoup2023], Section 13.4.1 (Attack Game 13.3, Lemma 13.5, pp. 539–540) and Exercise 14.15
  (p. 612), via `Cslib.Crypto.repeatedIterateExperiment`.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Crypto.Protocols.HashChainAuth Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Encodings and polynomial-time hash-chain operations -/

/-- Framed raw bit string `current`, framed unary `step`, and unary `limit` for `VerifierState`.
Unary counters keep iterated chain verification up to `limit` in polynomial time. -/
enc_structure encVerifierState : VerifierState (List Bool) where
  current : encBits,
  step : encUnary,
  limit : encUnary

/-- Framed raw bit string `seed`, framed unary `limit`, and unary `step` (`otp` inputs). -/
abbrev encOtpArgs : (List Bool × ℕ × ℕ) ↪ List Bool :=
  encProd encBits (encProd encUnary encUnary)

/-- Framed `encVerifierState`, framed unary `skip`, and raw bit string `token` (`verifySkip`). -/
abbrev encSkipArgs : (VerifierState (List Bool) × ℕ × List Bool) ↪ List Bool :=
  encProd encVerifierState (encProd encUnary encBits)

/-- Framed unary `skip` followed by raw bit string `token` (hash-chain forger outputs). -/
abbrev encHashChainOut : (ℕ × List Bool) ↪ List Bool :=
  encProd encUnary encBits

/-- Framed unary `n` followed by `encVerifierState` `state` (state-based S/KEY forger inputs). -/
abbrev encHashChainStateIn : (ℕ × VerifierState (List Bool)) ↪ List Bool :=
  encProd encUnary encVerifierState

/-- An adaptive S/KEY hash-chain forger: given `(n, anchor)`, it adaptively queries token steps
via its function oracle and outputs `(skip, tok)`. -/
abbrev HashChainForger := ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)

/-- A non-oracle S/KEY forger attacking a given `VerifierState`. -/
abbrev HashChainStateForger := ℕ → VerifierState (List Bool) → ProbComp (ℕ × List Bool)

private theorem eval_map_iterate_sampleList {f : List Bool → List Bool}
    (hf : Function.Bijective f) (hlen : ∀ word, (f word).length = word.length)
    (m n : ℕ) : ProbComp.eval (f^[m] <$> BitString.sampleList n) = BitString.uniformList n := by
  rw [ProbComp.eval_map, BitString.eval_sampleList]
  exact BitString.uniformList_map_of_bijective f^[m] (hf.iterate m)
    (congrFun (Function.iterate_invariant (g := List.length) (funext hlen) m)) n

/-- Iterating a length-preserving polytime word map a unary-computed number of times is polytime. -/
@[local fun_prop]
private theorem computableInPolyTime_iter_length_eq {α : Type} {enc : α ↪ List Bool}
    {f : List Bool → List Bool} {k : α → ℕ} {x : α → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => f^[k a] (x a)) enc encBits :=
  ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) hk hx hf
    (fun _ => by simp [hlen])

section PolyTime

variable {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
  (hlen : ∀ word, (f word).length = word.length)
include hf hlen

/-- Hash-chain token derivation `otp` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_otp :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => otp f p.1 p.2.1 p.2.2) encOtpArgs
      encBits := by
  realize_ppt [otp]

/-- Initial S/KEY verifier setup `initState` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_initState :
    ComputableInPolyTime (fun p : List Bool × ℕ => initState f p.1 p.2)
      (encProd encBits encUnary) encVerifierState := by
  realize_ppt [initState, otp]

/-- Skip S/KEY verification `verifySkip` is deterministic polynomial time when `skip` is unary. -/
theorem computableInPolyTime_verifySkip :
    ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => verifySkip f p.1 p.2.1 p.2.2)
      encSkipArgs encBool := by
  realize_ppt [verifySkip]

end PolyTime

/-- Single-step S/KEY verification `verifyNext` is deterministic polynomial time. -/
theorem computableInPolyTime_verifyNext {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (fun p : VerifierState (List Bool) × List Bool => verifyNext f p.1 p.2)
      (encProd encVerifierState encBits) encBool := by
  realize_ppt [verifyNext]

/-- Advancing the S/KEY verifier state `advanceNext` is computable in deterministic polynomial
time. -/
theorem computableInPolyTime_advanceNext :
    ComputableInPolyTime
      (fun p : List Bool × VerifierState (List Bool) => advanceNext p.1 p.2)
      (encProd encBits encVerifierState) encVerifierState := by
  realize_ppt [advanceNext]

/-! ### Adaptive S/KEY hash-chain security game and reduction -/

/-- Decoded unary step index of a hash-chain reveal request. -/
def hashChainRequestStep (req : Unit × List Bool) : ℕ :=
  Decoder.unary.decode req.2

/-- Token-reveal oracle for an S/KEY chain of depth `d n`: queries for steps `1 ≤ i ≤ d n`
receive `otp f seed (d n) i`, and out-of-range queries receive the empty word. -/
def hashChainOracle (f : List Bool → List Bool) (d : ℕ → ℕ) (seed : List Bool)
    (n : ℕ) (req : Unit × List Bool) : List Bool :=
  let step := hashChainRequestStep req
  if 1 ≤ step ∧ step ≤ d n then otp f seed (d n) step else []

/-- Freshness predicate for an adaptive S/KEY claim `(skip, _)`: every valid revealed token query
`r ∈ [1, D]` in `log` must have strictly smaller step `r < skip`. -/
def hashChainFresh (D skip : ℕ)
    (log : List ((Unit × List Bool) × List Bool)) : Bool :=
  log.all fun entry =>
    let step := hashChainRequestStep entry.1
    !(decide (1 ≤ step) && decide (step ≤ D)) || decide (step < skip)

/-- Adaptive S/KEY hash-chain authentication experiment at security parameter `n`. The challenger
samples a uniform `n`-bit seed, hands `adversary` the anchor `(initState f seed (d n)).current`,
answers adaptive reveal queries via `hashChainOracle`, and accepts any valid `verifySkip` output
`(skip, tok)` strictly beyond all revealed chain steps. -/
noncomputable def hashChainAuthGame (f : List Bool → List Bool) (d : ℕ → ℕ)
    (adversary : HashChainForger) (n : ℕ) : ProbComp Bool := do
  let seed ← BitString.sampleList n
  let st := initState f seed (d n)
  let out ← ProbOracleComp.runLogWith (adversary n st.current)
    (fun _ req => some (pure (hashChainOracle f d seed n req)))
  let (skip, tok) := out.1
  return verifySkip f st skip tok && hashChainFresh (d n) skip out.2

/-- Map S/KEY step indices to 0-based chain positions for `RepeatedInversion` (`n = 1` chain of
depth `D`). Valid steps `1 ≤ i ≤ D` map to `D - i < D`; out-of-range steps map to `D`. -/
private def chainIdx (D i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ D then D - i else D

/-- Typed adversary adapter translating `HashChainForger` into `RepeatedInversion`'s query/claim
type `Unit × List Bool` using unary step encoding on the output claim. -/
private noncomputable def toRepeatedForger (n : ℕ) (adversary : HashChainForger) :
    List (List Bool) → ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      ((Unit × List Bool) × List Bool) :=
  fun ys => do
    let out ← adversary n (ys.getD 0 [])
    return (((), encUnary out.1), out.2)

/-- Word-level S/KEY reduction inverting `f` from an adaptive `HashChainForger`: guesses a chain
position `g ← sampleDyadicIndex (d n)`, plants challenge `c` at step `d n - g - 1` (anchor
`f^[d n - 1 - g] c`), simulates tokens for steps `1 ≤ step < d n - g`, and iterates the forger's
claim back to preimage level `g`. -/
noncomputable def hashChainInverter (f : List Bool → List Bool) (d : ℕ → ℕ)
    (adversary : HashChainForger) : Inverter := fun n c => do
  let g ← ProbComp.sampleDyadicIndex (d n)
  if g < d n then do
    let anchor := f^[d n - 1 - g] c
    let out ← ((adversary n anchor).runState fun req (_ : Unit) =>
      let step := hashChainRequestStep req
      if 1 ≤ step ∧ step < d n - g then
        return (f^[d n - step - g - 1] c, ())
      else
        return ([], ())).run ()
    let (skip, tok) := out.1
    if d n - g ≤ skip ∧ skip ≤ d n then
      return f^[skip - (d n - g)] tok
    else
      return []
  else
    return []

private structure ChainCtx where
  param : ℕ
  challenge : List Bool
  guess : ℕ

private enc_structure encChainCtx : ChainCtx where
  param : encUnary,
  challenge : encBits,
  guess : encUnary

private def chainPrepare (f : List Bool → List Bool) (d : ℕ → ℕ) (ctx : ChainCtx) :
    ℕ × List Bool :=
  (ctx.param, f^[d ctx.param - 1 - ctx.guess] ctx.challenge)

private def chainHandler (f : List Bool → List Bool) (d : ℕ → ℕ) (ctx : ChainCtx) :
    Unit × List Bool → Unit → ProbComp (List Bool × Unit) := fun req _ =>
  let step := hashChainRequestStep req
  if 1 ≤ step ∧ step < d ctx.param - ctx.guess then
    pure (f^[d ctx.param - step - ctx.guess - 1] ctx.challenge, ())
  else
    pure ([], ())

private def chainPost (f : List Bool → List Bool) (d : ℕ → ℕ)
    (r : ChainCtx × (ℕ × List Bool) × Unit) : List Bool :=
  let (ctx, (skip, tok), _) := r
  if d ctx.param - ctx.guess ≤ skip ∧ skip ≤ d ctx.param then
    f^[skip - (d ctx.param - ctx.guess)] tok
  else
    []

/-- `hashChainInverter` runs in uniform strict PPT whenever `f`, `d`, and `adversary` do. -/
theorem isPPT_hashChainInverter {f : List Bool → List Bool} {d : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    {adversary : HashChainForger} (hadversary : IsOraclePPT encHashChainOut adversary) :
    IsPPT encBits (hashChainInverter f d adversary) := by
  have hprep : ComputableInPolyTime (chainPrepare f d) encChainCtx (encProd encUnary encBits) :=
    ComputableInPolyTime.prod (by realize_ppt)
      (computableInPolyTime_iter_length_eq hf hlen (by realize_ppt) (by realize_ppt))
  have hhand : IsPPTOn (encHandlerCall encChainCtx encUnit encUnit) (encProd encBits encUnit)
      (fun p => chainHandler f d p.1 p.2.1 p.2.2) := by
    realize_ppt [chainHandler, hashChainRequestStep]
  have hrun := IsOraclePPT.isPPTOn_runState (resources := fun ctx _ => ctx.challenge.length)
    hadversary hprep hhand (ComputableInPolyTime.const ())
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt) fun ctx req _ _ res hres => by
      dsimp only [chainHandler] at hres
      split_ifs at hres <;>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
        subst hres
      · exact ⟨trivial, (congrFun (Function.iterate_invariant (funext hlen) _) _).le,
          Nat.le_add_right _ _⟩
      · simp
  have hpost : ComputableInPolyTime (chainPost f d)
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encBits := by
    have hiter := computableInPolyTime_iter_length_eq
      (enc := encProd encChainCtx (encProd (encProd encUnary encBits) encUnit))
      (k := fun r => (Prod.fst r.2).1 - (d r.1.param - r.1.guess)) (x := fun r => (Prod.fst r.2).2)
      hf hlen (by realize_ppt) (by realize_ppt)
    realize_ppt [chainPost]
  exact (IsPPTOn.isPPT (program := fun n c => do
      let g ← ProbComp.sampleDyadicIndex (d n)
      if g < d n then
        let ctx : ChainCtx := ⟨n, c, g⟩
        let out ← ((adversary (chainPrepare f d ctx).1 (chainPrepare f d ctx).2).runState
          (fun req s => chainHandler f d ctx req s)).run ()
        return chainPost f d (ctx, out)
      else return []) (by realize_ppt)).congr fun n c => by
    simp only [chainPrepare, chainHandler, chainPost, hashChainInverter, apply_ite pure]

private theorem chainIdx_div {D i : ℕ} (hD : 0 < D) :
    chainIdx D i / D = if 1 ≤ i ∧ i ≤ D then 0 else 1 := by
  unfold chainIdx
  split_ifs with h
  · exact Nat.div_eq_of_lt (by omega)
  · exact Nat.div_self hD

private theorem chainIdx_mod {D i : ℕ} :
    chainIdx D i % D = if 1 ≤ i ∧ i ≤ D then D - i else 0 := by
  unfold chainIdx
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_self D

private theorem eval_hashChainAuthGame_eq_repeated (f : List Bool → List Bool) {D n : ℕ}
    (hD : 0 < D) (adversary : HashChainForger) :
    ProbComp.eval (hashChainAuthGame f (fun _ => D) adversary n) =
      ProbComp.eval (repeatedIterateUnrevealedExperiment
        (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
        (BitString.sampleList n) f 1 D (toRepeatedForger n adversary)) := by
  simp only [hashChainAuthGame, repeatedIterateUnrevealedExperiment, forgeExperiment,
    chainKeyGen, OracleComp.replicate_succ, OracleComp.replicate_zero, List.map_cons,
    List.map_nil, toRepeatedForger, bind_pure_comp, ProbOracleComp.runLogWith_map,
    initState, otp, Nat.sub_zero, List.getD_cons_zero, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  have hsign : (chainSigner (fun q : Unit × List Bool =>
        chainIdx D (hashChainRequestStep q)) f D) [seed] =
      fun _ req => some (pure (hashChainOracle f (fun _ => D) seed n req)) := by
    funext _ req
    simp only [chainSigner, Signer.ofSign_apply, hashChainOracle, chainSlot,
      chainIdx_div hD, chainIdx_mod, otp]
    split_ifs <;> simp [default]
  rw [hsign]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨skip, tok⟩, log⟩ _ => congrArg PMF.pure ?_
  have hreq : hashChainRequestStep ((), encUnary skip) = skip := Decoder.unary.decode_enc skip
  simp only [verifySkip, chainVerify, hashChainFresh, chainUnrevealed, Prod.map_apply, id_eq,
    hreq, chainIdx_div hD, chainIdx_mod, Nat.zero_add]
  split_ifs with h
  · rw [show D - (D - skip) = skip by omega]
    by_cases htok : f^[skip] tok = f^[D] seed
    · simp only [htok, h.2, Nat.lt_of_lt_of_le Nat.zero_lt_one h.1, and_self, decide_true,
        List.getElem?_cons_zero, beq_self_eq_true, Bool.true_and]
      congr 1 with entry
      split_ifs <;> grind
    · simp [htok, Ne.symm htok]
  · simp [show ¬ (0 < skip ∧ skip ≤ D ∧ f^[skip] tok = f^[D] seed) by omega]

private noncomputable def hashChainBranch (f : List Bool → List Bool) (D n g : ℕ)
    (adversary : HashChainForger) (c : List Bool) : ProbComp (List Bool) := do
  let anchor := f^[D - 1 - g] c
  let out ← ((adversary n anchor).runState fun req (_ : Unit) =>
    let step := hashChainRequestStep req
    if 1 ≤ step ∧ step < D - g then
      return (f^[D - step - g - 1] c, ())
    else
      return ([], ())).run ()
  let (skip, tok) := out.1
  if D - g ≤ skip ∧ skip ≤ D then
    return f^[skip - (D - g)] tok
  else
    return []

private theorem eval_slotInverter_eq_branch (f : List Bool → List Bool) {D n g : ℕ}
    (hD : 0 < D) (hg : g < D) (adversary : HashChainForger) (c : List Bool) :
    ProbComp.eval (slotInverter (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
      (BitString.sampleList n) f 1 D g (toRepeatedForger n adversary) c) =
    ProbComp.eval (hashChainBranch f D n g adversary c) := by
  let ans (req : Unit × List Bool) : List Bool :=
    if 1 ≤ hashChainRequestStep req ∧ hashChainRequestStep req < D - g then
      f^[D - hashChainRequestStep req - g - 1] c else []
  have hst : (fun req (_ : Unit) =>
      if 1 ≤ hashChainRequestStep req ∧ hashChainRequestStep req < D - g then
        (pure (f^[D - hashChainRequestStep req - g - 1] c, ()) : ProbComp (List Bool × Unit))
      else pure ([], ())) = fun req => StateT.lift (pure (ans req)) :=
    funext fun _ => funext fun _ => by dsimp only [ans]; split_ifs <;> simp [StateT.lift]
  have horacle (req : Unit × List Bool) :
      (if chainIdx D (hashChainRequestStep req) / D = 0 then
          if g < chainIdx D (hashChainRequestStep req) % D then
            f^[chainIdx D (hashChainRequestStep req) % D - g - 1] c else []
        else chainSlot f D [[]] (chainIdx D (hashChainRequestStep req))) = ans req := by
    simp only [ans, chainIdx_div hD, chainIdx_mod, chainSlot,
      show (default : List Bool) = [] from rfl]
    split_ifs <;> first | omega | simp
  simp only [slotInverter, hashChainBranch, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg,
    Nat.sub_zero, Nat.sub_self, OracleComp.replicate_zero, toRepeatedForger,
    List.map_nil, List.nil_append, List.getD_cons_zero, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, pmf_norm]
  rw [hst, ProbOracleComp.runState_lift]
  simp only [pmf_norm, show (default : List Bool) = [] from rfl, horacle]
  refine PMF.bind_congr_on_support _ _ _ fun (out : ℕ × List Bool) _ => ?_
  simp only [hashChainRequestStep, Decoder.unary.decode_enc, chainIdx_div hD, chainIdx_mod]
  split_ifs <;> simp only [pmf_norm] <;> grind

/-- When the chain length schedule satisfies `d n = 0`, no adaptive forger can win
`hashChainAuthGame` (`0 < skip` conflicts with `0 + skip ≤ 0`). -/
theorem succProbability_hashChainAuthGame_eq_zero_of_zero (f : List Bool → List Bool)
    (d : ℕ → ℕ) (adversary : HashChainForger) {n : ℕ} (hdz : d n = 0) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) = 0 := by
  suffices ProbComp.eval (hashChainAuthGame f d adversary n) true = 0 by
    simp [Game.succProbability, this]
  simp only [hashChainAuthGame, hdz, pmf_norm]
  refine PMF.bind_apply_of_forall _ fun seed =>
    PMF.bind_apply_of_forall _ fun ⟨⟨skip, tok⟩, _⟩ => ?_
  refine PMF.pure_apply_of_ne _ _ ?_
  simp only [verifySkip, initState, Nat.zero_add, ne_eq, eq_comm (a := true), Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- Concrete adaptive security bound for `hashChainAuthGame`: for any length-preserving bijection
`f`, any `HashChainForger` wins at security parameter `n` with probability at most
`dyadicSize (d n)` times the inversion success of `hashChainInverter f d adversary` against `f`. -/
theorem succProbability_hashChainAuthGame_le {f : List Bool → List Bool}
    (hf : Function.Bijective f) (hlen : ∀ word, (f word).length = word.length)
    (d : ℕ → ℕ) (adversary : HashChainForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
      dyadicSize (d n) *
        Game.succProbability
          (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
  by_cases hD : 0 < d n
  · rw [show hashChainAuthGame f d adversary n = hashChainAuthGame f (fun _ => d n) adversary n by
        simp only [hashChainAuthGame, hashChainOracle],
      eval_hashChainAuthGame_eq_repeated f hD adversary]
    refine (succProbability_repeatedIterateUnrevealedExperiment_of_injective _ _ hf.injective 1 hD
      (toRepeatedForger n adversary)).trans_le ?_
    refine le_trans (by
      simpa only [one_mul] using succProbability_repeatedIterateExperiment_le_sum
        (fun q : Unit × List Bool => chainIdx (d n) (hashChainRequestStep q))
        (BitString.sampleList n) f 1 hD (toRepeatedForger n adversary)) ?_
    let branch (g : ℕ) : Game :=
      ProbComp.eval (inversionExperiment (BitString.sampleList n) f
        (if g < d n then hashChainBranch f (d n) n g adversary else fun _ => pure []))
    have hcomm : ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (d n)))).bind fun g => branch g.val := by
      simp only [inversionGame, inversionExperiment, hashChainInverter, branch,
        ProbComp.eval_sampleDyadicIndex, BitString.eval_sampleList, pmf_norm]
      pmf_swap with g
      split_ifs <;> simp [hashChainBranch, pmf_norm]
    rw [hcomm, Game.succProbability_uniform, Fintype.card_fin,
      mul_div_cancel₀ _ (by exact_mod_cast (dyadicSize_pos (d n)).ne'),
      Fin.sum_univ_eq_sum_range (fun g => Game.succProbability (branch g))]
    refine (Finset.sum_congr rfl fun g hg => ?_).trans_le
      (Finset.sum_le_sum_of_subset (Finset.range_mono (lt_dyadicSize (d n)).le))
    have hg' : g < d n := Finset.mem_range.mp hg
    simp only [branch, hg', ↓reduceIte, Nat.mod_eq_of_lt hg', Experiment.succProbability]
    congr 1
    simp only [inversionExperiment, pmf_norm, eval_map_iterate_sampleList hf hlen,
      BitString.eval_sampleList, eval_slotInverter_eq_branch f hD hg' adversary]
    exact PMF.bind_congr_on_support _ _ _ fun c _ =>
      PMF.bind_congr_on_support _ _ _ fun z _ =>
        congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  · exact (succProbability_hashChainAuthGame_eq_zero_of_zero f d adversary
      (Nat.eq_zero_of_not_pos hD)).trans_le zero_le

/-- Asymptotic S/KEY hash-chain security: if `f` is a `OneWayPermutation` and `d` is a
polynomial-time chain depth schedule, every strict oracle-PPT forger wins `hashChainAuthGame` with
negligible probability. -/
theorem OneWayPermutation.hashChainAuth_secure {f : List Bool → List Bool}
    (hf : OneWayPermutation f) {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (adversary : HashChainForger) (hadversary : IsOraclePPT encHashChainOut adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) := by
  have hinv := hf.oneWay.inversion_negligible _
    (isPPT_hashChainInverter hf.oneWay.polyTime hf.length_eq hd hadversary)
  negligible using succProbability_hashChainAuthGame_le hf.bijective hf.length_eq d adversary

/-! ### Fixed-state skip unforgeability (bridging `probComp_verifySkip_le_inversionExperiment`) -/

/-- Non-oracle S/KEY unforgeability experiment at a fixed intermediate step `s n < d n`:
given `⟨otp f seed (d n) (s n), s n, d n⟩`, the forger tries to output `(skip, tok)` passing
`verifySkip`. -/
noncomputable def hashChainStateGame (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) (n : ℕ) : ProbComp Bool := do
  if s n < d n then
    let seed ← BitString.sampleList n
    let st : VerifierState (List Bool) := ⟨otp f seed (d n) (s n), s n, d n⟩
    let p ← adversary n st
    return verifySkip f st p.1 p.2
  else
    return false

/-- Exact factor-`1` inverter reducing `hashChainStateGame` to inverting `f`: sets
`st := ⟨c, s n, d n⟩`, runs `adversary n st`, and returns `f^[skip - 1] tok`. -/
noncomputable def hashChainStateInverter (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) : Inverter := fun n c => do
  if s n < d n then
    let p ← adversary n ⟨c, s n, d n⟩
    return f^[p.1 - 1] p.2
  else
    return []

/-- `hashChainStateInverter` is uniform strict PPT whenever `f`, `d`, `s`, and `adversary` are. -/
theorem isPPT_hashChainStateInverter {f : List Bool → List Bool} {d s : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {adversary : HashChainStateForger}
    (hadversary : IsPPTOn encHashChainStateIn encHashChainOut (fun p => adversary p.1 p.2)) :
    IsPPT encBits (hashChainStateInverter f d s adversary) :=
  IsPPTOn.isPPT (by realize_ppt [hashChainStateInverter])

/-- Exact factor-`1` concrete bound connecting `hashChainStateGame` to `inversionGame` for any
length-preserving bijection `f`, via
`Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment`. -/
theorem succProbability_hashChainStateGame_le {f : List Bool → List Bool}
    (hf : Function.Bijective f) (hlen : ∀ word, (f word).length = word.length)
    (d s : ℕ → ℕ) (adversary : HashChainStateForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (inversionGame f (hashChainStateInverter f d s adversary) n)) := by
  by_cases hs : s n < d n
  · refine Game.succProbability_mono ?_
    have hprot := Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment
      (BitString.sampleList n) f hs (adversary n)
    simp only [hashChainStateGame, inversionGame, inversionExperiment, hashChainStateInverter,
      hs, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList] at hprot ⊢
    rw [eval_map_iterate_sampleList hf hlen] at hprot
    convert hprot
  · simp [hashChainStateGame, hs, Game.succProbability]

/-- Fixed-state S/KEY `verifySkip` verification is asymptotically unforgeable under any
`OneWayPermutation`. -/
theorem OneWayPermutation.hashChainState_secure {f : List Bool → List Bool}
    (hf : OneWayPermutation f) {d s : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (adversary : HashChainStateForger)
    (hadversary : IsPPTOn encHashChainStateIn encHashChainOut (fun p => adversary p.1 p.2)) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) :=
  negligible_of_le (hf.oneWay.inversion_negligible _
    (isPPT_hashChainStateInverter hf.oneWay.polyTime hf.length_eq hd hs hadversary))
    (succProbability_hashChainStateGame_le hf.bijective hf.length_eq d s adversary)

end Cslib.Crypto
