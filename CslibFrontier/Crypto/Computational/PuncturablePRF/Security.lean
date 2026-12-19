/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Selective punctured-point pseudorandomness for word-level GGM PPRFs

This module formalizes uniform strict-PPT **selective punctured-point pseudorandomness** for the
word-level GGM puncturable PRF (`Cslib.Crypto.GGM.ggmPunctureWord`, `GGM.eval`), proved by a
certified strict-PPT hybrid reduction to `Cslib.Crypto.PseudorandomGenerator` (cf. [GGM1986],
extended with co-path puncturing as in Sahai–Waters 2014 / Boneh–Waters 2013 / KPTZ 2013).

## Security game and scope

An adversary `A : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ` runs in two uniform
strict-PPT stages:

1. **Challenge selection:** given `1ⁿ`, `A.choose ()` outputs a punctured point `x*` and saved
   state. If `x*.length ≠ inLen n`, both experiments immediately output `false` (`0` advantage).
2. **Distinguishing:** given the saved state and `⟨ggmPunctureWord generator key x*, y⟩`, where
   `key` is drawn uniformly from `BitString.sampleList n`, the real experiment sets
   `y = GGM.eval generator key x*` and the ideal experiment draws `y ← BitString.sampleList n`
   independently.

**Selective vs. adaptive scope:** `x*` is committed in stage 1 before the secret key or any PRF
evaluations are revealed (selective single-point security); adaptive puncturing is not claimed here.

## Main definitions

* `Cslib.Crypto.GGM.PuncturedChallenge`, `Cslib.Crypto.GGM.encPuncturedChallenge`: challenge pair
  `(key, value)` for selective punctured-point distinguishing.
* `Cslib.Crypto.GGM.pprfSelectiveRealGame`, `Cslib.Crypto.GGM.pprfSelectiveIdealGame`: real and
  ideal selective punctured-point experiments.
* `Cslib.Crypto.GGM.SelectivePuncturedSecure`: uniform strict-PPT selective punctured-point
  pseudorandomness predicate.
* `Cslib.Crypto.GGM.pprfHopDistinguisher`: explicit single-hop PRG distinguisher parameterized by
  `idealLeaf : Bool`.
* `Cslib.Crypto.GGM.pprfCopathRealGame`, `Cslib.Crypto.GGM.pprfCopathIdealGame`: real and ideal
  co-path experiments, a key punctured at a selectively chosen point against the point with
  uniform co-path seeds.
* `Cslib.Crypto.GGM.CopathSecure`: uniform strict-PPT co-path pseudorandomness predicate.

## Main results

* `Cslib.Crypto.GGM.isPPT_pprfHopDistinguisher`: uniform strict-PPT certificate for
  `pprfHopDistinguisher`.
* `Cslib.Crypto.GGM.advantage_pprfSelective_le`: concrete `(2 * dyadicSize (inLen n))`-loss hybrid
  bound against `pprfHopDistinguisher` (`idealLeaf = false` and `true`).
* `Cslib.Crypto.GGM.selectivePuncturedSecure_of_indistinguishable`: selective security from any
  efficient, length-doubling indistinguishable generator.
* `Cslib.Crypto.PseudorandomGenerator.ggmSelectivePuncturedSecure`: selective punctured-point
  pseudorandomness from any `PseudorandomGenerator` with `∀ n, 2 * n ≤ length n` (surplus bits
  are truncated to `2 * seed.length`, matching `PseudorandomGenerator.ggm`).
* `Cslib.Crypto.GGM.copathSecure_of_indistinguishable`,
  `Cslib.Crypto.PseudorandomGenerator.ggmCopathSecure`: co-path pseudorandomness (Claim B.2 of
  [GhoshalZhouShiPeng2025]), a key punctured at a selectively chosen point is indistinguishable
  from the point with uniform co-path seeds (`Cslib.Crypto.GGM.CopathSecure`), by the
  `idealLeaf = false` half of the same hybrid chain.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Section 3.2.
* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1,
  Claim B.2.
-/

public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Selective punctured-point challenge: the punctured key `key` and challenge output `value` at
`key.puncturedPoint`. -/
@[ext] structure PuncturedChallenge where
  /-- Key punctured at `key.puncturedPoint`. -/
  key : PuncturedKeyWord
  /-- Challenge evaluation at `key.puncturedPoint` (real `GGM.eval` or uniform random word). -/
  value : List Bool
  deriving DecidableEq

/-- Encoding of `PuncturedChallenge`: `key` (`encPuncturedKeyWord`, framed) followed by `value`
(`encBits`). -/
enc_structure encPuncturedChallenge : PuncturedChallenge where
  key : encPuncturedKeyWord,
  value : encBits

/-- Real selective punctured-point PRF experiment: stage 1 chooses `x*`; if `x*.length = inLen n`,
sample `key ← BitString.sampleList n` and give stage 2 `(ggmPunctureWord generator key x*,
eval generator key x*)`. Out-of-domain targets reject (`false`). -/
@[expose] noncomputable def pprfSelectiveRealGame {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let key ← BitString.sampleList n
    (adversary n).guess state ⟨ggmPunctureWord generator key xStar, eval generator key xStar⟩
  else
    pure false

/-- Ideal selective punctured-point PRF experiment: stage 1 chooses `x*`; if `x*.length = inLen n`,
sample independent `key, y ← BitString.sampleList n` and give stage 2
`(ggmPunctureWord generator key x*, y)`. Out-of-domain targets reject (`false`). -/
@[expose] noncomputable def pprfSelectiveIdealGame {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let key ← BitString.sampleList n
    let y ← BitString.sampleList n
    (adversary n).guess state ⟨ggmPunctureWord generator key xStar, y⟩
  else
    pure false

@[simp] theorem pprfSelectiveRealGame_truncate {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    pprfSelectiveRealGame (fun seed => (generator seed).take (2 * seed.length)) inLen
        adversary n =
      pprfSelectiveRealGame generator inLen adversary n := by
  simp only [pprfSelectiveRealGame, ggmPunctureWord_truncate, eval_truncate]

@[simp] theorem pprfSelectiveIdealGame_truncate {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    pprfSelectiveIdealGame (fun seed => (generator seed).take (2 * seed.length)) inLen
        adversary n =
      pprfSelectiveIdealGame generator inLen adversary n := by
  simp only [pprfSelectiveIdealGame, ggmPunctureWord_truncate]

/-- **Uniform strict-PPT selective punctured-point pseudorandomness** for GGM with target input
length `inLen`: every uniform strict-PPT two-stage adversary choosing `x*` before seeing keys or
evaluations has negligible advantage distinguishing `(ggmPunctureWord generator key x*,
eval generator key x*)` from `(ggmPunctureWord generator key x*, u)` for uniform `n`-bit `u`.
Targets of length other than `inLen n` reject on both sides.

**Scope (selective vs. adaptive):** `x*` is committed before any PRF key or evaluation is revealed;
adaptive puncturing is not claimed. -/
@[expose] def SelectivePuncturedSecure (generator : List Bool → List Bool) (inLen : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ),
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
          (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n))

/-! ### Explicit PRG hybrid games and certified hop reduction -/

private noncomputable def pprfHybridAt {σ : Type} (generator : List Bool → List Bool)
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) (xStar : List Bool) (state : σ) (depth : ℕ) : ProbComp Bool := do
  let front ← OracleComp.replicate depth (BitString.sampleList n)
  let seed ← BitString.sampleList n
  let pk : PuncturedKeyWord :=
    ⟨xStar, front ++ (ggmPunctureWord generator seed (xStar.drop depth)).copath⟩
  let y ← if idealLeaf then BitString.sampleList n
          else pure (eval generator seed (xStar.drop depth))
  A.guess state ⟨pk, y⟩

private noncomputable def pprfHybridGame {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) : ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    pprfHybridAt generator idealLeaf (adversary n) n xStar state depth
  else
    pure false

private noncomputable def pprfFromPair {σ : Type} (generator : List Bool → List Bool)
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) (xStar : List Bool) (state : σ) (depth : ℕ)
    (front : List (List Bool)) (sib next : List Bool) : ProbComp Bool := do
  let back := ggmPunctureWord generator next (xStar.drop (depth + 1))
  let pk : PuncturedKeyWord := ⟨xStar, front ++ sib :: back.copath⟩
  let y ← if idealLeaf then BitString.sampleList n
          else pure (eval generator next (xStar.drop (depth + 1)))
  A.guess state ⟨pk, y⟩

private noncomputable def pprfHopAt {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (challenge : List Bool) : ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let front ← OracleComp.replicate depth (BitString.sampleList n)
    let bit := xStar.getD depth false
    let sib := selectChild n challenge (!bit)
    let next := selectChild n challenge bit
    pprfFromPair generator idealLeaf (adversary n) n xStar state depth front sib next
  else
    pure false

/-- Single-hop PRG distinguisher behind selective punctured-point security. Draws a padded
uniform depth `depth ← sampleDyadicIndex (inLen n)`, runs stage 1 of `adversary`, simulates the
top `depth` co-path sibling seeds uniformly, embeds the PRG `challenge` at `x*[depth]`, completes
the subtree below, and runs stage 2. Out-of-range depths and invalid `x*` lengths reject. -/
noncomputable def pprfHopDistinguisher {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) :
    Distinguisher := fun n challenge => do
  let depth ← ProbComp.sampleDyadicIndex (inLen n)
  if depth < inLen n then
    pprfHopAt generator inLen idealLeaf adversary n depth challenge
  else
    pure false

/-- Unfolding equation for `pprfHopDistinguisher`. -/
theorem eval_pprfHopDistinguisher {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) (challenge : List Bool) :
    pprfHopDistinguisher generator inLen idealLeaf adversary n challenge = (do
      let depth ← ProbComp.sampleDyadicIndex (inLen n)
      if depth < inLen n then
        let (xStar, state) ← (adversary n).choose ()
        if xStar.length = inLen n then
          let front ← OracleComp.replicate depth (BitString.sampleList n)
          let bit := xStar.getD depth false
          let sib := selectChild n challenge (!bit)
          let next := selectChild n challenge bit
          let back := ggmPunctureWord generator next (xStar.drop (depth + 1))
          let pk : PuncturedKeyWord := ⟨xStar, front ++ sib :: back.copath⟩
          let y ← if idealLeaf then BitString.sampleList n
                  else pure (eval generator next (xStar.drop (depth + 1)))
          (adversary n).guess state ⟨pk, y⟩
        else
          pure false
      else
        pure false) := by
  simp only [pprfHopDistinguisher, pprfHopAt, pprfFromPair]

/-- `pprfHopDistinguisher` is uniform strict PPT whenever `generator` and `inLen` are
deterministic polynomial time and `adversary` is a uniform strict-PPT two-stage adversary. -/
@[program_certificate]
theorem isPPT_pprfHopDistinguisher {σ : Type} {encσ : σ ↪ List Bool}
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (idealLeaf : Bool)
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary) :
    IsPPT encBool (pprfHopDistinguisher generator inLen idealLeaf adversary) := by
  have _ := computableInPolyTime_eval hgenerator
  have _ : IsPPTOn encUnary encUnary (fun n => ProbComp.sampleDyadicIndex (inLen n)) :=
    Probability.isPPTOn_sampleDyadicIndex hinLen
  have _ := hA.choose
  have _ := hA.guess
  cases idealLeaf <;> realize_ppt [pprfHopDistinguisher, pprfHopAt, pprfFromPair]

/-! ### Hybrid endpoint and single-hop equivalence proofs -/

private theorem eval_pprfHybridGame_false_zero {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen false adversary n 0) =
      ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n) := by
  simp only [pprfHybridGame, pprfHybridAt, pprfSelectiveRealGame, OracleComp.replicate_zero,
    pure_bind, List.nil_append, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem eval_pprfHybridGame_true_zero {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen true adversary n 0) =
      ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n) := by
  simp only [pprfHybridGame, pprfHybridAt, pprfSelectiveIdealGame, OracleComp.replicate_zero,
    pure_bind, List.nil_append, List.drop_zero, ↓reduceIte]
  rfl

private theorem eval_pprfHybridGame_false_self {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen false adversary n (inLen n)) =
      ProbComp.eval (pprfHybridGame generator inLen true adversary n (inLen n)) := by
  simp only [pprfHybridGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · have hdrop : xStar.drop (inLen n) = [] := List.drop_eq_nil_of_le hlen.le
    simp only [hlen, ↓reduceIte, pprfHybridAt, hdrop, ggmPunctureWord_nil, eval_nil,
      Bool.false_eq_true, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun front => ?_)
    rw [PMF.bind_const]
  · simp [hlen]

private theorem eval_pprfFromPair_generated {σ : Type} {generator : List Bool → List Bool}
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (xStar : List Bool) (hdepth : depth < xStar.length)
    (state : σ) (front : List (List Bool)) :
    (BitString.uniformList n).bind (fun seed =>
      ProbComp.eval (pprfFromPair generator idealLeaf A n xStar state depth front
        (selectChild n (generator seed) (!(xStar.getD depth false)))
        (selectChild n (generator seed) (xStar.getD depth false)))) =
      (BitString.uniformList n).bind (fun seed =>
        ProbComp.eval (do
          let pk : PuncturedKeyWord :=
            ⟨xStar, front ++ (ggmPunctureWord generator seed (xStar.drop depth)).copath⟩
          let y ← if idealLeaf then BitString.sampleList n
                  else pure (eval generator seed (xStar.drop depth))
          A.guess state ⟨pk, y⟩)) := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
  have hs : seed.length = n := BitString.length_of_mem_support_uniformList hseed
  have hc (bit : Bool) : selectChild n (generator seed) bit = child generator seed bit := by
    simp [child, hs]
  have hbit : xStar.getD depth false = xStar[depth] := by
    simp [List.getD_eq_getElem?_getD, hdepth]
  have hdrop : xStar.drop depth = xStar[depth] :: xStar.drop (depth + 1) :=
    List.drop_eq_getElem_cons hdepth
  simp only [pprfFromPair, hbit, hc, ggmPunctureWord_cons, eval_cons, hdrop]

private theorem eval_uniformList_selectChild_pair (n : ℕ) (bit : Bool)
    (f : List Bool → List Bool → PMF Bool) :
    (BitString.uniformList (2 * n)).bind (fun ch =>
      f (selectChild n ch (!bit)) (selectChild n ch bit)) =
      (BitString.uniformList n).bind fun sib =>
        (BitString.uniformList n).bind fun next => f sib next := by
  rw [show 2 * n = n + n by omega, BitString.uniformList_add n n, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  have hsplit : ∀ u ∈ (BitString.uniformList n).support, ∀ v ∈ (BitString.uniformList n).support,
      selectChild n (u ++ v) false = u ∧ selectChild n (u ++ v) true = v := by
    intro u hu v hv
    have hulen := BitString.length_of_mem_support_uniformList hu
    have hvlen := BitString.length_of_mem_support_uniformList hv
    simp [selectChild, List.take_append_of_le_length hulen.symm.le, hulen, hvlen]
  cases bit
  · rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    simp [(hsplit u hu v hv).1, (hsplit u hu v hv).2]
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp [(hsplit u hu v hv).1, (hsplit u hu v hv).2]

private theorem eval_pprfFromPair_uniform {σ : Type}
    (generator : List Bool → List Bool) (idealLeaf : Bool)
    (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (xStar : List Bool) (state : σ) :
    (BitString.uniformList (2 * n)).bind (fun ch =>
      ProbComp.eval (do
        let front ← OracleComp.replicate depth (BitString.sampleList n)
        let bit := xStar.getD depth false
        pprfFromPair generator idealLeaf A n xStar state depth front
          (selectChild n ch (!bit)) (selectChild n ch bit))) =
      ProbComp.eval (pprfHybridAt generator idealLeaf A n xStar state (depth + 1)) := by
  simp only [pmf_norm, pprfHybridAt, OracleComp.replicate_snoc, BitString.eval_sampleList,
    List.append_assoc, List.cons_append, List.nil_append]
  pmf_swap with front
  rw [eval_uniformList_selectChild_pair n (xStar.getD depth false)
    (fun sib next => ProbComp.eval
      (pprfFromPair generator idealLeaf A n xStar state depth front sib next))]
  simp only [pprfFromPair]

private theorem eval_prgReal_pprfHopAt {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (hdepth : depth < inLen n) :
    ProbComp.eval ((generator <$> BitString.sampleList n) >>=
        pprfHopAt generator inLen idealLeaf adversary n depth) =
      ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n depth) := by
  simp only [pmf_norm, BitString.eval_sampleList, pprfHopAt, pprfHybridGame]
  pmf_swap with x
  rcases x with ⟨xStar, state⟩
  by_cases hlen : xStar.length = inLen n
  · simp only [hlen, ↓reduceIte, pprfHybridAt, BitString.eval_sampleList, pmf_norm]
    pmf_swap with front
    exact eval_pprfFromPair_generated idealLeaf (adversary n) n depth xStar (hlen.symm ▸ hdepth)
      state front
  · simp [hlen, PMF.bind_const]

private theorem eval_prgIdeal_pprfHopAt {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) :
    ProbComp.eval (BitString.sampleList (2 * n) >>=
        pprfHopAt generator inLen idealLeaf adversary n depth) =
      ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (depth + 1)) := by
  simp only [pmf_norm, BitString.eval_sampleList, pprfHopAt, pprfHybridGame]
  pmf_swap with x
  rcases x with ⟨xStar, state⟩
  by_cases hlen : xStar.length = inLen n
  · simp only [hlen, ↓reduceIte]
    exact eval_pprfFromPair_uniform generator idealLeaf (adversary n) n depth xStar state
  · simp [hlen, PMF.bind_const]

/-- Single-chain hybrid advantage identity: for both `idealLeaf = false` (real vs. fully simulated)
and `idealLeaf = true` (ideal vs. fully simulated), the endpoint advantage is
`dyadicSize (inLen n)` times the PRG distinguishing advantage of `pprfHopDistinguisher`. -/
private theorem advantage_pprfHybridGame_eq {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n 0))
        (ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (inLen n))) =
      dyadicSize (inLen n) *
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen idealLeaf adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen idealLeaf adversary) n)) := by
  let red := pprfHopDistinguisher generator inLen idealLeaf adversary
  have hreal :
      ProbComp.eval (prgRealGame generator red n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
          if i.val < inLen n then
            ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n i.val)
          else
            PMF.pure false := by
    have hprg : prgRealGame generator red n =
        (generator <$> BitString.sampleList n) >>= red n := by
      simp [prgRealGame]
    rw [hprg]
    have hguard := ProbComp.eval_bind_sampleDyadicIndex_guard (generator <$> BitString.sampleList n)
      (inLen n) (fun d ch => pprfHopAt generator inLen idealLeaf adversary n d ch) false
    change ProbComp.eval ((generator <$> BitString.sampleList n) >>= fun ch => do
        let depth ← ProbComp.sampleDyadicIndex (inLen n)
        if depth < inLen n then pprfHopAt generator inLen idealLeaf adversary n depth ch
        else pure false) = _
    rw [hguard]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < inLen n
    · simp only [hi, ↓reduceIte,
        eval_prgReal_pprfHopAt generator inLen idealLeaf adversary n i.val hi]
    · simp [hi]
  have hideal :
      ProbComp.eval (prgIdealGame (fun m => 2 * m) red n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
          if i.val < inLen n then
            ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (i.val + 1))
          else
            PMF.pure false := by
    have hguard := ProbComp.eval_bind_sampleDyadicIndex_guard (BitString.sampleList (2 * n))
      (inLen n) (fun d ch => pprfHopAt generator inLen idealLeaf adversary n d ch) false
    simp only [prgIdealGame]
    change ProbComp.eval (BitString.sampleList (2 * n) >>= fun ch => do
        let depth ← ProbComp.sampleDyadicIndex (inLen n)
        if depth < inLen n then pprfHopAt generator inLen idealLeaf adversary n depth ch
        else pure false) = _
    rw [hguard]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < inLen n
    · simp only [hi, ↓reduceIte,
        eval_prgIdeal_pprfHopAt generator inLen idealLeaf adversary n i.val]
    · simp [hi]
  rw [hreal, hideal]
  hybrid_step using (lt_dyadicSize (inLen n)).le

/-- **Concrete selective punctured-point PRG hybrid bound**: for any two-stage adversary `A`, the
selective punctured-point distinguishing advantage at security parameter `n` is at most
`dyadicSize (inLen n)` times the sum of the PRG advantages of `pprfHopDistinguisher ... false`
and `pprfHopDistinguisher ... true`. -/
theorem advantage_pprfSelective_le {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n)) ≤
      dyadicSize (inLen n) *
        (Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen false adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen false adversary) n)) +
         Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen true adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen true adversary) n))) := by
  have h0 := advantage_pprfHybridGame_eq generator inLen false adversary n
  have h1 := advantage_pprfHybridGame_eq generator inLen true adversary n
  rw [eval_pprfHybridGame_false_zero] at h0
  rw [eval_pprfHybridGame_true_zero] at h1
  rw [mul_add, ← h0, ← h1]
  refine (Game.advantage_triangle _
    (ProbComp.eval (pprfHybridGame generator inLen false adversary n (inLen n))) _).trans ?_
  rw [eval_pprfHybridGame_false_self, Game.advantage_comm
    (ProbComp.eval (pprfHybridGame generator inLen true adversary n (inLen n)))]

/-- Word-level GGM puncturable PRF achieves uniform strict-PPT selective punctured-point
pseudorandomness whenever `generator` is deterministic polynomial time, its ensemble is
computationally indistinguishable from uniform words of length `2 * n`, and `inLen` is computable
in unary polynomial time. -/
theorem selectivePuncturedSecure_of_indistinguishable {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hsecure : ComputationallyIndistinguishable (generatorEnsemble generator)
      (fun n => BitString.uniformList (2 * n)))
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    SelectivePuncturedSecure generator inLen := by
  intro σ encσ adversary hA
  have hadv (idealLeaf : Bool) : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prgRealGame generator
          (pprfHopDistinguisher generator inLen idealLeaf adversary) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (pprfHopDistinguisher generator inLen idealLeaf adversary) n)) := by
    have hD := isPPT_pprfHopDistinguisher hgenerator hinLen idealLeaf hA
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hsecure _ hD
  negligible using advantage_pprfSelective_le generator inLen adversary

/-! ### Punctured keys look like uniform co-path seeds (Claim B.2 of [GhoshalZhouShiPeng2025]) -/

/-- Real experiment of the co-path claim: stage 1 chooses `x*`; if `x*.length = inLen n`, stage 2
receives the GGM key of a uniform `n`-bit root punctured at `x*`. Out-of-domain targets reject
(`false`). -/
@[expose] noncomputable def pprfCopathRealGame {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let key ← BitString.sampleList n
    (adversary n).guess state (ggmPunctureWord generator key xStar)
  else
    pure false

/-- Ideal experiment of the co-path claim: as `pprfCopathRealGame`, but stage 2 receives `x*` with
`inLen n` independent uniform `n`-bit co-path seeds. -/
@[expose] noncomputable def pprfCopathIdealGame {σ : Type} (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let copath ← OracleComp.replicate (inLen n) (BitString.sampleList n)
    (adversary n).guess state ⟨xStar, copath⟩
  else
    pure false

@[simp] theorem pprfCopathRealGame_truncate {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    pprfCopathRealGame (fun seed => (generator seed).take (2 * seed.length)) inLen adversary n =
      pprfCopathRealGame generator inLen adversary n := by
  simp only [pprfCopathRealGame, ggmPunctureWord_truncate]

/-- **Uniform strict-PPT co-path pseudorandomness** for GGM with target input length `inLen`: every
uniform strict-PPT two-stage adversary choosing `x*` before seeing the key has negligible advantage
distinguishing the GGM key punctured at `x*` from `x*` with uniform co-path seeds. -/
@[expose] def CopathSecure (generator : List Bool → List Bool) (inLen : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ),
    TwoStage.IsPPT encUnit encBits encPuncturedKeyWord encBool encσ adversary →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (pprfCopathRealGame generator inLen adversary n))
          (ProbComp.eval (pprfCopathIdealGame inLen adversary n))

/-- The selective punctured-point adversary that ignores the challenge value. -/
@[expose] noncomputable def ignoreValue {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    TwoStage Unit (List Bool) PuncturedChallenge Bool σ where
  choose := (adversary n).choose
  guess state challenge := (adversary n).guess state challenge.key

private theorem isPPT_ignoreValue {σ : Type} {encσ : σ ↪ List Bool}
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedKeyWord encBool encσ adversary) :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ (ignoreValue adversary) where
  choose := hA.choose
  guess := hA.guess.preprocess
    (prepare := fun p : ℕ × σ × PuncturedChallenge => (p.1, (p.2.1, p.2.2.key))) (by fun_prop)

private theorem eval_pprfHybridGame_ignoreValue_self {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen false (ignoreValue adversary) n (inLen n)) =
      ProbComp.eval (pprfCopathIdealGame inLen adversary n) := by
  simp only [pprfHybridGame, pprfCopathIdealGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · have hdrop : xStar.drop (inLen n) = [] := List.drop_eq_nil_of_le hlen.le
    simp only [hlen, ↓reduceIte, pprfHybridAt, hdrop, ggmPunctureWord_nil, eval_nil,
      Bool.false_eq_true, pure_bind, ProbComp.eval_bind, List.append_nil, ignoreValue]
    refine congrArg _ (funext fun front => ?_)
    rw [PMF.bind_const]
  · simp [hlen]

/-- The concrete reduction step used to prove Claim B.2 of [GhoshalZhouShiPeng2025], which the
source states asymptotically: the co-path advantage of any two-stage adversary equals
`dyadicSize (inLen n)` times the PRG advantage of the hop distinguisher
`pprfHopDistinguisher … false` run on the adversary that ignores the value. -/
theorem advantage_pprfCopath_eq {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfCopathRealGame generator inLen adversary n))
        (ProbComp.eval (pprfCopathIdealGame inLen adversary n)) =
      dyadicSize (inLen n) *
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen false (ignoreValue adversary)) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen false (ignoreValue adversary)) n)) := by
  rw [← advantage_pprfHybridGame_eq, eval_pprfHybridGame_false_zero,
    eval_pprfHybridGame_ignoreValue_self]
  rfl

/-- Word-level GGM has uniform strict-PPT co-path pseudorandomness whenever `generator` is
deterministic polynomial time, its ensemble is computationally indistinguishable from uniform
words of length `2 * n`, and `inLen` is computable in unary polynomial time. -/
theorem copathSecure_of_indistinguishable {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hsecure : ComputationallyIndistinguishable (generatorEnsemble generator)
      (fun n => BitString.uniformList (2 * n)))
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    CopathSecure generator inLen := by
  intro σ encσ adversary hA
  have hD := isPPT_pprfHopDistinguisher hgenerator hinLen false (isPPT_ignoreValue hA)
  have hadv : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prgRealGame generator
          (pprfHopDistinguisher generator inLen false (ignoreValue adversary)) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (pprfHopDistinguisher generator inLen false (ignoreValue adversary)) n)) := by
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hsecure _ hD
  negligible using fun n => (advantage_pprfCopath_eq generator inLen adversary n).le

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- **Selective punctured-point pseudorandomness of GGM PPRF from any PRG**: every uniform
strict-PPT `PseudorandomGenerator` supplying at least two full `n`-bit child labels
(`2 * n ≤ length n`) yields uniform strict-PPT selective punctured-point pseudorandomness
(`GGM.SelectivePuncturedSecure`) for any unary polynomial-time input-length schedule `inLen`.
Surplus bits beyond `2 * seed.length` are truncated identically in tree evaluation, puncturing,
and the underlying generator reduction (matching `PseudorandomGenerator.ggm`). -/
theorem PseudorandomGenerator.ggmSelectivePuncturedSecure
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    GGM.SelectivePuncturedSecure generator inLen := by
  have hpoly := hgenerator.polyTime
  have hsec :
      GGM.SelectivePuncturedSecure (fun seed => (generator seed).take (2 * seed.length)) inLen :=
    GGM.selectivePuncturedSecure_of_indistinguishable (by fun_prop)
      (hgenerator.indistinguishable_take_double hdouble) hinLen
  intro σ encσ adversary hA
  simpa only [GGM.pprfSelectiveRealGame_truncate, GGM.pprfSelectiveIdealGame_truncate] using
    hsec encσ adversary hA

/-- **Claim B.2 of [GhoshalZhouShiPeng2025] for GGM**: for every `PseudorandomGenerator` supplying
two full `n`-bit child labels (`2 * n ≤ length n`), a GGM key punctured at a point chosen before
the key (`GGM.pprfCopathRealGame`) is computationally indistinguishable from the point with
uniform co-path seeds (`GGM.pprfCopathIdealGame`). The paper states this for a fixed point; here
the point is chosen by the uniform PPT adversary, which covers every fixed point computable in
polynomial time. -/
theorem PseudorandomGenerator.ggmCopathSecure
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    GGM.CopathSecure generator inLen := by
  have hpoly := hgenerator.polyTime
  have hsec : GGM.CopathSecure (fun seed => (generator seed).take (2 * seed.length)) inLen :=
    GGM.copathSecure_of_indistinguishable (by fun_prop)
      (hgenerator.indistinguishable_take_double hdouble) hinLen
  intro σ encσ adversary hA
  simpa only [GGM.pprfCopathRealGame_truncate] using hsec encσ adversary hA

end Cslib.Crypto
