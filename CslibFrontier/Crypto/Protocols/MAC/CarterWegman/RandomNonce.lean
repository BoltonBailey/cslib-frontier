/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Nonce
public import CslibFrontier.Crypto.Primitives.UHF.Difference
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.MAC.RandomNonce
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized-nonce Carter–Wegman message authentication codes

This module formalizes randomized Carter–Wegman authentication and Theorem 7.9 of
[BonehShoup2023], v0.6, §7.4, for fixed-width message words and XOR tags.

When the signer samples a fresh uniform nonce `x_i ← PMF.uniformOfFintype N` on each signing query,
a birthday union bound combines with the distinct-nonce reduction of `CarterWegman.Nonce` to bound
any `Q`-query adaptive `RandomNonceForger` by `Q ^ 2 / (2 * |N|) + 1 / |Y| + ε` under a truly random
pad function. Replacing that pad function with a uniform `PseudorandomFunction` via
`prfRandomNonceToPrfDistinguisher` yields quantitative SUF-CMA bounds for `carterWegmanRandomMAC`
and asymptotic SUF-CMA security under computational DUF security. The reduction
`randomNonceToDUF` samples the transcript without the hash key and uses a reused nonce to
predict a hash difference in Attack Game 7.3. The statistical-DUF bounds also apply to
concrete hash instantiations such as `linearHashRandomMAC` in
`CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Instantiations`.

## Main definitions

* `Cslib.Crypto.Protocols.CarterWegman.RandomNonceForger`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceFnHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceSimHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.checkRandomNonceSUF`,
  `Cslib.Crypto.Protocols.CarterWegman.checkRandomNonceEUF`,
  `Cslib.Crypto.Protocols.CarterWegman.maskedRandomNonceStrongGame`,
  `Cslib.Crypto.Protocols.CarterWegman.maskedRandomNonceGame`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceStrongGame`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceGame`: randomized Carter–Wegman handlers,
  verification predicates, and experiments (Boneh–Shoup Section 7.4, Theorem 7.9).
* `Cslib.Crypto.Protocols.CarterWegman.carterWegmanRandomMAC`,
  `Cslib.Crypto.Protocols.CarterWegman.prfRandomNonceToPrfDistinguisher`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceToDUF`: the word-level `MACScheme` and its
  PRF and DUF reductions.

## Main results

* `Cslib.Crypto.Protocols.CarterWegman.uniform_bind_run_interpret_randomNonceFnHandler`,
`Cslib.Crypto.Protocols.CarterWegman.probOracleComp_uniform_bind_run_interpret_randomNonceFnHandler`
  (`ProbOracleComp` lift),
  `Cslib.Crypto.Protocols.CarterWegman.probOracleComp_randomNonceSimHandler_not_nodup_le`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceSimHandler_not_nodup_le`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceStrongGame_le_sum_add_max`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceStrongGame_le`,
  `Cslib.Crypto.Protocols.CarterWegman.randomNonceGame_le`: birthday collision and ideal
  random-function bounds (after Boneh-Shoup Section 7.4, Theorem 7.9, statement p. 270, proof
  pp. 271-273).
* `Cslib.Crypto.Protocols.CarterWegman.isOraclePPT_prfRandomNonceToPrfDistinguisher`,
  `Cslib.Crypto.Protocols.CarterWegman.sufCmaGame_carterWegmanRandomMAC_toReal_le`: `IsOraclePPT`
  admissibility and quantitative SUF-CMA reduction bound for `carterWegmanRandomMAC`.
* `Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_statisticalDUF`:
  strong unforgeability under a statistical DUF with an arbitrary hash-key sampler.
* `Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF`,
  `Cslib.Crypto.Protocols.CarterWegman.sufCmaGame_carterWegmanRandomMAC_toReal_le_computationalDUF`:
  Theorem 7.9 and its quantitative bound (7.24) in the word model.
* `Cslib.Crypto.Protocols.CarterWegman.isPPTOn_randomNonceToDUF`: the strict PPT certificate
  for the reduction to difference unpredictability.

## References

* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 7.4, pp. 266-273.
-/

public section

namespace Cslib.Crypto.Protocols.CarterWegman

open Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ### Randomized Carter–Wegman MAC (Boneh–Shoup Section 7.4, Theorem 7.9) -/

section Randomized

variable {K M N Y : Type} [AddGroup Y]

/-- An adaptive multi-query forger against the randomized Carter–Wegman MAC ([BonehShoup2023],
Section 7.4, Theorem 7.9, p. 270): it draws private coins `s ← coins`, makes adaptive signing
queries `m : M` (receiving `(x, t) : N × Y` where `x` is a random nonce chosen by the signer), and
outputs a candidate forgery `((m', x'), t') : (M × N) × Y`. -/
structure RandomNonceForger (M N Y : Type) where
  /-- Type of the forger's private coins. -/
  Coins : Type
  /-- Distribution of the forger's private coins. -/
  coins : PMF Coins
  /-- Adaptive oracle program making signing queries `m : M` and outputting a candidate forgery
  `((m', x'), t') : (M × N) × Y`. -/
  forge : Coins → OracleComp (fun _ : M => N × Y) ((M × N) × Y)

/-- Randomized Carter–Wegman signing handler driven by a pad function `padFn : N → Y`
([BonehShoup2023], Section 7.4, p. 267): on signing query `m`, sample a uniform nonce
`x ← PMF.uniformOfFintype N`, compute `t = sign hash k (padFn x) m`, append `((m, x), t)` to the
transcript `tr`, and return `(x, t)`. -/
noncomputable def randomNonceFnHandler [Fintype N] [Nonempty N]
    (hash : K → M → Y) (k : K) (padFn : N → Y) (m : M) :
    StateT (List ((M × N) × Y)) PMF (N × Y) := fun tr => do
  let x ← PMF.uniformOfFintype N
  let t := sign hash k (padFn x) m
  return ((x, t), tr ++ [((m, x), t)])

/-- Simulated key-independent randomized signing handler: on query `m`, sample independent uniform
`(x, t) ← PMF.uniformOfFintype N × PMF.uniformOfFintype Y`, append `((m, x), t)` to `tr`, and
return `(x, t)`. -/
noncomputable def randomNonceSimHandler [Fintype N] [Nonempty N] [Fintype Y] [Nonempty Y]
    (m : M) : StateT (List ((M × N) × Y)) PMF (N × Y) := fun tr => do
  let x ← PMF.uniformOfFintype N
  let t ← PMF.uniformOfFintype Y
  return ((x, t), tr ++ [((m, x), t)])

/-- **Multi-query simulation equivalence for `randomNonceFnHandler` on `ProbOracleComp` programs
under a random function**: for any post-processing `post` that collapses to a constant distribution
`c` whenever the transcript has a repeated nonce (`¬ (tr'.map (fun ((_, x), _) => x)).Nodup`),
running `prog` (with private coin flips) against
`randomNonceFnHandler hash k (reconstructPadFn hash k tr table)` over
`table ← PMF.uniformOfFintype (N → Y)` has the exact same distribution as running `prog` against
`randomNonceSimHandler` and reconstructing `reconstructPadFn hash k res.2 table` at the end. -/
theorem probOracleComp_uniform_bind_run_interpret_randomNonceFnHandler {α β : Type}
    [Fintype N] [Nonempty N] [DecidableEq N] [Fintype Y] [Nonempty Y]
    (hash : K → M → Y) (k : K)
    (prog : ProbOracleComp (fun _ : M => N × Y) α) (tr : List ((M × N) × Y))
    (post : α → List ((M × N) × Y) → (N → Y) → PMF β) (c : PMF β)
    (hpost : ∀ a tr' padFn, ¬ (tr'.map (fun ((_, x), _) => x)).Nodup → post a tr' padFn = c) :
    ((PMF.uniformOfFintype (N → Y)).bind fun table =>
      (ProbOracleComp.runWith (randomNonceFnHandler hash k (reconstructPadFn hash k tr table))
          prog tr).bind
        fun res => post res.1 res.2 (reconstructPadFn hash k tr table)) =
    ((ProbOracleComp.runWith randomNonceSimHandler prog tr).bind fun res =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post res.1 res.2 (reconstructPadFn hash k res.2 table)) := by
  let step (m : M) : ProbOracleComp (fun _ : M × N => Y) (N × Y) := do
    let x ← ProbOracleComp.sample (ProbComp.uniform N)
    let t ← ProbOracleComp.query (m, x)
    return (x, t)
  have hfn (padFn : N → Y) :
      (fun m => ProbOracleComp.runWith (nonceFnHandler hash k padFn) (step m)) =
        randomNonceFnHandler hash k padFn :=
    funext₂ fun m state => by
      simp [step, ProbComp.eval_uniform, nonceFnHandler, randomNonceFnHandler, pmf_norm]
  have hsim : (fun m => ProbOracleComp.runWith nonceSimHandler (step m)) =
      randomNonceSimHandler :=
    funext₂ fun m state => by
      simp [step, ProbComp.eval_uniform, nonceSimHandler, randomNonceSimHandler, pmf_norm]
  simpa only [ProbOracleComp.runWith_interpret_sumHandler, hfn, hsim] using
    probOracleComp_uniform_bind_run_interpret_nonceFnHandler hash k
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) step)
        prog)
      tr post c hpost

/-- **Multi-query simulation equivalence for `randomNonceFnHandler` under a random function**:
specialization of `probOracleComp_uniform_bind_run_interpret_randomNonceFnHandler` to deterministic
`OracleComp` programs. -/
theorem uniform_bind_run_interpret_randomNonceFnHandler {α β : Type}
    [Fintype N] [Nonempty N] [DecidableEq N] [Fintype Y] [Nonempty Y]
    (hash : K → M → Y) (k : K)
    (prog : OracleComp (fun _ : M => N × Y) α) (tr : List ((M × N) × Y))
    (post : α → List ((M × N) × Y) → (N → Y) → PMF β) (c : PMF β)
    (hpost : ∀ a tr' padFn, ¬ (tr'.map (fun ((_, x), _) => x)).Nodup → post a tr' padFn = c) :
    ((PMF.uniformOfFintype (N → Y)).bind fun table =>
      ((OracleComp.interpret
        (randomNonceFnHandler hash k (reconstructPadFn hash k tr table)) prog).run tr).bind
        fun res => post res.1 res.2 (reconstructPadFn hash k tr table)) =
    (((OracleComp.interpret randomNonceSimHandler prog).run tr).bind fun res =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post res.1 res.2 (reconstructPadFn hash k res.2 table)) := by
  simpa only [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] using
    probOracleComp_uniform_bind_run_interpret_randomNonceFnHandler hash k
      (OracleComp.liftRight prog) tr post c hpost

omit [AddGroup Y] in
/-- Birthday-collision bound for `randomNonceSimHandler` on `ProbOracleComp` programs: starting
from `tr`, any `Q`-query-bounded `ProbOracleComp` program produces a transcript with a repeated
nonce with probability at most
`((∑ i ∈ Finset.range Q, (tr.length + i) : ℕ) : ℝ) / Fintype.card N` when
`(tr.map (fun ((_, x), _) => x)).Nodup`, and at most `1` otherwise. -/
theorem probOracleComp_randomNonceSimHandler_not_nodup_le {α : Type}
    [Fintype N] [Nonempty N] [DecidableEq N] [Fintype Y] [Nonempty Y]
    {prog : ProbOracleComp (fun _ : M => N × Y) α} {Q : ℕ}
    (hprog : prog.IsQueryBounded Q) (tr : List ((M × N) × Y)) :
    Pr[(ProbOracleComp.runWith randomNonceSimHandler prog tr).bind fun res =>
      PMF.pure (!decide (res.2.map (fun ((_, x), _) => x)).Nodup)] ≤
      if (tr.map (fun ((_, x), _) => x)).Nodup then
        ((∑ i ∈ Finset.range Q, (tr.length + i) : ℕ) : ℝ) / Fintype.card N
      else 1 := by
  have hnd (l : List ((M × N) × Y)) :
      l.map (fun ((_, x), _) => x) = l.map (fun e => e.1.2) := rfl
  simp only [hnd]
  by_cases hnodup : (tr.map (fun e => e.1.2)).Nodup
  · simp only [hnodup, ↓reduceIte]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simp only [← _root_.decide_not, bind_pure_decide_apply_true,
      ProbOracleComp.runWith_eq_run_interpret]
    refine (OracleComp.toOuterMeasure_bad_choose_two_of_isCostBounded
      (bad := fun s : List ((M × N) × Y) => ¬ (s.map (fun e => e.1.2)).Nodup)
      (Sum.elim (fun _ => 0) (fun _ => 1)) List.length (Fintype.card N : ENNReal)⁻¹
      ?_ ?_ hprog (not_not.mpr hnodup)).trans_eq ?_
    · rintro (num | m) s hs
      · rw [← bind_pure_decide_apply_true]
        simp [OracleComp.sumHandler, StateT.lift, not_not.mp hs]
      · have hs' : (s.map (fun e => e.1.2)).Nodup := not_not.mp hs
        have hbad (x : N) (t : Y) :
            ¬ ((s ++ [((m, x), t)]).map (fun e => e.1.2)).Nodup ↔
              x ∈ s.map (fun e => e.1.2) := by
          simp [List.nodup_append, hs']
        rw [← bind_pure_decide_apply_true]
        simp only [pmf_norm, OracleComp.sumHandler, randomNonceSimHandler, hbad, PMF.bind_const,
          Sum.elim_inr, one_mul, Nat.choose_eq_zero_of_lt Nat.one_lt_two, add_zero]
        simpa only [bind_pure_decide_apply_true, List.length_map, one_div] using
          Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (s.map (fun e => e.1.2))
    · rintro (num | m) s _ x hmem _
      · supp_cases hmem [OracleComp.sumHandler, StateT.lift] with ⟨_, -, rfl⟩
        simp
      · supp_cases hmem [OracleComp.sumHandler, randomNonceSimHandler] with ⟨_, _, rfl⟩
        simp
    · rw [← div_eq_mul_inv]
      congr 1
      norm_cast
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_range_id, Nat.choose_two_right]
  · simpa only [hnodup, ↓reduceIte] using PMF.toReal_apply_le_one _ _

omit [AddGroup Y] in
/-- Birthday-collision bound for `randomNonceSimHandler`: specialization of
`probOracleComp_randomNonceSimHandler_not_nodup_le` to deterministic `OracleComp` programs. -/
theorem randomNonceSimHandler_not_nodup_le {α : Type} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype Y] [Nonempty Y]
    {prog : OracleComp (fun _ : M => N × Y) α} {Q : ℕ}
    (hprog : prog.IsQueryBounded Q) (tr : List ((M × N) × Y)) :
    Pr[((OracleComp.interpret randomNonceSimHandler prog).run tr).bind fun res =>
      PMF.pure (!decide (res.2.map (fun ((_, x), _) => x)).Nodup)] ≤
      if (tr.map (fun ((_, x), _) => x)).Nodup then
        ((∑ i ∈ Finset.range Q, (tr.length + i) : ℕ) : ℝ) / Fintype.card N
      else 1 := by
  simpa only [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] using
    probOracleComp_randomNonceSimHandler_not_nodup_le
      (OracleComp.IsCostBounded.liftRight hprog fun _ => le_rfl) tr

variable [DecidableEq M] [DecidableEq N] [DecidableEq Y]

/-- Randomized Carter–Wegman SUF-CMA verification predicate ([BonehShoup2023], Section 7.4,
Theorem 7.9, p. 270): the candidate `out = ((m', x'), t')` was not returned by any signing query
(`!tr.contains out`) and `verify hash k (padFn x') m' t' = true`. -/
@[expose]
def checkRandomNonceSUF (hash : K → M → Y) (k : K) (padFn : N → Y) (tr : List ((M × N) × Y))
    (out : (M × N) × Y) : Bool :=
  let ((m', x'), t') := out
  !tr.contains out && verify hash k (padFn x') m' t'

/-- Randomized Carter–Wegman EUF-CMA (message-freshness) verification predicate: the message
`m'` was never queried (`!(tr.map (fun ((m, _), _) => m)).contains m'`) and
`verify hash k (padFn x') m' t' = true`. -/
def checkRandomNonceEUF (hash : K → M → Y) (k : K) (padFn : N → Y) (tr : List ((M × N) × Y))
    (out : (M × N) × Y) : Bool :=
  let ((m', x'), t') := out
  !(tr.map (fun ((m, _), _) => m)).contains m' && verify hash k (padFn x') m' t'

private def checkRandomNonceOrCollision (hash : K → M → Y) (k : K) (padFn : N → Y)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) : Bool :=
  !decide (tr.map (fun e => e.1.2)).Nodup || checkNonceSUF hash k padFn tr out

/-- Randomized Carter–Wegman EUF-CMA implies SUF-CMA (`checkRandomNonceSUF`), since a fresh message
`m'` cannot appear in any issued transcript triple `((mᵢ, xᵢ), tᵢ) ∈ tr`. -/
theorem checkRandomNonceEUF_imp_checkRandomNonceSUF (hash : K → M → Y) (k : K) (padFn : N → Y)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    checkRandomNonceEUF hash k padFn tr out = true →
      checkRandomNonceSUF hash k padFn tr out = true := by
  rcases out with ⟨⟨m', x'⟩, t'⟩
  simp only [checkRandomNonceEUF, checkRandomNonceSUF, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
  rintro ⟨hnotm, hv⟩
  exact ⟨fun hout => hnotm ⟨((m', x'), t'), hout, rfl⟩, hv⟩

private theorem checkRandomNonceSUF_imp_checkRandomNonceOrCollision (hash : K → M → Y) (k : K)
    (padFn : N → Y) (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    checkRandomNonceSUF hash k padFn tr out = true →
      checkRandomNonceOrCollision hash k padFn tr out = true := by
  rcases out with ⟨⟨m', x'⟩, t'⟩
  unfold checkRandomNonceSUF checkRandomNonceOrCollision checkNonceSUF
  cases decide (tr.map (fun e => e.1.2)).Nodup <;> simp

variable [Fintype N] [Nonempty N]

/-- The randomized Carter–Wegman SUF-CMA experiment under an arbitrary pad-function distribution
`rfDist : PMF (N → Y)`. -/
noncomputable def maskedRandomNonceStrongGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : RandomNonceForger M N Y) : PMF Bool := do
  let k ← seed
  let rf ← rfDist
  let s ← forger.coins
  let res ← (OracleComp.interpret (randomNonceFnHandler hash k rf) (forger.forge s)).run []
  return checkRandomNonceSUF hash k rf res.2 res.1

/-- The randomized Carter–Wegman EUF-CMA (message-freshness) experiment under an arbitrary
pad-function distribution `rfDist : PMF (N → Y)`. -/
noncomputable def maskedRandomNonceGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : RandomNonceForger M N Y) : PMF Bool := do
  let k ← seed
  let rf ← rfDist
  let s ← forger.coins
  let res ← (OracleComp.interpret (randomNonceFnHandler hash k rf) (forger.forge s)).run []
  return checkRandomNonceEUF hash k rf res.2 res.1

/-- In `maskedRandomNonceGame`, message-freshness forgery probability is bounded by strong
unforgeability (`maskedRandomNonceStrongGame`). -/
theorem maskedRandomNonceGame_le_maskedRandomNonceStrongGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : RandomNonceForger M N Y) :
    Pr[maskedRandomNonceGame seed rfDist hash forger] ≤
      Pr[maskedRandomNonceStrongGame seed rfDist hash forger] :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) <|
    bind_apply_mono_on_support seed true fun k _ =>
      bind_apply_mono_on_support rfDist true fun rf _ =>
        bind_apply_mono_on_support forger.coins true fun s _ =>
          map_true_mono
            ((OracleComp.interpret (randomNonceFnHandler hash k rf) (forger.forge s)).run [])
            fun res _ => checkRandomNonceEUF_imp_checkRandomNonceSUF hash k rf res.2 res.1

variable [Fintype Y] [Nonempty Y]

/-- The ideal randomized Carter–Wegman SUF-CMA experiment ([BonehShoup2023], Section 7.4,
Theorem 7.9, p. 270) under a truly random function `rf ← PMF.uniformOfFintype (N → Y)`. -/
noncomputable def randomNonceStrongGame (seed : PMF K) (hash : K → M → Y)
    (forger : RandomNonceForger M N Y) : PMF Bool :=
  maskedRandomNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- The ideal randomized Carter–Wegman EUF-CMA (message-freshness) experiment under a truly random
function `rf ← PMF.uniformOfFintype (N → Y)`. -/
noncomputable def randomNonceGame (seed : PMF K) (hash : K → M → Y)
    (forger : RandomNonceForger M N Y) : PMF Bool :=
  maskedRandomNonceGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- In `randomNonceGame`, message-freshness forgery probability is bounded by strong
unforgeability (`randomNonceStrongGame`). -/
theorem randomNonceGame_le_randomNonceStrongGame (seed : PMF K) (hash : K → M → Y)
    (forger : RandomNonceForger M N Y) :
    Pr[randomNonceGame seed hash forger] ≤ Pr[randomNonceStrongGame seed hash forger] :=
  maskedRandomNonceGame_le_maskedRandomNonceStrongGame seed (PMF.uniformOfFintype (N → Y))
    hash forger

private theorem seed_uniform_probOracleComp_checkRandomNonceSUF_le_simulated {α : Type}
    (seed : PMF K) (hash : K → M → Y)
    (prog : ProbOracleComp (fun _ : M => N × Y) α) (out : α → (M × N) × Y) :
    (seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (randomNonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkRandomNonceSUF hash k rf res.2 (out res.1))) true ≤
      ((ProbOracleComp.runWith randomNonceSimHandler prog []).bind fun res =>
        seed.bind fun k =>
          (PMF.uniformOfFintype (N → Y)).bind fun table =>
            PMF.pure (checkRandomNonceOrCollision hash k
              (reconstructPadFn hash k res.2 table) res.2 (out res.1))) true := by
  refine (bind_apply_mono_on_support seed true fun k _ =>
    bind_apply_mono_on_support (PMF.uniformOfFintype (N → Y)) true fun rf _ =>
      map_true_mono (ProbOracleComp.runWith (randomNonceFnHandler hash k rf) prog []) fun res _ =>
        checkRandomNonceSUF_imp_checkRandomNonceOrCollision hash k rf res.2 (out res.1)).trans_eq ?_
  have hsim (k : K) :
      ((PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (randomNonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkRandomNonceOrCollision hash k rf res.2 (out res.1))) =
      ((ProbOracleComp.runWith randomNonceSimHandler prog []).bind fun res =>
        (PMF.uniformOfFintype (N → Y)).bind fun table =>
          PMF.pure
            (checkRandomNonceOrCollision hash k
              (reconstructPadFn hash k res.2 table) res.2 (out res.1))) := by
    simpa only [reconstructPadFn_nil] using
      probOracleComp_uniform_bind_run_interpret_randomNonceFnHandler hash k prog []
        (fun a tr' padFn => PMF.pure (checkRandomNonceOrCollision hash k padFn tr' (out a)))
        (PMF.pure true)
        (fun a tr' padFn hnot => by simp [checkRandomNonceOrCollision, hnot])
  congr 1
  simp only [PMF.map, Function.comp_def, hsim]
  let simPMF := ProbOracleComp.runWith randomNonceSimHandler prog []
  pmf_hoist simPMF

private theorem seed_uniform_probOracleComp_checkRandomNonceSUF_le_sum_add_max {α : Type}
    {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε)
    {prog : ProbOracleComp (fun _ : M => N × Y) α} {Q : ℕ}
    (hprog : prog.IsQueryBounded Q) (out : α → (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (randomNonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkRandomNonceSUF hash k rf res.2 (out res.1))] ≤
      ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / Fintype.card N +
        max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ := by
  let simPMF := ProbOracleComp.runWith randomNonceSimHandler prog []
  have hpoint (res : α × List ((M × N) × Y)) :
      (seed.bind fun k =>
        (PMF.uniformOfFintype (N → Y)).bind fun table =>
          PMF.pure
            (checkRandomNonceOrCollision hash k
              (reconstructPadFn hash k res.2 table) res.2 (out res.1))) true ≤
      (PMF.pure (!decide (res.2.map (fun e => e.1.2)).Nodup)) true +
        ENNReal.ofReal (max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹) := by
    by_cases hnodup : (res.2.map (fun e => e.1.2)).Nodup
    · simp only [checkRandomNonceOrCollision, decide_eq_true hnodup, Bool.not_true, Bool.false_or,
        PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      ennreal_to_real
      exact seed_uniform_checkNonceSUF_le hh res.2 (out res.1)
    · simpa only [decide_eq_false hnodup, Bool.not_false, PMF.pure_apply, ↓reduceIte] using
        (PMF.coe_le_one _ _).trans le_self_add
  have hle :=
    (seed_uniform_probOracleComp_checkRandomNonceSUF_le_simulated seed hash prog out).trans
      (bind_apply_le_add_const_on_support simPMF true fun res _ => hpoint res)
  ennreal_to_real at hle
  refine hle.trans (add_le_add ?_ le_rfl)
  simpa only [List.map_nil, List.nodup_nil, ↓reduceIte, List.length_nil, zero_add] using
    probOracleComp_randomNonceSimHandler_not_nodup_le hprog []

private theorem sum_range_div_le (Q cN : ℕ) :
    ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / cN ≤ (Q : ℝ) ^ 2 / (2 * cN) := by
  by_cases hc : cN = 0
  · simp [hc]
  · have hsum_nat : 2 * (∑ i ∈ Finset.range Q, i) ≤ Q ^ 2 := by
      rw [Finset.sum_range_id, sq]
      exact (Nat.mul_div_le (Q * (Q - 1)) 2).trans (Nat.mul_le_mul_left Q (Nat.sub_le Q 1))
    rw [← mul_div_mul_left ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) (cN : ℝ) two_ne_zero]
    gcongr
    exact_mod_cast hsum_nat

private theorem sum_range_div_add_max_le (Q cN cY : ℕ) (ε : ℝ≥0) :
    ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / cN + max (ε : ℝ) (cY : ℝ)⁻¹ ≤
      (Q : ℝ) ^ 2 / (2 * cN) + (cY : ℝ)⁻¹ + ε := by
  rw [add_assoc]
  exact add_le_add (sum_range_div_le Q cN)
    ((max_le_add_of_nonneg (NNReal.coe_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (add_comm _ _))

/-- **Ideal randomized Carter–Wegman SUF-CMA security (`∑ i < Q` + `max` bound)**, a step of the
proof of [BonehShoup2023], Theorem 7.9 (Section 7.4, statement p. 270, formal proof pp. 271-273),
with a truly random function in place
of the PRF: under `IsDeltaUniversalHash seed hash ε`, any `Q`-query-bounded `RandomNonceForger`
wins `randomNonceStrongGame` with probability at most
`((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / Fintype.card N + max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹`. -/
theorem randomNonceStrongGame_le_sum_add_max {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) {forger : RandomNonceForger M N Y} {Q : ℕ}
    (hforger : ∀ s, (forger.forge s).IsQueryBounded Q) :
    Pr[randomNonceStrongGame seed hash forger] ≤
      ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / Fintype.card N +
        max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  dsimp only [randomNonceStrongGame, maskedRandomNonceStrongGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  pmf_hoist forger.coins
  refine bind_apply_le_on_support forger.coins fun s _ => ?_
  ennreal_to_real
  simpa only [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] using
    seed_uniform_probOracleComp_checkRandomNonceSUF_le_sum_add_max hh
      (OracleComp.IsCostBounded.liftRight (hforger s) fun _ => le_rfl) (fun x => x)

/-- **Ideal randomized Carter–Wegman SUF-CMA security**, a step of the proof of [BonehShoup2023],
Theorem 7.9 (Section 7.4, statement p. 270, formal proof pp. 271-273), with a truly random function
in place of the PRF: under
`IsDeltaUniversalHash seed hash ε`, any `Q`-query-bounded `RandomNonceForger` wins
`randomNonceStrongGame` with probability at most
`(Q : ℝ) ^ 2 / (2 * Fintype.card N) + (Fintype.card Y : ℝ)⁻¹ + ε`. -/
theorem randomNonceStrongGame_le {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) {forger : RandomNonceForger M N Y} {Q : ℕ}
    (hforger : ∀ s, (forger.forge s).IsQueryBounded Q) :
    Pr[randomNonceStrongGame seed hash forger] ≤
      (Q : ℝ) ^ 2 / (2 * Fintype.card N) + (Fintype.card Y : ℝ)⁻¹ + ε :=
  (randomNonceStrongGame_le_sum_add_max hh hforger).trans (sum_range_div_add_max_le _ _ _ _)

/-- **Ideal randomized Carter–Wegman EUF-CMA (message-freshness) security**, after the proof of
[BonehShoup2023], Theorem 7.9 (Section 7.4, statement p. 270, formal proof pp. 271-273), with a
truly random function in place of the PRF. -/
theorem randomNonceGame_le {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) {forger : RandomNonceForger M N Y} {Q : ℕ}
    (hforger : ∀ s, (forger.forge s).IsQueryBounded Q) :
    Pr[randomNonceGame seed hash forger] ≤
      (Q : ℝ) ^ 2 / (2 * Fintype.card N) + (Fintype.card Y : ℝ)⁻¹ + ε :=
  (randomNonceGame_le_randomNonceStrongGame seed hash forger).trans
    (randomNonceStrongGame_le hh hforger)

/-! #### Word-level `MACScheme` packaging and `IsOraclePPT` PRF reduction (Theorem 7.9) -/

private theorem length_dropDelimited_of_mem_carterWegmanKeyGen
    {seed : ℕ → ProbComp (List Bool)} {n : ℕ} {sk : List Bool}
    (hsk : sk ∈ (ProbComp.eval (carterWegmanKeyGen seed n)).support) :
    (dropDelimited sk).length = n := by
  supp_cases hsk [carterWegmanKeyGen, BitString.eval_sampleList] with ⟨_, -, prfKey, hprfKey, rfl⟩
  simpa [encProd_apply, encBits_apply, dropDelimited_delimit_append] using
    BitString.length_of_mem_support_uniformList hprfKey

/-- **Computational randomized Carter-Wegman MAC (`MACScheme`)**
([BonehShoup2023], Section 7.4, pp. 266-273: construction p. 267, Theorem 7.9 statement p. 270,
proof pp. 271-273), obtained by applying the generic
`NonceMACScheme.randomMAC` transform to `carterWegmanNonceMAC` with nonce-length extractor
`fun sk => (dropDelimited sk).length`:
* `keyGen n` samples `k ← seed n` and `prfKey ← BitString.sampleList n`, returning the framed pair
  `encProd encBits encBits (k, prfKey)`.
* `sign sk msg` recovers `k := undelimit sk`, `prfKey := dropDelimited sk`, and
  `n := prfKey.length`, samples a fresh uniform `n`-bit nonce `nonce ← BitString.sampleList n`, and
  returns `encProd encBits encBits (nonce, tag)` where `tag` is
  `true :: BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n]` when
  `carterWegmanValidKey sk` and `msg.length == msgLen n`, and `[false]` otherwise
  (`MACScheme.signingPairOracle` still refuses out-of-length queries with `[]` without recording
  them).
* `verify sk msg fullTag` decodes `nonce := undelimit fullTag` and `tag := dropDelimited fullTag`,
  and checks `nonce.length == n`, canonical framing
  `encProd encBits encBits (nonce, tag) == fullTag`, and
  `carterWegmanNonceMAC.verify sk msg nonce tag`. -/
noncomputable def carterWegmanRandomMAC (msgLen : ℕ → ℕ)
    (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).randomMAC
    (fun sk => (dropDelimited sk).length) (by fun_prop)
    (fun _ _ hsk => length_dropDelimited_of_mem_carterWegmanKeyGen hsk)

/-- Oracle reduction turning an adaptive word-level `Forger` into an `OracleDistinguisher`
for the PRF security game ([BonehShoup2023], Section 7.4, Theorem 7.9, statement p. 270, proof
pp. 271-272), obtained by
composing `prfNonceToPrfDistinguisher` with `NonceMACScheme.randomNonceForger`. -/
noncomputable def prfRandomNonceToPrfDistinguisher (msgLen : ℕ → ℕ)
    (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (adversary : Forger) :
    OracleDistinguisher :=
  prfNonceToPrfDistinguisher msgLen seed hash
    (NonceMACScheme.randomNonceForger msgLen id (fun n _ => n + 1) adversary)

/-- `prfRandomNonceToPrfDistinguisher` is uniformly strict oracle-PPT (`IsOraclePPT encBool`)
whenever `msgLen`, `seed`, `hash`, and `adversary` are uniformly polynomial-time / strict PPT. -/
theorem isOraclePPT_prfRandomNonceToPrfDistinguisher
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {adversary : Forger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) :=
  isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash
    (NonceMACScheme.isOraclePPT_randomNonceForger hmsgLen ComputableInPolyTime.id'
      (by fun_prop) hadversary)

/-- Run the forger against uniform simulated nonces and tags via `nonceToDUF` composed with
`NonceMACScheme.randomNonceForger`, then predict a hash difference from the earliest reply at the
forgery's nonce. With no matching nonce, submit equal messages. -/
noncomputable def randomNonceToDUF (msgLen : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    ProbComp (UHF.DifferenceGuess (List Bool) (List Bool)) :=
  nonceToDUF msgLen (NonceMACScheme.randomNonceForger msgLen id (fun n _ => n + 1) adversary) n

/-- A strict oracle-PPT forger gives a uniform strict-PPT difference predictor. -/
theorem isPPTOn_randomNonceToDUF {msgLen : ℕ → ℕ} {adversary : Forger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary (UHF.encDifferenceGuess encBits encBits)
      (randomNonceToDUF msgLen adversary) :=
  isPPTOn_nonceToDUF hmsgLen
    (NonceMACScheme.isOraclePPT_randomNonceForger hmsgLen ComputableInPolyTime.id'
      (by fun_prop) hadversary)

private theorem sufCmaGame_carterWegmanRandomMAC_toReal_le_nonce
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n Q : ℕ} {adversary : Forger} (hq : (adversary n []).IsQueryBounded Q) :
    Pr[(carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
        adversary n] ≤
      (Q : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) +
        Pr[(carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
            (NonceMACScheme.randomNonceForger msgLen id (fun n _ => n + 1) adversary) n] := by
  have hle := NNReal.coe_le_coe.mpr <|
    NonceMACScheme.succProbability_sufCmaGame_randomMAC_le
      (M := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily)
      (nonceLenOfKey := fun sk => (dropDelimited sk).length) (by fun_prop)
      (fun _ _ hsk => length_dropDelimited_of_mem_carterWegmanKeyGen hsk)
      (bound := fun n _ => n + 1)
      (fun sk hsk msg nonce hmsg hnonce tag htag => by
        supp_cases hsk [carterWegmanNonceMAC, carterWegmanKeyGen, BitString.eval_sampleList] with
          ⟨_, -, prfKey, hprfKey, rfl⟩
        have hlen : prfKey.length = n := BitString.length_of_mem_support_uniformList hprfKey
        simp only [carterWegmanNonceMAC, carterWegmanNonceSign?, encProd_apply, encBits_apply,
          carterWegmanValidKey_delimit_append, dropDelimited_delimit_append, hlen, hmsg, hnonce,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, Cslib.Encoding.encOption_some,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
        simp [htag, BitString.length_listXor])
      hq
  simp only [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat] at hle
  refine hle.trans (add_le_add ?_ le_rfl)
  dsimp only [carterWegmanNonceMAC]
  rw [← mul_div_mul_left (Q.choose 2 : ℝ) ((2 : ℝ) ^ n) (two_ne_zero : (2 : ℝ) ≠ 0)]
  gcongr
  exact_mod_cast (by
    rw [Nat.choose_two_right, sq]
    exact (Nat.mul_div_le (Q * (Q - 1)) 2).trans (Nat.mul_le_mul_left Q (Nat.sub_le Q 1)) :
    2 * Q.choose 2 ≤ Q ^ 2)

/-- **Quantitative SUF-CMA bound for `carterWegmanRandomMAC`** (after [BonehShoup2023],
Theorem 7.9, Section 7.4, statement p. 270, proof pp. 271-273, for a hash that is an `ε`-DUF at
parameter `n`, with `ε` in place
of the theorem's DUF advantage): at security parameter `n`, the SUF-CMA forgery probability of any
`Q`-query `Forger` against `carterWegmanRandomMAC` is at most
`(Q : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + ε` plus the PRF distinguishing
advantage of `prfRandomNonceToPrfDistinguisher msgLen seed hash adversary`. -/
theorem sufCmaGame_carterWegmanRandomMAC_toReal_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n Q : ℕ} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) ε)
    {adversary : Forger} (hq : (adversary n []).IsQueryBounded Q) :
    Pr[(carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
        adversary n] ≤
      (Q : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + ε +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) n)) : ℝ) := by
  have h1 := sufCmaGame_carterWegmanRandomMAC_toReal_le_nonce hmsgLen hseed hhash hfamily hq
  have h2 := sufCmaGame_carterWegmanNonceMAC_toReal_le hmsgLen hseed hhash hfamily hh
    (NonceMACScheme.randomNonceForger msgLen id (fun n _ => n + 1) adversary)
  dsimp only [prfRandomNonceToPrfDistinguisher]
  linarith

/-- The quantitative randomized Carter–Wegman bound of [BonehShoup2023], v0.6, §7.4,
Theorem 7.9, (7.24), for fixed-width message words and XOR tags. The DUF term is the
success probability of the explicit predictor `randomNonceToDUF` in Attack Game 7.3. -/
theorem sufCmaGame_carterWegmanRandomMAC_toReal_le_computationalDUF
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n Q : ℕ} {adversary : Forger}
    (hseedLaw : ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    (hq : (adversary n []).IsQueryBounded Q) :
    let duf := UHF.differenceGame (fun d => pure d) (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString (fun p => randomNonceToDUF msgLen adversary p.1) n
    Pr[(carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
        adversary n] ≤
      (Q : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + Game.succProbability duf +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) n)) : ℝ) := by
  have h1 := sufCmaGame_carterWegmanRandomMAC_toReal_le_nonce hmsgLen hseed hhash hfamily hq
  have h2 := sufCmaGame_carterWegmanNonceMAC_toReal_le_computationalDUF keyCode hmsgLen hseed
    hhash hfamily (NonceMACScheme.randomNonceForger msgLen id (fun n _ => n + 1) adversary) hseedLaw
  dsimp only [prfRandomNonceToPrfDistinguisher, randomNonceToDUF] at h2 ⊢
  linarith

/-- Randomized Carter–Wegman SUF-CMA security ([BonehShoup2023], v0.6, §7.4, Theorem 7.9)
against uniform strict oracle-PPT forgers in the fixed-width word model. The keys of the hash
family are sampled uniformly and its digest difference is XOR. The DUF reduction receives
the security parameter as public setup and samples the signing transcript independently of
the hash key. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hseedLaw : ∀ n, ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    (hduf : UHF.IsComputationalDUF encUnary encBits (fun d => pure d)
      (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString) :
    (carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA :=
  (hprf.sufCma_carterWegmanNonceMAC_of_computationalDUF keyCode hmsgLen hseed hhash hseedLaw
    hduf).randomMAC (by fun_prop)
    (fun _ _ hsk => length_dropDelimited_of_mem_carterWegmanKeyGen hsk) negligible_inv_two_pow

/-- Statistical-DUF step toward [BonehShoup2023], Theorem 7.9 (Section 7.4, statement p. 270,
proof pp. 271-273), not the cited
result: if `family` is a `PseudorandomFunction` and `(seed n, hash n)` is an
`(ε n)`-almost-Δ-universal hash family on `BitString (msgLen n)` into `BitString n` with
`Negligible ε`, then `carterWegmanRandomMAC` satisfies `MACScheme.SUFCMA`.

The hash is assumed to be an `ε n`-DUF with negligible `ε`, that is, a statistical DUF
([BonehShoup2023], Definition 7.5, p. 269), whose bound holds against every adversary, efficient or
not. Theorem 7.9 assumes only a computational DUF: negligible advantage in Attack Game 7.3
(p. 268) for every efficient adversary. See
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF`. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_statisticalDUF
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (ε n))
    (hε : Negligible ε) :
    (carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA :=
  (hprf.sufCma_carterWegmanNonceMAC_of_statisticalDUF hmsgLen hseed hhash hh hε).randomMAC
    (by fun_prop) (fun _ _ hsk => length_dropDelimited_of_mem_carterWegmanKeyGen hsk)
    negligible_inv_two_pow

end Randomized

end Cslib.Crypto.Protocols.CarterWegman
