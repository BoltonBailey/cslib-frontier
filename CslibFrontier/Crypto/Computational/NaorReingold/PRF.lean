/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.PseudorandomFunction.TruthTable
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform `PseudorandomFunction` Instantiation of Naor–Reingold from DDH

This module connects the setup-parameterized universal-hash Naor–Reingold security theorems of
`CslibFrontier.Crypto.Computational.NaorReingold.Security` to the uniform bit-string primitives
`Cslib.Crypto.PseudorandomGenerator` and `Cslib.Crypto.PseudorandomFunction` over any deterministic
polynomial-time prime-order group family `desc : ℕ → F.Desc`:

1. **Key-expanded Naor–Reingold bit-string PRF (`naorReingoldSeededPRF`,
   `DDH.pseudorandomFunction_naorReingoldSeeded`)** (paraphrase of [NaorReingold2004], Section 4.1,
   Construction 4.2 and Theorem 4.3, combined with PRG key expansion so a uniform `n`-bit secret key
   supplies both the `n + 1` modular exponents and the two-universal hash seed required by
   `Cslib.Crypto.PseudorandomFunction`): given an expanding PRG `expand : List Bool → List Bool`
   producing at least `(n + 1) * expWidth n + n * (2 * bound (desc n) + 1)` bits from an `n`-bit key
   with `expWidth n ≥ (F.order (desc n)).size + n`, `naorReingoldSeededPRF` slices `expand key` into
   `n + 1` binary exponents `α₀, α₁, …, αₙ` and a universal-hash seed and evaluates
   `naorReingoldHashedWordEval`. When `F.DDH (fun n => PMF.pure (desc n))` holds and
   `2 ^ n / F.order (desc n)` is negligible, `naorReingoldSeededPRF` satisfies
   `Cslib.Crypto.PseudorandomFunction`.
2. **Direct algebraic PRG from DDH alone (`DDH.exists_pseudorandomGenerator`)**: evaluating 1-bit
   universal-hash Naor–Reingold (`outLen = 1`, whose Leftover Hash Lemma error decays via
   `DDH.negligible_expected_inv_order` without any external order-growth hypothesis) at
   `seedLen n + 1` distinct binary inputs `Cslib.BitString.lowBits (inBits n) i` stretches a uniform
   `seedLen n`-bit seed by one bit, and `Cslib.Crypto.GeneratorReindex.pseudorandomGenerator`
   reindexes it to a `Cslib.Crypto.PseudorandomGenerator` at every seed length `n`.
3. **End-to-end `PseudorandomFunction` from DDH (`DDH.exists_naorReingoldPseudorandomFunction`,
   `DDH.exists_pseudorandomFunction`)**: amplifying the DDH PRG via
   `Cslib.Crypto.PseudorandomGenerator.amplify` instantiates `naorReingoldSeededPRF` directly from
   `F.DDH (fun n => PMF.pure (desc n))` and `Negligible (fun n => 2 ^ n / F.order (desc n))`;
   combining `DDH.exists_pseudorandomGenerator` with the Goldreich–Goldwasser–Micali construction
   `PseudorandomGenerator.exists_pseudorandomFunction` ([GGM1986]) also yields
   `∃ family, PseudorandomFunction family` from `F.DDH (fun n => PMF.pure (desc n))` alone.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldSeededPRF`: keyed bit-string family evaluating
  `naorReingoldHashedWordEval` on exponents and hash seed expanded from an `n`-bit secret key.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_naorReingoldSeededPRF`: polynomial-time
  evaluation of `naorReingoldSeededPRF`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.pseudorandomFunction_naorReingoldSeeded`:
  `PseudorandomFunction` security of `naorReingoldSeededPRF` from DDH, a key-expanding PRG, and
  negligible `2 ^ n / F.order (desc n)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.exists_pseudorandomGenerator`: existence of a uniform
  one-bit-stretch `PseudorandomGenerator` from `F.DDH (fun n => PMF.pure (desc n))` alone.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.exists_naorReingoldPseudorandomFunction`: existence of
  parameters instantiating `naorReingoldSeededPRF` as a `PseudorandomFunction` from DDH and
  negligible `2 ^ n / F.order (desc n)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.exists_pseudorandomFunction`: existence of a uniform
  `PseudorandomFunction` from `F.DDH (fun n => PMF.pure (desc n))` alone via
  `DDH.exists_pseudorandomGenerator` and the Goldreich–Goldwasser–Micali construction ([GGM1986]).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.10 (Exercise 4.18, p. 172) and Section 10.11
  (Exercises 10.4, 10.8, and 10.11, pp. 424–426).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Construction 4.1, Theorem 4.1, Lemma 4.2,
  Construction 4.2, Theorem 4.3, and Remark 4.2).
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-! ### Tape Parsing and Uniform-Tape Indistinguishability -/

private def parseNaorReingoldTape (count expWidth hashLen : ℕ) (tape : List Bool) :
    ℕ × List ℕ × List Bool :=
  let rest := tape.drop expWidth
  let α₀ := Cslib.BitString.binaryValue (tape.take expWidth)
  let αs := (Cslib.BitString.listRows count expWidth (rest.take (count * expWidth))).map
    Cslib.BitString.binaryValue
  let hashSeed := (rest.drop (count * expWidth)).take hashLen
  (α₀, αs, hashSeed)

private def evalNaorReingoldTape (inLen outLen : ℕ → ℕ) (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth : ℕ → ℕ) (n : ℕ) (tape query : List Bool) : List Bool :=
  let parsed :=
    parseNaorReingoldTape (inLen n) (expWidth n) (outLen n * (2 * bound (desc n) + 1)) tape
  F.naorReingoldHashedWordEval (outLen n) bound (desc n) parsed.2.2 parsed.1 parsed.2.1 query

private theorem evalNaorReingoldTape_take (inLen outLen : ℕ → ℕ) (desc : ℕ → F.Desc)
    (bound : F.Desc → ℕ) (expWidth : ℕ → ℕ) {n limit : ℕ}
    (hlim : expWidth n + (inLen n * expWidth n + outLen n * (2 * bound (desc n) + 1)) ≤ limit)
    (tape query : List Bool) :
    F.evalNaorReingoldTape inLen outLen desc bound expWidth n (tape.take limit) query =
      F.evalNaorReingoldTape inLen outLen desc bound expWidth n tape query := by
  simp only [evalNaorReingoldTape, parseNaorReingoldTape, List.take_take, List.drop_take,
    Nat.min_eq_left (show expWidth n ≤ limit by omega),
    Nat.min_eq_left (show inLen n * expWidth n ≤ limit - expWidth n by omega),
    Nat.min_eq_left (show outLen n * (2 * bound (desc n) + 1) ≤
      limit - expWidth n - inLen n * expWidth n by omega)]

private theorem computableInPolyTime_evalNaorReingoldTape_of {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {inLen outLen : ℕ → ℕ} {desc : ℕ → F.Desc} {bound : F.Desc → ℕ} {expWidth : ℕ → ℕ}
    {param : α → ℕ} {tape query : α → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    (hexp : ComputableInPolyTime expWidth encUnary encUnary)
    (hparam : ComputableInPolyTime param input encUnary)
    (htape : ComputableInPolyTime tape input encBits)
    (hquery : ComputableInPolyTime query input encBits) :
    ComputableInPolyTime
      (fun a => F.evalNaorReingoldTape inLen outLen desc bound expWidth
        (param a) (tape a) (query a))
      input encBits := by
  have _ := F.computableInPolyTime_naorReingoldHashedWordEval hbound
  realize_ppt [evalNaorReingoldTape, parseNaorReingoldTape]

attribute [local fun_prop] computableInPolyTime_evalNaorReingoldTape_of

private noncomputable def binaryZModLaw (width q : ℕ) : PMF (ZMod q) :=
  ((Cslib.BitString.uniformList width).map Cslib.BitString.binaryValue).map Nat.cast

private theorem dist_binaryZModLaw_le {s width q : ℕ} [NeZero q]
    (hw : q.size + s ≤ width) :
    dist (binaryZModLaw width q) (PMF.uniformOfFintype (ZMod q)) ≤ 1 / 2 ^ s := by
  rw [show binaryZModLaw width q = (ProbComp.eval (ProbComp.sampleModNat width q)).map Nat.cast by
    simp [binaryZModLaw, pmf_norm, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
      Cslib.BitString.eval_sampleList, ZMod.natCast_mod]]
  exact (ProbComp.dist_map_natCast_eval_sampleModNat_le width q).trans <|
    (div_le_div₀ (by positivity)
      (by exact_mod_cast (Nat.lt_size_self q).le : (q : ℝ) ≤ (2 : ℝ) ^ q.size)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hw)).trans_eq
      (by rw [pow_add, div_mul_eq_div_div, div_self (by positivity)])

private theorem uniformList_map_parseNaorReingoldTape (count expWidth hashLen : ℕ) :
    (Cslib.BitString.uniformList (expWidth + (count * expWidth + hashLen))).map
      (parseNaorReingoldTape count expWidth hashLen) =
    ((Cslib.BitString.uniformList expWidth).map Cslib.BitString.binaryValue).bind fun α₀ =>
      ((PMF.iid ((Cslib.BitString.uniformList expWidth).map Cslib.BitString.binaryValue) count).map
        List.ofFn).bind fun αs =>
        (Cslib.BitString.uniformList hashLen).map fun seed => (α₀, αs, seed) := by
  unfold parseNaorReingoldTape
  dsimp only
  rw [Cslib.BitString.uniformList_map_split3 expWidth (count * expWidth) hashLen
      (fun a b c => (Cslib.BitString.binaryValue a,
        (Cslib.BitString.listRows count expWidth b).map Cslib.BitString.binaryValue,
        c.take hashLen)),
    ← Cslib.BitString.uniformList_map_listRows count expWidth Cslib.BitString.binaryValue]
  conv_rhs => rw [← Cslib.BitString.uniformList_take (le_refl hashLen)]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

private noncomputable def nrOracleRun (inLen : ℕ) (f : List Bool → List Bool)
    (adv : OracleDistinguisher) (n : ℕ) : PMF Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      pure (if request.2.length = inLen then f request.2 else []))
    (adv n [])

private def nrTapeLen (inLen outLen : ℕ → ℕ) (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth : ℕ → ℕ) (n : ℕ) : ℕ :=
  expWidth n + (inLen n * expWidth n + outLen n * (2 * bound (desc n) + 1))

private theorem advantage_evalNaorReingoldTape_uniform_le (inLen outLen : ℕ → ℕ)
    (desc : ℕ → F.Desc) (bound : F.Desc → ℕ) (expWidth : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hexp : (F.order (desc n)).size + n ≤ expWidth n) :
    Game.advantage
      ((Cslib.BitString.uniformList (F.nrTapeLen inLen outLen desc bound expWidth n)).bind
        fun tape => nrOracleRun (inLen n)
          (F.evalNaorReingoldTape inLen outLen desc bound expWidth n tape) adversary n)
      (F.naorReingoldHashedRealGame (fun k => PMF.pure (desc k)) inLen outLen bound
        (fun k _ => adversary k []) n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  have : NeZero (F.order (desc n)) := ⟨(F.prime_order (desc n)).ne_zero⟩
  let detRun (α : Fin (inLen n + 1) → ZMod (F.order (desc n))) : PMF Bool :=
    (Cslib.BitString.uniformList (outLen n * (2 * bound (desc n) + 1))).bind fun seed =>
      nrOracleRun (inLen n) (fun q => F.linearHashKDF (fun _ => outLen n) bound
        ((desc n, seed), F.encode (desc n) (F.naorReingoldEval (desc n) (α 0) (α ∘ Fin.succ)
          (BitString.ofList (inLen n) q)))) adversary n
  let μ := binaryZModLaw (expWidth n) (F.order (desc n))
  let ν := PMF.uniformOfFintype (ZMod (F.order (desc n)))
  rw [Game.advantage_eq_nnDist, ← NNReal.coe_le_coe, coe_nnDist]
  refine (congrArg₂ dist (x' := (PMF.iid μ (inLen n + 1)).bind detRun)
    (y' := (PMF.iid ν (inLen n + 1)).bind detRun) ?_ ?_).trans_le <|
    ((PMF.dist_bind_le _ _ detRun).trans (PMF.dist_iid_le μ ν (inLen n + 1))).trans <|
      (mul_le_mul_of_nonneg_left (dist_binaryZModLaw_le hexp) (by positivity)).trans_eq
        (by simp [div_eq_mul_inv])
  · refine (PMF.bind_map _ (parseNaorReingoldTape (inLen n) (expWidth n)
      (outLen n * (2 * bound (desc n) + 1))) (fun p => nrOracleRun (inLen n)
        (F.naorReingoldHashedWordEval (outLen n) bound (desc n) p.2.2 p.1 p.2.1)
        adversary n)).symm.trans ?_
    rw [nrTapeLen, uniformList_map_parseNaorReingoldTape]
    conv_rhs => rw [PMF.iid_eq_pi, PMF.pi_fin_succ]
    simp only [μ, binaryZModLaw, detRun, nrOracleRun, pmf_norm, PMF.iid_map, ← PMF.iid_eq_pi,
      Fin.cons_zero, Function.comp_def, Fin.cons_succ]
    refine congrArg (PMF.bind _) (funext fun a₀ => congrArg (PMF.bind _) (funext fun aVec =>
      congrArg (PMF.bind _) (funext fun seed => congrArg (OracleComp.interpret · _) (funext fun
        | .inl _ => rfl
        | .inr req => ?_))))
    dsimp only [OracleComp.sumHandler]
    split_ifs with hq
    · rw [← BitString.ofFn_ofList hq]
      simp [naorReingoldHashedWordEval, F.naorReingoldWordEval_eq_encode]
    · rfl
  · rw [PMF.iid_eq_pi, PMF.pi_fin_succ]
    simp only [pmf_norm, naorReingoldHashedRealGame, seededSetup, linearHashSeedLen,
      ν, detRun, nrOracleRun, PMF.pi_uniformOfFintype, Fin.cons_zero, Function.comp_def,
      Fin.cons_succ]
    pmf_swap

private theorem naorReingoldHashedIdealGame_pure_const (inLen outLen : ℕ → ℕ)
    (desc : ℕ → F.Desc) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) inLen outLen bound
      (fun k _ => adversary k []) n =
    (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
      nrOracleRun (inLen n)
        (fun q => List.ofFn (f (BitString.ofList (inLen n) q))) adversary n := by
  simp only [naorReingoldHashedIdealGame, nrOracleRun, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_const]

/-! ### Key-Expanded Naor–Reingold `PseudorandomFunction` -/

/-- Keyed bit-string family evaluating the universal-hash Naor–Reingold construction
`naorReingoldHashedWordEval` after expanding `key` via `expand` into `key.length + 1`
`expWidth key.length`-bit binary exponents and a
`key.length * (2 * bound (desc key.length) + 1)`-bit two-universal hash seed (paraphrase of
[NaorReingold2004], Section 4.1, Construction 4.2, combined with PRG key expansion so a uniform
`n`-bit secret key suffices for `Cslib.Crypto.PseudorandomFunction`). -/
@[expose] def naorReingoldSeededPRF (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth : ℕ → ℕ) (expand : List Bool → List Bool)
    (key query : List Bool) : List Bool :=
  let n := key.length
  let E := expWidth n
  let H := n * (2 * bound (desc n) + 1)
  let tape := expand key
  let rest := tape.drop E
  let α₀ := Cslib.BitString.binaryValue (tape.take E)
  let αs := (Cslib.BitString.listRows n E (rest.take (n * E))).map Cslib.BitString.binaryValue
  let hashSeed := (rest.drop (n * E)).take H
  F.naorReingoldHashedWordEval n bound (desc n) hashSeed α₀ αs query

/-- `naorReingoldSeededPRF` always outputs a bit string of length `key.length`. -/
@[simp] theorem length_naorReingoldSeededPRF (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth : ℕ → ℕ) (expand : List Bool → List Bool) (key query : List Bool) :
    (F.naorReingoldSeededPRF desc bound expWidth expand key query).length = key.length := by
  simp [naorReingoldSeededPRF]

/-- `naorReingoldSeededPRF` is computable in deterministic polynomial time when `desc`, `bound`,
`expWidth`, and `expand` are polynomial-time computable. -/
theorem computableInPolyTime_naorReingoldSeededPRF {desc : ℕ → F.Desc} {bound : F.Desc → ℕ}
    {expWidth : ℕ → ℕ} {expand : List Bool → List Bool}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    (hexpWidth : ComputableInPolyTime expWidth encUnary encUnary)
    (hexpand : ComputableInPolyTime expand encBits encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        F.naorReingoldSeededPRF desc bound expWidth expand p.1 p.2)
      (encProd encBits encBits) encBits := by
  change ComputableInPolyTime (fun p : List Bool × List Bool =>
    F.evalNaorReingoldTape id id desc bound expWidth p.1.length (expand p.1) p.2) _ _
  fun_prop

/-- PRG distinguisher testing `evalNaorReingoldTape` on its challenge tape against `adversary`. -/
noncomputable def prfTapeDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound : F.Desc → ℕ) (expWidth : ℕ → ℕ)
    (adversary : OracleDistinguisher) : Distinguisher :=
  fun n tape =>
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
        fun request _ =>
          pure (if request.2.length = n then
            F.evalNaorReingoldTape id id desc bound expWidth n tape request.2
          else [], ()))
      (adversary n [])).run ()

/-- Uniform strict PPT certificate for `prfTapeDistinguisher`. -/
theorem isPPT_prfTapeDistinguisher (F : PrimeOrderGroupFamily)
    {desc : ℕ → F.Desc} {bound : F.Desc → ℕ} {expWidth : ℕ → ℕ}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    (hexpWidth : ComputableInPolyTime expWidth encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsPPT encBool (prfTapeDistinguisher F desc bound expWidth adversary) := by
  unfold prfTapeDistinguisher
  exact (hadversary.run_interpret_preprocess_of_finite (input := encProd encUnary encBits)
    (State := Unit) (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
    (prepare := fun p : ℕ × List Bool => (p.1, [])) (initial := fun _ => ())
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).map (ComputableInPolyTime.fst _ _)

private theorem eval_prfTapeDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound : F.Desc → ℕ) (expWidth : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) (tape : List Bool) :
    ProbComp.eval (prfTapeDistinguisher F desc bound expWidth adversary n tape) =
      nrOracleRun n (F.evalNaorReingoldTape id id desc bound expWidth n tape) adversary n := by
  simpa only [prfTapeDistinguisher, nrOracleRun, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret, ProbComp.eval_pure, PMF.monad_pure_eq_pure,
    PMF.pure_map, PMF.map_comp,
    show (Prod.fst ∘ fun x : Bool => (x, ())) = id from rfl, PMF.map_id] using
    congrArg (PMF.map Prod.fst) <| ProbOracleComp.run_interpret_readOnly (State := Unit)
      (fun (req : Unit × List Bool) (_ : Unit) => PMF.pure (if req.2.length = n then
        F.evalNaorReingoldTape id id desc bound expWidth n tape req.2 else [])) (adversary n []) ()

private theorem negligible_naorReingoldHashedGame_ideal_pure {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {bound : F.Desc → ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedRealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n)
        (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n) :=
  hDDH.negligible_naorReingoldHashedGame_ideal (inLen := id) (outLen := id)
    (descBound := fun n => (F.encDesc (desc n)).length)
    (qMin := fun n => F.order (desc n)) .id' .id'
    hbound_poly ((ComputableInPolyTime.encoding_length F.encDesc).comp hdesc).polynomiallyBounded
    (fun _ _ hd => by simp_all) (fun n _ hd => (by simpa using hd) ▸ hbound n)
    (fun n => (F.prime_order (desc n)).pos) (fun _ _ hd => by simp_all) hneg (by realize_ppt)

/-- **Concrete 3-hop bound for `naorReingoldSeededPRF`**: reduces distinguishing advantage
against `naorReingoldSeededPRF` to PRG distinguishing advantage for `prfTapeDistinguisher`,
exponent modular-sampling loss `(n + 1) / 2 ^ n`, and hashed Naor–Reingold PRF advantage. -/
theorem advantage_naorReingoldSeededPRF_le (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth targetLen : ℕ → ℕ) (expand : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hexp : (F.order (desc n)).size + n ≤ expWidth n)
    (hlen : expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1)) ≤ targetLen n) :
    Game.advantage
      ((prfRealGame id (F.naorReingoldSeededPRF desc bound expWidth expand) adversary n).eval)
      ((prfIdealGame id id adversary n).eval) ≤
      Game.advantage
        (ProbComp.eval
          (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n))
        (ProbComp.eval
          (prgIdealGame targetLen (F.prfTapeDistinguisher desc bound expWidth adversary) n)) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        Game.advantage
          (F.naorReingoldHashedRealGame (fun k => PMF.pure (desc k)) id id bound
            (fun k _ => adversary k []) n)
          (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
            (fun k _ => adversary k []) n) := by
  let D_tape := prfTapeDistinguisher F desc bound expWidth adversary
  refine (congrArg₂ Game.advantage (x' := ProbComp.eval (prgRealGame expand D_tape n))
    (y' := F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
      (fun k _ => adversary k []) n) ?_ ?_).trans_le ?_
  · simp only [pmf_norm, prfRealGame, id_eq, ProbOracleComp.run, eval_prgRealGame,
      distinguishingGame_eq_bind, generatorEnsemble, ProbOracleComp.eval_interpret,
      BitString.eval_sampleList, D_tape, eval_prfTapeDistinguisher,
      nrOracleRun, PMF.monad_pure_eq_pure]
    exact PMF.bind_congr_on_support _ _ _ fun key hkey => by
      simp only [prfOracle, naorReingoldSeededPRF, evalNaorReingoldTape,
        parseNaorReingoldTape, id_eq,
        BitString.length_of_mem_support_uniformList hkey]
  · simp only [naorReingoldHashedIdealGame_pure_const, prfIdealGame, id_eq, nrOracleRun,
      ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_interpret,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, randomFunctionOracle]
  · have hmid :=
      advantage_evalNaorReingoldTape_uniform_le F id id desc bound expWidth adversary n hexp
    dsimp only [nrTapeLen, id_eq] at hmid
    rw [← BitString.uniformList_take hlen] at hmid
    simp only [pmf_norm, nrOracleRun, evalNaorReingoldTape_take F id id desc bound expWidth
      (limit := expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1))) le_rfl] at hmid
    rw [show (BitString.uniformList (targetLen n)).bind _ =
        ProbComp.eval (prgIdealGame targetLen D_tape n) by
      simp [eval_prgIdealGame, distinguishingGame_eq_bind, D_tape,
        eval_prfTapeDistinguisher, nrOracleRun]] at hmid
    game_trans using [le_rfl, hmid, le_rfl]

/-- **Uniform `PseudorandomFunction` security of `naorReingoldSeededPRF`** (paraphrase of
[NaorReingold2004], Section 4.1, Construction 4.2 and Theorem 4.3, combined with PRG key
expansion): if `desc : ℕ → F.Desc` is a deterministic polynomial-time group family satisfying
`F.DDH (fun n => PMF.pure (desc n))` with `2 ^ n / F.order (desc n)` negligible, `expWidth n ≥
(F.order (desc n)).size + n`, and `expand` is a `PseudorandomGenerator` stretching `n`-bit keys to
at least `(n + 1) * expWidth n + n * (2 * bound (desc n) + 1)` bits, then `naorReingoldSeededPRF`
is a uniform `PseudorandomFunction`. -/
theorem DDH.pseudorandomFunction_naorReingoldSeeded {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {bound : F.Desc → ℕ} {expWidth targetLen : ℕ → ℕ}
    {expand : List Bool → List Bool}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hexpWidth_poly : ComputableInPolyTime expWidth encUnary encUnary)
    (hexpWidth : ∀ n, (F.order (desc n)).size + n ≤ expWidth n)
    (hexpand : PseudorandomGenerator expand targetLen)
    (htarget : ∀ n, (n + 1) * expWidth n + n * (2 * bound (desc n) + 1) ≤ targetLen n)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0)) :
    PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand) :=
  ⟨F.computableInPolyTime_naorReingoldSeededPRF hdesc hbound_poly hexpWidth_poly hexpand.polyTime,
    fun key query _ => F.length_naorReingoldSeededPRF _ _ _ _ key query, fun adversary hadversary =>
      negligible_of_le (((hexpand.indistinguishable _
          (isPPT_prfTapeDistinguisher F hdesc hbound_poly hexpWidth_poly hadversary)).add
        (by negligible : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)).add
        (negligible_naorReingoldHashedGame_ideal_pure hDDH hdesc hbound_poly
          hbound hneg hadversary))
        fun n => by
          simpa only [eval_prgRealGame, eval_prgIdealGame, Pi.add_apply] using
            F.advantage_naorReingoldSeededPRF_le desc bound expWidth targetLen expand adversary n
              (hexpWidth n) (by linarith [htarget n])⟩

/-! ### Direct Algebraic `PseudorandomGenerator` from DDH Alone -/

private theorem seedLen_succ_le_two_pow (e h : ℕ) :
    e + ((e + h + 4) * e + h) + 1 ≤ 2 ^ (e + h + 4) := by
  suffices ∀ s, s * s + 6 * s + 7 ≤ 2 ^ (s + 4) by nlinarith [this (e + h)]
  intro s
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    nlinarith

private theorem uniformOfFintype_map_lowBits_randomFunction {r M : ℕ} (hM : M ≤ 2 ^ r) :
    (PMF.uniformOfFintype (BitString r → BitString 1)).map
      (fun f => ((List.range M).map (Cslib.BitString.lowBits r)).map fun word =>
        (if word.length = r then List.ofFn (f (BitString.ofList r word)) else []).headD false) =
    BitString.uniformList M := by
  let x : Fin M ↪ BitString r := ⟨fun j => BitString.ofList r (Cslib.BitString.lowBits r j.val),
    fun a b h => Fin.ext <| Cslib.BitString.lowBits_injective_of_lt
      (a.isLt.trans_le hM) (b.isLt.trans_le hM)
      (BitString.ofList_injOn r
        (BitString.length_lowBits r a.val) (BitString.length_lowBits r b.val) h)⟩
  refine Eq.trans ?_ (by simpa using
    Cslib.BitString.uniformOfFintype_map_readPrefixes x (fun _ => 1) (fun _ => le_rfl))
  refine congrArg (PMF.map · _) (funext fun f => ?_)
  have : ∀ l : List (Fin M), (l.map fun i => [f (x i) 0]).flatten = l.map fun i => f (x i) 0 :=
    fun l => by induction l <;> simp [*]
  rw [List.ofFn_eq_map, this (List.finRange M)]
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange,
      Cslib.BitString.length_lowBits,
      ↓reduceIte, List.ofFn_succ, List.ofFn_zero, List.headD_cons, x]
    rfl

private theorem exists_poly_encode_bound (F : PrimeOrderGroupFamily) :
    ∃ bound : F.Desc → ℕ,
      ComputableInPolyTime bound F.encDesc encUnary ∧
      ∀ d : F.Desc, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d := by
  obtain ⟨cB, eB, hbound⟩ := F.exists_length_encode_le
  exact ⟨fun d => cB * ((F.encDesc d).length + 1) ^ eB, by fun_prop, hbound⟩

private def ddhPRGCore (F : PrimeOrderGroupFamily) (inBits : ℕ → ℕ) (desc : ℕ → F.Desc)
    (bound : F.Desc → ℕ) (expWidth seedLen : ℕ → ℕ) (n : ℕ) (seed : List Bool) : List Bool :=
  (List.range (seedLen n + 1)).map fun i =>
    (F.evalNaorReingoldTape inBits (fun _ => 1) desc bound expWidth n seed
      (Cslib.BitString.lowBits (inBits n) i)).headD false

private theorem negligible_naorReingoldHashedGame_ideal_const_pure {F : PrimeOrderGroupFamily}
    {inBits : ℕ → ℕ} {desc : ℕ → F.Desc} {bound : F.Desc → ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hinBits : ComputableInPolyTime inBits encUnary encUnary)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ d : F.Desc, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedRealGame (fun k => PMF.pure (desc k)) inBits (fun _ => 1) bound
          (fun k _ => adv k []) n)
        (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) inBits (fun _ => 1) bound
          (fun k _ => adv k []) n) :=
  hDDH.negligible_naorReingoldHashedGame_ideal_const 1 hinBits hbound_poly
    ((ComputableInPolyTime.encoding_length F.encDesc).comp hdesc).polynomiallyBounded
    (fun _ _ hd => by simp_all)
    (fun n _ hd => (by simpa using hd) ▸ hbound (desc n))
    (by realize_ppt)

/-- **Existence of a uniform `PseudorandomGenerator` from DDH alone**: for any deterministic
polynomial-time prime-order group family `desc : ℕ → F.Desc` satisfying
`F.DDH (fun n => PMF.pure (desc n))`, evaluating 1-bit universal-hash Naor–Reingold at distinct
binary inputs and reindexing via `GeneratorReindex.pseudorandomGenerator` yields a uniform
`PseudorandomGenerator` with one-bit stretch at every seed length. -/
theorem DDH.exists_pseudorandomGenerator {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    ∃ generator : List Bool → List Bool, PseudorandomGenerator generator (fun n => n + 1) := by
  obtain ⟨bound, hbound_poly, hbound⟩ := exists_poly_encode_bound F
  let expWidth n := (F.order (desc n)).size + n + 1
  let hashLen n := 2 * bound (desc n) + 1
  let inBits n := expWidth n + hashLen n + 4
  let seedLen n := expWidth n + (inBits n * expWidth n + hashLen n)
  let core := ddhPRGCore F inBits desc bound expWidth seedLen
  have _ := F.computableInPolyTime_order
  have _ := KabanetsCai.isOraclePPTOn_queryTable
  have hexp_poly : ComputableInPolyTime expWidth encUnary encUnary := by realize_ppt [expWidth]
  have hinBits_poly : ComputableInPolyTime inBits encUnary encUnary := by
    realize_ppt [inBits, hashLen]
  have hseedLen_poly : ComputableInPolyTime seedLen encUnary encUnary := by
    realize_ppt [seedLen, hashLen]
  refine ⟨GeneratorReindex.generate seedLen core,
    GeneratorReindex.pseudorandomGenerator hseedLen_poly
      (fun n => by dsimp only [seedLen, expWidth]; omega)
      (by realize_ppt [core, ddhPRGCore])
      (fun _ _ _ => by simp [core, ddhPRGCore]) fun D hD => ?_⟩
  let queries n := (List.range (seedLen n + 1)).map (Cslib.BitString.lowBits (inBits n))
  let adv : OracleDistinguisher := fun n _ =>
    KabanetsCai.queryTable (queries n) >>= (ProbOracleComp.sample <| D n ·)
  refine negligible_of_le
    ((by negligible : Negligible fun n => ((inBits n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n).add
      (negligible_naorReingoldHashedGame_ideal_const_pure (adv := adv) hDDH
        hinBits_poly hdesc hbound_poly hbound
        (by realize_ppt [adv, queries]))) fun n => ?_
  have hinterp (f : List Bool → List Bool) : nrOracleRun (inBits n) f adv n =
      ProbComp.eval (D n ((List.range (seedLen n + 1)).map fun i =>
        (f (BitString.lowBits (inBits n) i)).headD false)) := by
    rw [nrOracleRun, OracleComp.interpret_bind, KabanetsCai.interpret_queryTable ProbComp.unifOracle
        (fun q => if q.length = inBits n then f q else []) (queries n),
      pure_bind, ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
    simp [queries, List.map_map, Function.comp_def, Cslib.BitString.length_lowBits, ProbComp.eval]
  have hideal := by
    simpa only [hinterp] using
      naorReingoldHashedIdealGame_pure_const F inBits (fun _ => 1) desc bound adv n
  dsimp only
  rw [← uniformOfFintype_map_lowBits_randomFunction (r := inBits n) (M := seedLen n + 1)
    (by simpa only [seedLen, inBits] using seedLen_succ_le_two_pow (expWidth n) (hashLen n))]
  simp only [pmf_norm, distinguishingGame_eq_bind, core, ddhPRGCore, List.map_map,
    Function.comp_def, Cslib.BitString.length_lowBits, ↓reduceIte, ← hideal]
  exact (Game.advantage_triangle _ _ _).trans <| add_le_add
    (by simpa only [nrTapeLen, one_mul, hinterp, seedLen, hashLen] using
      (advantage_evalNaorReingoldTape_uniform_le F inBits (fun _ => 1) desc bound expWidth adv n
        (by dsimp only [expWidth]; omega))) le_rfl

/-- **Existence of an explicit Naor–Reingold `PseudorandomFunction` from DDH**: for any
deterministic polynomial-time prime-order group family `desc : ℕ → F.Desc` satisfying
`F.DDH (fun n => PMF.pure (desc n))` with `2 ^ n / F.order (desc n)` negligible, there exist
polynomial-time parameters `bound`, `expWidth`, and `expand` such that
`F.naorReingoldSeededPRF desc bound expWidth expand` is a uniform `PseudorandomFunction`. -/
theorem DDH.exists_naorReingoldPseudorandomFunction {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0)) :
    ∃ (bound : F.Desc → ℕ) (expWidth : ℕ → ℕ) (expand : List Bool → List Bool),
      PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand) := by
  obtain ⟨bound, hbound_poly, hbound⟩ := exists_poly_encode_bound F
  obtain ⟨G, hG⟩ := hDDH.exists_pseudorandomGenerator hdesc
  let expWidth (n : ℕ) := (F.order (desc n)).size + n + 1
  have _ := F.computableInPolyTime_order
  exact ⟨bound, expWidth, _, hDDH.pseudorandomFunction_naorReingoldSeeded hdesc hbound_poly
    (fun n => hbound (desc n)) (by realize_ppt [expWidth])
    (fun n => by dsimp only [expWidth]; omega)
    (hG.amplify (fun n => (n + 1) * expWidth n + n * (2 * bound (desc n) + 1))
      (by realize_ppt [expWidth]) fun n => by dsimp only [expWidth]; nlinarith)
    (fun _ => le_rfl) hneg⟩

/-- **Existence of a uniform `PseudorandomFunction` from DDH alone**: any deterministic
polynomial-time prime-order group family `desc : ℕ → F.Desc` satisfying
`F.DDH (fun n => PMF.pure (desc n))` yields a uniform `PseudorandomFunction` by combining the
1-bit-stretch Naor–Reingold generator `DDH.exists_pseudorandomGenerator` with the
Goldreich–Goldwasser–Micali tree construction `PseudorandomGenerator.exists_pseudorandomFunction`
([GGM1986]). For the direct Naor–Reingold PRF family under `Negligible (2 ^ n / F.order (desc n))`,
see `DDH.exists_naorReingoldPseudorandomFunction`. -/
theorem DDH.exists_pseudorandomFunction {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    ∃ family : List Bool → List Bool → List Bool, PseudorandomFunction family :=
  (hDDH.exists_pseudorandomGenerator hdesc).elim fun _ hG => hG.exists_pseudorandomFunction

end PrimeOrderGroupFamily

end Cslib.Crypto
