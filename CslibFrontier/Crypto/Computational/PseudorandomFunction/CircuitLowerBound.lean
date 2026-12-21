/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CriticalPath
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.TruthTable
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Circuit.InnerSize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Unconditional `2n - 2` `B₂`-circuit size lower bound for pseudorandom functions

For every Boolean-output PRF ensemble, at all sufficiently large input lengths `n`, some
function in its support requires at least `2 * n - 2` gates. This gives the worst-case bound
of [FanLiYang2022, Theorem 7.5, p. 41] over the complete two-input Boolean basis `B₂`.
Definition 4.9 (p. 28) takes the maximum of the minimum gate counts over the collection `Fₙ`
supporting the distribution. A witness in the support belongs to every such collection.

The proof establishes the stronger distributional bound that the probability of sampling a
function below the threshold is negligible. The keyed corollaries apply this bound to the first
output bit of a word-valued PRF and then to circuits computing all its output bits.

## Proof architecture and design notes

* **Boolean PRF ensemble (`BooleanPRF`) and bridge from `PseudorandomFunction`**:
  Fan, Li, and Yang (Definitions 4.4–4.5) model a PRF as a sequence of distributions
  `D : ∀ n, PMF (BooleanFunction n)` on `1`-bit-output Boolean functions indistinguishable from
  `PMF.uniformOfFintype (BooleanFunction n)` by uniform oracle-PPT distinguishers. We define this
  model (`booleanOracle`, `booleanPRFRealGame`, `booleanPRFIdealGame`, `BooleanPRF`) and prove that
  projecting `Cslib.Crypto.PseudorandomFunction` (`{0, 1}^n × {0, 1}^n → {0, 1}^n`) to its first
  output bit yields a `BooleanPRF` (`PseudorandomFunction.booleanPRF`). Because designating output
  wires is gate-free in `Cslib.Circuits.Circuit`, the `2 * n - 2` lower bound transfers immediately
  both to the first-output-bit ensemble and to `n`-output `B₂` circuits computing the full keyed
  function.
* **Deterministic distinct restrictions via `BitString.lowBits`**:
  Instead of sampling random restrictions and bounding repeat-collision probabilities, both oracle
  distinguishers evaluate `n` deterministic distinct restrictions encoded by
  `BitString.lowBits (n - 1) t` (injective on `t < n` for `2 ≤ n`) and
  `BitString.lowBits (n - 2) t` (injective on `t < n` for `5 ≤ n`), issued in one batch through
  `KabanetsCai.queryTable`. For a uniformly random `f : BooleanFunction n`, surjective `GF(2)`
  linear projections (`PMF.uniformOfFintype_map_addHom`) show the `n` restricted subfunctions for
  any fixed variable or variable pair are i.i.d. uniform.
* **Isolated-variable distinguisher (Lemma 7.3)**:
  Note that Lemma 7.3's brief prose ("all `n` sampled restrictions give the same output") refers to
  each `(n - 1)`-bit restriction on `Fin n \ {x}` yielding a constant `1`-bit function
  `f (ρ[x := false]) = f (ρ[x := true])` (matching the isolated-variable collision pairs `I_n` in
  the proof of Theorem 7.6 in Section 7.2 of [FanLiYang2022]), which occurs with probability
  `(1 / 2) ^ n` per coordinate `x` against a random function and probability `1` when `x` is
  isolated.
* **Critical-path intersection distinguisher (Lemma 7.2)**:
  For each `x < y` in `Fin n`, `criticalPathDistinguisher` tests whether none of the `n` restricted
  `2`-bit functions on `(x, y)` is AND-type (`8 / 16 = 1 / 2` of `B₂` gates) or none is XOR-type
  (`2 / 16 = 1 / 8` of `B₂` gates, so `14 / 16 = 7 / 8` are non-XOR-type). By
  `not_isAndType_or_not_isXorType_of_not_disjoint_criticalPath`, intersecting critical paths force
  acceptance with probability `1`, whereas a uniform random function is accepted with probability at
  most `n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`.

## Main definitions

* `Cslib.Crypto.booleanOracle`, `Cslib.Crypto.evalBooleanOracle`,
  `Cslib.Crypto.booleanPRFRealGame`, `Cslib.Crypto.booleanPRFIdealGame`, `Cslib.Crypto.BooleanPRF`:
  Boolean-output PRF ensembles ([FanLiYang2022], Definitions 4.4–4.5).
* `Cslib.Crypto.prfFirstBitEnsemble`, `Cslib.Crypto.firstBitDistinguisher`: first-output-bit
  ensemble and distinguisher adapter for a word-valued family.
* `Cslib.Crypto.isolatedVarDistinguisher`: oracle-PPT distinguisher for functions with an isolated
  coordinate ([FanLiYang2022], Lemma 7.3).
* `Cslib.Crypto.criticalPathDistinguisher`: oracle-PPT distinguisher for functions whose
  `NoDeadGates` `B₂` circuit has intersecting critical paths ([FanLiYang2022], Lemma 7.2).

## Main results

* `Cslib.Crypto.isOraclePPT_firstBitDistinguisher`,
  `Cslib.Crypto.isQueryBounded_firstBitDistinguisher`,
  `Cslib.Crypto.booleanPRFRealGame_prfFirstBitEnsemble_eq`,
  `Cslib.Crypto.booleanPRFIdealGame_eq_prfIdealGame`,
  `Cslib.Crypto.PseudorandomFunction.booleanPRF`: a word-valued `PseudorandomFunction` induces a
  `BooleanPRF` on its first output bit.
* `Cslib.Crypto.isOraclePPT_isolatedVarDistinguisher`,
  `Cslib.Crypto.isQueryBounded_isolatedVarDistinguisher`,
  `Cslib.Crypto.succProbability_isolatedVarDistinguisher_of_hasIsolatedVar`,
  `Cslib.Crypto.succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le`,
  `Cslib.Crypto.negligible_booleanPRFIdealGame_isolatedVarDistinguisher`: Lemma 7.3.
* `Cslib.Crypto.isOraclePPT_criticalPathDistinguisher`,
  `Cslib.Crypto.isQueryBounded_criticalPathDistinguisher`,
  `Cslib.Crypto.succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath`,
  `Cslib.Crypto.succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le`,
  `Cslib.Crypto.negligible_booleanPRFIdealGame_criticalPathDistinguisher`: Lemma 7.2.
* `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_advantage_ideal`,
  `Cslib.Crypto.exists_mem_support_two_mul_sub_two_le_complexity_of_lt_one`,
  `Cslib.Crypto.BooleanPRF.eventually_exists_mem_support_two_mul_sub_two_le_complexity`:
  the finite-`n` decomposition and eventual worst-case gate lower bound of
  [FanLiYang2022, Theorem 7.5].
* `Cslib.Crypto.BooleanPRF.negligible_complexity_lt_two_mul_sub_two`: the probability of sampling
  a function below this bound is negligible.
* `Cslib.Crypto.PseudorandomFunction.negligible_complexity_restriction_lt_two_mul_sub_two`,
  `Cslib.Crypto.PseudorandomFunction.negligible_complexity_lt_two_mul_sub_two`,
  `Cslib.Crypto.PseudorandomFunction.eventually_exists_key_two_mul_sub_two_le_complexity`:
  keyed corollaries for the first output bit and the full word-valued function.

## References

* [Z. Fan, J. Li, and T. Yang, *The Exact Complexity of Pseudorandom Functions and the Black-Box
  Natural Proof Barrier for Bootstrapping Results in Computational Complexity*][FanLiYang2022],
  ECCC TR21-125, Revision 1, §§4.1–4.2, 4.4 and 7.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 4.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Circuits Circuits.Boolean
open scoped BigOperators ENNReal NNReal

/-! ### Boolean-output PRF ensembles and first-bit reduction -/

/-- A deterministic word-channel oracle exposing `f : BooleanFunction n` on `n`-bit queries and
returning `[]` on malformed queries. -/
@[expose] def booleanOracle (n : ℕ) (f : BooleanFunction n) (query : List Bool) : List Bool :=
  if query.length = n then [f (BitString.ofList n query)] else []

/-- Run an `OracleDistinguisher` against a fixed `f : BooleanFunction n` at parameter `n`. -/
@[expose] noncomputable def evalBooleanOracle (adversary : OracleDistinguisher) (n : ℕ)
    (f : BooleanFunction n) : Game :=
  ProbComp.eval ((adversary n []).run fun request => pure (booleanOracle n f request.2))

/-- Real security game for a Boolean PRF ensemble `D : ∀ n, PMF (BooleanFunction n)`. -/
@[expose] noncomputable def booleanPRFRealGame (D : ∀ n, PMF (BooleanFunction n))
    (adversary : OracleDistinguisher) (n : ℕ) : Game :=
  (D n).bind (evalBooleanOracle adversary n)

/-- Ideal security game for a Boolean PRF: sample `f` uniformly from `BooleanFunction n`. -/
@[expose] noncomputable def booleanPRFIdealGame (adversary : OracleDistinguisher) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (BooleanFunction n)).bind (evalBooleanOracle adversary n)

/-- A Boolean-output PRF ensemble [FanLiYang2022, Definitions 4.4–4.5, pp. 26–27]. Every uniform
strict oracle-PPT adversary on unary parameter `n` has negligible distinguishing advantage between
a single function drawn from `D n` and a uniform Boolean function on `n` bits. The source takes
`n ≥ 1`. Here `n = 0` is immaterial to negligibility, and both function oracles return `[]` on
queries of other lengths. The distribution and its functions may be inefficient to sample and
evaluate. In particular, the uniform function ensemble satisfies this condition. -/
@[expose] def BooleanPRF (D : ∀ n, PMF (BooleanFunction n)) : Prop :=
  Game.Indistinguishable (booleanPRFRealGame D) booleanPRFIdealGame (IsOraclePPT encBool)

/-- The Boolean function ensemble obtained from a keyed word family by sampling a uniform `n`-bit
key and reading the first output bit on `n`-bit inputs. -/
@[expose] noncomputable def prfFirstBitEnsemble (family : List Bool → List Bool → List Bool)
    (n : ℕ) : PMF (BooleanFunction n) :=
  (BitString.uniformList n).map fun key => KabanetsCai.restriction (family key) n n

private def firstBitQuery (request : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), request.2)

/-- Convert an adversary expecting `1`-bit oracle replies into an adversary against an `n`-bit PRF
oracle by truncating every oracle reply to its first bit. -/
def firstBitDistinguisher (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux =>
    OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) firstBitQuery)
      (adversary n aux)

/-- Interpreting `firstBitDistinguisher adversary n aux` against any probabilistic oracle `oracle`
reduces to running `adversary n aux` with each reply truncated by `List.take 1`. -/
theorem interpret_firstBitDistinguisher (oracle : Unit × List Bool → ProbComp (List Bool))
    (adversary : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin oracle)
      (firstBitDistinguisher adversary n aux) =
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin (fun request =>
      List.take 1 <$> oracle ((), request.2))) (adversary n aux) := by
  simp only [firstBitDistinguisher, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, ProbOracleComp.interpret_sample, firstBitQuery,
    OracleComp.interpret_map, ProbOracleComp.interpret_query]
  congr 1

/-- Truncating every oracle reply to `1` bit preserves uniform strict oracle-PPT admissibility. -/
theorem isOraclePPT_firstBitDistinguisher {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (firstBitDistinguisher adversary) :=
  (hadversary.interpret_preprocess_open (operationEncoding := encFinEnum Unit)
    (handler := fun _ => firstBitQuery) (prepare := id)
    ComputableInPolyTime.id' (by realize_ppt [firstBitQuery])).isOraclePPT

/-- Truncating every oracle reply to `1` bit preserves external query budgets. -/
theorem isQueryBounded_firstBitDistinguisher {adversary : OracleDistinguisher} {n q : ℕ}
    {aux : List Bool} (hadversary : (adversary n aux).IsQueryBounded q) :
    (firstBitDistinguisher adversary n aux).IsQueryBounded q :=
  hadversary.interpret fun
    | .inl _ => ProbOracleComp.IsQueryBounded.sample _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Whenever `oracle` agrees on `List.take 1` with `booleanOracle n f`, evaluating
`firstBitDistinguisher adversary` against `oracle` matches `evalBooleanOracle adversary n f`. -/
theorem evalBooleanOracle_eq_run_firstBit (adversary : OracleDistinguisher) {n : ℕ}
    {f : BooleanFunction n} (oracle : List Bool → List Bool)
    (hagree : ∀ q, booleanOracle n f q = (oracle q).take 1) :
    evalBooleanOracle adversary n f =
      ProbComp.eval ((firstBitDistinguisher adversary n []).run
        fun request => pure (oracle request.2)) := by
  simp only [evalBooleanOracle, ProbOracleComp.run, interpret_firstBitDistinguisher, map_pure,
    hagree]

/-- For `0 < n`, the real `BooleanPRF` game on `prfFirstBitEnsemble family` agrees with the real
`PseudorandomFunction` game of `firstBitDistinguisher adversary`. -/
theorem booleanPRFRealGame_prfFirstBitEnsemble_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n : ℕ} (hn : 0 < n) :
    booleanPRFRealGame (prfFirstBitEnsemble family) adversary n =
      ProbComp.eval (prfRealGame id family (firstBitDistinguisher adversary) n) := by
  simp only [booleanPRFRealGame, prfFirstBitEnsemble, PMF.bind_map, prfRealGame, id_eq,
    ProbOracleComp.run, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey =>
    evalBooleanOracle_eq_run_firstBit adversary (prfOracle family n key) fun q => ?_
  by_cases hq : q.length = n
  · simp only [booleanOracle, hq, ↓reduceIte, KabanetsCai.restriction, Nat.sub_self,
      List.replicate_zero, List.nil_append, BitString.ofFn_ofList hq, prfOracle]
    have := hlen key q (hq.trans (BitString.length_of_mem_support_uniformList hkey).symm)
    cases hfam : family key q <;> simp_all [BitString.length_of_mem_support_uniformList hkey]
  · simp only [booleanOracle, prfOracle, hq, ↓reduceIte, List.take_nil]

/-- For `0 < n`, the ideal `BooleanPRF` game agrees with the ideal `PseudorandomFunction` game of
`firstBitDistinguisher adversary`. -/
theorem booleanPRFIdealGame_eq_prfIdealGame (adversary : OracleDistinguisher) {n : ℕ}
    (hn : 0 < n) :
    booleanPRFIdealGame adversary n =
      ProbComp.eval (prfIdealGame id id (firstBitDistinguisher adversary) n) := by
  rw [booleanPRFIdealGame, ← KabanetsCai.uniformOfFintype_map_restrictTable hn le_rfl, PMF.bind_map]
  simp only [prfIdealGame, id_eq, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine PMF.bind_congr_on_support _ _ _ fun table _ =>
    evalBooleanOracle_eq_run_firstBit adversary (randomFunctionOracle n table) fun q => ?_
  by_cases hq : q.length = n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [booleanOracle, hq, ↓reduceIte, KabanetsCai.restrictTable, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Nat.sub_self, List.replicate_zero, List.nil_append, BitString.ofList_ofFn,
      randomFunctionOracle]
    simp [List.ofFn_succ]
  · simp only [booleanOracle, randomFunctionOracle, hq, ↓reduceIte, List.take_nil]

/-- **First-bit projection of a PRF is a `BooleanPRF`**: any `PseudorandomFunction` induces a
`BooleanPRF` via its first output bit on `n`-bit inputs. -/
theorem PseudorandomFunction.booleanPRF {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunction family) : BooleanPRF (prfFirstBitEnsemble family) :=
  fun adversary hadversary =>
    negligible_of_eventually_le (hF.secure _ (isOraclePPT_firstBitDistinguisher hadversary))
      ((Filter.eventually_gt_atTop 0).mono fun n hn => by
        simp only [booleanPRFRealGame_prfFirstBitEnsemble_eq hF.length_eq adversary hn,
          booleanPRFIdealGame_eq_prfIdealGame adversary hn, le_rfl])

/-! ### Bit-splicing and deterministic distinct restrictions -/

private def insertBitAt (w : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  w.take i ++ b :: w.drop i

@[simp]
private theorem length_insertBitAt (w : List Bool) (i : ℕ) (b : Bool) :
    (insertBitAt w i b).length = w.length + 1 := by
  simp only [insertBitAt, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

private theorem insertBitAt_inj {w₁ w₂ : List Bool} {i : ℕ} {b₁ b₂ : Bool}
    (hi₁ : i ≤ w₁.length) (hi₂ : i ≤ w₂.length)
    (h : insertBitAt w₁ i b₁ = insertBitAt w₂ i b₂) :
    w₁ = w₂ ∧ b₁ = b₂ := by
  obtain ⟨htake, hcons⟩ := List.append_inj h (by simp only [List.length_take]; omega)
  injection hcons with hb hdrop
  exact ⟨by rw [← List.take_append_drop i w₁, ← List.take_append_drop i w₂, htake, hdrop], hb⟩

private theorem getD_insertBitAt {w : List Bool} {k i : ℕ} (hi : i ≤ w.length) (b : Bool) :
    (insertBitAt w i b).getD k false =
      if k = i then b else w.getD (if k < i then k else k - 1) false := by
  have hlen : (w.take i).length = i := List.length_take_of_le hi
  simp only [insertBitAt, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · simp [h1, hlen]
  · simp [List.getElem?_append_left (by omega : k < (w.take i).length), List.getElem?_take_of_lt h2]
  · obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - i - 1, by omega⟩
    simp only [List.getElem?_append_right (by omega : (w.take i).length ≤ i + 1 + d), hlen,
      show i + 1 + d - i = d + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
      show i + d = i + 1 + d - 1 by omega]

private theorem le_two_pow_sub_two {n : ℕ} (hn : 5 ≤ n) : n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.pow_succ]
    omega

private def spliceOne (n x t : ℕ) (b : Bool) : List Bool :=
  insertBitAt (BitString.lowBits (n - 1) t) x b

@[simp]
private theorem length_spliceOne {n : ℕ} (hn : 1 ≤ n) (x t : ℕ) (b : Bool) :
    (spliceOne n x t b).length = n := by
  simp only [spliceOne, length_insertBitAt, BitString.length_lowBits]
  omega

private theorem ofList_spliceOne {n : ℕ} (x : Fin n) (t : ℕ) (b : Bool) :
    BitString.ofList n (spliceOne n x.val t b) =
      Function.update (BitString.ofList n (spliceOne n x.val t false)) x b := by
  funext j
  simp only [BitString.ofList, spliceOne, Function.update_apply, Fin.ext_iff]
  rw [getD_insertBitAt (by simp; omega), getD_insertBitAt (by simp; omega)]
  split_ifs <;> rfl

private theorem ofList_spliceOne_eq {n : ℕ} (x t : Fin n) (b : Bool) :
    BitString.ofList n (spliceOne n x.val t.val b) = fun j : Fin n =>
      if j = x then b else t.val.testBit (if j < x then j.val else j.val - 1) := by
  funext j
  simp only [BitString.ofList, spliceOne, Fin.ext_iff, Fin.lt_def]
  rw [getD_insertBitAt (by simp; omega)]
  split_ifs <;> first | rfl | exact BitString.getD_lowBits (by omega)

private theorem ofList_spliceOne_injective {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    Function.Injective fun p : Fin n × Bool =>
      BitString.ofList n (spliceOne n x.val p.1.val p.2) := by
  rintro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ h
  obtain ⟨hlow, rfl⟩ := insertBitAt_inj (by simp; omega) (by simp; omega)
    (BitString.ofList_injOn n (length_spliceOne (by omega) ..) (length_spliceOne (by omega) ..) h)
  have hpow : n ≤ 2 ^ (n - 1) := by have := Nat.lt_two_pow_self (n := n - 1); omega
  exact Prod.ext (Fin.ext (BitString.lowBits_injective_of_lt
    (t₁.isLt.trans_le hpow) (t₂.isLt.trans_le hpow) hlow)) rfl

private def spliceTwo (n x y t : ℕ) (bx by_ : Bool) : List Bool :=
  insertBitAt (insertBitAt (BitString.lowBits (n - 2) t) x bx) y by_

@[simp]
private theorem length_spliceTwo {n : ℕ} (hn : 2 ≤ n) (x y t : ℕ) (bx by_ : Bool) :
    (spliceTwo n x y t bx by_).length = n := by
  simp only [spliceTwo, length_insertBitAt, BitString.length_lowBits]
  omega

private theorem ofList_spliceTwo {n : ℕ} {x y : Fin n} (hxy : x < y) (t : ℕ) (bx by_ : Bool) :
    BitString.ofList n (spliceTwo n x.val y.val t bx by_) =
      Function.update (Function.update
        (BitString.ofList n (spliceTwo n x.val y.val t false false)) x bx) y by_ := by
  have : x.val < y.val := hxy
  funext j
  simp only [BitString.ofList, spliceTwo, Function.update_apply, Fin.ext_iff]
  rw [getD_insertBitAt (by simp; omega), getD_insertBitAt (by simp; omega),
    getD_insertBitAt (by simp; omega), getD_insertBitAt (by simp; omega)]
  split_ifs <;> first | rfl | omega

private theorem ofList_spliceTwo_injective {n : ℕ} (hn : 5 ≤ n) {x y : Fin n} (hxy : x < y) :
    Function.Injective fun p : Fin n × Bool × Bool =>
      BitString.ofList n (spliceTwo n x.val y.val p.1.val p.2.1 p.2.2) := by
  have : x.val < y.val := hxy
  rintro ⟨t₁, bx₁, by₁⟩ ⟨t₂, bx₂, by₂⟩ h
  obtain ⟨hmid, rfl⟩ := insertBitAt_inj (by simp; omega) (by simp; omega)
    (BitString.ofList_injOn n (length_spliceTwo (by omega) ..) (length_spliceTwo (by omega) ..) h)
  obtain ⟨hlow, rfl⟩ := insertBitAt_inj (by simp; omega) (by simp; omega) hmid
  exact Prod.ext (Fin.ext (BitString.lowBits_injective_of_lt
    (t₁.isLt.trans_le (le_two_pow_sub_two hn)) (t₂.isLt.trans_le (le_two_pow_sub_two hn)) hlow)) rfl

private theorem ofList_spliceTwo_eq {n : ℕ} {x y : Fin n} (hxy : x < y) (t : Fin n)
    (bx by_ : Bool) :
    BitString.ofList n (spliceTwo n x.val y.val t.val bx by_) = fun j : Fin n =>
      if j = x then bx else if j = y then by_ else
        t.val.testBit (if j < x then j.val else if j < y then j.val - 1 else j.val - 2) := by
  have : x.val < y.val := hxy
  funext j
  simp only [BitString.ofList, spliceTwo, Fin.ext_iff, Fin.lt_def]
  rw [getD_insertBitAt (by simp; omega), getD_insertBitAt (by simp; omega)]
  split_ifs <;> first | rfl | omega | exact BitString.getD_lowBits (by omega)

/-! ### Uniform finite-probability helpers -/

private theorem evalBooleanOracle_queryTable {adv : OracleDistinguisher} {n : ℕ}
    {queries : List (List Bool)} {check : List Bool → Bool}
    (h : adv n [] = check <$> KabanetsCai.queryTable queries) (f : BooleanFunction n) :
    evalBooleanOracle adv n f =
      PMF.pure (check (queries.map fun word => (booleanOracle n f word).headD false)) := by
  simp only [evalBooleanOracle, ProbOracleComp.run, h, OracleComp.interpret_map,
    KabanetsCai.interpret_queryTable, map_pure, ProbComp.eval_pure]

private theorem succProbability_booleanPRFIdealGame_exists_hom_le {ι β : Type*} [Fintype ι]
    [AddGroup β] [Fintype β] {adv : OracleDistinguisher} {n : ℕ}
    (hom : ι → BooleanFunction n →+ Fin n → β) (hs : ∀ i, Function.Surjective (hom i))
    (q : ι → β → Bool) (c : ι → ℕ)
    (hc : ∀ i, (Finset.univ.filter fun b : β => q i b = true).card = c i)
    (heq : ∀ f : BooleanFunction n,
      evalBooleanOracle adv n f = PMF.pure (decide (∃ i, ∀ t : Fin n, q i (hom i f t) = true))) :
    Game.succProbability (booleanPRFIdealGame adv n) ≤
      ∑ i : ι, ((c i : ℝ≥0) / Fintype.card β) ^ n := by
  classical
  rw [Game.succProbability, booleanPRFIdealGame, PMF.bind_congr_on_support _ _ _ fun f _ => heq f,
    show ((PMF.uniformOfFintype (BooleanFunction n)).bind fun f => PMF.pure _) =
      (PMF.uniformOfFintype (BooleanFunction n)).map _ from PMF.bind_pure_comp _ _]
  refine (ENNReal.toNNReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
    (PMF.map_true_le_sum (PMF.uniformOfFintype (BooleanFunction n)) Finset.univ
      (E := fun f => decide (∃ i, ∀ t : Fin n, q i (hom i f t) = true))
      (F := fun i f => decide (∀ t : Fin n, q i (hom i f t) = true)) fun f _ hf =>
        let ⟨i, hi⟩ := of_decide_eq_true hf; ⟨i, Finset.mem_univ i, decide_eq_true hi⟩)).trans ?_
  rw [ENNReal.toNNReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  rw [show (fun f : BooleanFunction n => decide (∀ t : Fin n, q i (hom i f t) = true)) =
      (fun T : Fin n → β => decide (∀ t : Fin n, q i (T t) = true)) ∘ hom i from rfl,
    ← _root_.PMF.map_comp, PMF.uniformOfFintype_map_addHom (hom i) (hs i),
    PMF.uniformOfFintype_map_apply,
    Nat.card_congr ((Equiv.subtypeEquivRight fun _ => decide_eq_true_iff).trans
      (Equiv.subtypePiEquivPi (β := fun _ : Fin n => β) (p := fun _ b => q i b = true)))]
  simp only [ENNReal.toNNReal_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, hc i,
    Nat.cast_pow, div_pow]

private theorem listRow_range_flatMap {n w : ℕ} (f : ℕ → List Bool)
    (hf : ∀ i < n, (f i).length = w) {i : ℕ} (hi : i < n) :
    BitString.listRow w i ((List.range n).flatMap f) = f i := by
  have h := BitString.listRow_flatMap_append (width := w) f (List.range n)
    (fun k hk => hf k (List.mem_range.mp hk)) [] i (by simpa using hi)
  simpa using h

/-! ### Lemma 7.3: Distinguishing isolated variables -/

private def isoQueries (n : ℕ) : List (List Bool) :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun t =>
      [spliceOne n x t false, spliceOne n x t true]

private def rowEq2 (rx : List Bool) (t : ℕ) : Bool :=
  (BitString.listRow 2 t rx).getD 0 false == (BitString.listRow 2 t rx).getD 1 false

private def checkIsoAnswers (n : ℕ) (answers : List Bool) : Bool :=
  (List.range n).any fun x =>
    (List.range n).all fun t =>
      rowEq2 (BitString.listRow (2 * n) x answers) t

/-- **Fan–Li–Yang Lemma 7.3 distinguisher**: query `2 * n ^ 2` deterministic restrictions via
`KabanetsCai.queryTable` and accept if some coordinate `x` is insensitive on all `n`
restrictions. -/
def isolatedVarDistinguisher : OracleDistinguisher :=
  fun n _ => checkIsoAnswers n <$> KabanetsCai.queryTable (isoQueries n)

private theorem computableInPolyTime_isoQueries :
    ComputableInPolyTime (fun p : ℕ × List Bool => isoQueries p.1)
      (encProd encUnary encBits) (encList encBits) :=
  ComputableInPolyTime.flatMapWithInput (by realize_ppt)
    (ComputableInPolyTime.flatMapWithInput (by realize_ppt)
      (by realize_ppt [spliceOne, insertBitAt]))

private theorem computableInPolyTime_checkIsoAnswers :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => checkIsoAnswers p.1.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
  realize_ppt [checkIsoAnswers, rowEq2]

/-- `isolatedVarDistinguisher` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_isolatedVarDistinguisher : IsOraclePPT encBool isolatedVarDistinguisher := by
  have hq := computableInPolyTime_isoQueries
  have hc := computableInPolyTime_checkIsoAnswers
  realize_ppt [isolatedVarDistinguisher]

/-- `isolatedVarDistinguisher` makes at most `2 * n ^ 2` external oracle queries on every run. -/
theorem isQueryBounded_isolatedVarDistinguisher (n : ℕ) (aux : List Bool) :
    (isolatedVarDistinguisher n aux).IsQueryBounded (2 * n ^ 2) := by
  have hlen : (isoQueries n).length = 2 * n ^ 2 := by simp [isoQueries]; ring
  simpa only [isolatedVarDistinguisher, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff, hlen] using
    KabanetsCai.isQueryBounded_queryTable (isoQueries n)

private theorem checkIsoAnswers_map_isoQueries {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    checkIsoAnswers n ((isoQueries n).map fun word => (booleanOracle n f word).headD false) =
      decide (∃ x : Fin n, ∀ t : Fin n,
        f (BitString.ofList n (spliceOne n x.val t.val false)) =
          f (BitString.ofList n (spliceOne n x.val t.val true))) := by
  let rowT x t :=
    [f (BitString.ofList n (spliceOne n x t false)), f (BitString.ofList n (spliceOne n x t true))]
  have hrow (x t : ℕ) (hx : x < n) (ht : t < n) :
      BitString.listRow 2 t (BitString.listRow (2 * n) x
        ((isoQueries n).map fun word => (booleanOracle n f word).headD false)) = rowT x t := by
    rw [show ((isoQueries n).map fun word => (booleanOracle n f word).headD false) =
        (List.range n).flatMap fun x => (List.range n).flatMap (rowT x) by
          simp [isoQueries, booleanOracle, length_spliceOne hn, rowT, List.map_flatMap],
      listRow_range_flatMap _ (fun x' _ => by simp [List.length_flatMap, rowT, Nat.mul_comm]) hx]
    exact listRow_range_flatMap (rowT x) (fun _ _ => rfl) ht
  rw [Bool.eq_iff_iff]
  simp only [checkIsoAnswers, rowEq2, List.any_eq_true, List.mem_range, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq, Fin.exists_iff, Fin.forall_iff, exists_prop]
  exact exists_congr fun x => and_congr_right fun hx => forall₂_congr fun t ht => by
    simp only [hrow x t hx ht, rowT, List.getD_cons_zero, List.getD_cons_succ]

/-- Deterministic evaluation law for `isolatedVarDistinguisher` against `booleanOracle n f`. -/
theorem evalBooleanOracle_isolatedVarDistinguisher (n : ℕ) (f : BooleanFunction n) :
    evalBooleanOracle isolatedVarDistinguisher n f =
      PMF.pure (decide (∃ x : Fin n, ∀ t : Fin n,
        f (fun j : Fin n =>
          if j = x then false else t.val.testBit (if j < x then j.val else j.val - 1)) =
        f (fun j : Fin n =>
          if j = x then true else t.val.testBit (if j < x then j.val else j.val - 1)))) := by
  rw [evalBooleanOracle_queryTable (queries := isoQueries n) (check := checkIsoAnswers n) rfl]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isoQueries, checkIsoAnswers]
  · simp only [checkIsoAnswers_map_isoQueries hn, ofList_spliceOne_eq]

/-- **Fan–Li–Yang Lemma 7.3 (completeness)**: if `C` computes `single f` (`1 ≤ n`) and has an
isolated variable, `isolatedVarDistinguisher` accepts `f` with probability `1`. -/
theorem succProbability_isolatedVarDistinguisher_of_hasIsolatedVar {n : ℕ} (hn : 1 ≤ n)
    {C : Circuit (fullSignature 2 Bool) n 1} {f : BooleanFunction n}
    (hcomp : C.Computes fullInterpretation (single f)) (hiso : C.HasIsolatedVar) :
    Game.succProbability (evalBooleanOracle isolatedVarDistinguisher n f) = 1 := by
  obtain ⟨x, hout, hnotOut⟩ := hiso
  rw [evalBooleanOracle_queryTable (queries := isoQueries n) (check := checkIsoAnswers n) rfl,
    checkIsoAnswers_map_isoQueries hn,
    decide_eq_true (⟨x, fun t => by
      rw [ofList_spliceOne x t.val true, ← Circuit.computes_single_iff.mp hcomp,
        ← Circuit.computes_single_iff.mp hcomp,
        congrFun (C.eval_update_of_outDeg_input_eq_zero fullInterpretation hout hnotOut _ true)
          0]⟩),
    Game.succProbability_pure_true]

private def evalSingleHom (n : ℕ) (x : Fin n) : BooleanFunction n →+ (Fin n → Bool × Bool) where
  toFun f t :=
    (f (BitString.ofList n (spliceOne n x.val t.val false)),
     f (BitString.ofList n (spliceOne n x.val t.val true)))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalSingleHom_surjective {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    Function.Surjective (evalSingleHom n x) := fun φ => by
  let g : Fin n × Bool → Bool := fun p => if p.2 then (φ p.1).2 else (φ p.1).1
  have hext := (ofList_spliceOne_injective hn x).extend_apply g (fun _ => false)
  exact ⟨Function.extend _ g (fun _ => false),
    funext fun t => Prod.ext (hext (t, false)) (hext (t, true))⟩

/-- **Fan–Li–Yang Lemma 7.3 (soundness against random functions)**: for `2 ≤ n`,
`isolatedVarDistinguisher` accepts a uniformly random Boolean function with probability at most
`n * (1 / 2) ^ n`. -/
theorem succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le {n : ℕ} (hn : 2 ≤ n) :
    Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n) ≤
      (n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  refine (succProbability_booleanPRFIdealGame_exists_hom_le (evalSingleHom n)
    (evalSingleHom_surjective hn) (fun _ p => p.1 == p.2) (fun _ => 2) (fun _ => by decide)
    fun f => by
      rw [evalBooleanOracle_queryTable (queries := isoQueries n) (check := checkIsoAnswers n) rfl,
        checkIsoAnswers_map_isoQueries (by omega : 1 ≤ n)]
      simp [evalSingleHom]).trans ?_
  simp only [(by decide : Fintype.card (Bool × Bool) = 4), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The ideal-game acceptance probability of `isolatedVarDistinguisher` is negligible. -/
theorem negligible_booleanPRFIdealGame_isolatedVarDistinguisher :
    Negligible
      (fun n => Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n)) := by
  negligible eventually (Filter.eventually_ge_atTop 2).mono fun _ hn =>
    succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le hn

/-! ### Lemma 7.2: Distinguishing intersecting critical paths -/

private def isAnd4 (b00 b10 b01 b11 : Bool) : Bool :=
  b00 ^^ b10 ^^ b01 ^^ b11

private def isXor4 (b00 b10 b01 b11 : Bool) : Bool :=
  !(b00 ^^ b10 ^^ b01 ^^ b11) && (b00 != b10) && (b00 != b01)

private theorem not_isAnd4_eq_true_iff (h : Bool → Bool → Bool) :
    (!isAnd4 (h false false) (h true false) (h false true) (h true true)) = true ↔
      ¬ IsAndType h := by
  unfold isAnd4 IsAndType SemiCircuit.IsAffineOp
  cases h false false <;> cases h true false <;> cases h false true <;> cases h true true <;>
    decide

private theorem not_isXor4_eq_true_iff (h : Bool → Bool → Bool) :
    (!isXor4 (h false false) (h true false) (h false true) (h true true)) = true ↔
      ¬ IsXorType h := by
  unfold isXor4 IsXorType SemiCircuit.IsAffineOp
  cases h false false <;> cases h true false <;> cases h false true <;> cases h true true <;>
    decide

private def critQueries (n : ℕ) : List (List Bool) :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y =>
      (List.range n).flatMap fun t =>
        [spliceTwo n x y t false false, spliceTwo n x y t true false,
         spliceTwo n x y t false true, spliceTwo n x y t true true]

private abbrev QuadBool := Bool × Bool × Bool × Bool

private def rowNotAnd4 (rxy : List Bool) (t : ℕ) : Bool :=
  !isAnd4 ((BitString.listRow 4 t rxy).getD 0 false)
    ((BitString.listRow 4 t rxy).getD 1 false)
    ((BitString.listRow 4 t rxy).getD 2 false)
    ((BitString.listRow 4 t rxy).getD 3 false)

private def rowNotXor4 (rxy : List Bool) (t : ℕ) : Bool :=
  !isXor4 ((BitString.listRow 4 t rxy).getD 0 false)
    ((BitString.listRow 4 t rxy).getD 1 false)
    ((BitString.listRow 4 t rxy).getD 2 false)
    ((BitString.listRow 4 t rxy).getD 3 false)

private def checkCritAnswers (n : ℕ) (answers : List Bool) : Bool :=
  (List.range n).any fun x =>
    (List.range n).any fun y =>
      decide (x < y) &&
        (((List.range n).all fun t =>
            rowNotAnd4
              (BitString.listRow (4 * n) y (BitString.listRow (n * (4 * n)) x answers)) t) ||
         ((List.range n).all fun t =>
            rowNotXor4
              (BitString.listRow (4 * n) y (BitString.listRow (n * (4 * n)) x answers)) t))

/-- **Fan–Li–Yang Lemma 7.2 distinguisher**: query `4 * n ^ 3` deterministic restrictions via
`KabanetsCai.queryTable` and accept if some coordinate pair `x < y` either never induces an
AND-type `2`-bit subfunction or never induces an XOR-type `2`-bit subfunction. -/
def criticalPathDistinguisher : OracleDistinguisher :=
  fun n _ => checkCritAnswers n <$> KabanetsCai.queryTable (critQueries n)

private theorem computableInPolyTime_critQueries :
    ComputableInPolyTime (fun p : ℕ × List Bool => critQueries p.1)
      (encProd encUnary encBits) (encList encBits) :=
  ComputableInPolyTime.flatMapWithInput (by realize_ppt)
    (ComputableInPolyTime.flatMapWithInput (by realize_ppt)
      (ComputableInPolyTime.flatMapWithInput (by realize_ppt)
        (by realize_ppt [spliceTwo, insertBitAt])))

private theorem computableInPolyTime_checkCritAnswers :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => checkCritAnswers p.1.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
  realize_ppt [checkCritAnswers, rowNotAnd4, rowNotXor4, isAnd4, isXor4]

/-- `criticalPathDistinguisher` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_criticalPathDistinguisher : IsOraclePPT encBool criticalPathDistinguisher := by
  have hq := computableInPolyTime_critQueries
  have hc := computableInPolyTime_checkCritAnswers
  realize_ppt [criticalPathDistinguisher]

/-- `criticalPathDistinguisher` makes at most `4 * n ^ 3` external oracle queries on every run. -/
theorem isQueryBounded_criticalPathDistinguisher (n : ℕ) (aux : List Bool) :
    (criticalPathDistinguisher n aux).IsQueryBounded (4 * n ^ 3) := by
  have hlen : (critQueries n).length = 4 * n ^ 3 := by simp [critQueries]; ring
  simpa only [criticalPathDistinguisher, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff, hlen] using
    KabanetsCai.isQueryBounded_queryTable (critQueries n)

private def quadAt (n : ℕ) (x y : Fin n) (f : BooleanFunction n) (t : Fin n) : QuadBool :=
  (f (BitString.ofList n (spliceTwo n x.val y.val t.val false false)),
   f (BitString.ofList n (spliceTwo n x.val y.val t.val true false)),
   f (BitString.ofList n (spliceTwo n x.val y.val t.val false true)),
   f (BitString.ofList n (spliceTwo n x.val y.val t.val true true)))

private theorem checkCritAnswers_map_critQueries {n : ℕ} (hn : 2 ≤ n) (f : BooleanFunction n) :
    checkCritAnswers n ((critQueries n).map fun word => (booleanOracle n f word).headD false) =
      decide (∃ x y : Fin n, x < y ∧
        ((∀ t : Fin n,
            (!isAnd4 (quadAt n x y f t).1 (quadAt n x y f t).2.1
              (quadAt n x y f t).2.2.1 (quadAt n x y f t).2.2.2) = true) ∨
         (∀ t : Fin n,
            (!isXor4 (quadAt n x y f t).1 (quadAt n x y f t).2.1
              (quadAt n x y f t).2.2.1 (quadAt n x y f t).2.2.2) = true))) := by
  let rowT x y t :=
    [f (BitString.ofList n (spliceTwo n x y t false false)),
     f (BitString.ofList n (spliceTwo n x y t true false)),
     f (BitString.ofList n (spliceTwo n x y t false true)),
     f (BitString.ofList n (spliceTwo n x y t true true))]
  have hrow (x y t : ℕ) (hx : x < n) (hy : y < n) (ht : t < n) :
      BitString.listRow 4 t (BitString.listRow (4 * n) y (BitString.listRow (n * (4 * n)) x
        ((critQueries n).map fun word => (booleanOracle n f word).headD false))) = rowT x y t := by
    rw [show ((critQueries n).map fun word => (booleanOracle n f word).headD false) =
        (List.range n).flatMap fun x => (List.range n).flatMap fun y =>
          (List.range n).flatMap (rowT x y) by
            simp [critQueries, booleanOracle, length_spliceTwo hn, rowT, List.map_flatMap],
      listRow_range_flatMap _ (fun x' _ => by simp [List.length_flatMap, rowT, Nat.mul_comm]) hx,
      listRow_range_flatMap _ (fun y' _ => by simp [List.length_flatMap, rowT, Nat.mul_comm]) hy]
    exact listRow_range_flatMap (rowT x y) (fun _ _ => rfl) ht
  rw [Bool.eq_iff_iff]
  simp only [checkCritAnswers, rowNotAnd4, rowNotXor4, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Fin.exists_iff,
    Fin.forall_iff, Fin.mk_lt_mk]
  refine exists_congr fun x => exists_prop.symm.trans (exists_congr fun hx =>
    exists_congr fun y => exists_prop.symm.trans (exists_congr fun hy =>
      and_congr_right fun _ =>
        or_congr (forall₂_congr fun t ht => ?_) (forall₂_congr fun t ht => ?_))) <;>
    simp only [hrow x y t hx hy ht, rowT, quadAt, List.getD_cons_zero, List.getD_cons_succ]

/-- Deterministic evaluation law for `criticalPathDistinguisher` against `booleanOracle n f`. -/
theorem evalBooleanOracle_criticalPathDistinguisher (n : ℕ) (f : BooleanFunction n) :
    evalBooleanOracle criticalPathDistinguisher n f =
      PMF.pure (decide (∃ x y : Fin n, x < y ∧
        ((∀ t : Fin n, ¬ IsAndType (fun bx by_ => f (fun j : Fin n =>
            if j = x then bx else if j = y then by_ else
              t.val.testBit
                (if j < x then j.val else if j < y then j.val - 1 else j.val - 2)))) ∨
         (∀ t : Fin n, ¬ IsXorType (fun bx by_ => f (fun j : Fin n =>
            if j = x then bx else if j = y then by_ else
              t.val.testBit
                (if j < x then j.val else if j < y then j.val - 1 else j.val - 2))))))) := by
  rw [evalBooleanOracle_queryTable (queries := critQueries n) (check := checkCritAnswers n) rfl]
  rcases Nat.lt_or_ge n 2 with hlt | hn
  · rw [decide_eq_false (fun ⟨x, y, hxy, _⟩ => by have : x.val < y.val := hxy; omega)]
    interval_cases n <;> simp [critQueries, checkCritAnswers]
  · rw [checkCritAnswers_map_critQueries hn]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      refine exists_congr fun x => exists_congr fun y => and_congr_right fun hxy =>
        or_congr (forall_congr' fun t => ?_) (forall_congr' fun t => ?_)
      · simpa only [quadAt, ofList_spliceTwo_eq hxy] using not_isAnd4_eq_true_iff fun bx by_ =>
          f (BitString.ofList n (spliceTwo n x.val y.val t.val bx by_))
      · simpa only [quadAt, ofList_spliceTwo_eq hxy] using not_isXor4_eq_true_iff fun bx by_ =>
          f (BitString.ofList n (spliceTwo n x.val y.val t.val bx by_))))

/-- **Fan–Li–Yang Lemma 7.2 (completeness)**: if `C` is a single-output `B₂` circuit with
`NoDeadGates` (*normalized* in [FanLiYang2022]) computing `single f` (`2 ≤ n`) whose critical paths
are not pairwise disjoint, then `criticalPathDistinguisher` accepts `f` with probability `1`. -/
theorem succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath {n : ℕ} (hn : 2 ≤ n)
    {C : Circuit (fullSignature 2 Bool) n 1} {f : BooleanFunction n}
    (hcomp : C.Computes fullInterpretation (single f)) (hnoDead : C.NoDeadGates)
    (hnotDisj :
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    Game.succProbability (evalBooleanOracle criticalPathDistinguisher n f) = 1 := by
  obtain ⟨x, y, hne, hinter⟩ : ∃ x y, x ≠ y ∧
      ¬ Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset := by
    simpa [Pairwise] using hnotDisj
  wlog hxy : x < y generalizing x y
  · exact this y x hne.symm (fun hd => hinter hd.symm) ((lt_or_gt_of_ne hne).resolve_left hxy)
  have hor := not_isAndType_or_not_isXorType_of_not_disjoint_criticalPath C hnoDead hxy.ne hinter
  simp only [Circuit.computes_single_iff.mp hcomp] at hor
  let z (t : Fin n) := BitString.ofList n (spliceTwo n x.val y.val t.val false false)
  rw [evalBooleanOracle_queryTable (queries := critQueries n) (check := checkCritAnswers n) rfl,
    checkCritAnswers_map_critQueries hn,
    decide_eq_true ⟨x, y, hxy, hor.imp
      (fun h t => by
        simpa only [quadAt, z, ← ofList_spliceTwo hxy] using
          (not_isAnd4_eq_true_iff _).mpr (h (z t)))
      (fun h t => by
        simpa only [quadAt, z, ← ofList_spliceTwo hxy] using
          (not_isXor4_eq_true_iff _).mpr (h (z t)))⟩,
    Game.succProbability_pure_true]

private def evalPairHom (n : ℕ) (x y : Fin n) : BooleanFunction n →+ (Fin n → QuadBool) where
  toFun f t := quadAt n x y f t
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalPairHom_surjective {n : ℕ} (hn : 5 ≤ n) {x y : Fin n} (hxy : x < y) :
    Function.Surjective (evalPairHom n x y) := fun φ => by
  let g : Fin n × Bool × Bool → Bool := fun p => match p.2.1, p.2.2 with
    | false, false => (φ p.1).1 | true, false => (φ p.1).2.1
    | false, true => (φ p.1).2.2.1 | true, true => (φ p.1).2.2.2
  have hext := (ofList_spliceTwo_injective hn hxy).extend_apply g (fun _ => false)
  exact ⟨Function.extend _ g (fun _ => false), funext fun t => Prod.ext (hext (t, false, false))
    (Prod.ext (hext (t, true, false)) (Prod.ext (hext (t, false, true)) (hext (t, true, true))))⟩

/-- **Fan–Li–Yang Lemma 7.2 (soundness against random functions)**: for `5 ≤ n`,
`criticalPathDistinguisher` accepts a uniformly random Boolean function with probability at most
`n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`. -/
theorem succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le {n : ℕ} (hn : 5 ≤ n) :
    Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n) ≤
      (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n) := by
  let PairLt := {p : Fin n × Fin n // p.1 < p.2}
  let test (b : Bool) (q : QuadBool) :=
    if b then !isXor4 q.1 q.2.1 q.2.2.1 q.2.2.2 else !isAnd4 q.1 q.2.1 q.2.2.1 q.2.2.2
  refine (succProbability_booleanPRFIdealGame_exists_hom_le
    (fun idx : PairLt × Bool => evalPairHom n idx.1.val.1 idx.1.val.2)
    (fun idx => evalPairHom_surjective hn idx.1.property) (fun idx => test idx.2)
    (fun idx => if idx.2 then 14 else 8) (fun idx => by cases idx.2 <;> decide)
    fun f => by
      rw [evalBooleanOracle_queryTable (queries := critQueries n) (check := checkCritAnswers n) rfl,
        checkCritAnswers_map_critQueries (by omega : 2 ≤ n)]
      refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
      simp only [decide_eq_true_eq, test,
        show ∀ x y t, evalPairHom n x y f t = quadAt n x y f t from fun _ _ _ => rfl]
      exact ⟨fun ⟨x, y, hxy, h⟩ => h.elim (fun h => ⟨(⟨(x, y), hxy⟩, false), by simpa using h⟩)
        (fun h => ⟨(⟨(x, y), hxy⟩, true), by simpa using h⟩),
        fun ⟨⟨⟨⟨x, y⟩, hxy⟩, b⟩, hb⟩ => ⟨x, y, hxy, by
          cases b <;> [exact .inl (by simpa using hb); exact .inr (by simpa using hb)]⟩⟩).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    (by decide : Fintype.card QuadBool = 16), Nat.cast_ofNat,
    show (8 : ℝ≥0) / 16 = 1 / 2 by norm_num, show (14 : ℝ≥0) / 16 = 7 / 8 by norm_num,
    add_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp [sq])

/-- The ideal-game acceptance probability of `criticalPathDistinguisher` is negligible. -/
theorem negligible_booleanPRFIdealGame_criticalPathDistinguisher :
    Negligible
      (fun n => Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n)) := by
  negligible eventually (Filter.eventually_ge_atTop 5).mono fun _ hn =>
    succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le hn

/-! ### Theorem 7.5: `2n - 2` `B₂`-circuit lower bound for PRFs -/

private theorem lt_two_mul_sub_two_distinguishers_ge_one {n : ℕ} (hn : 2 ≤ n)
    {f : BooleanFunction n}
    (hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2) :
    1 ≤ Game.succProbability (evalBooleanOracle isolatedVarDistinguisher n f) +
      Game.succProbability (evalBooleanOracle criticalPathDistinguisher n f) := by
  obtain ⟨C₀, hC₀comp, hC₀size⟩ :=
    exists_computes_size_eq_complexity (I := fullInterpretation (k := 2)) (f := single f)
  obtain ⟨C, hCnoDead, hCsize, hCeval, -⟩ := C₀.exists_noDeadGates
  have hCcomp : C.Computes fullInterpretation (single f) := Circuit.computes_single_iff.mpr fun z =>
    (congrFun (hCeval fullInterpretation z) 0).trans (Circuit.computes_single_iff.mp hC₀comp z)
  by_cases hiso : C.HasIsolatedVar
  · exact (succProbability_isolatedVarDistinguisher_of_hasIsolatedVar (by omega)
      hCcomp hiso).ge.trans le_self_add
  · exact (succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath hn hCcomp
      hCnoDead fun hdisj => absurd (C.two_mul_sub_two_mul_le_size C.fanInAtMost_fullSignature
        hCnoDead hiso hdisj) (by omega)).ge.trans le_add_self

/-- Finite-`n` advantage decomposition of the `2 * n - 2` `B₂`-circuit failure probability
(`2 ≤ n`), before substituting explicit random-function bounds for `isolatedVarDistinguisher`
and `criticalPathDistinguisher`. -/
theorem prob_complexity_lt_two_mul_sub_two_le_advantage_ideal
    (D : ∀ n, PMF (BooleanFunction n)) {n : ℕ} (hn : 2 ≤ n) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher n)
          (booleanPRFIdealGame isolatedVarDistinguisher n) +
        Game.advantage (booleanPRFRealGame D criticalPathDistinguisher n)
          (booleanPRFIdealGame criticalPathDistinguisher n) +
        (Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n) +
          Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n)) := by
  refine (Game.succProbability_bind_le_add_on_support (D n)
    (g₁ := evalBooleanOracle isolatedVarDistinguisher n)
    (g₂ := evalBooleanOracle criticalPathDistinguisher n) fun f _ => by
      by_cases hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2
      · simpa only [Function.comp_apply, hlt, decide_true, Game.succProbability_pure_true] using
          lt_two_mul_sub_two_distinguishers_ge_one hn hlt
      · simp [hlt, Game.succProbability]).trans
    ((add_le_add
      (Game.succProbability_le_add_of_advantage_le
        (g₀ := booleanPRFRealGame D isolatedVarDistinguisher n)
        (g₁ := booleanPRFIdealGame isolatedVarDistinguisher n) le_rfl)
      (Game.succProbability_le_add_of_advantage_le
        (g₀ := booleanPRFRealGame D criticalPathDistinguisher n)
        (g₁ := booleanPRFIdealGame criticalPathDistinguisher n) le_rfl)).trans_eq
      (by rw [add_add_add_comm, add_comm]))

/-- Distributional strengthening of [FanLiYang2022, Theorem 7.5]. For every Boolean PRF
ensemble, the probability of sampling a function with `B₂`-circuit complexity strictly below
`2 * n - 2` is negligible in `n`. -/
theorem BooleanPRF.negligible_complexity_lt_two_mul_sub_two {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) :
    Negligible (fun n =>
      ((D n).map (fun f =>
        decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
        true).toNNReal) := by
  have h1 := hD isolatedVarDistinguisher isOraclePPT_isolatedVarDistinguisher
  have h2 := hD criticalPathDistinguisher isOraclePPT_criticalPathDistinguisher
  have h3 := negligible_booleanPRFIdealGame_isolatedVarDistinguisher
  have h4 := negligible_booleanPRFIdealGame_criticalPathDistinguisher
  negligible eventually (Filter.eventually_ge_atTop 2).mono fun _ hn =>
    prob_complexity_lt_two_mul_sub_two_le_advantage_ideal D hn

/-- If the probability that `D n` draws a function of `B₂`-complexity strictly below `2 * n - 2` is
strictly less than `1`, then `(D n).support` contains a function needing at least `2 * n - 2`
gates. -/
theorem exists_mem_support_two_mul_sub_two_le_complexity_of_lt_one
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ}
    (hlt : ((PMF.map
      (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
      (D n)) true).toNNReal < 1) :
    ∃ f ∈ (D n).support,
      2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) := by
  by_contra! hall
  simp [Probability.PMF.map_eq_pure_iff.mpr fun f hf => decide_eq_true (hall f hf)] at hlt

/-- The worst-case lower bound of [FanLiYang2022, §7.1, Theorem 7.5, p. 41]. For every
`BooleanPRF D` and all sufficiently large `n`, a function in the support of `D n` needs at least
`2 * n - 2` gates. Inputs and output wires are free. Each binary Boolean gate and each nullary
constant costs one gate. For `n ≥ 2`, a constant binary gate on two input wires realizes the same
constant at the same cost in the source’s `B₂` basis. -/
theorem BooleanPRF.eventually_exists_mem_support_two_mul_sub_two_le_complexity
    {D : ∀ n, PMF (BooleanFunction n)} (hD : BooleanPRF D) :
    ∀ᶠ n in Filter.atTop,
      ∃ f ∈ (D n).support, 2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) :=
  (hD.negligible_complexity_lt_two_mul_sub_two.eventually_le_inv_polynomial
    (p := fun _ => 2) (PolynomiallyBounded.const 2) (fun _ => by omega)).mono fun _ hn =>
    exists_mem_support_two_mul_sub_two_le_complexity_of_lt_one
      (NNReal.coe_lt_coe.mp (hn.trans_lt (by norm_num)))

/-- For a uniform key of a word-valued PRF, the probability that its first output bit is
computable with fewer than `2 * n - 2` gates is negligible. -/
theorem PseudorandomFunction.negligible_complexity_restriction_lt_two_mul_sub_two
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    Negligible (fun n =>
      ((BitString.uniformList n).map (fun key =>
        decide (complexity (fullInterpretation (k := 2))
          (single (KabanetsCai.restriction (family key) n n)) < 2 * n - 2)) true).toNNReal) := by
  simpa only [prfFirstBitEnsemble, _root_.PMF.map_comp, Function.comp_def] using
    hF.booleanPRF.negligible_complexity_lt_two_mul_sub_two

/-- Under a uniform `n`-bit PRF key, the probability that the full `n`-output function has
`B₂`-circuit complexity below `2 * n - 2` is negligible. A circuit for all outputs also computes
the first bit by selecting that output wire. -/
theorem PseudorandomFunction.negligible_complexity_lt_two_mul_sub_two
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    Negligible (fun n =>
      ((BitString.uniformList n).map (fun key =>
        decide (complexity (fullInterpretation (k := 2))
          (fun x : BitString n => BitString.ofList n (family key (List.ofFn x))) <
            2 * n - 2)) true).toNNReal) := by
  refine negligible_of_eventually_le hF.negligible_complexity_restriction_lt_two_mul_sub_two
    ((Filter.eventually_gt_atTop 0).mono fun n hn => ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
      (PMF.map_true_mono _ fun key _ hlt => decide_eq_true ?_))
  have hcomp := complexity_comp_le (I := fullInterpretation (k := 2))
    (fun x : BitString n => BitString.ofList n (family key (List.ofFn x)))
    (· ∘ fun _ : Fin 1 => ⟨0, hn⟩)
  rw [complexity_wiring, Nat.add_zero] at hcomp
  exact (show ((· ∘ fun _ : Fin 1 => ⟨0, hn⟩) ∘
      fun x : BitString n => BitString.ofList n (family key (List.ofFn x))) =
      single (KabanetsCai.restriction (family key) n n) from funext fun x => funext fun j => by
      rw [Subsingleton.elim j 0]
      cases h : family key (List.ofFn x) <;> simp [BitString.ofList, KabanetsCai.restriction, h]) ▸
    hcomp.trans_lt (of_decide_eq_true hlt)

/-- For every `PseudorandomFunction family` and all sufficiently large `n`, there exists an `n`-bit
key whose first-output-bit function has `B₂`-circuit complexity at least `2 * n - 2`. -/
theorem PseudorandomFunction.eventually_exists_key_two_mul_sub_two_le_complexity
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    ∀ᶠ n in Filter.atTop,
      ∃ key : BitString n,
        2 * n - 2 ≤ complexity (fullInterpretation (k := 2))
          (single (KabanetsCai.restriction (family (List.ofFn key)) n n)) := by
  filter_upwards [hF.booleanPRF.eventually_exists_mem_support_two_mul_sub_two_le_complexity]
    with n ⟨_, hf, hle⟩
  obtain ⟨keyList, hkey, rfl⟩ : ∃ keyList ∈ (BitString.uniformList n).support, _ = _ :=
    PMF.support_map .. ▸ hf
  exact ⟨BitString.ofList n keyList,
    (BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hkey)).symm ▸ hle⟩

end Cslib.Crypto
