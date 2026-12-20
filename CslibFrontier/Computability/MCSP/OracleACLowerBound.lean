/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Counting
public import CslibFrontier.Computability.Circuit.Boolean.Oracle.ModGates
public import CslibFrontier.Computability.Circuit.MapOp
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.FullCounting
import CslibFrontier.Computability.DecisionTree.IndependentRestriction
import CslibFrontier.Computability.DecisionTree.SwitchingIndependence
import CslibFrontier.Computability.MCSP.PolynomialRestriction
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.TwoStage
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.NNRat.BigOperators

/-!
# `GapMCSP` against constant-depth circuits with oracle gates

**Theorem 52** of Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: there is a constant `c` such that circuits of
constant depth over the unbounded fan-in basis with oracle gates, whose oracle gates on level `i`
have at most `O i` arguments with `∏ O i ≤ N / (log N) ^ ω(1)`, need more than `N ^ log N / 8`
gates to solve `GapMCSP[n ^ c, n ^ (2 c)]` on truth tables of length `N = 2 ^ n`
(`Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`). Every oracle gate computes an
arbitrary function of its arguments, two gates of one circuit possibly different ones
(`modGatewiseOracleSignature`), as Section 5.2.1 of the source extends circuits with arbitrary
oracles. The circuits whose oracle gates all answer one language, as in Definition 11 of the source,
are the special case `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle`. The
modular gates of both bases are read as `MOD_1` gates, which are constantly false, so circuits
without modular gates are covered.

The source counts the size of the truth table's own circuits in gates of fan-in two (Section 2.1).
The theorems ask of a circuit only what both that measure and the De Morgan one demand: it accepts
the truth tables of the functions with De Morgan circuits of at most `n ^ c` gates
(`Cslib.GapMCSP.yesSet`) and rejects those of the functions with no circuit of at most
`n ^ (2 * c)` gates over all gates of fan-in two (`Cslib.Circuits.fullInterpretation` at arity
two). A De Morgan circuit is turned into a circuit over that basis gate for gate, so a circuit that
solves `GapMCSP[n ^ c, n ^ (2 c)]` with both sizes counted in either way meets both demands.

The proof applies, level by level, rounds of the polynomial restrictions
(`MCSP.polynomialRestrictions`) of polylogarithmic independence, each leaving a variable free with
probability about `n ^ (-5)`; level `i` gets enough rounds to free a variable with probability at
most `1 / (O i · n ^ 4)`. After the rounds of the first `i` levels, every gate on level at most
`i` has decision tree complexity below `n ^ 2`: an oracle gate by the shrinking lemma for
functions of shallow trees (`DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`,
Lemma 56 of the source), and a conjunction or disjunction by the switching lemma under words of
bounded independence (`Logic.PL.DNF.dens_filter_exists_le_pathLength_comp_hash_le`). A circuit of
fewer than `2 ^ (n ^ 2) / 8` gates is then shallow under some restriction leaving at least
`n ^ (4 c)` variables free. Setting the free variables to zero gives the truth table of a function
with a circuit of size `n ^ c`, so the shallow tree accepts every table that agrees with it on the
variables the tree reads: too many to all have circuits of `n ^ (2 c)` gates of fan-in two.

This differs from the source in the switching step for conjunctions and disjunctions. The source
uses the pseudorandom switching lemma of Trevisan and Xue combined with the fooling theorem for
formulas in conjunctive normal form (Lemmas 54 and 55); here Braverman's theorem on the event
that the canonical decision tree is deep takes its place. It needs more independence, which only
makes the constant `c` larger: here `c = 1720`, independent of the depth, the oracle bounds, the
level cost and the circuit.

## Main results

* `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`: Theorem 52.
* `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle`: Theorem 52 for
  circuits whose oracle gates answer one language.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
-/

public section

namespace Cslib.GapMCSP

open Cslib.BitString Cslib.BitString.PartialAssignment Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.DecisionTree Cslib.Logic.PL Cslib.MCSP Cslib.Probability Filter Finset
open scoped BigOperators

variable {n K : ℕ}

/-! ### Rounds of polynomial restrictions -/

/-- The restriction after a list of rounds, read as a decoding of the hash words of all rounds. -/
private theorem polynomialRestrictions_ofFn_eq (b : Fin n) {τ : ℕ}
    (cs : Fin τ → Fin K → BinaryField n) :
    polynomialRestrictions b (List.ofFn cs) = fun i =>
      (List.ofFn fun r => polynomialHashWord b.pos.ne' (cs r) ((equivFin n).symm i)).findSome?
        (decodeRestrictionWord b) := funext fun i => by
  rw [polynomialRestrictions_apply,
    List.ofFn_comp' cs fun c => polynomialHashWord b.pos.ne' c ((equivFin n).symm i),
    List.findSome?_map]
  rfl

/-! ### One gate -/

/-- The size bound of the switching step fits below `2 ^ (n ^ 6)`. -/
private theorem switching_size_lt (hn : 4 ≤ n) :
    (2 * 2 ^ n + 1) ^ (n ^ 2 * n ^ 2) *
          ((n ^ 2 + 1) * ((2 * 2 ^ n + 1) ^ n ^ 2 + 1) ^ 2 * (n ^ 2 + 1) * (2 ^ n + 3)) +
        2 * (2 ^ n * n) + 1 < 2 ^ n ^ 6 := by
  have h1 : n ^ 2 + 1 ≤ 2 ^ (2 * n) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) 2
    rw [← pow_mul, mul_comm] at this
    nlinarith
  have hB : 2 * 2 ^ n + 1 ≤ 2 ^ (n + 2) := by nat_log
  have h2 : (2 * 2 ^ n + 1) ^ (n ^ 2 * n ^ 2) *
        ((n ^ 2 + 1) * ((2 * 2 ^ n + 1) ^ n ^ 2 + 1) ^ 2 * (n ^ 2 + 1) * (2 ^ n + 3)) ≤
      2 ^ (n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 4) := by
    have : (n + 2) * (n ^ 2 * n ^ 2) +
        (2 * n + ((n + 2) * n ^ 2 + 1) * 2 + 2 * n + (n + 1)) =
        n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 3 := by ring
    nat_log
  have hp {k m : ℕ} (h : k + 1 = m) : 4 * n ^ k ≤ n ^ m :=
    h ▸ (Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' n k).symm
  have hE6 : n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 6 < n ^ 6 := by
    linarith [hp (m := 6) rfl, hp (m := 5) rfl, hp (m := 4) rfl, hp (m := 3) rfl, hp (m := 2) rfl,
      show n ^ 1 = n from pow_one n, show 16 ≤ n ^ 2 by nlinarith]
  nat_log

/-- The number of coefficients of a round suffices for the independence that Lemma 56 needs. -/
private theorem sq_mul_sq_le (hn : n ≠ 0) (hK : (64 * n ^ 6) ^ 286 ≤ K) : n ^ 2 * n ^ 2 ≤ K := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have h1 : 1 ≤ 64 * n ^ 6 := Nat.mul_pos (by decide) (pow_pos hn1 6)
  calc n ^ 2 * n ^ 2 = 1 * n ^ 4 := by ring
    _ ≤ 64 * n ^ 6 := by gcongr <;> omega
    _ ≤ (64 * n ^ 6) ^ 286 := le_self_pow₀ h1 (by decide)
    _ ≤ K := hK

/-- **The switching step for a disjunctive normal form** of width below `n ^ 2`: under one round,
its canonical decision tree has a path of length at least `n ^ 2` with probability at most
`3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_exists_le_pathLength_round_le (hn : 4 ≤ n) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) (F : DNF (Fin (2 ^ n)))
    (hF : ∀ t ∈ F, t.length < n ^ 2 ∧ (t.map Prod.fst).Nodup)
    (hlen : F.length ≤ (2 * 2 ^ n + 1) ^ n ^ 2) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {c : Fin K → BinaryField n |
        ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction c b) x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  have hdens :
      (dens {w : BitString n | decodeRestrictionWord b w = none} : ℝ) = (2 ^ (b : ℕ))⁻¹ := by
    simpa [Fintype.expect_boole] using
      congrArg ((↑) : ℚ≥0 → ℝ) (expect_decodeRestrictionWord_none b)
  have hcard : #{w : BitString n | decodeRestrictionWord b w = some false} =
      #{w : BitString n | decodeRestrictionWord b w = some true} := by
    have h := expect_decodeRestrictionWord_some_eq b true
    simp only [Fintype.expect_boole, NNRat.cast_id, dens_eq_card_div_card] at h
    exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h.symm
  have hq : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
  have huniform := DNF.dens_filter_exists_le_pathLength_comp_le (decodeRestrictionWord b) hcard
    F (k := n ^ 2) (s := n ^ 2) (fun t ht => (hF t ht).1.le) (fun t ht => (hF t ht).2)
    (by
      rw [hdens, mul_inv_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (by
        nlinarith [show n ^ 5 = n ^ 3 * n ^ 2 by ring,
          Nat.mul_le_mul_right (n ^ 2) (Nat.pow_le_pow_left hn 3)] :
        2 * (16 * n ^ 2 + 1) ≤ n ^ 5).trans hb)
    (by
      rw [hdens, Fintype.card_fin, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast hb')
  refine (DNF.dens_filter_exists_le_pathLength_comp_hash_le
    (isKWiseIndependentHash_polynomialRestriction_words (d := K) b.pos.ne')
    (decodeRestrictionWord b) F (k := n ^ 2) (s := n ^ 2) (q := n ^ 6)
    (fun t ht => (hF t ht).1.le) (fun t ht => (hF t ht).2) hq hK <| by
      rw [Fintype.card_fin]
      exact (by gcongr : _ ≤ _).trans_lt (switching_size_lt hn)).trans
    ((add_le_add huniform <| (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 6)))).trans_eq
        (one_div _).symm).trans_eq (by ring))

/-- **The switching step for a conjunction or disjunction of shallow functions**: the first round
already leaves the gate shallow, except with probability `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_unbounded_le (hn : 4 ≤ n) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) {op : Unbounded.Op}
    (hop : op ≠ .not) (g : Fin op.arity → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2) (τ : ℕ) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions b (List.ofFn cs))
          fun x => Unbounded.interpretation op fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  classical
  obtain ⟨D, flag, hD, heval⟩ := Unbounded.exists_dnf_of_shallow (ρ := PartialAssignment.empty)
    (s := n ^ 2) hop (args := g) fun j => by simpa [Shallow] using hg j
  simp only [fill_empty] at heval
  set F : DNF (Fin (2 ^ n)) := List.dedup D
  have hF t (ht : t ∈ F) : t.length < n ^ 2 ∧ (t.map Prod.fst).Nodup := hD t (List.mem_dedup.1 ht)
  have hlen : F.length ≤ (2 * 2 ^ n + 1) ^ n ^ 2 := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup D)]
    refine (card_le_card_of_injOn (t := univ) (fun t (i : Fin (n ^ 2)) => t[(i : ℕ)]?)
      (fun _ _ => mem_univ _) fun t ht u hu htu => List.ext_getElem? fun i =>
        if hi : i < n ^ 2 then congrFun htu ⟨i, hi⟩ else by
          rw [List.getElem?_eq_none ((hF t (List.mem_toFinset.1 ht)).1.le.trans (not_lt.1 hi)),
            List.getElem?_eq_none ((hF u (List.mem_toFinset.1 hu)).1.le.trans
              (not_lt.1 hi))]).trans_eq (by simp [Literal, mul_comm])
  calc _ ≤ (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
          ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction (cs 0) b) x} : ℝ) := by
        refine NNRat.cast_le.2 (dens_le_dens (monotone_filter_right _ fun cs _ hcs => ?_))
        by_contra! h
        refine hcs (Shallow.mono (ρ := polynomialRestriction (cs 0) b) ?_ ?_)
        · have hshallow := DNF.complexity_lt_of_forall_pathLength_lt h
          have heq : (fun x => DNF.eval ((polynomialRestriction (cs 0) b).fill x) F) =
              (· != flag) ∘ fun x => Unbounded.interpretation op fun j =>
                g j ((polynomialRestriction (cs 0) b).fill x) := funext fun x => by
            rw [Function.comp_apply, ← heval, Bool.eq_iff_iff]
            simp only [F, DNF.eval_eq_true_iff, List.mem_dedup]
          rwa [heq, complexity_comp_of_injective (by cases flag <;> decide)] at hshallow
        · rw [List.ofFn_succ, ← polynomialRestrictions_singleton]
          exact extends_polynomialRestrictions_append b [cs 0] _
    _ = dens {c : Fin K → BinaryField n |
          ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction c b) x} := by
        simp only [← Fintype.expect_boole, Fin.expect_univ_cons, Fin.cons_zero,
          Fintype.expect_const]
    _ ≤ _ := dens_filter_exists_le_pathLength_round_le hn b hb hb' F hF hlen hK

/-- **Oracle gates of shallow functions**, by Lemma 56: rounds that leave a variable free with
probability at most `1 / (q n ^ 4)` leave an oracle gate of `q` arguments shallow, except with
probability `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_query_le (hn : 4 ≤ n) (b : Fin n)
    {q τ : ℕ} (f : (Fin q → Bool) → Bool) (g : Fin q → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2)
    (hq : q * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * τ)) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin τ → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions b (List.ofFn cs))
          fun x => f fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  classical
  have hs : 16 ≤ n ^ 2 := by nlinarith
  have hsucc : n ^ 2 - 1 + 1 = n ^ 2 := by omega
  have hK4 : n ^ 2 * n ^ 2 ≤ K := sq_mul_sq_le b.pos.ne' hK
  choose t ht hd using fun j => DecisionTree.complexity_le_iff.1 (hg j).le
  set μ := (PMF.uniformOfFintype (Fin τ → Fin K → BinaryField n)).map
    fun cs => polynomialRestrictions b (List.ofFn cs) with hμdef
  have hμ : PMF.IsKWiseIndependentCoords (n ^ 2 * (n ^ 2 - 1 + 1)) μ := by
    rw [hμdef, funext (polynomialRestrictions_ofFn_eq b), hsucc]
    exact (((isKWiseIndependentHash_polynomialRestriction_words (d := K) b.pos.ne').pi
      (J := Fin τ)).isKWiseIndependentCoords_map
      fun _ w => (List.ofFn w).findSome? (decodeRestrictionWord b)).mono hK4
  have hfree (i : Fin (2 ^ n)) :
      (μ.toOuterMeasure {ρ | ρ i = none}).toReal = ((2 ^ (b : ℕ))⁻¹) ^ τ := by
    rw [hμdef, _root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
      ← nnratCast_dens]
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, NNRat.cast_pow, NNRat.cast_inv,
      NNRat.cast_ofNat] using congrArg ((↑) : ℚ≥0 → ℝ)
      (dens_filter_polynomialRestrictions_eq_none (d := K) (by nlinarith) b τ i)
  have h56 := toReal_toOuterMeasure_lt_complexity_comp_fill_le (k := n ^ 2) (s := n ^ 2 - 1)
    (by positivity) hμ t hd f fun i => by
      rw [hfree, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), mul_one]
      exact_mod_cast hq
  rw [hμdef, _root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
    ← nnratCast_dens, ← Nat.cast_add_one, hsucc] at h56
  have hbase : 2 * Real.exp 1 ^ 2 / ((n ^ 2 : ℕ) * (n ^ 2 : ℕ)) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).2 (by cast_nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
  refine le_trans (le_of_eq ?_) (h56.trans <|
    ((pow_le_pow_left₀ (by positivity) hbase _).trans_eq (by rw [div_pow, one_pow])).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  congr 2
  ext cs
  have heq x : (fun j => (t j).eval ((polynomialRestrictions b (List.ofFn cs)).fill x)) =
      fun j => g j ((polynomialRestrictions b (List.ofFn cs)).fill x) :=
    funext fun j => ht j _
  simp only [mem_filter, mem_univ, true_and]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Shallow, heq]
  omega

/-- **One gate**: let the arguments of an operation other than negation have decision tree
complexity below `n ^ 2`, and let an oracle gate have at most `Q` arguments. Then rounds leaving a
variable free with probability at most `1 / (Q n ^ 4)` leave the gate deep with probability at
most `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_gate_le (hn : 4 ≤ n) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) {Q τ : ℕ}
    (hQ : Q * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * (τ + 1))) (op : ModGatewiseOracleOp)
    (hop : op ≠ .base (.ac .not)) (hq : ∀ q f, op = .query q f → q ≤ Q)
    (g : Fin op.arity → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions b (List.ofFn cs))
          fun x => modGatewiseOracleInterpretation 1 op fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  cases op with
  | base op =>
    cases op with
    | ac o =>
      exact dens_filter_not_shallow_unbounded_le hn b hb hb' (fun h => hop (h ▸ rfl)) g hg τ hK
    | gate m =>
      rw [filter_false_of_mem fun cs _ => not_not.2 ?_, dens_empty, NNRat.cast_zero]
      · positivity
      refine (DecisionTree.complexity_le_iff.2 ⟨.leaf false, fun x => ?_, le_rfl⟩).trans_lt
        (show 0 < n ^ 2 by positivity)
      simp [modGatewiseOracleInterpretation, Unbounded.extInterpretation, modGate, Nat.mod_one]
  | query q f =>
    exact dens_filter_not_shallow_query_le hn b f g hg
      ((Nat.mul_le_mul_right _ (hq q f rfl)).trans hQ) hK

/-! ### Circuits -/

section Program

variable {N g s : ℕ} {P : Program modGatewiseOracleSignature N g}
  {cost : ModGatewiseOracleOp → ℕ} {ρ : PartialAssignment (Fin N)}

/-- If every gate up to level `j` is shallow, so is every wire up to level `j`. -/
private theorem shallow_wire (hs : 2 ≤ s) {j : ℕ}
    (h : ∀ k, P.depthsWith cost k ≤ j →
      Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k)
    (w : Wire N g) (hw : P.wireDepthsWith cost w ≤ j) :
    Shallow s ρ fun x => P.trace (modGatewiseOracleInterpretation 1) x w := by
  cases w with
  | input i => exact shallow_proj hs ρ i
  | gate k => exact h k (by simpa using hw)

/-- **Negations and constants need no restriction**: if every gate up to level `j` that has an
argument and is not a negation is shallow, so is every gate up to level `j`. -/
private theorem shallow_of_level_le (hs : 2 ≤ s) {j : ℕ}
    (h : ∀ k, P.depthsWith cost k ≤ j → (P.lines k).op ≠ .base (.ac .not) →
      (P.lines k).op.arity ≠ 0 →
        Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k)
    (k : Fin g) (hk : P.depthsWith cost k ≤ j) :
    Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k := by
  have hnot (op) (f : Fin op.arity → BitString N → Bool) (hop : op = .base (.ac .not))
      (hf : ∀ a, Shallow s ρ (f a)) :
      Shallow s ρ fun x => modGatewiseOracleInterpretation 1 op fun a => f a x := by
    subst hop
    exact (hf 0).not
  have H (w : Wire N g) : P.wireDepthsWith cost w ≤ j →
      Shallow s ρ fun x => P.trace (modGatewiseOracleInterpretation 1) x w := by
    induction w using P.wire_induction with
    | input i => exact fun _ => shallow_proj hs ρ i
    | gate k ih =>
      intro hk
      rw [Program.wireDepthsWith_gateWire] at hk
      by_cases h1 : (P.lines k).op = .base (.ac .not)
      · rw [show (fun x => P.trace _ x (.gate k)) = _ from funext fun x => P.trace_gate _ x k]
        exact hnot _ (fun a x => P.trace _ x ((P.lines k).wires a)) h1 fun a =>
          ih a (le_trans (le_self_add.trans (P.wireDepthsWith_lines_add_le cost k a)) hk)
      by_cases h0 : (P.lines k).op.arity = 0
      · rw [show (fun x => P.trace _ x (.gate k)) = _ from funext fun x => P.trace_gate _ x k]
        refine (DecisionTree.complexity_le_iff.2
          ⟨.leaf (modGatewiseOracleInterpretation 1 (P.lines k).op fun a => (Fin.cast h0 a).elim0),
          fun x => ?_, le_rfl⟩).trans_lt (show 0 < s by omega)
        exact congrArg _ (funext fun a => (Fin.cast h0 a).elim0)
      exact h k hk h1 h0
  exact H (.gate k) (by rwa [Program.wireDepthsWith_gateWire])

end Program

section Circuit

variable {g : ℕ} {P : Program modGatewiseOracleSignature (2 ^ n) g}
  {cost : ModGatewiseOracleOp → ℕ} {O : ℕ → ℕ}

/-- Under `ρ`, every gate of `P` on a level at most `j` has decision tree complexity below
`n ^ 2`. -/
private def ShallowUpTo (cost : ModGatewiseOracleOp → ℕ)
    (P : Program modGatewiseOracleSignature (2 ^ n) g) (j : ℕ)
    (ρ : PartialAssignment (Fin (2 ^ n))) : Prop :=
  ∀ k, P.depthsWith cost k ≤ j →
    Shallow (n ^ 2) ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k

private noncomputable instance (j : ℕ) (ρ : PartialAssignment (Fin (2 ^ n))) :
    Decidable (ShallowUpTo cost P j ρ) :=
  Classical.propDecidable _

/-- **The rounds of one level**: if the gates up to level `j` are shallow after the rounds `as`,
then after further rounds that leave a variable free with probability at most
`1 / (O (j + 1) n ^ 4)`, a gate up to level `j + 1` is deep with probability at most
`3 / 2 ^ (n ^ 2)` times the number of gates on level `j + 1`. -/
private theorem dens_filter_not_shallowUpTo_succ_le (hn : 4 ≤ n) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k)) {j τ : ℕ}
    (hτ : O (j + 1) * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * (τ + 1)))
    (hK : (64 * n ^ 6) ^ 286 ≤ K) (as : List (Fin K → BinaryField n))
    (hgood : ShallowUpTo cost P j (polynomialRestrictions b as)) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬ShallowUpTo cost P (j + 1) (polynomialRestrictions b (as ++ List.ofFn cs))} : ℝ) ≤
      #{k | P.depthsWith cost k = j + 1} * (3 / 2 ^ n ^ 2) := by
  classical
  have hs : 2 ≤ n ^ 2 := by nlinarith
  set ρ := polynomialRestrictions b as
  let I : Finset (Fin g) := {k | P.depthsWith cost k = j + 1 ∧ (P.lines k).op ≠ .base (.ac .not)}
  let bad (k : Fin g) : Finset (Fin (τ + 1) → Fin K → BinaryField n) :=
    {cs | ¬Shallow (n ^ 2) (polynomialRestrictions b (List.ofFn cs)) fun x =>
      modGatewiseOracleInterpretation 1 (P.lines k).op fun a =>
        P.trace (modGatewiseOracleInterpretation 1) (ρ.fill x) ((P.lines k).wires a)}
  have hbad k (hk : P.depthsWith cost k = j + 1) (hop : (P.lines k).op ≠ .base (.ac .not)) :
      (dens (bad k) : ℝ) ≤ 3 / 2 ^ n ^ 2 :=
    dens_filter_not_shallow_gate_le hn b hb hb' hτ _ hop (fun q f h => hk ▸ hO k q f h)
      (fun a x => P.trace _ (ρ.fill x) ((P.lines k).wires a)) (fun a =>
        shallow_wire hs hgood ((P.lines k).wires a)
          (Nat.lt_succ_iff.1 ((P.wireDepthsWith_lines_lt cost k (hcost _ hop a.pos.ne') a).trans_eq
            hk))) hK
  have hsub : ({cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬ShallowUpTo cost P (j + 1)
          (polynomialRestrictions b (as ++ List.ofFn cs))} : Finset _) ⊆
      I.biUnion bad := fun cs hcs => by_contra fun h =>
    (mem_filter.1 hcs).2 (shallow_of_level_le hs fun k hk hop _ => by
      rcases hk.lt_or_eq with hlt | heq
      · exact (hgood k (by omega)).mono (extends_polynomialRestrictions_append b as _)
      have hk' : Shallow (n ^ 2) (polynomialRestrictions b (List.ofFn cs)) _ :=
        by_contra fun hc => h (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, heq, hop⟩,
          mem_filter.2 ⟨mem_univ _, hc⟩⟩)
      rwa [Shallow, show (fun x => P.eval (modGatewiseOracleInterpretation 1)
          ((polynomialRestrictions b (as ++ List.ofFn cs)).fill x) k) = _ from
        funext fun x => (congrArg (P.eval _ · k)
          (fill_polynomialRestrictions_append b as _ x)).trans (P.trace_gate _ _ k)])
  exact ((NNRat.cast_le.2 ((dens_le_dens hsub).trans dens_biUnion_le)).trans_eq
    (NNRat.cast_sum ..)).trans <| ((sum_le_card_nsmul I _ _ fun k hk =>
      hbad k (mem_filter.1 hk).2.1 (mem_filter.1 hk).2.2).trans_eq (nsmul_eq_mul ..)).trans <|
    mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ h => h.1))) (by positivity)

/-- The number of rounds for a level whose oracle gates have at most `Q` arguments: enough to
leave a variable free with probability at most `1 / (Q n ^ 4)`, and not many more. -/
private theorem exists_level_rounds {b Q : ℕ} (hb0 : b ≠ 0) (hb : (n ^ 2) ^ 2 ≤ 2 ^ b)
    (hQ : 1 ≤ Q) :
    ∃ τ, Q * (n ^ 2) ^ 2 ≤ 2 ^ (b * (τ + 1)) ∧ 2 ^ (b * (τ + 1)) ≤ Q * 2 ^ (2 * b) := by
  have h2b : 1 < 2 ^ b := Nat.one_lt_pow hb0 one_lt_two
  refine ⟨Nat.clog (2 ^ b) Q, ?_, ?_⟩
  · rw [pow_mul, pow_succ]
    exact Nat.mul_le_mul (Nat.le_pow_clog h2b _) hb
  · rw [pow_mul, pow_succ, two_mul, pow_add, ← mul_assoc, mul_comm Q]
    refine Nat.mul_le_mul_right _ ?_
    rcases hQ.eq_or_lt with rfl | h
    · simpa using h2b.le
    · rw [← Nat.succ_pred_eq_of_ne_zero (Nat.clog_pos h2b h).ne', pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (2 ^ b) h).le

/-- Two blocks of independent rounds: if the rounds of the first block are not good with density at
most `δ`, and after every good first block all rounds are bad with density at most `p`, then all
rounds are bad with density at most `δ + p`. -/
private theorem dens_filter_ofFn_add_le {C : Type*} [Fintype C] [Nonempty C]
    (good bad : List C → Prop) [DecidablePred good] [DecidablePred bad] {T m : ℕ} {δ p : ℝ}
    (hp : 0 ≤ p) (h₁ : (dens {as : Fin T → C | ¬good (List.ofFn as)} : ℝ) ≤ δ)
    (h₂ : ∀ as, good as → (dens {cs : Fin m → C | bad (as ++ List.ofFn cs)} : ℝ) ≤ p) :
    (dens {cs : Fin (T + m) → C | bad (List.ofFn cs)} : ℝ) ≤ δ + p := by
  rw [← Fintype.dens_filter_comp_equiv (Fin.appendEquiv T m),
    filter_congr (q := fun q => bad (List.ofFn q.1 ++ List.ofFn q.2))
      fun q _ => by rw [show List.ofFn (Fin.appendEquiv T m q) =
        List.ofFn q.1 ++ List.ofFn q.2 from List.ofFn_fin_append q.1 q.2]]
  exact dens_prod_le_add_of_good (fun as => good (List.ofFn as)) _ h₁ hp fun as => h₂ _

/-- **The rounds of the first `j` levels**: there is a number `T` of rounds, leaving a variable
free with probability at least `1 / (∏_{i ≤ j} O i · 4 ^ (b j))`, after which a gate up to level
`j` is deep with probability at most `3 / 2 ^ (n ^ 2)` times the number of those gates. -/
private theorem exists_rounds_dens_filter_not_shallowUpTo_le (hn : 4 ≤ n)
    (b : Fin n) (hb0 : (b : ℕ) ≠ 0) (hb : n ^ 5 ≤ 2 ^ (b : ℕ))
    (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k)) (d : ℕ)
    (hpos : ∀ i ∈ Icc 1 d, 1 ≤ O i) (hK : (64 * n ^ 6) ^ 286 ≤ K) (j : ℕ) (hj : j ≤ d) :
    ∃ T : ℕ, 2 ^ ((b : ℕ) * T) ≤ (∏ i ∈ Icc 1 j, O i) * (2 ^ (2 * (b : ℕ))) ^ j ∧
      (dens {cs : Fin T → Fin K → BinaryField n |
        ¬ShallowUpTo cost P j (polynomialRestrictions b (List.ofFn cs))} : ℝ) ≤
        #{k | P.depthsWith cost k ≤ j} * (3 / 2 ^ n ^ 2) := by
  have hs : 2 ≤ n ^ 2 := by nlinarith
  have hb5 : (n ^ 2) ^ 2 ≤ 2 ^ (b : ℕ) :=
    ((pow_mul n 2 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))).trans hb
  induction j with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [filter_false_of_mem fun cs _ => not_not.2 ?_, dens_empty, NNRat.cast_zero]
    · positivity
    exact shallow_of_level_le hs fun k hk hop h0 =>
      absurd ((hcost _ hop h0).trans (P.cost_le_depthsWith cost k)) (by omega)
  | succ j ih =>
    obtain ⟨T, hT, hdens⟩ := ih (by omega)
    obtain ⟨τ, hτ, hτ'⟩ := exists_level_rounds hb0 hb5 (hpos (j + 1) (mem_Icc.2 ⟨by omega, hj⟩))
    refine ⟨T + (τ + 1), ?_, ?_⟩
    · rw [Nat.mul_add, pow_add, prod_Icc_succ_top (by omega), pow_succ]
      exact (Nat.mul_le_mul hT hτ').trans_eq (by ring)
    rw [card_filter_eq_add univ (p := fun k => P.depthsWith cost k ≤ j)
        (q := fun k => P.depthsWith cost k = j + 1) (fun _ _ => by omega) (fun _ _ _ => by omega),
      Nat.cast_add, add_mul]
    exact dens_filter_ofFn_add_le
      (fun as => ShallowUpTo cost P j (polynomialRestrictions b as))
      (fun as => ¬ShallowUpTo cost P (j + 1) (polynomialRestrictions b as))
      (by positivity) hdens fun as has =>
        dens_filter_not_shallowUpTo_succ_le hn b hb hb' hcost hO hτ hK as has

end Circuit

/-! ### Counting -/

/-- Rounds of pairwise independent words leave at least half of the expected number of variables
free with probability at least one half, if that number is at least eight. -/
private theorem dens_filter_card_free_lt_le (b : Fin n) (hK : 2 ≤ K) {τ : ℕ}
    (hμ : 8 ≤ (2 : ℝ) ^ n * ((2 ^ (b : ℕ))⁻¹) ^ τ) :
    (dens {cs : Fin τ → Fin K → BinaryField n |
        (#(polynomialRestrictions b (List.ofFn cs)).free : ℝ) <
          2 ^ n * ((2 ^ (b : ℕ))⁻¹) ^ τ / 2} : ℝ) ≤ 1 / 2 := by
  set p : ℝ := ((2 ^ (b : ℕ))⁻¹) ^ τ
  have hh := ((isKWiseIndependentHash_polynomialRestriction_words (d := K) b.pos.ne').pi
    (J := Fin τ)).mono hK
  let f (_ : Fin (2 ^ n)) (y : Fin τ → BitString n) : ℝ :=
    if (List.ofFn y).findSome? (decodeRestrictionWord b) = none then 1 else 0
  have hf (cs : Fin τ → Fin K → BinaryField n) (i : Fin (2 ^ n)) :
      f i (fun r => polynomialHashWord b.pos.ne' (cs r) ((equivFin n).symm i)) =
        if polynomialRestrictions b (List.ofFn cs) i = none then 1 else 0 := by
    rw [polynomialRestrictions_ofFn_eq]
  have hmean (i : Fin (2 ^ n)) : 𝔼 y, f i y = p := by
    have h1 := hh.expect_prod (𝕜 := ℝ) (T := {i}) (by simp) f
    simp only [prod_singleton] at h1
    rw [← h1]
    simpa only [hf, Fintype.expect_boole, p, NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_ofNat] using
      congrArg ((↑) : ℚ≥0 → ℝ)
        (dens_filter_polynomialRestrictions_eq_none (d := K) (by omega) b τ i)
  have hsum (cs : Fin τ → Fin K → BinaryField n) :
      ∑ i, f i (fun r => polynomialHashWord b.pos.ne' (cs r) ((equivFin n).symm i)) =
        #(polynomialRestrictions b (List.ofFn cs)).free := by
    simp [hf, PartialAssignment.free]
  have htotal : ∑ i : Fin (2 ^ n), 𝔼 y, f i y = 2 ^ n * p := by simp [hmean]
  have htail := hh.dens_filter_le_abs_sum_sub_expect_of_Icc le_rfl univ f
    (fun _ _ _ => by dsimp only [f]; split_ifs <;> simp) (a := 2 ^ n * p / 2) (by linarith)
  refine (NNRat.cast_le.2 (dens_le_dens (monotone_filter_right _ fun cs _ hcs => ?_))).trans
    (htail.trans ?_)
  · rw [sum_sub_distrib, hsum, htotal]
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [htotal, max_eq_left (by linarith), Nat.cast_one, one_pow, one_mul, one_mul, pow_one,
      div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

/-- **A shallow function cannot solve `GapMCSP` when many variables are free**: suppose `F` has
decision tree complexity below `s` under `ρ`, accepts the truth tables of the yes-instances,
rejects those of the functions with no circuit of `s₂ n` gates of fan-in two, and completing `ρ` by
zeros gives a yes-instance. Then `ρ` leaves fewer than `s` plus the description length of the
functions with such circuits variables free. -/
private theorem card_free_lt_of_gap {s : ℕ} {s₁ s₂ : ℕ → ℕ} {ρ : PartialAssignment (Fin (2 ^ n))}
    {F : BitString (2 ^ n) → Bool} (hF : DecisionTree.complexity (fun x => F (ρ.fill x)) < s)
    (hyes : ∀ T, List.ofFn T ∈ yesSet s₁ → F T = true)
    (hno : ∀ T, (truthTable n).symm T ∉
      Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₂ n) → F T = false)
    (hzero : List.ofFn (ρ.fill fun _ => false) ∈ yesSet s₁) :
    #ρ.free < s + (s₂ n + 1) * (2 * Nat.clog 2 (n + s₂ n + 1) + 5) := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.complexity_le_iff.1
    (le_refl (DecisionTree.complexity fun x => F (ρ.fill x)))
  set Q := t.queries fun _ => false
  set V := ρ.free \ Q
  let table (S : Finset (Fin (2 ^ n))) : BooleanFunction n :=
    (truthTable n).symm (ρ.fill fun i => decide (i ∈ S))
  have hmem S (hS : S ∈ V.powerset) :
      table S ∈ Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₂ n) :=
    by_contra fun h => Bool.false_ne_true <| (hno _ h).symm.trans <| (ht _).symm.trans <|
      (t.eval_eq_of_forall_mem_queries fun i hi =>
        decide_eq_false fun hiS => (mem_sdiff.1 (mem_powerset.1 hS hiS)).2 hi).trans
        ((ht _).trans (hyes _ hzero))
  have hinj : Set.InjOn table V.powerset := fun S hS S' hS' h => by
    have h' := (truthTable n).symm.injective h
    ext i
    by_cases hi : i ∈ V
    · simpa [fill_of_eq_none (mem_free.1 (mem_sdiff.1 hi).1)] using congrFun h' i
    · exact iff_of_false (fun h => hi (mem_powerset.1 hS h)) fun h => hi (mem_powerset.1 hS' h)
  have hV : #V ≤ (s₂ n + 1) * (2 * Nat.clog 2 (n + s₂ n + 1) + 5) :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 <|
      ((card_powerset V).symm.trans_le <| (Set.ncard_coe_finset _).symm.trans_le <|
        Set.ncard_le_ncard_of_injOn table hmem hinj (Set.toFinite _)).trans
        (ncard_computableFunctions_full_two_le n (s₂ n))
  have hQ : #Q ≤ t.depth := t.card_queries_le_depth _
  have hfree : #ρ.free ≤ #V + #Q := card_le_card_sdiff_add_card
  omega

/-! ### Theorem 52 -/

/-- The zero completion of at most `n` rounds has a circuit of size at most `n ^ 1720`. -/
private theorem complexity_rounds_le (hn : 55 * 64 ^ 286 ≤ n) (b : Fin n)
    (hK : K ≤ 64 ^ 286 * n ^ 1716) (cs : List (Fin K → BinaryField n)) (hcs : cs.length ≤ n) :
    List.ofFn ((polynomialRestrictions b cs).fill fun _ => false) ∈
      yesSet (· ^ 1720) := by
  refine ofFn_mem_yesSet_iff.2
    ((complexity_polynomialRestrictions_fill_false_le b cs).trans ?_)
  have hM1 : 1 ≤ 64 ^ 286 := one_le_pow₀ (by decide)
  generalize 64 ^ 286 = M at hn hK hM1
  have hb : (b : ℕ) ≤ n := b.isLt.le
  have hpoly : K * (13 * n ^ 2 + 8 * n) ≤ 21 * (M * n ^ 1718) :=
    (Nat.mul_le_mul hK (by nlinarith : 13 * n ^ 2 + 8 * n ≤ 21 * n ^ 2)).trans_eq (by ring)
  have hlin : n ≤ M * n ^ 1718 :=
    (le_self_pow₀ (Nat.one_le_iff_ne_zero.2 b.pos.ne') (by decide)).trans
      (Nat.le_mul_of_pos_left _ hM1)
  have htotal : cs.length * (2 * (n + K * (13 * n ^ 2 + 8 * n)) + 4 * (b : ℕ) + 6) ≤
      54 * (M * n ^ 1719) :=
    (Nat.mul_le_mul hcs (by omega : _ ≤ 54 * (M * n ^ 1718))).trans_eq (by ring)
  have h1 : 1 ≤ M * n ^ 1719 := Nat.mul_pos hM1 (pow_pos (by omega) _)
  exact ((by omega : _ ≤ 55 * (M * n ^ 1719)).trans_eq (by ring)).trans
    ((Nat.mul_le_mul_left (n ^ 1719) hn).trans_eq (by ring))

/-- The number of free variables left exceeds the description length of the functions with
`n ^ 3440` gates of fan-in two. -/
private theorem description_lt (hn : 8 ≤ n) {m : ℕ} (hm : n ^ 6888 ≤ 2 * m) :
    n ^ 2 + (n ^ 3440 + 1) * (2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5) < m := by
  have hlog : Nat.clog 2 (n + n ^ 3440 + 1) ≤ n + n ^ 3440 + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h1 : n ≤ n ^ 3440 := le_self_pow₀ (by omega) (by decide)
  have h2 : n ^ 2 ≤ n ^ 6880 := pow_le_pow_right₀ (by omega) (by omega)
  have hbound : (n ^ 3440 + 1) * (2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5) ≤ 22 * n ^ 6880 :=
    (Nat.mul_le_mul (by omega : n ^ 3440 + 1 ≤ 2 * n ^ 3440)
      (by omega : 2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5 ≤ 11 * n ^ 3440)).trans_eq (by ring)
  have h8 : 64 * n ^ 6880 ≤ 2 * m :=
    ((Nat.mul_le_mul_right (n ^ 6880) ((by norm_num : 64 ≤ 8 ^ 8).trans
      (Nat.pow_le_pow_left hn 8))).trans_eq (by ring)).trans hm
  have : 1 ≤ n ^ 6880 := one_le_pow₀ (by omega)
  omega

/-- A number of fair bits per round for which a round leaves a variable free with probability
between `n ^ (-5) / 2` and `n ^ (-5)`. -/
private theorem exists_bits_per_round (hn : 8 ≤ n) (h8 : n ^ 8 ≤ 2 ^ n) :
    ∃ b : Fin n, (b : ℕ) ≠ 0 ∧ n ^ 5 ≤ 2 ^ (b : ℕ) ∧ 2 ^ (b : ℕ) ≤ 2 * n ^ 5 ∧
      2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n := by
  set b := Nat.clog 2 (n ^ 5)
  have hn5 : 1 < n ^ 5 := Nat.one_lt_pow (by omega) (by omega)
  have hb0 : b ≠ 0 := (Nat.clog_pos one_lt_two hn5).ne'
  have hhigh : 2 ^ b ≤ 2 * n ^ 5 := by
    rw [← Nat.succ_pred_eq_of_ne_zero hb0, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 hn5).le
  have hsmall : 2 * n ^ 2 * 2 ^ b ≤ 2 ^ n :=
    ((Nat.mul_le_mul_left _ hhigh).trans_eq (by ring)).trans <|
      ((Nat.mul_le_mul_right (n ^ 7) (by omega : 4 ≤ n)).trans_eq (by ring)).trans h8
  have hbn : b < n := (Nat.pow_lt_pow_iff_right one_lt_two).1
    ((lt_mul_of_one_lt_left (Nat.two_pow_pos b) (by nlinarith)).trans_le hsmall)
  exact ⟨⟨b, hbn⟩, hb0, Nat.le_pow_clog one_lt_two _, hhigh, hsmall⟩

/-- The rounds of all `d` levels leave at least `n ^ 6888` variables free in expectation, and
there are at most `n` of them. -/
private theorem pow_rounds_mul_le {b d T Q : ℕ} (hn : 8 ≤ n) (hb0 : b ≠ 0)
    (hb : 2 ^ b ≤ 2 * n ^ 5) (hT : 2 ^ (b * T) ≤ Q * (2 ^ (2 * b)) ^ d)
    (hQ : Q * n ^ (11 * d + 6888) ≤ 2 ^ n) : 2 ^ (b * T) * n ^ 6888 ≤ 2 ^ n ∧ T ≤ n := by
  have h2b : 2 ^ (2 * b) ≤ n ^ 11 :=
    ((((mul_comm 2 b).symm ▸ pow_mul 2 b 2).trans_le (Nat.pow_le_pow_left hb 2)).trans_eq
      (by ring)).trans ((Nat.mul_le_mul_right (n ^ 10) (by omega : 4 ≤ n)).trans_eq (by ring))
  have hfree : 2 ^ (b * T) * n ^ 6888 ≤ 2 ^ n :=
    ((Nat.mul_le_mul_right _
      (hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2b d)))).trans_eq
      (by rw [← pow_mul, mul_assoc, ← pow_add])).trans hQ
  refine ⟨hfree, (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left T (Nat.pos_of_ne_zero hb0))).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hfree)⟩

/-- **Rounds that make a circuit shallow**: for a circuit of fewer than `2 ^ (n ^ 2) / 8` gates,
some at most `n` rounds leave every gate up to level `d` shallow and at least `n ^ 6888 / 2`
variables free. -/
private theorem exists_rounds_shallowUpTo {g d : ℕ}
    {P : Program modGatewiseOracleSignature (2 ^ n) g} {cost : ModGatewiseOracleOp → ℕ} {O : ℕ → ℕ}
    (hn : 8 ≤ n)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k))
    (hpos : ∀ i ∈ Icc 1 d, 1 ≤ O i)
    (hprod : (∏ i ∈ Icc 1 d, O i) * n ^ (11 * d + 6888) ≤ 2 ^ n) (hsize : 8 * g ≤ 2 ^ n ^ 2)
    (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    ∃ (b : Fin n) (cs : List (Fin K → BinaryField n)), cs.length ≤ n ∧
      ShallowUpTo cost P d (polynomialRestrictions b cs) ∧
      n ^ 6888 ≤ 2 * #(polynomialRestrictions b cs).free := by
  have h8 : n ^ 8 ≤ 2 ^ n := (Nat.pow_le_pow_right (by omega) (by omega)).trans
    ((Nat.le_mul_of_pos_left _ (Finset.one_le_prod hpos)).trans hprod)
  obtain ⟨b, hb0, hlow, hhigh, hsmall⟩ := exists_bits_per_round hn h8
  obtain ⟨T, hT, hdeep⟩ := exists_rounds_dens_filter_not_shallowUpTo_le (by omega) b hb0
    hlow hsmall hcost hO d hpos hK d le_rfl
  obtain ⟨hfree, hTn⟩ := pow_rounds_mul_le hn hb0 hhigh hT hprod
  set μ : ℝ := 2 ^ n * ((2 ^ (b : ℕ))⁻¹) ^ T with hμ
  have hμbig : (n ^ 6888 : ℕ) ≤ μ := by
    rw [hμ, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hfree
  have hK2 : 2 ≤ K := ((le_trans (by decide : 2 ≤ 8 ^ 2) (Nat.pow_le_pow_left hn 2)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2))).trans (sq_mul_sq_le b.pos.ne' hK)
  have hfew := dens_filter_card_free_lt_le b hK2 (τ := T)
    (le_trans (by exact_mod_cast hn.trans (le_self_pow₀ (by omega) (by decide : (6888 : ℕ) ≠ 0)))
      hμbig)
  have hdeep' : (#{k | P.depthsWith cost k ≤ d} : ℝ) * (3 / 2 ^ n ^ 2) ≤ 3 / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith [show 8 * #{k | P.depthsWith cost k ≤ d} ≤ 2 ^ n ^ 2 from
      (Nat.mul_le_mul_left 8 ((card_le_univ _).trans_eq (Fintype.card_fin _))).trans hsize]
  obtain ⟨cs, hcs⟩ : ∃ cs : Fin T → Fin K → BinaryField n,
      cs ∉ ({cs | ¬ShallowUpTo cost P d (polynomialRestrictions b (List.ofFn cs))} :
          Finset _) ∪
        ({cs | (#(polynomialRestrictions b (List.ofFn cs)).free : ℝ) < μ / 2} :
          Finset _) := by
    by_contra! h
    have hsum := dens_univ.symm.le.trans ((dens_le_dens fun cs _ => h cs).trans (dens_union_le _ _))
    cast_linarith [hsum, hdeep.trans hdeep']
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, not_lt] at hcs
  refine ⟨b, List.ofFn cs, by simpa using hTn, hcs.1, ?_⟩
  exact_mod_cast (by linarith [hcs.2] : ((n ^ 6888 : ℕ) : ℝ) ≤
    2 * #(polynomialRestrictions b (List.ofFn cs)).free)

/-- **Theorem 52** [Chen et al., Theorem 52][ChenHiraharaOliveiraPichRajgopalSanthanam2020]. There
is a constant `c` such that the following holds for every depth bound `d` and all bounds
`O n i ≥ 1` on the number of arguments of the oracle gates on level `i` with
`(∏_{i = 1}^{d} O n i) n ^ k ≤ 2 ^ n` eventually, for every `k`, that is,
`∏ O i ≤ N / (log N) ^ ω(1)` for `N = 2 ^ n`. Measure levels by a cost `cost` charging every
operation with arguments other than negation. Then for every large `n`, a circuit of depth at most
`d` on `2 ^ n` inputs over the unbounded fan-in basis with oracle gates, each computing its own
function, whose oracle gates on level `i` have at most `O n i` arguments, and which accepts the
truth tables in `GapMCSP.yesSet (· ^ c)` and rejects those of the functions with no circuit of at
most `n ^ (2 * c)` gates over all gates of fan-in two (`Cslib.Circuits.fullInterpretation`), has
more than `2 ^ (n ^ 2) / 8` gates. Every circuit solving `GapMCSP[n ^ c, n ^ (2 c)]`, with both
sizes counted in gates of fan-in two as in Section 2.1 of the source or both over the De Morgan
basis (`GapMCSP.noSet`), accepts and rejects these tables. Depth and fan-in are measured on the
shape of the circuit over `modOracleSignature` (`ModGatewiseOracleOp.forget`). The modular gates
are read as `MOD_1` gates, which are constantly false. -/
theorem exists_eventually_two_pow_sq_lt_eight_mul_size :
    ∃ c : ℕ, ∀ (d : ℕ) (O : ℕ → ℕ → ℕ), (∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i) →
      (∀ k, ∀ᶠ n in atTop, (∏ i ∈ Finset.Icc 1 d, O n i) * n ^ k ≤ 2 ^ n) →
      ∀ cost, ModOracleOp.IsLevelCost cost →
      ∀ᶠ n in atTop, ∀ C : Circuit modGatewiseOracleSignature (2 ^ n) 1,
        (C.mapOp ModGatewiseOracleOp.forget).depthWith cost ≤ d →
        OracleFanInByLevel (C.mapOp ModGatewiseOracleOp.forget).program cost (O n) →
        (∀ T, List.ofFn T ∈ yesSet (· ^ c) →
          C.eval (modGatewiseOracleInterpretation 1) T 0 = true) →
        (∀ T, (truthTable n).symm T ∉
            Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (n ^ (2 * c)) →
          C.eval (modGatewiseOracleInterpretation 1) T 0 = false) →
        2 ^ n ^ 2 < 8 * C.size := by
  refine ⟨1720, fun d O hpos hsmall cost hcost => ?_⟩
  filter_upwards [hsmall (11 * d + 6888), eventually_ge_atTop (55 * 64 ^ 286),
    eventually_ge_atTop 8] with n hprod hn hbig C hdepth hfan hyes hno
  by_contra! hsize
  have hcost' op (h1 : op ≠ .base (.ac .not)) (h0 : op.arity ≠ 0) :
      1 ≤ cost (ModGatewiseOracleOp.forget op) :=
    hcost _ (match op, h1 with
      | .base _, h1 => fun h => h1 (congrArg _ (ModOracleOp.base.inj h))
      | .query _ _, _ => fun h => ModOracleOp.noConfusion h)
      ((ModGatewiseOracleOp.forget.arity_eq op).trans_ne h0)
  change OracleFanInByLevel (C.program.mapOp ModGatewiseOracleOp.forget) cost (O n) at hfan
  have hfan' k q f (h : (C.program.lines k).op = .query q f) :
      q ≤ O n (C.program.depthsWith (cost ∘ ModGatewiseOracleOp.forget) k) := by
    rw [← C.program.depthsWith_mapOp (φ := ModGatewiseOracleOp.forget) cost]
    refine hfan k q ?_
    rw [Program.lines_mapOp, Line.mapOp_op, h]
    rfl
  obtain ⟨b, cs, hlen, hshallow, hfree⟩ := exists_rounds_shallowUpTo (K := (64 * n ^ 6) ^ 286)
    hbig hcost' hfan' (hpos n) hprod hsize le_rfl
  have hout : Shallow (n ^ 2) (polynomialRestrictions b cs)
      fun x => C.eval (modGatewiseOracleInterpretation 1) x 0 :=
    shallow_wire (le_trans (by decide : 2 ≤ 8 ^ 2) (Nat.pow_le_pow_left hbig 2)) hshallow
      (C.outputs 0)
      ((C.wireDepthsWith_outputs_le_depthWith _ 0).trans (C.depthWith_mapOp .. ▸ hdepth))
  rw [show (2 * 1720 : ℕ) = 3440 from rfl] at hno
  exact absurd (card_free_lt_of_gap (s₁ := (· ^ 1720)) (s₂ := (· ^ 3440)) hout hyes hno
    (complexity_rounds_le hn b (by rw [mul_pow, ← pow_mul]) cs hlen))
    (description_lt hbig hfree).not_gt

/-- **Theorem 52 for one oracle language**: the bound of
`exists_eventually_two_pow_sq_lt_eight_mul_size` for the circuits over `modOracleSignature`, whose
oracle gates all answer one language `A`, as in Definition 11 of the source. The language may be
chosen separately for every circuit. -/
theorem exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle :
    ∃ c : ℕ, ∀ (d : ℕ) (O : ℕ → ℕ → ℕ), (∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i) →
      (∀ k, ∀ᶠ n in atTop, (∏ i ∈ Finset.Icc 1 d, O n i) * n ^ k ≤ 2 ^ n) →
      ∀ cost, ModOracleOp.IsLevelCost cost →
      ∀ᶠ n in atTop, ∀ (A : Language Bool) (C : Circuit modOracleSignature (2 ^ n) 1),
        C.depthWith cost ≤ d → OracleFanInByLevel C.program cost (O n) →
        (∀ T, List.ofFn T ∈ yesSet (· ^ c) → C.eval (modOracleInterpretation 1 A) T 0 = true) →
        (∀ T, (truthTable n).symm T ∉
            Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (n ^ (2 * c)) →
          C.eval (modOracleInterpretation 1 A) T 0 = false) →
        2 ^ n ^ 2 < 8 * C.size := by
  obtain ⟨c, h⟩ := exists_eventually_two_pow_sq_lt_eight_mul_size
  refine ⟨c, fun d O hpos hsmall cost hcost => ?_⟩
  filter_upwards [h d O hpos hsmall cost hcost] with n hn A C hdepth hfan hyes hno
  have hshape : (C.mapOp (ModOracleOp.toGatewise A)).mapOp ModGatewiseOracleOp.forget = C := by
    rw [← Circuit.mapOp_comp, ModGatewiseOracleOp.forget_comp_toGatewise, Circuit.mapOp_id]
  have heval T := congrFun (C.eval_mapOp (φ := ModOracleOp.toGatewise A)
    (I := modOracleInterpretation 1 A) (J := modGatewiseOracleInterpretation 1) T) 0
  simpa only [Circuit.size_mapOp] using hn (C.mapOp (ModOracleOp.toGatewise A))
    (by rwa [hshape]) (by rwa [hshape])
    (fun T hT => (heval T).trans (hyes T hT)) fun T hT => (heval T).trans (hno T hT)

end Cslib.GapMCSP
