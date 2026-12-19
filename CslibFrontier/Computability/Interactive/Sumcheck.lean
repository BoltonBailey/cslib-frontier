/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Bundle
public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The sumcheck protocol with a final evaluation check

The index is a polynomial `P` in `n` variables over a finite field `F` with every individual
degree at most `d`. A claim at round `i` (`Sumcheck.Claim`) consists of the challenges
`r : Fin i → F` of the earlier rounds and a value `c`. It states that the sum of `P` over the
Boolean hypercube in the coordinates `i, …, n - 1`, with the coordinates below `i` fixed to `r`, is
`c` (`Sumcheck.rel P i`). At round `0` this is the sumcheck claim `∑_{b ∈ {0,1}ⁿ} P b = c`, and at
round `n` it is the evaluation claim `P r = c`.

This is the protocol of Lund, Fortnow, Karloff and Nisan [LundFortnowKarloffNisan1992] as a
composition of one-round reductions, with each challenge uniform on the field. Each round needs
`i < n`: past the last variable the honest round polynomial is constant, and the round is neither
complete nor round-by-round sound. The TQBF protocol in
`CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Protocol` is a separate, unchanged
development.

## Main definitions

* `Sumcheck.Claim`: for a field `F` and round index `i`, a point of `F^i` and a claimed sum.
* `Sumcheck.point`, `Sumcheck.partialSum`, `Sumcheck.rel`: hypercube point extension, partial sum
  of a multivariate polynomial `P` over the remaining Boolean coordinates, and the round-`i`
  relation.
* `Sumcheck.roundPoly`, `Sumcheck.roundSpec`, `Sumcheck.accepts`, `Sumcheck.round`: honest round
  polynomial, one-round protocol specification, verifier polynomial check, and one-round reduction
  from `rel P i` to `rel P (i + 1)`. Each round sends one univariate polynomial, samples one
  uniform field challenge and appends it to the point.
* `Sumcheck.finalCheck`: final reduction for an `n`-variate polynomial `P` from `rel P n` to
  acceptance by evaluating `P` without interaction.
* `Sumcheck.proof`: rounds zero through `n - 1`, by `Reduction.iterate`, followed by `finalCheck`.
* `Sumcheck.samplers`, `Sumcheck.bundleRounds`, `Sumcheck.bundleVerifier`: challenge samplers
  and bundled `k`-round sumcheck reduction parameterized by a statement component `θ`.

## Main results

* `Sumcheck.round_complete`, `Sumcheck.round_rbrSound`: each round is perfectly complete and
  round-by-round sound with error `d / |F|`.
* `Sumcheck.finalCheck_complete`, `Sumcheck.finalCheck_rbrSound`: the final check is perfectly
  complete and round-by-round sound without error.
* `Sumcheck.proof_complete`, `Sumcheck.proof_sound`: the end-to-end theorems, corollaries of the
  component theorems through the composition theorems. The soundness error `n * (d / |F|)` is the
  sum of the per-round errors, and no step of the composed protocol is reasoned about directly.
* `Sumcheck.partialSum_zero_eq_sum`, `Sumcheck.samplers_iterate_round`,
  `Sumcheck.bundleRounds_verifier`, `Sumcheck.bundleRounds_complete`,
  `Sumcheck.bundleRounds_rbrSound`, `Sumcheck.toOuterMeasure_eval_eq_zero_le`: shared sumcheck
  bundling and Schwartz–Zippel lemmas.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
-/

@[expose] public section

namespace Cslib.Interactive.Sumcheck

open scoped ENNReal
open Spec

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (d : ℕ)
  (P : MvPolynomial (Fin n) F)

/-- A claim of round `i`: the challenges of the rounds before `i` and the claimed value. -/
structure Claim (F : Type) (i : ℕ) where
  /-- The challenges of the rounds before `i`. -/
  challenges : Fin i → F
  /-- The claimed partial sum at `challenges`. -/
  value : F

/-- The point of `F^n` equal to `r` on the first `i` coordinates and to the Boolean point `b` on
the others. -/
def point {i : ℕ} (r : Fin i → F) (b : Fin (n - i) → Bool) : Fin n → F :=
  fun j => if h : j.val < i then r ⟨j.val, h⟩ else if b ⟨j.val - i, by omega⟩ then 1 else 0

/-- The sum of `P` over the Boolean hypercube in the coordinates from `i` on, with the coordinates
below `i` fixed to `r`. -/
noncomputable def partialSum {i : ℕ} (r : Fin i → F) : F :=
  ∑ b : Fin (n - i) → Bool, MvPolynomial.eval (point r b) P

/-- The relation of round `i`: the claimed value is the partial sum. There is no witness. -/
def rel (i : ℕ) : Claim F i → Unit → Prop := fun c _ => partialSum P c.challenges = c.value

/-- The honest message of round `i`: the partial sum as a polynomial in coordinate `i`. -/
noncomputable def roundPoly {i : ℕ} (r : Fin i → F) : Polynomial F :=
  ∑ b : Fin (n - (i + 1)) → Bool,
    MvPolynomial.aeval (fun j => if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
      else if h' : j.val = i then Polynomial.X
      else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then 1 else 0)) P

/-- One round: the prover sends a polynomial, read in full; the verifier sends a field element. -/
abbrev roundSpec (F : Type) [Semiring F] : Spec :=
  [.prover (Polynomial F) (OracleInterface.full _), .verifier F]

/-- The verifier's test of a round polynomial `g` against the claimed value `c`. -/
abbrev accepts (c : F) (g : Polynomial F) : Prop := g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = c

/-- Round `i` of sumcheck: on the claim `⟨r, c⟩` and the challenge `z`, the new claim is
`⟨Fin.snoc r z, g.eval z⟩` for the prover's polynomial `g`. -/
noncomputable def round (i : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (roundSpec F) (Claim F i) Unit (Claim F (i + 1))
      Unit where
  prover x _ :=
    let g := roundPoly P x.challenges
    pure (show ProbOracleComp OracleSpec.empty
        (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
      pure (g, fun z => pure (⟨Fin.snoc x.challenges z, g.eval z⟩, ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun x c => do
        let g ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (roundSpec F))
          (.inr (.inl ()))
        return if accepts d x.value g then some ⟨Fin.snoc x.challenges c.1, g.eval c.1⟩ else none }

/-- The final check: evaluate `P` at the claimed point, without interaction. -/
noncomputable def finalCheck :
    Reduction OracleSpec.empty OracleSpec.empty [] (Claim F n) Unit Unit Unit where
  prover _ _ := pure ((), ())
  verifier :=
    { samplers := ()
      decide := fun x _ =>
        pure (if MvPolynomial.eval x.challenges P = x.value then some () else none) }

/-- **Sumcheck followed by the final check**: a proof system for the claim `∑_{b ∈ {0,1}ⁿ} P b = c`
(`rel P 0`). -/
noncomputable def proof :
    Reduction OracleSpec.empty OracleSpec.empty (iterSpec (fun _ => roundSpec F) n ++ [])
      (Claim F 0) Unit Unit Unit :=
  (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
    (round d P) n).append (finalCheck P)

/-! ### The round polynomial -/

omit [Fintype F] [DecidableEq F] in
/-- Substituting the variable at coordinate `k` and constants elsewhere gives a polynomial of
degree at most the degree of `P` in `k`. -/
private theorem natDegree_aeval_le (k : Fin n) (φ : Fin n → Polynomial F)
    (hφ : ∀ j, j ≠ k → (φ j).natDegree = 0) (hk : (φ k).natDegree ≤ 1) :
    (MvPolynomial.aeval φ P).natDegree ≤ P.degreeOf k := by
  conv_lhs => rw [P.as_sum, map_sum]
  simp_rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  nat_degree
  rename_i m hm
  rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hφ j hjk])
    (fun hk0 => by simp [Finsupp.notMem_support_iff.mp hk0])]
  exact ((Nat.mul_le_mul_left _ hk).trans_eq (mul_one _)).trans
    (MvPolynomial.monomial_le_degreeOf k hm)

omit [Fintype F] [DecidableEq F] in
/-- The round polynomial has degree at most `d`. -/
theorem natDegree_roundPoly_le (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n)
    (r : Fin i → F) : (roundPoly P r).natDegree ≤ d := by
  unfold roundPoly
  nat_degree
  refine (natDegree_aeval_le P ⟨i, hi⟩ _ (fun j hj => ?_) (by simp)).trans (hP _)
  have := Fin.val_ne_of_ne hj
  split_ifs <;> exact Polynomial.natDegree_C _

omit [Fintype F] [DecidableEq F] in
/-- `Sumcheck.roundPoly` is additive in the polynomial argument. -/
theorem roundPoly_add (Q : MvPolynomial (Fin n) F) {i : ℕ} (r : Fin i → F) :
    roundPoly (P + Q) r = roundPoly P r + roundPoly Q r := by
  simp only [roundPoly, map_add, Finset.sum_add_distrib]

omit [Fintype F] [DecidableEq F] in
/-- `Sumcheck.roundPoly` is `F`-homogeneous in the polynomial argument. -/
theorem roundPoly_C_mul (c : F) {i : ℕ} (r : Fin i → F) :
    roundPoly (MvPolynomial.C c * P) r = Polynomial.C c * roundPoly P r := by
  simp only [roundPoly, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Finset.mul_sum]

omit [Fintype F] [DecidableEq F] in
/-- The round polynomial at `z` is the partial sum of the next round at the point extended
by `z`. -/
theorem eval_roundPoly_eq {i : ℕ} (r : Fin i → F) (z : F) :
    (roundPoly P r).eval z = partialSum P (Fin.snoc r z) := by
  rw [roundPoly, Polynomial.eval_finsetSum, partialSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
    MvPolynomial.aeval_eq_eval]
  congr 2 with j : 1
  simp only [point, Fin.snoc, cast_eq]
  split_ifs <;> first | omega | simp

omit [Fintype F] [DecidableEq F] in
/-- Split a Boolean point of length `m + 1` into its first coordinate and the others. -/
private theorem sum_bool_succ {k m : ℕ} (h : k = m + 1) (f : (Fin k → Bool) → F) :
    ∑ b, f b = ∑ c : Bool, ∑ b' : Fin m → Bool,
      f (fun j => if h0 : j.val = 0 then c else b' ⟨j.val - 1, by omega⟩) := by
  subst h
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun c => Fintype.sum_congr _ _ fun b' => congrArg f ?_
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

omit [Fintype F] [DecidableEq F] in
/-- Fixing coordinate `i` to the Boolean value `c` is reading `c` as the first of the Boolean
coordinates of round `i`. -/
private theorem point_snoc {i : ℕ} (r : Fin i → F) (c : Bool) (b : Fin (n - (i + 1)) → Bool) :
    point (Fin.snoc r (if c then (1 : F) else 0)) b =
      point r (fun j => if h0 : j.val = 0 then c else b ⟨j.val - 1, by omega⟩) := by
  funext j
  simp only [point, Fin.snoc, cast_eq]
  split_ifs <;> first | omega | simp_all [Nat.sub_sub]

omit [Fintype F] [DecidableEq F] in
/-- The verifier's test passes on the honest round polynomial: its values at `0` and `1` sum to
the partial sum. -/
theorem roundPoly_eval_zero_add_one {i : ℕ} (hi : i < n) (r : Fin i → F) :
    (roundPoly P r).eval 0 + (roundPoly P r).eval 1 = partialSum P r := by
  rw [eval_roundPoly_eq, eval_roundPoly_eq, add_comm]
  conv_rhs => rw [partialSum, sum_bool_succ (show n - i = n - (i + 1) + 1 by omega),
    Fintype.sum_bool]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => congrArg (MvPolynomial.eval · P) (point_snoc r true b)
  · exact Finset.sum_congr rfl fun b _ => congrArg (MvPolynomial.eval · P) (point_snoc r false b)

omit [Fintype F] [DecidableEq F] in
/-- At round `n` all coordinates are fixed: the partial sum is the evaluation. -/
theorem partialSum_self (r : Fin n → F) : partialSum P r = MvPolynomial.eval r P :=
  (Finset.sum_eq_single (fun _ => false)
    (fun _ _ hb => absurd (funext fun j => absurd j.isLt (by omega)) hb)
    (fun h => absurd (Finset.mem_univ _) h)).trans
    (congrArg (MvPolynomial.eval · P) (funext fun j => dite_eq_left j.isLt))

/-! ### Component theorems (milestone 2) -/

/-- Each round is perfectly complete. -/
theorem round_complete (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n) :
    (round d P i).Complete World.plain (rel P i) (rel P (i + 1)) 0 := by
  intro x w hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [round, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  have hacc : accepts d x.value (roundPoly P x.challenges) :=
    ⟨natDegree_roundPoly_le d P hP hi x.challenges,
      (roundPoly_eval_zero_add_one P hi x.challenges).trans hxw⟩
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun z => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left hacc, (eval_roundPoly_eq P x.challenges z).symm⟩

/-- Each round is round-by-round sound with error `d / |F|` (Schwartz–Zippel for one variable). -/
theorem round_rbrSound (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n) :
    (round d P i).verifier.RbrSound (language (rel P i)) (language (rel P (i + 1)))
      ((d : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun x p => match p with
    | none => partialSum P x.challenges = x.value
    | some (g, none) => accepts d x.value g ∧ g = roundPoly P x.challenges
    | some (g, some (z, _)) =>
      accepts d x.value g ∧ g.eval z = (roundPoly P x.challenges).eval z,
    fun x hx h => hx ⟨(), h⟩, fun x => ⟨fun hS _ ⟨hacc, hg⟩ =>
      hS ((roundPoly_eval_zero_add_one P hi x.challenges).symm.trans (hg ▸ hacc.2)),
      fun g => ⟨?_, ?_⟩⟩⟩
  · intro hS
    change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
      {c | accepts d x.value g ∧ g.eval c = (roundPoly P x.challenges).eval c} ≤
        (d : ℝ≥0∞) / Fintype.card F
    by_cases hacc : accepts d x.value g
    · rw [ProbComp.eval_uniform]
      exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
        (fun h => hS ⟨hacc, h⟩) hacc.1 (natDegree_roundPoly_le d P hP hi x.challenges)
        fun _ hc => hc.2
    · simp [hacc]
  · rintro z hS ⟨x', ⟨_, hx'⟩, hout⟩
    change (if accepts d x.value g then some ⟨Fin.snoc x.challenges z, g.eval z⟩ else none) =
      some x' at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    exact hS ⟨hacc, hx'.symm.trans (eval_roundPoly_eq P x.challenges z).symm⟩

omit [Fintype F] in
/-- The final check is perfectly complete. -/
theorem finalCheck_complete :
    (finalCheck P).Complete World.plain (rel P n) Accept 0 := by
  intro x w hxw
  rw [rel, partialSum_self] at hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [finalCheck, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨?_, trivial⟩))
  exact ite_eq_left hxw

omit [Fintype F] in
/-- The final check is round-by-round sound without error. -/
theorem finalCheck_rbrSound :
    (finalCheck P).verifier.RbrSound (language (rel P n)) Set.univ () := by
  refine ⟨fun x _ => MvPolynomial.eval x.challenges P = x.value,
    fun x hx h => hx ⟨(), by rw [rel, partialSum_self]; exact h⟩,
    fun x hS ⟨x', _, hout⟩ => hS ?_⟩
  by_contra h
  simp [Verifier.outputOn, finalCheck, h] at hout

/-! ### End-to-end theorems, by composition -/

/-- **Completeness of sumcheck with the final check.** -/
theorem proof_complete (hP : ∀ j, P.degreeOf j ≤ d) :
    (proof d P).Complete World.plain (rel P 0) Accept 0 := by
  have h := (Reduction.Complete.iterate (rel := rel P) n fun _ hi =>
    round_complete d P hP hi).append (finalCheck_complete P)
  simp only [Finset.sum_const_zero, add_zero] at h
  exact h

/-- **Soundness of sumcheck with the final check**: a false claim is accepted with probability at
most `n * (d / |F|)`. -/
theorem proof_sound (hP : ∀ j, P.degreeOf j ≤ d) :
    (proof d P).verifier.Sound (oP := OracleSpec.empty) World.plain (language (rel P 0)) Set.univ
      (n * ((d : ℝ≥0∞) / Fintype.card F)) := by
  have h := ((Verifier.RbrSound.iterate (R := round d P) (L := fun i => language (rel P i)) n
    fun _ hi => round_rbrSound d P hP hi).append (finalCheck_rbrSound P)).sound
  simp only [PerChallenge.sum_append, PerChallenge.sum_iterate, PerChallenge.sum, add_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-! ### Shared bundling, sampler, and Schwartz–Zippel helpers -/

omit [Fintype F] [DecidableEq F] in
/-- At round `0`, `partialSum P Fin.elim0` is the full Boolean-hypercube sum of `P`. -/
theorem partialSum_zero_eq_sum :
    partialSum P Fin.elim0 =
      ∑ b : Fin n → Bool, MvPolynomial.eval (Cslib.BitString.bitPoint b) P := by
  unfold partialSum
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Bool) (finCongr (Nat.sub_zero n)))
    (fun b : Fin (n - 0) → Bool => MvPolynomial.eval (point Fin.elim0 b) P)
    (fun b : Fin n → Bool => MvPolynomial.eval (Cslib.BitString.bitPoint b) P) fun b => ?_
  refine congrArg (MvPolynomial.eval · P) (funext fun j => ?_)
  simp [point, Cslib.BitString.bitPoint, Cslib.BitString.bitVal, Equiv.piCongrLeft]

/-- Challenge samplers for `k` rounds of sumcheck over `F`: `k` uniform draws from `F`. -/
noncomputable def samplers (F : Type) [Field F] [Fintype F] :
    (k : ℕ) → PerChallenge ProbComp (iterSpec (fun _ => roundSpec F) k)
  | 0 => ()
  | k + 1 => PerChallenge.append _ _ (samplers F k) (ProbComp.uniform F, ())

/-- Running `k` iterated sumcheck rounds on any polynomial `P` uses `Sumcheck.samplers F k`. -/
theorem samplers_iterate_round (k : ℕ) :
    (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
      (round d P) k).verifier.samplers = samplers F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PerChallenge.append (iterSpec (fun _ => roundSpec F) k) (roundSpec F)
        (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
          (round d P) k).verifier.samplers (ProbComp.uniform F, ()) =
      PerChallenge.append _ _ (samplers F k) (ProbComp.uniform F, ())
    rw [ih]

private theorem verifier_iterate_round_eq {m : ℕ} (P : MvPolynomial (Fin n) F)
    (Q : MvPolynomial (Fin m) F) (k : ℕ) :
    (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
        (round d P) k).verifier =
      (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
        (round d Q) k).verifier := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
          (round d P) k).verifier).append (round d P k).verifier =
      ((Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
          (round d Q) k).verifier).append (round d Q k).verifier
    rw [ih]
    rfl

/-- Bundled `k`-round sumcheck reduction on a polynomial family `P : Θ → MvPolynomial (Fin n) F`. -/
noncomputable def bundleRounds {Θ : Type} (P : Θ → MvPolynomial (Fin n) F) (k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (iterSpec (fun _ => roundSpec F) k)
      (Σ _ : Θ, Claim F 0) Unit (Σ _ : Θ, Claim F k) Unit :=
  Reduction.bundle (samplers F k) fun θ =>
    Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
      (round d (P θ)) k

/-- Witness-independent verifier for `bundleRounds`. -/
noncomputable def bundleVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Θ : Type) (d k : ℕ) :
    Verifier OracleSpec.empty (iterSpec (fun _ => roundSpec F) k)
      (Σ _ : Θ, Claim F 0) (Σ _ : Θ, Claim F k) :=
  Verifier.bundle (samplers F k) fun _ : Θ =>
    (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
      (round d (0 : MvPolynomial (Fin 0) F)) k).verifier

/-- The verifier of `bundleRounds` depends only on `F`, `Θ`, `d`, and `k`. -/
theorem bundleRounds_verifier {Θ : Type} (P : Θ → MvPolynomial (Fin n) F) (k : ℕ) :
    (bundleRounds d P k).verifier = bundleVerifier F Θ d k := by
  simp only [bundleRounds, bundleVerifier, Reduction.bundle]
  congr 1
  funext θ
  exact verifier_iterate_round_eq d (P θ) (0 : MvPolynomial (Fin 0) F) k

/-- Bundled `k`-round sumcheck (`k ≤ n`) is perfectly complete when every `P θ` has individual
degrees at most `d`. -/
theorem bundleRounds_complete {Θ : Type} {k : ℕ} (hk : k ≤ n)
    (P : Θ → MvPolynomial (Fin n) F) (hP : ∀ θ j, (P θ).degreeOf j ≤ d) :
    (bundleRounds d P k).Complete World.plain
      (fun x _ => x.2 ∈ language (rel (P x.1) 0))
      (fun y _ => y.2 ∈ language (rel (P y.1) k)) 0 := by
  have h := Reduction.Complete.bundle
    (smp := samplers F k)
    (R := fun θ => Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F)
      (W := fun _ => Unit) (round d (P θ)) k)
    (fun _θ => samplers_iterate_round d (P _θ) k)
    (rel₁ := fun θ => rel (P θ) 0) (rel₂ := fun θ => rel (P θ) k) (ε := 0)
    fun θ => by
      simpa only [Finset.sum_const_zero] using
        Reduction.Complete.iterate (rel := rel (P θ)) (ε := fun _ => 0) k fun j hj =>
          round_complete d (P θ) (hP θ) (Nat.lt_of_lt_of_le hj hk)
  intro x w hxw
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun r => ?_))) (h x w hxw.choose_spec)
  simp only [Set.mem_ofPred_eq, language]
  exact not_congr (and_congr_right fun _ => ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨_, hr⟩⟩)

/-- Bundled `k`-round sumcheck (`k ≤ n`) is round-by-round sound with error `d / |F|` per round
when every `P θ` has individual degrees at most `d`. -/
theorem bundleRounds_rbrSound {Θ : Type} {k : ℕ} (hk : k ≤ n)
    (P : Θ → MvPolynomial (Fin n) F) (hP : ∀ θ j, (P θ).degreeOf j ≤ d) :
    (bundleRounds d P k).verifier.RbrSound
      {x | x.2 ∈ language (rel (P x.1) 0)}
      {y | y.2 ∈ language (rel (P y.1) k)}
      (PerChallenge.iterate (fun _ => ((d : ℝ≥0∞) / Fintype.card F, ())) k) :=
  Verifier.RbrSound.bundle
    (smp := samplers F k)
    (V := fun θ => (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F)
      (W := fun _ => Unit) (round d (P θ)) k).verifier)
    (fun _θ => samplers_iterate_round d (P _θ) k)
    (L₁ := fun θ => language (rel (P θ) 0))
    (L₂ := fun θ => language (rel (P θ) k))
    fun θ => Verifier.RbrSound.iterate
      (L := fun j => language (rel (P θ) j)) k
      fun _j hj => round_rbrSound d (P θ) (hP θ) (Nat.lt_of_lt_of_le hj hk)

omit [DecidableEq F] in
/-- Schwartz–Zippel at a uniform random point in `F^k`: a nonzero polynomial `p` of total degree
at most `d` vanishes at a uniform random point with probability at most `d / |F|`. -/
theorem toOuterMeasure_eval_eq_zero_le {k d : ℕ} {p : MvPolynomial (Fin k) F} (hp : p ≠ 0)
    (hdeg : p.totalDegree ≤ d) :
    (ProbComp.eval (ProbComp.uniform (Fin k → F))).toOuterMeasure
        {r | MvPolynomial.eval r p = 0} ≤ (d : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [ProbComp.eval_uniform, Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ← div_eq_mul_inv]
  simp only [Set.mem_ofPred_eq]
  have hcard : (Finset.univ.filter fun r : Fin k → F => MvPolynomial.eval r p = 0).card *
      Fintype.card F ≤ d * Fintype.card F ^ k :=
    MvPolynomial.card_filter_eval_eq_zero_mul_card_le hp hdeg
  have hcast : ((Finset.univ.filter fun r : Fin k → F => MvPolynomial.eval r p = 0).card : ℝ≥0∞) *
      (Fintype.card F : ℝ≥0∞) ≤ (d : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞) ^ k := by
    exact_mod_cast hcard
  have hpos : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne : (Fintype.card F : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k hpos
  have htop : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hptop : (Fintype.card F : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top htop
  rw [ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hptop)]
  calc ((Finset.univ.filter fun r : Fin k → F => MvPolynomial.eval r p = 0).card : ℝ≥0∞)
      = ((Finset.univ.filter fun r : Fin k → F => MvPolynomial.eval r p = 0).card : ℝ≥0∞) *
          (Fintype.card F : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hpos htop, mul_one]
    _ ≤ ((d : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞) ^ k) * (Fintype.card F : ℝ≥0∞)⁻¹ := by gcongr
    _ = ((d : ℝ≥0∞) / Fintype.card F) * (Fintype.card F : ℝ≥0∞) ^ k := by
        rw [div_eq_mul_inv, mul_assoc, mul_comm ((Fintype.card F : ℝ≥0∞) ^ k), ← mul_assoc]

end Cslib.Interactive.Sumcheck
