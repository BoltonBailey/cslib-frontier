/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.MajorityCorrelation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-to-sparsity compression and exponential sparsity lower bound for `MAJORITY_n`

Over every prime-characteristic commutative ring `R` (`CharP R p`, `Fact p.Prime`), compressing
each Boolean monomial via Razborov–Smolensky's `Smolensky.andApprox` turns any `ε`-error,
sparsity-`≤ S` probabilistic polynomial over `{0, 1}` into a deterministic degree-`≤ ℓ * (p - 1)`
polynomial with disagreement fraction at most `ε + S / 2 ^ ℓ`
(`exists_lowDegree_approx_of_probPoly_sparsity`) [Razborov1987], [Smolensky1987].

Combining this generic degree-to-sparsity reduction (`sparsity_ge_of_lowDegree_inapprox`) with
`Smolensky.real_agree_majority_le_of_mem_lowDegree` yields the unconditional `2 ^ Ω(√n / p)`
probabilistic polynomial sparsity lower bound for `majority n` over every field of prime
characteristic `p`, including `p = 2` (`majority_probPoly_sparsity_tradeoff`,
`majority_probPoly_sparsity_exp_lb`).

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_lowDegree_approx_of_probPoly_sparsity`:
  Razborov–Smolensky sparsity-to-degree compression over every prime-characteristic ring.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.sparsity_ge_of_lowDegree_inapprox`: generic
  `Ω(2 ^ ℓ)` sparsity lower bound from degree-`≤ ℓ * (p - 1)` inapproximability.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_exp_lb`: unconditional
  `2 ^ Ω(√n / p)` sparsity lower bound for `majority n` over every prime-characteristic field.

## Implementation notes

* On `{0, 1}` inputs, each `MvPolynomial` monomial collapses to the multilinear indicator
  `BitString.monomial R α.support` (`eval_encodeBits_zero_one`), which is an `AND` over its
  variable support and is approximated by `Smolensky.andApprox` using shared random subsets
  `T : Fin ℓ → Finset (Fin n)`.
* Averaging over `(ω, T)` yields a deterministic low-degree polynomial by pigeonhole
  (`exists_lowDegree_approx_of_probPoly_sparsity`), avoiding any probabilistic-method axioms.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial

section Compression

variable {R : Type*} [CommRing R]

/-- Razborov–Smolensky degree-`ℓ * (p - 1)` approximator of a single Boolean monomial
`monomial R M` using shared random subsets `T : Fin ℓ → Finset (Fin n)`. -/
private def approxMonomial (p : ℕ) {n ℓ : ℕ}
    (T : Fin ℓ → Finset (Fin n)) (M : Finset (Fin n)) (x : BitString n) : R :=
  Smolensky.andApprox p (fun j => T j ∩ M) (fun i => bitVal R (x i))

private theorem approxMonomial_mem_lowDegree (p : ℕ) {n ℓ : ℕ}
    (T : Fin ℓ → Finset (Fin n)) (M : Finset (Fin n)) :
    approxMonomial (R := R) p T M ∈ lowDegree R (Fin n) (ℓ * (p - 1)) := by
  have h := Smolensky.andApprox_comp_mem (R := R) (D := 1) p (fun j => T j ∩ M)
    (v := fun i x => bitVal R (x i)) (fun i => bitVal_mem_lowDegree i)
  rw [mul_one] at h
  exact h

private theorem card_approxMonomial_wrong_mul_le [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n ℓ : ℕ} (M : Finset (Fin n)) (x : BitString n) :
    #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
      approxMonomial (R := R) p T M x ≠ monomial R M x) * 2 ^ ℓ ≤ (2 ^ n) ^ ℓ := by
  let u : Fin n → Bool := fun i => decide (i ∈ M) && !(x i)
  -- Express `approxMonomial` and `monomial` via De Morgan duality in terms of `u`.
  have hsum_eq (S : Finset (Fin n)) :
      ∑ i ∈ S ∩ M, (1 - bitVal R (x i)) = ∑ i ∈ S, bitVal R (u i) := by
    rw [show S ∩ M = S.filter (fun i => i ∈ M) from by ext i; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ M
    · simp only [hi, ↓reduceIte, u, decide_true, Bool.true_and]
      cases x i <;> simp
    · simp [hi, u]
  have happrox_eq (T : Fin ℓ → Finset (Fin n)) :
      approxMonomial (R := R) p T M x = 1 - Smolensky.orApprox p T (fun i => bitVal R (u i)) := by
    simp only [approxMonomial, Smolensky.andApprox, Smolensky.orApprox, hsum_eq]
  have hmon_eq : monomial R M x = 1 - bitVal R (decide (∃ j : Fin n, u j = true)) := by
    rw [monomial_apply]
    by_cases hall : ∀ i ∈ M, x i = true
    · have hno : ¬ ∃ j : Fin n, u j = true := by
        rintro ⟨j, hj⟩
        simp only [u, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj
        exact Bool.false_ne_true (hj.2.symm.trans (hall j hj.1))
      rw [ite_eq_left hall, decide_eq_false hno, bitVal_false, sub_zero]
    · push Not at hall
      obtain ⟨j, hjM, hjx⟩ := hall
      have hex : ∃ j : Fin n, u j = true :=
        ⟨j, by simp only [u, hjM, decide_true, Bool.true_and, Bool.not_eq_true',
          Bool.eq_false_iff.2 hjx]⟩
      rw [ite_eq_right (by push Not; exact ⟨j, hjM, hjx⟩), decide_eq_true hex, bitVal_true,
        sub_self]
  -- Reduce to `Smolensky.card_orApprox_wrong_mul_le`.
  have hfilt_eq :
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        approxMonomial (R := R) p T M x ≠ monomial R M x) =
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        Smolensky.orApprox p T (fun i => bitVal R (u i)) ≠
          bitVal R (decide (∃ j : Fin n, u j = true))) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, happrox_eq, hmon_eq, ne_eq, sub_right_inj]
  rw [hfilt_eq]
  exact Smolensky.card_orApprox_wrong_mul_le u

/-- Evaluating `MvPolynomial` on `{0, 1}` bits collapses every monomial `α` to the multilinear
monomial `monomial R α.support x`. -/
private theorem eval_encodeBits_zero_one {n : ℕ}
    (q : MvPolynomial (Fin n) R) (x : BitString n) :
    MvPolynomial.eval (encodeBits 0 1 x) q =
      ∑ α ∈ q.support, q.coeff α * monomial R α.support x := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α _ => congrArg (q.coeff α * ·) ?_
  unfold BitString.monomial
  refine Finset.prod_congr rfl fun i hi => ?_
  have hpos : α i ≠ 0 := Finsupp.mem_support_iff.1 hi
  simp only [encodeBits, encodeBit_zero_one]
  cases x i with
  | false => simp only [bitVal_false, zero_pow hpos]
  | true => simp only [bitVal_true, one_pow]

private theorem approxPoly_compress_card_le [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} (q : MvPolynomial (Fin n) R)
    (hS : q.support.card ≤ S) (x : BitString n) :
    (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
      (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
        MvPolynomial.eval (encodeBits 0 1 x) q) : ℝ) ≤
      (S : ℝ) / (2 : ℝ) ^ ℓ * ((2 ^ n : ℝ) ^ ℓ) := by
  have hsub :
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
          MvPolynomial.eval (encodeBits 0 1 x) q) ⊆
      q.support.biUnion fun α =>
        univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          approxMonomial (R := R) p T α.support x ≠ monomial R α.support x := by
    intro T hT
    rw [mem_biUnion]
    by_contra hall
    push Not at hall
    apply (mem_filter.1 hT).2
    rw [eval_encodeBits_zero_one]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hnot := hall α hα
    simp only [mem_filter, mem_univ, true_and, not_not] at hnot
    rw [hnot]
  have hnat :
      #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
          MvPolynomial.eval (encodeBits 0 1 x) q) * 2 ^ ℓ ≤ S * (2 ^ n) ^ ℓ :=
    calc _ ≤ (∑ α ∈ q.support, #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              approxMonomial (R := R) p T α.support x ≠ monomial R α.support x)) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ q.support, #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              approxMonomial (R := R) p T α.support x ≠ monomial R α.support x) * 2 ^ ℓ :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ q.support, (2 ^ n) ^ ℓ :=
          Finset.sum_le_sum fun α _ => card_approxMonomial_wrong_mul_le α.support x
      _ = q.support.card * (2 ^ n) ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (2 ^ n) ^ ℓ := Nat.mul_le_mul_right _ hS
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

private theorem approxPoly_sum_bound [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S) (herr : P.ComputesWithError 0 1 f ε) :
    ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n),
        (#(univ.filter fun x : BitString n =>
          (∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x) ≠
            bitVal R (f x)) : ℝ) ≤
      ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
  let Q (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) (x : BitString n) : R :=
    ∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x
  -- Phase 1: For each fixed input `x`, split errors into polynomial error `ε` and compression
  -- error `S / 2^ℓ`.
  have hper_x (x : BitString n) :
      ∑ ω : P.Seed, P.weight ω *
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) ≤
        ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
    have htri (ω : P.Seed) :
        (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) ≤
          (if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
            else ((2 ^ n : ℝ) ^ ℓ)) +
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
            Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)) : ℝ) := by
      by_cases heq : MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x)
      · rw [ite_eq_left heq, zero_add, heq]
      · rw [ite_eq_right heq]
        have hcardR : (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
            Q ω T x ≠ bitVal R (f x)) : ℝ) ≤ ((2 ^ n : ℝ) ^ ℓ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
        linarith [Nat.cast_nonneg (α := ℝ) #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω))]
    calc _ ≤ (∑ ω : P.Seed, P.weight ω *
            if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
            else ((2 ^ n : ℝ) ^ ℓ)) +
          (∑ ω : P.Seed, P.weight ω * (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)) : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun ω _ =>
            (mul_le_mul_of_nonneg_left (htri ω) (P.weight_nonneg ω)).trans_eq (mul_add _ _ _)
      _ ≤ ((2 ^ n : ℝ) ^ ℓ) * ε + ((2 ^ n : ℝ) ^ ℓ) * ((S : ℝ) / (2 : ℝ) ^ ℓ) := by
          refine add_le_add ?_ ?_
          · have heq1 :
                ∑ ω : P.Seed, P.weight ω *
                  (if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
                   else ((2 ^ n : ℝ) ^ ℓ)) =
                  ((2 ^ n : ℝ) ^ ℓ) * P.errorProb 0 1 f x := by
              classical
              rw [ProbPoly.errorProb, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω _ => by
                simp only [encodeBit_zero_one]
                split_ifs <;> ring
            rw [heq1]
            exact mul_le_mul_of_nonneg_left (herr x) (by positivity)
          · calc _ ≤ ∑ ω : P.Seed, P.weight ω * ((S : ℝ) / (2 : ℝ) ^ ℓ * ((2 ^ n : ℝ) ^ ℓ)) :=
                  Finset.sum_le_sum fun ω _ => by
                    by_cases hw0 : P.weight ω = 0
                    · simp [hw0]
                    · exact mul_le_mul_of_nonneg_left
                        (approxPoly_compress_card_le (P.poly ω) (hS ω hw0) x) (P.weight_nonneg ω)
              _ = ((2 ^ n : ℝ) ^ ℓ) * ((S : ℝ) / (2 : ℝ) ^ ℓ) := by
                  rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]
                  ring
      _ = ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by ring
  -- Phase 2: Exchange summation order and sum the per-input bound over all `2^n` inputs.
  calc ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n),
          (#(univ.filter fun x : BitString n => Q ω T x ≠ bitVal R (f x)) : ℝ)
      = ∑ ω : P.Seed, P.weight ω * ∑ x : BitString n,
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) :=
        Finset.sum_congr rfl fun ω _ => by
          simp only [Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
    _ = ∑ x : BitString n, ∑ ω : P.Seed, P.weight ω *
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ ≤ ∑ _x : BitString n, ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) :=
        Finset.sum_le_sum fun x _ => hper_x x
    _ = ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

open Classical in
/-- **Razborov–Smolensky sparsity-to-degree compression over every prime-characteristic ring `R`:**
given any `ε`-error, sparsity-`≤ S` probabilistic polynomial over `R` (`CharP R p`, `p` prime)
computing `f : BitString n → Bool` in the `{0, 1}` basis, for every `ℓ : ℕ` there exists a
deterministic polynomial `Q ∈ BitString.lowDegree R (Fin n) (ℓ * (p - 1))` disagreeing with `f`
on at most `(ε + S / 2 ^ ℓ) * 2 ^ n` inputs. -/
theorem exists_lowDegree_approx_of_probPoly_sparsity
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 f ε) :
    ∃ Q : BitString n → R,
      Q ∈ lowDegree R (Fin n) (ℓ * (p - 1)) ∧
      (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n ≤
        ε + (S : ℝ) / (2 : ℝ) ^ ℓ := by
  let Q (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) (x : BitString n) : R :=
    ∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x
  -- Every compressed polynomial `Q ω T` lies in `lowDegree R (Fin n) (ℓ * (p - 1))`.
  have hQ_mem (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) :
      Q ω T ∈ lowDegree R (Fin n) (ℓ * (p - 1)) := by
    have hfun : Q ω T = ∑ α ∈ (P.poly ω).support,
        (P.poly ω).coeff α • approxMonomial (R := R) p T α.support := by
      funext x
      simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact sum_mem_lowDegree _ fun α _ =>
      Submodule.smul_mem _ _ (approxMonomial_mem_lowDegree p T α.support)
  let totalErr (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) : ℝ :=
    (#(univ.filter fun x : BitString n => Q ω T x ≠ bitVal R (f x)) : ℝ)
  have hsum_bound := approxPoly_sum_bound (p := p) (ℓ := ℓ) P hS herr
  -- Pigeonhole over `(ω, T)` selects a deterministic approximator with error at most the average.
  have hex : ∃ ω : P.Seed, ∃ T : Fin ℓ → Finset (Fin n),
      totalErr ω T ≤ (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
    by_contra hall
    push Not at hall
    have hne_pos : ∃ ω : P.Seed, 0 < P.weight ω := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ ω : P.Seed, P.weight ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hnone ω) (P.weight_nonneg ω)
      linarith [P.sum_weight_eq_one]
    have hcard_T : (Fintype.card (Fin ℓ → Finset (Fin n)) : ℝ) = (2 ^ n : ℝ) ^ ℓ := by
      simp
    have hinner_lt (ω : P.Seed) :
        ((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ)) <
          ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T := by
      calc _ = ∑ _T : Fin ℓ → Finset (Fin n), (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_T]
        _ < ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun T _ => hall ω T
    obtain ⟨ω₀, hω₀⟩ := hne_pos
    have hgt : ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) <
        ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T := by
      calc _ = (∑ ω : P.Seed, P.weight ω) *
              (((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ))) := by
            rw [P.sum_weight_eq_one, one_mul]
            ring
        _ = ∑ ω : P.Seed, P.weight ω *
              (((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ))) := by
            rw [Finset.sum_mul]
        _ < _ := Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hinner_lt ω).le
              (P.weight_nonneg ω)) ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (hinner_lt ω₀) hω₀⟩
    linarith
  obtain ⟨ω₀, T₀, hle⟩ := hex
  refine ⟨Q ω₀ T₀, hQ_mem ω₀ T₀, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  simpa only [totalErr, mul_comm] using hle

open Classical in
/-- **Generic degree-to-sparsity lower bound (`Ω(2 ^ ℓ)` from degree `ℓ * (p - 1)`):** over any
prime-characteristic ring `R` (`CharP R p`, `p` prime), if every degree-`≤ ℓ * (p - 1)` polynomial
agrees with `f` on at most a `γ`-fraction of inputs, then every `ε`-error `{0, 1}`-basis
probabilistic polynomial for `f` of sparsity `≤ S` satisfies `(1 - γ - ε) * 2 ^ ℓ ≤ S`. In
particular, over characteristic `2` (`p - 1 = 1`), degree-`≤ d` inapproximability yields
`(1 - γ - ε) * 2 ^ d ≤ S`. -/
theorem sparsity_ge_of_lowDegree_inapprox
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε γ : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 f ε)
    (hinapprox : ∀ Q : BitString n → R, Q ∈ lowDegree R (Fin n) (ℓ * (p - 1)) →
      (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n ≤ γ) :
    (1 - γ - ε) * (2 : ℝ) ^ ℓ ≤ (S : ℝ) := by
  obtain ⟨Q, hQ_mem, hQ_err⟩ :=
    exists_lowDegree_approx_of_probPoly_sparsity (p := p) (ℓ := ℓ) P hS herr
  have hQ_agree := hinapprox Q hQ_mem
  have htot :
      #(univ.filter fun x : BitString n => Q x = bitVal R (f x)) +
      #(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (p := fun x => Q x = bitVal R (f x))
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have htotR :
      (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n +
      (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n = 1 := by
    rw [← add_div]
    have hsum :
        (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) +
        (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast htot
    rw [hsum, div_self (by positivity)]
  have hdiv : 1 - γ - ε ≤ (S : ℝ) / (2 : ℝ) ^ ℓ := by linarith
  exact (le_div_iff₀ (by positivity)).1 hdiv

end Compression

section Majority

variable {F : Type*} [Field F]

/-- **Sparsity–error tradeoff for `majority n` over every field `F` of prime characteristic `p`**
(all primes `p`, including `p = 2`): chaining `sparsity_ge_of_lowDegree_inapprox` with
`Smolensky.real_agree_majority_le_of_mem_lowDegree` yields
`1 / 2 - ε ≤ (ℓ * (p - 1) + 1) / √(n + 1) + S / 2 ^ ℓ` for every `ℓ : ℕ`. -/
theorem majority_probPoly_sparsity_tradeoff
    {p : ℕ} [Fact p.Prime] [CharP F p] {n S ℓ : ℕ} {ε : ℝ}
    (P : ProbPoly F (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority n) ε) :
    1 / 2 - ε ≤ ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1) + (S : ℝ) / (2 : ℝ) ^ ℓ := by
  classical
  have h := sparsity_ge_of_lowDegree_inapprox (p := p) (ℓ := ℓ) P hS herr
    (γ := 1 / 2 + ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1)) fun Q hQ => by
      have hm := Smolensky.real_agree_majority_le_of_mem_lowDegree hQ
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hm
  have hdiv := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).2 h
  linarith

/-- **Unconditional `2 ^ Ω(√n / p)` probabilistic sparsity lower bound for `majority n` over every
field `F` of prime characteristic `p` (including `p = 2`):** for every `n : ℕ`, every `1 / 4`-error
`{0, 1}`-basis probabilistic polynomial for `majority n` over `F` (of arbitrary degree) has sparsity
`S` satisfying `2 ^ ((Nat.sqrt (n + 1) / 8 - 1) / (p - 1)) ≤ 8 * S`. -/
theorem majority_probPoly_sparsity_exp_lb
    {p : ℕ} [Fact p.Prime] [CharP F p] {n S : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 4)
    (P : ProbPoly F (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority n) ε) :
    2 ^ ((Nat.sqrt (n + 1) / 8 - 1) / (p - 1)) ≤ 8 * S := by
  classical
  by_cases hn : 63 ≤ n
  · -- Large regime (`63 ≤ n`): choose `ℓ = (⌊√(n + 1)⌋ / 8 - 1) / (p - 1)` in the tradeoff.
    set ℓ : ℕ := (Nat.sqrt (n + 1) / 8 - 1) / (p - 1)
    have htrade := majority_probPoly_sparsity_tradeoff (p := p) (ℓ := ℓ) P hS herr
    have hsq_ge8 : 8 ≤ Nat.sqrt (n + 1) := by
      rw [Nat.le_sqrt]
      omega
    have hmul_le : ℓ * (p - 1) + 1 ≤ Nat.sqrt (n + 1) / 8 := by
      have h1 : ℓ * (p - 1) ≤ Nat.sqrt (n + 1) / 8 - 1 := Nat.div_mul_le_self _ _
      omega
    have hsqrt_le : (Nat.sqrt (n + 1) : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le (n + 1)
    have hfrac_le : ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 8 := by
      have hsqrt_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      rw [div_le_iff₀ hsqrt_pos]
      have hnat8 : 8 * (ℓ * (p - 1) + 1) ≤ Nat.sqrt (n + 1) := by
        calc 8 * (ℓ * (p - 1) + 1) ≤ 8 * (Nat.sqrt (n + 1) / 8) := Nat.mul_le_mul_left 8 hmul_le
          _ ≤ Nat.sqrt (n + 1) := Nat.mul_div_le _ _
      cast_linarith [hnat8, hsqrt_le]
    have hS_real : (2 : ℝ) ^ ℓ ≤ 8 * (S : ℝ) := by
      have h1 : (1 / 8 : ℝ) ≤ (S : ℝ) / (2 : ℝ) ^ ℓ := by linarith
      have h2 := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).1 h1
      linarith
    exact_mod_cast hS_real
  · -- Small regime (`n < 63`): the exponent is `0`, so it suffices to rule out `S = 0`.
    have hsq_lt : Nat.sqrt (n + 1) < 8 := Nat.sqrt_lt.2 (by omega)
    have hexp0 : (Nat.sqrt (n + 1) / 8 - 1) / (p - 1) = 0 := by
      have hdiv0 : Nat.sqrt (n + 1) / 8 = 0 := Nat.div_eq_of_lt hsq_lt
      rw [hdiv0, Nat.zero_sub, Nat.zero_div]
    rw [hexp0, pow_zero]
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · exfalso
      have hmaj : majority n (fun _ => true) = true := by
        unfold majority threshold BitString.weight
        simp only [decide_eq_true_eq, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        omega
      have herr1 : P.errorProb 0 1 (majority n) (fun _ => true) = 1 := by
        rw [ProbPoly.errorProb, hmaj, encodeBit_true, ← P.sum_weight_eq_one]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hw : P.weight ω = 0
        · split_ifs <;> simp [hw]
        · have hsupp : (P.poly ω).support = ∅ :=
            Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hS ω hw))
          have hp0 : P.poly ω = 0 := MvPolynomial.support_eq_empty.1 hsupp
          rw [hp0, map_zero, ite_eq_right zero_ne_one]
      linarith [herr (fun _ => true)]
    · omega

end Majority

end Cslib.Circuits.Boolean.ProbabilisticPoly
