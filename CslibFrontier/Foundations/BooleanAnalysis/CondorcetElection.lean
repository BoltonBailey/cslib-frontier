/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.BooleanAnalysis.DegreeOneWeight
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutKalaiNaor
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSampling

/-!
# Condorcet elections and Kalai's proof of Arrow's Theorem

A *3-candidate Condorcet election* using a 2-candidate voting rule `f : (ι → Bool) → Bool` runs
the three pairwise elections `0` vs. `1`, `1` vs. `2` and `2` vs. `0` among the candidates
`Fin 3` [O'Donnell, Section 2.5][ODonnell2014]. Each voter `i` ranks the candidates by a
permutation `π i : Equiv.Perm (Fin 3)`, read as the position of each candidate, `0` at the top.
In the election of `c` against `c + 1` (addition in `Fin 3`), voter `i` votes `true` when ranking
`c` above `c + 1` (`BitString.condorcetVotes`), and society elects `c` when `f` returns `true`
on these votes. A candidate is a *Condorcet winner* when it wins both pairwise elections in which
it takes part (`BitString.IsCondorcetWinner`) [O'Donnell, Definition 2.55][ODonnell2014]. The
probability of a Condorcet winner under the *impartial culture assumption*, where every voter
independently picks one of the six rankings uniformly at random, is
`BitString.condorcetWinnerProb f`.

**Kalai's formula** (`BitString.condorcetWinnerProb_eq`) [O'Donnell, Theorem 2.56][ODonnell2014]:
reading `f` as signs `F = signVal ∘ f`, the probability of a Condorcet winner is
`3/4 - 3/4 Stab_{-1/3}[F]`. There is a Condorcet winner exactly when the three outcomes are not
all equal, and the not-all-equal predicate has Fourier expansion
`3/4 - 1/4 (w₁ w₂ + w₁ w₃ + w₂ w₃)`. The votes of different voters in two of the elections form
pairs of strings whose coordinate pairs are independent, with mean-zero signs of correlation
`-1/3`, so each of the three correlations is `Stab_{-1/3}[F]`
(`BitString.expect_mul_comp_eq_noiseStability`).

Arrow's Theorem follows (`BitString.exists_eq_of_forall_exists_isCondorcetWinner`): if there is
always a Condorcet winner, then `Stab_{-1/3}[F] = -1/3`, so `f` is a literal `x ↦ b ⊕ x_i`
(`BitString.noiseStability_signVal_eq_iff_of_neg`), and unanimity forces the dictator `x ↦ x_i`.
Arrow's Theorem also allows a different unanimous rule in each election: if there is always a
Condorcet winner, the three rules agree (`BitString.eq_of_forall_exists_isCondorcetWinner`), so they
are one dictator (`BitString.exists_forall_eq_of_forall_exists_isCondorcetWinner`)
[O'Donnell, Exercise 2.51(a)][ODonnell2014]; `BitString.IsCondorcetWinner` takes one rule per
election, and the book's election using `f` is `fun _ => f`.
The same formula bounds the probability by `7/9 + 2/9 W^1[F]`
(`BitString.condorcetWinnerProb_le`) [O'Donnell, Corollary 2.59][ODonnell2014]. With the
Friedgut–Kalai–Naor theorem this gives the robust version: if the probability is at least
`1 - ε`, then `f` is `14409/2 · ε`-close to a dictator or a negated dictator
(`BitString.exists_hammingDist_xor_div_le_of_le_condorcetWinnerProb`)
[O'Donnell, Corollary 2.60][ODonnell2014].

## Main definitions

* `Cslib.BitString.condorcetVotes`: the votes in the election of candidate `c` against `c + 1`.
* `Cslib.BitString.IsCondorcetWinner`: a candidate wins both of its pairwise elections.
* `Cslib.BitString.condorcetWinnerProb`: the probability of a Condorcet winner under impartial
  culture.

## Main results

* `Cslib.BitString.condorcetWinnerProb_eq`: Kalai's formula, Theorem 2.56.
* `Cslib.BitString.exists_eq_of_forall_exists_isCondorcetWinner`: Arrow's Theorem, by Kalai's
  proof.
* `Cslib.BitString.condorcetWinnerProb_le`: Corollary 2.59.
* `Cslib.BitString.exists_hammingDist_xor_div_le_of_le_condorcetWinnerProb`: Corollary 2.60, with
  the explicit constant `14409/2`.
* `Cslib.BitString.eq_of_forall_exists_isCondorcetWinner`,
  `Cslib.BitString.exists_forall_eq_of_forall_exists_isCondorcetWinner`: Exercise 2.51(a), Arrow's
  Theorem for three different unanimous rules.

## Usage

Open `Cslib.BitString`. Rankings are permutations rather than
`Cslib.GameTheory.SocialChoice.Ranking`, a bundled strict order with no `Fintype` instance, so
that the impartial culture is the uniform expectation `𝔼 π : ι → Equiv.Perm (Fin 3)`. The book's
`+1` is `true` throughout: a vote `true` in the election of `c` against `c + 1` is a vote for `c`,
and the book's unanimity, `f(1, …, 1) = 1` and `f(-1, …, -1) = -1`, is
`f (fun _ => true) = true` and `f (fun _ => false) = false`. Arrow's Theorem uses only the first
half. Both the probability and
`Stab_{-1/3}[F]` are unchanged by negating `f`, so the sign convention of `signVal`
(`false ↦ 1`) does not matter. The book states Corollary 2.60 for probability exactly `1 - ε` and
closeness `O(ε)`; here the hypothesis is `1 - ε ≤ condorcetWinnerProb f`, and the constant is the
FKN constant `1601` of `BitString.exists_hammingDist_xor_div_le_of_le_levelWeight_one` times
`9/2`. Guilbaud's formula and Theorem 2.57, which also need the limit of `Stab_ρ[Maj_n]`
(Theorem 2.45), are in `CslibFrontier.Foundations.BooleanAnalysis.CondorcetLimits`.

The checked clients in
[CslibFrontierTests/BooleanAnalysisCondorcetElection.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysisCondorcetElection.lean)
show that a dictator always gives a Condorcet winner, so Arrow's hypotheses can hold together,
and compute the probability `17/18` for the majority of three voters
[O'Donnell, Exercise 2.50][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 2.5.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

section Definitions

variable {ι : Type*}

/-- The votes in the pairwise election of candidate `c` against candidate `c + 1` of a
3-candidate Condorcet election: voter `i`, whose ranking `π i` gives the position of each
candidate (`0` at the top), votes `true`, for `c`, when ranking `c` above `c + 1`
[O'Donnell, Section 2.5][ODonnell2014]. -/
@[expose] def condorcetVotes (π : ι → Equiv.Perm (Fin 3)) (c : Fin 3) (i : ι) : Bool :=
  decide (π i c < π i (c + 1))

/-- Candidate `c` is a **Condorcet winner** of the 3-candidate Condorcet election that decides the
election of each `d` against `d + 1` by the voting rule `F d`, on the rankings `π`: it wins both
pairwise elections in which it takes part, the election of `c` against `c + 1`, where `F c`
returning `true` elects `c`, and that of `c - 1` against `c`, where `F (c - 1)` returning `false`
elects `c` [O'Donnell, Definition 2.55 and Exercise 2.51][ODonnell2014]. The book's election
using one rule `f` is `F = fun _ => f`. -/
@[expose] def IsCondorcetWinner (F : Fin 3 → (ι → Bool) → Bool) (π : ι → Equiv.Perm (Fin 3))
    (c : Fin 3) : Prop :=
  F c (condorcetVotes π c) = true ∧ F (c - 1) (condorcetVotes π (c - 1)) = false

instance (F : Fin 3 → (ι → Bool) → Bool) (π : ι → Equiv.Perm (Fin 3)) (c : Fin 3) :
    Decidable (IsCondorcetWinner F π c) :=
  instDecidableAnd

end Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of a Condorcet winner in the 3-candidate Condorcet election using the voting
rule `f`, under the *impartial culture assumption*: every voter independently ranks the
candidates by one of the six permutations, uniformly at random
[O'Donnell, Section 2.5][ODonnell2014]. -/
@[expose] noncomputable def condorcetWinnerProb (f : (ι → Bool) → Bool) : ℝ :=
  𝔼 π : ι → Equiv.Perm (Fin 3), if ∃ c, IsCondorcetWinner (fun _ => f) π c then 1 else 0

/-! ### Pairwise vote correlations -/

/-- In the elections of `c` and of `d` against their successors, for `c ≠ d`, a uniformly random
ranking votes with mean-zero signs of correlation `-1/3`, and the votes of the electorate correlate
`F` with itself by `Stab_{-1/3}[F]`. -/
private theorem expect_mul_condorcetVotes {c d : Fin 3} (hcd : c ≠ d) (F : (ι → Bool) → ℝ) :
    𝔼 π : ι → Equiv.Perm (Fin 3), F (condorcetVotes π c) * F (condorcetVotes π d) =
      noiseStability (-1 / 3) F := by
  have hsign (b : Bool) : signVal b = ((if b then -1 else 1 : ℤ) : ℝ) := by cases b <;> simp
  have hmean (e : Fin 3) :
      𝔼 σ : Equiv.Perm (Fin 3), signVal (decide (σ e < σ (e + 1))) = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, hsign, ← Int.cast_sum, decide_eq_true_eq,
      (by decide : ∀ e : Fin 3,
        ∑ σ : Equiv.Perm (Fin 3), (if σ e < σ (e + 1) then -1 else 1 : ℤ) = 0) e,
      Int.cast_zero, zero_div]
  refine expect_mul_comp_eq_noiseStability (fun σ : Equiv.Perm (Fin 3) => decide (σ c < σ (c + 1)))
    (fun σ => decide (σ d < σ (d + 1))) (hmean c) (hmean d) ?_ F
  have hcorr : ∑ σ : Equiv.Perm (Fin 3), (if σ c < σ (c + 1) then -1 else 1 : ℤ) *
      (if σ d < σ (d + 1) then -1 else 1 : ℤ) = -2 :=
    (by decide : ∀ c d : Fin 3, c ≠ d → ∑ σ : Equiv.Perm (Fin 3),
      (if σ c < σ (c + 1) then -1 else 1 : ℤ) * (if σ d < σ (d + 1) then -1 else 1 : ℤ) = -2)
      c d hcd
  simp only [Fintype.expect_eq_sum_div_card, hsign, ← Int.cast_mul, ← Int.cast_sum,
    decide_eq_true_eq, hcorr, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-! ### Kalai's formula and its consequences -/

/-- **Kalai's formula** [O'Donnell, Theorem 2.56][ODonnell2014]: in a 3-candidate Condorcet
election using `f`, under the impartial culture assumption, the probability of a Condorcet winner
is `3/4 - 3/4 Stab_{-1/3}[F]`, for `f` read as signs `F = signVal ∘ f`. -/
theorem condorcetWinnerProb_eq (f : (ι → Bool) → Bool) :
    condorcetWinnerProb f = 3 / 4 - 3 / 4 * noiseStability (-1 / 3) (fun x => signVal (f x)) := by
  have hite (π : ι → Equiv.Perm (Fin 3)) :
      (if ∃ c, IsCondorcetWinner (fun _ => f) π c then (1 : ℝ) else 0) =
        3 / 4 - 1 / 4 *
          (signVal (f (condorcetVotes π 0)) * signVal (f (condorcetVotes π 1)) +
            signVal (f (condorcetVotes π 0)) * signVal (f (condorcetVotes π 2)) +
            signVal (f (condorcetVotes π 1)) * signVal (f (condorcetVotes π 2))) := by
    have hex : (∃ c, IsCondorcetWinner (fun _ => f) π c) ↔
        IsCondorcetWinner (fun _ => f) π 0 ∨ IsCondorcetWinner (fun _ => f) π 1 ∨
          IsCondorcetWinner (fun _ => f) π 2 :=
      ⟨fun ⟨c, hc⟩ => by fin_cases c <;> simp_all, by rintro (h | h | h) <;> exact ⟨_, h⟩⟩
    rw [if_congr hex rfl rfl]
    simp only [IsCondorcetWinner, show (0 : Fin 3) - 1 = 2 by decide,
      show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide]
    cases f (condorcetVotes π 0) <;> cases f (condorcetVotes π 1) <;>
      cases f (condorcetVotes π 2) <;> norm_num
  simp only [condorcetWinnerProb, hite, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    Fintype.expect_const,
    expect_mul_condorcetVotes (by decide : (0 : Fin 3) ≠ 1) (fun x => signVal (f x)),
    expect_mul_condorcetVotes (by decide : (0 : Fin 3) ≠ 2) (fun x => signVal (f x)),
    expect_mul_condorcetVotes (by decide : (1 : Fin 3) ≠ 2) (fun x => signVal (f x))]
  ring

/-- **Arrow's Theorem**, by Kalai's proof [O'Donnell, Section 2.5][ODonnell2014]: if a voting rule
`f` always gives a Condorcet winner in a 3-candidate Condorcet election and elects the first
candidate when every voter votes for it, then `f` is a dictator, `f x = x_i` for some voter `i`.
By Kalai's formula the hypothesis makes `Stab_{-1/3}[F] = -1/3`, so all the Fourier weight of `F`
is at degree one and `f` is a dictator or a negated dictator; the vote at the all-`true` profile
excludes the negated dictators. The book assumes unanimity, `f (fun _ => true) = true` and
`f (fun _ => false) = false`; only the first half is needed. -/
theorem exists_eq_of_forall_exists_isCondorcetWinner {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} (htrue : f (fun _ => true) = true)
    (h : ∀ π, ∃ c, IsCondorcetWinner (fun _ => f) π c) : ∃ i, f = fun x => x i := by
  cases nonempty_fintype ι
  classical
  have hstab : noiseStability (-1 / 3) (fun x => signVal (f x)) = -1 / 3 := by
    linarith [condorcetWinnerProb_eq f,
      show condorcetWinnerProb f = 1 by simp [condorcetWinnerProb, h]]
  obtain ⟨i, b, rfl⟩ := (noiseStability_signVal_eq_iff_of_neg (by norm_num) (by norm_num) f).1 hstab
  exact ⟨i, by cases b <;> simp_all⟩

/-! ### Three different voting rules -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Unanimous rules that always give a Condorcet winner agree** [O'Donnell, Exercise 2.51(a)]
[ODonnell2014]: if the three pairwise elections are decided by unanimous voting rules `F 0`, `F 1`
and `F 2` and there is always a Condorcet winner, then `F 0 = F 1 = F 2`. Following the book's
hint, the votes `x`, `¬x` and the constant `F c x` in the elections `c`, `c + 1` and `c + 2` are
cast by some electorate, which forces `F (c + 1) (¬x) = ¬F c x`; going around the three elections
gives the claim. -/
theorem eq_of_forall_exists_isCondorcetWinner {F : Fin 3 → (ι → Bool) → Bool}
    (htrue : ∀ c, F c (fun _ => true) = true) (hfalse : ∀ c, F c (fun _ => false) = false)
    (h : ∀ π, ∃ c, IsCondorcetWinner F π c) (c : Fin 3) : F c = F 0 := by
  have hσ : ∀ (d : Fin 3) (a b : Bool), ∃ σ : Equiv.Perm (Fin 3),
      decide (σ d < σ (d + 1)) = a ∧ decide (σ (d + 1) < σ (d + 1 + 1)) = !a ∧
        decide (σ (d + 2) < σ (d + 2 + 1)) = b := by
    decide
  have hR (d : Fin 3) (x : ι → Bool) : F (d + 1) (fun i => !x i) = !F d x := by
    choose π hπ using fun i => hσ d (x i) (F d x)
    obtain ⟨w, hw1, hw2⟩ := h π
    by_contra hne
    have hall (e : Fin 3) : F e (condorcetVotes π e) = F d x := by
      rcases (by decide : ∀ d e : Fin 3, d = e ∨ d + 1 = e ∨ d + 2 = e) d e with
        rfl | rfl | rfl
      · rw [show condorcetVotes π d = x from funext fun i => (hπ i).1]
      · rw [show condorcetVotes π (d + 1) = fun i => !x i from funext fun i => (hπ i).2.1]
        cases h1 : F (d + 1) (fun i => !x i) <;> cases h2 : F d x <;> simp_all
      · rw [show condorcetVotes π (d + 2) = fun _ => F d x from funext fun i => (hπ i).2.2]
        cases F d x <;> simp [htrue, hfalse]
    rw [hall w] at hw1
    rw [hall (w - 1)] at hw2
    exact Bool.false_ne_true (hw2.symm.trans hw1)
  have hstep (d : Fin 3) : F (d + 1 + 1) = F d := funext fun x => by
    simpa only [Bool.not_not] using (hR (d + 1) (fun i => !x i)).trans (congrArg (!·) (hR d x))
  fin_cases c
  exacts [rfl, (hstep 2).trans (hstep 0), hstep 0]

/-- **Arrow's Theorem for three voting rules** [O'Donnell, Exercise 2.51(a)][ODonnell2014]: if the
three pairwise elections are decided by unanimous voting rules and there is always a Condorcet
winner, then all three rules are the same dictator `x ↦ x_i`. -/
theorem exists_forall_eq_of_forall_exists_isCondorcetWinner {ι : Type*} [Finite ι]
    {F : Fin 3 → (ι → Bool) → Bool}
    (htrue : ∀ c, F c (fun _ => true) = true) (hfalse : ∀ c, F c (fun _ => false) = false)
    (h : ∀ π, ∃ c, IsCondorcetWinner F π c) : ∃ i, ∀ c, F c = fun x => x i := by
  have hF := eq_of_forall_exists_isCondorcetWinner htrue hfalse h
  have hF' : F = fun _ => F 0 := funext hF
  obtain ⟨i, hi⟩ := exists_eq_of_forall_exists_isCondorcetWinner (htrue 0) (hF' ▸ h)
  exact ⟨i, fun c => (hF c).trans hi⟩

/-- **The probability of a Condorcet winner and the degree-one weight**
[O'Donnell, Corollary 2.59][ODonnell2014]: in a 3-candidate Condorcet election using `f`, the
probability of a Condorcet winner is at most `7/9 + 2/9 W^1[F]`, for `f` read as signs
`F = signVal ∘ f`. -/
theorem condorcetWinnerProb_le (f : (ι → Bool) → Bool) :
    condorcetWinnerProb f ≤ 7 / 9 + 2 / 9 * levelWeight 1 (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hpow (k : ℕ) : (if k = 1 then -1 / 3 else -1 / 27 : ℝ) ≤ (-1 / 3) ^ k := by
    match k with
    | 0 | 1 | 2 => norm_num
    | k + 3 =>
      have hle : |(-1 / 3 : ℝ) ^ (k + 3)| ≤ 1 / 27 := by
        rw [abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ k + 3)).trans_eq
          (by norm_num)
      rw [ite_eq_right (by omega)]
      linarith [neg_abs_le ((-1 / 3 : ℝ) ^ (k + 3))]
  have hstab : -1 / 27 * ∑ S, fourierCoeff F S ^ 2 - 8 / 27 * levelWeight 1 F ≤
      noiseStability (-1 / 3) F := by
    rw [noiseStability_eq_sum, levelWeight, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun S _ => ?_
    have := mul_le_mul_of_nonneg_right (hpow #S) (sq_nonneg (fourierCoeff F S))
    split_ifs at this ⊢ <;> linarith
  rw [sum_fourierCoeff_sq_signVal] at hstab
  rw [condorcetWinnerProb_eq]
  linarith

/-- **Robust Arrow's Theorem** [O'Donnell, Corollary 2.60][ODonnell2014]: if a 3-candidate
Condorcet election using `f` has a Condorcet winner with probability at least `1 - ε`, then `f` is
`14409/2 · ε`-close to a dictator or a negated dictator: for some voter `i` and bit `b`,
`f x = b ⊕ x_i` except on a fraction at most `14409/2 · ε` of the inputs. Corollary 2.59 gives
`W^1[F] ≥ 1 - 9/2 ε`, and the Friedgut–Kalai–Naor theorem
(`BitString.exists_hammingDist_xor_div_le_of_le_levelWeight_one`, constant `1601`) concludes. The
book states the closeness as `O(ε)`. -/
theorem exists_hammingDist_xor_div_le_of_le_condorcetWinnerProb [Nonempty ι]
    {f : (ι → Bool) → Bool} {ε : ℝ} (h : 1 - ε ≤ condorcetWinnerProb f) :
    ∃ (i : ι) (b : Bool),
      (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤ 14409 / 2 * ε := by
  obtain ⟨i, b, hib⟩ := exists_hammingDist_xor_div_le_of_le_levelWeight_one (f := f)
    (δ := 9 / 2 * ε) (by linarith [condorcetWinnerProb_le f])
  exact ⟨i, b, hib.trans_eq (by ring)⟩

end Cslib.BitString
