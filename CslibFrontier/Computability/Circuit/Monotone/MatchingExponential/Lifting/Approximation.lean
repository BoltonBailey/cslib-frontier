/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Averaging
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Density
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Walk
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Property
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.Order.Star.Real

/-!
# Approximating sets by DNFs

For random positions `r`, the liar represents a vector `a` by a random input `encode r a`. Let `S`
be a set of inputs, and let
`F a` be the probability that this input lies in `S`.

* Averaging gives a narrow DNF on which `F` is positive, and which contains every `a` for which `F
a` exceeds a small error.
* Removal deletes a few inputs from `S`, after which `F a` exceeds a threshold `θ` for every `a`
that is still possible.

The threshold does not depend on the length of the tables, so that long enough tables bring the
error below it.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset Cslib.Probability

variable {V A R X Y : Type} [Fintype V] {k : ℕ}

/-- The paper's `S*`: the vectors that some input in `S` represents. -/
def possible (encode : (V → A) → PMF X) (S : Set X) : Set (V → A) := {a |
    ∃ x ∈ (encode a).support, x ∈ S}

/-- The conclusion of Lemma 3.7, for the measure `ν` on the inputs and the budget `δ`: (a) from
every set one can delete a `2⁻ᵛ`
share of the budget, so that for most positions a `k`-DNF lies between what is still possible and
what was possible before;
(b) if no more than the budget is deleted, then for most positions every vector is still possible.
-/
def ApproximableWithin (ρ : PMF R) (encode : R → (V → A) → PMF X) (k : ℕ) (ν : PMF X)
    (δ : ℝ) : Prop :=
  (∀ S : Set X, ∃ S₀ : Set X, (ν.toOuterMeasure S₀).toReal ≤ δ / 2 ^ Fintype.card V ∧
    (ρ.toOuterMeasure {r |
        ¬∃ D, IsDNF k D ∧ possible (encode r) (S \ S₀) ⊆ D ∧ D ⊆ possible (encode r) S}).toReal
        ≤ 2 / 4 ^ Fintype.card V) ∧
  ∀ S₀ : Set X, (ν.toOuterMeasure S₀).toReal ≤ δ →
    (ρ.toOuterMeasure {r | ∃ a, a ∉ possible (encode r) S₀ᶜ}).toReal ≤ 1 / 2 ^ Fintype.card V

/-- The same for some measure and some budget, which play no part in what follows. -/
def Approximable (ρ : PMF R) (encode : R → (V → A) → PMF X) (k : ℕ) : Prop := ∃ ν δ,
    ApproximableWithin ρ encode k ν δ

variable [DecidableEq V]

/-- A conical junta is positive on a DNF, because none of its terms is negative. -/
private theorem IsConicalJunta.isDNF {g : (V → A) → ℝ} (h : IsConicalJunta k g) : IsDNF k {a |
    0 < g a} := by
  obtain ⟨c, nonneg, eq⟩ := h
  intro a (ha : 0 < g a)
  obtain ⟨T, narrow, pos⟩ := exists_ne_zero_of_sum_ne_zero (eq a ▸ ha.ne')
  refine ⟨T, (mem_filter.1 narrow).2, fun a' agrees => ?_⟩
  have same : fixOn T a' = fixOn T a := funext fun u =>
      by by_cases hu : u ∈ T <;> simp [fixOn, hu, agrees u]
  calc 0 < c (fixOn T a') := same ▸ (nonneg _).lt_of_ne' pos
    _ ≤ g a' := eq a' ▸ single_le_sum (f := fun T => c (fixOn T a')) (fun _ _ => nonneg _) narrow

variable [Fintype A] [Nonempty A] [Fintype R] [Fintype Y] {ρ : PMF R} {y : R → (V → A) → Y}
  {μ : PMF Y} {C : Y → PMF X}

/-- **Lemma 3.7.** The conditions (Bounded density), (Removal) and (Conical junta) give the
approximation by DNFs. Here
`y r a` consists of the positions and the true entries, and `C` draws the decoys. -/
theorem approximable_of_conditions {K θ c₁ c₂ : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hc₁ : 0 ≤ c₁) (hc₂ : 0
    ≤ c₂)
    (density : ∀ a, DensityAtMost (K ^ Fintype.card V) (ρ.map (y · a)) μ)
    (removal : HasRemoval μ C c₁ c₂) (threshold : c₁ * θ ^ c₂ ≤ 1 / (4 * Fintype.card A
        * K) ^ Fintype.card V)
    (junta : ∀ S : Set X, NearConicalJunta ρ (fun r a =>
        ((C (y r a)).toOuterMeasure S).toReal) k (θ / 4 ^ Fintype.card V)) :
    ApproximableWithin ρ (fun r a =>
        C (y r a)) k (μ.bind C) (1 / (2 * Fintype.card A * K) ^ Fintype.card V) := by
  have hd : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  -- What is rare under `μ` probably happens for no vector at all.
  have rare {E : Set Y} {b : ℝ} (hb : 0 < b)
      (hE : (μ.toOuterMeasure E).toReal ≤ 1 / (b * Fintype.card A * K) ^ Fintype.card V) :
      (ρ.toOuterMeasure {r | ∃ a, y r a ∈ E}).toReal ≤ 1 / b ^ Fintype.card V := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul ρ univ (fun a => {r | y r a ∈ E})
      (E := {r | ∃ a, y r a ∈ E}) (c := K ^ Fintype.card V * (1 / (b * Fintype.card A * K) ^
        Fintype.card V)) (fun r hr => ?_) fun a _ => ?_).trans_eq ?_
    · obtain ⟨a, ha⟩ := hr
      exact ⟨a, mem_univ a, ha⟩
    · rw [show {r | y r a ∈ E} = (fun r => y r a) ⁻¹' E from rfl,
        ← PMF.toOuterMeasure_map_apply]
      exact ((density a).toOuterMeasure_toReal_le E).trans
        (mul_le_mul_of_nonneg_left hE (pow_nonneg hK.le _))
    rw [card_univ, Fintype.card_fun, Nat.cast_pow, mul_pow, mul_pow]
    field_simp
  refine ⟨fun S => ?_, fun S₀ small => ?_⟩
  · -- Cover the edges between `S` and the choices under which `S` is improbable.
    obtain ⟨S₀, B₀, cover, small⟩ := removal S {y | ((C y).toOuterMeasure S).toReal ≤ θ}
    replace small : ((μ.bind C).toOuterMeasure S₀).toReal + (μ.toOuterMeasure B₀).toReal ≤
        1 / (4 * Fintype.card A * K) ^ Fintype.card V := by
      refine small.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hc₁) threshold)
      refine Real.rpow_le_rpow (PMF.sum_toReal_mul_nonneg _ fun _ _ => ENNReal.toReal_nonneg)
        (PMF.sum_toReal_mul_le_of_support μ fun y _ => ?_) hc₂
      by_cases improbable : ((C y).toOuterMeasure S).toReal ≤ θ
      · exact (PMF.toOuterMeasure_toReal_mono _ fun _ => And.left).trans improbable
      · simp [improbable, hθ.le]
    refine ⟨S₀, ?_, ?_⟩
    · rw [div_div, ← mul_pow, show 2 * Fintype.card A * K * 2 = 4 * Fintype.card A * K by ring]
      linarith [ENNReal.toReal_nonneg (a := μ.toOuterMeasure B₀)]
    -- Most positions avoid the other half of the cover, and have an error below the threshold.
    have avoid := rare (E := {y | y ∈ μ.support → y ∈ B₀}) four_pos <|
      (PMF.toOuterMeasure_toReal_mono_on_support μ (s := {y | y ∈ μ.support → y ∈ B₀}) (t := B₀)
        fun _ hy h => h hy).trans
        (by linarith [ENNReal.toReal_nonneg (a := (μ.bind C).toOuterMeasure S₀)])
    obtain ⟨error, mean, near⟩ := junta S
    have nonneg (r : R) : 0 ≤ error r := by
      obtain ⟨g, -, between⟩ := near r
      linarith [(between (Classical.arbitrary _)).1, (between (Classical.arbitrary _)).2]
    have markov : (ρ.toOuterMeasure {r | θ < error r}).toReal ≤ 1 / 4 ^ Fintype.card V := by
      refine ((PMF.toOuterMeasure_toReal_mono ρ (s := {r | θ < error r})
        (t := {r | θ ≤ error r}) fun r (h : θ < error r) => h.le).trans
        (PMF.toOuterMeasure_toReal_le_tsum_div_of_summable ρ (fun r _ => nonneg r)
          (Summable.of_finite) hθ)).trans ?_
      rw [tsum_fintype, div_le_iff₀ hθ]
      exact mean.trans_eq (by ring)
    refine (PMF.toOuterMeasure_toReal_le_add ρ fun r fails => ?_).trans
      ((add_le_add avoid markov).trans_eq (by ring))
    simp only [Set.mem_ofPred_eq] at fails ⊢
    by_contra! good
    obtain ⟨g, hg, between⟩ := near r
    refine fails ⟨_, hg.isDNF, ?_, fun a ha => ?_⟩
    · rintro a ⟨x, hx, mem, kept⟩
      have probable : θ < ((C (y r a)).toOuterMeasure S).toReal := not_le.1 fun h =>
          (cover _ (good.1 a).1 x hx mem h).elim kept (good.1 a).2
      change 0 < g a
      linarith [(between a).2, good.2]
    · obtain ⟨x, hS, hx⟩ :=
        (PMF.toOuterMeasure_toReal_pos_iff _ _).1 (lt_of_lt_of_le ha (between a).1)
      exact ⟨x, hx, hS⟩
  · refine rare (E := {y | ¬∃ x ∈ (C y).support, x ∈ S₀ᶜ}) two_pos (le_trans ?_ small)
    classical
    rw [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine PMF.expect_mono μ fun y => ?_
    split_ifs with h
    · refine le_of_eq ?_
      rw [eq_comm, ENNReal.toReal_eq_one_iff, PMF.toOuterMeasure_apply_eq_one_iff]
      intro x hx
      by_contra out
      exact h ⟨x, hx, out⟩
    · exact ENNReal.toReal_nonneg

/-- The tables are long enough when each fixed node costs a subcube a factor `1 / tolerance d K N r`
of its weight. Here `d`
is the number of values at a node, `K` bounds the densities, `1 / N` is the exponent of the removal
property, and a fraction
`1 / r` of the values may leak. The number of nodes does not appear. -/
def tolerance (d K N r : ℕ) : ℕ := (8 * d * K) ^ ((N + 1) * r)

theorem tolerance_pos {d K : ℕ} (hd : 0 < d) (hK : 0 < K) (N r : ℕ) : 0 < tolerance d K N r :=
  Nat.pow_pos (Nat.mul_pos (by omega) hK)

/-- If a table of length `J` hides one of `n` values up to `c / J`, then a length of `c n³ T²` meets
the tolerance `T`. -/
theorem long_enough {c n T J : ℕ} (hT : 0 < T) (long : c * n ^ 3 * T ^ 2 ≤ J) :
    0 ≤ (c / J : ℝ) ∧ (n : ℝ) ^ 3 * (c / J) ≤ (T : ℝ)⁻¹ ^ 2 := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have long' : (c * n ^ 3 * T ^ 2 : ℝ) ≤ J := by exact_mod_cast long
  refine ⟨by positivity, ?_⟩
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (div_le_one_of_le₀ long' (Nat.cast_nonneg _))

theorem sqrt_two_pow_mem (v : ℕ) : 0 ≤ √2 ^ v ∧ √2 ^ v ≤ 2 ^ v :=
  ⟨by positivity, pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 (by norm_num)) v⟩

/-- Lemma 3.7 with the threshold `θ = (8 d K) ^ (-N v)`, and with the error that averaging gives.
Because `k` is a constant
fraction of `v`, a constant factor for each fixed node brings the error below the threshold. -/
theorem approximable_of_tolerance [Fintype X] {K N r : ℕ} {c₁ : ℝ} (hK : 1
    ≤ K) (hN : N ≠ 0) (hk : Fintype.card V ≤ r * (k + 1))
    (density : ∀ a, DensityAtMost (K ^ Fintype.card V) (ρ.map (y · a)) μ)
    (removal : HasRemoval μ C c₁ (1 / N)) (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 2 ^ Fintype.card V)
    (junta : ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → NearConicalJunta ρ (fun r a =>
        PMF.expect (C (y r a)) f) k
      ((2 * K) ^ Fintype.card V * (tolerance (Fintype.card A) K N r : ℝ)⁻¹ ^ (k + 1))) :
    Approximable ρ (fun r a => C (y r a)) k := by
  classical
  have hd : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.2 Fintype.card_pos
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 8 * Fintype.card A * K := ⟨_, rfl⟩
  have large : 8 * K ≤ b := by nlinarith
  have b₀ : 0 < b := by linarith
  refine ⟨_, _, approximable_of_conditions (K := K) (θ :=
      (b⁻¹ ^ Fintype.card V) ^ N) (by linarith) (by positivity) hc₁.1
    (by positivity) density removal ?_ fun S => ?_⟩
  · rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hN]
    refine (mul_le_mul_of_nonneg_right hc₁.2 (by positivity)).trans_eq ?_
    rw [← mul_pow, ← one_div_pow, hb]
    congr 1
    ring
  · obtain ⟨error, mean, near⟩ := junta (fun x =>
      if x ∈ S then 1 else 0) fun x => by split_ifs <;> norm_num
    refine ⟨error, mean.trans ?_, by
      simpa only [PMF.toOuterMeasure_toReal_eq_sum_ite, ← PMF.expect.eq_1] using near⟩
    have small : (tolerance (Fintype.card A) K N r : ℝ)⁻¹ ^ (k + 1) ≤ (b⁻¹ ^ Fintype.card V) ^ (N
        + 1) := by
      rw [tolerance]
      push_cast
      rw [← hb, ← inv_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_comm (Fintype.card V)]
      exact pow_le_pow_of_le_one (by
          positivity) (inv_le_one_of_one_le₀ (by linarith)) (Nat.mul_le_mul_left _ hk)
    calc _ ≤ (2 * K) ^ Fintype.card V * (b⁻¹ ^ Fintype.card V) ^ (N + 1) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = (b⁻¹ ^ Fintype.card V) ^ N * (2 * K / b) ^ Fintype.card V := by
          rw [div_eq_mul_inv, mul_pow _ b⁻¹]; ring
      _ ≤ (b⁻¹ ^ Fintype.card V) ^ N * (1 / 4) ^ Fintype.card V :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
            positivity) ((div_le_iff₀ b₀).2 (by linarith)) _) (by positivity)
      _ = _ := by rw [one_div_pow, mul_one_div]

end MonotoneMatching

end Cslib.CryptoNotes
