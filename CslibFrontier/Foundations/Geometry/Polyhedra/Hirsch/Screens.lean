/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Pins

/-!
# Threshold screening of pin systems

Defines monotone threshold schedules (`Cslib.Polyhedra.Hirsch.Layer.Thresholds`), conditioned pin
laws (`Cslib.Polyhedra.Hirsch.Layer.Pins.cond`), pin-set compatibility (`Pins.Compatible`), and the
screened event (`Pins.Screen`) requiring `¬e x` together with compatibility of `pins.success x`.
Applies `Pins.conditional_tail` across all subsets of a compatible pin set `P` of size at most `K`
to bound the conditional screening-failure probability
(`Cslib.Polyhedra.Hirsch.Layer.Pins.screen_cost`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Thresholds`: positive, monotone threshold sequence satisfying the
  quadratic ratio bound `value j ≤ value (j + 1) ^ 2 * value K` for `j < K`.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.cond`: probability law obtained by conditioning `p` on
  `s ⊆ pins.success`.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.Compatible`, `Cslib.Polyhedra.Hirsch.Layer.Pins.Screen`:
  subsetwise conditional-probability compatibility against a `Thresholds` schedule and the
  screened event `¬e x ∧ Compatible thr e (pins.success x)`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.either`: binary union bound for a finite probability law.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.cond_prob`, `Cslib.Polyhedra.Hirsch.Layer.Pins.passes`:
  identification of `(pins.cond s).prob` with `pins.given`, and downward closure of compatibility
  under `Screen`.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.screen_cost`: given a compatible pin set `P` of size at most
  `K`, the conditional probability of failing `Screen thr e` is at most `(1 + 4 ^ K) * thr.value K`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Screens` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {Ω I : Type*} [Fintype Ω]

open Classical in
/-- Binary union bound: the probability of `e ∨ f` is at most `p.prob e + p.prob f`. -/
theorem Law.either (p : Law Ω) (e f : Ω → Prop) :
    p.prob (fun x => e x ∨ f x) ≤ p.prob e + p.prob f := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x <;> by_cases hf : f x <;> simp [he, hf, p.nonneg]

open Classical in
/-- Positive, monotone sequence of conditional-probability thresholds up to pin-set size `K`
satisfying `value j ≤ value (j + 1) ^ 2 * value K` for `j < K`. -/
structure Thresholds (K : ℕ) where
  /-- Threshold value assigned to pin-set cardinality `j`. -/
  value : ℕ → ℝ
  /-- Every threshold value is strictly positive. -/
  positive : ∀ j, 0 < value j
  /-- Threshold values are monotonically nondecreasing in cardinality. -/
  mono : Monotone value
  /-- Quadratic step ratio bound linking `value j` to `value (j + 1)` and `value K` for `j < K`. -/
  ratio : ∀ j < K, value j ≤ value (j + 1) ^ 2 * value K

namespace Pins

open Law

variable {p : Law Ω} (pins : Pins p I)

open Classical in
/-- Probability law obtained by conditioning `p` on the pin-inclusion event `s ⊆ pins.success`. -/
def cond (s : Finset I) : Law Ω where
  mass x := p.mass x * pins.density s x
  nonneg x :=
    mul_nonneg (p.nonneg x) (mul_nonneg (inv_nonneg.mpr (pins.positive _).le) (ind_nonneg _))
  total := by
    change p.mean (pins.density s) = 1
    unfold density
    rw [mean_scale, mean_ind, pins.prob]
    exact inv_mul_cancel₀ (pins.positive s).ne'

open Classical in
/-- Probabilities under the conditioned law `pins.cond s` agree with `pins.given · s`. -/
@[simp] theorem cond_prob (e : Ω → Prop) (s : Finset I) : (pins.cond s).prob e = pins.given e s :=
  by
  rw [← resolve, ← mean_ind]
  unfold mean
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [cond]; ring

variable {K : ℕ} (thr : Thresholds K) (e : Ω → Prop)

open Classical in
/-- Pin set `P` is compatible with `(thr, e)` if every subset `S ⊆ P` of size at most `K` has
`pins.given e S ≤ thr.value S.card`. -/
def Compatible (P : Finset I) : Prop :=
  ∀ S ⊆ P, S.card ≤ K → pins.given e S ≤ thr.value S.card

open Classical in
/-- Screened good event at outcome `x`: `e x` fails and `pins.success x` is compatible with
`(thr, e)`. -/
def Screen (x : Ω) : Prop := ¬e x ∧ pins.Compatible thr e (pins.success x)

open Classical in
/-- If outcome `x` passes `Screen thr e`, then every subset `P ⊆ pins.success x` is compatible. -/
theorem passes {x : Ω} (hs : pins.Screen thr e x) {P : Finset I} (hp : P ⊆ pins.success x) :
    pins.Compatible thr e P := fun _ hh => hs.2 _ (hh.trans hp)

open Classical in
/-- Screening failure cost: conditioned on any compatible pin set `P` of size at most `K`, the
probability that `Screen thr e` fails is at most `(1 + 4 ^ K) * thr.value K`. -/
theorem screen_cost {P : Finset I} (hk : P.card ≤ K) (hp : pins.Compatible thr e P) :
    pins.given (fun x => ¬pins.Screen thr e x) P ≤ (1 + (4 : ℝ) ^ K) * thr.value K := by
  let T := ↥P.powerset
  let bad := fun (S : T) (x : Ω) => S.val.card < K ∧ ∃ R : Finset I, Disjoint P R ∧ R.card ≤ K ∧
    R ⊆ pins.success x ∧ thr.value (S.val.card + 1) ≤ pins.given e (S.val ∪ R)
  let q := pins.cond P
  have bound : ∀ S, q.prob (bad S) ≤ (2 : ℝ) ^ K * thr.value K := by
    intro S
    have hsub := Finset.mem_powerset.mp S.property
    by_cases hs : S.val.card < K
    swap
    · simp [bad, hs, Law.prob, (thr.positive K).le]
    let u := thr.value (S.val.card + 1)
    have hu := thr.positive (S.val.card + 1)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    have hh := pins.conditional_tail hsub e K hu
    simp only [bad, hs, true_and, q, cond_prob]
    calc
      _ ≤ (2 : ℝ) ^ K * pins.given e S.val := hh
      _ ≤ (2 : ℝ) ^ K * (u ^ 2 * thr.value K) := mul_le_mul_of_nonneg_left
        ((hp S.val hsub hs.le).trans (thr.ratio _ hs)) (by positivity)
      _ = _ := by unfold u; ring
  have cover : ∀ x, ¬pins.Screen thr e x → e x ∨ ∃ S, bad S x := by
    intro x hx
    by_cases he : e x
    · exact .inl he
    right
    have hn : ¬pins.Compatible thr e (pins.success x) := fun h => hx ⟨he, h⟩
    unfold Compatible at hn
    push Not at hn
    obtain ⟨J, hj, hk', hh⟩ := hn
    let S := J ∩ P
    have sub : S ⊆ P := Finset.inter_subset_right
    have proper : S ⊂ J := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun eq => hh.not_ge (hp J (eq ▸ sub) hk')⟩
    have hl := Finset.card_lt_card proper
    have join : S ∪ (J \ P) = J := by
      ext
      simp [S]
    refine ⟨⟨S, Finset.mem_powerset.mpr sub⟩, hl.trans_le hk', J \ P, ?_,
      (Finset.card_le_card Finset.sdiff_subset).trans hk', Finset.sdiff_subset.trans hj, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    · rw [join]
      exact (thr.mono hl).trans hh.le
  have hc : (Fintype.card T : ℝ) ≤ 2 ^ K := by
    simp only [T, Fintype.card_coe, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hk
  have cost : q.prob (fun x => ∃ S, bad S x) ≤ (4 : ℝ) ^ K * thr.value K := by
    calc
      _ ≤ ∑ S, q.prob (bad S) := q.union bad
      _ ≤ ∑ _ : T, (2 : ℝ) ^ K * thr.value K := Finset.sum_le_sum fun i _ => bound i
      _ ≤ 2 ^ K * (2 ^ K * thr.value K) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (thr.positive K).le)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have low : q.prob e ≤ thr.value K := by
    rw [show q = pins.cond P from rfl, cond_prob]
    exact (hp _ Finset.Subset.rfl hk).trans (thr.mono hk)
  rw [← cond_prob]
  exact (q.mono cover).trans ((q.either _ _).trans (by linarith))

end Pins
end Cslib.Polyhedra.Hirsch.Layer
