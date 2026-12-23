/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Probability.Renyi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLoss
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Advanced composition

`k` adaptively chosen `(ε, δ)`-differentially private mechanisms are together
`(√(2k ln (1/δ')) ε + k ε (e^ε - 1), k δ + δ')`-private for every `δ' ∈ (0, 1]`
(`DifferentiallyPrivate.advancedComposition`) [DworkRoth2014, Theorem 3.20]. For small `ε` the
privacy loss grows like `√k ε` instead of the `k ε` of basic composition
(`DifferentiallyPrivate.adaptiveComposition`).

The source proves the theorem through the KL divergence bound `ε (e^ε - 1)` and Azuma's
inequality. Here the proof replaces each round by `ε`-close sub-probability kernels scaled to
retained mass `1 - δ i` (`Cslib.Probability.PMF.exists_subprob_of_hockeyStick_le`), bounds the
Rényi power-ratio moment of the privacy loss in each round (`renyiMoment_le_exp`), multiplies the
bounds along the transcript (`renyiMoment_transcriptWeight_le`) while tracking the surviving
transcript weight `∏ i < k, (1 - δ i)` (`prod_le_tsum_transcriptWeight`), and applies Markov's
inequality (`Probability.tsum_tsub_le_renyiMoment`). This gives the sharper linear term
`k ε tanh (ε / 2) = k ε (e^ε - 1) / (e^ε + 1)` in place of `k ε (e^ε - 1)` together with the
multiplicative failure probability `1 - (∏ i < k, (1 - δ i)) (1 - δ')`
(`DifferentiallyPrivate.advancedComposition_sqrt_prod`), the common-`ε` specialization of the third
bound of [KairouzOhViswanath2017, Theorem 3.5] (and the third bound of
[KairouzOhViswanath2017, Theorem 3.4] for constant `δ`). Their proof also bounds a moment
generating function, after reducing to an extremal pair of four-point distributions. Weakening the
survival product by a union bound yields the additive-failure corollary
`DifferentiallyPrivate.advancedComposition_sqrt` (`k δ + δ'`), and `tanh (ε / 2) ≤ e^ε - 1` then
gives `DifferentiallyPrivate.advancedComposition`.

The adaptive adversary of the source's composition experiment [DworkRoth2014, Definition 3.7],
which chooses in every round two adjacent inputs and a private mechanism from its coins and the
previous outputs, is covered by `DifferentiallyPrivate.advancedComposition_experiment`; the view
consists of the adversary's coins and all outputs, as in the source.

Both [DworkRoth2014] and [KairouzOhViswanath2017, Theorems 3.4–3.5] allow `δ' = 0` (reading
`ln (1/0) = ∞`). Lean's `Real.log` has `Real.log (1 / 0) = 0` and `Real.sqrt` returns `0` on
negative arguments (`ln (1 / δ') < 0` when `δ' > 1`), so the statements here assume `0 < δ' ≤ 1`
(and `0 < δ' < 1`, `0 < k` in `advancedComposition_of_target`, where `√(2k ln (1/δ'))` appears in
the denominator), while including the endpoints `ε = 0`, `k = 0`, `δ' = 1`, and arbitrary
`δ i : ℝ≥0∞` (clipped via `1 - δ i = 0` when `δ i ≥ 1`).

## Main definitions

* `Cslib.Privacy.transcriptWeight`: the weight of a transcript under a sub-probability kernel.

## Main results

* `Cslib.Privacy.prod_le_tsum_transcriptWeight`: round-dependent lower bound on the total
  transcript weight of a kernel.
* `Cslib.Privacy.hockeyStick_adaptiveComposition_le_prod`: one-pair slack formulation with
  round-dependent survival factors corresponding to the common-`ε` specialization of
  [KairouzOhViswanath2017, Theorem 3.5] (and Theorem 3.4 for constant `δ`).
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_sqrt_prod`: common-`ε` specialization of
  the third bound of [KairouzOhViswanath2017, Theorem 3.5] (and Theorem 3.4 for constant `δ`), with
  failure probability `1 - (∏ i < k, (1 - δ i)) (1 - δ')`.
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition`: [DworkRoth2014, Theorem 3.20].
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_sqrt`: the additive-failure corollary
  (`k δ + δ'`) of `advancedComposition_sqrt_prod` for constant `δ`.
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_tanh`: the form with a free slack
  parameter `a`, privacy `(k ε tanh (ε / 2) + a ε, exp (-a² / (2k)) + k δ)`.
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_experiment`: the composition
  experiment against an adaptive, randomized adversary.
* `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target`: the per-round parameter
  of [DworkRoth2014, Corollary 3.21].
* `Cslib.Privacy.adaptiveComposition_toOuterMeasure_le`: the bound for one pair of inputs.

## References

* [DworkRoth2014]
* [KairouzOhViswanath2017]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v

section Transcript

variable {R : Type u}

/-- The weight of a transcript `l` (most recent output first) after `k` rounds of the kernel
`K`: the product of `K history r` over the rounds, and `0` unless `l` has length `k`. For a
probability kernel `K history = M history x` this is the mass function of
`adaptiveComposition M k x` (`adaptiveComposition_apply`). -/
noncomputable def transcriptWeight (K : List R → R → ℝ≥0∞) : ℕ → List R → ℝ≥0∞
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | k + 1, r :: h => transcriptWeight K k h * K h r

theorem transcriptWeight_ne_top {K : List R → R → ℝ≥0∞} (hK : ∀ h r, K h r ≠ ⊤) :
    ∀ k l, transcriptWeight K k l ≠ ⊤
  | 0, [] => ENNReal.one_ne_top
  | 0, _ :: _ => ENNReal.zero_ne_top
  | _ + 1, [] => ENNReal.zero_ne_top
  | k + 1, r :: h => ENNReal.mul_ne_top (transcriptWeight_ne_top hK k h) (hK h r)

private theorem tsum_list_eq_tsum_tsum_cons (f : List R → ℝ≥0∞) (hf : f [] = 0) :
    ∑' l, f l = ∑' h, ∑' r, f (r :: h) := by
  have hsupp : Function.support f ⊆ Set.range (fun p : R × List R => p.1 :: p.2) := by
    intro l hl
    cases l with
    | nil => exact absurd hf hl
    | cons r h => exact ⟨(r, h), rfl⟩
  rw [← (show Function.Injective (fun p : R × List R => p.1 :: p.2) from
    fun p q hpq => Prod.ext (List.cons.inj hpq).1 (List.cons.inj hpq).2).tsum_eq hsupp]
  refine (tsum_prod (f := fun r h => f (r :: h))).trans ?_
  rw [tsum_comm]

/-- The order-`α` Rényi moment of `k + 1` rounds, conditioned on the first `k`. -/
theorem renyiMoment_transcriptWeight_succ {K L : List R → R → ℝ≥0∞} (hL : ∀ h r, L h r ≠ ⊤)
    {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
    Probability.renyiMoment α (transcriptWeight K (k + 1)) (transcriptWeight L (k + 1)) =
      ∑' h, transcriptWeight K k h * (transcriptWeight K k h / transcriptWeight L k h) ^ (α - 1) *
        Probability.renyiMoment α (K h) (L h) := by
  have hinj : Function.Injective (fun p : List R × R => p.2 :: p.1) :=
    fun p q hpq => Prod.ext (List.cons.inj hpq).2 (List.cons.inj hpq).1
  rw [Probability.renyiMoment_comp_of_injective hinj α (fun l hl => by
    cases l with
    | nil => rfl
    | cons r h => exact absurd ⟨(h, r), rfl⟩ hl)]
  exact Probability.renyiMoment_mul_prod hα (transcriptWeight_ne_top hL k) hL

/-- Transcript weights vanish outside the prescribed round. -/
private theorem transcriptWeight_eq_zero_of_length_ne (K : List R → R → ℝ≥0∞) :
    ∀ k (l : List R), l.length ≠ k → transcriptWeight K k l = 0
  | 0, [], h => (h rfl).elim
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, r :: h, hne => by
    rw [transcriptWeight, transcriptWeight_eq_zero_of_length_ne K k h
      (fun he => hne (congrArg Nat.succ he)), zero_mul]

/-- If every round `i < k` has order-`α` Rényi moment at most `B i`, then `k` rounds have moment
at most `∏ i < k, B i`. -/
private theorem renyiMoment_transcriptWeight_le_prod {K L : List R → R → ℝ≥0∞}
    (hL : ∀ h r, L h r ≠ ⊤) {α : ℝ} (hα : 1 ≤ α) {B : ℕ → ℝ≥0∞} (k : ℕ)
    (hB : ∀ h, h.length < k → Probability.renyiMoment α (K h) (L h) ≤ B h.length) :
    Probability.renyiMoment α (transcriptWeight K k) (transcriptWeight L k) ≤
      ∏ i ∈ Finset.range k, B i := by
  induction k with
  | zero =>
    rw [Probability.renyiMoment, tsum_eq_single [] fun l hl => by cases l with
      | nil => exact absurd rfl hl
      | cons r h => simp only [transcriptWeight, zero_mul]]
    simp only [transcriptWeight, div_one, ENNReal.one_rpow, mul_one, Finset.range_zero,
      Finset.prod_empty, le_rfl]
  | succ k ih =>
    rw [renyiMoment_transcriptWeight_succ hL hα, Finset.prod_range_succ]
    calc ∑' h, transcriptWeight K k h *
            (transcriptWeight K k h / transcriptWeight L k h) ^ (α - 1) *
            Probability.renyiMoment α (K h) (L h)
        ≤ ∑' h, transcriptWeight K k h *
            (transcriptWeight K k h / transcriptWeight L k h) ^ (α - 1) * B k := by
          refine tsum_le_tsum fun h => ?_
          by_cases he : h.length = k
          · gcongr
            simpa only [he] using hB h (by omega)
          · rw [transcriptWeight_eq_zero_of_length_ne K k h he, zero_mul, zero_mul, zero_mul]
      _ = Probability.renyiMoment α (transcriptWeight K k) (transcriptWeight L k) * B k := by
          rw [ENNReal.tsum_mul_right, Probability.renyiMoment]
      _ ≤ (∏ i ∈ Finset.range k, B i) * B k :=
          mul_le_mul' (ih fun h hl => hB h (Nat.lt_succ_of_lt hl)) le_rfl

/-- If every round has order-`α` Rényi moment at most `B`, then `k` rounds have moment at most
`B ^ k`. -/
theorem renyiMoment_transcriptWeight_le {K L : List R → R → ℝ≥0∞} (hL : ∀ h r, L h r ≠ ⊤)
    {α : ℝ} (hα : 1 ≤ α) {B : ℝ≥0∞} (hB : ∀ h, Probability.renyiMoment α (K h) (L h) ≤ B)
    (k : ℕ) :
    Probability.renyiMoment α (transcriptWeight K k) (transcriptWeight L k) ≤ B ^ k := by
  simpa only [Finset.prod_const, Finset.card_range] using
    renyiMoment_transcriptWeight_le_prod (B := fun _ => B) hL hα k fun h _ => hB h

/-- The mass function of `k` rounds of adaptive composition is the transcript weight. -/
theorem adaptiveComposition_apply {D : Type v} (M : List R → D → PMF R) (k : ℕ) (x : D)
    (l : List R) :
    adaptiveComposition M k x l = transcriptWeight (fun h => M h x) k l := by
  induction k generalizing l with
  | zero =>
    rw [adaptiveComposition_zero]
    cases l with
    | nil => simp only [PMF.pure_apply, ↓reduceIte, transcriptWeight]
    | cons r h => simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, transcriptWeight]
  | succ k ih =>
    rw [adaptiveComposition_succ]
    cases l with
    | nil =>
      simp only [PMF.bind_apply, PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero,
        tsum_zero, transcriptWeight]
    | cons r h =>
      change ((adaptiveComposition M k x).bind fun h' => (M h' x).map (· :: h')) (r :: h) = _
      rw [Probability.PMF.bind_map_apply_eq_of_unique _ (a₀ := h) (b₀ := r) rfl
        (fun _ _ _ _ heq => And.symm (List.cons.inj heq)), ih]
      rfl

/-- Transcript weights are monotone in the kernel. -/
theorem transcriptWeight_mono {K K' : List R → R → ℝ≥0∞} (hK : ∀ h r, K' h r ≤ K h r) :
    ∀ k l, transcriptWeight K' k l ≤ transcriptWeight K k l
  | 0, [] => le_rfl
  | 0, _ :: _ => le_rfl
  | _ + 1, [] => le_rfl
  | k + 1, r :: h => mul_le_mul' (transcriptWeight_mono hK k h) (hK h r)

/-- The empty transcript has weight one. -/
theorem tsum_transcriptWeight_zero (K : List R → R → ℝ≥0∞) :
    ∑' l, transcriptWeight K 0 l = 1 := by
  rw [tsum_eq_single [] fun l hl => by
    cases l with
    | nil => exact absurd rfl hl
    | cons r h => rfl]
  rfl

/-- The total weight after `k + 1` rounds. -/
theorem tsum_transcriptWeight_succ (K : List R → R → ℝ≥0∞) (k : ℕ) :
    ∑' l, transcriptWeight K (k + 1) l = ∑' h, transcriptWeight K k h * ∑' r, K h r := by
  rw [tsum_list_eq_tsum_tsum_cons _ rfl]
  refine tsum_congr fun h => ?_
  rw [← ENNReal.tsum_mul_left]
  rfl

/-- Sub-probability kernels give sub-probability transcript weights. -/
theorem tsum_transcriptWeight_le_one {K : List R → R → ℝ≥0∞} (hK : ∀ h, ∑' r, K h r ≤ 1) :
    ∀ k, ∑' l, transcriptWeight K k l ≤ 1
  | 0 => (tsum_transcriptWeight_zero K).le
  | k + 1 => by
    rw [tsum_transcriptWeight_succ]
    calc ∑' h, transcriptWeight K k h * ∑' r, K h r ≤ ∑' h, transcriptWeight K k h * 1 :=
          tsum_le_tsum fun h => mul_le_mul' le_rfl (hK h)
      _ ≤ 1 := by simpa only [mul_one] using tsum_transcriptWeight_le_one hK k

/-- Round-dependent mass lower bound: if after every history of length `i < k` the kernel `K`
retains total weight at least `m i`, then the `k`-round transcript weight sums to at least
`∏ i < k, m i`. -/
theorem prod_le_tsum_transcriptWeight {K : List R → R → ℝ≥0∞} {m : ℕ → ℝ≥0∞} (k : ℕ)
    (hm : ∀ h, h.length < k → m h.length ≤ ∑' r, K h r) :
    ∏ i ∈ Finset.range k, m i ≤ ∑' l, transcriptWeight K k l := by
  induction k with
  | zero => rw [tsum_transcriptWeight_zero, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    rw [Finset.prod_range_succ, tsum_transcriptWeight_succ]
    refine (mul_le_mul' (ih fun h hl => hm h (Nat.lt_succ_of_lt hl)) le_rfl).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun h => ?_
    by_cases he : h.length = k
    · exact mul_le_mul' le_rfl (by simpa only [he] using hm h (by omega))
    · rw [transcriptWeight_eq_zero_of_length_ne K k h he, zero_mul, zero_mul]

end Transcript

section Main

variable {R : Type u} {D : Type v}

/-- Core moment bound with round-dependent upper bounds `m i` on each round's retained mass. -/
private theorem tsum_tsub_transcriptWeight_le_prod {K L : List R → R → ℝ≥0∞} {ε : ℝ}
    {m : ℕ → ℝ≥0∞} (hε : 0 ≤ ε)
    (hKL : ∀ h r, K h r ≤ ENNReal.ofReal (Real.exp ε) * L h r)
    (hLK : ∀ h r, L h r ≤ ENNReal.ofReal (Real.exp ε) * K h r)
    (hsum : ∀ h, ∑' r, K h r ≤ ∑' r, L h r) (hL1 : ∀ h, ∑' r, L h r ≤ 1)
    (k : ℕ) (hk : 0 < k) (hm : ∀ h, h.length < k → ∑' r, K h r ≤ m h.length)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑' l, (transcriptWeight K k l -
        ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε)) *
          transcriptWeight L k l) ≤
      (∏ i ∈ Finset.range k, m i) * ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) := by
  rcases hε.eq_or_lt with rfl | hε
  · have hKL' : K = L := funext fun h => funext fun r =>
      le_antisymm
        (by simpa only [Real.exp_zero, ENNReal.ofReal_one, one_mul] using hKL h r)
        (by simpa only [Real.exp_zero, ENNReal.ofReal_one, one_mul] using hLK h r)
    rw [hKL']
    simp only [mul_zero, zero_mul, add_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      tsub_self, tsum_zero, zero_le]
  have hLfin : ∀ h r, L h r ≠ ⊤ := fun h r =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (L h) r).trans (hL1 h))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set α : ℝ := 1 + a / k / ε
  have ht : 0 ≤ a / k / ε := div_nonneg (div_nonneg ha hk'.le) hε.le
  have hα : 1 ≤ α := by dsimp only [α]; linarith
  have hα_sub : α - 1 = a / k / ε := by dsimp only [α]; ring
  have hst : ε * (α - 1) = a / k := by rw [hα_sub]; field_simp
  have hround (h : List R) (hl : h.length < k) : Probability.renyiMoment α (K h) (L h) ≤
      m h.length *
        ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (a / k) + (a / k) ^ 2 / 2)) := by
    have := renyiMoment_le_exp hε.le hα (hKL h) (hLK h) (hsum h)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hL1 h))
    rw [hst, mul_comm] at this
    exact this.trans (mul_le_mul' (hm h hl) le_rfl)
  have hmom := renyiMoment_transcriptWeight_le_prod
    (B := fun i => m i *
      ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (a / k) + (a / k) ^ 2 / 2)))
    hLfin hα k hround
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hmom
  refine (Probability.tsum_tsub_le_renyiMoment hα _ _ _).trans ?_
  refine (mul_le_mul' le_rfl hmom).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add, hα_sub]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq (congrArg Real.exp ?_)))
  field_simp
  ring

/-- The core of advanced composition, for sub-probability kernels whose likelihood ratio lies in
`[e^{-ε}, e^ε]` in every round and whose first kernel has at most the mass of the second: for every
`k > 0` and `a ≥ 0`, the truncated excess of `transcriptWeight K k` over
`exp (k ε tanh (ε / 2) + a ε) · transcriptWeight L k` is at most `exp (-a² / (2k))`. -/
theorem tsum_tsub_transcriptWeight_le {K L : List R → R → ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε)
    (hKL : ∀ h r, K h r ≤ ENNReal.ofReal (Real.exp ε) * L h r)
    (hLK : ∀ h r, L h r ≤ ENNReal.ofReal (Real.exp ε) * K h r)
    (hsum : ∀ h, ∑' r, K h r ≤ ∑' r, L h r) (hL1 : ∀ h, ∑' r, L h r ≤ 1)
    (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    ∑' l, (transcriptWeight K k l -
        ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε)) *
          transcriptWeight L k l) ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) := by
  simpa only [Finset.prod_const_one, one_mul] using
    tsum_tsub_transcriptWeight_le_prod (m := fun _ => 1) hε hKL hLK hsum hL1 k hk
      (fun h _ => (hsum h).trans (hL1 h)) ha

/-- Scale a sub-probability decomposition from `exists_subprob_of_hockeyStick_le` so that the first
weight has total mass exactly `1 - δ`. -/
private theorem exists_subprob_of_hockeyStick_le_eq (P Q : PMF R) {c : ℝ≥0∞} (hc : 1 ≤ c)
    {δ : ℝ≥0∞} (hPQ : Probability.PMF.hockeyStick c P Q ≤ δ)
    (hQP : Probability.PMF.hockeyStick c Q P ≤ δ) :
    ∃ p q : R → ℝ≥0∞, (∀ r, p r ≤ P r) ∧ (∀ r, q r ≤ Q r) ∧ (∀ r, p r ≤ c * q r) ∧
      (∀ r, q r ≤ c * p r) ∧ ∑' r, p r ≤ ∑' r, q r ∧ ∑' r, p r = 1 - δ := by
  obtain ⟨p, q, hpP, hqQ, hpq, hqp, hsum, hmass⟩ :=
    Probability.PMF.exists_subprob_of_hockeyStick_le P Q hc hPQ hQP
  have hp_ge : 1 - δ ≤ ∑' r, p r := tsub_le_iff_right.mpr hmass
  rcases eq_or_ne (∑' r, p r) 0 with h0 | h0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => bot_le, fun _ => bot_le, fun _ => bot_le,
      fun _ => bot_le, le_rfl, by rw [tsum_zero, le_antisymm (hp_ge.trans h0.le) bot_le]⟩
  have hp_ne_top : ∑' r, p r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hpP).trans P.tsum_coe.le)
  have hs_le : (1 - δ) / ∑' r, p r ≤ 1 :=
    (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hp_ne_top)).mpr (by simpa only [one_mul])
  refine ⟨fun r => (1 - δ) / (∑' r, p r) * p r, fun r => (1 - δ) / (∑' r, p r) * q r,
    fun r => (mul_le_mul' hs_le (hpP r)).trans_eq (one_mul _),
    fun r => (mul_le_mul' hs_le (hqQ r)).trans_eq (one_mul _),
    fun r => (mul_le_mul' le_rfl (hpq r)).trans_eq (mul_left_comm _ _ _),
    fun r => (mul_le_mul' le_rfl (hqp r)).trans_eq (mul_left_comm _ _ _), ?_,
    by rw [ENNReal.tsum_mul_left, ENNReal.div_mul_cancel h0 hp_ne_top]⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl hsum.le

/-- Union-bound weakening of a survival-product failure probability in `ℝ≥0∞`. -/
private theorem one_sub_prod_mul_le (δ : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (k : ℕ) :
    1 - (∏ i ∈ Finset.range k, (1 - δ i)) * (1 - q) ≤
      q + ∑ i ∈ Finset.range k, δ i := by
  have hprod_le : ∀ n, ∏ i ∈ Finset.range n, (1 - δ i) ≤ 1 :=
    fun n => Finset.prod_le_one fun _ _ => tsub_le_self
  have hstep : ∀ {a b : ℝ≥0∞}, a ≤ 1 → a ≤ a * (1 - b) + b := fun {a b} ha =>
    calc a ≤ a * ((1 - b) + b) := le_mul_of_one_le_right' le_tsub_add
      _ = a * (1 - b) + a * b := mul_add _ _ _
      _ ≤ a * (1 - b) + b := by simpa only [one_mul] using add_le_add le_rfl (mul_le_mul' ha le_rfl)
  have hsum : 1 ≤ (∏ i ∈ Finset.range k, (1 - δ i)) + ∑ i ∈ Finset.range k, δ i := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, add_zero, le_rfl]
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ← add_assoc, add_right_comm _ _ (δ k)]
      exact ih.trans (add_le_add (hstep (hprod_le k)) le_rfl)
  refine tsub_le_iff_left.mpr ?_
  rw [← add_assoc]
  exact hsum.trans (add_le_add (hstep (hprod_le k)) le_rfl)

/-- One-pair hockey-stick slack formulation corresponding to the common-`ε` specialization of the
third bound of [KairouzOhViswanath2017, Theorem 3.5] (and Theorem 3.4 for constant `δ`): if after
every history `h` of length `i < k` both directions of the one-round hockey-stick divergence at
factor `e^ε` are at most `δ i`, then for `k > 0` and `a ≥ 0` the `k`-round transcripts have
hockey-stick divergence at most `1 - (∏ i < k, (1 - δ i)) * (1 - exp (-a² / (2k)))` at factor
`exp (k ε tanh (ε / 2) + a ε)`. Interchanging `x` and `y` gives the reverse inequality. As an
implementation and endpoint difference from [KairouzOhViswanath2017], this is proved directly via
scaled sub-probability kernels and Rényi moments, admits `ε = 0`, and allows arbitrary
`δ : ℕ → ℝ≥0∞` (any round with `δ i ≥ 1` clips `1 - δ i` to `0` and saturates the bound to `1`). -/
theorem hockeyStick_adaptiveComposition_le_prod {M : List R → D → PMF R} {x y : D} {ε : ℝ}
    {δ : ℕ → ℝ≥0∞} (hε : 0 ≤ ε) (k : ℕ) (hk : 0 < k)
    (hxy : ∀ h, h.length < k →
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h x) (M h y) ≤ δ h.length)
    (hyx : ∀ h, h.length < k →
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h y) (M h x) ≤ δ h.length)
    {a : ℝ} (ha : 0 ≤ a) :
    Probability.PMF.hockeyStick
      (ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε)))
      (adaptiveComposition M k x) (adaptiveComposition M k y) ≤
      1 - (∏ i ∈ Finset.range k, (1 - δ i)) *
        (1 - ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k))))) := by
  have hc : 1 ≤ ENNReal.ofReal (Real.exp ε) := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  choose K L hKP hLQ hKL hLK hsum hmass using fun h : List R =>
    (show ∃ p q : R → ℝ≥0∞, (∀ r, p r ≤ M h x r) ∧ (∀ r, q r ≤ M h y r) ∧
        (∀ r, p r ≤ ENNReal.ofReal (Real.exp ε) * q r) ∧
        (∀ r, q r ≤ ENNReal.ofReal (Real.exp ε) * p r) ∧
        ∑' r, p r ≤ ∑' r, q r ∧ (h.length < k → ∑' r, p r = 1 - δ h.length) from by
      by_cases hl : h.length < k
      · obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ :=
          exists_subprob_of_hockeyStick_le_eq (M h x) (M h y) hc (hxy h hl) (hyx h hl)
        exact ⟨p, q, h1, h2, h3, h4, h5, fun _ => h6⟩
      · exact ⟨0, 0, fun _ => bot_le, fun _ => bot_le, fun _ => bot_le,
          fun _ => bot_le, le_rfl, fun h' => (hl h').elim⟩)
  have hL1 : ∀ h, ∑' r, L h r ≤ 1 := fun h =>
    (tsum_le_tsum (hLQ h)).trans (M h y).tsum_coe.le
  have hWK : ∀ l, transcriptWeight K k l ≤ adaptiveComposition M k x l := fun l =>
    (transcriptWeight_mono hKP k l).trans_eq (adaptiveComposition_apply M k x l).symm
  have hWL : ∀ l, transcriptWeight L k l ≤ adaptiveComposition M k y l := fun l =>
    (transcriptWeight_mono hLQ k l).trans_eq (adaptiveComposition_apply M k y l).symm
  set P : ℝ≥0∞ := ∏ i ∈ Finset.range k, (1 - δ i)
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k))))
  have hP1 : P ≤ 1 := Finset.prod_le_one fun _ _ => tsub_le_self
  have hq1 : q ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))
  have hdef : ∑' l, (adaptiveComposition M k x l - transcriptWeight K k l) ≤ 1 - P := by
    have h2 : ∑' l, (adaptiveComposition M k x l - transcriptWeight K k l) +
        ∑' l, transcriptWeight K k l = 1 := by
      rw [← tsum_add, ← (adaptiveComposition M k x).tsum_coe]
      exact tsum_congr fun l => tsub_add_cancel_of_le (hWK l)
    exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)
      ((add_le_add le_rfl
        (prod_le_tsum_transcriptWeight k fun h hl => (hmass h hl).ge)).trans_eq h2)
  set E := ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε))
  have hcomb : P * q + (1 - P) = 1 - P * (1 - q) :=
    ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((mul_le_mul' hP1 tsub_le_self).trans_eq (mul_one 1)))
      (by rw [add_right_comm, ← mul_add, add_tsub_cancel_of_le hq1, mul_one,
        add_tsub_cancel_of_le hP1])
  calc Probability.PMF.hockeyStick E (adaptiveComposition M k x) (adaptiveComposition M k y)
      ≤ ∑' l, ((transcriptWeight K k l - E * transcriptWeight L k l) +
          (adaptiveComposition M k x l - transcriptWeight K k l)) := by
        refine tsum_le_tsum fun l => tsub_le_iff_left.2 ?_
        calc adaptiveComposition M k x l
            ≤ transcriptWeight K k l + (adaptiveComposition M k x l - transcriptWeight K k l) :=
              le_add_tsub
          _ ≤ E * adaptiveComposition M k y l +
                ((transcriptWeight K k l - E * transcriptWeight L k l) +
                  (adaptiveComposition M k x l - transcriptWeight K k l)) := by
              rw [← add_assoc]
              exact add_le_add (le_add_tsub.trans (add_le_add (mul_le_mul' le_rfl (hWL l)) le_rfl))
                le_rfl
    _ = ∑' l, (transcriptWeight K k l - E * transcriptWeight L k l) +
          ∑' l, (adaptiveComposition M k x l - transcriptWeight K k l) := tsum_add
    _ ≤ P * q + (1 - P) := add_le_add
        (tsum_tsub_transcriptWeight_le_prod hε hKL hLK hsum hL1 k hk (fun h hl => (hmass h hl).le)
          ha) hdef
    _ = 1 - P * (1 - q) := hcomb

/-- Hockey-stick form of advanced composition for one pair of inputs: if in every round `M h x`
and `M h y` have hockey-stick divergence at most `δ` at factor `e^ε` in both directions, then for
`k > 0` and `a ≥ 0` the `k`-round transcripts have hockey-stick divergence at most
`exp (-a² / (2k)) + k δ` at factor `exp (k ε tanh (ε / 2) + a ε)`. -/
theorem hockeyStick_adaptiveComposition_le {M : List R → D → PMF R} {x y : D} {ε : ℝ}
    {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hxy : ∀ h, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h x) (M h y) ≤ δ)
    (hyx : ∀ h, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h y) (M h x) ≤ δ)
    (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    Probability.PMF.hockeyStick
      (ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε)))
      (adaptiveComposition M k x) (adaptiveComposition M k y) ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) + k * δ := by
  refine (hockeyStick_adaptiveComposition_le_prod hε k hk (δ := fun _ => δ)
    (fun h _ => hxy h) (fun h _ => hyx h) ha).trans ?_
  calc 1 - (∏ _i ∈ Finset.range k, (1 - δ)) *
          (1 - ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))))
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) + ∑ _i ∈ Finset.range k, δ :=
        one_sub_prod_mul_le _ _ k
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) + k * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Advanced composition for one pair of inputs. If, after every history, the round
distributions on `x` and on `y` have hockey-stick divergence at most `δ` at factor `e^ε` in both
directions, then for every `k > 0` and `a ≥ 0` the transcripts of `k` rounds satisfy
`Pr_x[S] ≤ exp (k ε tanh (ε / 2) + a ε) · Pr_y[S] + exp (-a² / (2k)) + k δ`. -/
theorem adaptiveComposition_toOuterMeasure_le {M : List R → D → PMF R} {x y : D} {ε : ℝ}
    {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hxy : ∀ h, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h x) (M h y) ≤ δ)
    (hyx : ∀ h, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (M h y) (M h x) ≤ δ)
    (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) (S : Set (List R)) :
    (adaptiveComposition M k x).toOuterMeasure S ≤
      ENNReal.ofReal (Real.exp (k * ε * Real.tanh (ε / 2) + a * ε)) *
        (adaptiveComposition M k y).toOuterMeasure S +
      (ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) + k * δ) :=
  (Probability.PMF.toOuterMeasure_le_mul_add_hockeyStick _ _ _ S).trans
    (add_le_add le_rfl (hockeyStick_adaptiveComposition_le hε hxy hyx k hk ha))

/-- Advanced composition with the slack parameter `a`: if every round is `(ε, δ)`-private for a
symmetric adjacency relation, then for `k > 0` and `a ≥ 0`, `k` adaptive rounds are
`(k ε tanh (ε / 2) + a ε, exp (-a² / (2k)) + k δ)`-private. -/
theorem DifferentiallyPrivate.advancedComposition_tanh {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : ∀ history, DifferentiallyPrivate Adj (M history) ε δ) (k : ℕ) (hk : 0 < k)
    {a : ℝ} (ha : 0 ≤ a) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      (k * ε * Real.tanh (ε / 2) + a * ε)
      (ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * k)))) + k * δ) :=
  DifferentiallyPrivate.iff_hockeyStick_le.mpr fun _ _ hxy =>
    hockeyStick_adaptiveComposition_le hε
      (fun hist => DifferentiallyPrivate.iff_hockeyStick_le.mp (h hist) hxy)
      (fun hist => DifferentiallyPrivate.iff_hockeyStick_le.mp (h hist) (hAdj hxy)) k hk ha

/-- Common-`ε` specialization of the third bound of [KairouzOhViswanath2017, Theorem 3.5]
(equation (8), arXiv:1311.0776v4 p. 9; for constant `δ`, the third bound of
[KairouzOhViswanath2017, Theorem 3.4], equation (7), p. 8): if after every history of length
`i < k` the mechanism is `(ε, δ i)`-private for a symmetric adjacency relation, then for every
`0 < δ' ≤ 1`, `k` adaptive rounds are
`(√(2k ln (1/δ')) ε + k ε tanh (ε / 2), 1 - (∏ i < k, (1 - δ i)) (1 - δ'))`-private.
Compared with the source (which assumes `εᵢ > 0`, `δᵢ ∈ [0, 1]`, `δ' ∈ [0, 1]` and reduces to
extremal four-point distributions), the proof here uses scaled sub-probability kernels and Rényi
moments, excludes `δ' = 0` (where Lean's `Real.log (1 / 0) = 0`), scopes per-round assumptions to
`history.length < k`, and includes the endpoints `ε = 0`, `k = 0`, `δ' = 1`, and clipped budgets
`δ i ≥ 1` in `ℝ≥0∞` (which saturate the failure bound to `1`). -/
theorem DifferentiallyPrivate.advancedComposition_sqrt_prod {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε : ℝ} {δ : ℕ → ℝ≥0∞}
    (hε : 0 ≤ ε) (k : ℕ)
    (h : ∀ history, history.length < k →
      DifferentiallyPrivate Adj (M history) ε (δ history.length))
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * Real.tanh (ε / 2))
      (1 - (∏ i ∈ Finset.range k, (1 - δ i)) * (1 - ENNReal.ofReal δ')) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x y _ S
    rw [show Privacy.adaptiveComposition M 0 x = Privacy.adaptiveComposition M 0 y by
      rw [adaptiveComposition_zero, adaptiveComposition_zero]]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    exact le_self_add
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ']; linarith)
  have hδ : Real.exp (-(Real.sqrt (2 * k * Real.log (1 / δ')) ^ 2 / (2 * k))) = δ' := by
    rw [Real.sq_sqrt (by positivity),
      show 2 * k * Real.log (1 / δ') / (2 * k) = Real.log (1 / δ') by field_simp,
      Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  have hbound := hockeyStick_adaptiveComposition_le_prod hε k hk
    (fun hist hl => DifferentiallyPrivate.iff_hockeyStick_le.mp (h hist hl) hxy)
    (fun hist hl => DifferentiallyPrivate.iff_hockeyStick_le.mp (h hist hl) (hAdj hxy))
    (Real.sqrt_nonneg (2 * k * Real.log (1 / δ')))
  rw [hδ, add_comm (k * ε * Real.tanh (ε / 2))] at hbound
  exact hbound

/-- Additive-failure corollary of `DifferentiallyPrivate.advancedComposition_sqrt_prod` for
constant `δ`: `k` adaptive rounds of `(ε, δ)`-private mechanisms are
`(√(2k ln (1/δ')) ε + k ε tanh (ε / 2), k δ + δ')`-private for every `0 < δ' ≤ 1`. It weakens
the survival-product failure bound `1 - (1 - δ)^k (1 - δ')` of the third bound of
[KairouzOhViswanath2017, Theorem 3.4] (whose linear term is
`k ε (e^ε - 1) / (e^ε + 1) = k ε tanh (ε / 2)`) to `k δ + δ'`; since
`tanh (ε / 2) ≤ e^ε - 1`, it sharpens [DworkRoth2014, Theorem 3.20]. -/
theorem DifferentiallyPrivate.advancedComposition_sqrt {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : ∀ history, DifferentiallyPrivate Adj (M history) ε δ) (k : ℕ) {δ' : ℝ}
    (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * Real.tanh (ε / 2))
      (k * δ + ENNReal.ofReal δ') := by
  refine (DifferentiallyPrivate.advancedComposition_sqrt_prod hAdj hε k (δ := fun _ => δ)
    (fun history _ => h history) hδ' hδ'1).mono le_rfl ?_
  calc 1 - (∏ _i ∈ Finset.range k, (1 - δ)) * (1 - ENNReal.ofReal δ')
      ≤ ENNReal.ofReal δ' + ∑ _i ∈ Finset.range k, δ := one_sub_prod_mul_le _ _ k
    _ = k * δ + ENNReal.ofReal δ' := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_comm]

/-- **Advanced composition** [DworkRoth2014, Theorem 3.20]: if every round is
`(ε, δ)`-private for a symmetric adjacency relation, then `k` adaptive rounds are
`(√(2k ln (1/δ')) ε + k ε (e^ε - 1), k δ + δ')`-private for every `0 < δ' ≤ 1`. -/
theorem DifferentiallyPrivate.advancedComposition {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : ∀ history, DifferentiallyPrivate Adj (M history) ε δ) (k : ℕ) {δ' : ℝ}
    (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1))
      (k * δ + ENNReal.ofReal δ') := by
  refine (DifferentiallyPrivate.advancedComposition_sqrt hAdj hε h k hδ' hδ'1).mono ?_ le_rfl
  gcongr
  exact Real.tanh_half_le_exp_sub_one hε

/-- **Advanced composition against an adaptive adversary** [DworkRoth2014, Definition 3.7 and
Theorem 3.20]. In round `i` the adversary, knowing its coins `ω` and the outputs `history` of
the previous rounds, chooses two adjacent inputs `data ω history false`, `data ω history true`
and an `(ε, δ)`-private mechanism `mech ω history`; experiment `b` releases the output of that
mechanism on input `data ω history b`. For `0 < δ' ≤ 1`, the adversary's view, its coins and all
`k` outputs, is `(ε', k δ + δ')`-private as a function of `b` (adjacency `True` on `Bool`) with
`ε' = √(2k ln (1/δ')) ε + k ε (e^ε - 1)`. -/
theorem DifferentiallyPrivate.advancedComposition_experiment {D' : Type*} {Ω R : Type u}
    {Adj : D' → D' → Prop} (coins : PMF Ω) (data : Ω → List R → Bool → D')
    (mech : Ω → List R → D' → PMF R) {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hmech : ∀ ω history, DifferentiallyPrivate Adj (mech ω history) ε δ)
    (hdata : ∀ ω history, Adj (data ω history false) (data ω history true) ∧
      Adj (data ω history true) (data ω history false)) (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ')
    (hδ'1 : δ' ≤ 1) :
    DifferentiallyPrivate (fun _ _ => True)
      (fun b : Bool => do
        let ω ← coins
        let view ← Privacy.adaptiveComposition
          (fun history b => mech ω history (data ω history b)) k b
        return (ω, view))
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1))
      (k * δ + ENNReal.ofReal δ') := by
  have hε' : 0 ≤ Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1) :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε)
      (mul_nonneg (mul_nonneg k.cast_nonneg hε) (by linarith [Real.one_le_exp hε]))
  have hcoins : DifferentiallyPrivate (fun _ _ => True) (fun _ : Bool => coins) 0 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by
      simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]
  have hview (ω : Ω) : DifferentiallyPrivate (fun _ _ => True)
      (Privacy.adaptiveComposition (fun history b => mech ω history (data ω history b)) k)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1))
      (k * δ + ENNReal.ofReal δ') := by
    have hne := DifferentiallyPrivate.advancedComposition (Adj := fun b b' : Bool => b ≠ b')
      (fun _ _ h => Ne.symm h)
      (M := fun history b => mech ω history (data ω history b)) hε
      (fun history => by
        intro b b' hbb' S
        cases b <;> cases b'
        · exact absurd rfl hbb'
        · exact hmech ω history (hdata ω history).1 S
        · exact hmech ω history (hdata ω history).2 S
        · exact absurd rfl hbb')
      k hδ' hδ'1
    intro b b' _ S
    by_cases hbb' : b = b'
    · subst hbb'
      exact le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε')))
    · exact hne hbb' S
  simpa only [zero_add] using DifferentiallyPrivate.bind_pair hcoins hview

/-- The per-round privacy parameter of [DworkRoth2014, Corollary 3.21]: for `k > 0` and
`0 < δ' < 1`, if every round is `(ε₀ / (2 √(2k ln (1/δ'))), δ)`-private, `k` adaptive rounds are
`(ε₀, k δ + δ')`-private.
The source assumes only `0 < ε₀ < 1`. Its proof writes the linear term `k ε (e^ε - 1)` as
`k ε²`, an approximation for small `ε`, and the step `k ε² ≤ ε₀ / 2` needs `ε₀ ≤ 4 ln (1/δ')`.
Without such a condition the corollary fails: for `k = 1`, `ε₀ = 0.9`, `δ' = 0.999` the
prescribed per-round parameter is `ε ≈ 10.06`, and randomized response reporting the true bit
with probability `e^ε / (1 + e^ε)` is `(ε, 0)`-private but not `(0.9, 0.999)`-private. Here the
linear term is `k ε tanh (ε / 2) ≤ k ε² / 2` (`DifferentiallyPrivate.advancedComposition_sqrt`),
and the hypothesis is `ε₀ ≤ 8 ln (1/δ')`, which holds whenever `ε₀ ≤ 1` and `δ' ≤ e^{-1/8}`. -/
theorem DifferentiallyPrivate.advancedComposition_of_target {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε₀ : ℝ} {δ : ℝ≥0∞} (k : ℕ)
    (hk : 0 < k) {δ' : ℝ} (hε₀ : 0 ≤ ε₀) (hδ' : 0 < δ') (hδ'1 : δ' < 1)
    (hε₀δ' : ε₀ ≤ 8 * Real.log (1 / δ'))
    (h : ∀ history, DifferentiallyPrivate Adj (M history)
      (ε₀ / (2 * Real.sqrt (2 * k * Real.log (1 / δ')))) δ) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k) ε₀ (k * δ + ENNReal.ofReal δ') := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hL0 : 0 < Real.log (1 / δ') := Real.log_pos ((one_lt_div hδ').2 hδ'1)
  have hs : 0 < Real.sqrt (2 * k * Real.log (1 / δ')) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (2 * k * Real.log (1 / δ')) ^ 2 = 2 * k * Real.log (1 / δ') :=
    Real.sq_sqrt (by positivity)
  have hε : 0 ≤ ε₀ / (2 * Real.sqrt (2 * k * Real.log (1 / δ'))) := by positivity
  have hcomp := DifferentiallyPrivate.advancedComposition_sqrt hAdj hε h k hδ' hδ'1.le
  refine hcomp.mono ?_ le_rfl
  generalize Real.sqrt (2 * k * Real.log (1 / δ')) = s at hsq hs hε ⊢
  generalize hLdef : Real.log (1 / δ') = L at hsq hL0 hε₀δ'
  have h1 : s * (ε₀ / (2 * s)) = ε₀ / 2 := by field_simp
  have h2 : k * (ε₀ / (2 * s)) * (ε₀ / (2 * s) / 2) = ε₀ ^ 2 / (16 * L) := by
    rw [show k * (ε₀ / (2 * s)) * (ε₀ / (2 * s) / 2) = k * ε₀ ^ 2 / (8 * s ^ 2) by ring, hsq]
    field_simp
    ring
  calc s * (ε₀ / (2 * s)) + k * (ε₀ / (2 * s)) * Real.tanh (ε₀ / (2 * s) / 2)
      ≤ s * (ε₀ / (2 * s)) + k * (ε₀ / (2 * s)) * (ε₀ / (2 * s) / 2) := by
        gcongr
        exact ForMathlib.Real.tanh_le_self (by positivity)
    _ = ε₀ / 2 + ε₀ ^ 2 / (16 * L) := by rw [h1, h2]
    _ ≤ ε₀ := by
        rw [div_add_div _ _ two_ne_zero (by positivity), div_le_iff₀ (by positivity)]
        nlinarith

end Main

end Cslib.Privacy
