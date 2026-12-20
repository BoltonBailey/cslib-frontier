/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
import CslibFrontier.Foundations.Geometry.CAT0.InductiveMean
public import CslibFrontier.Foundations.Probability.NoiseHypercontractive
import CslibFrontier.Foundations.Geometry.CAT0.Exchange
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Smoothing placements of words by resampling letters

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** A *seed* for one letter either keeps it
(`K` seeds) or replaces it by a fresh letter (`K'` seeds per letter), so a uniform seed keeps the
letter with probability `ρ = K / (K + K' |A|)` and otherwise draws a uniform letter
(`Cslib.CAT0.Smoothing.expect_seed`). A uniform family of seeds resamples a word
(`Cslib.CAT0.Smoothing.resample`), and its mean over the seeds is the composition of the noise
operators of all coordinates (`Cslib.CAT0.Smoothing.expect_resample`). The smoothed placement takes
the inductive mean, over the seeds in a fixed order, of the images of the resampled words
(`Cslib.CAT0.Smoothing.smooth`); it is at most the mean distance from the images of the resampled
words (`Cslib.CAT0.Smoothing.dist_smooth_le`) and its distance to any point is controlled in square
(`Cslib.CAT0.Smoothing.dist_smooth_sq_le`). One-coordinate changes of the smoothed placement are
at most the noise applied to those of the original placement
(`Cslib.CAT0.Smoothing.dist_smooth_update_le`), so their mean squares do not increase and their
`(2 + η)`-th moments are controlled by hypercontractivity
(`Cslib.CAT0.Smoothing.expect_dist_smooth_update_rpow_le`); by the coordinate-exchange inequality
the random resampling moves an image by at most `(1 - ρ) ∑_i V_i` in mean square
(`Cslib.CAT0.Smoothing.expect_dist_resample_sq_le`).

This adapts the smoothing step using an ordered inductive mean in place of the barycenter.
The paper's redraw probability is `ε = 1 - keep A K K'`. Combining the displacement
estimate with `dist_smooth_sq_le` also bounds the displacement of the mean.

## Main definitions

* `Cslib.CAT0.Smoothing.Seed`, `Cslib.CAT0.Smoothing.resample`, `Cslib.CAT0.Smoothing.smooth`.

## Main results

* `Cslib.CAT0.Smoothing.expect_seed`, `Cslib.CAT0.Smoothing.expect_resample`,
  `Cslib.CAT0.Smoothing.dist_smooth_le`, `Cslib.CAT0.Smoothing.dist_smooth_sq_le`.
* `Cslib.CAT0.Smoothing.expect_dist_smooth_update_sq_le`,
  `Cslib.CAT0.Smoothing.expect_dist_smooth_update_rpow_le`,
  `Cslib.CAT0.Smoothing.expect_dist_resample_sq_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.Smoothing

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The seeds of one letter: `K` seeds keep it, `K'` seeds per letter replace it. -/
abbrev Seed (A : Type*) (K K' : ℕ) : Type _ := Fin K ⊕ (Fin K' × A)

/-- The letter produced by a seed. -/
@[expose] def out {K K' : ℕ} : Seed A K K' → A → A
  | .inl _, a => a
  | .inr p, _ => p.2

/-- The probability of keeping a letter. -/
@[expose] noncomputable def keep (A : Type*) [Fintype A] (K K' : ℕ) : ℝ :=
  K / (K + K' * Fintype.card A)

omit [DecidableEq A] in
/-- **One seed**: a uniform seed keeps the letter with probability `ρ` and otherwise draws a
uniform letter. -/
theorem expect_seed {K K' : ℕ} (hK : 0 < K + K') (H : A → ℝ) (a : A) :
    𝔼 s : Seed A K K', H (out s a) = keep A K K' * H a + (1 - keep A K K') * 𝔼 c, H c := by
  have : Nonempty A := ⟨a⟩
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < K + K' * Fintype.card A := by
    have hK' : (0 : ℝ) < K + K' := by exact_mod_cast hK
    nlinarith [show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [out, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, keep]
  push_cast
  field_simp
  ring

/-! ### Resampling words -/

omit [Fintype A] [DecidableEq A] in
private theorem seed_nonempty {K K' : ℕ} (hK : 0 < K + K') (a : A) :
    Nonempty (Seed A K K') := by
  by_cases h : 0 < K
  · exact ⟨.inl ⟨0, h⟩⟩
  · exact ⟨.inr (⟨0, by omega⟩, a)⟩

omit [Fintype A] [DecidableEq A] in
private theorem seeds_nonempty {ι : Type*} {K K' : ℕ} (hK : 0 < K + K') (x : ι → A) :
    Nonempty (ι → Seed A K K') :=
  ⟨fun i => Classical.choice (seed_nonempty hK (x i))⟩

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : ℕ}

/-- Resample the coordinates of a list with the given seeds. -/
private def resampOn (l : List ι) (r : ι → Seed A K K') (x : ι → A) : ι → A :=
  fun i => if i ∈ l then out (r i) (x i) else x i

/-- Resample all coordinates with the given seeds. -/
@[expose] def resample (r : ι → Seed A K K') (x : ι → A) : ι → A := fun i => out (r i) (x i)

omit [Fintype A] [DecidableEq A] [Fintype ι] in
private theorem resampOn_cons {i : ι} {l : List ι} (r : ι → Seed A K K') (x : ι → A) :
    resampOn (i :: l) r x = Function.update (resampOn l r x) i (out (r i) (x i)) :=
  funext fun j => by by_cases hj : j = i <;> simp [resampOn, hj]

omit [Fintype A] [DecidableEq A] [Fintype ι] in
private theorem resampOn_update_seed {i : ι} {l : List ι} (hi : i ∉ l) (r : ι → Seed A K K')
    (s : Seed A K K') (x : ι → A) : resampOn l (Function.update r i s) x = resampOn l r x :=
  funext fun j => by
    by_cases hj : j ∈ l
    · simp [resampOn, hj, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    · simp [resampOn, hj]

omit [Fintype A] [DecidableEq A] [Fintype ι] in
private theorem update_resampOn {i : ι} {l : List ι} (hi : i ∉ l) (r : ι → Seed A K K') (x : ι → A)
    (c : A) : Function.update (resampOn l r x) i c = resampOn l r (Function.update x i c) :=
  funext fun j => by by_cases hj : j = i <;> simp [resampOn, hi, hj]

omit [DecidableEq A] in
/-- **Resampling is the noise**: the mean over uniform seeds of a function of the word resampled on
a list of distinct coordinates is the composition of their noise operators. -/
private theorem expect_resampOn (hK : 0 < K + K') :
    ∀ (l : List ι), l.Nodup → ∀ (φ : (ι → A) → ℝ) (x : ι → A),
      𝔼 r : ι → Seed A K K', φ (resampOn l r x) = Probability.noiseL (keep A K K') l φ x
  | [], _, φ, x => by
      classical
      have := seeds_nonempty hK x
      have h0 (r : ι → Seed A K K') : resampOn [] r x = x := funext fun _ => by simp [resampOn]
      simp [h0, Probability.noiseL]
  | i :: l, hnd, φ, x => by
      classical
      have := seed_nonempty hK (x i)
      obtain ⟨hi, hl⟩ := List.nodup_cons.1 hnd
      calc 𝔼 r : ι → Seed A K K', φ (resampOn (i :: l) r x)
          = 𝔼 s : Seed A K K', 𝔼 r : ι → Seed A K K',
              φ (resampOn l r (Function.update x i (out s (x i)))) := by
            rw [← Fintype.expect_expect_update (fun r => φ (resampOn (i :: l) r x)) i,
              Finset.expect_comm]
            exact Finset.expect_congr rfl fun s _ => Finset.expect_congr rfl fun r _ => by
              rw [resampOn_cons, resampOn_update_seed hi, Function.update_self, update_resampOn hi]
        _ = 𝔼 s : Seed A K K', Probability.noiseL (keep A K K') l φ
              (Function.update x i (out s (x i))) :=
            Finset.expect_congr rfl fun s _ => expect_resampOn hK l hl φ _
        _ = Probability.noiseL (keep A K K') (i :: l) φ x := by
            rw [expect_seed hK (fun c => Probability.noiseL (keep A K K') l φ
              (Function.update x i c)) (x i)]
            simp only [Function.update_eq_self]
            rfl

omit [Fintype A] [DecidableEq A] in
private theorem resampOn_univ (r : ι → Seed A K K') (x : ι → A) :
    resampOn (univ : Finset ι).toList r x = resample r x := by
  ext j; simp [resampOn, resample]

omit [DecidableEq A] in
/-- **Resampling all coordinates is the full noise.** -/
theorem expect_resample (hK : 0 < K + K') (φ : (ι → A) → ℝ) (x : ι → A) :
    𝔼 r : ι → Seed A K K', φ (resample r x) =
      Probability.noiseL (keep A K K') (univ : Finset ι).toList φ x := by
  rw [← expect_resampOn hK _ (Finset.nodup_toList _) φ x]
  simp only [resampOn_univ]

end Words

/-! ### The smoothed placement -/

section Smooth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : ℕ}
  {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- The images of the resampled words, with the seeds in a fixed order. -/
private noncomputable def seedSeq (K K' : ℕ) (f : (ι → A) → Y) (x : ι → A) : ℕ → Y :=
  fun k => if h : k < Fintype.card (ι → Seed A K K') then
    f (resample ((Fintype.equivFin (ι → Seed A K K')).symm ⟨k, h⟩) x) else f x

/-- **The smoothed placement**: the inductive mean of the images of the resampled words. -/
noncomputable def smooth (K K' : ℕ) (f : (ι → A) → Y) (x : ι → A) : Y :=
  imean (seedSeq K K' f x) (Fintype.card (ι → Seed A K K') - 1)

private theorem seed_average {α : Type*} [Fintype α] [Nonempty α] (G : α → ℝ) (g : ℕ → ℝ)
    (h : ∀ k (hk : k < Fintype.card α), g k = G ((Fintype.equivFin α).symm ⟨k, hk⟩)) :
    (∑ k ∈ range (Fintype.card α - 1 + 1), g k) / ((↑(Fintype.card α - 1 : ℕ) : ℝ) + 1) =
      𝔼 r, G r := by
  have hn : 1 ≤ Fintype.card α := Fintype.card_pos
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn, Finset.expect_eq_sum_div_card, card_univ,
    ← Fin.sum_univ_eq_sum_range g, ← Equiv.sum_comp (Fintype.equivFin α).symm G]
  exact congrArg (· / (Fintype.card α : ℝ)) (sum_congr rfl fun i _ => h i i.isLt)

omit [DecidableEq A] in
/-- **Smoothing contracts**: smoothed images of two words are at most the mean distance of the
images of the resampled words apart. -/
theorem dist_smooth_le (hK : 0 < K + K') (f : (ι → A) → Y) (x y : ι → A) :
    dist (smooth K K' f x) (smooth K K' f y) ≤
      𝔼 r : ι → Seed A K K', dist (f (resample r x)) (f (resample r y)) := by
  classical
  have := seeds_nonempty hK x
  exact (dist_imean_le (seedSeq K K' f x) (seedSeq K K' f y) _).trans_eq
    (seed_average _ _ fun k hk => by simp only [seedSeq, dite_eq_left hk])

omit [DecidableEq A] in
/-- **Displacement by smoothing**: the squared distance from any point to a smoothed image is at
most the mean squared distance to the images of the resampled words. -/
theorem dist_smooth_sq_le (hK : 0 < K + K') (f : (ι → A) → Y) (z : Y) (x : ι → A) :
    dist z (smooth K K' f x) ^ 2 ≤ 𝔼 r : ι → Seed A K K', dist z (f (resample r x)) ^ 2 := by
  classical
  have := seeds_nonempty hK x
  exact (dist_imean_sq_le (seedSeq K K' f x) z _).trans_eq
    (seed_average _ _ fun k hk => by simp only [seedSeq, dite_eq_left hk])

end Smooth

/-! ### Profiles of the smoothed placement -/

section Profiles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : ℕ}
  {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

omit [Fintype A] [DecidableEq A] [Fintype ι] in
theorem resample_update (r : ι → Seed A K K') (x : ι → A) (i : ι) (a : A) :
    resample r (Function.update x i a) = Function.update (resample r x) i (out (r i) a) :=
  funext fun j => by by_cases hj : j = i <;> simp [resample, hj]

omit [DecidableEq A] in
/-- **Profiles of the smoothed placement** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]:
a one-coordinate change of the smoothed placement is at most the mean over the seeds of the same
change of the original placement at the resampled background. -/
theorem dist_smooth_update_le (hK : 0 < K + K') (f : (ι → A) → Y) (x : ι → A) (i : ι) (a b : A) :
    dist (smooth K K' f (Function.update x i a)) (smooth K K' f (Function.update x i b)) ≤
      𝔼 r : ι → Seed A K K', dist (f (Function.update (resample r x) i a))
        (f (Function.update (resample r x) i b)) := by
  refine (dist_smooth_le hK f _ _).trans (Finset.expect_le_expect fun r _ => ?_)
  rw [resample_update, resample_update]
  rcases h : r i with k | ⟨k', c⟩
  · simp [out]
  · simp [out, dist_nonneg]

omit [DecidableEq A] in
/-- The noise preserves means. -/
private theorem expect_noiseL (ρ : ℝ) :
    ∀ (l : List ι) (φ : (ι → A) → ℝ), 𝔼 x, Probability.noiseL ρ l φ x = 𝔼 x, φ x
  | [], φ => rfl
  | i :: l, φ => by
    change 𝔼 x, Probability.noise ρ i (Probability.noiseL ρ l φ) x = _
    unfold Probability.noise
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      Fintype.expect_expect_update_pi (X := fun _ : ι => A) (Probability.noiseL ρ l φ) i,
      expect_noiseL ρ l φ]
    ring

omit [DecidableEq A] in
/-- **Resampling preserves means** of functions of the resampled word. -/
theorem expect_expect_resample (hK : 0 < K + K') (φ : (ι → A) → ℝ) :
    𝔼 x, 𝔼 r : ι → Seed A K K', φ (resample r x) = 𝔼 x, φ x := by
  simp only [expect_resample hK]
  exact expect_noiseL _ _ φ

omit [DecidableEq A] in
/-- **Squared profiles do not increase in the mean** under smoothing. -/
theorem expect_dist_smooth_update_sq_le (hK : 0 < K + K') (f : (ι → A) → Y) (i : ι) (a b : A) :
    𝔼 x, dist (smooth K K' f (Function.update x i a)) (smooth K K' f (Function.update x i b)) ^ 2
      ≤ 𝔼 x, dist (f (Function.update x i a)) (f (Function.update x i b)) ^ 2 := by
  refine le_of_le_of_eq ?_ (expect_expect_resample (K := K) hK
    (fun y => dist (f (Function.update y i a)) (f (Function.update y i b)) ^ 2))
  exact Finset.expect_le_expect fun x _ =>
    (pow_le_pow_left₀ dist_nonneg (dist_smooth_update_le hK f x i a b) 2).trans
      (Finset.sq_expect_le_expect_sq _ _)

omit [DecidableEq A] in
theorem keep_nonneg (K K' : ℕ) : 0 ≤ keep A K K' := by unfold keep; positivity

omit [DecidableEq A] in
theorem keep_le_one (K K' : ℕ) : keep A K K' ≤ 1 := by
  unfold keep
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

omit [DecidableEq A] in
/-- **Moments of smoothed profiles** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: by
hypercontractivity of the noise, the `(2 + η)`-th moment of a one-coordinate change of the smoothed
placement over uniform backgrounds is at most the `(2 + η) / 2`-th power of the mean square of the
same change of the original placement. -/
theorem expect_dist_smooth_update_rpow_le (hK : 0 < K + K') {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : keep A K K' ^ 2 * (1 + η * (2 + keep A K K' * ((Fintype.card A : ℝ) - 1))) ≤
      1 + η / 2)
    (f : (ι → A) → Y) (i : ι) (a b : A) :
    𝔼 x, dist (smooth K K' f (Function.update x i a)) (smooth K K' f (Function.update x i b)) ^
        (2 + η) ≤
      (𝔼 x, dist (f (Function.update x i a)) (f (Function.update x i b)) ^ 2) ^ ((2 + η) / 2) := by
  have : Nonempty A := ⟨a⟩
  set φ : (ι → A) → ℝ := fun y => dist (f (Function.update y i a)) (f (Function.update y i b))
  refine (Finset.expect_le_expect fun x _ => Real.rpow_le_rpow dist_nonneg
    ((dist_smooth_update_le hK f x i a b).trans_eq (expect_resample hK φ x)) (by linarith)).trans ?_
  exact Probability.expect_noiseL_rpow_le (keep_nonneg K K') (keep_le_one K K') hη0 hη1 hη _
    (Finset.nodup_toList _) φ (fun _ => dist_nonneg) fun x y hxy =>
      congrArg φ (funext fun j => hxy j (Finset.mem_toList.2 (Finset.mem_univ j)))

end Profiles

/-! ### The kernel of resampling and the displacement -/

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : ℕ}

/-- The transition kernel of one seed. -/
private noncomputable def kern (K K' : ℕ) (a c : A) : ℝ :=
  ((univ.filter fun s : Seed A K K' => out s a = c).card : ℝ) / Fintype.card (Seed A K K')

private theorem kern_comm (K K' : ℕ) (a c : A) : kern K K' a c = kern K K' c a := by
  unfold kern
  congr 2
  refine Finset.card_equiv
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.swap a c))) fun s => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases s with k | ⟨k', c'⟩
  · simp [out, eq_comm]
  · simp only [Equiv.sumCongr_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Sum.map_inr,
      Prod.map_apply, out]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- **The kernel identity**: the mean over seeds of a function of the resampled word is the sum
over words weighted by the product of the one-letter kernels. -/
private theorem expect_resample_eq_sum (v : ι → A) (F : (ι → A) → ℝ) :
    𝔼 r : ι → Seed A K K', F (resample r v) = ∑ v', (∏ i, kern K K' (v i) (v' i)) * F v' := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    ← Finset.sum_fiberwise' univ (fun r : ι → Seed A K K' => resample r v) F, Finset.sum_div]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hfil : (univ.filter fun r : ι → Seed A K K' => resample r v = v') =
      Fintype.piFinset fun i => univ.filter fun s : Seed A K K' => out s (v i) = v' i := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact funext_iff
  rw [hfil, Fintype.card_piFinset, Fintype.card_fun]
  unfold kern
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  ring

/-- The kernel identity for functions of pairs of words, with uniform first words. -/
private theorem sum_prod_kern (G : (ι → A) → (ι → A) → ℝ) :
    ∑ v : ι → A, ∑ v' : ι → A, (∏ i, kern K K' (v i) (v' i) / Fintype.card A) * G v v' =
      𝔼 v, 𝔼 r : ι → Seed A K K', G v (resample r v) := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [expect_resample_eq_sum v (G v), Finset.sum_div]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  ring

omit [DecidableEq A] in
/-- **Displacement by resampling** [OpenAI2026HamiltonianPermanent, Equation (5.3)]: by the
coordinate-exchange inequality, the mean squared distance between the images of a uniform word and
of its resampling is at most `1 - ρ` times the sum of the one-coordinate pair variances. -/
theorem expect_dist_resample_sq_le (hK : 0 < K + K') {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] (f : (ι → A) → Y) :
    𝔼 x, 𝔼 r : ι → Seed A K K', dist (f x) (f (resample r x)) ^ 2 ≤
      (1 - keep A K K') * ∑ i, 𝔼 x, 𝔼 c, dist (f x) (f (Function.update x i c)) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · have h (r : ι → Seed A K K') (x : ι → A) : resample r x = x := Subsingleton.elim _ _
    simp [h]
  rcases isEmpty_or_nonempty A with hA | hA
  · have : IsEmpty (ι → A) := ⟨fun x => hA.false (x (Classical.choice hi))⟩
    simp
  have := seed_nonempty hK (Classical.arbitrary A)
  have hex := Cslib.CAT0.sum_mul_dist_sq_le_sum_exchange (α := fun _ : ι => A)
    (fun _ a c => kern K K' a c / Fintype.card A)
    (fun _ a c => div_nonneg (by unfold kern; positivity) (Nat.cast_nonneg _))
    (fun _ a c => by rw [kern_comm]) f
  rw [sum_prod_kern (fun v v' => dist (f v) (f v') ^ 2)] at hex
  refine hex.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prod_kern (fun v v' => dist (f v) (f (Function.update v i (v' i))) ^ 2),
    Finset.mul_expect]
  refine Finset.expect_congr rfl fun v _ => ?_
  have heval := Fintype.expect_expect_update
    (fun r : ι → Seed A K K' => dist (f v) (f (Function.update v i (out (r i) (v i)))) ^ 2) i
  simp only [Function.update_self, Finset.expect_const univ_nonempty] at heval
  simp only [resample]
  rw [← heval, expect_seed hK (fun c => dist (f v) (f (Function.update v i c)) ^ 2) (v i)]
  simp

end Kernel

end Cslib.CAT0.Smoothing
