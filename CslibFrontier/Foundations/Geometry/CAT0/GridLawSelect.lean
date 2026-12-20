/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawProfile
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Selecting a bounded, nearly flat grid

If a function of a word depends on only `m` coordinates, its maximum is at most
`|A| ^ m` times its mean when the function is nonnegative. Apply this bound to the
four words defining a square and the two words defining a distance. Averaging the
resulting bounds controls how often either flatness or the diameter bound fails.

## Main results

* `exists_good_grid` finds a positive-probability grid and a single background word
  with many profiles in a prescribed set. The grid satisfies `IsFlat` and the diameter bound.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.2.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

/-! ### Functions of few coordinates -/

/-- **A function of few coordinates is at most `|A|^|W|` times its mean.** -/
private theorem le_card_pow_mul_expect (W : Finset ι) (G : (ι → A) → ℝ) (hG0 : ∀ x, 0 ≤ G x)
    (hW : ∀ x x', (∀ i ∈ W, x i = x' i) → G x = G x') (x₀ : ι → A) :
    G x₀ ≤ (Fintype.card A : ℝ) ^ W.card * 𝔼 x, G x := by
  let H (a : W → A) := G (fun i => if h : i ∈ W then a ⟨i, h⟩ else x₀ i)
  have he (x : ι → A) : G x = H (fun i => x i) := hW _ _ fun i hi => by simp [hi]
  have hsum := Finset.single_le_sum (f := H) (fun _ _ => hG0 _) (Finset.mem_univ fun i : W => x₀ i)
  rw [← Finset.card_smul_expect, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Nat.cast_pow] at hsum
  simp_rw [he, Fintype.expect_restrict_coordinates]
  rwa [Subsingleton.elim (Subtype.fintype (· ∈ W)) (Finset.Subtype.fintype W)]

/-- Charge two words to the mean over all pairs, counting only their active letters. -/
private theorem le_pair_mean (W : Finset ι) (G : (ι → A) → (ι → A) → ℝ)
    (hn : ∀ x y, 0 ≤ G x y)
    (hW : ∀ {x x' y y'}, (∀ i ∈ W, x i = x' i) → (∀ i ∈ W, y i = y' i) → G x y = G x' y')
    (x₀ y₀ : ι → A) :
    G x₀ y₀ ≤ (Fintype.card A : ℝ) ^ (2 * W.card) * 𝔼 x, 𝔼 y, G x y := by
  rw [two_mul, pow_add, mul_assoc, Finset.mul_expect]
  exact (le_card_pow_mul_expect W (fun x => G x y₀) (fun x => hn x y₀)
    (fun _ _ h => hW h fun _ _ => rfl) x₀).trans <|
    mul_le_mul_of_nonneg_left (expect_le_expect fun x _ =>
      le_card_pow_mul_expect W (G x) (hn x) (fun _ _ h => hW (fun _ _ => rfl) h) y₀) (by positivity)

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem piecewise_agree {T J : Finset ι} {u u' x x' : ι → A} (hu : ∀ i ∈ T, u i = u' i)
    (hx : ∀ i ∈ T, x i = x' i) : ∀ i ∈ T, J.piecewise u x i = J.piecewise u' x' i := fun i hi => by
  by_cases hJ : i ∈ J <;> simp [Finset.piecewise, hJ, hu i hi, hx i hi]

/-! ### Flat grids -/

/-- A grid is `ε`-flat if every square spanned by two disjoint blocks of active coordinates has
defect at most `ε`. -/
@[expose] def IsFlat (L : GridLaw M ι A) (ε : ℝ) (ω : L.Ω) : Prop :=
  ∀ J S : Finset ι, J ⊆ L.act ω → S ⊆ L.act ω \ J → ∀ u v x y,
    sqDefect (L.g ω) J S u v x y ≤ ε

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem sqDefect_nonneg (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) (u v x y : ι → A) :
    0 ≤ sqDefect (L.g ω) J S u v x y :=
  quadDefect_nonneg _ _ _ _

/-- One square of a grid is at most `|A|^{4m}` times the mean square with the same blocks. -/
private theorem sqDefect_le (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) (u₀ v₀ x₀ y₀ : ι → A) :
    sqDefect (L.g ω) J S u₀ v₀ x₀ y₀ ≤ (Fintype.card A : ℝ) ^ (4 * (L.act ω).card) *
      𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y := by
  let T := L.act ω
  let Q := sqDefect (L.g ω) J S
  have hdep {u u' v v' x x' y y' : ι → A} (hu : ∀ i ∈ T, u i = u' i)
      (hv : ∀ i ∈ T, v i = v' i) (hx : ∀ i ∈ T, x i = x' i) (hy : ∀ i ∈ T, y i = y' i) :
      Q u v x y = Q u' v' x' y' := by
    have hS := piecewise_agree (J := S) hy hx
    unfold Q sqDefect
    rw [L.dummy ω _ _ (piecewise_agree hu hx), L.dummy ω _ _ (piecewise_agree hu hS),
      L.dummy ω _ _ (piecewise_agree hv hS), L.dummy ω _ _ (piecewise_agree hv hx)]
  have self (z : ι → A) : ∀ i ∈ T, z i = z i := fun _ _ => rfl
  have hn := L.sqDefect_nonneg ω J S
  rw [show 4 * T.card = 2 * T.card + 2 * T.card by omega, pow_add, mul_assoc,
    Finset.mul_expect]
  refine (le_pair_mean T (fun u v => Q u v x₀ y₀) (fun u v => hn u v _ _)
    (fun hu hv => hdep hu hv (self _) (self _)) u₀ v₀).trans
    (mul_le_mul_of_nonneg_left (expect_le_expect fun u _ => ?_) (by positivity))
  rw [Finset.mul_expect]
  exact expect_le_expect fun v _ => le_pair_mean T (Q u v) (hn u v)
    (hdep (self u) (self v)) x₀ y₀

/-! ### Markov bounds -/

omit [Nonempty A] in
private theorem mean_sqDefect_nonneg (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) :
    0 ≤ 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        L.sqDefect_nonneg ω _ _ _ _ _ _

/-- The sum over all block sizes of the mean squares with those block sizes. -/
private noncomputable def defSum (L : GridLaw M ι A) (m : ℕ) (ω : L.Ω) : ℝ :=
  ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), 𝔼 J ∈ (L.act ω).powersetCard j,
    𝔼 S ∈ (L.act ω \ J).powersetCard k, 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y

omit [Nonempty A] in
private theorem E_defSum (L : GridLaw M ι A) (m : ℕ) :
    L.E (L.defSum m) = ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L.defect j k := by
  simp only [E, defSum, defect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] in
/-- Bound any one block by the sum of the uniform averages over all block sizes. -/
private theorem le_sum_block_means {T S : Finset ι} {m : ℕ} (hT : T.card ≤ m) (hS : S ⊆ T)
    (f : Finset ι → ℝ) (hf : ∀ J, 0 ≤ f J) :
    f S ≤ 2 ^ m * ∑ k ∈ range (m + 1), 𝔼 J ∈ T.powersetCard k, f J := by
  have hc : (T.powersetCard S.card).card ≤ 2 ^ m := card_powersetCard S.card T ▸
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hT)
  have h := single_le_sum (f := f) (fun J _ => hf J) (mem_powersetCard.2 ⟨hS, rfl⟩)
  rw [← card_smul_expect, nsmul_eq_mul] at h
  have hn k : 0 ≤ 𝔼 J ∈ T.powersetCard k, f J := expect_nonneg fun J _ => hf J
  exact h.trans <| mul_le_mul (by exact_mod_cast hc)
    (single_le_sum (f := fun k => 𝔼 J ∈ T.powersetCard k, f J) (fun k _ => hn k)
      (mem_range.mpr (Nat.lt_succ_of_le ((card_le_card hS).trans hT))))
    (hn _) (by positivity)

/-- **Markov's inequality for flatness**: a grid with `m` active coordinates that is not `ε`-flat
has `ε < |A|^{4m} 4^m ∑_{j,k ≤ m} 𝔼 (defects)`. -/
private theorem lt_of_not_isFlat (L : GridLaw M ι A) {m : ℕ} {ω : L.Ω} (hm : (L.act ω).card = m)
    {ε : ℝ} (h : ¬ L.IsFlat ε ω) :
    ε < (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m * L.defSum m ω := by
  unfold IsFlat at h
  push Not at h
  obtain ⟨J, S, hJ, hS, u, v, x, y, hlt⟩ := h
  have hnn := L.mean_sqDefect_nonneg ω
  let Q J S := 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y
  let B J' := ∑ k ∈ range (m + 1), 𝔼 S' ∈ (L.act ω \ J').powersetCard k, Q J' S'
  have h2 : B J ≤ 2 ^ m * L.defSum m ω := by
    simpa only [B, Q, defSum, expect_sum_comm] using
      le_sum_block_means hm.le hJ B fun _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => hnn _ _
  rw [mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  exact (hlt.trans_le (hm ▸ L.sqDefect_le ω J S u v x y)).trans_le <|
    mul_le_mul_of_nonneg_left ((le_sum_block_means ((card_le_card sdiff_subset).trans hm.le) hS
      (Q J) (hnn J)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)

omit [Nonempty A] in
/-- The pair variance of all active coordinates is the mean squared distance of two uniform
words. -/
private theorem pv_act (L : GridLaw M ι A) (ω : L.Ω) :
    pv (L.g ω) (L.act ω) = 𝔼 x, 𝔼 y, dist (L.g ω x) (L.g ω y) ^ 2 := by
  unfold pv
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [L.dummy ω ((L.act ω).piecewise y x) y fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi]

/-- **Markov's inequality for the diameter**: if two words of a grid with `m` active coordinates
are more than `R` apart, then `R² < |A|^{2m} PV_{act}`. -/
private theorem sq_lt_of_dist_lt (L : GridLaw M ι A) {m : ℕ} {ω : L.Ω} (hm : (L.act ω).card = m)
    {R : ℝ} (hR : 0 ≤ R) {x₀ y₀ : ι → A} (h : R < dist (L.g ω x₀) (L.g ω y₀)) :
    R ^ 2 < (Fintype.card A : ℝ) ^ (2 * m) * pv (L.g ω) (L.act ω) := by
  rw [pv_act, ← hm]
  refine (pow_lt_pow_left₀ h hR two_ne_zero).trans_le (le_pair_mean (L.act ω)
    (fun x y => dist (L.g ω x) (L.g ω y) ^ 2) (fun _ _ => sq_nonneg _) ?_ x₀ y₀)
  intro x x' y y' hx hy
  rw [L.dummy ω x x' hx, L.dummy ω y y' hy]

omit [Nonempty A] in
/-- With `m` active coordinates on the support, `V_m` is the mean pair variance of all of them. -/
private theorem V_eq_E_pv_act (L : GridLaw M ι A) {m : ℕ}
    (hm : ∀ ω, 0 < L.p ω → (L.act ω).card = m) :
    L.V m = L.E fun ω => pv (L.g ω) (L.act ω) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (L.p_nonneg ω).lt_or_eq with hp | hp
  · beta_reduce
    rw [← hm ω hp, Finset.powersetCard_self, Finset.expect_singleton]
  · rw [← hp, zero_mul, zero_mul]

/-- **Selecting a good grid** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2]. Let each grid of
positive mass have `m ≥ 1` active coordinates, and let `P` be the probability that the profile of a
uniform active coordinate at a uniform background lies in `K`. If the defects and `V_m` are small
enough, some grid of positive probability is `ε`-flat, has diameter at most `R`, and has at least
`m P / 2` active coordinates whose profile at a common background word `x` lies in `K`. -/
theorem exists_good_grid (L : GridLaw M ι A) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ ω, 0 < L.p ω → (L.act ω).card = m)
    (K : (A → A → ℝ) → Prop) [DecidablePred K] {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R)
    (hsmall : (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m / ε *
        (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L.defect j k) +
      (Fintype.card A : ℝ) ^ (2 * m) / R ^ 2 * L.V m <
        L.profE (fun d => if K d then 1 else 0) / 2) :
    ∃ ω, 0 < L.p ω ∧ ∃ x, L.IsFlat ε ω ∧ (∀ u v, dist (L.g ω u) (L.g ω v) ≤ R) ∧
      (m : ℝ) * L.profE (fun d => if K d then 1 else 0) / 2 ≤
        ((L.act ω).filter fun i => K (prof (L.g ω) i x)).card := by
  set P := L.profE fun d => if K d then 1 else 0
  set c₁ := (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m
  set c₂ := (Fintype.card A : ℝ) ^ (2 * m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  by_contra hne
  push Not at hne
  let F ω := c₁ / ε * L.defSum m ω
  let B ω := c₂ / R ^ 2 * pv (L.g ω) (L.act ω)
  have hmean : P ≤ ∑ ω, L.p ω * (P / 2 + F ω + B ω) := by
    refine sum_le_sum fun ω _ => ?_
    rcases (L.p_nonneg ω).lt_or_eq with hp | hp
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      beta_reduce
      rw [expect_comm]
      refine expect_le univ_nonempty fun x _ => ?_
      rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, hm ω hp]
      have hmax : (((L.act ω).filter fun i => K (prof (L.g ω) i x)).card : ℝ) / m ≤ 1 :=
        (div_le_iff₀ hm0).2 (by rw [one_mul, ← hm ω hp]; exact_mod_cast card_filter_le _ _)
      have hf : 0 ≤ F ω := mul_nonneg (by positivity) <| sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
          L.mean_sqDefect_nonneg ω _ _
      have hb : 0 ≤ B ω := mul_nonneg (by positivity) <|
        expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
      have hP0 : 0 ≤ P := sum_nonneg fun ω' _ => mul_nonneg (L.p_nonneg ω') <|
        expect_nonneg fun _ _ => expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
      by_cases hflat : L.IsFlat ε ω
      · by_cases hbdd : ∀ u v, dist (L.g ω u) (L.g ω v) ≤ R
        · exact (div_le_iff₀ hm0).2 (by nlinarith [hne ω hp x hflat hbdd])
        push Not at hbdd
        obtain ⟨a, b, hab⟩ := hbdd
        have hB1 : 1 < B ω := by
          rw [show B ω = c₂ * pv (L.g ω) (L.act ω) / R ^ 2 from div_mul_eq_mul_div ..,
            one_lt_div (sq_pos_of_pos hR)]
          exact L.sq_lt_of_dist_lt (hm ω hp) hR.le hab
        linarith
      have hF1 : 1 < F ω := by
        rw [show F ω = c₁ * L.defSum m ω / ε from div_mul_eq_mul_div .., one_lt_div hε]
        exact L.lt_of_not_isFlat (hm ω hp) hflat
      linarith
    · rw [← hp, zero_mul, zero_mul]
  simp only [F, B, mul_add, sum_add_distrib, ← sum_mul, L.p_sum, one_mul, ← Finset.mul_sum,
    mul_left_comm (L.p _) (c₁ / ε), mul_left_comm (L.p _) (c₂ / R ^ 2)] at hmean
  rw [show ∑ ω, L.p ω * L.defSum m ω = _ from E_defSum L m,
    show ∑ ω, L.p ω * pv (L.g ω) (L.act ω) = L.V m from (V_eq_E_pv_act L hm).symm] at hmean
  linarith

end Cslib.CAT0.GridLaw
