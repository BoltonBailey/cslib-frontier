/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# Stability Below Half for Bounded-Degree Haar Graphs in Bounded Exponent

Proves stability below the critical size threshold (`Fintype.card G ≤ #A + #B + d`) in finite
abelian groups annihilated by `q > 0`: a one-sided product isoperimetric smoothing along cyclic
orbits bounds the minority in each paired coset block by its deficit, and rounding to the majority
side yields a near-spanning independent set.

## Main results

* `Cslib.haar_stability`
-/

open Finset

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

section Averaging

variable {V : Type*} [AddCommGroup V]

private def avg (q : ℕ) (s : V) (f : V → ℚ) (x : V) : ℚ :=
  (∑ i ∈ range q, f (x + i • s)) / (q : ℚ)

private theorem orbit_osc (q : ℕ) (u v : ℕ → ℚ) (hu : u q = u 0)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u (i + 1) - u i ≤ v i) (j : ℕ) (hj : j < q) :
    (u j - u 0) ^ 2 ≤ (∑ i ∈ range q, v i) ^ 2 := by
  have arc (k n : ℕ) : u (k + n) - u k ≤ ∑ i ∈ range n, v (k + i) := by
    simpa only [add_assoc, sum_range_sub (fun i => u (k + i)), add_zero] using
      sum_le_sum (s := range n) fun i _ => hd (k + i)
  have hp : u j - u 0 ≤ ∑ i ∈ range j, v i := by simpa only [zero_add] using arc 0 j
  have hn : u 0 - u j ≤ ∑ i ∈ range (q - j), v (j + i) := by
    simpa only [Nat.add_sub_of_le hj.le, hu] using arc j (q - j)
  have he : (∑ i ∈ range j, v i) + ∑ i ∈ range (q - j), v (j + i) = ∑ i ∈ range q, v i := by
    simpa only [Nat.add_sub_of_le hj.le] using (sum_range_add v j (q - j)).symm
  have := sum_nonneg (s := range j) fun i _ => hv i
  have := sum_nonneg (s := range (q - j)) fun i _ => hv (j + i)
  apply sq_le_sq' <;> linarith

private theorem increment_bound (a b e w c c' : ℚ) (hb : 0 ≤ b) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2)
    (ha : a ≤ 1 / 4) (h : a ≤ c * b + w + (b + e) ^ 2) : a ≤ c' * b + (w + e) := by
  have h1 : 1 ≤ c' := le_of_sq_le_sq (by nlinarith) (hc.trans hc')
  by_cases hle : a ≤ c * b + w
  · nlinarith only [hle, hc', hb, he]
  have hs : a ^ 2 ≤ (c * b + w) ^ 2 + (b + e) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show a + (c * b + w) ≤ 1 by linarith)
      (sub_nonneg.mpr (le_of_not_ge hle)), h]
  apply le_of_sq_le_sq _ (by nlinarith only [hc, hc', hb, hw, he])
  nlinarith only [hs, mul_le_mul_of_nonneg_right hstep (sq_nonneg b),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hb) hw,
    mul_nonneg hw he, mul_le_mul_of_nonneg_right h1 (mul_nonneg hb he)]

private theorem avg_step (q : ℕ) (s : V) (f b e w : V → ℚ) (c c' : ℚ) (hq : 0 < q)
    (hs : q • s = 0) (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x, 0 ≤ e x)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, f x * (1 - f x) ≤ (q : ℚ) * (c * b x + w x))
    (hd : ∀ x, f (x + s) - f x ≤ b x + e x) (x : V) :
    avg q s f x * (1 - avg q s f x) ≤
      (q : ℚ) * (c' * avg q s b x + (avg q s w x + avg q s e x)) := by
  let S (v : V → ℚ) := ∑ i ∈ range q, v (x + i • s)
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hu : avg q s f x * (q : ℚ) = S f := div_mul_cancel₀ _ hq'.ne'
  have hv (j : ℕ) (hj : j ∈ range q) :
      f (x + j • s) * (1 - 2 * f x) + f x ^ 2 ≤
        (q : ℚ) * (c * b (x + j • s) + w (x + j • s)) + (S b + S e) ^ 2 := by
    have h := orbit_osc q (fun i => f (x + i • s))
      (fun i => b (x + i • s) + e (x + i • s)) (by simp [hs])
      (fun i => add_nonneg (hb _) (he _)) (fun i => by
        simpa only [succ_nsmul, ← add_assoc] using hd (x + i • s)) j (mem_range.mp hj)
    rw [sum_add_distrib, zero_smul, add_zero] at h
    dsimp only [S]
    nlinarith only [hp (x + j • s), h]
  have h := sum_le_sum hv
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul, sum_add_distrib,
    ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  change S f * _ + _ ≤ (q : ℚ) * (c * S b + S w) + _ at h
  rw [← hu] at h
  rw [show (q : ℚ) * (c' * avg q s b x + (avg q s w x + avg q s e x)) = c' * S b + (S w + S e) by
    simp only [avg, S, mul_add, mul_left_comm (q : ℚ) c', mul_div_cancel₀ _ hq'.ne']]
  refine increment_bound _ _ _ _ c c' (sum_nonneg fun _ _ => hb _)
    (sum_nonneg fun _ _ => he _) (sum_nonneg fun _ _ => hw _) hc hc' hstep
    (by nlinarith [sq_nonneg (2 * avg q s f x - 1)]) (le_of_mul_le_mul_left ?_ hq')
  nlinarith only [h, mul_nonneg hq'.le (sq_nonneg (avg q s f x - f x))]

private theorem avg_total [Fintype V] (q : ℕ) (s : V) (f : V → ℚ) (hq : 0 < q) :
    ∑ x, avg q s f x = ∑ x, f x := by
  have h (i : ℕ) : ∑ x, f (x + i • s) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (i • s)) f
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm _ (∑ x, f x), mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hq.ne'), mul_one]

private theorem avg_period (q : ℕ) (s : V) (f : V → ℚ) (hs : q • s = 0)
    (H : AddSubgroup V) (hp : ∀ g ∈ H, ∀ x, f (x + g) = f x) :
    ∀ g ∈ H ⊔ AddSubgroup.zmultiples s, ∀ x, avg q s f (x + g) = avg q s f x := by
  have h : Function.Periodic (avg q s f) s := fun x => by
    have eq := sum_range_sub (fun i => f (x + i • s)) q
    rw [sum_sub_distrib, hs, zero_smul, sub_self] at eq
    simp only [succ_nsmul, ← add_assoc, add_right_comm x _ s] at eq
    exact congrArg (· / (q : ℚ)) (sub_eq_zero.mp eq)
  intro g hg x
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hg
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  rw [← add_assoc, h.zsmul n]
  simp only [avg, add_right_comm x y, hp y hy]

private theorem avg_drop (q : ℕ) (s t : V) (f b e : V → ℚ)
    (hd : ∀ x, f (x + t) - f x ≤ b x + e x) (x : V) :
    avg q s f (x + t) - avg q s f x ≤ avg q s b x + avg q s e x := by
  unfold avg
  rw [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => add_right_comm x t (i • s) ▸ hd _)
    (Nat.cast_nonneg _)

end Averaging

omit [Fintype G] [DecidableEq G] in
private theorem avg_pos (q : ℕ) (s : G) {f : G → ℚ} (h : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ avg q s f x :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)

private def Smooth (A B : Finset G) (z : G) (q d : ℕ) (c : ℚ) (H : AddSubgroup G)
    (n : ℕ) : Prop :=
  ∃ f b w : G → ℚ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, 0 ≤ w x) ∧
    (∑ x, f x) = #A ∧ (∑ x, b x) ≤ (d : ℚ) + reps A B z ∧ (∑ x, w x) = n ∧
    (∀ g ∈ H, ∀ x, f (x + g) = f x) ∧
    (∀ x, f x * (1 - f x) ≤ (q : ℚ) * (c * b x + w x)) ∧
    ∀ t : G, ∃ e : G → ℚ, (∀ x, 0 ≤ e x) ∧ (∑ x, e x) = reps A B t ∧
      ∀ x, f (x + (t - z)) - f x ≤ b x + e x

private theorem smooth_start (A B : Finset G) (z : G) (q d : ℕ) (c : ℚ) (hc : 0 ≤ c)
    (h : Fintype.card G ≤ #A + #B + d) : Smooth A B z q d c ⊥ 0 := by
  let I (S : Finset G) (x : G) : ℚ := if x ∈ S then 1 else 0
  have pos (S : Finset G) (x : G) : 0 ≤ I S x := by by_cases hx : x ∈ S <;> simp [I, hx]
  have total (S : Finset G) (e : G ≃ G) : ∑ x, I S (e x) = (#S : ℚ) :=
    (Equiv.sum_comp e (I S)).trans (by simp [I])
  let U := {y ∈ Bᶜ | z - y ∉ A}
  have hU : #U ≤ d + reps A B z := by
    have := holes_bound A B z
    dsimp only [U]
    omega
  refine ⟨I A, fun x => I U (z - x), fun _ => 0, pos A, fun _ => pos U _, fun _ => le_rfl,
    total A (Equiv.refl _), (total U (Equiv.subLeft z)).le.trans (by exact_mod_cast hU),
    by simp, by simp, fun x => ?_, fun t => ⟨fun x => I {y ∈ A | t - y ∈ B} (x + (t - z)),
      fun _ => pos _ _, total _ (Equiv.addRight _), fun x => ?_⟩⟩
  · have hz : I A x * (1 - I A x) = 0 := by by_cases hx : x ∈ A <;> simp [I, hx]
    rw [hz, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (pos U (z - x)))
  · have he : t - (x + (t - z)) = z - x := by grind
    simp only [I, U, mem_filter, mem_compl, he, sub_sub_cancel]
    split_ifs <;> grind

private theorem smooth_grow {A B : Finset G} {z : G} {q d n : ℕ} {c c' : ℚ} {H : AddSubgroup G}
    (h : Smooth A B z q d c H n) (hq : 0 < q) (t : G) (hs : q • (t - z) = 0)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2) :
    Smooth A B z q d c' (H ⊔ AddSubgroup.zmultiples (t - z)) (n + reps A B t) := by
  obtain ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, hp, hd⟩ := h
  obtain ⟨e, he, ht, hd'⟩ := hd t
  let M := avg q (t - z)
  refine ⟨M f, M b, fun x => M w x + M e x, avg_pos _ _ hf, avg_pos _ _ hb,
    fun x => add_nonneg (avg_pos _ _ hw x) (avg_pos _ _ he x),
    (avg_total _ _ _ hq).trans ha, (avg_total _ _ _ hq).le.trans hu,
    by simp only [M, sum_add_distrib, avg_total _ _ _ hq, hn, ht, Nat.cast_add],
    avg_period _ _ _ hs _ hi, avg_step q _ f b e w c c' hq hs hc hc' hstep hb he hw hp hd',
    fun u => ?_⟩
  obtain ⟨v, hv, hv', hdv⟩ := hd u
  exact ⟨M v, avg_pos _ _ hv, (avg_total _ _ _ hq).trans hv', avg_drop _ _ _ _ _ _ hdv⟩

private theorem smooth_mono {A B : Finset G} {z : G} {q d n : ℕ} {c c' : ℚ} {H : AddSubgroup G}
    (h : Smooth A B z q d c H n) (hc : c ≤ c') : Smooth A B z q d c' H n := by
  obtain ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, hp, hd⟩ := h
  exact ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, fun x =>
    (hp x).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hc (hb x)) _) (Nat.cast_nonneg _)), hd⟩

private theorem smooth_end {A B : Finset G} {z : G} {q d n R : ℕ} {H : AddSubgroup G}
    (h : Smooth A B z q d (2 * R) H n) (hh : 3 * #A ≤ 2 * Nat.card H) :
    #A ≤ 3 * q * (2 * R * (d + reps A B z) + n) := by
  classical
  obtain ⟨f, b, w, hf, _, _, ha, hu, hn, hi, hp, _⟩ := h
  let _ := Fintype.ofFinite H
  have hh' : 3 * (#A : ℚ) ≤ 2 * Fintype.card H := by
    exact_mod_cast Nat.card_eq_fintype_card (α := H) ▸ hh
  have ht := sum_le_sum (s := univ) fun x _ =>
    show f x ≤ 3 * (q : ℚ) * (2 * R * b x + w x) by
      have hx := sum_le_sum_of_subset_of_nonneg
        (subset_univ ((univ : Finset H).image fun y : H => x + (y : G))) (f := f) fun y _ _ => hf y
      rw [sum_image fun _ _ _ _ e => Subtype.ext (add_left_cancel e),
        sum_congr rfl fun (y : H) _ => hi y y.property x, sum_const, card_univ,
        nsmul_eq_mul, ha] at hx
      have hH : (0 : ℚ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
      have hb : 3 * f x ≤ 2 := by nlinarith only [hx, hh', hH]
      nlinarith only [hp x, mul_le_mul_of_nonneg_right hb (hf x)]
  rw [ha, ← mul_sum, sum_add_distrib, ← mul_sum, hn] at ht
  exact_mod_cast ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _) (by positivity))

open scoped Classical in
private theorem smooth_rank (A B D : Finset G) (z : G) (q d k R c : ℕ)
    (hq : 0 < q) (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hR : 0 < R) (hk : k ≤ R ^ 2)
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      c * (k - i) < #{x ∈ D | x - z ∉ H}) :
    ∃ (H : AddSubgroup G) (n : ℕ), 2 ^ k ≤ Nat.card H ∧ c * n ≤ ∑ x ∈ D, reps A B x ∧
      Smooth A B z q d (2 * R) H n ∧ ((∑ x ∈ D, reps A B x) = 0 → n = 0) := by
  let v (i : ℕ) := (R : ℚ) + (i : ℚ) / R
  have hr : (0 : ℚ) < R := by exact_mod_cast hR
  have hv (i : ℕ) : (R : ℚ) ≤ v i := le_add_of_nonneg_right (by positivity)
  have hm (i : ℕ) : v (i + 1) = v i + 1 / R := by simp [v, add_div, add_assoc]
  have hs (i : ℕ) : v i ≤ v (i + 1) := hm i ▸ le_add_of_nonneg_right (by positivity)
  have hinc (i : ℕ) : v i ^ 2 + 1 ≤ v (i + 1) ^ 2 := by
    have ht : 1 ≤ v i * (1 / R) := by
      simpa only [mul_div_cancel₀ _ hr.ne'] using
        mul_le_mul_of_nonneg_right (hv i) (show (0 : ℚ) ≤ 1 / R by positivity)
    rw [hm]
    nlinarith only [ht, sq_nonneg (1 / (R : ℚ))]
  obtain ⟨H, n, hh, hn, hu⟩ := grow_rank D z c k 1 ⊥ (reps A B)
    (fun i H n => Smooth A B z q d (v i) H n ∧ ((∑ x ∈ D, reps A B x) = 0 → n = 0))
    (by simp) ⟨smooth_start _ _ _ _ _ _ (hr.le.trans (hv 0)) h, fun _ => rfl⟩
    (fun i _ _ _ h => ⟨smooth_mono h.1 (hs i), h.2⟩)
    (fun i _ _ _ h t ht _ =>
      ⟨smooth_grow h.1 hq t (he _) (hr.le.trans (hv i)) (hs i) (hinc i), fun h0 => by
        have := single_le_sum (f := reps A B) (fun _ _ => Nat.zero_le _) ht
        have := h.2 h0
        omega⟩)
    (fun i hi H hH => hout i hi H (by simpa using hH))
  refine ⟨H, n, by simpa using hh, hn, smooth_mono hu.1 ?_, hu.2⟩
  have ht : (k : ℚ) / R ≤ R := (div_le_iff₀ hr).mpr (by
    rw [← sq]
    exact_mod_cast hk)
  dsimp only [v]
  linarith

open scoped Classical in
private theorem dispersed_deficit (A B D : Finset G) (q r k d R : ℕ) (hR : k ≤ R ^ 2) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hD : 0 < #D) (ha : #A ≤ #B)
    (ht : ∑ z ∈ D, reps A B z ≤ r * #A)
    (hk : Fintype.card G < 2 ^ (k + 1) ∨ 2 * #A < 2 ^ k)
    (hd : 2 * r ≤ #D)
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      ∀ z ∈ D, 32 * q * r * (k - i) < #{x ∈ D | x - z ∉ H}) :
    #A ≤ 16 * q * R * d := by
  classical
  by_contra! hbig
  obtain ⟨z, hz, hhalf, hmin⟩ := light_center A B D r hD hd ht
  have hholes := holes_bound A B z
  have hk' : 0 < k := by
    by_contra! hn
    simp only [show k = 0 by omega, pow_zero, zero_add, pow_one] at hk
    omega
  let u := min k R
  have hu' : k ≤ u ^ 2 := by
    simpa only [u, min_pow] using le_min (Nat.le_self_pow (by decide) _) hR
  have hu : 0 < u := by nlinarith only [hk', hu']
  have hsize : 32 * q * r * k < #D := by
    simpa only [Nat.sub_zero] using (hout 0 hk' ⊥ (by simp) z hz).trans_le (card_filter_le _ _)
  obtain ⟨H, n, hh, hn, hs, hzero⟩ := smooth_rank A B D z q d k u (32 * q * r) hq he h hu hu'
    fun i hi H hH => hout i hi H hH z hz
  have hcard : 3 * #A ≤ 2 * Nat.card H := by
    rcases hk with hk | hk
    · rw [pow_succ'] at hk
      rcases eq_or_ne H ⊤ with rfl | hne
      · rw [AddSubgroup.card_top, Nat.card_eq_fintype_card]
        omega
      · have := two_mul_card_le_of_ne_top hne
        omega
    · omega
  have hz' : 32 * q * u * reps A B z ≤ #A := by
    have hu'' : 32 * q * r * u ≤ #D :=
      (Nat.mul_le_mul_left (32 * q * r) (min_le_left k R)).trans hsize.le
    nlinarith only [Nat.mul_le_mul_right #A hu'', Nat.mul_le_mul_left (32 * q * u) hmin, hD]
  have hn' : 32 * q * n ≤ #A := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hzero (by simpa only [zero_mul, Nat.le_zero] using ht), mul_zero]
      exact Nat.zero_le _
    nlinarith only [hn, ht, hr]
  have hd' : 16 * q * u * d < #A :=
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_left (16 * q) (min_le_right k R))).trans_lt hbig
  nlinarith only [smooth_end hs hcard, hz', hn', hd']

open scoped Classical in
private theorem block_sizes (X Y D : Finset G) (q r j : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (hle : #X ≤ #Y) (hdeg : Deg X Y D r)
    (hk : Fintype.card G < 2 ^ (j + 1) ∨ 2 * #X < 2 ^ j) (hD : 0 < #D) (hd : 2 * r ≤ #D)
    (hout : ∀ i < j, ∀ K : AddSubgroup G, Nat.card K < 2 ^ (i + 1) →
      ∀ z ∈ D, 32 * q * r * (j - i) < #{x ∈ D | x - z ∉ K}) :
    #X + #Y ≤ Fintype.card G ∧ ∀ R : ℕ, j ≤ R ^ 2 ∨ 2 * #X < 2 ^ (R ^ 2) →
      #X ≤ 16 * q * R * (Fintype.card G - (#X + #Y)) := by
  let e := Fintype.card G - (#X + #Y)
  have bound (R : ℕ) (hR : j ≤ R ^ 2 ∨ 2 * #X < 2 ^ (R ^ 2)) : #X ≤ 16 * q * R * e := by
    refine dispersed_deficit X Y D q r (min j (R ^ 2)) e R (min_le_right _ _) hq he
      (Nat.sub_le_iff_le_add'.mp le_rfl) hD hle (total_reps _ _ _ _ hdeg) ?_ hd
      fun u hu K hK z hz =>
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (min_le_left _ _) u)).trans_lt
          (hout u (hu.trans_le (min_le_left _ _)) K hK z hz)
    by_cases h : j ≤ R ^ 2
    · simpa only [min_eq_left h] using hk
    · simpa only [min_eq_right (le_of_not_ge h)] using Or.inr (hR.resolve_left h)
  refine ⟨?_, bound⟩
  by_contra! hn
  have := card_le_univ Y
  have hu := bound j (Or.inl (Nat.le_self_pow (by decide) _))
  rw [show e = 0 from Nat.sub_eq_zero_of_le hn.le, mul_zero] at hu
  omega

omit [Fintype G] [DecidableEq G] in
private theorem carrier (D : Finset G) (k c : ℕ) :
    ∃ (j : ℕ) (H : AddSubgroup G) (T : Finset G), j ≤ k ∧ T ⊆ D ∧
      #D + c * j ≤ #T + c * k ∧ (j = k ∨ Nat.card H < 2 ^ (j + 1)) ∧
      (∀ x ∈ T, ∀ y ∈ T, x - y ∈ H) ∧
      ∀ i < j, ∀ K : AddSubgroup G, Nat.card K < 2 ^ (i + 1) →
        ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x - y ∈ K) → #U + c * (j - i) < #T := by
  classical
  let P (i : ℕ) := ∃ (K : AddSubgroup G) (U : Finset G), U ⊆ D ∧
    #D + c * i ≤ #U + c * k ∧ (i = k ∨ Nat.card K < 2 ^ (i + 1)) ∧
    ∀ x ∈ U, ∀ y ∈ U, x - y ∈ K
  have hk' : P k := ⟨⊤, D, Subset.rfl, le_rfl, Or.inl rfl, by simp⟩
  have h : ∃ i, P i := ⟨k, hk'⟩
  obtain ⟨H, T, hs, ht, hj, hd⟩ := Nat.find_spec h
  refine ⟨_, H, T, Nat.find_min' h hk', hs, ht, hj, hd, fun i hi K hk U hu he => ?_⟩
  by_contra! hn
  rw [Nat.mul_sub] at hn
  have := Nat.mul_le_mul_left c hi.le
  exact Nat.find_min h hi ⟨K, U, hu.trans hs, by omega, Or.inr hk, he⟩

omit [Fintype G] in
private theorem slice_shift (H : AddSubgroup G) [Fintype H] (A : Finset G) {x y : G}
    (h : x - y ∈ H) : #(slice H A x) = #(slice H A y) :=
  card_equiv (Equiv.addLeft (⟨x - y, h⟩ : H)) fun u => by
    simp only [mem_slice, Equiv.coe_addLeft, AddSubgroup.coe_add, ← add_assoc, add_sub_cancel]

private theorem block_deficit (A B : Finset G) (H : AddSubgroup G) [Fintype H] (s : G) (d : ℕ)
    (h : Fintype.card G ≤ #A + #B + d)
    (hl : ∀ x, #(slice H A x) + #(slice H B (s - x)) ≤ Fintype.card H) (x : G) :
    Fintype.card H ≤ #(slice H A x) + #(slice H B (s - x)) + d := by
  let g (y : G) := Fintype.card H - (#(slice H A y) + #(slice H B (s - y)))
  have hsum : (∑ y, g y) + Fintype.card H * (#A + #B) = Fintype.card H * Fintype.card G := by
    rw [← sum_pair H A B s, ← sum_add_distrib,
      sum_congr rfl fun y _ => Nat.sub_add_cancel (hl y), sum_const, card_univ, smul_eq_mul,
      mul_comm]
  have ge (u : H) : g (x + u.val) = g x :=
    congrArg (Fintype.card H - ·) (congrArg₂ (· + ·)
      (slice_shift H A (by simp)) (slice_shift H B (by simp)))
  have hg := sum_le_sum_of_subset (subset_univ (univ.image fun u : H => x + u.val)) (f := g)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext (add_left_cancel he)),
    sum_congr rfl fun u _ => ge u, sum_const, card_univ, smul_eq_mul] at hg
  have : g x ≤ d := by nlinarith only [hsum, hg, h, Fintype.card_pos (α := H)]
  exact Nat.sub_le_iff_le_add'.mp this

private theorem shrink (a c d j l : ℕ) (hl : 2 * c * (l + 1) * d < 2 ^ (l ^ 2))
    (hb : ∀ i : ℕ, j ≤ i ^ 2 ∨ 2 * a < 2 ^ (i ^ 2) → a ≤ c * i * d) : a ≤ c * l * d := by
  have hpow (i : ℕ) (hi : l ≤ i) : 2 * c * (i + 1) * d < 2 ^ (i ^ 2) := by
    induction i, hi using Nat.le_induction with
    | base => exact hl
    | succ i _ ih =>
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i ^ 2 + 1 ≤ (i + 1) ^ 2 by nlinarith))
      rw [pow_succ]
      nlinarith only [ih, Nat.zero_le (c * i * d)]
  have hp : ∃ i, a ≤ c * i * d := ⟨j, hb j (Or.inl (Nat.le_self_pow (by decide) _))⟩
  by_cases hs : Nat.find hp ≤ l
  · exact (Nat.find_spec hp).trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hs))
  have hsmall := hpow (Nat.find hp - 1) (by omega)
  have hsub := Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hp)
  exact (Nat.find_min hp (by omega : Nat.find hp - 1 < Nat.find hp)
    (hb _ (Or.inr (by nlinarith only [hsmall, hsub, Nat.find_spec hp])))).elim

private theorem round_cut (A B : Finset G) (H : AddSubgroup G) [Fintype H] (s : G) (c d : ℕ)
    (h : Fintype.card G ≤ #A + #B + d)
    (hl : ∀ x, min #(slice H A x) #(slice H B (s - x)) +
      c * (#(slice H A x) + #(slice H B (s - x))) ≤ c * Fintype.card H) :
    ∃ P Q : Finset G, #(A \ P) + #(B \ Q) ≤ c * d ∧
      ∀ a b, a + b - s ∈ H → (a ∈ P ↔ b ∉ Q) := by
  classical
  let P := univ.filter fun x => #(slice H B (s - x)) ≤ #(slice H A x)
  let Q := univ.filter fun y => s - y ∉ P
  have hp {x y : G} (he : x - y ∈ H) : x ∈ P ↔ y ∈ P := by
    have hh : (s - x) - (s - y) ∈ H := by simpa using H.neg_mem he
    simp only [P, mem_filter, mem_univ, true_and, slice_shift H A he, slice_shift H B hh]
  refine ⟨P, Q, ?_, fun a b he => by
    simp only [Q, mem_filter, mem_univ, true_and, not_not]
    exact hp (by rwa [sub_sub_eq_add_sub])⟩
  have pair (x : G) : #(slice H (A \ P) x) + #(slice H (B \ Q) (s - x)) +
      c * (#(slice H A x) + #(slice H B (s - x))) ≤ c * Fintype.card H := by
    have h₁ (u : H) : x + u.val ∈ P ↔ x ∈ P := hp (by simp)
    have h₂ (u : H) : s - x + u.val ∈ Q ↔ x ∉ P := by
      simp only [Q, mem_filter, mem_univ, true_and]
      exact not_congr (hp ((show s - (s - x + (u : G)) - x = -(u : G) by grind) ▸
        H.neg_mem u.property))
    have hu := hl x
    by_cases hx' : x ∈ P
    · rw [min_eq_right (by simpa [P] using hx')] at hu
      simpa [slice, h₁, h₂, hx'] using hu
    · rw [min_eq_left (le_of_not_ge (by simpa [P] using hx'))] at hu
      simpa [slice, h₁, h₂, hx'] using hu
  have ht := sum_le_sum (s := univ) fun x _ => pair x
  rw [sum_add_distrib, ← mul_sum, sum_pair, sum_pair, sum_const, card_univ, smul_eq_mul] at ht
  nlinarith only [ht, Nat.mul_le_mul_left (c * Fintype.card H) h, Fintype.card_pos (α := H)]

end Cslib.MissingSums

namespace Cslib

open MissingSums in
/-- Stability for the bipartite graph on two copies of a finite abelian group
with edges `a + b ∈ D`. Suppose `q` annihilates the group. Select `A` and `B` of
combined size at least the group order minus `d`, inducing maximum degree at most
`r`. Choose a binary scale `k` for the group order or twice the smaller side,
and a scale `l` with `32 * q * (l + 1) * d < 2 ^ (l ^ 2)`. For fixed `q` one can
take `l` of order the square root of the logarithm of `2 + d`.

Given at least `32 * q * r * k + 2 * r` labels, discard at most `32 * q * r * k`.
For the remaining labels `T`, there is an independent set `P, Q` missing at most
`16 * q * l * d` selected vertices. It takes exactly one endpoint of every
remaining edge. Whenever `0 < r` or `D.Nonempty`, `T` is nonempty, so each
remaining label's perfect matching makes `(P, Q)` a maximum independent set; for
`D = ∅` the graph is edgeless and `(univ, univ)` is already maximum. -/
public theorem haar_stability {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (q r k l d : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r)
    (hk : Fintype.card G < 2 ^ (k + 1) ∨ 2 * min #A #B < 2 ^ k)
    (hl : 32 * q * (l + 1) * d < 2 ^ (l ^ 2))
    (hd : 32 * q * r * k + 2 * r ≤ #D) :
    ∃ T P Q : Finset G, T ⊆ D ∧ 2 * r ≤ #T ∧ #D ≤ #T + 32 * q * r * k ∧
      #(A \ P) + #(B \ Q) ≤ 16 * q * l * d ∧ ∀ a b, a + b ∈ T → (a ∈ P ↔ b ∉ Q) := by
  obtain ⟨j, H, T, hj, ht, hc, hk', hd', hsp⟩ := carrier D k (32 * q * r)
  have ht' : 2 * r ≤ #T := by omega
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨∅, univ, univ, ht, ht', by omega,
      by simp only [sdiff_eq_empty_iff_subset.mpr (subset_univ _), card_empty, add_zero,
        Nat.zero_le], by simp⟩
  classical
  let _ := Fintype.ofFinite H
  have hcard := slice_card H T s fun t h => hd' _ h _ hs
  have hout (i) (hi : i < j) (K : AddSubgroup H) (hK : Nat.card K < 2 ^ (i + 1))
      (z : H) (_hz : z ∈ slice H T s) :
      32 * q * r * (j - i) < #{x ∈ slice H T s | x - z ∉ K} := by
    obtain ⟨J, W, _, hJ, hu, hw, hw'⟩ := lift_coset_filter H T s K z
    have := hsp i hi J (hJ.trans_lt hK) W hu hw'
    have := card_filter_add_card_filter_not (s := slice H T s) fun x => x - z ∈ K
    omega
  let N := Fintype.card H
  let C := 16 * q
  let Good (a b : ℕ) := a + b ≤ N ∧
    ∀ i : ℕ, j ≤ i ^ 2 ∨ 2 * a < 2 ^ (i ^ 2) → a ≤ C * i * (N - (a + b))
  have small (X Y : Finset H) (hle : #X ≤ #Y) (hdeg : Deg X Y (slice H T s) r)
      (hm : #X ≤ min #A #B) : Good #X #Y :=
    block_sizes X Y _ q r j hq (fun x => Subtype.ext (he x.val)) hle hdeg (by
      have hleH : Fintype.card H ≤ Fintype.card G := Fintype.card_subtype_le fun x => x ∈ H
      rcases Nat.card_eq_fintype_card (α := H) ▸ hk' with rfl | hlt
      · omega
      · exact Or.inl hlt)
      (hcard.symm ▸ card_pos.mpr ⟨s, hs⟩) (by omega) hout
  have pairs (x : G) : Good (min #(slice H A x) #(slice H B (s - x)))
      (max #(slice H A x) #(slice H B (s - x))) := by
    have := slice_card_le H A x
    have := slice_card_le H B (s - x)
    rcases le_total #(slice H A x) #(slice H B (s - x)) with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
      exact small _ _ hx (by simpa using slice_degree H A B T (deg_subset hab ht) x (s - x))
        (by omega)
    · rw [min_eq_right hx, max_eq_left hx]
      exact small _ _ hx (by simpa using slice_degree H B A T (deg_subset hba ht) (s - x) x)
        (by omega)
  have bound (x : G) : #(slice H A x) + #(slice H B (s - x)) ≤ Fintype.card H := by
    simpa only [min_add_max, N] using (pairs x).1
  obtain ⟨P, Q, hPQ, hp⟩ := round_cut A B H s (C * l) d h fun x => by
    have hx := (pairs x).2
    simp only [min_add_max, N] at hx
    have ht' := shrink _ C _ j l (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr (block_deficit A B H s d h bound x)))
      (by rwa [← mul_assoc 2])) hx
    rw [Nat.mul_sub] at ht'
    exact (Nat.le_sub_iff_add_le (Nat.mul_le_mul_left (C * l) (bound x))).mp ht'
  exact ⟨T, P, Q, ht, ht', by omega, hPQ, fun a b h => hp a b (hd' _ h _ hs)⟩

end Cslib
