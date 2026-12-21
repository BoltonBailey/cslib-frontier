/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.DecisionTree.MonotoneRelevance
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Computability.QueryComplexity.NestedDegree
import CslibFrontier.Foundations.BooleanAnalysis.ChainHit
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.Data.Nat.Choose.Central

/-!
# The number of relevant variables of a monotone function of bounded decision-tree depth

Write `d = k + r` with `r` of order `√d`. At most `2 ^ k` coordinates occur in the first
`k` levels. Pad their set to at least `k` coordinates if possible and call the result `H`.
Fixing the bits in `H` leaves a Boolean function of the remaining variables. As the fixing
runs along a chain these functions are nested, by monotonicity.

Let `q i` be the largest order of a Fourier support containing a late variable `i` in any
of these restrictions, allowing every fixing. On each chain, the variables relevant somewhere
along the chain have total weight at most 20, giving `i` weight `2 ^ (-q i)`. For the reverse
estimate, follow a witness for a support of order `q i` through the first `k` queries. On
the resulting face, the coefficient has degree at most `r - q i` in the remaining fixed bits.
Changing that many bits suffices to make it nonzero. The chain counting lemma gives a hit
probability of at least `r / (256 * 2 ^ (d - q i))`. Multiplication by the weight cancels
the dependence on `q i`, so summing gives the bound.

These original results answer the decision-tree question in [Wellens2022], §§3.6 and 5.
Wegener's middle-layer construction, formalized in
`CslibFrontier.Computability.DecisionTree.MonotoneAddress`, gives the matching order of growth.
The constants here are chosen for simple finite estimates.

## Main results

* `Cslib.DecisionTree.sqrt_mul_card_relevant_le_of_monotone`: gives the square-root saving.
* `Cslib.DecisionTree.card_relevant_le_choose_of_monotone`: compares directly with the construction.

## References

* [J. Wellens, *Relationships between the number of inputs and other complexity measures
  of Boolean functions*][Wellens2022], §§3.6 and 5.
-/

public section

namespace Cslib.DecisionTree

open BitString QueryComplexity Finset Function

variable {ι : Type*} [DecidableEq ι]
variable {n : ℕ} {f : (Fin n → Bool) → Bool} {t : DecisionTree (Fin n) Bool} {k r : ℕ}

-- A coordinate i in a support S of some residual function can be made relevant
-- on a padded k-prefix in H by changing at most r − |S| additional bits.
private theorem exists_relevant_face (ht : t.Computes f) (hd : t.depth ≤ k + r)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hk : k ≤ #H)
    {i : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ supportsAt (fun z y => f (Hᶜ.piecewise y z)) i) :
    ∃ (P T : Finset (Fin n)) (z : BitString n), #P = k ∧ Disjoint P T ∧ #T + #S ≤ r ∧
      ∀ u : BitString n, (∀ j ∈ P, u j = z j) → ∃ w, (∀ j, j ∉ T → w j = u j) ∧
        ∃ x, f (Hᶜ.piecewise (update x i (!x i)) w) ≠ f (Hᶜ.piecewise x w) := by
  obtain ⟨hi, z, hz⟩ := mem_supportsAt.mp hS
  obtain ⟨Q, hQ, hq, u, hu, heu⟩ := exists_prefix_restriction t hd z
  obtain ⟨P, hQP, hP, hp⟩ := exists_subsuperset_card_eq (hQ.trans hH) hq hk
  have hdeg : (fun y => bitVal ℝ (f (P.piecewise z y))) ∈ lowDegree ℝ (Fin n) r := by
    simpa only [show ∀ y, u.eval (P.piecewise z y) = f (P.piecewise z y) from fun y =>
      (heu _ fun j hj => piecewise_eq_of_mem _ _ _ (hQP hj)).symm.trans (ht _)] using
      piecewise_mem_lowDegree (lowDegree_mono hu (comp_eval_mem_lowDegree (bitVal ℝ) u)) P z
  have he (y w : BitString n) :
      P.piecewise z (Hᶜ.piecewise y w) = Hᶜ.piecewise y (P.piecewise z w) :=
    funext fun j => if hj : j ∈ P then by simp [hj, hP hj] else by simp [piecewise, hj]
  obtain ⟨T, -, hT, ha⟩ := exists_face_fourierCoeff_ne_zero (L := Hᶜ) (S := S) (z := z) hdeg
    (by simpa only [he, piecewise_same] using hz)
  refine ⟨P, T \ P, z, hp, disjoint_sdiff_self_right,
    (Nat.add_le_add_right (card_le_card sdiff_subset) _).trans hT, fun u hu => ?_⟩
  obtain ⟨w, hw, hw'⟩ := ha u
  obtain ⟨x, hx⟩ := (exists_mem_fourierCoeff_ne_zero_iff
    (fun y => bitVal ℝ (f (Hᶜ.piecewise y (P.piecewise z w)))) i).mp
      ⟨S, hi, by simpa only [he] using hw'⟩
  exact ⟨P.piecewise z w,
    fun j hj => if hjP : j ∈ P then by simp [hjP, hu j hjP]
      else by simp [hjP, hw j fun h => hj (mem_sdiff.mpr ⟨h, hjP⟩)],
    x, fun h => hx (congrArg (bitVal ℝ) h)⟩

-- Sum lower bounds on the number of hits against a per-chain upper bound on total weight.
omit [DecidableEq ι] in
private theorem card_mul_le_of_weighted_hits {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (A : ι → Ω → Prop) [∀ i, DecidablePred (A i)] (q : ι → ℕ) {C d : ℕ}
    (hl : ∀ i ∈ s, r * Fintype.card Ω * 2 ^ q i ≤ 256 * 2 ^ d * #{z | A i z})
    (hu : ∀ z, ∑ i ∈ s with A i z, (2 : ℝ)⁻¹ ^ q i ≤ C) :
    r * #s ≤ 256 * C * 2 ^ d := by
  have h (i : ι) (hi : i ∈ s) : (r : ℝ) * Fintype.card Ω ≤
      256 * (2 : ℝ) ^ d * (#{z | A i z} * (2 : ℝ)⁻¹ ^ q i) := by
    rw [← mul_assoc, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hl i hi
  have hs : ∑ i ∈ s, (#{z | A i z} * (2 : ℝ)⁻¹ ^ q i) ≤ (Fintype.card Ω : ℝ) * C := by
    have hu' := sum_le_sum (s := (univ : Finset Ω)) fun z _ => hu z
    simp only [sum_filter, sum_const, nsmul_eq_mul, card_univ] at hu'
    rw [sum_comm] at hu'
    simpa only [← sum_filter, sum_const, nsmul_eq_mul] using hu'
  have hb := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  exact_mod_cast le_of_mul_le_mul_right
    (show (r : ℝ) * #s * Fintype.card Ω ≤ 256 * (C : ℝ) * 2 ^ d * Fintype.card Ω by linarith)
    (Nat.cast_pos.mpr Fintype.card_pos)

private theorem card_late (hf : Monotone f) (ht : t.Computes f) (hd : t.depth ≤ k + r)
    (hr : 0 < r) (hk : r ^ 2 ≤ k) (hk' : k ≤ 4 * r ^ 2)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hc : k ≤ #H)
    {s : Finset (Fin n)} (hl : ∀ i ∈ s, i ∉ H)
    (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    r * #s ≤ 256 * 20 * 2 ^ (k + r) := by
  classical
  let N := 16 * r ^ 2
  let F := fun z y => f (Hᶜ.piecewise y z)
  let A (i : Fin n) (z : Fin n → Fin N) := ∃ a : Fin (N + 1), ∃ x,
    F (chainCut z a.val) (update x i (!x i)) ≠ F (chainCut z a.val) x
  have : NeZero N := ⟨by positivity⟩
  refine card_mul_le_of_weighted_hits s A (fun i => (supportsAt F i).sup card) (fun i hi => ?_)
    fun z => sum_inv_two_pow_le_of_nested (fun a : Fin (N + 1) => F (chainCut z a.val))
      (fun a b hab x => hf fun j => by grind [piecewise, chainCut, Bool.le_iff_imp]) _ _
      (fun _ hi => (mem_filter.mp hi).2)
      fun _ _ a _ hi h => le_sup (f := card) (mem_supportsAt.mpr ⟨hi, chainCut z a.val, h⟩)
  have hne : (supportsAt F i).Nonempty := (supportsAt_nonempty_iff _ _).mpr <|
    let ⟨x, hx⟩ := hrel i hi
    ⟨x, x, show f (Hᶜ.piecewise (update x i (!x i)) x) ≠ f (Hᶜ.piecewise x x) by
      rwa [show Hᶜ.piecewise (update x i (!x i)) x = update x i (!x i) from
        funext fun j => by by_cases hj : j = i <;> simp [piecewise, hj, hl i hi], piecewise_same]⟩
  obtain ⟨S, hS, heq⟩ := exists_mem_eq_sup _ hne card
  obtain ⟨P, T, x, hp, hdis, hsum, hw⟩ := exists_relevant_face ht hd hH hc hS
  have hhit := card_mul_le_chainHit (r := r) P T (by omega) (by omega) (by omega) hdis x
    (fun w => ∃ y, F w (update y i (!y i)) ≠ F w y) hw
  rw [heq]
  exact (Nat.mul_le_mul_right _ hhit).trans <| by
    rw [mul_right_comm, mul_assoc 256, ← pow_add]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem card_mul_le_of_depth_split (hf : Monotone f) (ht : t.Computes f)
    (hd : t.depth ≤ k + r) (hr : 0 < r) (hk : r ^ 2 ≤ k) (hk' : k ≤ 4 * r ^ 2)
    {s : Finset (Fin n)} (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    r * #s ≤ 5121 * 2 ^ (k + r) := by
  have hearly : r * 2 ^ k ≤ 2 ^ (k + r) := by
    rw [pow_add, mul_comm r]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  by_cases hn : k ≤ #(univ : Finset (Fin n))
  · obtain ⟨H, hH, hc, hH'⟩ : ∃ H, (t.truncate k).allQueries ⊆ H ∧ k ≤ #H ∧ #H ≤ 2 ^ k := by
      rcases le_total k #((t.truncate k).allQueries) with h | h
      · exact ⟨_, Subset.rfl, h, (t.card_allQueries_truncate_lt k).le⟩
      obtain ⟨H, hsub, -, he⟩ := exists_subsuperset_card_eq (subset_univ _) h hn
      exact ⟨H, hsub, he.ge, he.trans_le Nat.lt_two_pow_self.le⟩
    have hlate := card_late hf ht hd hr hk hk' hH hc (s := s \ H)
      (fun _ hi => (mem_sdiff.mp hi).2) (fun i hi => hrel i (mem_sdiff.mp hi).1)
    have hsplit := Nat.mul_le_mul_left r (card_le_card_sdiff_add_card (s := s) (t := H))
    have hHbound := (Nat.mul_le_mul_left r hH').trans hearly
    nlinarith
  · have hbound := (Nat.mul_le_mul_left r ((card_le_card (subset_univ s)).trans
      ((le_of_not_ge hn).trans Nat.lt_two_pow_self.le))).trans hearly
    omega

private theorem card_mul_le_of_monotone_fin (hf : Monotone f) {d : ℕ}
    (ht : t.Computes f) (hd : t.depth ≤ d) (hd' : 9 ≤ d)
    {s : Finset (Fin n)} (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    d.sqrt * #s ≤ 7682 * 2 ^ d := by
  let r := d.sqrt - 1
  have hs : 3 ≤ d.sqrt := Nat.le_sqrt.mpr (by omega)
  have hr : r + 1 = d.sqrt := by omega
  have h₁ := Nat.sqrt_le d
  have h₂ := Nat.lt_succ_sqrt d
  have hkd : d - r + r = d := Nat.sub_add_cancel (by nlinarith)
  have hsplit := card_mul_le_of_depth_split hf ht (hkd.symm ▸ hd) (by omega)
    (by nlinarith) (by nlinarith) hrel
  rw [hkd] at hsplit
  nlinarith

variable [Finite ι] {g : (ι → Bool) → Bool} {s : Finset ι}

/-- For every depth budget `d`, a monotone Boolean function uses at most a constant times
`2 ^ d / √d` relevant coordinates. In particular the limsup in [Wellens2022] §3.6 is zero. -/
theorem sqrt_mul_card_relevant_le_of_monotone (hg : Monotone g) {d : ℕ}
    (hd : complexity g ≤ d) (hs : ∀ i ∈ s, ∃ x, g (update x i (!x i)) ≠ g x) :
    d.sqrt * #s ≤ 7682 * 2 ^ d := by
  rcases lt_or_ge d 9 with h | h
  · have hl : d.sqrt < 3 := Nat.sqrt_lt.mpr h
    have ht : #s < 326 := card_relevant_lt_of_monotone (k := 8) (b := 0) hg (by omega) hs
    have hp : 0 < 2 ^ d := by positivity
    nlinarith
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨u, hu, hud⟩ := complexity_le_iff.mp hd
  rw [← card_map (f := e.toEmbedding) (s := s)]
  refine card_mul_le_of_monotone_fin (f := fun y => g (y ∘ e)) (t := u.mapQueries e)
    (fun _ _ hxy => hg fun i => hxy (e i)) (fun y => (eval_mapQueries _ _ _).trans (hu _))
    ((depth_mapQueries _ _).trans_le hud) h fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  obtain ⟨x, hx⟩ := hs i hi
  exact ⟨x ∘ e.symm, by simpa [update_comp_eq_of_injective _ e.injective, comp_assoc] using hx⟩

private theorem two_pow_le_sqrt_mul_choose (k : ℕ) :
    2 ^ (k + 1) ≤ 8 * (k + 1).sqrt * k.choose (k / 2) := by
  rcases lt_or_ge k 3 with hk | hk
  · rw [mul_assoc]
    exact (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ 3)).trans
      (Nat.le_mul_of_pos_right 8 (Nat.mul_pos (Nat.sqrt_pos.2 (by omega))
        (Nat.choose_pos (Nat.div_le_self k 2))))
  let m := k / 2
  let r := (k + 1).sqrt
  have hpow : 2 ^ (2 * m) ≤ 2 * r * m.centralBinom :=
    (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp <| by
      rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, pow_mul, mul_pow]
      exact (Nat.sixteen_pow_le_mul_centralBinom_sq m).trans <| Nat.mul_le_mul_right _ <| by
        nlinarith [Nat.le_sqrt.mpr (show 2 ^ 2 ≤ k + 1 by omega), Nat.lt_succ_sqrt (k + 1),
          show 4 * m + 1 ≤ 2 * (k + 1) by omega]
  calc 2 ^ (k + 1) ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 * 2 ^ (2 * m) := by ring
    _ ≤ 4 * (2 * r * k.choose m) := Nat.mul_le_mul_left _ (hpow.trans
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega : 2 * m ≤ k))))
    _ = 8 * r * k.choose m := by ring

/-- Matching the middle-layer addressing construction up to an absolute constant,
for all input dimensions and all positive depth bounds. -/
theorem card_relevant_le_choose_of_monotone (hg : Monotone g) (hd : complexity g ≤ k + 1)
    (hs : ∀ i ∈ s, ∃ x, g (update x i (!x i)) ≠ g x) :
    #s ≤ 61456 * k.choose (k / 2) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.sqrt_pos.mpr (Nat.succ_pos k))
  exact (sqrt_mul_card_relevant_le_of_monotone hg hd hs).trans
    ((Nat.mul_le_mul_left _ (two_pow_le_sqrt_mul_choose k)).trans_eq (by ring))

end Cslib.DecisionTree
