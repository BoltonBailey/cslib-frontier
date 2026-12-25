/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage

/-!
# The `k`-th largest value, padded with zeros

`Finset.kthLargest k s h` is the `k`-th largest member of the multiset of values `h x`, `x ∈ s`,
padded with infinitely many zeros. It is the largest value `h x` that is reached or exceeded by at
least `k` of the values, or `0` if that is larger. So it is nonnegative, and it is `0` when fewer
than `k` of the values are positive. This is the order statistic `rank_k` of the detectors in the
OpenAI preprint [OpenAI2026LogSpace, Section 4.2].

It is characterized by threshold counts: for `0 < k` and `0 ≤ t`, the `k`-th largest value exceeds
`t` exactly when at least `k` values exceed `t` (`Finset.lt_kthLargest_iff`), and for `0 < t` it
is at least `t` exactly when at least `k` values are at least `t` (`Finset.le_kthLargest_iff`).

Capping every value at a nonnegative threshold caps the `k`-th largest value at the same
threshold. Nonnegativity of the cap preserves the zero padding. Input values may
be negative, and the retained cardinality may be smaller than the requested rank.

## Main definitions

* `Finset.kthLargest`: the `k`-th largest value, padded with zeros.
* `Finset.abs_le_kthLargest_one`: absolute values are bounded by the full-slice maximum.

## Main results

* `Finset.kthLargest_nonneg`, `Finset.kthLargest_le`: bounds.
* `Finset.kthLargest_congr`: congruence under pointwise equality on `s`.
* `Finset.kthLargest_preimage`: positive order statistics under an index embedding.
* `Finset.lt_kthLargest_iff`, `Finset.le_kthLargest_iff`: the threshold characterizations.
* `Cslib.ForMathlib.Finset.kthLargest_eq_max_of_witness`,
  `Cslib.ForMathlib.Finset.kthLargest_eq_zero_of_forall_not_witness`: the `k`-th largest value
  from an element reached or exceeded by at least `k` values and exceeded by fewer, or `0` without
  one.
* `Finset.kthLargest_le_of_lt_imp`: comparing ranks of two functions through a threshold.
* `Finset.kthLargest_eq_of_eq_or_gt`: replacing values strictly above a bounded rank preserves it.
* `Finset.kthLargest_le_kthLargest_add`, `Finset.abs_kthLargest_sub_kthLargest_le`: stability
  under perturbation of the values.
* `Cslib.ForMathlib.Finset.kthLargest_map_zero`: monotone maps fixing zero commute with the
  padded order statistic; `Finset.kthLargest_min` is the case of an upper truncation.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 4.2 (preprint, not peer reviewed)
-/

public section

namespace Finset

variable {α R : Type*} [LinearOrder R] [Zero R]

/-- The **`k`-th largest value** of `h` on `s`, padded with zeros: the largest value `h x`,
`x ∈ s`, that at least `k` values `h w`, `w ∈ s`, reach or exceed, or `0` if that is larger. -/
@[expose] def kthLargest (k : ℕ) (s : Finset α) (h : α → R) : R :=
  (insert 0 ((s.filter fun x => k ≤ #{w ∈ s | h x ≤ h w}).image h)).max' (insert_nonempty _ _)

variable {k : ℕ} {s : Finset α} {h : α → R} {t : R}

theorem kthLargest_nonneg : 0 ≤ kthLargest k s h :=
  le_max' _ _ (mem_insert_self _ _)

/-- The `k`-th largest value is at most any nonnegative upper bound of the values. -/
theorem kthLargest_le (ht : 0 ≤ t) (hh : ∀ x ∈ s, h x ≤ t) : kthLargest k s h ≤ t := by
  refine max'_le _ _ _ fun a ha => ?_
  rcases mem_insert.mp ha with rfl | ha
  · exact ht
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hh x (mem_filter.mp hx).1

/-- `kthLargest` depends only on the values of the function on `s`. -/
theorem kthLargest_congr {f g : α → R} (hfg : ∀ x ∈ s, f x = g x) :
    kthLargest k s f = kthLargest k s g := by
  unfold kthLargest
  have hflt : (s.filter fun x => k ≤ #{w ∈ s | f x ≤ f w}) =
      s.filter fun x => k ≤ #{w ∈ s | g x ≤ g w} :=
    filter_congr fun x hx => by
      have hw : ({w ∈ s | f x ≤ f w} : Finset α) = {w ∈ s | g x ≤ g w} :=
        filter_congr fun w hw => by rw [hfg x hx, hfg w hw]
      rw [hw]
  have himg : (s.filter fun x => k ≤ #{w ∈ s | f x ≤ f w}).image f =
      (s.filter fun x => k ≤ #{w ∈ s | g x ≤ g w}).image g :=
    hflt ▸ image_congr fun x hx => hfg x (mem_filter.mp hx).1
  simp_rw [himg]

/-- A value of `s` reached or exceeded by at least `k` values is at most the `k`-th largest. -/
private theorem le_kthLargest_of_le_card {x : α} (hx : x ∈ s)
    (hk : k ≤ #{w ∈ s | h x ≤ h w}) : h x ≤ kthLargest k s h :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem h (mem_filter.mpr ⟨hx, hk⟩)))

omit [Zero R] in
/-- If at least `k > 0` values satisfy a threshold condition, so does the smallest of them, which
is reached or exceeded by all of them. -/
private theorem exists_le_card (hk : 0 < k) (p : R → Prop) [DecidablePred p]
    (hp : k ≤ #{x ∈ s | p (h x)}) :
    ∃ x ∈ s, p (h x) ∧ k ≤ #{w ∈ s | h x ≤ h w} := by
  have hne : ({x ∈ s | p (h x)} : Finset α).Nonempty := card_pos.mp (hk.trans_le hp)
  obtain ⟨x, hx, hmin⟩ := exists_min_image _ h hne
  obtain ⟨hxs, hpx⟩ := mem_filter.mp hx
  refine ⟨x, hxs, hpx, hp.trans (card_le_card fun w hw => ?_)⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hw).1, hmin w hw⟩

/-- Threshold characterization of `kthLargest` for any upward-closed predicate false at `0`. -/
private theorem kthLargest_threshold_iff {p : R → Prop} [DecidablePred p]
    (hk : 0 < k) (h0 : ¬p 0) (hmono : ∀ {a b}, p a → a ≤ b → p b) :
    p (kthLargest k s h) ↔ k ≤ #{x ∈ s | p (h x)} := by
  constructor
  · intro hp
    obtain ⟨a, ha, hpa⟩ : ∃ a ∈ _, p a := ⟨_, max'_mem _ _, hp⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact absurd hpa h0
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2.trans (card_le_card fun w hw => by
      obtain ⟨hws, hxw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hws, hmono hpa hxw⟩)
  · intro hcard
    obtain ⟨x, hxs, hpx, hkx⟩ := exists_le_card hk p hcard
    exact hmono hpx (le_kthLargest_of_le_card hxs hkx)

/-- **The `k`-th largest value exceeds `t ≥ 0`** exactly when at least `k > 0` values do. -/
theorem lt_kthLargest_iff (hk : 0 < k) (ht : 0 ≤ t) :
    t < kthLargest k s h ↔ k ≤ #{x ∈ s | t < h x} :=
  kthLargest_threshold_iff hk (not_lt.mpr ht) fun h hle => h.trans_le hle

/-- **The `k`-th largest value is at least `t > 0`** exactly when at least `k > 0` values are. -/
theorem le_kthLargest_iff (hk : 0 < k) (ht : 0 < t) :
    t ≤ kthLargest k s h ↔ k ≤ #{x ∈ s | t ≤ h x} :=
  kthLargest_threshold_iff hk (not_le.mpr ht) fun h hle => h.trans hle

/-- **A witness of the `k`-th largest value**: if the value of `x` is reached or exceeded by at
least `k` values and exceeded by fewer than `k`, the `k`-th largest value is `h x`, or `0` if
`h x` is negative. -/
theorem _root_.Cslib.ForMathlib.Finset.kthLargest_eq_max_of_witness {x : α}
    (hle : k ≤ #{w ∈ s | h x ≤ h w}) (hlt : #{w ∈ s | h x < h w} < k) :
    kthLargest k s h = max 0 (h x) := by
  have hk : 0 < k := Nat.zero_lt_of_lt hlt
  refine le_antisymm (not_lt.mp fun hgt => ?_) (max_le kthLargest_nonneg ?_)
  · refine not_le.mpr hlt (((lt_kthLargest_iff hk (le_max_left 0 (h x))).mp hgt).trans
      (card_le_card fun w hw => ?_))
    simp only [mem_filter] at hw ⊢
    exact ⟨hw.1, (le_max_right _ _).trans_lt hw.2⟩
  · rcases le_or_gt (h x) 0 with h0 | h0
    · exact h0.trans kthLargest_nonneg
    · exact (le_kthLargest_iff hk h0).mpr hle

/-- **Without a witness** (`Cslib.ForMathlib.Finset.kthLargest_eq_max_of_witness`), the `k`-th
largest value is `0`. -/
theorem _root_.Cslib.ForMathlib.Finset.kthLargest_eq_zero_of_forall_not_witness (hk : 0 < k)
    (hw : ∀ x ∈ s, k ≤ #{w ∈ s | h x ≤ h w} → k ≤ #{w ∈ s | h x < h w}) :
    kthLargest k s h = 0 := by
  refine le_antisymm (not_lt.mp fun hpos => ?_) kthLargest_nonneg
  have hmem := max'_mem (insert 0 ((s.filter fun x => k ≤ #{w ∈ s | h x ≤ h w}).image h))
    (insert_nonempty _ _)
  rcases mem_insert.mp hmem with h0 | hmem
  · exact hpos.ne' h0
  · obtain ⟨x, hx, hxe⟩ := mem_image.mp hmem
    obtain ⟨hxs, hxk⟩ := mem_filter.mp hx
    have hxe' : h x = kthLargest k s h := hxe
    exact (((lt_kthLargest_iff hk (hxe' ▸ hpos.le)).mpr (hw x hxs hxk))).ne hxe'

/-- The support has fewer than `k` elements if each supported score reaches a
threshold and reaching that threshold at the `k`-th score clears the support. -/
theorem card_filter_lt_of_kthLargest {support : α → Prop} [DecidablePred support]
    (hk : 0 < k) (hscore : ∀ x ∈ s, support x → t ≤ h x)
    (hclear : t ≤ kthLargest k s h → ∀ x ∈ s, ¬support x) :
    #{x ∈ s | support x} < k := by
  by_contra! hle
  obtain ⟨x, hxs, hs⟩ := filter_nonempty_iff.mp (card_pos.mp (hk.trans_le hle))
  have hlt : kthLargest k s h < t := lt_of_not_ge fun h => hclear h x hxs hs
  have ht := kthLargest_nonneg.trans_lt hlt
  have hc : k ≤ #{x ∈ s | t ≤ h x} :=
    hle.trans (card_le_card (monotone_filter_right s hscore))
  exact hclear ((le_kthLargest_iff hk ht).mpr hc) x hxs hs

open Classical in
/-- Taking the preimage along an embedding preserves the positive order statistics if the
values off the image are nonpositive. -/
theorem kthLargest_preimage {β : Type*} (e : β ↪ α) (hk : 0 < k) (s : Finset α) (f : α → R)
    (h : ∀ x ∈ s, x ∉ Set.range e → f x ≤ 0) :
    kthLargest k (s.preimage e e.injective.injOn) (f ∘ e) = kthLargest k s f := by
  refine eq_of_forall_lt_iff fun t => ?_
  rcases lt_or_ge t 0 with ht | ht
  · exact ⟨fun _ => ht.trans_le kthLargest_nonneg, fun _ => ht.trans_le kthLargest_nonneg⟩
  · rw [lt_kthLargest_iff hk ht, lt_kthLargest_iff hk ht]
    have hpre : ((s.preimage e e.injective.injOn).filter fun a => t < (f ∘ e) a) =
        (s.filter fun x => t < f x).preimage e e.injective.injOn := by
      ext a
      simp only [mem_preimage, mem_filter, Function.comp_apply]
    rw [hpre, card_preimage, filter_true_of_mem]
    intro x hx
    by_contra hn
    obtain ⟨hxs, hxt⟩ := mem_filter.mp hx
    exact hxt.not_ge ((h x hxs hn).trans ht)

/-- **Comparing ranks through a threshold.** If every value of `f` above `t` has the value of
`g` above `t` too, a bound `t` on the `k`-th largest value of `g` bounds the `m`-th largest value
of `f` for every `m ≥ k > 0`. -/
theorem kthLargest_le_of_lt_imp {f g : α → R} {m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hfg : ∀ x ∈ s, t < f x → t < g x) (hg : kthLargest k s g ≤ t) :
    kthLargest m s f ≤ t := by
  have ht : 0 ≤ t := kthLargest_nonneg.trans hg
  refine not_lt.mp fun hlt => not_lt_of_ge hg ((lt_kthLargest_iff hk ht).mpr ?_)
  refine hkm.trans (((lt_kthLargest_iff (hk.trans_le hkm) ht).mp hlt).trans
    (card_le_card fun x hx => ?_))
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hfg x hx.1 hx.2⟩

/-- Changing only values strictly above a ceiling preserves every rank at most that ceiling. The
bound may be an equality, and other values may be negative. -/
theorem kthLargest_eq_of_eq_or_gt {f g : α → R}
    (h : ∀ x ∈ s, f x = g x ∨ (t < f x ∧ t < g x))
    (hg : kthLargest k s g ≤ t) : kthLargest k s f = kthLargest k s g := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine kthLargest_congr fun x hx => (h x hx).resolve_right fun hx' => ?_
    exact (hx'.2.trans_le (le_kthLargest_of_le_card hx (Nat.zero_le _))).not_ge hg
  have hfilter (a : R) (ha : a ≤ t) :
      ({x ∈ s | a < f x} : Finset α) = {x ∈ s | a < g x} :=
    filter_congr fun x hx => (h x hx).elim (fun heq => by rw [heq])
      fun ⟨hf, hg⟩ => iff_of_true (ha.trans_lt hf) (ha.trans_lt hg)
  have hf : kthLargest k s f ≤ t := kthLargest_le_of_lt_imp hk le_rfl
    (fun x hx hfx => (h x hx).elim (fun he => he ▸ hfx) And.right) hg
  have hle {u v : α → R} (huv : ({x ∈ s | kthLargest k s v < u x} : Finset α) =
      {x ∈ s | kthLargest k s v < v x}) : kthLargest k s u ≤ kthLargest k s v :=
    not_lt.mp fun hlt => lt_irrefl _ <| (lt_kthLargest_iff hk kthLargest_nonneg).mpr <|
      huv ▸ (lt_kthLargest_iff hk kthLargest_nonneg).mp hlt
  exact le_antisymm (hle (hfilter _ hg)) (hle (hfilter _ hf).symm)

section Stability

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {k : ℕ}
  {s : Finset α} {h₁ h₂ : α → R} {ε : R}

/-- **Rank stability, one side** [OpenAI2026LogSpace, (5.4)]: if every value of `h₁` exceeds the
corresponding value of `h₂` by at most `ε ≥ 0`, so does the `k`-th largest value. -/
theorem kthLargest_le_kthLargest_add (hk : 0 < k) (hε : 0 ≤ ε) (h : ∀ x ∈ s, h₁ x ≤ h₂ x + ε) :
    kthLargest k s h₁ ≤ kthLargest k s h₂ + ε := by
  set r := kthLargest k s h₁
  rcases le_or_gt r ε with hr | hr
  · exact hr.trans (le_add_of_nonneg_left kthLargest_nonneg)
  have hr0 : 0 < r := hε.trans_lt hr
  have hcard := (le_kthLargest_iff hk hr0).mp le_rfl
  have hlo : r - ε ≤ kthLargest k s h₂ := by
    refine (le_kthLargest_iff hk (sub_pos.mpr hr)).mpr (hcard.trans (card_le_card fun x hx => ?_))
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, sub_le_iff_le_add.mpr (hx.2.trans (h x hx.1))⟩
  exact sub_le_iff_le_add.mp hlo

/-- **Rank stability** [OpenAI2026LogSpace, (5.4)]: `|rank_k h₁ − rank_k h₂| ≤ sup |h₁ − h₂|`.
If the values differ by at most `ε ≥ 0` everywhere on `s`, so do their `k`-th largest values. -/
theorem abs_kthLargest_sub_kthLargest_le (hk : 0 < k) (hε : 0 ≤ ε)
    (h : ∀ x ∈ s, |h₁ x - h₂ x| ≤ ε) : |kthLargest k s h₁ - kthLargest k s h₂| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (kthLargest_le_kthLargest_add hk hε fun x hx =>
      sub_le_iff_le_add'.mp (le_of_abs_le (h x hx)))
  · exact sub_le_iff_le_add'.mpr (kthLargest_le_kthLargest_add hk hε fun x hx =>
      sub_le_iff_le_add'.mp (le_of_abs_le ((abs_sub_comm _ _).trans_le (h x hx))))

end Stability

open Classical in
/-- A retained endpoint's magnitude is bounded by the full row maximum, including zero. -/
lemma abs_le_kthLargest_one {ι R' : Type*} [AddCommGroup R'] [LinearOrder R']
    [IsOrderedAddMonoid R'] (S : Finset ι) (b : ι → R') (y : ι) (hy : y ∈ S) :
    |b y| ≤ kthLargest 1 S (fun z => |b z|) := by
  by_cases hz : b y = 0
  · simpa only [hz, abs_zero] using (kthLargest_nonneg (k := 1) (s := S) (h := fun z => |b z|))
  · exact (le_kthLargest_iff (by decide : 0 < 1) (abs_pos.mpr hz)).mpr
      (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, le_rfl⟩⟩)

end Finset

open Finset in
/-- A monotone map that preserves zero preserves the order statistic with zero padding. -/
theorem Cslib.ForMathlib.Finset.kthLargest_map_zero {α R S : Type*} [LinearOrder R] [Zero R]
    [LinearOrder S] [Zero S] {k : ℕ} {s : Finset α} {h : α → R} {f : R → S}
    (hf : Monotone f) (hzero : f 0 = 0) :
    kthLargest k s (fun x => f (h x)) = f (kthLargest k s h) := by
  classical
  have hmax : f (kthLargest k s h) = (insert 0 ((s.filter fun x =>
      k ≤ #{w ∈ s | h x ≤ h w}).image fun x => f (h x))).max' (insert_nonempty _ _) := by
    have himage : ((insert 0 ((s.filter fun x => k ≤ #{w ∈ s | h x ≤ h w}).image h)).image f) =
        insert 0 ((s.filter fun x => k ≤ #{w ∈ s | h x ≤ h w}).image fun x => f (h x)) := by
      rw [image_insert, hzero, image_image]
      rfl
    unfold kthLargest
    simp only [← himage, max'_image hf]
  rw [hmax]
  refine le_antisymm (max'_le _ _ _ fun a ha => ?_) (max'_subset _ (insert_subset_insert _
    (image_subset_image (monotone_filter_right s fun x _ hx => hx.trans
      (card_le_card (monotone_filter_right s fun w _ hw => hf hw))))))
  rw [← hmax]
  rcases mem_insert.mp ha with rfl | ha
  · exact hzero ▸ hf kthLargest_nonneg
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨hxs, hkx⟩ := mem_filter.mp hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hf (le_kthLargest_of_le_card hxs (Nat.zero_le _))
  refine not_lt.mp fun hlt => lt_irrefl (kthLargest k s h) ((lt_kthLargest_iff hk
    kthLargest_nonneg).mpr (hkx.trans (card_le_card fun w hw => ?_)))
  obtain ⟨hws, hxw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hws, not_le.mp fun hle => (hlt.trans_le hxw).not_ge (hf hle)⟩

namespace Finset

variable {α R : Type*} [LinearOrder R] [Zero R] {s : Finset α} {k : ℕ} {f : α → R} {t : R}

/-- An upper cap that preserves zero commutes with the padded rank. -/
theorem kthLargest_min (ht : 0 ≤ t) :
    kthLargest k s (fun x => min t (f x)) = min t (kthLargest k s f) :=
  Cslib.ForMathlib.Finset.kthLargest_map_zero (fun _ _ h => min_le_min_left t h)
    (min_eq_right ht)

end Finset
