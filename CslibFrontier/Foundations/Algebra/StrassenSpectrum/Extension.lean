/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.StrassenSpectrum.Basic

/-!
# Spectral Points from `A`-Good Functions

This module formalizes `w`-subrank `Q_w`, `w`-rank `R_w`, the canonical spectral value `F_w`,
Lemmas 2.5–2.6, and all six parts of Theorem 2.4 constructing the unique spectral point extending
an `A`-good function on an `A`-decomposable Strassen semiring, following Section 2.2 (pp. 14–16)
of [VranaZuiddam2026].

## Main definitions

* `Cslib.Algebra.StrassenSpectrum.wSubrank`, `Cslib.Algebra.StrassenSpectrum.wRank`,
  `Cslib.Algebra.StrassenSpectrum.spectralVal`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood`: `w`-subrank `Q_w`, `w`-rank `R_w`, and
  the canonical spectral point `F_w` associated to an `A`-good function `w`
  (Section 2.2, Definition 2.3 and Theorem 2.4, pp. 14–16).

## Main results

* `Cslib.Algebra.StrassenSpectrum.spectralVal_sandwich`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_wSubrank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_wRank_rpow`: Lemmas 2.5–2.6 (pp. 14–15).
* `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_decomp_bounds`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_eq_of_mem`,
  `Cslib.Algebra.StrassenSpectrum.le_spectralPointOfAGood`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_le`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_unique`,
  `Cslib.Algebra.StrassenSpectrum.SpectralPoint.eq_of_eqOn_A`: all six parts of Theorem 2.4
  (pp. 14–16).

## References

* [VranaZuiddam2026]: P. Vrana and J. Zuiddam, *The asymptotic spectrum of tensors is connected*,
  arXiv:2611.34664v1 (2026), Section 2.2, pp. 14–16.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Cslib.Algebra.StrassenSpectrum

/-! ### Section 4: Spectral Points from `A`-Good Functions (Lemmas 2.5–2.6, Theorem 2.4) -/

section FromAGood

variable {S : Type*} [StrassenSemiring S]

/-- The `w`-subrank `Q_w(s) := sup { w a | a ∈ A, a ≤ s }` ([VranaZuiddam2026], Section 2.2,
p. 14). -/
@[expose] def wSubrank (A : Set S) (w : S → ℝ) (s : S) : ℝ :=
  sSup { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a }

/-- The `w`-rank `R_w(s) := inf { ∑ w a_j | a_j ∈ A, s ≤ ∑ a_j }`
([VranaZuiddam2026], Section 2.2, p. 14). -/
@[expose] def wRank (A : Set S) (w : S → ℝ) (s : S) : ℝ :=
  sInf { r : ℝ | ∃ l : List S, (∀ a ∈ l, a ∈ A) ∧ s ≤ l.sum ∧ r = (l.map w).sum }

/-- The canonical spectral value `F_w(s) := sup { w(a)^{1/n} | n ≥ 1, a ∈ A, a ≤ s^n }`
([VranaZuiddam2026], Definition 2.3, p. 14). -/
@[expose] def spectralVal (A : Set S) (w : S → ℝ) (s : S) : ℝ :=
  sSup { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧ r = w a ^ (n : ℝ)⁻¹ }

private theorem list_map_sum_nonneg {A : Set S} {w : S → ℝ} (hw : IsAGood A w)
    {l : List S} (hl : ∀ a ∈ l, a ∈ A) : 0 ≤ (l.map w).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hw.nonneg a (hl a (List.mem_cons_self ..)))
        (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem bddAbove_wSubrank {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s : S) :
    BddAbove { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a } := by
  obtain ⟨m, hm1, hsm⟩ := StrassenSemiring.exists_le_natCast s
  refine ⟨(m : ℝ), ?_⟩
  rintro r ⟨a, ha, has, rfl⟩
  rw [← hw.map_natCast m hm1]
  exact hw.monotone ha (hNat m hm1) (has.trans hsm)

private theorem nonempty_wRank {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (s : S) :
    { r : ℝ | ∃ l : List S, (∀ a ∈ l, a ∈ A) ∧ s ≤ l.sum ∧ r = (l.map w).sum }.Nonempty := by
  obtain ⟨m, hm1, hsm⟩ := StrassenSemiring.exists_le_natCast s
  refine ⟨w (m : S), [(m : S)], fun x hx => ?_, ?_, ?_⟩
  · rw [List.mem_singleton.mp hx]
    exact hNat m hm1
  · simpa only [List.sum_cons, List.sum_nil, add_zero] using hsm
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem bddBelow_wRank {A : Set S} {w : S → ℝ} (hw : IsAGood A w) (s : S) :
    BddBelow { r : ℝ | ∃ l : List S, (∀ a ∈ l, a ∈ A) ∧ s ≤ l.sum ∧ r = (l.map w).sum } := by
  refine ⟨0, ?_⟩
  rintro r ⟨l, hl, _, rfl⟩
  exact list_map_sum_nonneg hw hl

/-- Lemma 2.5(i) (first part): `0 ≤ Q_w(s)`. -/
theorem wSubrank_nonneg {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s : S) :
    0 ≤ wSubrank A w s := by
  by_cases hne : { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a }.Nonempty
  · rcases hne with ⟨r, a, ha, has, rfl⟩
    exact (hw.nonneg a ha).trans (le_csSup (bddAbove_wSubrank hNat hw s) ⟨a, ha, has, rfl⟩)
  · rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Upper bound on `w a` by `Q_w(s)` whenever `a ∈ A` and `a ≤ s`. -/
theorem le_wSubrank {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {a s : S} (ha : a ∈ A) (has : a ≤ s) : w a ≤ wSubrank A w s :=
  le_csSup (bddAbove_wSubrank hNat hw s) ⟨a, ha, has, rfl⟩

/-- Upper bound on `R_w(s)` by the `w`-sum of any `A`-cover of `s`. -/
theorem wRank_le_of_cover {A : Set S} {w : S → ℝ} (hw : IsAGood A w)
    {s : S} {l : List S} (hl : ∀ a ∈ l, a ∈ A) (hsl : s ≤ l.sum) :
    wRank A w s ≤ (l.map w).sum :=
  csInf_le (bddBelow_wRank hw s) ⟨l, hl, hsl, rfl⟩

/-- Lemma 2.5(i) (second part): `Q_w(s) ≤ R_w(s)` ([VranaZuiddam2026], p. 14). -/
theorem wSubrank_le_wRank {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s : S) :
    wSubrank A w s ≤ wRank A w s := by
  by_cases hne : { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨a, ha, has, rfl⟩
    refine le_csInf (nonempty_wRank hNat s) ?_
    rintro r' ⟨l, hl, hsl, rfl⟩
    exact hw.subadditive a ha l hl (has.trans hsl)
  · rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    refine le_csInf (nonempty_wRank hNat s) ?_
    rintro r ⟨l, hl, _, rfl⟩
    exact list_map_sum_nonneg hw hl

/-- `R_w(0) = 0`. -/
theorem wRank_zero {A : Set S} {w : S → ℝ} (hw : IsAGood A w) : wRank A w 0 = 0 := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_wRank hw 0) ⟨[], fun _ h => absurd h List.not_mem_nil,
      by simp only [List.sum_nil, le_refl], by simp only [List.map_nil, List.sum_nil]⟩
  · refine le_csInf ⟨0, [], fun _ h => absurd h List.not_mem_nil,
      by simp only [List.sum_nil, le_refl], by simp only [List.map_nil, List.sum_nil]⟩ ?_
    rintro r ⟨l, hl, _, rfl⟩
    exact list_map_sum_nonneg hw hl

/-- Lemma 2.5(ii): `Q_w` is monotone. -/
theorem wSubrank_mono {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {s t : S} (h : s ≤ t) : wSubrank A w s ≤ wSubrank A w t := by
  by_cases hne : { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨a, ha, has, rfl⟩
    exact le_wSubrank hNat hw ha (has.trans h)
  · rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact wSubrank_nonneg hNat hw t

/-- Lemma 2.5(ii): `R_w` is monotone. -/
theorem wRank_mono {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {s t : S} (h : s ≤ t) : wRank A w s ≤ wRank A w t := by
  refine le_csInf (nonempty_wRank hNat t) ?_
  rintro r ⟨l, hl, htl, rfl⟩
  exact wRank_le_of_cover hw hl (h.trans htl)

/-- Lemma 2.5(iii): `Q_w(a) = w(a)` for `a ∈ A`. -/
theorem wSubrank_eq_of_mem {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {a : S} (ha : a ∈ A) : wSubrank A w a = w a := by
  refine le_antisymm ?_ (le_wSubrank hNat hw ha (le_refl a))
  have h1 : wSubrank A w a ≤ wRank A w a := wSubrank_le_wRank hNat hw a
  have h2 : wRank A w a ≤ w a := by
    have := wRank_le_of_cover hw (s := a) (l := [a])
      (fun x hx => by rwa [List.mem_singleton.mp hx])
      (by simp only [List.sum_cons, List.sum_nil, add_zero, le_refl])
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using this
  exact h1.trans h2

/-- Lemma 2.5(iii): `R_w(a) = w(a)` for `a ∈ A`. -/
theorem wRank_eq_of_mem {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {a : S} (ha : a ∈ A) : wRank A w a = w a := by
  refine le_antisymm ?_ ?_
  · have := wRank_le_of_cover hw (s := a) (l := [a])
      (fun x hx => by rwa [List.mem_singleton.mp hx])
      (by simp only [List.sum_cons, List.sum_nil, add_zero, le_refl])
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using this
  · rw [← wSubrank_eq_of_mem hNat hw ha]
    exact wSubrank_le_wRank hNat hw a

/-- Lemma 2.5(iv): `Q_w` is supermultiplicative (`Q_w(s) * Q_w(t) ≤ Q_w(s * t)`). -/
theorem wSubrank_mul_ge {A : Set S} {w : S → ℝ}
    (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A)
    (hw : IsAGood A w) (s t : S) : wSubrank A w s * wSubrank A w t ≤ wSubrank A w (s * t) := by
  by_cases hs : { r : ℝ | ∃ a ∈ A, a ≤ s ∧ r = w a }.Nonempty
  · by_cases ht : { r : ℝ | ∃ b ∈ A, b ≤ t ∧ r = w b }.Nonempty
    · have hright : ∀ a ∈ A, a ≤ s → w a * wSubrank A w t ≤ wSubrank A w (s * t) := by
        intro a ha has
        by_cases hwa : w a = 0
        · rw [hwa, zero_mul]
          exact wSubrank_nonneg hNat hw (s * t)
        · have hwa_pos : 0 < w a := lt_of_le_of_ne (hw.nonneg a ha) (Ne.symm hwa)
          rw [← le_div_iff₀' hwa_pos]
          refine csSup_le ht ?_
          rintro r ⟨b, hb, hbt, rfl⟩
          rw [le_div_iff₀' hwa_pos, ← hw.map_mul a ha b hb]
          exact le_wSubrank hNat hw (hMul a ha b hb) (StrassenSemiring.mul_le_mul has hbt)
      by_cases hqt : wSubrank A w t = 0
      · rw [hqt, mul_zero]
        exact wSubrank_nonneg hNat hw (s * t)
      · have hqt_pos : 0 < wSubrank A w t :=
          lt_of_le_of_ne (wSubrank_nonneg hNat hw t) (Ne.symm hqt)
        rw [← le_div_iff₀ hqt_pos]
        refine csSup_le hs ?_
        rintro r ⟨a, ha, has, rfl⟩
        rw [le_div_iff₀ hqt_pos]
        exact hright a ha has
    · have ht0 : wSubrank A w t = 0 := by
        rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp ht, Real.sSup_empty]
      rw [ht0, mul_zero]
      exact wSubrank_nonneg hNat hw (s * t)
  · have hs0 : wSubrank A w s = 0 := by
      rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    rw [hs0, zero_mul]
    exact wSubrank_nonneg hNat hw (s * t)

private theorem list_flatMap_w_sum {A : Set S} {w : S → ℝ} (hw : IsAGood A w)
    {l₁ l₂ : List S} (h₁ : ∀ a ∈ l₁, a ∈ A) (h₂ : ∀ b ∈ l₂, b ∈ A) :
    ((l₁.flatMap fun a => l₂.map fun b => a * b).map w).sum =
      (l₁.map w).sum * (l₂.map w).sum := by
  induction l₁ with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, zero_mul]
  | cons a l₁ ih =>
      have ha : a ∈ A := h₁ a (List.mem_cons_self ..)
      have hmap : ∀ l : List S, (∀ b ∈ l, b ∈ A) →
          ((l.map fun b => a * b).map w).sum = w a * (l.map w).sum := by
        intro l hl
        induction l with
        | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
        | cons b l ihl =>
            simp only [List.map_cons, List.sum_cons,
              hw.map_mul a ha b (hl b (List.mem_cons_self ..)),
              ihl fun x hx => hl x (List.mem_cons_of_mem b hx), mul_add]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hmap l₂ h₂, ih fun x hx => h₁ x (List.mem_cons_of_mem a hx), add_mul]

/-- Lemma 2.5(iv): `R_w` is submultiplicative (`R_w(s * t) ≤ R_w(s) * R_w(t)`). -/
theorem wRank_mul_le {A : Set S} {w : S → ℝ}
    (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A)
    (hw : IsAGood A w) (s t : S) : wRank A w (s * t) ≤ wRank A w s * wRank A w t := by
  have h0_t : 0 ≤ wRank A w t := (wSubrank_nonneg hNat hw t).trans (wSubrank_le_wRank hNat hw t)
  have hcover_prod : ∀ l₁ l₂ : List S, (∀ a ∈ l₁, a ∈ A) → (∀ b ∈ l₂, b ∈ A) →
      s ≤ l₁.sum → t ≤ l₂.sum → wRank A w (s * t) ≤ (l₁.map w).sum * (l₂.map w).sum := by
    intro l₁ l₂ hl₁ hl₂ hsl₁ htl₂
    rw [← list_flatMap_w_sum hw hl₁ hl₂]
    exact wRank_le_of_cover hw
      (fun x hx => by
        rw [List.mem_flatMap] at hx
        rcases hx with ⟨a, ha, hx⟩
        rw [List.mem_map] at hx
        rcases hx with ⟨b, hb, rfl⟩
        exact hMul a (hl₁ a ha) b (hl₂ b hb))
      (by
        rw [StrassenSemiring.list_flatMap_mul_sum]
        exact StrassenSemiring.mul_le_mul hsl₁ htl₂)
  have hstep : ∀ l₁ : List S, (∀ a ∈ l₁, a ∈ A) → s ≤ l₁.sum →
      wRank A w (s * t) ≤ (l₁.map w).sum * wRank A w t := by
    intro l₁ hl₁ hsl₁
    by_cases hsum : (l₁.map w).sum = 0
    · rw [hsum, zero_mul]
      obtain ⟨_, l₂, hl₂, htl₂, rfl⟩ := nonempty_wRank (w := w) hNat t
      simpa only [hsum, zero_mul] using hcover_prod l₁ l₂ hl₁ hl₂ hsl₁ htl₂
    · have hpos : 0 < (l₁.map w).sum := lt_of_le_of_ne (list_map_sum_nonneg hw hl₁) (Ne.symm hsum)
      rw [← div_le_iff₀' hpos]
      refine le_csInf (nonempty_wRank hNat t) ?_
      rintro r ⟨l₂, hl₂, htl₂, rfl⟩
      rw [div_le_iff₀' hpos]
      exact hcover_prod l₁ l₂ hl₁ hl₂ hsl₁ htl₂
  by_cases hrt : wRank A w t = 0
  · rw [hrt, mul_zero]
    obtain ⟨_, l₁, hl₁, hsl₁, rfl⟩ := nonempty_wRank (w := w) hNat s
    simpa only [hrt, mul_zero] using hstep l₁ hl₁ hsl₁
  · have hrt_pos : 0 < wRank A w t := lt_of_le_of_ne h0_t (Ne.symm hrt)
    rw [← div_le_iff₀ hrt_pos]
    refine le_csInf (nonempty_wRank hNat s) ?_
    rintro r ⟨l₁, hl₁, hsl₁, rfl⟩
    rw [div_le_iff₀ hrt_pos]
    exact hstep l₁ hl₁ hsl₁

/-- Lemma 2.5(iv): `R_w` is subadditive (`R_w(s + t) ≤ R_w(s) + R_w(t)`). -/
theorem wRank_add_le {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s t : S) :
    wRank A w (s + t) ≤ wRank A w s + wRank A w t := by
  have hstep : ∀ l₁ : List S, (∀ a ∈ l₁, a ∈ A) → s ≤ l₁.sum →
      wRank A w (s + t) - (l₁.map w).sum ≤ wRank A w t := by
    intro l₁ hl₁ hsl₁
    refine le_csInf (nonempty_wRank hNat t) ?_
    rintro r ⟨l₂, hl₂, htl₂, rfl⟩
    rw [sub_le_iff_le_add']
    have h := wRank_le_of_cover hw (s := s + t) (l := l₁ ++ l₂)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hl₁ x hx
        · exact hl₂ x hx)
      (by rw [List.sum_append]; exact StrassenSemiring.add_le_add hsl₁ htl₂)
    simpa only [List.map_append, List.sum_append] using h
  rw [← sub_le_iff_le_add]
  refine le_csInf (nonempty_wRank hNat s) ?_
  rintro r ⟨l₁, hl₁, hsl₁, rfl⟩
  linarith [hstep l₁ hl₁ hsl₁]

/-- Subadditivity of `R_w` over finite sums. -/
theorem wRank_sum_le {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {ι : Type*} (J : Finset ι) (f : ι → S) :
    wRank A w (∑ i ∈ J, f i) ≤ ∑ i ∈ J, wRank A w (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wRank_zero hw, le_refl]
  | @insert a J ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (wRank_add_le hNat hw _ _).trans (add_le_add (le_refl _) ih)

/-- Submultiplicativity of `R_w` on powers. -/
theorem wRank_pow_le {A : Set S} {w : S → ℝ}
    (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A)
    (hw : IsAGood A w) (s : S) : ∀ n : ℕ, wRank A w (s ^ n) ≤ wRank A w s ^ n
  | 0 => by
      have h1 : (1 : S) ∈ A := by simpa only [Nat.cast_one] using hNat 1 (le_refl 1)
      simp only [pow_zero, wRank_eq_of_mem hNat hw h1, hw.map_one, le_refl]
  | n + 1 => by
      rw [pow_succ, pow_succ]
      have h0 : 0 ≤ wRank A w s :=
        (wSubrank_nonneg hNat hw s).trans (wSubrank_le_wRank hNat hw s)
      exact (wRank_mul_le hMul hNat hw (s ^ n) s).trans
        (mul_le_mul_of_nonneg_right (wRank_pow_le hMul hNat hw s n) h0)

/-- Lemma 2.5(v): when `L_A(s) < ⊤`, `R_w(s) ≤ L_A(s) * Q_w(s)` ([VranaZuiddam2026], p. 15). -/
theorem wRank_le_aLength_mul_wSubrank {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {s : S} (hfin : aLength A s < ⊤) :
    wRank A w s ≤ ((aLength A s).toNat : ℝ) * wSubrank A w s := by
  obtain ⟨l, hl, hlen⟩ := exists_isADecomp_of_aLength_lt_top hfin
  have hnat : l.length = (aLength A s).toNat := by
    have := congrArg ENat.toNat hlen
    simpa only [ENat.toNat_natCast] using this
  have hsum : (l.map w).sum ≤ (l.length : ℝ) * wSubrank A w s := by
    have hbound : ∀ x ∈ l.map w, x ≤ wSubrank A w s := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact le_wSubrank hNat hw (hl.1 a ha).1 (hl.1 a ha).2
    have hls := List.sum_le_length_nsmul (l.map w) (wSubrank A w s) hbound
    simpa only [List.length_map, nsmul_eq_mul] using hls
  rw [← hnat]
  exact (wRank_le_of_cover hw (fun a ha => (hl.1 a ha).1) hl.2).trans hsum

/-- The supremum defining `spectralVal A w s` is bounded above by any natural upper bound on
`s`. -/
theorem bddAbove_spectralVal {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s : S) :
    BddAbove { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧ r = w a ^ (n : ℝ)⁻¹ } := by
  obtain ⟨m, hm1, hsm⟩ := StrassenSemiring.exists_le_natCast s
  refine ⟨(m : ℝ), ?_⟩
  rintro r ⟨n, hn, a, ha, has, rfl⟩
  have hmn : 1 ≤ m ^ n := Nat.one_le_pow n m hm1
  have hle : a ≤ ((m ^ n : ℕ) : S) := by
    simpa only [Nat.cast_pow] using has.trans (StrassenSemiring.pow_le_pow_left hsm n)
  have hwa : w a ≤ (m : ℝ) ^ n := by
    have := hw.monotone ha (hNat (m ^ n) hmn) hle
    rwa [hw.map_natCast (m ^ n) hmn, Nat.cast_pow] at this
  have hn0 : n ≠ 0 := by omega
  calc w a ^ (n : ℝ)⁻¹
      ≤ ((m : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (hw.nonneg a ha) hwa (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (m : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) hn0

/-- `F_w(0) = 0` ([VranaZuiddam2026], Section 2.2, p. 14). -/
@[scoped grind =]
theorem spectralVal_zero {A : Set S} (hA : ∀ a ∈ A, a ≠ 0) (w : S → ℝ) :
    spectralVal A w 0 = 0 := by
  have hempty :
      { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ (0 : S) ^ n ∧ r = w a ^ (n : ℝ)⁻¹ } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n hn a ha has _
    rw [zero_pow (by omega : n ≠ 0)] at has
    exact hA a ha (StrassenSemiring.le_zero_iff.mp has)
  rw [spectralVal, hempty, Real.sSup_empty]

/-- `0 ≤ F_w(s)` for every `s : S`. -/
theorem spectralVal_nonneg {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w) (s : S) :
    0 ≤ spectralVal A w s := by
  by_cases hne :
      { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧ r = w a ^ (n : ℝ)⁻¹ }.Nonempty
  · rcases hne with ⟨r, n, hn, a, ha, has, rfl⟩
    exact (Real.rpow_nonneg (hw.nonneg a ha) _).trans
      (le_csSup (bddAbove_spectralVal hNat hw s) ⟨n, hn, a, ha, has, rfl⟩)
  · rw [spectralVal, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- `F_w` is monotone. -/
theorem spectralVal_mono {A : Set S} {w : S → ℝ}
    (hNat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hw : IsAGood A w)
    {s t : S} (h : s ≤ t) : spectralVal A w s ≤ spectralVal A w t := by
  by_cases hne :
      { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧ r = w a ^ (n : ℝ)⁻¹ }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨n, hn, a, ha, has, rfl⟩
    exact le_csSup (bddAbove_spectralVal hNat hw t)
      ⟨n, hn, a, ha, has.trans (StrassenSemiring.pow_le_pow_left h n), rfl⟩
  · rw [spectralVal, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact spectralVal_nonneg hNat hw t

/-- Upper bound `F_w(s)^n ≤ R_w(s^n)` for every `s : S` and `n ≥ 1`. -/
theorem spectralVal_pow_le_wRank_pow {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s : S) {n : ℕ} (hn : 1 ≤ n) :
    spectralVal A w s ^ n ≤ wRank A w (s ^ n) := by
  have hn0 : n ≠ 0 := by omega
  have hRnn : 0 ≤ wRank A w (s ^ n) :=
    (wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _)
  have hF_le : spectralVal A w s ≤ wRank A w (s ^ n) ^ (n : ℝ)⁻¹ := by
    by_cases hne :
        { r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ b ∈ A, b ≤ s ^ m ∧ r = w b ^ (m : ℝ)⁻¹ }.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨m, hm, b, hb, hbm, rfl⟩
      have hm0 : m ≠ 0 := by omega
      have hbn : b ^ n ∈ A := hA.pow_mem hb n
      have hbn_le : b ^ n ≤ (s ^ n) ^ m := by
        rw [← pow_mul, mul_comm n m, pow_mul]
        exact StrassenSemiring.pow_le_pow_left hbm n
      have hchain : w b ^ n ≤ wRank A w (s ^ n) ^ m := by
        calc w b ^ n = w (b ^ n) := (hw.map_pow hA.mul_mem hb n).symm
          _ ≤ wSubrank A w ((s ^ n) ^ m) := le_wSubrank hA.natCast_mem hw hbn hbn_le
          _ ≤ wRank A w ((s ^ n) ^ m) := wSubrank_le_wRank hA.natCast_mem hw _
          _ ≤ wRank A w (s ^ n) ^ m := wRank_pow_le hA.mul_mem hA.natCast_mem hw (s ^ n) m
      have hr := Real.rpow_le_rpow (pow_nonneg (hw.nonneg b hb) n) hchain
        (inv_nonneg.mpr (Nat.cast_nonneg (m * n)))
      have hlhs : (w b ^ n) ^ ((m * n : ℕ) : ℝ)⁻¹ = w b ^ (m : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast (w b) n, ← Real.rpow_mul (hw.nonneg b hb), Nat.cast_mul]
        congr 1
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        field_simp [hn']
      have hrhs : (wRank A w (s ^ n) ^ m) ^ ((m * n : ℕ) : ℝ)⁻¹ =
          wRank A w (s ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast (wRank A w (s ^ n)) m, ← Real.rpow_mul hRnn, Nat.cast_mul]
        congr 1
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        field_simp [hm']
      rwa [hlhs, hrhs] at hr
    · rw [spectralVal, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact Real.rpow_nonneg hRnn _
  have hpow := pow_le_pow_left₀ (spectralVal_nonneg hA.natCast_mem hw s) hF_le n
  rwa [Real.rpow_inv_natCast_pow hRnn hn0] at hpow

/-- Lemma 2.6(i) of [VranaZuiddam2026] (p. 15): for nonzero `s` and `n ≥ 1`,
`0 < Q_w(s^n) ≤ F_w(s)^n ≤ R_w(s^n) ≤ L_A(s^n) * Q_w(s^n)`. -/
theorem spectralVal_sandwich {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w)
    {s : S} (hs : s ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < wSubrank A w (s ^ n) ∧
    wSubrank A w (s ^ n) ≤ spectralVal A w s ^ n ∧
    spectralVal A w s ^ n ≤ wRank A w (s ^ n) ∧
    wRank A w (s ^ n) ≤ ((aLength A (s ^ n)).toNat : ℝ) * wSubrank A w (s ^ n) := by
  have hn0 : n ≠ 0 := by omega
  have hsn : s ^ n ≠ 0 := StrassenSemiring.pow_ne_zero hs n
  have h4 : wRank A w (s ^ n) ≤ ((aLength A (s ^ n)).toNat : ℝ) * wSubrank A w (s ^ n) :=
    wRank_le_aLength_mul_wSubrank hA.natCast_mem hw (hA.aLength_lt_top (s ^ n))
  have hpos : 0 < wSubrank A w (s ^ n) := by
    obtain ⟨ℓ, hℓ1, h1ℓ⟩ := StrassenSemiring.exists_one_le_natCast_mul hsn
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) * wRank A w (s ^ n) := by
      calc (1 : ℝ) = wRank A w 1 := by
            rw [wRank_eq_of_mem hA.natCast_mem hw hA.one_mem, hw.map_one]
        _ ≤ wRank A w ((ℓ : S) * s ^ n) := wRank_mono hA.natCast_mem hw h1ℓ
        _ ≤ wRank A w (ℓ : S) * wRank A w (s ^ n) := wRank_mul_le hA.mul_mem hA.natCast_mem hw _ _
        _ = (ℓ : ℝ) * wRank A w (s ^ n) := by
            rw [wRank_eq_of_mem hA.natCast_mem hw (hA.natCast_mem ℓ hℓ1), hw.map_natCast ℓ hℓ1]
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hLpos : (0 : ℝ) < ((aLength A (s ^ n)).toNat : ℝ) := by
      exact_mod_cast hA.one_le_aLength_toNat hsn
    have hprod : (1 : ℝ) ≤ (ℓ : ℝ) * ((aLength A (s ^ n)).toNat : ℝ) * wSubrank A w (s ^ n) := by
      nlinarith
    nlinarith [mul_pos hℓpos hLpos]
  have h2 : wSubrank A w (s ^ n) ≤ spectralVal A w s ^ n := by
    have hne : { r : ℝ | ∃ a ∈ A, a ≤ s ^ n ∧ r = w a }.Nonempty := by
      by_contra hempty
      rw [wSubrank, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
      exact lt_irrefl 0 hpos
    refine csSup_le hne ?_
    rintro r ⟨a, ha, has, rfl⟩
    have hle : w a ^ (n : ℝ)⁻¹ ≤ spectralVal A w s :=
      le_csSup (bddAbove_spectralVal hA.natCast_mem hw s) ⟨n, hn, a, ha, has, rfl⟩
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (hw.nonneg a ha) _) hle n
    rwa [Real.rpow_inv_natCast_pow (hw.nonneg a ha) hn0] at hpow
  exact ⟨hpos, h2, spectralVal_pow_le_wRank_pow hA hw s hn, h4⟩

/-- Lemma 2.6(ii) (first limit): `Q_w(s^n)^{1/n} → F_w(s)` ([VranaZuiddam2026], p. 15). -/
theorem tendsto_wSubrank_rpow {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {s : S} (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => wSubrank A w (s ^ n) ^ (n : ℝ)⁻¹) atTop (𝓝 (spectralVal A w s)) := by
  have hFnn : 0 ≤ spectralVal A w s := spectralVal_nonneg hA.natCast_mem hw s
  have hlim_L := hA.tendsto_aLength hs
  have hlow : Tendsto
      (fun n : ℕ => spectralVal A w s / ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (spectralVal A w s)) := by
    have hdiv := (tendsto_const_nhds (x := spectralVal A w s)).div hlim_L one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨hpos, _, h3, h4⟩ := spectralVal_sandwich hA hw hs hn
    have hsn : s ^ n ≠ 0 := StrassenSemiring.pow_ne_zero hs n
    have hLpos : (0 : ℝ) < ((aLength A (s ^ n)).toNat : ℝ) := by
      exact_mod_cast hA.one_le_aLength_toNat hsn
    have hLrpos : 0 < ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hLpos _
    rw [div_le_iff₀' hLrpos, ← Real.mul_rpow hLpos.le hpos.le]
    have hle := Real.rpow_le_rpow (pow_nonneg hFnn n) (h3.trans h4)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hFnn (by omega)] at hle
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨hpos, h2, _, _⟩ := spectralVal_sandwich hA hw hs hn
    have hle := Real.rpow_le_rpow hpos.le h2 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hFnn (by omega)] at hle

/-- Lemma 2.6(ii) (second limit): `R_w(s^n)^{1/n} → F_w(s)` ([VranaZuiddam2026], p. 15). -/
theorem tendsto_wRank_rpow {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {s : S} (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => wRank A w (s ^ n) ^ (n : ℝ)⁻¹) atTop (𝓝 (spectralVal A w s)) := by
  have hFnn : 0 ≤ spectralVal A w s := spectralVal_nonneg hA.natCast_mem hw s
  have hlim_L := hA.tendsto_aLength hs
  have hhi : Tendsto
      (fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ * spectralVal A w s)
      atTop (𝓝 (spectralVal A w s)) := by
    simpa only [one_mul] using hlim_L.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨_, _, h3, _⟩ := spectralVal_sandwich hA hw hs hn
    have hle := Real.rpow_le_rpow (pow_nonneg hFnn n) h3 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hFnn (by omega)] at hle
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨hpos, h2, _, h4⟩ := spectralVal_sandwich hA hw hs hn
    have hLnn : (0 : ℝ) ≤ ((aLength A (s ^ n)).toNat : ℝ) := Nat.cast_nonneg _
    have hRnn : 0 ≤ wRank A w (s ^ n) :=
      hpos.le.trans (wSubrank_le_wRank hA.natCast_mem hw _)
    have hle := Real.rpow_le_rpow hRnn
      (h4.trans (mul_le_mul_of_nonneg_left h2 hLnn))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hLnn (pow_nonneg hFnn n), Real.pow_rpow_inv_natCast hFnn (by omega)] at hle
    exact hle

/-- Theorem 2.4(iii): `F_w(a) = w(a)` for every `a ∈ A` ([VranaZuiddam2026], p. 15). -/
theorem spectralVal_eq_of_mem {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {a : S} (ha : a ∈ A) :
    spectralVal A w a = w a := by
  have ha0 : a ≠ 0 := hA.subset_ne_zero a ha
  have hconst : ∀ᶠ n : ℕ in atTop, wSubrank A w (a ^ n) ^ (n : ℝ)⁻¹ = w a := by
    refine (eventually_ge_atTop 1).mono fun n hn => ?_
    rw [wSubrank_eq_of_mem hA.natCast_mem hw (hA.pow_mem ha n),
      hw.map_pow hA.mul_mem ha n,
      Real.pow_rpow_inv_natCast (hw.nonneg a ha) (by omega)]
  exact tendsto_nhds_unique (tendsto_wSubrank_rpow hA hw ha0)
    (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))

/-- Multiplicativity of `F_w` (part of Theorem 2.4(i), [VranaZuiddam2026], p. 16). -/
theorem spectralVal_mul {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s t : S) :
    spectralVal A w (s * t) = spectralVal A w s * spectralVal A w t := by
  by_cases hs : s = 0
  · subst hs
    simp only [zero_mul, spectralVal_zero hA.subset_ne_zero]
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, spectralVal_zero hA.subset_ne_zero]
  have hst : s * t ≠ 0 := StrassenSemiring.mul_ne_zero hs ht
  have hmulQ := (tendsto_wSubrank_rpow hA hw hs).mul (tendsto_wSubrank_rpow hA hw ht)
  have hmulR := (tendsto_wRank_rpow hA hw hs).mul (tendsto_wRank_rpow hA hw ht)
  have hle1 : spectralVal A w s * spectralVal A w t ≤ spectralVal A w (s * t) := by
    refine le_of_tendsto_of_tendsto hmulQ (tendsto_wSubrank_rpow hA hw hst) ?_
    refine (eventually_ge_atTop 1).mono fun n _ => ?_
    dsimp only
    rw [mul_pow, ← Real.mul_rpow (wSubrank_nonneg hA.natCast_mem hw _)
      (wSubrank_nonneg hA.natCast_mem hw _)]
    exact Real.rpow_le_rpow
      (mul_nonneg (wSubrank_nonneg hA.natCast_mem hw _) (wSubrank_nonneg hA.natCast_mem hw _))
      (wSubrank_mul_ge hA.mul_mem hA.natCast_mem hw (s ^ n) (t ^ n))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hle2 : spectralVal A w (s * t) ≤ spectralVal A w s * spectralVal A w t := by
    refine le_of_tendsto_of_tendsto (tendsto_wRank_rpow hA hw hst) hmulR ?_
    refine (eventually_ge_atTop 1).mono fun n _ => ?_
    dsimp only
    have hRs : 0 ≤ wRank A w (s ^ n) :=
      (wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _)
    have hRt : 0 ≤ wRank A w (t ^ n) :=
      (wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _)
    have hRst : 0 ≤ wRank A w ((s * t) ^ n) :=
      (wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _)
    rw [mul_pow] at hRst ⊢
    rw [← Real.mul_rpow hRs hRt]
    exact Real.rpow_le_rpow hRst (wRank_mul_le hA.mul_mem hA.natCast_mem hw (s ^ n) (t ^ n))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact le_antisymm hle2 hle1

private theorem tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have h := ((Real.continuous_const_rpow hc.ne').tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, Real.rpow_zero] using h

private theorem tendsto_natCast_add_one_rpow_inv :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun n => by
        simp only [Function.comp_def, pow_one, one_mul, Nat.cast_add, Nat.cast_one,
          add_neg_cancel_right]
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ((eventually_ge_atTop 1).mono fun n _ => ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)), div_eq_mul_inv]

private theorem spectralVal_add_ge {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s t : S) :
    spectralVal A w s + spectralVal A w t ≤ spectralVal A w (s + t) := by
  have hFpow : ∀ (u : S) (k : ℕ), spectralVal A w (u ^ k) = spectralVal A w u ^ k := fun u k => by
    induction k with
    | zero => simp only [pow_zero, spectralVal_eq_of_mem hA hw hA.one_mem, hw.map_one]
    | succ k ih => rw [pow_succ, pow_succ, spectralVal_mul hA hw, ih]
  have hhi : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (n : ℝ)⁻¹ * spectralVal A w (s + t))
      atTop (𝓝 (spectralVal A w (s + t))) := by
    simpa only [one_mul] using tendsto_natCast_add_one_rpow_inv.mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hhi
    ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hsum : (spectralVal A w s + spectralVal A w t) ^ n ≤
      ((n + 1 : ℕ) : ℝ) * spectralVal A w (s + t) ^ n := by
    rw [add_pow]
    refine (Finset.sum_le_sum (g := fun _ => spectralVal A w (s + t) ^ n) fun j hj => ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hch := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hmono := spectralVal_mono hA.natCast_mem hw
      (add_pow s t n ▸ StrassenSemiring.single_le_sum (Finset.range (n + 1)) _ hj)
    rwa [spectralVal_mul hA hw, spectralVal_mul hA hw, hFpow, hFpow, hFpow,
      spectralVal_eq_of_mem hA hw (hA.natCast_mem _ hch), hw.map_natCast _ hch] at hmono
  have hnn := add_nonneg (spectralVal_nonneg hA.natCast_mem hw s)
    (spectralVal_nonneg hA.natCast_mem hw t)
  have hst_nn := spectralVal_nonneg hA.natCast_mem hw (s + t)
  have hr := Real.rpow_le_rpow (pow_nonneg hnn n) hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.pow_rpow_inv_natCast hnn (by omega),
    Real.mul_rpow (Nat.cast_nonneg (n + 1)) (pow_nonneg hst_nn n),
    Real.pow_rpow_inv_natCast hst_nn (by omega)] at hr

private theorem exists_const_wRank_pow_le {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (u : S) {z : ℝ}
    (hz : spectralVal A w u < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, wRank A w (u ^ j) ≤ C * z ^ j := by
  have hz_pos : 0 < z := (spectralVal_nonneg hA.natCast_mem hw u).trans_lt hz
  by_cases hu : u = 0
  · subst hu
    refine ⟨1, zero_lt_one, fun j => ?_⟩
    cases j with
    | zero =>
        simp only [pow_zero, mul_one, wRank_eq_of_mem hA.natCast_mem hw hA.one_mem,
          hw.map_one, le_refl]
    | succ j =>
        rw [zero_pow (Nat.succ_ne_zero j), wRank_zero hw]
        positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_wRank_rpow hA hw hu).eventually (gt_mem_nhds hz))
  let f : ℕ → ℝ := fun j => wRank A w (u ^ j) / z ^ j
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j => ?_⟩
  by_cases hj : j ≤ N
  · exact (div_le_iff₀ (pow_pos hz_pos j)).mp
      ((Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))
  · have hRnn : 0 ≤ wRank A w (u ^ j) :=
      (wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hRnn _) (hN j (by omega)).le j
    rw [Real.rpow_inv_natCast_pow hRnn (by omega)] at hpow
    exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hz_pos.le j) (le_max_left _ _))

private theorem spectralVal_add_le {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s t : S) :
    spectralVal A w (s + t) ≤ spectralVal A w s + spectralVal A w t := by
  have hupper : ∀ x y : ℝ, spectralVal A w s < x → spectralVal A w t < y →
      spectralVal A w (s + t) ≤ x + y := by
    intro x y hx hy
    obtain ⟨Cs, hCs_pos, hCs⟩ := exists_const_wRank_pow_le hA hw s hx
    obtain ⟨Ct, hCt_pos, hCt⟩ := exists_const_wRank_pow_le hA hw t hy
    have hx_pos : 0 < x := (spectralVal_nonneg hA.natCast_mem hw s).trans_lt hx
    have hy_pos : 0 < y := (spectralVal_nonneg hA.natCast_mem hw t).trans_lt hy
    have hhi : Tendsto (fun n : ℕ => (Cs * Ct) ^ (n : ℝ)⁻¹ * (x + y)) atTop (𝓝 (x + y)) := by
      simpa only [one_mul] using
        (tendsto_const_rpow_inv (mul_pos hCs_pos hCt_pos)).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hhi
      ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hR_sum : wRank A w ((s + t) ^ n) ≤ Cs * Ct * (x + y) ^ n := by
      rw [add_pow]
      refine (wRank_sum_le hA.natCast_mem hw _ _).trans ?_
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hch := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have h1 := wRank_mul_le hA.mul_mem hA.natCast_mem hw (s ^ j * t ^ (n - j)) (n.choose j : S)
      rw [wRank_eq_of_mem hA.natCast_mem hw (hA.natCast_mem _ hch), hw.map_natCast _ hch] at h1
      have h2 := (wRank_mul_le hA.mul_mem hA.natCast_mem hw (s ^ j) (t ^ (n - j))).trans
        (mul_le_mul (hCs j) (hCt (n - j))
          ((wSubrank_nonneg hA.natCast_mem hw _).trans (wSubrank_le_wRank hA.natCast_mem hw _))
          (mul_nonneg hCs_pos.le (pow_nonneg hx_pos.le j)))
      exact (h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))).trans_eq (by ring)
    have hst_nn := spectralVal_nonneg hA.natCast_mem hw (s + t)
    have hr := Real.rpow_le_rpow (pow_nonneg hst_nn n)
      ((spectralVal_pow_le_wRank_pow hA hw (s + t) hn).trans hR_sum)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hst_nn (by omega),
      Real.mul_rpow (mul_nonneg hCs_pos.le hCt_pos.le)
        (pow_nonneg (add_nonneg hx_pos.le hy_pos.le) n),
      Real.pow_rpow_inv_natCast (add_nonneg hx_pos.le hy_pos.le) (by omega)] at hr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := hupper (spectralVal A w s + ε / 2) (spectralVal A w t + ε / 2)
    (by linarith) (by linarith)
  linarith

/-- Additivity of `F_w` (part of Theorem 2.4(i), [VranaZuiddam2026], p. 16). -/
theorem spectralVal_add {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s t : S) :
    spectralVal A w (s + t) = spectralVal A w s + spectralVal A w t :=
  le_antisymm (spectralVal_add_le hA hw s t) (spectralVal_add_ge hA hw s t)

/-- Theorem 2.4(i) of [VranaZuiddam2026] (pp. 14–16): given an `A`-decomposable Strassen semiring
`S` and an `A`-good function `w`, `F_w` defines a spectral point in `Δ(S)`. -/
@[expose] def spectralPointOfAGood {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) : SpectralPoint S where
  toFun := spectralVal A w
  nonneg' := spectralVal_nonneg hA.natCast_mem hw
  map_zero' := spectralVal_zero hA.subset_ne_zero w
  map_one' := by rw [spectralVal_eq_of_mem hA hw hA.one_mem, hw.map_one]
  map_add' := spectralVal_add hA hw
  map_mul' := spectralVal_mul hA hw
  monotone' := spectralVal_mono hA.natCast_mem hw

/-- Evaluation formula for `spectralPointOfAGood`. -/
@[simp, scoped grind =]
theorem spectralPointOfAGood_apply {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) (s : S) :
    spectralPointOfAGood hA hw s = spectralVal A w s := rfl

/-- Theorem 2.4(iii): `spectralPointOfAGood hA hw` agrees with `w` on `A`. -/
theorem spectralPointOfAGood_eq_of_mem {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {a : S} (ha : a ∈ A) :
    spectralPointOfAGood hA hw a = w a :=
  spectralVal_eq_of_mem hA hw ha

/-- Theorem 2.4(ii): for any `A`-decomposition `l` of `s^n`, `F_w(s)^n` is sandwiched between every
`w a` (`a ∈ l`) and `(l.map w).sum` ([VranaZuiddam2026], p. 14). -/
theorem spectralPointOfAGood_decomp_bounds {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {s : S} {n : ℕ} {l : List S}
    (hl : IsADecomp A (s ^ n) l) :
    (∀ a ∈ l, w a ≤ spectralPointOfAGood hA hw s ^ n) ∧
    spectralPointOfAGood hA hw s ^ n ≤ (l.map w).sum := by
  let F := spectralPointOfAGood hA hw
  constructor
  · intro a ha
    have h1 := F.monotone (hl.1 a ha).2
    rw [F.map_pow, spectralPointOfAGood_eq_of_mem hA hw (hl.1 a ha).1] at h1
    exact h1
  · have h2 := F.monotone hl.2
    rw [F.map_pow, F.map_list_sum] at h2
    have hmap : l.map F = l.map w :=
      List.map_congr_left fun a ha => spectralPointOfAGood_eq_of_mem hA hw (hl.1 a ha).1
    rwa [hmap] at h2

/-- Theorem 2.4(iv): every spectral point `g ≤ w` on `A` satisfies `g ≤ F_w` everywhere
([VranaZuiddam2026], p. 14, 16). -/
theorem le_spectralPointOfAGood {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {g : SpectralPoint S}
    (hg : ∀ a ∈ A, g a ≤ w a) (s : S) : g s ≤ spectralPointOfAGood hA hw s := by
  by_cases hs : s = 0
  · subst hs
    simp only [SpectralPoint.map_zero, le_refl]
  have hleR : ∀ u : S, g u ≤ wRank A w u := by
    intro u
    refine le_csInf (nonempty_wRank hA.natCast_mem u) ?_
    rintro r ⟨l, hl, hul, rfl⟩
    have hmono := g.monotone hul
    rw [g.map_list_sum] at hmono
    have hsum : (l.map g).sum ≤ (l.map w).sum := by
      clear hmono hul
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, le_refl]
      | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hg a (hl a (List.mem_cons_self ..)))
            (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
    exact hmono.trans hsum
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_wRank_rpow hA hw hs) ?_
  refine (eventually_ge_atTop 1).mono fun n hn => ?_
  have h1 : g s ^ n ≤ wRank A w (s ^ n) := by
    rw [← g.map_pow]
    exact hleR (s ^ n)
  have hr := Real.rpow_le_rpow (pow_nonneg (g.nonneg s) n) h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.pow_rpow_inv_natCast (g.nonneg s) (by omega)] at hr

/-- Theorem 2.4(v): `F_w ≤ v` for any nonnegative, multiplicative, monotone `v` with `w ≤ v` on
`A` ([VranaZuiddam2026], p. 14, 16). -/
theorem spectralPointOfAGood_le {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {v : S → ℝ}
    (hv_nn : ∀ s, 0 ≤ v s) (hv_mul : ∀ s t, v (s * t) = v s * v t)
    (hv_mono : ∀ {s t}, s ≤ t → v s ≤ v t) (hAv : ∀ a ∈ A, w a ≤ v a) (s : S) :
    spectralPointOfAGood hA hw s ≤ v s := by
  have hv_pow : ∀ (u : S) (n : ℕ), 1 ≤ n → v (u ^ n) = v u ^ n := by
    intro u n hn
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => simp only [Nat.reduceAdd, pow_one]
        | succ n =>
            rw [pow_succ u (n + 1), pow_succ (v u) (n + 1), hv_mul,
              ih (Nat.succ_le_succ (Nat.zero_le n))]
  rw [spectralPointOfAGood_apply, spectralVal]
  by_cases hne :
      { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧ r = w a ^ (n : ℝ)⁻¹ }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨n, hn, a, ha, has, rfl⟩
    have h1 : w a ≤ v s ^ n := by
      calc w a ≤ v a := hAv a ha
        _ ≤ v (s ^ n) := hv_mono has
        _ = v s ^ n := hv_pow s n hn
    have hr := Real.rpow_le_rpow (hw.nonneg a ha) h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast (hv_nn s) (by omega)] at hr
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hv_nn s

/-- Theorem 2.4(vi): `F_w` is the unique spectral point agreeing with `w` on `A`
([VranaZuiddam2026], p. 14, 16). -/
theorem spectralPointOfAGood_unique {A : Set S} {w : S → ℝ}
    (hA : IsADecomposable A) (hw : IsAGood A w) {g : SpectralPoint S}
    (hg : ∀ a ∈ A, g a = w a) : g = spectralPointOfAGood hA hw := by
  ext s
  refine le_antisymm
    (le_spectralPointOfAGood hA hw (fun a ha => (hg a ha).le) s)
    (spectralPointOfAGood_le hA hw g.nonneg g.map_mul g.monotone (fun a ha => (hg a ha).ge) s)

/-- Uniqueness of spectral points from their restriction to `A` in an `A`-decomposable semiring. -/
theorem SpectralPoint.eq_of_eqOn_A {A : Set S} (hA : IsADecomposable A)
    {f g : SpectralPoint S} (h : ∀ a ∈ A, f a = g a) : f = g := by
  have hf := spectralPointOfAGood_unique hA (g.isAGood A) h
  have hg := spectralPointOfAGood_unique hA (g.isAGood A) (fun _ _ => rfl)
  exact hf.trans hg.symm

end FromAGood

/-! ### Inline non-vacuity witness -/

private example :
    ∃ (_ : StrassenSemiring NNReal) (A : Set NNReal) (hA : IsADecomposable A)
      (f : SpectralPoint NNReal),
      spectralPointOfAGood hA (f.isAGood A) = f ∧
      spectralPointOfAGood hA (f.isAGood A) (2 : NNReal) = 2 := by
  let _ : StrassenSemiring NNReal :=
    { zero_le _ := bot_le
      add_le_add_left h u := add_le_add h (le_refl u)
      mul_le_mul_of_nonneg_left h u := mul_le_mul_of_nonneg_left h bot_le
      natCast_le_natCast_iff := Nat.cast_le
      archimedean {s} hs t := by
        obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (s : ℝ))
        have hs0 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
        exact ⟨m, by exact_mod_cast ((div_lt_iff₀ hs0).mp hm).le⟩ }
  let A : Set NNReal := {x : NNReal | x ≠ 0}
  have hA : IsADecomposable A :=
    IsADecomposable.of_tendsto (fun _ h => h) (fun _ ha _ hb => mul_ne_zero ha hb)
      (fun m hm => Nat.cast_ne_zero.mpr (by omega)) (fun s hs => ⟨s, hs, le_refl s⟩) fun s hs => by
        have h1 : ∀ n : ℕ, ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ = 1 := fun n => by
          rw [aLength_eq_one_of_mem (pow_ne_zero n hs) (pow_ne_zero n hs)]
          simp only [ENat.toNat_one, Nat.cast_one, Real.one_rpow]
        simp_rw [h1]
        exact tendsto_const_nhds
  let idF : SpectralPoint NNReal :=
    ⟨fun x => (x : ℝ), NNReal.coe_nonneg, NNReal.coe_zero, NNReal.coe_one,
      NNReal.coe_add, NNReal.coe_mul, fun h => NNReal.coe_le_coe.mpr h⟩
  have h2 : (2 : NNReal) ∈ A := by
    change (2 : NNReal) ≠ 0
    norm_num
  have _ := spectralVal_sandwich hA (idF.isAGood A) h2 (n := 2) (by norm_num)
  have _ := tendsto_wSubrank_rpow hA (idF.isAGood A) h2
  have _ := tendsto_wRank_rpow hA (idF.isAGood A) h2
  refine ⟨inferInstance, A, hA, idF,
    (spectralPointOfAGood_unique hA (idF.isAGood A) fun _ _ => rfl).symm, ?_⟩
  rw [spectralPointOfAGood_eq_of_mem hA (idF.isAGood A) h2]
  change ((2 : NNReal) : ℝ) = 2
  norm_num

end Cslib.Algebra.StrassenSpectrum
