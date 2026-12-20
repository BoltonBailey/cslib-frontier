/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.CoordinateErasures
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity.Complete
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear codes, rate, puncturing, shortening, and parity extension

A *linear code* is a submodule `C` of the words `ι → M`, usually with `M = F` a field
[MacWilliams and Sloane, Chapter 1][MacWilliamsSloane1977]. The Hamming distance between two words
is the Hamming weight `hammingNorm` of their difference, and the difference of two codewords is a
codeword, so the minimum distance of a linear code is the least weight of a nonzero codeword
(`Cslib.Code.le_minDist_iff_hammingNorm`, `Cslib.Code.minDist_eq_iInf_hammingNorm`).

Plotkin's `(u | u + v)` construction puts a word `u` of a code `C₁` beside `u + v` for a word `v`
of a code `C₂`, both of length `n`, giving words of length `2 n` on `ι ⊕ ι`. When `v` is fixed the
distance doubles, and otherwise it is at least the distance between the `v`s, so the new code has
minimum distance exactly `min (2 d₁) d₂` (`Cslib.Code.minDist_image2_sumElim_add`).

This module also provides the finite-code `rate` (`log_|α| |C| / |ι|`, equal to `finrank F C / |ι|`
for linear codes over a finite field `F`), coordinate restriction / puncturing (`Code.puncture`,
`Code.punctureLinear`), zero-extension along an embedding (`Code.extend`, `Code.extendLinearMap`),
and shortening (`Code.shorten`, `Code.shortenLinear`), together with cardinality/rate bounds for
kernels of linear maps. Puncturing lowers the minimum distance by at most the number of deleted
coordinates (`Cslib.Code.minDist_le_minDist_puncture_add`).

Appending the parity of its bits to each word of a binary code
(`Cslib.BitString.parityComplete false`) makes all distances even, which raises an odd minimum
distance by one; deleting a coordinate undoes this. So a binary code of length `n` with `M` words
and minimum distance at least `2 t + 1` exists iff one of length `n + 1` with `M` words and
minimum distance at least `2 t + 2` does: in the usual notation for the largest size of a binary
code, `A(n, 2 t + 1) = A(n + 1, 2 t + 2)`
(`Cslib.Code.exists_card_eq_and_two_mul_add_one_le_minDist_iff`).

## Main definitions

* `Cslib.Code.rate`: the information rate `log_|α| |C| / |ι|` of a finite code.
* `Cslib.Code.extend`, `Cslib.Code.extendLinearMap`: zero-extension of a word along an embedding.
* `Cslib.Code.puncture`, `Cslib.Code.punctureLinear`: puncturing (coordinate restriction).
* `Cslib.Code.shorten`, `Cslib.Code.shortenLinear`: shortening a code to an embedded subset.

## Main results

* `Cslib.Code.le_minDist_iff_hammingNorm`: lower bounds on the minimum distance of a linear code
  are lower bounds on the weights of its nonzero codewords.
* `Cslib.Code.minDist_eq_iInf_hammingNorm`: the minimum distance of a linear code is the least
  weight of a nonzero codeword.
* `Cslib.Code.minDist_image2_sumElim_add`: the `(u | u + v)` construction has minimum distance
  `min (2 d₁) d₂`.
* `Cslib.Code.card_linearCode_eq_pow_finrank`, `Cslib.Code.rate_linearCode_eq_finrank_div_card`:
  cardinality and rate of linear codes over finite fields.
* `Cslib.Code.disagreementsOutside_extend`, `Cslib.Code.hammingDist_extend`,
  `Cslib.Code.hammingNorm_extend`: extending by zero transports the unerased error positions
  and preserves distance and weight.
* `Cslib.Code.le_minDist_shorten`: shortening cannot decrease minimum distance.
* `Cslib.Code.minDist_le_minDist_puncture_add`: puncturing lowers the minimum distance by at most
  the number of deleted coordinates.
* `Cslib.Code.exists_card_eq_and_two_mul_add_one_le_minDist_iff`: binary codes of odd minimum
  distance `2 t + 1` and length `n` correspond to binary codes of minimum distance `2 t + 2` and
  length `n + 1` with as many words.
* `Cslib.Code.pow_sub_le_card_ker`, `Cslib.Code.one_sub_card_div_card_le_rate_ker`: cardinality
  and rate lower bounds for kernels of linear maps over finite rings.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

section Distance

variable {ι R M : Type*} [Fintype ι] [Ring R] [AddCommGroup M] [Module R M] [DecidableEq M]

/-- The minimum distance of a linear code is at least `d` iff every nonzero codeword has weight at
least `d`. -/
theorem le_minDist_iff_hammingNorm (C : Submodule R (ι → M)) {d : ℕ∞} :
    d ≤ minDist (C : Set (ι → M)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  rw [le_minDist_iff]
  refine ⟨fun h x hx hx0 => hammingDist_zero_right x ▸ h x hx 0 C.zero_mem hx0,
    fun h x hx y hy hxy => hammingDist_eq_hammingNorm x y ▸
      h _ (C.add_mem (C.neg_mem hx) hy) fun h0 => hxy (neg_add_eq_zero.1 h0)⟩

/-- **Minimum weight.** The minimum distance of a linear code is the least weight of a nonzero
codeword, and `⊤` for the zero code. -/
theorem minDist_eq_iInf_hammingNorm (C : Submodule R (ι → M)) :
    minDist (C : Set (ι → M)) = ⨅ x ∈ C, ⨅ _ : x ≠ 0, (hammingNorm x : ℕ∞) :=
  le_antisymm
    (le_iInf₂ fun x hx => le_iInf fun hx0 => (le_minDist_iff_hammingNorm C).1 le_rfl x hx hx0)
    ((le_minDist_iff_hammingNorm C).2 fun _ hx hx0 => iInf₂_le_of_le _ hx (iInf_le _ hx0))

end Distance

section PlotkinSum

variable {ι M : Type*} [Fintype ι] [DecidableEq M] [Add M] [IsCancelAdd M]

/-- **Plotkin's `(u | u + v)` construction.** Putting each word `u` of a code `C₁` beside `u + v`
for each word `v` of a code `C₂` gives a code on `ι ⊕ ι` of minimum distance
`min (2 d(C₁)) d(C₂)`. The two codes need not be linear, only nonempty. Two words built from the
same `v` are at distance `2 d(u, u')`. Otherwise their distance `d(u, u') + d(u + v, u' + v')`
is at least `d(v, v')` by the triangle inequality. Both values are attained, at a closest pair of
`C₁` with a common `v` and a closest pair of `C₂` with a common `u`. -/
theorem minDist_image2_sumElim_add {C₁ C₂ : Set (ι → M)} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    minDist (Set.image2 (fun u v => Sum.elim u (u + v)) C₁ C₂) =
      min (2 * minDist C₁) (minDist C₂) := by
  refine le_antisymm (le_min ?_ ?_) (le_minDist_iff.2 ?_)
  · obtain ⟨v, hv⟩ := h₂
    by_cases h : C₁.Nontrivial
    · obtain ⟨u, hu, u', hu', huu', hd⟩ := exists_hammingDist_eq_minDist h
      refine (minDist_le_hammingDist (Set.mem_image2_of_mem hu hv) (Set.mem_image2_of_mem hu' hv)
        fun h => huu' (by simpa using congrArg (fun w => w ∘ Sum.inl) h)).trans_eq ?_
      simp only [hammingDist_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [hammingDist_add_right, ← hd]
      push_cast
      ring
    · rw [minDist_eq_top_iff.2 (Set.not_nontrivial_iff.1 h)]
      simp
  · obtain ⟨u, hu⟩ := h₁
    by_cases h : C₂.Nontrivial
    · obtain ⟨v, hv, v', hv', hvv', hd⟩ := exists_hammingDist_eq_minDist h
      refine (minDist_le_hammingDist (Set.mem_image2_of_mem hu hv) (Set.mem_image2_of_mem hu hv')
        fun h => hvv' (by simpa using congrArg (fun w => w ∘ Sum.inr) h)).trans_eq ?_
      simp only [hammingDist_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [hammingDist_self, zero_add, hammingDist_add_left, hd]
    · rw [minDist_eq_top_iff.2 (Set.not_nontrivial_iff.1 h)]
      exact le_top
  · rintro _ ⟨u, hu, v, hv, rfl⟩ _ ⟨u', hu', v', hv', rfl⟩ hne
    simp only [hammingDist_sum_type, Sum.elim_inl, Sum.elim_inr]
    by_cases hvv : v = v'
    · subst hvv
      have huu : u ≠ u' := by rintro rfl; exact hne rfl
      rw [hammingDist_add_right]
      have := minDist_le_hammingDist hu hu' huu
      push_cast
      exact (min_le_left _ _).trans (two_mul (minDist C₁) ▸ add_le_add this this)
    · refine (min_le_right _ _).trans ((minDist_le_hammingDist hv hv' hvv).trans ?_)
      have h3 : hammingDist (u' + v') (u + v') = hammingDist u u' := by
        rw [hammingDist_add_right, hammingDist_comm]
      have := hammingDist_triangle (u + v) (u' + v') (u + v')
      rw [hammingDist_add_left, h3] at this
      exact_mod_cast this.trans_eq (add_comm _ _)

end PlotkinSum

section Rate

/-- The *rate* of a code `C : Set (ι → α)` over a finite alphabet `α`: `log_|α| |C| / |ι|`. -/
@[expose]
noncomputable def rate {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) : ℝ :=
  Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι

/-- A linear code over a finite field `F` has cardinality `|F| ^ dim F C`. -/
theorem card_linearCode_eq_pow_finrank {ι F : Type*} [Finite ι] [Field F] [Fintype F]
    (C : Submodule F (ι → F)) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]

/-- The rate of a linear code over a finite field `F` equals `dim F C / |ι|` (for `|ι| > 0`). -/
theorem rate_linearCode_eq_finrank_div_card {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    (hι : 0 < Fintype.card ι) (C : Submodule F (ι → F)) :
    rate (C : Set (ι → F)) = Module.finrank F C / Fintype.card ι := by
  have hF : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hι' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [rate, show Nat.card (C : Set (ι → F)) = Nat.card C from rfl, card_linearCode_eq_pow_finrank]
  push_cast
  rw [div_left_inj₀ hι', Real.logb_self_pow (zero_lt_one.trans hF) hF.ne']

end Rate

section KerBounds

/-- Over a finite ring `R`, `|R| ^ |ι| ≤ |ker f| * |R| ^ |κ|` for any linear map
`f : (ι → R) →ₗ[R] (κ → R)`. -/
theorem card_pow_le_card_ker_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [Fintype R]
    (f : (ι → R) →ₗ[R] (κ → R)) :
    Fintype.card R ^ Fintype.card ι ≤ Nat.card f.ker * Fintype.card R ^ Fintype.card κ := by
  have h := AddSubgroup.card_ker_mul_card_range f.toAddMonoidHom
  have hrange : Nat.card f.toAddMonoidHom.range ≤ Fintype.card R ^ Fintype.card κ :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq <| by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := R), Nat.card_eq_fintype_card (α := κ)]
  rw [show Nat.card f.toAddMonoidHom.ker = Nat.card f.ker from rfl, Nat.card_fun,
    Nat.card_eq_fintype_card (α := R), Nat.card_eq_fintype_card (α := ι)] at h
  exact h ▸ Nat.mul_le_mul_left _ hrange

/-- Over a finite ring `R` (`|R| ≥ 1`), `|R| ^ (|ι| - |κ|) ≤ |ker f|`. -/
theorem pow_sub_le_card_ker {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [Fintype R]
    (f : (ι → R) →ₗ[R] (κ → R)) :
    Fintype.card R ^ (Fintype.card ι - Fintype.card κ) ≤ Nat.card f.ker := by
  rcases le_total (Fintype.card κ) (Fintype.card ι) with hle | hle
  · refine le_of_mul_le_mul_right ?_ (pow_pos (Fintype.card_pos (α := R)) (Fintype.card κ))
    simpa only [← pow_add, Nat.sub_add_cancel hle] using card_pow_le_card_ker_mul f
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]
    exact Nat.card_pos

/-- Over a finite nontrivial ring `R`, `rate (ker f) ≥ 1 - |κ| / |ι|`. -/
theorem one_sub_card_div_card_le_rate_ker {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R]
    [Fintype R] [Nontrivial R] (hι : 0 < Fintype.card ι) (f : (ι → R) →ₗ[R] (κ → R)) :
    1 - (Fintype.card κ : ℝ) / Fintype.card ι ≤ rate (f.ker : Set (ι → R)) := by
  have hpos : (0 : ℝ) < Nat.card f.ker := by exact_mod_cast Nat.card_pos (α := f.ker)
  have hR : (1 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.one_lt_card
  have hpow : (Fintype.card R : ℝ) ^ Fintype.card ι ≤
      Nat.card f.ker * (Fintype.card R : ℝ) ^ Fintype.card κ := by
    exact_mod_cast card_pow_le_card_ker_mul f
  have h1 := Real.logb_le_logb_of_le hR (by positivity) hpow
  rw [Real.logb_mul hpos.ne' (by positivity),
    Real.logb_self_pow (zero_lt_one.trans hR) hR.ne',
    Real.logb_self_pow (zero_lt_one.trans hR) hR.ne'] at h1
  rw [rate, show Nat.card (f.ker : Set (ι → R)) = Nat.card f.ker from rfl, sub_le_iff_le_add,
    ← add_div, le_div_iff₀ (by exact_mod_cast hι), one_mul]
  linarith

end KerBounds

section ExtendAndShorten

/-- Finite-sum representation of `extend emb z` as an indicator sum over `emb`. -/
theorem extend_eq_sum {κ ι M : Type*} [Fintype κ] [DecidableEq ι] [AddCommMonoid M]
    (emb : κ ↪ ι) (z : κ → M) (i : ι) :
    extend emb z i = ∑ j : κ, if emb j = i then z j else 0 := by
  by_cases h : ∃ j, emb j = i
  · rcases h with ⟨j, rfl⟩
    rw [extend_emb, Finset.sum_eq_single j (fun _ _ hj' => by simp [emb.injective.ne hj'])
      (by simp)]
    simp
  · push Not at h
    simp [extend_of_notMem emb z h, h]

/-- Zero-extension as an `R`-linear map `(κ → M) →ₗ[R] (ι → M)`. -/
noncomputable def extendLinearMap {κ ι : Type*} (R M : Type*)
    [Semiring R] [AddCommMonoid M] [Module R M] (emb : κ ↪ ι) : (κ → M) →ₗ[R] (ι → M) :=
  Function.ExtendByZero.linearMap R M emb

/-- Applying `extendLinearMap` agrees with `extend`. -/
@[simp]
theorem extendLinearMap_apply {κ ι : Type*} (R M : Type*)
    [Semiring R] [AddCommMonoid M] [Module R M] (emb : κ ↪ ι) (z : κ → M) :
    extendLinearMap R M emb z = extend emb z := by
  rw [extend_eq]
  ext i
  exact Function.ExtendByZero.linearMap_apply R M emb z i

/-- Zero-extension preserves Hamming distance for any pointed alphabet. -/
theorem hammingDist_extend {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [Zero M] [DecidableEq M] (emb : κ ↪ ι) (z₁ z₂ : κ → M) :
    hammingDist (extend emb z₁) (extend emb z₂) = hammingDist z₁ z₂ := by
  classical
  simpa only [Finset.map_empty, Finset.card_map, card_disagreementsOutside_empty] using
    congrArg Finset.card (disagreementsOutside_extend emb ∅ z₁ z₂)

/-- Zero-extension preserves Hamming weight. -/
theorem hammingNorm_extend {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [Zero M] [DecidableEq M] (emb : κ ↪ ι) (z : κ → M) :
    hammingNorm (extend emb z) = hammingNorm z := by
  have hz : extend emb (0 : κ → M) = 0 := by simp [extend_eq]
  simpa only [hz, hammingDist_zero_right] using hammingDist_extend emb z 0

/-- Puncturing a code `C` along coordinate map `emb : κ → ι`: restricting words to `emb`. -/
def puncture {κ ι : Type*} {α : Type*} (C : Set (ι → α)) (emb : κ → ι) : Set (κ → α) :=
  (fun x => x ∘ emb) '' C

/-- Puncturing a linear code `C` along `emb : κ → ι`. -/
def punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (emb : κ → ι) : Submodule R (κ → M) :=
  C.map (LinearMap.funLeft R M emb)

/-- Membership in a punctured code `puncture C emb`. -/
@[simp]
theorem mem_puncture {κ ι α : Type*} {C : Set (ι → α)} {emb : κ → ι} {y : κ → α} :
    y ∈ puncture C emb ↔ ∃ x ∈ C, x ∘ emb = y :=
  Iff.rfl

/-- Membership in a punctured linear code `punctureLinear C emb`. -/
@[simp]
theorem mem_punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Submodule R (ι → M)} {emb : κ → ι} {y : κ → M} :
    y ∈ punctureLinear C emb ↔ ∃ x ∈ C, x ∘ emb = y :=
  Iff.rfl

/-- Coercion of `punctureLinear C emb` agrees with `puncture (C : Set _) emb`. -/
@[simp]
theorem coe_punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (emb : κ → ι) :
    (punctureLinear C emb : Set (κ → M)) = puncture (C : Set (ι → M)) emb := by
  ext y
  exact Iff.rfl

/-- Two words differ on at most the coordinates where their restrictions along `emb` differ and the
coordinates outside the image of `emb`. -/
private theorem hammingDist_le_hammingDist_comp_add {κ ι α : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (emb : κ → ι) (x y : ι → α) :
    hammingDist x y ≤
      hammingDist (x ∘ emb) (y ∘ emb) + (Finset.univ \ Finset.univ.image emb).card := by
  open Finset in
  have hsub : ({i | x i ≠ y i} : Finset ι) ⊆
      ({j | x (emb j) ≠ y (emb j)} : Finset κ).image emb ∪ (univ \ univ.image emb) := by
    intro i hi
    by_cases h : i ∈ univ.image emb
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact mem_union_left _ (mem_image_of_mem emb (by simpa using hi))
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ i, h⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))

/-- **Puncturing loses at most one unit of distance per deleted coordinate**: restricting the words
of `C` along `emb` lowers the minimum distance by at most the number of coordinates outside the
image of `emb`. Distinct codewords that become equal do not count, so the bound holds even when
puncturing merges codewords. -/
theorem minDist_le_minDist_puncture_add {κ ι α : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (C : Set (ι → α)) (emb : κ → ι) :
    minDist C ≤ minDist (puncture C emb) + (Finset.univ \ Finset.univ.image emb).card := by
  by_cases hP : (puncture C emb).Nontrivial
  · obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩ := exists_hammingDist_eq_minDist hP
    rw [← hd]
    exact (minDist_le_hammingDist hx hy fun h => hxy (h ▸ rfl)).trans
      (by exact_mod_cast hammingDist_le_hammingDist_comp_add emb x y)
  · rw [minDist_eq_top_iff.2 (Set.not_nontrivial_iff.1 hP), top_add]
    exact le_top

/-- Shortening a code `C` along an embedding `emb : κ ↪ ι`: words whose zero-extension lies in
`C`. -/
def shorten {κ ι M : Type*} [Zero M]
    (C : Set (ι → M)) (emb : κ ↪ ι) : Set (κ → M) :=
  {z | extend emb z ∈ C}

/-- Shortening a linear code `C` along `emb : κ ↪ ι`. -/
noncomputable def shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) :
    Submodule R (κ → M) :=
  C.comap (extendLinearMap R M emb)

/-- Membership in `shorten C emb` means the zero-extension lies in `C`. -/
@[simp]
theorem mem_shorten {κ ι M : Type*} [Zero M]
    (C : Set (ι → M)) (emb : κ ↪ ι) (z : κ → M) :
    z ∈ shorten C emb ↔ extend emb z ∈ C := by
  rfl

/-- Membership in `shortenLinear C emb` means the zero-extension lies in `C`. -/
@[simp]
theorem mem_shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) (z : κ → M) :
    z ∈ shortenLinear C emb ↔ extend emb z ∈ C := by
  simp only [shortenLinear, Submodule.mem_comap, extendLinearMap_apply]

/-- As a set, `shortenLinear C emb` equals `shorten (C : Set (ι → M)) emb`. -/
@[simp]
theorem coe_shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) :
    ((shortenLinear C emb : Submodule R (κ → M)) : Set (κ → M)) =
      shorten (C : Set (ι → M)) emb := by
  ext z
  simp only [SetLike.mem_coe, mem_shortenLinear, mem_shorten]

/-- Shortening cannot decrease minimum distance. -/
theorem le_minDist_shorten {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [Zero M] [DecidableEq M] (C : Set (ι → M)) (emb : κ ↪ ι) :
    minDist C ≤ minDist (shorten C emb) := by
  refine le_minDist_iff.2 fun z₁ hz₁ z₂ hz₂ hne => ?_
  rw [← hammingDist_extend emb z₁ z₂]
  exact minDist_le_hammingDist hz₁ hz₂ fun h => hne (extend_injective emb h)

end ExtendAndShorten

section ParityExtension

open Finset

/-- **Odd minimum distance is even minimum distance one coordinate longer.** For every `t`, a
binary code of length `n` with `M` words and minimum distance at least `2 t + 1` exists iff a binary
code of length `n + 1` with `M` words and minimum distance at least `2 t + 2` exists. Writing
`A(n, d)` for the largest number of words in a binary code of length `n` and minimum distance at
least `d`, this is the classical identity `A(n, 2 t + 1) = A(n + 1, 2 t + 2)`.

Appending to each word the parity of its bits (`BitString.parityComplete false`) makes every
distance even, so it raises the odd distances by one and keeps the others
(`BitString.hammingDist_parityComplete`); deleting the last coordinate lowers every distance by at
most one (`minDist_le_minDist_puncture_add`), and keeps the words distinct because distinct
codewords differ in at least `2` coordinates. -/
theorem exists_card_eq_and_two_mul_add_one_le_minDist_iff (n t M : ℕ) :
    (∃ C : Finset (Fin n → Bool), #C = M ∧
        ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → Bool))) ↔
      ∃ D : Finset (Fin (n + 1) → Bool), #D = M ∧
        ((2 * t + 2 : ℕ) : ℕ∞) ≤ minDist (D : Set (Fin (n + 1) → Bool)) := by
  constructor
  · rintro ⟨C, rfl, hC⟩
    have hext : Function.Injective (BitString.parityComplete false (j := n)) := fun x y h => by
      simpa only [BitString.parityComplete, Fin.init_snoc] using congrArg Fin.init h
    refine ⟨C.image (BitString.parityComplete false), card_image_of_injective _ hext,
      le_minDist_iff.2 ?_⟩
    simp only [coe_image, Set.mem_image, mem_coe]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hd := le_minDist_iff.1 hC x hx y hy fun h => hxy (h ▸ rfl)
    rw [BitString.hammingDist_parityComplete]
    norm_cast at hd ⊢
    omega
  · rintro ⟨D, rfl, hD⟩
    have hcard : #(univ \ univ.image (Fin.castSucc : Fin n → Fin (n + 1))) = 1 := by simp
    have hle := hcard ▸
      hammingDist_le_hammingDist_comp_add (α := Bool) (Fin.castSucc : Fin n → Fin (n + 1))
    have hinj : Set.InjOn (fun u : Fin (n + 1) → Bool => u ∘ Fin.castSucc) D := by
      intro u hu v hv huv
      by_contra hne
      have h2 := le_minDist_iff.1 hD u hu v hv hne
      have h1 := hle u v
      simp only at huv
      rw [huv, hammingDist_self] at h1
      norm_cast at h2
      omega
    refine ⟨D.image fun u => u ∘ Fin.castSucc, card_image_of_injOn hinj, ?_⟩
    have hP := minDist_le_minDist_puncture_add (D : Set (Fin (n + 1) → Bool)) Fin.castSucc
    rw [hcard] at hP
    rw [coe_image]
    change _ ≤ minDist (puncture (D : Set (Fin (n + 1) → Bool)) Fin.castSucc)
    generalize minDist (puncture (D : Set (Fin (n + 1) → Bool)) Fin.castSucc) = m at hP ⊢
    induction m using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      have := hD.trans hP
      norm_cast at this ⊢
      omega

end ParityExtension

end Cslib.Code
