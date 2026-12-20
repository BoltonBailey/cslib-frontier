/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One-Cut and Two-Cut Coherence Width, Homogeneous ABPs, and Product Rank

This module develops one-cut (restricted strength / polynomial slice rank) and two-cut coherence
decompositions of homogeneous multivariate polynomials, their endpoint-subspace characterizations,
the lower bound on homogeneous algebraic branching program (ABP) width, and the quadratic
equivalence with three-factor product rank. These definitions and bounds are original
to this formalization, modeling homogeneous ABP width via two-cut coherence and
three-factor product rank over two internal ABP layers with `0 < k ≤ ℓ < d`.

## Main definitions

* `Cslib.Circuits.Arithmetic.HasOneCutWidth`,
  `Cslib.Circuits.Arithmetic.oneCutComplexity`: degree-`k` restricted strength
  (polynomial slice rank at `k = 1`), taking values in `ℕ∞` (`⊤` when infeasible).
* `Cslib.Circuits.Arithmetic.HasTwoCutWidth`,
  `Cslib.Circuits.Arithmetic.twoCutComplexity`: two-cut coherence width across
  degree cuts `(k, ℓ)`, taking values in `ℕ∞` (`⊤` when infeasible).
* `Cslib.Circuits.Arithmetic.oneCutEndpointSpan`,
  `Cslib.Circuits.Arithmetic.twoCutEndpointSpan`: endpoint-subspace spans
  `P · R_{d - k}` and `P · R_{ℓ - k} · Q`.
* `Cslib.Circuits.Arithmetic.HomogeneousABP`,
  `Cslib.Circuits.Arithmetic.minABPWidth`: layered single-source/single-sink
  homogeneous algebraic branching programs and their minimum internal width in `ℕ∞`.
* `Cslib.Circuits.Arithmetic.HasThreeFactorWidth`,
  `Cslib.Circuits.Arithmetic.threeFactorProductRank`: three-factor product rank in `ℕ∞`
  for a degree profile `(k, ℓ - k, d - ℓ)`.

## Main results

* `Cslib.Circuits.Arithmetic.oneCutComplexity_eq_min_finrank_subspace` &
  `Cslib.Circuits.Arithmetic.twoCutComplexity_eq_min_max_finrank_subspace`:
  endpoint-subspace characterizations of one-cut and two-cut width.
* `Cslib.Circuits.Arithmetic.max_oneCutComplexity_le_twoCutComplexity`:
  local lower bound `max(C_k(f), C_ℓ(f)) ≤ C_{k,ℓ}(f)`.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_minABPWidth`:
  two-cut width lower-bounds minimum homogeneous ABP width.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_threeFactorProductRank_le_sq`:
  quadratic comparison `C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2` with three-factor product rank.
-/

public section

noncomputable section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped BigOperators

/-! ### Core one-cut and two-cut coherence definitions -/

section CoreDefs

variable {σ F : Type*} [CommSemiring F]

/-- Existence of a degree-`(k, d - k)` one-cut decomposition of `f` of width `r` with `k ≤ d`. -/
def HasOneCutWidth (k d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  k ≤ d ∧
    ∃ (p q : Fin r → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i, (q i).IsHomogeneous (d - k)) ∧
      f = ∑ i, p i * q i

/-- Characterization of `HasOneCutWidth`. -/
theorem hasOneCutWidth_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      k ≤ d ∧
        ∃ (p q : Fin r → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i, (q i).IsHomogeneous (d - k)) ∧
          f = ∑ i, p i * q i :=
  Iff.rfl

/-- Any polynomial admitting a degree-`(k, d - k)` one-cut decomposition is homogeneous of
degree `d`. -/
theorem HasOneCutWidth.isHomogeneous {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : f.IsHomogeneous d := by
  obtain ⟨hk, p, q, hp, hq, rfl⟩ := h
  exact IsHomogeneous.sum _ _ d fun i _ ↦ Nat.add_sub_cancel' hk ▸ (hp i).mul (hq i)

/-- The degree-`k` restricted strength `C_k(f)` (at `k = 1`, polynomial slice rank), defined in
`ℕ∞` as the least width `r` of a representation `f = ∑_{i=1}^r p_i q_i` with `k ≤ d`,
`p_i ∈ R_k`, and `q_i ∈ R_{d - k}`, or `⊤` if none exists. -/
def oneCutComplexity (k d : ℕ) (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasOneCutWidth k d f r), (r : ℕ∞)

/-- Existence of a degree-`(k, l - k, d - l)` two-cut representation of `f` of width `r` with
`k ≤ l ≤ d`. -/
def HasTwoCutWidth (k l d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  k ≤ l ∧ l ≤ d ∧
    ∃ (p : Fin r → MvPolynomial σ F)
      (m : Fin r → Fin r → MvPolynomial σ F)
      (q : Fin r → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
      (∀ j, (q j).IsHomogeneous (d - l)) ∧
      f = ∑ i, ∑ j, p i * m i j * q j

/-- Characterization of `HasTwoCutWidth`. -/
theorem hasTwoCutWidth_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasTwoCutWidth k l d f r ↔
      k ≤ l ∧ l ≤ d ∧
        ∃ (p : Fin r → MvPolynomial σ F)
          (m : Fin r → Fin r → MvPolynomial σ F)
          (q : Fin r → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
          (∀ j, (q j).IsHomogeneous (d - l)) ∧
          f = ∑ i, ∑ j, p i * m i j * q j :=
  Iff.rfl

/-- Any polynomial admitting a degree-`(k, l - k, d - l)` two-cut representation is homogeneous of
degree `d`. -/
theorem HasTwoCutWidth.isHomogeneous {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : f.IsHomogeneous d := by
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  refine IsHomogeneous.sum _ _ d fun i _ ↦ IsHomogeneous.sum _ _ d fun j _ ↦ ?_
  exact (show k + (l - k) + (d - l) = d by omega) ▸ ((hp i).mul (hm i j)).mul (hq j)

/-- The two-cut coherence complexity `C_{k,ℓ}(f)` in `ℕ∞`, defined as the least `r` for which
`k ≤ ℓ ≤ d` and `f = ∑_{i,j=1}^r p_i m_{ij} q_j` with `p_i ∈ R_k`, `m_{ij} ∈ R_{ℓ - k}`, and
`q_j ∈ R_{d - ℓ}`, or `⊤` if none exists. -/
def twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasTwoCutWidth k l d f r), (r : ℕ∞)

/-- Subadditivity of `HasOneCutWidth`. -/
theorem HasOneCutWidth.add {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ F}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f + g) (r₁ + r₂) := by
  obtain ⟨hk, p₁, q₁, hp₁, hq₁, rfl⟩ := hf
  obtain ⟨_, p₂, q₂, hp₂, hq₂, rfl⟩ := hg
  exact ⟨hk, Fin.append p₁ p₂, Fin.append q₁ q₂,
    Fin.addCases (fun a ↦ by simpa using hp₁ a) (fun b ↦ by simpa using hp₂ b),
    Fin.addCases (fun a ↦ by simpa using hq₁ a) (fun b ↦ by simpa using hq₂ b),
    by simp [Fin.sum_univ_add]⟩

/-- A single product `p * q` with `k ≤ d`, `p ∈ R_k`, and `q ∈ R_{d - k}` has one-cut width `1`. -/
theorem hasOneCutWidth_mul {k d : ℕ} {p q : MvPolynomial σ F} (hk : k ≤ d)
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous (d - k)) : HasOneCutWidth k d (p * q) 1 :=
  ⟨hk, fun _ ↦ p, fun _ ↦ q, fun _ ↦ hp, fun _ ↦ hq, by simp⟩

/-- `HasOneCutWidth` is closed under finite sums, with the widths adding up. -/
theorem HasOneCutWidth.sum {ι : Type*} {k d : ℕ} (s : Finset ι) {f : ι → MvPolynomial σ F}
    {r : ι → ℕ} (hk : k ≤ d) (h : ∀ i ∈ s, HasOneCutWidth k d (f i) (r i)) :
    HasOneCutWidth k d (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨hk, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (s.mem_insert_self a)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every homogeneous polynomial of degree `d` admits a one-cut decomposition at any cut
`k ≤ d`. -/
private lemma exists_hasOneCutWidth {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r, HasOneCutWidth k d f r := by
  classical
  refine ⟨∑ _m ∈ f.support, 1, ?_⟩
  nth_rw 1 [f.as_sum]
  refine HasOneCutWidth.sum (F := F) f.support hk fun m hm ↦ ?_
  have hdeg : m.degree = d := (Finsupp.degree_apply m).trans (hf.degree_eq_sum_deg_support hm).symm
  obtain ⟨m₁, hm₁le, hd1⟩ := Finsupp.exists_le_degree_eq m k (hdeg.symm ▸ hk)
  obtain ⟨m₂, hm12⟩ := le_iff_exists_add.mp hm₁le
  have hd2 : m₂.degree = d - k := by
    have := congrArg Finsupp.degree hm12
    rw [map_add, hd1, hdeg] at this
    omega
  have hmul : monomial m (f.coeff m) = monomial m₁ (f.coeff m) * monomial m₂ 1 := by
    rw [monomial_mul_monomial, mul_one, ← hm12]
  exact hmul ▸ hasOneCutWidth_mul hk (isHomogeneous_monomial _ hd1) (isHomogeneous_monomial _ hd2)

/-- Padding a rectangular three-block factorization of left width `rL ≤ R` and right width
`rR ≤ R` yields a square two-cut representation of width `R`. -/
private lemma hasTwoCutWidth_of_rect_le {k l d rL rR R : ℕ}
    (hkl : k ≤ l) (hld : l ≤ d) (hL : rL ≤ R) (hR : rR ≤ R)
    (p : Fin rL → MvPolynomial σ F) (m : Fin rL → Fin rR → MvPolynomial σ F)
    (q : Fin rR → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous k) (hm : ∀ i j, (m i j).IsHomogeneous (l - k))
    (hq : ∀ j, (q j).IsHomogeneous (d - l)) :
    HasTwoCutWidth k l d (∑ i, ∑ j, p i * m i j * q j) R := by
  let p' (i : Fin R) : MvPolynomial σ F := if hi : i.val < rL then p ⟨i.val, hi⟩ else 0
  let q' (j : Fin R) : MvPolynomial σ F := if hj : j.val < rR then q ⟨j.val, hj⟩ else 0
  let m' (i j : Fin R) : MvPolynomial σ F :=
    if hi : i.val < rL then if hj : j.val < rR then m ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  refine ⟨hkl, hld, p', m', q',
    fun i ↦ dite (i.val < rL) (fun hi ↦ by simpa only [p', hi, ↓reduceDIte] using hp ⟨i.val, hi⟩)
      (fun hi ↦ by simpa only [p', hi, ↓reduceDIte] using isHomogeneous_zero σ F k),
    fun i j ↦ by
      dsimp only [m']
      split_ifs
      exacts [hm _ _, isHomogeneous_zero σ F (l - k), isHomogeneous_zero σ F (l - k)],
    fun j ↦ dite (j.val < rR) (fun hj ↦ by simpa only [q', hj, ↓reduceDIte] using hq ⟨j.val, hj⟩)
      (fun hj ↦ by simpa only [q', hj, ↓reduceDIte] using isHomogeneous_zero σ F (d - l)), ?_⟩
  symm
  have hinner (i : Fin R) : ∑ j : Fin R, p' i * m' i j * q' j =
      if hi : i.val < rL then ∑ j : Fin rR, p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ j * q j else 0 := by
    split_ifs with hi
    · rw [← Fin.sum_pad_zero hR]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [p', m', q']
      split_ifs <;> simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [p', hi]
  simp_rw [hinner]
  exact Fin.sum_pad_zero hL fun i ↦ ∑ j : Fin rR, p i * m i j * q j

/-- Monotonicity of `HasOneCutWidth` in the width parameter `r`. -/
theorem HasOneCutWidth.mono {k d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r₁) (hle : r₁ ≤ r₂) :
    HasOneCutWidth k d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h0 : HasOneCutWidth k d 0 c :=
    ⟨h.1, 0, 0, fun _ ↦ isHomogeneous_zero σ F k, fun _ ↦ isHomogeneous_zero σ F (d - k), by simp⟩
  simpa only [add_zero] using h.add h0

/-- Monotonicity of `HasTwoCutWidth` in the width parameter `r`. -/
theorem HasTwoCutWidth.mono {k l d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r₁) (hle : r₁ ≤ r₂) :
    HasTwoCutWidth k l d f r₂ := by
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  exact hasTwoCutWidth_of_rect_le hkl hld hle hle p m q hp hm hq

/-- `HasOneCutWidth k d f r` implies `oneCutComplexity k d f ≤ r`. -/
theorem oneCutComplexity_le {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : oneCutComplexity k d f ≤ r :=
  iInf₂_le r h

/-- `n ≤ oneCutComplexity k d f` holds iff every one-cut decomposition of `f` has width at least
`n`. -/
theorem le_oneCutComplexity_iff {k d : ℕ} {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ oneCutComplexity k d f ↔ ∀ r, HasOneCutWidth k d f r → n ≤ r :=
  le_iInf₂_iff

/-- Characterization of `oneCutComplexity k d f ≤ r` for finite `r`. -/
theorem oneCutComplexity_le_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    oneCutComplexity k d f ≤ r ↔ HasOneCutWidth k d f r := by
  refine ⟨fun h ↦ ?_, oneCutComplexity_le⟩
  simp only [oneCutComplexity, ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast] at h
  obtain ⟨_, hw, hle⟩ := h
  exact hw.mono hle

/-- `oneCutComplexity k d f` is finite iff `k ≤ d` and `f` is homogeneous of degree `d`. -/
theorem oneCutComplexity_ne_top_iff {k d : ℕ} {f : MvPolynomial σ F} :
    oneCutComplexity k d f ≠ ⊤ ↔ k ≤ d ∧ f.IsHomogeneous d := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hf⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
    have hw := oneCutComplexity_le_iff.mp hr.symm.le
    exact ⟨hw.1, hw.isHomogeneous⟩
  · obtain ⟨r, hr⟩ := exists_hasOneCutWidth hf hk
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) (oneCutComplexity_le hr)

/-- A homogeneous polynomial attains its `oneCutComplexity` at a finite width when `k ≤ d`. -/
theorem exists_hasOneCutWidth_eq_oneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r : ℕ, HasOneCutWidth k d f r ∧ (r : ℕ∞) = oneCutComplexity k d f := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (oneCutComplexity_ne_top_iff.mpr ⟨hk, hf⟩)
  exact ⟨r, oneCutComplexity_le_iff.mp hr.symm.le, hr⟩

/-- `HasTwoCutWidth k l d f r` implies `twoCutComplexity k l d f ≤ r`. -/
theorem twoCutComplexity_le {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : twoCutComplexity k l d f ≤ r :=
  iInf₂_le r h

/-- `n ≤ twoCutComplexity k l d f` holds iff every two-cut representation of `f` has width at
least `n`. -/
theorem le_twoCutComplexity_iff {k l d : ℕ} {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ twoCutComplexity k l d f ↔ ∀ r, HasTwoCutWidth k l d f r → n ≤ r :=
  le_iInf₂_iff

/-- Characterization of `twoCutComplexity k l d f ≤ r` for finite `r`. -/
theorem twoCutComplexity_le_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    twoCutComplexity k l d f ≤ r ↔ HasTwoCutWidth k l d f r := by
  refine ⟨fun h ↦ ?_, twoCutComplexity_le⟩
  simp only [twoCutComplexity, ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast] at h
  obtain ⟨_, hw, hle⟩ := h
  exact hw.mono hle

/-- The zero polynomial has one-cut complexity `0` at every valid cut `k ≤ d`. -/
@[simp]
theorem oneCutComplexity_zero {k d : ℕ} (hk : k ≤ d) :
    oneCutComplexity k d (0 : MvPolynomial σ F) = 0 :=
  le_antisymm (oneCutComplexity_le
    ⟨hk, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩) zero_le

/-- The zero polynomial has two-cut complexity `0` at every valid cut `k ≤ l ≤ d`. -/
@[simp]
theorem twoCutComplexity_zero {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d (0 : MvPolynomial σ F) = 0 :=
  le_antisymm (twoCutComplexity_le
    ⟨hkl, hld, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩) zero_le

/-- Negation preserves `HasOneCutWidth`. -/
theorem HasOneCutWidth.neg {R : Type*} [CommRing R] {k d r : ℕ} {f : MvPolynomial σ R}
    (hf : HasOneCutWidth k d f r) : HasOneCutWidth k d (-f) r := by
  obtain ⟨hk, p, q, hp, hq, rfl⟩ := hf
  exact ⟨hk, fun i ↦ -p i, q, fun i ↦ (hp i).neg, hq, by simp⟩

/-- Subadditivity of `HasOneCutWidth` for differences. -/
theorem HasOneCutWidth.sub {R : Type*} [CommRing R] {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ R}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f - g) (r₁ + r₂) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity of `oneCutComplexity`. -/
theorem oneCutComplexity_add_le (k d : ℕ) (f g : MvPolynomial σ F) :
    oneCutComplexity k d (f + g) ≤ oneCutComplexity k d f + oneCutComplexity k d g := by
  cases hf : oneCutComplexity k d f with
  | top => simp
  | coe r₁ =>
    cases hg : oneCutComplexity k d g with
    | top => simp
    | coe r₂ =>
      exact_mod_cast oneCutComplexity_le
        ((oneCutComplexity_le_iff.mp hf.le).add (oneCutComplexity_le_iff.mp hg.le))

/-- Symmetry of one-cut width: `HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r` when
`k ≤ d`. -/
theorem hasOneCutWidth_symm {k d r : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r := by
  constructor <;> rintro ⟨_, p, q, hp, hq, rfl⟩
  · exact ⟨Nat.sub_le d k, q, p, hq, fun i ↦ by simpa only [Nat.sub_sub_self hk] using hp i,
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩
  · exact ⟨hk, q, p, fun i ↦ by simpa only [Nat.sub_sub_self hk] using hq i, hp,
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩

/-- Symmetry of one-cut complexity: `C_k(f) = C_{d - k}(f)` when `k ≤ d`. -/
theorem oneCutComplexity_symm {k d : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    oneCutComplexity k d f = oneCutComplexity (d - k) d f := by
  simp only [oneCutComplexity, hasOneCutWidth_symm hk]

/-- Slice rank of any degree-`d` form (`1 ≤ d`) in finitely many variables is at most
`Fintype.card σ`. -/
theorem oneCutComplexity_one_le_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    oneCutComplexity 1 d f ≤ Fintype.card σ := by
  classical
  have hpick : ∀ m ∈ f.support, ∃ i : σ, Finsupp.single i 1 ≤ m := fun m hm ↦ by
    have hdeg : m.degree = d :=
      (Finsupp.degree_apply m).trans (hf.degree_eq_sum_deg_support hm).symm
    have hne : m ≠ 0 := fun h0 ↦ by
      simp [h0, Finsupp.degree_apply] at hdeg
      omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    exact ⟨i, Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)⟩
  let q (i : σ) : MvPolynomial σ F :=
    ∑ m ∈ f.support.attach.filter (fun m ↦ (hpick m.val m.property).choose = i),
      monomial (m.val - Finsupp.single i 1) (f.coeff m.val)
  have hle {i : σ} {m : {m // m ∈ f.support}}
      (hm : m ∈ f.support.attach.filter (fun m ↦ (hpick m.val m.property).choose = i)) :
      Finsupp.single i 1 ≤ m.val :=
    (Finset.mem_filter.mp hm).right ▸ (hpick m.val m.property).choose_spec
  have hsum : f = ∑ i : σ, X i * q i := by
    rw [f.as_sum, ← Finset.sum_attach,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun m : {m // m ∈ f.support} ↦ (hpick m.val m.property).choose)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hle hm)]
  have hw : HasOneCutWidth 1 d f (∑ _i : σ, 1) := hsum ▸ HasOneCutWidth.sum Finset.univ hd
    fun i _ ↦ hasOneCutWidth_mul hd (isHomogeneous_X F i)
      (IsHomogeneous.sum _ _ (d - 1) fun m hm ↦ isHomogeneous_monomial _ <| by
        have hdeg : m.val.degree = d :=
          (Finsupp.degree_apply m.val).trans (hf.degree_eq_sum_deg_support m.property).symm
        have htot := congrArg Finsupp.degree (tsub_add_cancel_of_le (hle hm))
        rw [map_add, Finsupp.degree_single, hdeg] at htot
        omega)
  simpa using oneCutComplexity_le hw

/-- Any rectangular three-block factorization of left width `rL` and right width `rR` yields a
square two-cut representation of width `max rL rR` when `k ≤ l ≤ d`. -/
theorem hasTwoCutWidth_of_rect {k l d rL rR : ℕ} (hkl : k ≤ l) (hld : l ≤ d)
    (p : Fin rL → MvPolynomial σ F)
    (m : Fin rL → Fin rR → MvPolynomial σ F)
    (q : Fin rR → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous k)
    (hm : ∀ i j, (m i j).IsHomogeneous (l - k))
    (hq : ∀ j, (q j).IsHomogeneous (d - l)) :
    HasTwoCutWidth k l d (∑ i, ∑ j, p i * m i j * q j) (max rL rR) :=
  hasTwoCutWidth_of_rect_le hkl hld (le_max_left _ _) (le_max_right _ _) p m q hp hm hq

/-- Local lower bound: `max(C_k(f), C_ℓ(f)) ≤ C_{k,ℓ}(f)`. -/
theorem max_oneCutComplexity_le_twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) :
    max (oneCutComplexity k d f) (oneCutComplexity l d f) ≤ twoCutComplexity k l d f := by
  refine le_twoCutComplexity_iff.mpr fun r ⟨hkl, hld, p, m, q, hp, hm, hq, hfeq⟩ ↦ max_le ?_ ?_
  · refine oneCutComplexity_le ⟨hkl.trans hld, p, fun i ↦ ∑ j, m i j * q j, hp, fun i ↦
      IsHomogeneous.sum _ _ _ fun j _ ↦ ?_, hfeq.trans (by sum_ring)⟩
    exact (show l - k + (d - l) = d - k by omega) ▸ (hm i j).mul (hq j)
  · refine oneCutComplexity_le ⟨hld, fun j ↦ ∑ i, p i * m i j, q, fun j ↦
      IsHomogeneous.sum _ _ _ fun i _ ↦ ?_, hq, hfeq.trans (by sum_ring)⟩
    exact (show k + (l - k) = l by omega) ▸ (hp i).mul (hm i j)

end CoreDefs

/-! ### Endpoint-subspace characterization -/

section EndpointSubspace

section SpanDefs

variable {σ F : Type*} [CommSemiring F]

/-- The subspace `P · R_{d - k}` spanned by products `p * q` with `p ∈ P` and `q ∈ R_{d - k}`. -/
def oneCutEndpointSpan (k d : ℕ) (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.val * q.val}

/-- Semantic span characterization of `oneCutEndpointSpan`. -/
theorem oneCutEndpointSpan_eq_span (k d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    oneCutEndpointSpan k d P =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.val * q.val} := by
  rfl

/-- The subspace `P · R_{l - k} · Q` spanned by three-factor products `p * m * q` with
`p ∈ P`, `m ∈ R_{l - k}`, and `q ∈ Q`. -/
def twoCutEndpointSpan (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
        ∃ q ∈ Q, x = p.val * m.val * q.val}

/-- Semantic span characterization of `twoCutEndpointSpan`. -/
theorem twoCutEndpointSpan_eq_span (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    twoCutEndpointSpan k l d P Q =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
            ∃ q ∈ Q, x = p.val * m.val * q.val} := by
  rfl

end SpanDefs

variable {σ F : Type*} [Field F]

/-- Expansion in a basis: if `f ∈ P · R_{d - k}` and `b` is a basis of `P`, then
`f = ∑ i, b i * q i` for some `q i ∈ R_{d - k}`. -/
theorem exists_sum_basis_mul_of_mem_oneCutEndpointSpan {ι : Type*} [Fintype ι] {k d : ℕ}
    {P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)} (b : Module.Basis ι F P)
    {f : MvPolynomial σ F} (hf : f ∈ oneCutEndpointSpan k d P) :
    ∃ q : ι → MvPolynomial σ F, (∀ i, (q i).IsHomogeneous (d - k)) ∧
      f = ∑ i, (b i : homogeneousSubmodule σ F k).val * q i := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro x ⟨p, hp, q, rfl⟩
    refine ⟨fun i ↦ b.repr ⟨p, hp⟩ i • q.val,
      fun i ↦ by simpa only [MvPolynomial.C_mul'] using q.property.C_mul _, ?_⟩
    have hp_eq : p.val = ∑ i, b.repr ⟨p, hp⟩ i • (b i : homogeneousSubmodule σ F k).val := by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul] using
        congrArg ((homogeneousSubmodule σ F k).subtype.comp P.subtype) (b.sum_repr ⟨p, hp⟩).symm
    rw [hp_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, mul_smul_comm]
  · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F (d - k), by simp⟩
  · rintro _ _ _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
    exact ⟨fun i ↦ q₁ i + q₂ i, fun i ↦ (hq₁ i).add (hq₂ i),
      by simp [mul_add, Finset.sum_add_distrib]⟩
  · rintro a _ _ ⟨q, hq, rfl⟩
    exact ⟨fun i ↦ a • q i, fun i ↦ by simpa only [MvPolynomial.C_mul'] using (hq i).C_mul a,
      by simp [Finset.smul_sum]⟩

/-- Every width-`r` one-cut decomposition of `f` yields a finite-dimensional subspace `P ≤ R_k`
of dimension at most `r` with `f ∈ P · R_{d - k}` (without assuming `[Finite σ]`). -/
theorem HasOneCutWidth.exists_subspace {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) :
    ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
      Module.Finite F P ∧ Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  classical
  obtain ⟨_, p, q, hp, hq, rfl⟩ := h
  refine ⟨_, Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _)),
    (finrank_span_le_card _).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)),
    Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
      ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨q i, hq i⟩, rfl⟩⟩

/-- Existence of a one-cut decomposition of width `r` at a valid cut `k ≤ d` is equivalent to
membership in `P · R_{d - k}` for some subspace `P ≤ R_k` of dimension at most `r`. -/
theorem hasOneCutWidth_iff_exists_subspace [Finite σ] {k d r : ℕ} {f : MvPolynomial σ F}
    (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔
      ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  refine ⟨fun h ↦ ?_, fun ⟨P, hdim, hf⟩ ↦ ?_⟩
  · obtain ⟨P, _, hdim, hf⟩ := h.exists_subspace
    exact ⟨P, hdim, hf⟩
  · have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    let b := Module.finBasis F P
    obtain ⟨q, hq, rfl⟩ := exists_sum_basis_mul_of_mem_oneCutEndpointSpan b hf
    exact HasOneCutWidth.mono ⟨hk, _, q, fun i ↦ (b i).val.property, hq, rfl⟩ hdim

/-- `C_k(f)` equals the minimum dimension (in `ℕ∞`) of a subspace `P ≤ R_k` with
`f ∈ P · R_{d - k}` when `k ≤ d`. -/
theorem oneCutComplexity_eq_min_finrank_subspace [Finite σ] {k d : ℕ} {f : MvPolynomial σ F}
    (hk : k ≤ d) :
    oneCutComplexity k d f =
      ⨅ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (_ : f ∈ oneCutEndpointSpan k d P), (Module.finrank F P : ℕ∞) :=
  le_antisymm
    (le_iInf₂ fun P hP ↦
      oneCutComplexity_le ((hasOneCutWidth_iff_exists_subspace hk).mpr ⟨P, le_rfl, hP⟩))
    (le_iInf₂ fun _ hr ↦ let ⟨P, hdim, hP⟩ := (hasOneCutWidth_iff_exists_subspace hk).mp hr
      iInf₂_le_of_le P hP (by exact_mod_cast hdim))

/-- Existence of a two-cut representation of width `r` at valid cuts `k ≤ l ≤ d` is equivalent to
membership in `P · R_{l - k} · Q` for subspaces `P ≤ R_k` and `Q ≤ R_{d - l}` of dimension at
most `r`. -/
theorem hasTwoCutWidth_iff_exists_subspaces [Finite σ] {k l d r : ℕ} {f : MvPolynomial σ F}
    (hkl : k ≤ l) (hld : l ≤ d) :
    HasTwoCutWidth k l d f r ↔
      ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) ≤ r ∧
        f ∈ twoCutEndpointSpan k l d P Q := by
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F (d - l))
  constructor
  · rintro ⟨_, _, p, m, q, hp, hm, hq, rfl⟩
    classical
    have hcard {n : ℕ} (v : Fin r → homogeneousSubmodule σ F n) :
        Module.finrank F (Submodule.span F (Set.range v)) ≤ r :=
      (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    refine ⟨_, _, max_le (hcard fun i ↦ ⟨p i, hp i⟩) (hcard fun j ↦ ⟨q j, hq j⟩),
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span
        ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨m i j, hm i j⟩,
          ⟨q j, hq j⟩, Submodule.subset_span ⟨j, rfl⟩, rfl⟩⟩
  · rintro ⟨P, Q, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Finite.of_injective Q.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F Q)
    let bP := Module.finBasis F P
    let bQ := Module.finBasis F Q
    have hrepr {m n : ℕ}
        {S : Submodule F (homogeneousSubmodule σ F n)} (b : Module.Basis (Fin m) F S)
        {u : homogeneousSubmodule σ F n} (hu : u ∈ S) :
        u.val = ∑ i, b.repr ⟨u, hu⟩ i • (b i : homogeneousSubmodule σ F n).val := by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul] using
        congrArg ((homogeneousSubmodule σ F n).subtype.comp S.subtype) (b.sum_repr ⟨u, hu⟩).symm
    have hrect : ∃ m : Fin (Module.finrank F P) → Fin (Module.finrank F Q) → MvPolynomial σ F,
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        f = ∑ i, ∑ j, (bP i : homogeneousSubmodule σ F k).val * m i j *
          (bQ j : homogeneousSubmodule σ F (d - l)).val := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨p, hp, m₀, q, hq, rfl⟩
        refine ⟨fun i j ↦ (bP.repr ⟨p, hp⟩ i * bQ.repr ⟨q, hq⟩ j) • m₀.val,
          fun i j ↦ by simpa only [MvPolynomial.C_mul'] using m₀.property.C_mul _, ?_⟩
        sum_ring [hrepr bP hp, hrepr bQ hq, Algebra.smul_def, map_mul]
      · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ isHomogeneous_zero σ F (l - k), by simp⟩
      · rintro _ _ _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        exact ⟨fun i j ↦ m₁ i j + m₂ i j, fun i j ↦ (hm₁ i j).add (hm₂ i j), by sum_ring⟩
      · rintro a _ _ ⟨m₁, hm₁, rfl⟩
        exact ⟨fun i j ↦ a • m₁ i j,
          fun i j ↦ by simpa only [MvPolynomial.C_mul'] using (hm₁ i j).C_mul a,
          by sum_ring [Algebra.smul_def]⟩
    obtain ⟨m, hm, rfl⟩ := hrect
    exact hasTwoCutWidth_of_rect_le hkl hld ((le_max_left _ _).trans hdim)
      ((le_max_right _ _).trans hdim)
      (fun i ↦ (bP i : homogeneousSubmodule σ F k).val) m
      (fun j ↦ (bQ j : homogeneousSubmodule σ F (d - l)).val)
      (fun i ↦ (bP i).val.property) hm (fun j ↦ (bQ j).val.property)

/-- `C_{k,ℓ}(f)` equals the minimum (in `ℕ∞`) of `max(dim P, dim Q)` over subspaces `P ≤ R_k` and
`Q ≤ R_{d - ℓ}` with `f ∈ P · R_{ℓ - k} · Q` when `k ≤ ℓ ≤ d`. -/
theorem twoCutComplexity_eq_min_max_finrank_subspace [Finite σ] {k l d : ℕ}
    {f : MvPolynomial σ F} (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      ⨅ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l)))
        (_ : f ∈ twoCutEndpointSpan k l d P Q),
        (max (Module.finrank F P) (Module.finrank F Q) : ℕ∞) :=
  le_antisymm
    (le_iInf fun P ↦ le_iInf₂ fun Q hPQ ↦
      twoCutComplexity_le ((hasTwoCutWidth_iff_exists_subspaces hkl hld).mpr ⟨P, Q, le_rfl, hPQ⟩))
    (le_iInf₂ fun _ hr ↦
      let ⟨P, Q, hdim, hPQ⟩ := (hasTwoCutWidth_iff_exists_subspaces hkl hld).mp hr
      (iInf_le _ P).trans (iInf₂_le_of_le Q hPQ
        (max_le (Nat.cast_le.mpr ((le_max_left _ _).trans hdim))
          (Nat.cast_le.mpr ((le_max_right _ _).trans hdim)))))

end EndpointSubspace

/-! ### Homogeneous ABPs and three-factor product rank -/

section ABPAndProductRank

/-- A homogeneous layered single-source/single-sink algebraic branching program (ABP) of degree
`d` over variables `σ` and semiring `F`. -/
structure HomogeneousABP (F : Type*) [CommSemiring F] (σ : Type*) (d : ℕ) where
  /-- Number of vertices in layer `k`. -/
  width : ℕ → ℕ
  /-- Single source at layer `0`. -/
  width_zero : width 0 = 1
  /-- Single sink at layer `d`. -/
  width_deg : width d = 1
  /-- Linear edge weights from layer `k` to layer `k + 1`. -/
  weight : (k : ℕ) → σ → Matrix (Fin (width k)) (Fin (width (k + 1))) F

namespace HomogeneousABP

variable {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ} (A : HomogeneousABP F σ d)

/-- The homogeneous linear form labelling the edge from layer `k` vertex `i` to layer `k + 1`
vertex `j`. -/
def edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) : MvPolynomial σ F :=
  ∑ x : σ, C (A.weight k x i j) * X x

/-- Expansion of `HomogeneousABP.edge` into a linear combination of variables. -/
theorem edge_eq (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    A.edge k i j = ∑ x : σ, C (A.weight k x i j) * X x := by
  rfl

/-- Every edge label of a homogeneous ABP is homogeneous of degree `1`. -/
theorem isHomogeneous_edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    (A.edge k i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun x _ ↦ isHomogeneous_C_mul_X _ x

/-- Sum over all length-`m` paths from vertex `i` of layer `a` to vertex `j` of layer `a + m`. -/
def pathPoly (a : ℕ) : (m : ℕ) → Fin (A.width a) → Fin (A.width (a + m)) → MvPolynomial σ F
  | 0, i, j => if i = j then 1 else 0
  | m + 1, i, j => ∑ u : Fin (A.width (a + m)), pathPoly a m i u * A.edge (a + m) u j

/-- Length-zero paths evaluate to the Kronecker delta on layer `a`. -/
@[simp]
theorem pathPoly_zero (a : ℕ) (i j : Fin (A.width a)) :
    A.pathPoly a 0 i j = if i = j then 1 else 0 := by
  rfl

/-- Recurrence for `pathPoly` across one additional layer. -/
theorem pathPoly_succ (a m : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + 1)))) :
    A.pathPoly a (m + 1) i j =
      ∑ u : Fin (A.width (a + m)), A.pathPoly a m i u * A.edge (a + m) u j := by
  rfl

/-- `pathPoly a m i j` is homogeneous of degree `m`. -/
theorem isHomogeneous_pathPoly (a m : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    (A.pathPoly a m i j).IsHomogeneous m := by
  induction m with
  | zero =>
    simp only [pathPoly_zero]
    split_ifs
    · exact isHomogeneous_one σ F
    · exact isHomogeneous_zero σ F 0
  | succ m ih =>
    simp only [pathPoly_succ]
    refine IsHomogeneous.sum _ _ (m + 1) fun u _ ↦ (ih u).mul (A.isHomogeneous_edge (a + m) u j)

/-- Path concatenation across an intermediate layer. -/
theorem pathPoly_add (a m n : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + n)))) :
    A.pathPoly a (m + n) i j =
      ∑ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
          A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) j) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, pathPoly_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rfl
  | succ n ih =>
    have hinner : ∀ {p q : ℕ} (hpq : p = q) (f : Fin (A.width q) → MvPolynomial σ F)
        (y : Fin (A.width (p + 1))),
        ∑ v : Fin (A.width p), f (Fin.cast (congrArg A.width hpq) v) * A.edge p v y =
          ∑ v : Fin (A.width q),
            f v * A.edge q v (Fin.cast (congrArg A.width (by omega)) y) := by
      rintro p _ rfl f y
      rfl
    calc A.pathPoly a (m + (n + 1)) i j
        = ∑ v : Fin (A.width (a + (m + n))),
            (∑ u : Fin (A.width (a + m)),
              A.pathPoly a m i u *
                A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) v)) *
              A.edge (a + (m + n)) v j := by
          simp only [Nat.add_succ, pathPoly_succ, ih]
      _ = ∑ u : Fin (A.width (a + m)), A.pathPoly a m i u *
            ∑ v : Fin (A.width (a + (m + n))),
              A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) v) *
                A.edge (a + (m + n)) v j := by
          sum_ring
      _ = _ := Finset.sum_congr rfl fun u _ ↦
          congrArg (A.pathPoly a m i u * ·)
            (hinner (Nat.add_assoc a m n).symm (A.pathPoly (a + m) n u) j)

/-- The polynomial computed by a homogeneous ABP. -/
def polynomial : MvPolynomial σ F :=
  ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
    A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j)

/-- Expansion of `HomogeneousABP.polynomial` as a sum over source-to-sink paths. -/
theorem polynomial_eq :
    A.polynomial =
      ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
        A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) := by
  rfl

/-- The computed polynomial is homogeneous of degree `d`. -/
theorem isHomogeneous_polynomial : A.polynomial.IsHomogeneous d :=
  IsHomogeneous.sum _ _ d fun i _ ↦
    IsHomogeneous.sum _ _ d fun _ _ ↦ A.isHomogeneous_pathPoly 0 d i _

/-- Internal layer width `max_{1 ≤ k ≤ d - 1} width k` of a homogeneous ABP. -/
def internalWidth : ℕ :=
  (Finset.Ioo 0 d).sup A.width

omit [Fintype σ] in
/-- Expansion of `HomogeneousABP.internalWidth` as the supremum of internal layer widths. -/
theorem internalWidth_eq : A.internalWidth = (Finset.Ioo 0 d).sup A.width := by
  rfl

omit [Fintype σ] in
/-- Every internal layer width `k` (`0 < k < d`) is bounded by `A.internalWidth`. -/
theorem width_le_internalWidth {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    A.width k ≤ A.internalWidth :=
  Finset.le_sup (f := A.width) (Finset.mem_Ioo.mpr ⟨hk0, hkd⟩)

end HomogeneousABP

/-- Minimum internal width (in `ℕ∞`) of a homogeneous degree-`d` ABP computing `f`, or `⊤` if no
homogeneous degree-`d` ABP computes `f`. -/
def minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ] (d : ℕ)
    (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (A : HomogeneousABP F σ d) (_ : A.polynomial = f), (A.internalWidth : ℕ∞)

/-- Any homogeneous degree-`d` ABP computing `f` upper-bounds `minABPWidth d f`. -/
theorem minABPWidth_le {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} (A : HomogeneousABP F σ d) (hA : A.polynomial = f) :
    minABPWidth d f ≤ A.internalWidth :=
  iInf₂_le A hA

/-- `n ≤ minABPWidth d f` holds iff every homogeneous degree-`d` ABP computing `f` has internal
width at least `n`. -/
theorem le_minABPWidth_iff {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ minABPWidth d f ↔ ∀ A : HomogeneousABP F σ d, A.polynomial = f → n ≤ A.internalWidth :=
  le_iInf₂_iff

/-- `minABPWidth d f` is finite iff some homogeneous degree-`d` ABP computes `f`. -/
theorem minABPWidth_ne_top_iff {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} :
    minABPWidth d f ≠ ⊤ ↔ ∃ A : HomogeneousABP F σ d, A.polynomial = f := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top A.internalWidth) (minABPWidth_le A hA)⟩
  obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.mp h
  have hle : minABPWidth d f ≤ w := hw.symm.le
  simp only [minABPWidth, ENat.iInf_le_natCast_iff] at hle
  obtain ⟨A, hA, _⟩ := hle
  exact ⟨A, hA⟩

/-- Every homogeneous ABP `A` of degree `d` satisfies
`C_{k,ℓ}(A.polynomial) ≤ max (A.width k) (A.width ℓ)` for `k ≤ ℓ ≤ d`. -/
theorem twoCutComplexity_le_max_abp_layer_widths {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) (A : HomogeneousABP F σ d) :
    twoCutComplexity k l d A.polynomial ≤ (max (A.width k) (A.width l) : ℕ) := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hld
  let p (u : Fin (A.width (0 + k))) : MvPolynomial σ F :=
    ∑ i : Fin (A.width 0), A.pathPoly 0 k i u
  let m (u : Fin (A.width (0 + k))) (v : Fin (A.width (0 + (k + m₁)))) : MvPolynomial σ F :=
    A.pathPoly (0 + k) m₁ u (Fin.cast (congrArg A.width (Nat.add_assoc 0 k m₁).symm) v)
  let q (v : Fin (A.width (0 + (k + m₁)))) : MvPolynomial σ F :=
    ∑ j : Fin (A.width (k + m₁ + m₂)),
      A.pathPoly (0 + (k + m₁)) m₂ v
        (Fin.cast (congrArg A.width (Nat.add_assoc 0 (k + m₁) m₂).symm)
          (Fin.cast (congrArg A.width (Nat.zero_add _).symm) j))
  have hpoly : A.polynomial = ∑ u, ∑ v, p u * m u v * q v := by
    simp only [HomogeneousABP.polynomial_eq, A.pathPoly_add 0 (k + m₁) m₂, A.pathPoly_add 0 k m₁]
    sum_ring [p, m, q]
  rw [hpoly]
  simpa only [Nat.zero_add] using twoCutComplexity_le <|
    hasTwoCutWidth_of_rect hkl hld p m q
      (fun u ↦ IsHomogeneous.sum _ _ k fun i _ ↦ A.isHomogeneous_pathPoly 0 k i u)
      (fun u v ↦ by
        rw [Nat.add_sub_cancel_left]
        exact A.isHomogeneous_pathPoly (0 + k) m₁ u _)
      (fun v ↦ by
        rw [Nat.add_sub_cancel_left]
        exact IsHomogeneous.sum _ _ m₂ fun j _ ↦ A.isHomogeneous_pathPoly (0 + (k + m₁)) m₂ v _)

/-- Two-cut coherence width lower-bounds minimum homogeneous ABP width when `0 < k ≤ ℓ < d`. -/
theorem twoCutComplexity_le_minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hk0 : 0 < k) (hkl : k ≤ l) (hld : l < d) (f : MvPolynomial σ F) :
    twoCutComplexity k l d f ≤ minABPWidth d f := by
  refine le_minABPWidth_iff.mpr fun A hA ↦ ?_
  subst hA
  refine (twoCutComplexity_le_max_abp_layer_widths hkl hld.le A).trans ?_
  exact_mod_cast max_le (A.width_le_internalWidth hk0 (hkl.trans_lt hld))
    (A.width_le_internalWidth (hk0.trans_le hkl) hld)

/-- Existence of a three-factor product decomposition `f = ∑_{i=1}^s p_i m_i q_i` of degree
profile `(k, l - k, d - l)` with `k ≤ l ≤ d`. -/
def HasThreeFactorWidth {σ F : Type*} [CommSemiring F] (k l d : ℕ) (f : MvPolynomial σ F)
    (s : ℕ) : Prop :=
  k ≤ l ∧ l ≤ d ∧
    ∃ (p m q : Fin s → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i, (m i).IsHomogeneous (l - k)) ∧
      (∀ i, (q i).IsHomogeneous (d - l)) ∧
      f = ∑ i, p i * m i * q i

/-- Characterization of `HasThreeFactorWidth`. -/
theorem hasThreeFactorWidth_iff {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} :
    HasThreeFactorWidth k l d f s ↔
      k ≤ l ∧ l ≤ d ∧
        ∃ (p m q : Fin s → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i, (m i).IsHomogeneous (l - k)) ∧
          (∀ i, (q i).IsHomogeneous (d - l)) ∧
          f = ∑ i, p i * m i * q i :=
  Iff.rfl

/-- The three-factor product rank in `ℕ∞` for degree profile `(k, l - k, d - l)`, or `⊤` if no
three-factor decomposition exists. -/
def threeFactorProductRank {σ F : Type*} [CommSemiring F] (k l d : ℕ)
    (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : HasThreeFactorWidth k l d f s), (s : ℕ∞)

/-- `HasThreeFactorWidth k l d f s` implies `threeFactorProductRank k l d f ≤ s`. -/
theorem threeFactorProductRank_le {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} (h : HasThreeFactorWidth k l d f s) :
    threeFactorProductRank k l d f ≤ s :=
  iInf₂_le s h

/-- `n ≤ threeFactorProductRank k l d f` holds iff every three-factor decomposition of `f` has
width at least `n`. -/
theorem le_threeFactorProductRank_iff {σ F : Type*} [CommSemiring F] {k l d : ℕ}
    {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ threeFactorProductRank k l d f ↔ ∀ s, HasThreeFactorWidth k l d f s → n ≤ s :=
  le_iInf₂_iff

/-- A three-factor product decomposition of width `s` is a two-cut representation of width `s`
with diagonal middle matrix. -/
theorem HasThreeFactorWidth.hasTwoCutWidth {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} (h : HasThreeFactorWidth k l d f s) : HasTwoCutWidth k l d f s := by
  classical
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  refine ⟨hkl, hld, p, fun i j ↦ if i = j then m i else 0, q, hp, fun i j ↦ ?_, hq, by simp⟩
  dsimp only
  split_ifs
  exacts [hm i, isHomogeneous_zero σ F (l - k)]

/-- If `f = ∑ j, G j * Q j` where `k ≤ l ≤ d`, `G j` has a `(k, l - k)` one-cut decomposition of
width `r j`, and `Q j ∈ R_{d - l}`, then `f` has a three-factor decomposition of width
`∑ j, r j`. -/
theorem HasThreeFactorWidth.sum_mul {σ F ι : Type*} [CommSemiring F] [Fintype ι] {k l d : ℕ}
    (hkl : k ≤ l) (hld : l ≤ d)
    {G Q : ι → MvPolynomial σ F} {r : ι → ℕ} (hG : ∀ j, HasOneCutWidth k l (G j) (r j))
    (hQ : ∀ j, (Q j).IsHomogeneous (d - l)) :
    HasThreeFactorWidth k l d (∑ j, G j * Q j) (∑ j, r j) := by
  choose _ p m hp hm hGeq using hG
  let e : Fin (∑ j, r j) ≃ Σ j, Fin (r j) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨hkl, hld, fun x ↦ p (e x).1 (e x).2, fun x ↦ m (e x).1 (e x).2, fun x ↦ Q (e x).1,
    fun _ ↦ hp _ _, fun _ ↦ hm _ _, fun _ ↦ hQ _, ?_⟩
  rw [Fintype.sum_equiv e _ (fun x ↦ p x.1 x.2 * m x.1 x.2 * Q x.1) fun _ ↦ rfl,
    Fintype.sum_sigma]
  simp [hGeq, Finset.sum_mul]

/-- `twoCutComplexity k l d f` is finite iff `k ≤ l ≤ d` and `f` is homogeneous of degree `d`. -/
theorem twoCutComplexity_ne_top_iff {σ F : Type*} [CommSemiring F] {k l d : ℕ}
    {f : MvPolynomial σ F} :
    twoCutComplexity k l d f ≠ ⊤ ↔ k ≤ l ∧ l ≤ d ∧ f.IsHomogeneous d := by
  refine ⟨fun h ↦ ?_, fun ⟨hkl, hld, hf⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
    have hw := twoCutComplexity_le_iff.mp hr.symm.le
    exact ⟨hw.1, hw.2.1, hw.isHomogeneous⟩
  · obtain ⟨r, _, G, Q, hG, hQ, rfl⟩ := exists_hasOneCutWidth hf hld
    choose s hs using fun j ↦ exists_hasOneCutWidth (hG j) hkl
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (twoCutComplexity_le (HasThreeFactorWidth.sum_mul hkl hld hs hQ).hasTwoCutWidth)

/-- A homogeneous polynomial attains its `twoCutComplexity` at a finite width when `k ≤ l ≤ d`. -/
theorem exists_hasTwoCutWidth_eq_twoCutComplexity {σ F : Type*} [CommSemiring F] {k l d : ℕ}
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    ∃ r : ℕ, HasTwoCutWidth k l d f r ∧ (r : ℕ∞) = twoCutComplexity k l d f := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (twoCutComplexity_ne_top_iff.mpr ⟨hkl, hld, hf⟩)
  exact ⟨r, twoCutComplexity_le_iff.mp hr.symm.le, hr⟩

/-- Quadratic comparison between two-cut width and three-factor product rank:
`C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2`. -/
theorem twoCutComplexity_le_threeFactorProductRank_le_sq {σ F : Type*} [CommSemiring F]
    (k l d : ℕ) (f : MvPolynomial σ F) :
    twoCutComplexity k l d f ≤ threeFactorProductRank k l d f ∧
      threeFactorProductRank k l d f ≤ (twoCutComplexity k l d f) ^ 2 := by
  classical
  refine ⟨le_threeFactorProductRank_iff.mpr fun s hs ↦ twoCutComplexity_le hs.hasTwoCutWidth, ?_⟩
  cases hr : twoCutComplexity k l d f with
  | top => simp [sq]
  | coe r =>
    obtain ⟨hkl, hld, p, m, q, hp, hm, hq, hfeq⟩ := twoCutComplexity_le_iff.mp hr.le
    let e : Fin r × Fin r ≃ Fin (r ^ 2) := Fintype.equivFinOfCardEq (by simp [sq])
    exact_mod_cast threeFactorProductRank_le
      ⟨hkl, hld, fun t ↦ p (e.symm t).1, fun t ↦ m (e.symm t).1 (e.symm t).2,
        fun t ↦ q (e.symm t).2, fun _ ↦ hp _, fun _ ↦ hm _ _, fun _ ↦ hq _,
        hfeq.trans ((Fintype.sum_prod_type
          (fun x : Fin r × Fin r ↦ p x.1 * m x.1 x.2 * q x.2)).symm.trans
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm)⟩

/-- `threeFactorProductRank k l d f` is finite iff `k ≤ l ≤ d` and `f` is homogeneous of
degree `d`. -/
theorem threeFactorProductRank_ne_top_iff {σ F : Type*} [CommSemiring F]
    {k l d : ℕ} {f : MvPolynomial σ F} :
    threeFactorProductRank k l d f ≠ ⊤ ↔ k ≤ l ∧ l ≤ d ∧ f.IsHomogeneous d := by
  obtain ⟨h1, h2⟩ := twoCutComplexity_le_threeFactorProductRank_le_sq k l d f
  rw [← twoCutComplexity_ne_top_iff]
  exact ⟨fun h ↦ ne_top_of_le_ne_top h h1,
    fun h ↦ ne_top_of_le_ne_top ((sq (twoCutComplexity k l d f)).symm ▸ WithTop.mul_ne_top h h) h2⟩

end ABPAndProductRank

end Cslib.Circuits.Arithmetic
