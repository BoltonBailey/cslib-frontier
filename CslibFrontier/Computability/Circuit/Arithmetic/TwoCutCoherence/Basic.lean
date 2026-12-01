/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic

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
  (polynomial slice rank at `k = 1`).
* `Cslib.Circuits.Arithmetic.HasTwoCutWidth`,
  `Cslib.Circuits.Arithmetic.twoCutComplexity`: two-cut coherence width across
  degree cuts `(k, ℓ)`.
* `Cslib.Circuits.Arithmetic.oneCutEndpointSpan`,
  `Cslib.Circuits.Arithmetic.twoCutEndpointSpan`: endpoint-subspace spans
  `P · R_{d - k}` and `P · R_{ℓ - k} · Q`.
* `Cslib.Circuits.Arithmetic.HomogeneousABP`,
  `Cslib.Circuits.Arithmetic.minABPWidth`: layered single-source/single-sink
  homogeneous algebraic branching programs and their minimum internal width.
* `Cslib.Circuits.Arithmetic.HasThreeFactorWidth`,
  `Cslib.Circuits.Arithmetic.threeFactorProductRank`: three-factor product rank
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

/-- Existence of a degree-`(k, d - k)` one-cut decomposition of `f` of width `r`. -/
def HasOneCutWidth (k d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  ∃ (p q : Fin r → MvPolynomial σ F),
    (∀ i, (p i).IsHomogeneous k) ∧
    (∀ i, (q i).IsHomogeneous (d - k)) ∧
    f = ∑ i, p i * q i

/-- Characterization of `HasOneCutWidth`. -/
theorem hasOneCutWidth_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      ∃ (p q : Fin r → MvPolynomial σ F),
        (∀ i, (p i).IsHomogeneous k) ∧
        (∀ i, (q i).IsHomogeneous (d - k)) ∧
        f = ∑ i, p i * q i :=
  Iff.rfl

/-- The degree-`k` restricted strength `C_k(f)` (at `k = 1`, polynomial slice rank), defined as
the least width `r` of a representation `f = ∑_{i=1}^r p_i q_i` with `p_i ∈ R_k` and
`q_i ∈ R_{d - k}`. -/
def oneCutComplexity (k d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasOneCutWidth k d f r}

/-- Existence of a degree-`(k, l - k, d - l)` two-cut representation of `f` of width `r`. -/
def HasTwoCutWidth (k l d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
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
      ∃ (p : Fin r → MvPolynomial σ F)
        (m : Fin r → Fin r → MvPolynomial σ F)
        (q : Fin r → MvPolynomial σ F),
        (∀ i, (p i).IsHomogeneous k) ∧
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        (∀ j, (q j).IsHomogeneous (d - l)) ∧
        f = ∑ i, ∑ j, p i * m i j * q j :=
  Iff.rfl

/-- The two-cut coherence complexity `C_{k,ℓ}(f)`, defined as the least `r` for which
`f = ∑_{i,j=1}^r p_i m_{ij} q_j` with `p_i ∈ R_k`, `m_{ij} ∈ R_{ℓ - k}`, and `q_j ∈ R_{d - ℓ}`. -/
def twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasTwoCutWidth k l d f r}

/-- Every homogeneous polynomial of degree `d` admits a one-cut decomposition at any cut
`k ≤ d`. -/
private lemma exists_hasOneCutWidth {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r, HasOneCutWidth k d f r := by
  classical
  let e := f.support.equivFin
  have hsplit : ∀ m ∈ f.support,
      ∃ m₁ m₂ : σ →₀ ℕ, m₁ + m₂ = m ∧ m₁.degree = k ∧ m₂.degree = d - k := by
    intro m hm
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hm).symm
    obtain ⟨m₁, hm₁le, hd1⟩ := Finsupp.exists_le_degree_eq m k (hdeg.symm ▸ hk)
    obtain ⟨m₂, hm12⟩ := le_iff_exists_add.mp hm₁le
    have hd2 : m₂.degree = d - k := by
      have := congrArg Finsupp.degree hm12
      rw [map_add, hd1, hdeg] at this
      omega
    exact ⟨m₁, m₂, hm12.symm, hd1, hd2⟩
  let p : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).val (e.symm i).property).choose (f.coeff (e.symm i).val)
  let q : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose 1
  refine ⟨f.support.card, p, q, ?_, ?_, ?_⟩
  · intro i
    exact isHomogeneous_monomial (f.coeff (e.symm i).val)
      (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.2.1
  · intro i
    exact isHomogeneous_monomial (1 : F)
      (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.2.2
  · calc
      f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
      _ = ∑ m : f.support, monomial m.val (f.coeff m.val) := (Finset.sum_attach _ _).symm
      _ = ∑ i : Fin f.support.card, monomial (e.symm i).val (f.coeff (e.symm i).val) :=
        (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin f.support.card, p i * q i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [p, q, monomial_mul_monomial, mul_one]
        rw [(hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.1]

/-- Every homogeneous polynomial of degree `d` admits a two-cut representation at cuts
`k ≤ l ≤ d`. -/
private lemma exists_hasTwoCutWidth {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    ∃ r, HasTwoCutWidth k l d f r := by
  classical
  obtain ⟨r, p, q', hp, hq', rfl⟩ := exists_hasOneCutWidth hf (hkl.trans hld)
  have hex : ∀ i : Fin r, ∃ s, HasOneCutWidth (l - k) (d - k) (q' i) s := fun i ↦
    exists_hasOneCutWidth (hq' i) (by omega)
  let s : Fin r → ℕ := fun i ↦ (hex i).choose
  let a : ∀ i : Fin r, Fin (s i) → MvPolynomial σ F := fun i ↦ (hex i).choose_spec.choose
  let b : ∀ i : Fin r, Fin (s i) → MvPolynomial σ F :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose
  have ha : ∀ i j, (a i j).IsHomogeneous (l - k) :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.1
  have hb : ∀ i j, (b i j).IsHomogeneous (d - l) := fun i j ↦ by
    have hdeg : d - k - (l - k) = d - l := by omega
    rw [← hdeg]
    exact (hex i).choose_spec.choose_spec.choose_spec.2.1 j
  have hq'_eq : ∀ i, q' i = ∑ j : Fin (s i), a i j * b i j :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.2.2
  let R := ∑ i : Fin r, s i
  let e : (Σ i : Fin r, Fin (s i)) ≃ Fin R := Fintype.equivFinOfCardEq (by simp [R])
  let P : Fin R → MvPolynomial σ F := fun t ↦ p (e.symm t).1
  let M : Fin R → Fin R → MvPolynomial σ F := fun t₁ t₂ ↦
    if t₁ = t₂ then a (e.symm t₁).1 (e.symm t₁).2 else 0
  let Q : Fin R → MvPolynomial σ F := fun t ↦ b (e.symm t).1 (e.symm t).2
  refine ⟨R, P, M, Q, ?_, ?_, ?_, ?_⟩
  · intro t; exact hp _
  · intro t₁ t₂
    simp only [M]
    split_ifs
    · exact ha _ _
    · exact isHomogeneous_zero _ _ _
  · intro t; exact hb _ _
  · calc
      ∑ i : Fin r, p i * q' i
        = ∑ i : Fin r, ∑ j : Fin (s i), p i * a i j * b i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hq'_eq i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ x : (Σ i : Fin r, Fin (s i)), p x.1 * a x.1 x.2 * b x.1 x.2 :=
          (Fintype.sum_sigma (fun x : (Σ i : Fin r, Fin (s i)) ↦
            p x.1 * a x.1 x.2 * b x.1 x.2)).symm
      _ = ∑ t : Fin R, P t * M t t * Q t := by
          refine (Fintype.sum_equiv e.symm _ _ fun t ↦ ?_).symm
          simp [P, M, Q]
      _ = ∑ t₁ : Fin R, ∑ t₂ : Fin R, P t₁ * M t₁ t₂ * Q t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.sum_eq_single t₁]
          · intro t₂ _ hne
            simp [M, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ t₁) h

/-- Monotonicity of `HasOneCutWidth` in the width parameter `r`. -/
theorem HasOneCutWidth.mono {k d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r₁) (hle : r₁ ≤ r₂) :
    HasOneCutWidth k d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨Fin.append p (fun _ ↦ 0), Fin.append q (fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp a
    · simpa using isHomogeneous_zero σ F k
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq a
    · simpa using isHomogeneous_zero σ F (d - k)
  · rw [Fin.sum_univ_add]
    simp

/-- Monotonicity of `HasTwoCutWidth` in the width parameter `r`. -/
theorem HasTwoCutWidth.mono {k l d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r₁) (hle : r₁ ≤ r₂) :
    HasTwoCutWidth k l d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, m, q, hp, hm, hq, rfl⟩ := h
  let p' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append p (fun _ ↦ 0)
  let q' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append q (fun _ ↦ 0)
  let m' : Fin (r₁ + c) → Fin (r₁ + c) → MvPolynomial σ F := fun i j ↦
    Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ m a b) (fun _ ↦ 0) j) (fun _ ↦ 0) i
  refine ⟨p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [p'] using hp a
    · simpa [p'] using isHomogeneous_zero σ F k
  · intro i j
    refine Fin.addCases (fun a ↦ ?_) (fun _ ↦ ?_) i
    · refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
      · simpa [m'] using hm a b
      · simpa [m'] using isHomogeneous_zero σ F (l - k)
    · simpa [m'] using isHomogeneous_zero σ F (l - k)
  · intro j
    refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
    · simpa [q'] using hq b
    · simpa [q'] using isHomogeneous_zero σ F (d - l)
  · rw [Fin.sum_univ_add]
    have hzero : ∑ i : Fin c, ∑ j : Fin (r₁ + c),
        p' (Fin.natAdd r₁ i) * m' (Fin.natAdd r₁ i) j * q' j = 0 := by
      simp [p', m']
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp [p', m', q']

/-- `HasOneCutWidth k d f r` implies `oneCutComplexity k d f ≤ r`. -/
theorem oneCutComplexity_le {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : oneCutComplexity k d f ≤ r :=
  Nat.sInf_le h

/-- A homogeneous polynomial attains its `oneCutComplexity`. -/
theorem hasOneCutWidth_oneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    HasOneCutWidth k d f (oneCutComplexity k d f) := by
  have hne : {r : ℕ | HasOneCutWidth k d f r}.Nonempty := exists_hasOneCutWidth hf hk
  exact Nat.sInf_mem hne

/-- Characterization of `oneCutComplexity k d f ≤ r` for homogeneous `f`. -/
theorem oneCutComplexity_le_iff {k d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d f ≤ r ↔ HasOneCutWidth k d f r :=
  ⟨fun h ↦ (hasOneCutWidth_oneCutComplexity hf hk).mono h, oneCutComplexity_le⟩

/-- `HasTwoCutWidth k l d f r` implies `twoCutComplexity k l d f ≤ r`. -/
theorem twoCutComplexity_le {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : twoCutComplexity k l d f ≤ r :=
  Nat.sInf_le h

/-- A homogeneous polynomial attains its `twoCutComplexity`. -/
theorem hasTwoCutWidth_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    HasTwoCutWidth k l d f (twoCutComplexity k l d f) := by
  have hne : {r : ℕ | HasTwoCutWidth k l d f r}.Nonempty := exists_hasTwoCutWidth hf hkl hld
  exact Nat.sInf_mem hne

/-- Characterization of `twoCutComplexity k l d f ≤ r` for homogeneous `f`. -/
theorem twoCutComplexity_le_iff {k l d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f ≤ r ↔ HasTwoCutWidth k l d f r :=
  ⟨fun h ↦ (hasTwoCutWidth_twoCutComplexity hf hkl hld).mono h, twoCutComplexity_le⟩

/-- The zero polynomial has one-cut complexity `0`. -/
@[simp]
theorem oneCutComplexity_zero (k d : ℕ) :
    oneCutComplexity k d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| oneCutComplexity_le
    ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The zero polynomial has two-cut complexity `0`. -/
@[simp]
theorem twoCutComplexity_zero (k l d : ℕ) :
    twoCutComplexity k l d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| twoCutComplexity_le
    ⟨Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- Subadditivity of `HasOneCutWidth`. -/
theorem HasOneCutWidth.add {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ F}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f + g) (r₁ + r₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, rfl⟩ := hg
  refine ⟨Fin.append p₁ p₂, Fin.append q₁ q₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp₁ a
    · simpa using hp₂ b
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq₁ a
    · simpa using hq₂ b
  · rw [Fin.sum_univ_add]
    simp

/-- Subadditivity of `oneCutComplexity`. -/
theorem oneCutComplexity_add_le {k d : ℕ} {f g : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d (f + g) ≤ oneCutComplexity k d f + oneCutComplexity k d g :=
  oneCutComplexity_le <|
    (hasOneCutWidth_oneCutComplexity hf hk).add (hasOneCutWidth_oneCutComplexity hg hk)

/-- Symmetry of one-cut width: `HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r` when
`k ≤ d`. -/
theorem hasOneCutWidth_symm {k d r : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r := by
  constructor <;> rintro ⟨p, q, hp, hq, rfl⟩
  · refine ⟨q, p, hq, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk]
    exact hp i
  · refine ⟨q, p, fun i ↦ ?_, hp, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk] at hq
    exact hq i

/-- Symmetry of one-cut complexity: `C_k(f) = C_{d - k}(f)` when `k ≤ d`. -/
theorem oneCutComplexity_symm {k d : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    oneCutComplexity k d f = oneCutComplexity (d - k) d f := by
  simp only [oneCutComplexity]
  congr 1
  ext r
  exact hasOneCutWidth_symm hk

/-- For any finite variable set `σ`, every degree-`d` form (`1 ≤ d`) has slice rank at most
`Fintype.card σ`. -/
private lemma hasOneCutWidth_one_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    HasOneCutWidth 1 d f (Fintype.card σ) := by
  classical
  by_cases hne : IsEmpty σ
  · have hf0 : f = 0 := by
      have h0 : f.IsHomogeneous 0 := isHomogeneous_of_isEmpty σ F f
      by_contra hfn
      have := hf.inj_right h0 hfn
      omega
    subst hf0
    have hcard : Fintype.card σ = 0 := Fintype.card_eq_zero
    rw [hcard]
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  · rw [not_isEmpty_iff] at hne
    have hpick : ∀ m ∈ f.support, ∃ i : σ, 1 ≤ m i := by
      intro m hm
      have hdeg : m.degree = d := by
        rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hm).symm
      have hne_m : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
        omega
      obtain ⟨i, hi⟩ := hne_m
      exact ⟨i, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)⟩
    let pick : (σ →₀ ℕ) → σ := fun m ↦
      if hm : m ∈ f.support then (hpick m hm).choose else Classical.arbitrary σ
    let e := Fintype.equivFin σ
    let p : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦ X (e.symm idx)
    let q : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦
      ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx),
        monomial (m - Finsupp.single (e.symm idx) 1) (f.coeff m)
    have hsingle_le : ∀ {idx : Fin (Fintype.card σ)} {m : σ →₀ ℕ},
        m ∈ f.support.filter (fun m ↦ pick m = e.symm idx) →
          Finsupp.single (e.symm idx) 1 ≤ m := by
      intro idx m hm
      obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
      refine Finsupp.single_le_iff.mpr ?_
      rw [← hpm]
      simp only [pick, hmf, ↓reduceDIte]
      exact (hpick m hmf).choose_spec
    refine ⟨p, q, ?_, ?_, ?_⟩
    · intro idx; exact isHomogeneous_X F (e.symm idx)
    · intro idx
      refine IsHomogeneous.sum _ _ (d - 1) fun m hm ↦ ?_
      obtain ⟨hmf, _⟩ := Finset.mem_filter.mp hm
      have hadd := tsub_add_cancel_of_le (hsingle_le hm)
      have hdeg : (m - Finsupp.single (e.symm idx) 1).degree = d - 1 := by
        have htot : ((m - Finsupp.single (e.symm idx) 1) + Finsupp.single (e.symm idx) 1).degree =
            (m - Finsupp.single (e.symm idx) 1).degree + (Finsupp.single (e.symm idx) 1).degree :=
          map_add Finsupp.degree _ _
        have hdeg_m : m.degree = d := by
          rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hmf).symm
        rw [hadd, hdeg_m, Finsupp.degree_single] at htot
        omega
      exact isHomogeneous_monomial (f.coeff m) hdeg
    · calc
        f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
        _ = ∑ i : σ, ∑ m ∈ f.support.filter (fun m ↦ pick m = i), monomial m (f.coeff m) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ ↦ Finset.mem_univ _)]
        _ = ∑ idx : Fin (Fintype.card σ),
              ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx), monomial m (f.coeff m) :=
            (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
        _ = ∑ idx : Fin (Fintype.card σ), p idx * q idx := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp only [p, q, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hsingle_le hm)]

/-- Slice rank of any degree-`d` form (`1 ≤ d`) in finitely many variables is at most
`Fintype.card σ`. -/
theorem oneCutComplexity_one_le_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    oneCutComplexity 1 d f ≤ Fintype.card σ :=
  oneCutComplexity_le (hasOneCutWidth_one_card hf hd)

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {r R : ℕ} (h : r ≤ R)
    (g : Fin r → M) :
    ∑ i : Fin R, (if hi : i.val < r then g ⟨i.val, hi⟩ else 0) = ∑ i : Fin r, g i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin r,
      (if hi : (Fin.castAdd c i).val < r then g ⟨(Fin.castAdd c i).val, hi⟩ else 0) =
      ∑ i : Fin r, g i := Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : ∑ j : Fin c,
      (if hj : (Fin.natAdd r j).val < r then g ⟨(Fin.natAdd r j).val, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1, h2, add_zero]

/-- Any rectangular three-block factorization of left width `rL` and right width `rR` yields a
square two-cut representation of width `max rL rR`. -/
theorem hasTwoCutWidth_of_rect {k l d rL rR : ℕ}
    (p : Fin rL → MvPolynomial σ F)
    (m : Fin rL → Fin rR → MvPolynomial σ F)
    (q : Fin rR → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous k)
    (hm : ∀ i j, (m i j).IsHomogeneous (l - k))
    (hq : ∀ j, (q j).IsHomogeneous (d - l)) :
    HasTwoCutWidth k l d (∑ i, ∑ j, p i * m i j * q j) (max rL rR) := by
  rw [hasTwoCutWidth_iff]
  set R := max rL rR
  let p' : Fin R → MvPolynomial σ F := fun i ↦ if hi : i.val < rL then p ⟨i.val, hi⟩ else 0
  let q' : Fin R → MvPolynomial σ F := fun j ↦ if hj : j.val < rR then q ⟨j.val, hj⟩ else 0
  let m' : Fin R → Fin R → MvPolynomial σ F := fun i j ↦
    if hi : i.val < rL then if hj : j.val < rR then m ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  refine ⟨p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i; simp only [p']; split_ifs; exacts [hp _, isHomogeneous_zero σ F k]
  · intro i j
    simp only [m']
    split_ifs
    · exact hm _ _
    · exact isHomogeneous_zero σ F (l - k)
    · exact isHomogeneous_zero σ F (l - k)
  · intro j; simp only [q']; split_ifs; exacts [hq _, isHomogeneous_zero σ F (d - l)]
  · symm
    have hinner : ∀ i : Fin R,
        ∑ j : Fin R, p' i * m' i j * q' j =
          if hi : i.val < rL then ∑ j : Fin rR, p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ j * q j else 0 := by
      intro i
      by_cases hi : i.val < rL
      · simp only [hi, ↓reduceDIte]
        have hterm : ∀ j : Fin R, p' i * m' i j * q' j =
            if hj : j.val < rR then p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ ⟨j.val, hj⟩ *
              q ⟨j.val, hj⟩ else 0 := by
          intro j
          simp only [p', m', q', hi, ↓reduceDIte]
          split_ifs <;> simp
        simp_rw [hterm]
        exact sum_fin_pad (le_max_right rL rR) (fun j ↦ p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ j * q j)
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [p', hi]
    simp_rw [hinner]
    exact sum_fin_pad (le_max_left rL rR) (fun i ↦ ∑ j : Fin rR, p i * m i j * q j)

/-- Local lower bound: `max(C_k(f), C_ℓ(f)) ≤ C_{k,ℓ}(f)`. -/
theorem max_oneCutComplexity_le_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    max (oneCutComplexity k d f) (oneCutComplexity l d f) ≤ twoCutComplexity k l d f := by
  have hw := hasTwoCutWidth_twoCutComplexity hf hkl hld
  rw [hasTwoCutWidth_iff] at hw
  obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hw
  refine max_le ?_ ?_
  · refine oneCutComplexity_le (hasOneCutWidth_iff.mpr ⟨p, fun i ↦ ∑ j, m i j * q j, hp, ?_, ?_⟩)
    · intro i
      refine IsHomogeneous.sum _ _ (d - k) fun j _ ↦ ?_
      have hdeg : l - k + (d - l) = d - k := by omega
      rw [← hdeg]
      exact (hm i j).mul (hq j)
    · refine hfeq.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine oneCutComplexity_le (hasOneCutWidth_iff.mpr ⟨fun j ↦ ∑ i, p i * m i j, q, ?_, hq, ?_⟩)
    · intro j
      refine IsHomogeneous.sum _ _ l fun i _ ↦ ?_
      have hdeg : k + (l - k) = l := by omega
      rw [← hdeg]
      exact (hp i).mul (hm i j)
    · refine hfeq.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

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

/-- Existence of a one-cut decomposition of width `r` is equivalent to membership in `P · R_{d - k}`
for some subspace `P ≤ R_k` of dimension at most `r`. -/
theorem hasOneCutWidth_iff_exists_subspace [Finite σ] {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
  constructor
  · intro h
    rw [hasOneCutWidth_iff] at h
    rcases h with ⟨p, q, hp, hq, rfl⟩
    let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
      Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
    refine ⟨P, ?_, ?_⟩
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
      exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨q i, hq i⟩, rfl⟩
  · rintro ⟨P, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    let b := Module.finBasis F P
    have hwidth : HasOneCutWidth k d f (Module.finrank F P) := by
      rw [hasOneCutWidth_iff]
      refine Submodule.span_induction (p := fun x _ ↦
        ∃ q : Fin (Module.finrank F P) → MvPolynomial σ F,
          (∀ i, (q i).IsHomogeneous (d - k)) ∧ x = ∑ i,
            (b i : homogeneousSubmodule σ F k).val * q i)
        ?_ ?_ ?_ ?_ hf |>.elim fun q ⟨hq, hxq⟩ ↦
        ⟨fun i ↦ (b i : homogeneousSubmodule σ F k).val, q, fun i ↦ (b i).val.property, hq, hxq⟩
      · rintro x ⟨p, hp, q, rfl⟩
        let c := b.repr ⟨p, hp⟩
        refine ⟨fun i ↦ c i • q.val,
          fun i ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact q.property.C_mul (c i), ?_⟩
        have hp_eq : (⟨p, hp⟩ : P) = ∑ i, c i • b i := (b.sum_repr ⟨p, hp⟩).symm
        have hp_val : p.val = ∑ i, c i • (b i : homogeneousSubmodule σ F k).val := by
          have := congrArg (fun z : P ↦ z.val.val) hp_eq
          simpa [map_sum] using this
        rw [hp_val, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm]
      · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F (d - k), by simp⟩
      · rintro x y _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
        refine ⟨fun i ↦ q₁ i + q₂ i, fun i ↦ (hq₁ i).add (hq₂ i), ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rintro a x _ ⟨q, hq, rfl⟩
        refine ⟨fun i ↦ a • q i,
          fun i ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact (hq i).C_mul a, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm]
    exact hwidth.mono hdim

/-- `C_k(f)` equals the minimum dimension of a subspace `P ≤ R_k` with `f ∈ P · R_{d - k}`. -/
theorem oneCutComplexity_eq_min_finrank_subspace [Finite σ] {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d f =
      sInf {r : ℕ | ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P = r ∧ f ∈ oneCutEndpointSpan k d P} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasOneCutWidth hf hk
      obtain ⟨P, _, hP⟩ := hasOneCutWidth_iff_exists_subspace.mp hr
      exact ⟨Module.finrank F P, P, rfl, hP⟩
    · rintro r ⟨P, rfl, hP⟩
      exact oneCutComplexity_le (hasOneCutWidth_iff_exists_subspace.mpr ⟨P, le_rfl, hP⟩)
  · obtain ⟨P, hdim, hP⟩ :=
      hasOneCutWidth_iff_exists_subspace.mp (hasOneCutWidth_oneCutComplexity hf hk)
    have hmem : Module.finrank F P ∈
        {r : ℕ | ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
          Module.finrank F P = r ∧ f ∈ oneCutEndpointSpan k d P} :=
      ⟨P, rfl, hP⟩
    exact (Nat.sInf_le hmem).trans hdim

/-- Existence of a two-cut representation of width `r` is equivalent to membership in
`P · R_{l - k} · Q` for subspaces `P ≤ R_k` and `Q ≤ R_{d - l}` of dimension at most `r`. -/
theorem hasTwoCutWidth_iff_exists_subspaces [Finite σ] {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasTwoCutWidth k l d f r ↔
      ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) ≤ r ∧
        f ∈ twoCutEndpointSpan k l d P Q := by
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F (d - l))
  constructor
  · intro h
    rw [hasTwoCutWidth_iff] at h
    rcases h with ⟨p, m, q, hp, hm, hq, rfl⟩
    let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
      Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
    let Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l)) :=
      Submodule.span F (Set.range fun j : Fin r ↦ (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
    refine ⟨P, Q, max_le ?_ ?_, ?_⟩
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
      exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨m i j, hm i j⟩,
        ⟨q j, hq j⟩, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · rintro ⟨P, Q, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Finite.of_injective Q.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F Q)
    let bP := Module.finBasis F P
    let bQ := Module.finBasis F Q
    set rP := Module.finrank F P
    set rQ := Module.finrank F Q
    have hrect : ∃ m : Fin rP → Fin rQ → MvPolynomial σ F,
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        f = ∑ i, ∑ j, (bP i : homogeneousSubmodule σ F k).val * m i j *
          (bQ j : homogeneousSubmodule σ F (d - l)).val := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro x ⟨p, hp, m₀, q, hq, rfl⟩
        let cP := bP.repr ⟨p, hp⟩
        let cQ := bQ.repr ⟨q, hq⟩
        refine ⟨fun i j ↦ (cP i * cQ j) • m₀.val,
          fun i j ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact m₀.property.C_mul _, ?_⟩
        have hp_val : p.val = ∑ i, cP i • (bP i : homogeneousSubmodule σ F k).val := by
          have h1 : (⟨p, hp⟩ : P) = ∑ i, cP i • bP i := (bP.sum_repr ⟨p, hp⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F k).subtype.comp P.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        have hq_val : q.val = ∑ j, cQ j • (bQ j : homogeneousSubmodule σ F (d - l)).val := by
          have h1 : (⟨q, hq⟩ : Q) = ∑ j, cQ j • bQ j := (bQ.sum_repr ⟨q, hq⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F (d - l)).subtype.comp Q.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        rw [hp_val, hq_val, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def, map_mul]
        ring
      · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ isHomogeneous_zero σ F (l - k), by simp⟩
      · rintro x y _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        refine ⟨fun i j ↦ m₁ i j + m₂ i j, fun i j ↦ (hm₁ i j).add (hm₂ i j), ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rintro a x _ ⟨m₁, hm₁, rfl⟩
        refine ⟨fun i j ↦ a • m₁ i j,
          fun i j ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact (hm₁ i j).C_mul a, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def]
        ring
    obtain ⟨m, hm, rfl⟩ := hrect
    exact (hasTwoCutWidth_of_rect
      (fun i ↦ (bP i : homogeneousSubmodule σ F k).val) m
      (fun j ↦ (bQ j : homogeneousSubmodule σ F (d - l)).val)
      (fun i ↦ (bP i).val.property) hm (fun j ↦ (bQ j).val.property)).mono hdim

/-- `C_{k,ℓ}(f)` equals the minimum of `max(dim P, dim Q)` over subspaces `P ≤ R_k` and
`Q ≤ R_{d - ℓ}` with `f ∈ P · R_{ℓ - k} · Q`. -/
theorem twoCutComplexity_eq_min_max_finrank_subspace [Finite σ] {k l d : ℕ}
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      sInf {r : ℕ | ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) = r ∧
        f ∈ twoCutEndpointSpan k l d P Q} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasTwoCutWidth hf hkl hld
      obtain ⟨P, Q, _, hPQ⟩ := hasTwoCutWidth_iff_exists_subspaces.mp hr
      exact ⟨max (Module.finrank F P) (Module.finrank F Q), P, Q, rfl, hPQ⟩
    · rintro r ⟨P, Q, rfl, hPQ⟩
      exact twoCutComplexity_le (hasTwoCutWidth_iff_exists_subspaces.mpr ⟨P, Q, le_rfl, hPQ⟩)
  · obtain ⟨P, Q, hdim, hPQ⟩ :=
      hasTwoCutWidth_iff_exists_subspaces.mp (hasTwoCutWidth_twoCutComplexity hf hkl hld)
    have hmem : max (Module.finrank F P) (Module.finrank F Q) ∈
        {r : ℕ | ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
          (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
          max (Module.finrank F P) (Module.finrank F Q) = r ∧
          f ∈ twoCutEndpointSpan k l d P Q} :=
      ⟨P, Q, rfl, hPQ⟩
    exact (Nat.sInf_le hmem).trans hdim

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

private lemma pathPoly_congr {a a' m m' : ℕ} (ha : a = a') (hm : m = m')
    (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    A.pathPoly a m i j =
      A.pathPoly a' m' (Fin.cast (congrArg A.width ha) i)
        (Fin.cast (congrArg A.width (by omega)) j) := by
  subst ha; subst hm; rfl

/-- Path concatenation across an intermediate layer. -/
theorem pathPoly_add (a m n : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + n)))) :
    A.pathPoly a (m + n) i j =
      ∑ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
          A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) j) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, pathPoly_zero]
    symm
    let j' : Fin (A.width (a + m)) :=
      Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j
    have hj : Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j = j' := rfl
    rw [Finset.sum_eq_single j']
    · simp only [hj, ↓reduceIte, mul_one]; rfl
    · intro u _ hu; rw [hj]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    simp only [Nat.add_succ, pathPoly_succ]
    have h1 : ∀ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
            ∑ v : Fin (A.width (a + m + n)),
              A.pathPoly (a + m) n u v *
                A.edge (a + m + n) v
                  (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) =
          ∑ v : Fin (A.width (a + m + n)),
            (A.pathPoly a m i u * A.pathPoly (a + m) n u v) *
              A.edge (a + m + n) v
                (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have heq : a + (m + n) = a + m + n := (Nat.add_assoc a m n).symm
    refine Fintype.sum_equiv (finCongr (congrArg A.width heq)) _ _ fun v ↦ ?_
    change A.pathPoly a (m + n) i v * A.edge (a + (m + n)) v j = _
    rw [ih v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine congrArg₂ (· * ·)
      (congrArg₂ (· * ·) rfl (congrArg (A.pathPoly (a + m) n u) (Fin.ext rfl))) ?_
    have hed : ∀ {p q : ℕ} (hpq : p = q) (x : Fin (A.width p)) (y : Fin (A.width (p + 1))),
        A.edge p x y = A.edge q (Fin.cast (congrArg A.width hpq) x)
          (Fin.cast (congrArg A.width (by omega)) y) := by
      intro p q hpq x y; subst hpq; rfl
    simpa using hed heq v j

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

/-- Minimum internal width of a homogeneous degree-`d` ABP computing `f`. -/
def minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ] (d : ℕ)
    (f : MvPolynomial σ F) : ℕ :=
  sInf {w : ℕ | ∃ A : HomogeneousABP F σ d, A.polynomial = f ∧ A.internalWidth = w}

/-- Any homogeneous degree-`d` ABP computing `f` upper-bounds `minABPWidth d f`. -/
theorem minABPWidth_le {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} (A : HomogeneousABP F σ d) (hA : A.polynomial = f) :
    minABPWidth d f ≤ A.internalWidth :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Every homogeneous ABP `A` of degree `d` satisfies
`C_{k,ℓ}(A.polynomial) ≤ max (A.width k) (A.width ℓ)` for `k ≤ ℓ ≤ d`. -/
theorem twoCutComplexity_le_max_abp_layer_widths {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) (A : HomogeneousABP F σ d) :
    twoCutComplexity k l d A.polynomial ≤ max (A.width k) (A.width l) := by
  have hk_add : k + (l - k) = l := by omega
  have hl_add : l + (d - l) = d := by omega
  let p : Fin (A.width k) → MvPolynomial σ F := fun u ↦
    ∑ i : Fin (A.width 0), A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u)
  let m : Fin (A.width k) → Fin (A.width l) → MvPolynomial σ F := fun u v ↦
    A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v)
  let q : Fin (A.width l) → MvPolynomial σ F := fun v ↦
    ∑ j : Fin (A.width d), A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j)
  have hp : ∀ u, (p u).IsHomogeneous k := fun u ↦
    IsHomogeneous.sum _ _ k fun i _ ↦ A.isHomogeneous_pathPoly 0 k i _
  have hm : ∀ u v, (m u v).IsHomogeneous (l - k) := fun u v ↦
    A.isHomogeneous_pathPoly k (l - k) u _
  have hq : ∀ v, (q v).IsHomogeneous (d - l) := fun v ↦
    IsHomogeneous.sum _ _ (d - l) fun j _ ↦ A.isHomogeneous_pathPoly l (d - l) v _
  have hpoly : A.polynomial = ∑ u, ∑ v, p u * m u v * q v := by
    have hsplit : ∀ (i : Fin (A.width 0)) (j : Fin (A.width d)),
        A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) *
              A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v) *
              A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j) := by
      intro i j
      have h1 : d = k + ((l - k) + (d - l)) := by omega
      have hstep1 := A.pathPoly_add 0 k ((l - k) + (d - l)) i
        (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j)
      have hlhs : A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          A.pathPoly 0 (k + ((l - k) + (d - l))) i
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) := by
        simpa using A.pathPoly_congr rfl h1 i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j)
      rw [hlhs, hstep1]
      have h2 : ∀ u : Fin (A.width (0 + k)),
          A.pathPoly (0 + k) ((l - k) + (d - l)) u
              (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j) =
            ∑ v : Fin (A.width (0 + k + (l - k))),
              A.pathPoly (0 + k) (l - k) u v *
                A.pathPoly (0 + k + (l - k)) (d - l) v
                  (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j) := by
        intro u
        exact A.pathPoly_add (0 + k) (l - k) (d - l) u
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j)
      refine (Fintype.sum_equiv (finCongr (congrArg A.width (Nat.zero_add k))) _ _ fun u ↦ ?_)
      have h2' := h2 u
      have hcast_eq :
          Fin.cast (congrArg A.width (Nat.add_assoc 0 k (l - k + (d - l))).symm)
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) =
          Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j := by
        ext; rfl
      rw [hcast_eq, h2', Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr (congrArg A.width (by omega : 0 + k + (l - k) = l)))
        _ _ fun v ↦ ?_
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact congrArg (A.pathPoly 0 k i) (Fin.ext rfl)
      · simpa using A.pathPoly_congr (Nat.zero_add k) rfl u v
      · simpa using A.pathPoly_congr (by omega : 0 + k + (l - k) = l) rfl v
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j)
    rw [HomogeneousABP.polynomial_eq]
    simp_rw [hsplit]
    calc
      ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
          ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) * m u v *
              A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j)
        = ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
              A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) * m u v *
                A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ u : Fin (A.width k), ∑ v : Fin (A.width l), p u * m u v * q v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [p, q, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
  rw [hpoly]
  exact twoCutComplexity_le (hasTwoCutWidth_of_rect p m q hp hm hq)

/-- Two-cut coherence width lower-bounds minimum homogeneous ABP width when `0 < k ≤ ℓ < d`. -/
theorem twoCutComplexity_le_minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hk0 : 0 < k) (hkl : k ≤ l) (hld : l < d) {f : MvPolynomial σ F}
    (hne : ∃ A : HomogeneousABP F σ d, A.polynomial = f) :
    twoCutComplexity k l d f ≤ minABPWidth d f := by
  refine le_csInf ?_ ?_
  · obtain ⟨A, hA⟩ := hne
    exact ⟨A.internalWidth, A, hA, rfl⟩
  · rintro w ⟨A, rfl, rfl⟩
    exact (twoCutComplexity_le_max_abp_layer_widths hkl hld.le A).trans
      (max_le (A.width_le_internalWidth hk0 (hkl.trans_lt hld))
        (A.width_le_internalWidth (hk0.trans_le hkl) hld))

/-- Existence of a three-factor product decomposition `f = ∑_{i=1}^s p_i m_i q_i` of degree
profile `(k, l - k, d - l)`. -/
def HasThreeFactorWidth {σ F : Type*} [CommSemiring F] (k l d : ℕ) (f : MvPolynomial σ F)
    (s : ℕ) : Prop :=
  ∃ (p m q : Fin s → MvPolynomial σ F),
    (∀ i, (p i).IsHomogeneous k) ∧
    (∀ i, (m i).IsHomogeneous (l - k)) ∧
    (∀ i, (q i).IsHomogeneous (d - l)) ∧
    f = ∑ i, p i * m i * q i

/-- Characterization of `HasThreeFactorWidth`. -/
theorem hasThreeFactorWidth_iff {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} :
    HasThreeFactorWidth k l d f s ↔
      ∃ (p m q : Fin s → MvPolynomial σ F),
        (∀ i, (p i).IsHomogeneous k) ∧
        (∀ i, (m i).IsHomogeneous (l - k)) ∧
        (∀ i, (q i).IsHomogeneous (d - l)) ∧
        f = ∑ i, p i * m i * q i :=
  Iff.rfl

/-- The three-factor product rank for degree profile `(k, l - k, d - l)`. -/
def threeFactorProductRank {σ F : Type*} [CommSemiring F] (k l d : ℕ)
    (f : MvPolynomial σ F) : ℕ :=
  sInf {s : ℕ | HasThreeFactorWidth k l d f s}

/-- `HasThreeFactorWidth k l d f s` implies `threeFactorProductRank k l d f ≤ s`. -/
theorem threeFactorProductRank_le {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} (h : HasThreeFactorWidth k l d f s) :
    threeFactorProductRank k l d f ≤ s :=
  Nat.sInf_le h

/-- Quadratic comparison between two-cut width and three-factor product rank:
`C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2`. -/
theorem twoCutComplexity_le_threeFactorProductRank_le_sq {σ F : Type*} [CommSemiring F]
    {k l d : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f ≤ threeFactorProductRank k l d f ∧
      threeFactorProductRank k l d f ≤ (twoCutComplexity k l d f) ^ 2 := by
  classical
  set r := twoCutComplexity k l d f
  have h : HasTwoCutWidth k l d f r := hasTwoCutWidth_twoCutComplexity hf hkl hld
  rw [hasTwoCutWidth_iff] at h
  obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := h
  let e : Fin r × Fin r ≃ Fin (r ^ 2) := Fintype.equivFinOfCardEq (by simp [pow_two])
  have hsq : HasThreeFactorWidth k l d f (r ^ 2) := by
    refine ⟨fun t ↦ p (e.symm t).1, fun t ↦ m (e.symm t).1 (e.symm t).2,
      fun t ↦ q (e.symm t).2, fun t ↦ hp _, fun t ↦ hm _ _, fun t ↦ hq _, ?_⟩
    rw [hfeq]
    calc
      ∑ i : Fin r, ∑ j : Fin r, p i * m i j * q j
        = ∑ x : Fin r × Fin r, p x.1 * m x.1 x.2 * q x.2 :=
          (Fintype.sum_prod_type (fun x : Fin r × Fin r ↦ p x.1 * m x.1 x.2 * q x.2)).symm
      _ = ∑ t : Fin (r ^ 2), p (e.symm t).1 * m (e.symm t).1 (e.symm t).2 * q (e.symm t).2 :=
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  refine ⟨?_, threeFactorProductRank_le hsq⟩
  refine le_csInf ⟨r ^ 2, hsq⟩ ?_
  rintro s ⟨p', m', q', hp', hm', hq', rfl⟩
  refine twoCutComplexity_le (hasTwoCutWidth_iff.mpr
    ⟨p', fun i j ↦ if i = j then m' i else 0, q', hp', ?_, hq', ?_⟩)
  · intro i j
    dsimp only
    split_ifs
    · exact hm' i
    · exact isHomogeneous_zero σ F (l - k)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h

end ABPAndProductRank

end Cslib.Circuits.Arithmetic
