/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity.Finset

/-!
# List-size bounds for a linear code inside a low-dimensional affine subspace

Linear-algebraic list decoders for folded Reed–Solomon and multiplicity codes first show that all
codewords near a received word lie in an affine subspace of small dimension, and then bound how
many points of such a subspace a Hamming ball can contain. This module proves the second step for
an arbitrary affine subspace `A` of `ι → β` over a field `F` (finite or not) whose nonzero
direction vectors have Hamming weight at least `δ * |ι|`, and a received word `y`.

* **Dimension at most `r`, closed radius `δ - ε`** (the combinatorial list-decoding `ℓ = 1` case
  of [Tamo2024, Lemma 3.1]). At most `⌊(1 / ε) ^ r⌋₊` points of `A` lie within distance
  `(δ - ε) * |ι|` of `y`. The proof is Tamo's certificate count: call a tuple of `r` coordinates a
  *certificate* of `f ∈ A` when `f` is the only point of `A` that agrees with `y` at all of them.
  Distinct points have disjoint sets of certificates, and each `f` in the ball has at least
  `(ε * |ι|) ^ r` of them: `f` agrees with `y` on at least `(1 - δ + ε) * |ι|` coordinates, and
  while the points of `A` agreeing with `y` on the coordinates chosen so far still form a subspace
  of positive dimension, at most `(1 - δ) * |ι|` coordinates fail to drop its dimension. There are
  `|ι| ^ r` tuples in all.
* **Dimension one, open radius `(t / (t + 1)) * δ`** [Srivastava2025, Lemma 4.1]. At most `t`
  points of an affine line `A` lie at distance less than `(t / (t + 1)) * δ * |ι|` from `y`. Two
  points of a line differ at every coordinate in the support of its direction (which has size at
  least `δ * |ι|`), so the agreement sets with `y` inside that support are pairwise disjoint, while
  each point in the open ball agrees with `y` on strictly more than `1 / (t + 1)` of that support.
  The radius is open because the bound fails at the boundary: in the repetition code of length
  `t + 1` all `t + 1` scalar multiples of the all-ones word are at distance exactly `t` from a
  word with distinct entries.

The list-recovery case `ℓ > 1` of [Tamo2024, Lemma 3.1], its randomized pruning algorithm, and the
higher-dimensional bound `t * (t + 1) ^ (d - 1)` of [Srivastava2025, Lemma 4.3] are not formalized
here. Neither is the containment of the list in a low-dimensional affine subspace, which is a
property of the particular code family and enters
`isListDecodable_of_forall_affineSubspace_finrank_le` as a hypothesis.

## Main results

* `Cslib.Code.encard_affineSubspace_inter_le_of_finrank_le`: the `⌊(1 / ε) ^ r⌋₊` bound on the
  points of an affine subspace of dimension at most `r` in a closed ball of relative radius
  `δ - ε`.
* `Cslib.Code.isListDecodable_of_forall_affineSubspace_finrank_le`: a linear code whose lists at
  relative radius `ρ ≤ δ - ε` each lie in a translate of a subspace of dimension at most `r` is
  `(ρ, ⌊(1 / ε) ^ r⌋₊)`-list-decodable.
* `Cslib.Code.encard_affine_line_inter_lt_le`: at most `t` points of an affine line in an open
  ball of relative radius `(t / (t + 1)) * δ`.
* `Cslib.Code.isListDecodable_affine_line`: an affine line is `(ρ, t)`-list-decodable for every
  `ρ < (t / (t + 1)) * δ`.
-/

public section

namespace Cslib.Code

/-! ### Certificates in an affine subspace -/

section Certificates

variable {F ι β : Type*} [Field F] [AddCommGroup β] [Module F β]

/-- The single-coordinate restriction `A_i = {f ∈ A | f i = y i}`. -/
private def restrictedAtCoord (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    AffineSubspace F (ι → β) :=
  A ⊓ AffineSubspace.mk' y (LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i))

private theorem mem_restrictedAtCoord {A : AffineSubspace F (ι → β)} {y : ι → β} {i : ι}
    {f : ι → β} :
    f ∈ restrictedAtCoord A y i ↔ f ∈ A ∧ f i = y i := by
  simp only [restrictedAtCoord, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk', vsub_eq_sub,
    LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, sub_eq_zero]

private theorem direction_restrictedAtCoord_le (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    (restrictedAtCoord A y i).direction ≤
      A.direction ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i) := by
  rcases Set.eq_empty_or_nonempty (restrictedAtCoord A y i : Set (ι → β)) with hempty | ⟨f₀, hf₀⟩
  · have hbot : restrictedAtCoord A y i = ⊥ := by
      ext f
      simp [← SetLike.mem_coe, hempty]
    rw [hbot, AffineSubspace.direction_bot]
    exact bot_le
  · intro v hv
    have ⟨hf₀A, hf₀i⟩ := mem_restrictedAtCoord.mp hf₀
    have ⟨hvA, hvi⟩ := mem_restrictedAtCoord.mp (AffineSubspace.vadd_mem_of_mem_direction hv hf₀)
    refine ⟨by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hvA hf₀A, ?_⟩
    change v i = 0
    simp only [vadd_eq_add, Pi.add_apply] at hvi
    exact add_eq_right.mp (hf₀i ▸ hvi)

variable [Fintype ι]

/-- The certificates of `f`: the tuples `s` of `r` coordinates such that `f` is the only point of
`A` agreeing with `y` at every coordinate of `s`. -/
private noncomputable def certTuples (A : AffineSubspace F (ι → β)) (y f : ι → β) (r : ℕ) :
    Finset (Fin r → ι) :=
  open Classical in
  Finset.univ.filter fun s ↦ {g : ι → β | g ∈ A ∧ ∀ j, g (s j) = y (s j)} = {f}

private theorem mem_certTuples {A : AffineSubspace F (ι → β)} {y f : ι → β} {r : ℕ}
    {s : Fin r → ι} :
    s ∈ certTuples A y f r ↔ {g : ι → β | g ∈ A ∧ ∀ j, g (s j) = y (s j)} = {f} := by
  simp [certTuples]

private theorem disjoint_certTuples {A : AffineSubspace F (ι → β)} {y f₁ f₂ : ι → β} {r : ℕ}
    (hne : f₁ ≠ f₂) : Disjoint (certTuples A y f₁ r) (certTuples A y f₂ r) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| Set.singleton_eq_singleton_iff.mp <|
    (mem_certTuples.mp h₁).symm.trans (mem_certTuples.mp h₂)

/-- Prepending a coordinate `i` to a certificate in the restriction of `A` to `f i = y i` gives a
certificate in `A`. -/
private theorem cons_mem_certTuples {A : AffineSubspace F (ι → β)} {y f : ι → β} {r : ℕ} {i : ι}
    {s : Fin r → ι} :
    (Fin.cons i s : Fin (r + 1) → ι) ∈ certTuples A y f (r + 1) ↔
      s ∈ certTuples (restrictedAtCoord A y i) y f r := by
  simp only [mem_certTuples, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    mem_restrictedAtCoord, and_assoc]

/-- A point of `A` within distance `(δ - ε) * |ι|` of `y` has at least `(ε * |ι|) ^ r`
certificates of length `r` when `A` has dimension at most `r`. -/
private theorem pow_le_card_certTuples [Nonempty ι] [DecidableEq β] [Module.Finite F β]
    {δ ε : ℝ} (hε0 : 0 < ε) (hδ1 : δ ≤ 1) (y : ι → β) :
    ∀ (r : ℕ) (A : AffineSubspace F (ι → β)),
      (∀ v ∈ A.direction, v ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ)) →
      Module.finrank F A.direction ≤ r →
      ∀ f ∈ A, (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ) →
        (ε * (Fintype.card ι : ℝ)) ^ r ≤ ((certTuples A y f r).card : ℝ) := by
  classical
  intro r
  induction r with
  | zero =>
    intro A _ hAdim f hfA _
    have hmem : (Fin.elim0 : Fin 0 → ι) ∈ certTuples A y f 0 := by
      rw [mem_certTuples]
      ext g
      simp only [IsEmpty.forall_iff, and_true, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ hfA⟩
      have hv : g -ᵥ f ∈ A.direction := AffineSubspace.vsub_mem_direction hg hfA
      rwa [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hAdim), Submodule.mem_bot,
        vsub_eq_zero_iff_eq] at hv
    rw [pow_zero]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  | succ r ih =>
    intro A hdist hAdim f hfA hfB
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hfy : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) +
        (hammingDist f y : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast card_filter_eq_add_hammingDist f y
    -- At least `ε * |ι|` agreement coordinates leave a restriction of dimension at most `r`.
    obtain ⟨G, hG_ge, hG⟩ : ∃ G : Finset ι, ε * (Fintype.card ι : ℝ) ≤ (G.card : ℝ) ∧
        ∀ i ∈ G, f i = y i ∧ Module.finrank F (restrictedAtCoord A y i).direction ≤ r := by
      by_cases hdim0 : Module.finrank F A.direction = 0
      · refine ⟨Finset.univ.filter fun i : ι ↦ f i = y i, ?_, fun i hi ↦
          ⟨(Finset.mem_filter.mp hi).2, ?_⟩⟩
        · linarith [mul_nonneg (sub_nonneg.mpr hδ1) hn_pos.le]
        · exact (Submodule.finrank_mono
            ((direction_restrictedAtCoord_le A y i).trans inf_le_left)).trans (by omega)
      · have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦ hdim0 (by rw [hbot, finrank_bot])
        obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
        have hnorm_v : δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ) := hdist v hv_dir hv0
        have hv_part : ((Finset.univ.filter fun i : ι ↦ v i = 0).card : ℝ) +
            (hammingNorm v : ℝ) = (Fintype.card ι : ℝ) := by
          exact_mod_cast card_filter_eq_add_hammingDist v 0
        refine ⟨Finset.univ.filter fun i : ι ↦ f i = y i ∧ v i ≠ 0, ?_, fun i hi ↦
          ⟨(Finset.mem_filter.mp hi).2.1, ?_⟩⟩
        · have hsub : (Finset.univ.filter fun i : ι ↦ f i = y i) ⊆
              (Finset.univ.filter fun i : ι ↦ f i = y i ∧ v i ≠ 0) ∪
                (Finset.univ.filter fun i : ι ↦ v i = 0) := by
            intro i hi
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            tauto
          have hcard_le : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) ≤
              ((Finset.univ.filter fun i : ι ↦ f i = y i ∧ v i ≠ 0).card : ℝ) +
                ((Finset.univ.filter fun i : ι ↦ v i = 0).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          linarith
        · have hdir_lt : (restrictedAtCoord A y i).direction < A.direction := by
            refine lt_of_le_of_ne ((direction_restrictedAtCoord_le A y i).trans inf_le_left)
              fun hEq ↦ ?_
            have hv_ker : v i = 0 := (direction_restrictedAtCoord_le A y i (hEq ▸ hv_dir)).2
            exact (Finset.mem_filter.mp hi).2.2 hv_ker
          have hlt := Submodule.finrank_lt_finrank_of_lt hdir_lt
          omega
    -- Prepend a coordinate of `G` to a certificate in the corresponding restriction.
    let consFun : ι → (Fin r → ι) → Fin (r + 1) → ι := fun i s ↦ Fin.cons (α := fun _ ↦ ι) i s
    let T : Finset (Fin (r + 1) → ι) :=
      G.biUnion fun i ↦ (certTuples (restrictedAtCoord A y i) y f r).image (consFun i)
    have hdisj : (G : Set ι).PairwiseDisjoint fun i ↦
        (certTuples (restrictedAtCoord A y i) y f r).image (consFun i) := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s h₁ h₂
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨s₂, _, hEq⟩ := Finset.mem_image.mp h₂
      have h0 := congr_fun hEq 0
      simp only [consFun, Fin.cons_zero] at h0
      exact hne h0.symm
    have hT_sub : T ⊆ certTuples A y f (r + 1) := by
      intro s hs
      obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hmem
      exact cons_mem_certTuples.mpr hs'
    calc (ε * (Fintype.card ι : ℝ)) ^ (r + 1)
        = (ε * (Fintype.card ι : ℝ)) * (ε * (Fintype.card ι : ℝ)) ^ r := pow_succ' _ r
      _ ≤ (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right hG_ge (by positivity)
      _ = ∑ _i ∈ G, (ε * (Fintype.card ι : ℝ)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ G, ((certTuples (restrictedAtCoord A y i) y f r).card : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ ih (restrictedAtCoord A y i)
            (fun v hv hv0 ↦ hdist v (direction_restrictedAtCoord_le A y i hv).1 hv0) (hG i hi).2 f
            (mem_restrictedAtCoord.mpr ⟨hfA, (hG i hi).1⟩) hfB
      _ = (T.card : ℝ) := by
          rw [Finset.card_biUnion hdisj, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ ι) i)]
      _ ≤ ((certTuples A y f (r + 1)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hT_sub)

end Certificates

/-! ### Affine subspaces of dimension at most `r` -/

section CertificateBounds

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

private theorem finset_card_le_of_affineSubspace_finrank_le [Nonempty ι] [Module.Finite F β]
    {A : AffineSubspace F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ v ∈ A.direction, v ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ))
    (hAdim : Module.finrank F A.direction ≤ r)
    (y : ι → β) {S : Finset (ι → β)}
    (hS : (S : Set (ι → β)) ⊆ {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ)}) :
    (S.card : ℝ) ≤ (1 / ε) ^ r := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Distinct points of `S` have disjoint sets of certificates among the `|ι| ^ r` tuples.
  have hcount : (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r ≤ (Fintype.card ι : ℝ) ^ r :=
    calc (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r
        = ∑ _f ∈ S, (ε * (Fintype.card ι : ℝ)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, ((certTuples A y f r).card : ℝ) :=
          Finset.sum_le_sum fun f hf ↦
            pow_le_card_certTuples hε0 hδ1 y r A hdist hAdim f (hS hf).1 (hS hf).2
      _ = ((S.biUnion fun f ↦ certTuples A y f r).card : ℝ) := by
          rw [Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_certTuples hne, Nat.cast_sum]
      _ ≤ (Fintype.card ι : ℝ) ^ r := by
          have h := Finset.card_le_univ (S.biUnion fun f ↦ certTuples A y f r)
          rw [Fintype.card_fun, Fintype.card_fin] at h
          exact_mod_cast h
  rw [one_div_pow, le_div_iff₀ (pow_pos hε0 r)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hn_pos r)
  rwa [one_mul, mul_assoc, ← mul_pow]

/-- **A low-dimensional affine subspace meets a Hamming ball in few points** (the combinatorial
list-decoding `ℓ = 1` case of [Tamo2024, Lemma 3.1]). If `A` is an affine subspace of `ι → β` of
dimension at most `r` whose nonzero direction vectors have Hamming weight at least `δ * |ι|` with
`δ ≤ 1`, then for every `0 < ε` and received word `y` at most `⌊(1 / ε) ^ r⌋₊` points of `A` lie
within Hamming distance `(δ - ε) * |ι|` of `y`.

The source (arXiv:2312.17097v1, p. 8) takes an `𝔽_q`-linear code `C ⊆ (𝔽_q^s)^n` of relative
minimum distance `δ > 0` and a linear subspace `V ⊆ C` of dimension at most `r` containing the
list of codewords at relative distance at most `δ - ε` from the received word, and bounds the list
size by `(ℓ / ε) ^ r` for list recovery from input lists of size `ℓ`. Here `ℓ = 1` (list
decoding), the field `F` and the alphabet `β` are arbitrary, `A` is any affine subspace whose
direction has minimum weight at least `δ * |ι|` (in particular any affine subspace of a linear code
of relative distance `δ`), and the points of `A` in the ball are counted directly. The hypothesis
`δ ≤ 1` holds for the relative distance of every nonzero subspace and excludes `A.direction = ⊥`
with `δ > 1`, where `hdist` holds vacuously. List recovery (`ℓ > 1`) and the source's randomized
pruning algorithm are not formalized. -/
theorem encard_affineSubspace_inter_le_of_finrank_le [Nonempty ι] [Module.Finite F β]
    {A : AffineSubspace F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ v ∈ A.direction, v ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ))
    (hAdim : Module.finrank F A.direction ≤ r) (y : ι → β) :
    {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ)}.encard ≤ ⌊(1 / ε) ^ r⌋₊ :=
  Set.encard_le_coe_iff_forall_finset.mpr fun _ hS ↦
    Nat.le_floor <| finset_card_le_of_affineSubspace_finrank_le hε0 hδ1 hdist hAdim y hS

/-- **List-decodability from affine containment**: if every nonzero word of the linear code `C`
has Hamming weight at least `δ * |ι|` with `δ ≤ 1`, and for every received word the codewords
within relative distance `ρ ≤ δ - ε` lie in an affine subspace `A` of dimension at most `r` with
`A.direction ≤ C` (in particular any affine subspace `A ⊆ C`), then `C` is
`(ρ, ⌊(1 / ε) ^ r⌋₊)`-list-decodable in the sense of `Cslib.Code.IsListDecodable`. This is the
combinatorial list-decoding (`ℓ = 1`) form in which [Tamo2024, Lemma 3.1] is applied; the
containment hypothesis `haff` is what a code family has to supply. -/
theorem isListDecodable_of_forall_affineSubspace_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε ρ : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1) (hρ : ρ ≤ δ - ε)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (haff : ∀ y : ι → β, ∃ A : AffineSubspace F (ι → β),
      A.direction ≤ C ∧ Module.finrank F A.direction ≤ r ∧
      {c ∈ (C : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆ A) :
    IsListDecodable (C : Set (ι → β)) ρ ⌊(1 / ε) ^ r⌋₊ := by
  intro y
  obtain ⟨A, hAdir, hAdim, hLsub⟩ := haff y
  have hsub : {c ∈ (C : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      {f ∈ (A : Set (ι → β)) | (hammingDist f y : ℝ) ≤ (δ - ε) * Fintype.card ι} :=
    fun _ hc ↦ ⟨hLsub hc, hc.2.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))⟩
  exact (Set.encard_le_encard hsub).trans
    (encard_affineSubspace_inter_le_of_finrank_le hε0 hδ1
      (fun v hv hv0 ↦ hdist v (hAdir hv) hv0) hAdim y)

end CertificateBounds

/-! ### Affine lines -/

section AffineLineBound

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

/-- **An affine line meets an open Hamming ball of relative radius `(t / (t + 1)) * δ` in at most
`t` points** [Srivastava2025, Lemma 4.1]. If `A` is a one-dimensional affine subspace of `ι → β`
whose nonzero direction vectors have Hamming weight at least `δ * |ι|`, then for every `t : ℕ`
and received word `y` at most `t` points of `A` are at Hamming distance less than
`(t / (t + 1)) * δ * |ι|` from `y`.

The source (arXiv:2410.09031v1, p. 6) states this for an `𝔽_q`-linear code over the alphabet
`𝔽_q^m`, a line `H ⊆ C`, and integers `k ≥ 1`, with the list `L(g, η)` of codewords at relative
distance less than `η` (Definition 3.3, p. 5), so its ball is open as well. Here the field `F`
and the alphabet `β` are arbitrary, the weight bound is placed directly on `A.direction` (covering
arbitrary cosets as well as lines in a linear code), and `t = 0` is included (the ball is then
empty). -/
theorem encard_affine_line_inter_lt_le
    {A : AffineSubspace F (ι → β)} {δ : ℝ} (t : ℕ)
    (hdist : ∀ v ∈ A.direction, v ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ))
    (hAdim : Module.finrank F A.direction = 1) (y : ι → β) :
    {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) < (t : ℝ) / ((t : ℝ) + 1) * δ * (Fintype.card ι : ℝ)}.encard ≤ t := by
  classical
  have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hAdim; omega
  obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
  have : Module.Finite F A.direction := Module.finite_of_finrank_pos (by omega)
  have hspan_v : F ∙ (⟨v, hv_dir⟩ : A.direction) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by rw [finrank_span_singleton (by simpa using hv0), hAdim]
  -- Support of a nonzero direction vector `v`; distinct points of `A` differ on every `i ∈ supp`.
  let supp : Finset ι := Finset.univ.filter fun i : ι ↦ v i ≠ 0
  have hsupp_pos : (0 : ℝ) < (supp.card : ℝ) := by
    have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hsupp_ge : δ * (Fintype.card ι : ℝ) ≤ (supp.card : ℝ) := by
    simpa [supp, hammingNorm] using hdist v hv_dir hv0
  have hdisj_agree : ∀ f ∈ A, ∀ g ∈ A, f ≠ g →
      Disjoint (supp.filter fun i ↦ f i = y i) (supp.filter fun i ↦ g i = y i) := by
    intro f hf g hg hfg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨f -ᵥ g, AffineSubspace.vsub_mem_direction hf hg⟩ : A.direction) ∈
        F ∙ (⟨v, hv_dir⟩ : A.direction) by rw [hspan_v]; trivial)
    have hc_eq : c • v = f - g := by simpa [vsub_eq_sub] using congrArg Subtype.val hc
    have hc0 : c ≠ 0 := fun h0 ↦ hfg <| sub_eq_zero.mp <| by simpa [h0] using hc_eq.symm
    refine Finset.disjoint_left.mpr fun i hif hig ↦ ?_
    rw [Finset.mem_filter] at hif hig
    have hvi0 : v i = 0 := (smul_eq_zero.mp <| by
      have hi := congr_fun hc_eq i
      simpa [hif.2, hig.2] using hi).resolve_left hc0
    exact (Finset.mem_filter.mp hif.1).2 hvi0
  refine Set.encard_le_coe_iff_forall_finset.mpr fun S hSsub ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hsum_gt : (S.card : ℝ) * ((supp.card : ℝ) / ((t : ℝ) + 1)) <
      ∑ f ∈ S, ((supp.filter fun i ↦ f i = y i).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum_of_nonempty hSne fun f hf ↦ ?_
    have hsplit : ((supp.filter fun i ↦ f i = y i).card : ℝ) +
        ((supp.filter fun i ↦ f i ≠ y i).card : ℝ) = (supp.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := supp) (fun i ↦ f i = y i)
    have hdis_le : ((supp.filter fun i ↦ f i ≠ y i).card : ℝ) ≤ (hammingDist f y : ℝ) := by
      exact_mod_cast Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
    have hlt_supp : (hammingDist f y : ℝ) < (t : ℝ) / ((t : ℝ) + 1) * (supp.card : ℝ) :=
      (hSsub (Finset.mem_coe.mpr hf)).2.trans_le <| by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsupp_ge (by positivity)
    have hident : (supp.card : ℝ) / ((t : ℝ) + 1) + (t : ℝ) / ((t : ℝ) + 1) * (supp.card : ℝ) =
        (supp.card : ℝ) := by
      field_simp [ht1_pos.ne']
      ring
    linarith
  have hsum_le : ∑ f ∈ S, ((supp.filter fun i ↦ f i = y i).card : ℝ) ≤ (supp.card : ℝ) := by
    have hdisj : (S : Set (ι → β)).PairwiseDisjoint fun f ↦ supp.filter fun i ↦ f i = y i :=
      fun f hf g hg hfg ↦ hdisj_agree f (hSsub hf).1 g (hSsub hg).1 hfg
    exact_mod_cast (Finset.card_biUnion hdisj).symm.trans_le <|
      Finset.card_le_card <| Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hS_lt_real : (S.card : ℝ) < (t : ℝ) + 1 := by
    have h := hsum_gt.trans_le hsum_le
    rw [mul_div_assoc', div_lt_iff₀ ht1_pos, mul_comm (supp.card : ℝ) ((t : ℝ) + 1)] at h
    exact lt_of_mul_lt_mul_right h hsupp_pos.le
  have hS_lt : S.card < t + 1 := by exact_mod_cast hS_lt_real
  omega

/-- A one-dimensional affine subspace `A` whose nonzero direction vectors have Hamming weight at
least `δ * |ι|` is `(ρ, t)`-list-decodable for every `t : ℕ` and `ρ < (t / (t + 1)) * δ`: the
closed-ball `Cslib.Code.IsListDecodable` form of `Cslib.Code.encard_affine_line_inter_lt_le`
[Srivastava2025, Lemma 4.1]. -/
theorem isListDecodable_affine_line
    {A : AffineSubspace F (ι → β)} {δ ρ : ℝ} {t : ℕ}
    (hρ : ρ < (t : ℝ) / ((t : ℝ) + 1) * δ)
    (hdist : ∀ v ∈ A.direction, v ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm v : ℝ))
    (hAdim : Module.finrank F A.direction = 1) :
    IsListDecodable (A : Set (ι → β)) ρ t := by
  have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hAdim; omega
  obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hv0 (funext fun i ↦ isEmptyElim i)
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro y
  have hsub : {c ∈ (A : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      {f ∈ (A : Set (ι → β)) |
        (hammingDist f y : ℝ) < (t : ℝ) / ((t : ℝ) + 1) * δ * (Fintype.card ι : ℝ)} :=
    fun _ ⟨hcA, hcdist⟩ ↦ ⟨hcA, lt_of_le_of_lt hcdist (mul_lt_mul_of_pos_right hρ hn_pos)⟩
  exact (Set.encard_le_encard hsub).trans (encard_affine_line_inter_lt_le t hdist hAdim y)

end AffineLineBound

end Cslib.Code
