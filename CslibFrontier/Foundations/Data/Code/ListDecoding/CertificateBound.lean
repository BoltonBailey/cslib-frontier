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
      A.direction ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i) :=
  le_inf (AffineSubspace.direction_le inf_le_left) <|
    (AffineSubspace.direction_le inf_le_right).trans_eq (AffineSubspace.direction_mk' y _)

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
    rw [pow_zero]
    refine Nat.one_le_cast.mpr <| Finset.card_pos.mpr ⟨Fin.elim0, mem_certTuples.mpr <|
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hfA, isEmptyElim⟩, fun g hg ↦
        vsub_eq_zero_iff_eq.mp <| by
          simpa [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hAdim)] using
            AffineSubspace.vsub_mem_direction hg.1 hfA⟩⟩
  | succ r ih =>
    intro A hdist hAdim f hfA hfB
    set eqSet : Finset ι := Finset.univ.filter fun i ↦ f i = y i
    have hfy : (eqSet.card : ℝ) + (hammingDist f y : ℝ) = Fintype.card ι := by
      exact_mod_cast card_filter_eq_add_hammingDist f y
    obtain ⟨G, hG_ge, hG⟩ : ∃ G : Finset ι, ε * (Fintype.card ι : ℝ) ≤ (G.card : ℝ) ∧
        ∀ i ∈ G, f i = y i ∧ Module.finrank F (restrictedAtCoord A y i).direction ≤ r := by
      by_cases hdim0 : Module.finrank F A.direction = 0
      · refine ⟨eqSet, ?_, fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2,
          (Submodule.finrank_mono ((direction_restrictedAtCoord_le A y i).trans inf_le_left)).trans
            (by omega)⟩⟩
        linarith [mul_nonneg (sub_nonneg.mpr hδ1) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
      · obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.direction)
          fun h ↦ hdim0 (by rw [h, finrank_bot])
        set supp : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
        have hle : (eqSet.card : ℝ) + (hammingNorm v : ℝ) ≤
            Fintype.card ι + ((eqSet ∩ supp).card : ℝ) := by
          exact_mod_cast (Finset.card_union_add_card_inter eqSet supp).symm.trans_le
            (Nat.add_le_add_right (Finset.card_le_univ _) _)
        refine ⟨eqSet ∩ supp, by linarith [hdist v hv_dir hv0], fun i hi ↦
          ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2,
            Nat.lt_succ_iff.mp <| (Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne
              ((direction_restrictedAtCoord_le A y i).trans inf_le_left) fun hEq ↦
                (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
                  (direction_restrictedAtCoord_le A y i (hEq ▸ hv_dir)).2).trans_le hAdim⟩⟩
    calc (ε * (Fintype.card ι : ℝ)) ^ (r + 1)
        ≤ (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r :=
          (pow_succ' _ r).trans_le (by gcongr)
      _ ≤ ∑ i ∈ G, ((certTuples (restrictedAtCoord A y i) y f r).card : ℝ) :=
          (nsmul_eq_mul ..).symm.trans_le <| Finset.card_nsmul_le_sum _ _ _ fun i hi ↦
            ih (restrictedAtCoord A y i)
              (fun v hv ↦ hdist v (direction_restrictedAtCoord_le A y i hv).1) (hG i hi).2 f
              (mem_restrictedAtCoord.mpr ⟨hfA, (hG i hi).1⟩) hfB
      _ ≤ ∑ i ∈ G, (({t ∈ certTuples A y f (r + 1) | t 0 = i}).card : ℝ) := by
          exact_mod_cast Finset.sum_le_sum fun i _ ↦ Finset.card_le_card_of_injOn
            (Fin.cons (α := fun _ ↦ ι) i)
            (fun _ hs ↦ Finset.mem_filter.mpr ⟨cons_mem_certTuples.mpr hs, Fin.cons_zero _ _⟩)
            (fun _ _ _ _ h ↦ Fin.cons_right_injective (α := fun _ ↦ ι) i h)
      _ ≤ ((certTuples A y f (r + 1)).card : ℝ) := by
          exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter ..).trans_le
            (Finset.card_filter_le _ _)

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
  have hcount : (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r ≤ (Fintype.card ι : ℝ) ^ r :=
    calc (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r
        ≤ ∑ f ∈ S, ((certTuples A y f r).card : ℝ) :=
          (nsmul_eq_mul ..).symm.trans_le <| Finset.card_nsmul_le_sum _ _ _ fun f hf ↦
            pow_le_card_certTuples hε0 hδ1 y r A hdist hAdim f (hS hf).1 (hS hf).2
      _ ≤ (Fintype.card ι : ℝ) ^ r := by
          exact_mod_cast
            (Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_certTuples hne).symm.trans_le
              ((Finset.card_le_univ _).trans_eq (by simp))
  rw [one_div_pow, le_div_iff₀ (pow_pos hε0 r)]
  exact le_of_mul_le_mul_right (by rwa [one_mul, mul_assoc, ← mul_pow])
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) r)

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
  refine (Set.encard_le_encard fun _ hc ↦ ?_).trans
    (encard_affineSubspace_inter_le_of_finrank_le hε0 hδ1 (fun v hv ↦ hdist v (hAdir hv)) hAdim y)
  exact ⟨hLsub hc, hc.2.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))⟩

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
  obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.direction)
    fun h ↦ Nat.zero_ne_one ((finrank_bot F (ι → β)).symm.trans (h ▸ hAdim))
  have : Module.Finite F A.direction := Module.finite_of_finrank_pos (by omega)
  have hspan_v : F ∙ (⟨v, hv_dir⟩ : A.direction) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by rw [finrank_span_singleton (by simpa using hv0), hAdim]
  let supp : Finset ι := Finset.univ.filter fun i : ι ↦ v i ≠ 0
  have hsupp_pos : (0 : ℝ) < supp.card := by exact_mod_cast hammingNorm_pos_iff.mpr hv0
  have hsupp_ge : δ * Fintype.card ι ≤ supp.card := hdist v hv_dir hv0
  refine Set.encard_le_coe_iff_forall_finset.mpr fun S hSsub ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hsum_gt : (S.card : ℝ) * supp.card <
      ((t : ℝ) + 1) * ∑ f ∈ S, ((supp.filter fun i ↦ f i = y i).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hSne fun f hf ↦ ?_
    have hsplit : ((supp.filter fun i ↦ f i = y i).card : ℝ) +
        ((supp.filter fun i ↦ f i ≠ y i).card : ℝ) = supp.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := supp) (fun i ↦ f i = y i)
    have hdis : ((supp.filter fun i ↦ f i ≠ y i).card : ℝ) ≤ hammingDist f y := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ supp))
    have hmul : ((t : ℝ) + 1) * hammingDist f y < t * supp.card :=
      (lt_div_iff₀' (by positivity)).mp <| ((hSsub hf).2.trans_le <|
        (mul_assoc _ δ _).trans_le (mul_le_mul_of_nonneg_left hsupp_ge (by positivity))).trans_eq
        (div_mul_eq_mul_div ..)
    linarith [mul_le_mul_of_nonneg_left hdis (by positivity : (0 : ℝ) ≤ t + 1),
      congrArg (((t : ℝ) + 1) * ·) hsplit]
  have hsum_le : ∑ f ∈ S, ((supp.filter fun i ↦ f i = y i).card : ℝ) ≤ supp.card := by
    refine mod_cast (Finset.card_biUnion fun f hf g hg hfg ↦ ?_).symm.trans_le <|
      Finset.card_le_card <| Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan_v.symm ▸ Submodule.mem_top :
        (⟨f -ᵥ g, AffineSubspace.vsub_mem_direction (hSsub hf).1 (hSsub hg).1⟩ : A.direction) ∈ _)
    have hcv : c • v = f - g := by simpa [vsub_eq_sub] using congrArg Subtype.val hc
    refine Finset.disjoint_left.mpr fun i hif hig ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hif).1).2 <| (show c = 0 ∨ v i = 0 by
        simpa [(Finset.mem_filter.mp hif).2, (Finset.mem_filter.mp hig).2] using
          congr_fun hcv i).resolve_left fun h0 ↦
        hfg <| sub_eq_zero.mp <| by simpa [h0] using hcv.symm
  exact Nat.lt_succ_iff.mp <| by
    exact_mod_cast lt_of_mul_lt_mul_right
      (hsum_gt.trans_le (mul_le_mul_of_nonneg_left hsum_le (by positivity))) hsupp_pos.le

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
  obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.direction)
    fun h ↦ Nat.zero_ne_one ((finrank_bot F (ι → β)).symm.trans (h ▸ hAdim))
  obtain ⟨i, _⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  intro y
  refine (Set.encard_le_encard fun _ hc ↦ ?_).trans
    (encard_affine_line_inter_lt_le t hdist hAdim y)
  exact ⟨hc.1, hc.2.trans_lt (mul_lt_mul_of_pos_right hρ hn_pos)⟩

end AffineLineBound

end Cslib.Code
