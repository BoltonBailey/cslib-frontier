/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.AlmostEntropicCone
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Subspace-Rank Cones, Group-Characterizable Entropy, and the $S_5$ Ingleton Obstruction

This module extends `CslibFrontier/Probability/NonShannon.lean` and
`CslibFrontier/Probability/AlmostEntropicCone.lean` in namespace `Cslib.Probability.PMF` with the
linear-algebraic and finite-group-theoretic entropy cones inside $\Gamma^*_n$ and
$\overline{\Gamma^*_n}$:

1. **Subspace-rank vectors and Ingleton's inequality** ([Ingleton1971], consulted via [Kinser2011],
   `arXiv:0905.1519v3`, §1.2, eq. (1), p. 2, and the finite-field closure part of §2, Lemma 2(a),
   pp. 3–4):
   - `subspaceRankVec`: the rank function $S \mapsto \dim_F(\bigsqcup_{i \in S} W_i)$ of $n$
     subspaces of a vector space over a division ring $F$, proved to be a Shannon polymatroid
     (`subspaceRankVec_isPolymatroid`).
   - `ingleton_ineq_of_subspace_rank` and `ingleton_ineq_subspaceRankVec`: Ingleton's inequality
     for arbitrary arrangements of four subspaces over any division ring $F$.
   - `LinearEntropicRegion n` ($L_n^{\mathrm{lin}}$) and `SubspaceRankCone n` ($L_n$), with
     `ingleton_ineq_subspaceRankCone` and pullback closure (`subspaceRankCone_pullback`).

2. **Chan–Yeung group-characterizable entropy vectors** ([ChanYeung2002], §III, Theorem 3.1,
   p. 1993; also summarized in [MaoHassibi2009], `arXiv:0910.1335v1`, §I-A, pp. 2–3):
   - `groupEntVec G H` ($S \mapsto \log_2 [G : \bigcap_{i \in S} H_i]$) and
     `GroupCharacterizableRegion n` ($\Upsilon_n$).
   - `linearEntropic_subset_groupCharacterizable` ($L_n^{\mathrm{lin}} \subseteq \Upsilon_n$, via
     dual annihilator subgroups in the finite additive group of the dual space),
     `groupCharacterizable_subset_entropic` ($\Upsilon_n \subseteq \Gamma^*_n$, via uniform
     left-coset random variables on $G$), and `subspaceRankCone_subset_almostEntropic`
     ($L_n \subseteq \overline{\Gamma^*_n}$).

3. **$S_5$ subgroup-lattice Ingleton violation** ([MaoHassibi2009], `arXiv:0910.1335v1`, §I-B,
   eq. (3), p. 4, and §IV, p. 8):
   - Explicit four-subgroup witness `s5Subgroups` in `Equiv.Perm (Fin 5)` of orders $8, 8, 20, 6$
     with `ingletonExpr_s5GroupEntVec` ($\square(C, D; A, B) = \log_2(15 / 16) < 0$), yielding
     strict separations `linearEntropic_ssubset_groupCharacterizable`
     ($L_n^{\mathrm{lin}} \subsetneq \Upsilon_n$) and `subspaceRankCone_ssubset_almostEntropic`
     ($L_n \subsetneq \overline{\Gamma^*_n}$) for all $n \ge 4$.

## References

- [Ingleton1971] A. W. Ingleton, *Representation of matroids*, in *Combinatorial Mathematics and
  its Applications*, Academic Press, 1971, pp. 149–167 (not inspected directly; consulted via
  [Kinser2011], §1.2, eq. (1), p. 2).
- [ChanYeung2002] T. H. Chan and R. W. Yeung, *On a relation between information inequalities and
  group theory*, IEEE Trans. Inform. Theory 48(7):1992–1995, 2002 (§III, Theorem 3.1, p. 1993).
- [MaoHassibi2009] W. Mao and B. Hassibi, *Violating the Ingleton inequality with finite groups*,
  `arXiv:0910.1335v1`, 2009.
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Section 1: Subspace-Rank Vectors and Ingleton's Inequality -/

section SubspaceRank

/-- Subspace-rank vector `S ↦ finrank_F(⨆ i ∈ S, W i)` induced by `n` subspaces
`W : Fin n → Submodule F V` of a vector space `V` over a division ring `F`. -/
@[expose] noncomputable def subspaceRankVec {n : ℕ} {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) : Finset (Fin n) → ℝ :=
  fun S => (Module.finrank F ↥(⨆ i ∈ S, W i) : ℝ)

/-- Evaluation of `subspaceRankVec` on a singleton `{a}`. -/
@[simp] theorem subspaceRankVec_singleton {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a : Fin n) :
    subspaceRankVec W {a} = (Module.finrank F ↥(W a) : ℝ) := by
  rw [subspaceRankVec, Finset.iSup_singleton]

/-- Evaluation of `subspaceRankVec` on a pair `{a, b}`. -/
@[simp] theorem subspaceRankVec_pair {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a b : Fin n) :
    subspaceRankVec W {a, b} = (Module.finrank F ↥(W a ⊔ W b) : ℝ) := by
  rw [subspaceRankVec, Finset.iSup_insert, Finset.iSup_singleton]

/-- Evaluation of `subspaceRankVec` on a triple `{a, b, c}`. -/
@[simp] theorem subspaceRankVec_triple {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a b c : Fin n) :
    subspaceRankVec W {a, b, c} = (Module.finrank F ↥(W a ⊔ W b ⊔ W c) : ℝ) := by
  rw [subspaceRankVec, Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton, sup_assoc]

/-- Submodularity bound for any subspace `U ≤ A ⊓ B` of a finite-dimensional vector space:
`finrank F U + finrank F (A ⊔ B) ≤ finrank F A + finrank F B`. -/
theorem finrank_le_of_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {U A B : Submodule F V} (hU : U ≤ A ⊓ B) :
    Module.finrank F ↥U + Module.finrank F ↥(A ⊔ B) ≤
      Module.finrank F ↥A + Module.finrank F ↥B := by
  linarith [Submodule.finrank_mono hU, Submodule.finrank_sup_add_finrank_inf_eq A B]

/-- Every subspace-rank vector over a finite-dimensional vector space is a Shannon polymatroid. -/
theorem subspaceRankVec_isPolymatroid {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    IsPolymatroid (subspaceRankVec W) where
  empty_eq := by simp [subspaceRankVec]
  mono hST := Nat.cast_le.mpr <| Submodule.finrank_mono (iSup₂_le fun _ hi => le_biSup W (hST hi))
  submod S T := by
    unfold subspaceRankVec
    rw [Finset.iSup_union, ← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr <| Nat.add_comm .. ▸ finrank_le_of_le_inf (iSup₂_le fun _ hi =>
      le_inf (le_biSup W (Finset.mem_inter.mp hi).1) (le_biSup W (Finset.mem_inter.mp hi).2))

/-- **Ingleton's inequality for four subspaces over any division ring** ([Ingleton1971]; consulted
via [Kinser2011], `arXiv:0905.1519v3`, §1.2, eq. (1), p. 2):
`dim(V₁) + dim(V₂) + dim(V₃ ⊔ V₄) + dim(V₁ ⊔ V₂ ⊔ V₃) + dim(V₁ ⊔ V₂ ⊔ V₄) ≤`
`dim(V₁ ⊔ V₂) + dim(V₁ ⊔ V₃) + dim(V₁ ⊔ V₄) + dim(V₂ ⊔ V₃) + dim(V₂ ⊔ V₄)`. -/
theorem ingleton_ineq_of_subspace_rank {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (V₁ V₂ V₃ V₄ : Submodule F V) :
    Module.finrank F V₁ + Module.finrank F V₂ + Module.finrank F ↥(V₃ ⊔ V₄) +
      Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) ≤
    Module.finrank F ↥(V₁ ⊔ V₂) + Module.finrank F ↥(V₁ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₄) +
      Module.finrank F ↥(V₂ ⊔ V₃) + Module.finrank F ↥(V₂ ⊔ V₄) := by
  let A : Submodule F V := (V₁ ⊔ V₃) ⊓ (V₂ ⊔ V₃)
  let B : Submodule F V := (V₁ ⊔ V₄) ⊓ (V₂ ⊔ V₄)
  have h34 := Submodule.finrank_mono
    (sup_le ((le_inf le_sup_right le_sup_right : V₃ ≤ A).trans le_sup_left)
      ((le_inf le_sup_right le_sup_right : V₄ ≤ B).trans le_sup_right))
  have hAB := finrank_le_of_le_inf
    (le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left) : V₁ ⊓ V₂ ≤ A)
      (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left) : V₁ ⊓ V₂ ≤ B))
  have hA := (show (V₁ ⊔ V₃) ⊔ (V₂ ⊔ V₃) = V₁ ⊔ V₂ ⊔ V₃ by ac_nf) ▸
    finrank_le_of_le_inf (le_rfl : A ≤ _)
  have hB := (show (V₁ ⊔ V₄) ⊔ (V₂ ⊔ V₄) = V₁ ⊔ V₂ ⊔ V₄ by ac_nf) ▸
    finrank_le_of_le_inf (le_rfl : B ≤ _)
  have h12 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  dsimp only [A, B] at hA hB
  omega

/-- Every `subspaceRankVec W` over a finite-dimensional vector space over a division ring `F`
satisfies Ingleton's inequality `0 ≤ ingletonExpr (subspaceRankVec W) C D A B` on arbitrary subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankVec {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V)
    (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (subspaceRankVec W) C D A B := by
  dsimp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, subspaceRankVec]
  repeat rw [Finset.iSup_union]
  have h := Nat.cast_le (α := ℝ).mpr
    (ingleton_ineq_of_subspace_rank (⨆ i ∈ C, W i) (⨆ i ∈ D, W i) (⨆ i ∈ A, W i) (⨆ i ∈ B, W i))
  push_cast at h
  linarith

end SubspaceRank

/-! ### Section 2: Linear Entropic, Subspace-Rank, and Group-Characterizable Cones -/

section SubspaceAndGroupCones

/-- Finite-field linear entropic region `L_n^{lin}`: entropy vectors
`S ↦ log₂ |F| · finrank_F(⨆ i ∈ S, W i)` realized by subspaces of `Fin m → F` over a finite
field `F`. -/
@[expose] def LinearEntropicRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ)
      (W : Fin n → Submodule F (Fin m → F)),
      h = fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S}

/-- Finite-field subspace-rank generator predicate: `h = subspaceRankVec W` for subspaces
`W : Fin n → Submodule F (Fin m → F)` over some finite field `F`. -/
@[expose] def IsFiniteFieldSubspaceRank {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ)
    (W : Fin n → Submodule F (Fin m → F)), h = subspaceRankVec W

/-- Inductive membership relation for the finite-field subspace-rank cone `L_n`, generated by `0`,
finite-field subspace-rank vectors, nonnegative scalar multiples, and finite sums. -/
inductive IsSubspaceRankCone (n : ℕ) : (Finset (Fin n) → ℝ) → Prop
  | zero : IsSubspaceRankCone n 0
  | of_subspace {h : Finset (Fin n) → ℝ} : IsFiniteFieldSubspaceRank h → IsSubspaceRankCone n h
  | smul {c : ℝ} {h : Finset (Fin n) → ℝ} : 0 ≤ c → IsSubspaceRankCone n h →
      IsSubspaceRankCone n (c • h)
  | add {h₁ h₂ : Finset (Fin n) → ℝ} : IsSubspaceRankCone n h₁ → IsSubspaceRankCone n h₂ →
      IsSubspaceRankCone n (h₁ + h₂)

/-- The finite-field subspace-rank cone `SubspaceRankCone n` (`L_n`), viewed as a subset of
`Finset (Fin n) → ℝ`. -/
@[expose] def SubspaceRankCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | IsSubspaceRankCone n h}

/-- `SubspaceRankCone n` is closed under finite sums. -/
theorem subspaceRankCone_sum_mem {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → Finset (Fin n) → ℝ} (hg : ∀ i ∈ s, g i ∈ SubspaceRankCone n) :
    (fun S => ∑ i ∈ s, g i S) ∈ SubspaceRankCone n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact IsSubspaceRankCone.zero
  | @insert a t ha ih =>
      exact (funext fun _ => Finset.sum_insert ha :
        (fun S => ∑ i ∈ insert a t, g i S) = g a + fun S => ∑ i ∈ t, g i S) ▸
        IsSubspaceRankCone.add (hg a (Finset.mem_insert_self a t))
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Every vector in `LinearEntropicRegion n` lies in `SubspaceRankCone n`. -/
theorem linearEntropic_subset_subspaceRankCone {n : ℕ} :
    LinearEntropicRegion n ⊆ SubspaceRankCone n := by
  rintro h ⟨F, _, _, m, W, rfl⟩
  exact IsSubspaceRankCone.smul
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (Fintype.one_lt_card (α := F)).le))
    (IsSubspaceRankCone.of_subspace ⟨F, inferInstance, inferInstance, m, W, rfl⟩)

/-- Every vector in `SubspaceRankCone n` obeys Ingleton's inequality on all four subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankCone {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ SubspaceRankCone n) (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr h C D A B := by
  induction hh with
  | zero => simp [ingletonExpr, vecCondMutualInfo, vecMutualInfo]
  | of_subspace hsub =>
      obtain ⟨_, _, _, _, W, rfl⟩ := hsub
      exact ingleton_ineq_subspaceRankVec W A B C D
  | @smul c' h' hc _ ih =>
      rw [show ingletonExpr (c' • h') C D A B = c' * ingletonExpr h' C D A B by
        simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, Pi.smul_apply, smul_eq_mul]
        ring]
      exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      linarith [show ingletonExpr (h₁ + h₂) C D A B =
          ingletonExpr h₁ C D A B + ingletonExpr h₂ C D A B by
        simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, Pi.add_apply]
        ring]

/-- The `n`-variable Ingleton cone: all Shannon polymatroids on `Fin n` satisfying Ingleton's
inequality on every four subsets `A, B, C, D : Finset (Fin n)`. -/
@[expose] def IngletonCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | IsPolymatroid h ∧ ∀ A B C D : Finset (Fin n), 0 ≤ ingletonExpr h C D A B}

/-- Every vector in `SubspaceRankCone n` lies in `IngletonCone n`. -/
theorem subspaceRankCone_subset_ingletonCone (n : ℕ) :
    SubspaceRankCone n ⊆ IngletonCone n := by
  intro h hh
  refine ⟨?_, ingleton_ineq_subspaceRankCone hh⟩
  induction hh with
  | zero => exact ⟨rfl, fun _ => le_rfl, fun _ _ => by simp⟩
  | of_subspace hsub =>
      obtain ⟨_, _, _, _, W, rfl⟩ := hsub
      exact subspaceRankVec_isPolymatroid W
  | smul hc _ ih =>
      exact ⟨by simp [ih.empty_eq], fun hST => mul_le_mul_of_nonneg_left (ih.mono hST) hc,
        fun S T => by
          simpa only [Pi.smul_apply, smul_eq_mul, ← mul_add] using
            mul_le_mul_of_nonneg_left (ih.submod S T) hc⟩
  | add _ _ ih₁ ih₂ =>
      exact ⟨by simp [ih₁.empty_eq, ih₂.empty_eq],
        fun hST => add_le_add (ih₁.mono hST) (ih₂.mono hST),
        fun S T => by simp only [Pi.add_apply]; linarith [ih₁.submod S T, ih₂.submod S T]⟩

/-- `SubspaceRankCone n` is closed under union-preserving subset-block pullbacks
`S ↦ h (S.biUnion f)` (finite-field closure part of [Kinser2011], `arXiv:0905.1519v3`,
§2, Lemma 2(a), pp. 3–4). -/
theorem subspaceRankCone_pullback {n m : ℕ} (f : Fin m → Finset (Fin n))
    {h : Finset (Fin n) → ℝ} (hh : h ∈ SubspaceRankCone n) :
    (fun S : Finset (Fin m) => h (S.biUnion f)) ∈ SubspaceRankCone m := by
  induction hh with
  | zero => exact IsSubspaceRankCone.zero
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, d, W, rfl⟩
      refine IsSubspaceRankCone.of_subspace
        ⟨F, inferInstance, inferInstance, d, fun j => ⨆ i ∈ f j, W i, funext fun S => ?_⟩
      exact congrArg (fun U : Submodule F (Fin d → F) => (Module.finrank F ↥U : ℝ)) <|
        le_antisymm (iSup₂_le fun _ hi => let ⟨_, hj, hij⟩ := Finset.mem_biUnion.mp hi
          (le_biSup W hij).trans (le_biSup (fun j => ⨆ i ∈ f j, W i) hj))
          (iSup₂_le fun _ hj => iSup₂_le fun _ hij =>
            le_biSup W (Finset.mem_biUnion.mpr ⟨_, hj, hij⟩))
  | smul hc _ ih => exact IsSubspaceRankCone.smul hc ih
  | add _ _ ih₁ ih₂ => exact IsSubspaceRankCone.add ih₁ ih₂

/-- `SubspaceRankCone n` is closed under coordinate-map pullbacks `S ↦ h (S.image f)`. -/
theorem subspaceRankCone_pullback_map {n m : ℕ} (f : Fin m → Fin n)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ SubspaceRankCone n) :
    (fun S : Finset (Fin m) => h (S.image f)) ∈ SubspaceRankCone m := by
  convert subspaceRankCone_pullback (fun j => {f j}) hh using 1
  funext S
  simp [Finset.biUnion_singleton]

/-- Group-characterizable entropy vector `S ↦ log₂ [G : ⋂ i ∈ S, H i]` induced by a group `G`
and `n` subgroups `H : Fin n → Subgroup G` ([ChanYeung2002], consulted via [MaoHassibi2009],
`arXiv:0910.1335v1`, §I-A, p. 2). -/
@[expose] noncomputable def groupEntVec {n : ℕ} (G : Type*) [Group G]
    (H : Fin n → Subgroup G) : Finset (Fin n) → ℝ :=
  fun S => Real.logb 2 (((⨅ i ∈ S, H i : Subgroup G).index : ℕ) : ℝ)

/-- Equivalent cardinality-ratio formula `groupEntVec G H S = log₂ (|G| / |⋂ i ∈ S, H i|)`. -/
theorem groupEntVec_eq_logb_card_div {n : ℕ} (G : Type*) [Group G] [Fintype G]
    (H : Fin n → Subgroup G) (S : Finset (Fin n)) :
    groupEntVec G H S =
      Real.logb 2 ((Fintype.card G : ℝ) / (Nat.card ↥(⨅ i ∈ S, H i : Subgroup G) : ℝ)) := by
  unfold groupEntVec
  set K : Subgroup G := ⨅ i ∈ S, H i
  have hKne : (Nat.card ↥K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  congr 1
  rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index K, Nat.cast_mul,
    mul_div_cancel_left₀ _ hKne]

/-- Group-characterizable region `Υ_n`: all entropy vectors `groupEntVec G H` realized by a finite
group `G` and `n` subgroups `H : Fin n → Subgroup G`. -/
@[expose] def GroupCharacterizableRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Fin n → Subgroup G),
      h = groupEntVec G H}

/-- Every finite-field linear entropy vector is group-characterizable
(`LinearEntropicRegion n ⊆ GroupCharacterizableRegion n`), realized by the additive dual group
`Multiplicative (Module.Dual F (Fin m → F))` and dual annihilator subgroups `(W i).dualAnnihilator`.
-/
theorem linearEntropic_subset_groupCharacterizable {n : ℕ} :
    LinearEntropicRegion n ⊆ GroupCharacterizableRegion n := by
  classical
  rintro h ⟨F, _, _, m, W, rfl⟩
  have : Finite (Module.Dual F (Fin m → F)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual F (Fin m → F)) := Fintype.ofFinite _
  let G := Multiplicative (Module.Dual F (Fin m → F))
  let _ : Fintype G := Fintype.ofFinite _
  let toMulSub : Submodule F (Module.Dual F (Fin m → F)) → Subgroup G :=
    fun U => U.toAddSubgroup.toSubgroup
  refine ⟨G, inferInstance, inferInstance, fun i => toMulSub (W i).dualAnnihilator,
    funext fun S => ?_⟩
  let U : Submodule F (Fin m → F) := ⨆ i ∈ S, W i
  let _ : Fintype ↥U.dualAnnihilator := Fintype.ofFinite _
  have hinf : (⨅ i ∈ S, toMulSub (W i).dualAnnihilator) = toMulSub U.dualAnnihilator :=
    Subgroup.ext fun x => by
      simp only [Subgroup.mem_iInf]
      change (∀ i ∈ S, Multiplicative.toAdd x ∈ (W i).dualAnnihilator) ↔
        Multiplicative.toAdd x ∈ U.dualAnnihilator
      simp [U, Submodule.dualAnnihilator_iSup_eq]
  have hindex : (toMulSub U.dualAnnihilator).index = (Fintype.card F) ^ Module.finrank F ↥U := by
    have hmul := Subgroup.card_mul_index (toMulSub U.dualAnnihilator)
    rw [Nat.card_congr (Multiplicative.toAdd.subtypeEquiv (p := (· ∈ toMulSub U.dualAnnihilator))
          (q := (· ∈ U.dualAnnihilator)) fun _ => Iff.rfl),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
      Module.card_eq_pow_finrank (K := F) (V := ↥U.dualAnnihilator),
      Module.card_eq_pow_finrank (K := F) (V := Module.Dual F (Fin m → F)),
      Subspace.dual_finrank_eq, ← Subspace.finrank_add_finrank_dualAnnihilator_eq U,
      add_comm, pow_add] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hmul
  simp only [groupEntVec, subspaceRankVec, hinf, hindex, U, Nat.cast_pow, Real.logb_pow, mul_comm]

private theorem uniform_map_quotient {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    [Fintype (G ⧸ K)] :
    (PMF.uniformOfFintype G).map (fun g : G => (g : G ⧸ K)) = PMF.uniformOfFintype (G ⧸ K) := by
  classical
  ext q
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun g : G => (g₀ : G ⧸ K) = (g : G ⧸ K)).card =
      Fintype.card ↥K :=
    Finset.card_bij (fun g hg => ⟨g₀⁻¹ * g, QuotientGroup.eq.mp (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel (congrArg Subtype.val h))
      (fun k _ => ⟨g₀ * k.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, QuotientGroup.eq.mpr (by simp)⟩, Subtype.ext (by group)⟩)
  have hmul : Fintype.card ↥K * Fintype.card (G ⧸ K) = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card, Subgroup.index_eq_card] using Subgroup.card_mul_index K
  have hKne : (Fintype.card ↥K : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [hcard, ← hmul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hKne) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel hKne (ENNReal.natCast_ne_top _), one_mul]

/-- Every group-characterizable entropy vector is entropic
(`GroupCharacterizableRegion n ⊆ EntropicRegion n`), realized by the uniform distribution on `G`
with left-coset random variables `X_i(g) = g H_i` ([ChanYeung2002], consulted via
[MaoHassibi2009], `arXiv:0910.1335v1`, §I-A, pp. 2–3). -/
theorem groupCharacterizable_subset_entropic {n : ℕ} :
    GroupCharacterizableRegion n ⊆ EntropicRegion n := by
  classical
  rintro h ⟨G, _, _, H, rfl⟩
  let P : PMF (∀ i : Fin n, G ⧸ H i) := (PMF.uniformOfFintype G).map fun g i => (g : G ⧸ H i)
  suffices entVec P = groupEntVec G H from this ▸ entVec_mem_entropicRegion P
  funext S
  let K : Subgroup G := ⨅ i ∈ S, H i
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  let φ : G ⧸ K → ∀ i : ↥S, G ⧸ H i :=
    Quotient.lift (fun g i => (g : G ⧸ H i.val)) fun _ _ hrel => funext fun ⟨i, hi⟩ =>
      QuotientGroup.eq.mpr
        ((Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (QuotientGroup.leftRel_apply.mp hrel) i)) hi)
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hq =>
    Quotient.inductionOn₂ q₁ q₂ (fun _ _ hq => QuotientGroup.eq.mpr
      (Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun hi =>
        QuotientGroup.eq.mp (congrFun hq ⟨i, hi⟩))) hq
  have hcomp : P.map S.restrict =
      ((PMF.uniformOfFintype G).map (fun g : G => (g : G ⧸ K))).map φ := by
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  simp only [entVec, groupEntVec, hcomp, entropy_map_of_injective _ hφ_inj, uniform_map_quotient K,
    entropy_uniform, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, K]

/-- Every vector in `SubspaceRankCone n` (`L_n`) lies in `AlmostEntropicCone n`
(`closure (Γ*_n)`). -/
theorem subspaceRankCone_subset_almostEntropic {n : ℕ} :
    SubspaceRankCone n ⊆ AlmostEntropicCone n := by
  intro h hh
  induction hh with
  | zero => exact almostEntropicCone_zero_mem n
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      have hlog_pos : 0 < Real.logb 2 (Fintype.card F : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast Fintype.one_lt_card (α := F))
      have heq : (Real.logb 2 (Fintype.card F : ℝ))⁻¹ •
          (fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S) = subspaceRankVec W :=
        funext fun _ => by simp [inv_mul_cancel_left₀ hlog_pos.ne']
      exact heq ▸ almostEntropicCone_smul_mem (inv_nonneg.mpr hlog_pos.le) <| subset_closure <|
        groupCharacterizable_subset_entropic <|
          linearEntropic_subset_groupCharacterizable ⟨F, inferInstance, inferInstance, m, W, rfl⟩
  | smul hc _ ih => exact almostEntropicCone_smul_mem hc ih
  | add _ _ ih₁ ih₂ => exact almostEntropicCone_add_mem ih₁ ih₂

end SubspaceAndGroupCones

/-! ### Section 3: $S_5$ Subgroup-Lattice Ingleton Violation -/

section S5IngletonViolation

private def s5PartitionSubgroup (fix : Fin 5) (P Q : Finset (Fin 5)) :
    Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {p | p fix = fix ∧
    ((∀ x, (p x ∈ P ↔ x ∈ P) ∧ (p x ∈ Q ↔ x ∈ Q)) ∨
     (∀ x, (p x ∈ P ↔ x ∈ Q) ∧ (p x ∈ Q ↔ x ∈ P)))}
  one_mem' := ⟨rfl, Or.inl fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  mul_mem' := by
    rintro p q ⟨hpfix, hp⟩ ⟨hqfix, hq⟩
    refine ⟨by simp [hpfix, hqfix], ?_⟩
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact Or.inl fun x => ⟨(hp (q x)).1.trans (hq x).1, (hp (q x)).2.trans (hq x).2⟩
    · exact Or.inr fun x => ⟨(hp (q x)).1.trans (hq x).1, (hp (q x)).2.trans (hq x).2⟩
    · exact Or.inr fun x => ⟨(hp (q x)).1.trans (hq x).2, (hp (q x)).2.trans (hq x).1⟩
    · exact Or.inl fun x => ⟨(hp (q x)).1.trans (hq x).2, (hp (q x)).2.trans (hq x).1⟩
  inv_mem' := by
    rintro p ⟨hpfix, hp⟩
    refine ⟨p.injective (by simp [hpfix]), ?_⟩
    rcases hp with hp | hp
    · exact Or.inl fun x =>
        ⟨by simpa using (hp (p⁻¹ x)).1.symm, by simpa using (hp (p⁻¹ x)).2.symm⟩
    · exact Or.inr fun x =>
        ⟨by simpa using (hp (p⁻¹ x)).2.symm, by simpa using (hp (p⁻¹ x)).1.symm⟩

private def s5AffineSubgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  ({ carrier := {p : Equiv.Perm (ZMod 5) |
       ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x : ZMod 5, p x = a * x + b}
     one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
     mul_mem' := by
       rintro p q ⟨a₁, b₁, ha₁, hp⟩ ⟨a₂, b₂, ha₂, hq⟩
       have hmul : ∀ u v : ZMod 5, u ≠ 0 → v ≠ 0 → u * v ≠ 0 := by decide
       refine ⟨a₁ * a₂, a₁ * b₂ + b₁, hmul a₁ a₂ ha₁ ha₂, fun x => ?_⟩
       change p (q x) = (a₁ * a₂) * x + (a₁ * b₂ + b₁)
       rw [hp (q x), hq x]
       ring
     inv_mem' := by
       rintro p ⟨a, b, ha, hp⟩
       have hinv : ∀ u : ZMod 5, u ≠ 0 → ∃ v : ZMod 5, u * v = 1 ∧ v ≠ 0 := by decide
       rcases hinv a ha with ⟨c, hac, hc⟩
       refine ⟨c, -(c * b), hc, fun x => ?_⟩
       apply p.injective
       have hpp : p (p⁻¹ x) = x := by
         simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
       rw [hpp, hp]
       linear_combination -x * hac + b * hac } : Subgroup (Equiv.Perm (ZMod 5)))

private def s5AltPairSubgroup : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {p | (∀ x : Fin 5, p x ∈ ({0, 2} : Finset (Fin 5)) ↔ x ∈ ({0, 2} : Finset (Fin 5))) ∧
    p ∈ alternatingGroup (Fin 5)}
  one_mem' := ⟨fun _ => Iff.rfl, (alternatingGroup (Fin 5)).one_mem⟩
  mul_mem' := by
    rintro p q ⟨hp, hpe⟩ ⟨hq, hqe⟩
    exact ⟨fun x => (hp (q x)).trans (hq x), (alternatingGroup (Fin 5)).mul_mem hpe hqe⟩
  inv_mem' := by
    rintro p ⟨hp, hpe⟩
    exact ⟨fun x => by simpa using (hp (p⁻¹ x)).symm, (alternatingGroup (Fin 5)).inv_mem hpe⟩

/-- Explicit four-subgroup witness `(G_A, G_B, G_C, G_D)` in `Equiv.Perm (Fin 5)` of orders
`8, 8, 20, 6` violating Ingleton's inequality ([MaoHassibi2009], `arXiv:0910.1335v1`, §IV, p. 8).
-/
def s5Subgroups : Fin 4 → Subgroup (Equiv.Perm (Fin 5))
  | ⟨0, _⟩ => s5PartitionSubgroup 3 {0, 1} {2, 4}
  | ⟨1, _⟩ => s5PartitionSubgroup 4 {0, 3} {1, 2}
  | ⟨2, _⟩ => s5AffineSubgroup
  | ⟨3, _⟩ => s5AltPairSubgroup

/-- Group-characterizable entropy vector of `s5Subgroups` in `S_5`. -/
@[expose] noncomputable def s5GroupEntVec : Finset (Fin 4) → ℝ :=
  groupEntVec (Equiv.Perm (Fin 5)) s5Subgroups

private def s5PairEq (a b c d : Fin 5) : Bool :=
  (a == c && b == d) || (a == d && b == c)

private def s5AffinePred (p : Equiv.Perm (ZMod 5)) : Bool :=
  let b : ZMod 5 := p 0
  let a : ZMod 5 := p 1 - b
  a != 0 && p 2 == 2 * a + b && p 3 == 3 * a + b && p 4 == 4 * a + b

private def s5Pred : Fin 4 → Equiv.Perm (Fin 5) → Bool
  | ⟨0, _⟩, p => p 3 == 3 && (s5PairEq (p 0) (p 1) 0 1 || s5PairEq (p 0) (p 1) 2 4)
  | ⟨1, _⟩, p => p 4 == 4 && (s5PairEq (p 0) (p 3) 0 3 || s5PairEq (p 0) (p 3) 1 2)
  | ⟨2, _⟩, p => s5AffinePred p
  | ⟨3, _⟩, p => s5PairEq (p 0) (p 2) 0 2 && decide (Equiv.Perm.sign p = 1)

private theorem perm_maps_pair_iff {α : Type*} [DecidableEq α] (p : Equiv.Perm α)
    {u v u' v' : α} (huv : u ≠ v) :
    (∀ x, p x ∈ ({u', v'} : Finset α) ↔ x ∈ ({u, v} : Finset α)) ↔
      (p u = u' ∧ p v = v') ∨ (p u = v' ∧ p v = u') := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hu := (h u).mpr (Or.inl rfl)
    have hv := (h v).mpr (Or.inr rfl)
    have hne : p u ≠ p v := p.injective.ne huv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [p.injective.eq_iff, or_comm]

private theorem mem_s5PartitionSubgroup_iff (fix : Fin 5) (a b c d : Fin 5)
    (p : Equiv.Perm (Fin 5)) (hab : a ≠ b)
    (hpart : ∀ x : Fin 5,
      (x ∈ ({c, d} : Finset (Fin 5)) ↔ x ≠ fix ∧ x ∉ ({a, b} : Finset (Fin 5))) ∧
      (x ∈ ({a, b} : Finset (Fin 5)) ↔ x ≠ fix ∧ x ∉ ({c, d} : Finset (Fin 5)))) :
    p ∈ s5PartitionSubgroup fix {a, b} {c, d} ↔
      (p fix == fix && (s5PairEq (p a) (p b) a b || s5PairEq (p a) (p b) c d)) = true := by
  simp only [s5PartitionSubgroup, Subgroup.mem_mk, Bool.and_eq_true, Bool.or_eq_true,
    s5PairEq, beq_iff_eq]
  constructor
  · rintro ⟨hpfix, hp | hp⟩
    · exact ⟨hpfix, Or.inl ((perm_maps_pair_iff p hab).mp fun x => (hp x).1)⟩
    · exact ⟨hpfix, Or.inr ((perm_maps_pair_iff p hab).mp fun x => (hp x).2)⟩
  · rintro ⟨hpfix, h⟩
    have hne : ∀ x, p x ≠ fix ↔ x ≠ fix := fun x =>
      ⟨fun h' hx => h' (hx ▸ hpfix), fun h' hx => h' (p.injective (hx.trans hpfix.symm))⟩
    refine ⟨hpfix, ?_⟩
    rcases h with h | h
    · have hP := (perm_maps_pair_iff p hab).mpr h
      exact Or.inl fun x => ⟨hP x, by rw [(hpart (p x)).1, (hpart x).1, hne x, hP x]⟩
    · have hQ := (perm_maps_pair_iff p hab).mpr h
      exact Or.inr fun x => ⟨by rw [(hpart (p x)).2, (hpart x).1, hne x, hQ x], hQ x⟩

private theorem mem_s5AffineSubgroup_iff (p : Equiv.Perm (ZMod 5)) :
    p ∈ s5AffineSubgroup ↔ s5AffinePred p = true := by
  change (∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x : ZMod 5, p x = a * x + b) ↔ _
  simp only [s5AffinePred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨a, b, ha, hp⟩
    have h0 : p 0 = b := by simpa using hp 0
    have h1 : p 1 - p 0 = a := by
      rw [h0, hp 1]
      ring
    refine ⟨⟨⟨h1.symm ▸ ha, ?_⟩, ?_⟩, ?_⟩ <;>
      [rw [h1, h0, hp 2]; rw [h1, h0, hp 3]; rw [h1, h0, hp 4]] <;> ring
  · rintro ⟨⟨⟨ha, h2⟩, h3⟩, h4⟩
    refine ⟨p 1 - p 0, p 0, ha, fun x => ?_⟩
    rcases (by decide +revert : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      (try rw [h2]) <;> (try rw [h3]) <;> (try rw [h4]) <;> ring

private theorem mem_s5Subgroups_iff (i : Fin 4) (p : Equiv.Perm (Fin 5)) :
    p ∈ s5Subgroups i ↔ s5Pred i p = true := by
  fin_cases i
  · exact mem_s5PartitionSubgroup_iff 3 0 1 2 4 p (by decide) (by decide)
  · exact mem_s5PartitionSubgroup_iff 4 0 3 1 2 p (by decide) (by decide)
  · exact mem_s5AffineSubgroup_iff p
  · simp only [s5Subgroups, s5AltPairSubgroup, Subgroup.mem_mk, Equiv.Perm.mem_alternatingGroup,
      s5Pred, s5PairEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact and_congr_left fun _ => perm_maps_pair_iff p (by decide)

private theorem s5_inter_card_eq (S : Finset (Fin 4)) :
    Nat.card ↥(⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) =
      (Finset.univ.filter fun p : Equiv.Perm (Fin 5) => ∀ i ∈ S, s5Pred i p = true).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_iInf, mem_s5Subgroups_iff]

/-- `s5GroupEntVec` lies in `GroupCharacterizableRegion 4`. -/
theorem s5GroupEntVec_mem_groupCharacterizable :
    s5GroupEntVec ∈ GroupCharacterizableRegion 4 :=
  ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, s5Subgroups, rfl⟩

/-- Exact Ingleton value of the `S_5` subgroup witness:
`□(C, D; A, B) = log₂(15 / 16)` ([MaoHassibi2009], `arXiv:0910.1335v1`, §I-B eq. (3), p. 4, and
§IV, p. 8, giving ratio `120 / 128 = 15 / 16`). -/
theorem ingletonExpr_s5GroupEntVec :
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} = Real.logb 2 (15 / 16) := by
  have hval : ∀ (S : Finset (Fin 4)) (k : ℕ), k ≠ 0 →
      (Finset.univ.filter fun p : Equiv.Perm (Fin 5) => ∀ i ∈ S, s5Pred i p = true).card = k →
      s5GroupEntVec S = Real.logb 2 120 - Real.logb 2 (k : ℝ) := fun S k hk0 hk => by
    rw [s5GroupEntVec, groupEntVec_eq_logb_card_div, s5_inter_card_eq S, hk,
      Fintype.card_perm, Fintype.card_fin]
    norm_num [Real.logb_div (by norm_num : (120 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hk0)]
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [hval ({2} ∪ {0}) 4 (by decide) (by decide), hval ({3} ∪ {0}) 2 (by decide) (by decide),
    hval ({2} ∪ {3} ∪ {0}) 1 (by decide) (by decide), hval ({2} ∪ {1}) 4 (by decide) (by decide),
    hval ({3} ∪ {1}) 2 (by decide) (by decide), hval ({2} ∪ {3} ∪ {1}) 1 (by decide) (by decide),
    hval ({0} ∪ {1}) 1 (by decide) (by decide), hval {2} 20 (by decide) (by decide),
    hval {3} 6 (by decide) (by decide), hval ({2} ∪ {3}) 2 (by decide) (by decide),
    show (15 / 16 : ℝ) = (20 * 6) / ((4 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (3 : ℕ)) by norm_num,
    Real.logb_div (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow]
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.logb_one]
  ring

/-- The `S_5` subgroup-lattice witness strictly violates Ingleton's inequality. -/
theorem s5GroupEntVec_violates_ingleton :
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} < 0 := by
  rw [ingletonExpr_s5GroupEntVec]
  exact Real.logb_neg (by norm_num) (by norm_num) (by norm_num)

/-- The `S_5` subgroup-lattice witness lies outside `SubspaceRankCone 4`. -/
theorem s5GroupEntVec_not_mem_subspaceRankCone :
    s5GroupEntVec ∉ SubspaceRankCone 4 := fun hL =>
  not_lt_of_ge (ingleton_ineq_subspaceRankCone hL {0} {1} {2} {3}) s5GroupEntVec_violates_ingleton

private theorem exists_groupCharacterizable_not_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) :
    ∃ h ∈ GroupCharacterizableRegion n, h ∉ SubspaceRankCone n := by
  let H : Fin n → Subgroup (Equiv.Perm (Fin 5)) := fun i =>
    if h : i.val < 4 then s5Subgroups ⟨i.val, h⟩ else ⊤
  refine ⟨groupEntVec (Equiv.Perm (Fin 5)) H,
    ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, H, rfl⟩, fun hL =>
    s5GroupEntVec_not_mem_subspaceRankCone ?_⟩
  convert subspaceRankCone_pullback_map (Fin.castLE hn) hL using 1
  funext S
  refine congrArg (fun K : Subgroup (Equiv.Perm (Fin 5)) => Real.logb 2 (K.index : ℝ)) ?_
  ext p
  simp only [Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun i _ => by simp [H, i.isLt]

/-- Strict separation `LinearEntropicRegion n ⊂ GroupCharacterizableRegion n` for all `n ≥ 4`. -/
theorem linearEntropic_ssubset_groupCharacterizable {n : ℕ} (hn : 4 ≤ n) :
    LinearEntropicRegion n ⊂ GroupCharacterizableRegion n :=
  Set.ssubset_iff_subset_ne.mpr ⟨linearEntropic_subset_groupCharacterizable, fun hEq => by
    obtain ⟨h, hG, hnotL⟩ := exists_groupCharacterizable_not_subspaceRankCone hn
    exact hnotL (linearEntropic_subset_subspaceRankCone (hEq.symm ▸ hG))⟩

/-- Strict separation `SubspaceRankCone n ⊂ AlmostEntropicCone n` for all `n ≥ 4`. -/
theorem subspaceRankCone_ssubset_almostEntropic {n : ℕ} (hn : 4 ≤ n) :
    SubspaceRankCone n ⊂ AlmostEntropicCone n :=
  Set.ssubset_iff_subset_ne.mpr ⟨subspaceRankCone_subset_almostEntropic, fun hEq => by
    obtain ⟨h, hG, hnotL⟩ := exists_groupCharacterizable_not_subspaceRankCone hn
    exact hnotL (hEq.symm ▸ subset_closure (groupCharacterizable_subset_entropic hG))⟩

end S5IngletonViolation

end Cslib.Probability.PMF
