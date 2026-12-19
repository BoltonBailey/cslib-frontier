/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.Defs
public import Mathlib.Combinatorics.Matroid.Sum

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℤ` Matroid Weight Optimality, Lifting, and Transversal Weak Duality

Pure-`Foundations` helper lemmas supporting Frank's pure-`ℤ` weighted matroid intersection theorems
and Rado's transversal duality theorems ([Frank1981]; [Edmonds1970]; [Rado1942]; [Ore1955];
[Schrijver2003]):

* Brualdi symmetric independent-set exchange, local swap optimality, and cardinality-augmentation
  criteria.
* Finite common-ground-set (`Matroid.comap Subtype.val`) and free-extension (`Matroid.freeOn`)
  lifting for weight splittings.
* Partial-transversal extraction and weak duality inequalities for Rado transversals.

## Main results

* `Cslib.Combinatorics.MatroidDuality.isCardWeightOpt_swap_le`,
  `Cslib.Combinatorics.MatroidDuality.isCardWeightOpt_succ_of_swap_and_source`,
  `Cslib.Combinatorics.MatroidDuality.isCardWeightOpt_push_subtype`,
  `Cslib.Combinatorics.MatroidDuality.isWeightOpt_of_sum_freeOn`: swap-optimality and lifting
  criteria for pure-`ℤ` weight splittings.
* `Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_weak`,
  `Cslib.Combinatorics.MatroidDuality.rado_weighted_weak`: weak duality bounds for unweighted
  defect and weighted Rado matroid transversals.

## References

* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [Ø. Ore, *Graphs and Matching Theorems*][Ore1955] (*Duke Math. J.* 22, 1955, pp. 625–639)
* [R. Rado, *A Theorem on Independence Relations*][Rado1942] (*Quart. J. Math.* os-13(1), 1942,
  pp. 83–89)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators

universe u v

/-! ### Brualdi exchange and local swap optimality -/

/-- Shifting all element weights by a constant `c` preserves fixed-cardinality optimality. -/
theorem isCardWeightOpt_add_const {E : Type u} {M : Matroid E} {w : E → ℤ} {k : ℕ}
    {I : Finset E} (c : ℤ) (h : IsCardWeightOpt M (fun e => w e + c) k I) :
    IsCardWeightOpt M w k I := by
  refine ⟨h.1, h.2.1, fun J hJ hJc => ?_⟩
  have hle := h.2.2 J hJ hJc
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hJc, h.2.1] at hle
  linarith

section BrualdiExchange

variable {E : Type u} [DecidableEq E]

private theorem sum_insert_erase_eq {S : Finset E} {x y : E} (hx : x ∈ S) (hy : y ∉ S)
    (w : E → ℤ) : ∑ e ∈ insert y (S.erase x), w e = w y - w x + ∑ e ∈ S, w e := by
  rw [Finset.sum_insert fun h => hy (Finset.mem_of_mem_erase h), ← Finset.add_sum_erase S w hx]
  ring

/-- Single-swap optimality condition: if `I` is `k`-cardinality `w`-optimal in `M` and swapping
`x ∈ I` for `y ∉ I` preserves independence, then `w y ≤ w x`. -/
theorem isCardWeightOpt_swap_le {M : Matroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : IsCardWeightOpt M w k I) {x y : E} (hxI : x ∈ I) (hyI : y ∉ I)
    (hind : M.Indep ((insert y (I.erase x) : Finset E) : Set E)) : w y ≤ w x := by
  have hle := hOpt.2.2 (insert y (I.erase x)) hind (by
    rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hyI),
      Finset.card_erase_add_one hxI, hOpt.2.1])
  linarith [sum_insert_erase_eq hxI hyI w]

private theorem brualdi_symm_exchange {M : Matroid E} {I J : Finset E}
    (hI : M.Indep (I : Set E)) (hJ : M.Indep (J : Set E)) (hcard : I.card = J.card)
    {y : E} (hyJ : y ∈ J) (hyI : y ∉ I) :
    ∃ x ∈ I \ J, M.Indep ((insert y (I.erase x) : Finset E) : Set E) ∧
      M.Indep ((insert x (J.erase y) : Finset E) : Set E) := by
  have hJe : M.Indep ((J.erase y : Finset E) : Set E) :=
    hJ.subset (Finset.coe_subset.mpr (Finset.erase_subset y J))
  by_cases hy_ind : M.Indep (insert y (I : Set E))
  · obtain ⟨x, hxI, hxJe, hx_ind⟩ :=
      hJe.augment_finset hI ((Finset.card_erase_lt_of_mem hyJ).trans_eq hcard.symm)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxI, fun hx =>
        hxJe (Finset.mem_erase.mpr ⟨fun hxy => hyI (hxy ▸ hxI), hx⟩)⟩,
      Finset.coe_insert y (I.erase x) ▸ hy_ind.subset
        (Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset x I))),
      by rwa [Finset.coe_insert]⟩
  · have hy_cl : y ∈ M.closure (I : Set E) :=
      hI.mem_closure_iff'.mpr ⟨hJ.subset_ground hyJ, fun h => (hy_ind h).elim⟩
    have hC := hI.fundCircuit_isCircuit hy_cl hyI
    have hyC : y ∈ M.fundCircuit y (I : Set E) := M.mem_fundCircuit y _
    obtain ⟨x, ⟨hxC, hxy⟩, hx_ncl⟩ := Set.not_subset.mp fun hsub =>
      Finset.notMem_erase y J ((hJe.mem_closure_iff'.mp
        (M.closure_subset_closure_of_subset_closure hsub
          ((hC.sdiff_singleton_isBasis hyC).subset_closure hyC))).2
        (by rwa [← Finset.coe_insert, Finset.insert_erase hyJ]))
    have hxI : x ∈ I :=
      (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert y (I : Set E) hxC)).resolve_left hxy
    obtain ⟨hx_ind, hx_not_Je⟩ := (hJe.notMem_closure_iff (hI.subset_ground hxI)).mp hx_ncl
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxI, fun hx => hx_not_Je (Finset.mem_erase.mpr ⟨hxy, hx⟩)⟩,
      ?_, by rwa [Finset.coe_insert]⟩
    rw [Finset.coe_insert, Finset.coe_erase, Set.insert_sdiff_singleton_comm (Ne.symm hxy)]
    exact (hI.mem_fundCircuit_iff hy_cl hyI).mp hxC

private theorem isCardWeightOpt_of_forall_swap (M : Matroid E) (w : E → ℤ) {I : Finset E}
    (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → w y ≤ w x) :
    IsCardWeightOpt M w I.card I := by
  refine ⟨hI, rfl, ?_⟩
  suffices ∀ (d : ℕ) (J : Finset E), M.Indep (J : Set E) → J.card = I.card → (J \ I).card = d →
      ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e from fun J hJ hJc => this _ J hJ hJc rfl
  intro d
  induction d with
  | zero =>
    intro J _ hJcard hd
    rw [Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) hJcard.ge]
  | succ d ih =>
    intro J hJ hJcard hd
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (J \ I).card)
    obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, hsw1, hsw2⟩ := brualdi_symm_exchange hI hJ hJcard.symm hyJ hyI
    obtain ⟨hxI, hxJ⟩ := Finset.mem_sdiff.mp hx
    have hrec := ih (insert x (J.erase y)) hsw2
      (by rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hxJ),
        Finset.card_erase_add_one hyJ, hJcard])
      (by
        rw [show insert x (J.erase y) \ I = (J \ I).erase y from by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          aesop, Finset.card_erase_of_mem hy, hd]
        rfl)
    linarith [hswap x hxI y hyI hsw1, sum_insert_erase_eq hyJ hxJ w]

/-- If `I` satisfies local swap optimality and every single-element `M`-independent augmentation of
`I` has nonpositive `u`-weight, then any `(I.card + 1)`-element `M`-independent set `I'` with
`∑ e ∈ I, u e ≤ ∑ e ∈ I', u e` is `(I.card + 1)`-cardinality `u`-optimal in `M`. -/
theorem isCardWeightOpt_succ_of_swap_and_source (M : Matroid E) (u : E → ℤ)
    {I I' : Finset E} (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    (hsrc : ∀ y ∉ I, M.Indep ((insert y I : Finset E) : Set E) → u y ≤ 0)
    (hI'_ind : M.Indep (I' : Set E)) (hI'_card : I'.card = I.card + 1)
    (hI'_sum : ∑ e ∈ I, u e ≤ ∑ e ∈ I', u e) :
    IsCardWeightOpt M u (I.card + 1) I' := by
  have hI_opt := isCardWeightOpt_of_forall_swap M u hI hswap
  refine ⟨hI'_ind, hI'_card, fun K hK hK_card => ?_⟩
  obtain ⟨z, hzK, hzI, hz_ind⟩ := hI.augment_finset hK (by omega)
  have hKe_le := hI_opt.2.2 (K.erase z)
    (hK.subset (Finset.coe_subset.mpr (Finset.erase_subset z K))) (by finset_card)
  linarith [hsrc z hzI (by rwa [Finset.coe_insert]), Finset.add_sum_erase K u hzK]

end BrualdiExchange

/-! ### Finite common-ground-set and free-extension lifting -/

/-- Independence in `M.comap Subtype.val` on a finite subset `S : Finset E` matches independence of
the subtype-embedded image in `M`. -/
theorem comap_subtype_indep_iff {E : Type u} (M : Matroid E) {S : Finset E}
    (K : Finset S) :
    (M.comap (Subtype.val : S → E)).Indep (K : Set S) ↔
      M.Indep ((K.map (Function.Embedding.subtype (· ∈ S)) : Finset E) : Set E) := by
  rw [Matroid.comap_indep_iff, and_iff_left Subtype.val_injective.injOn, Finset.coe_map]
  rfl

private theorem sum_split_subtype {E : Type u} [DecidableEq E] {S J : Finset E}
    {u : S → ℤ} {w' : E → ℤ} (hw : ∀ s : S, w' s.val = u s) :
    ∑ e ∈ J, w' e = (∑ s ∈ J.subtype (· ∈ S), u s) + ∑ e ∈ J.filter (· ∉ S), w' e := by
  rw [← Finset.sum_filter_add_sum_filter_not J (· ∈ S), ← Finset.subtype_map (· ∈ S),
    Finset.sum_subtype_map_embedding fun s _ => hw s]

/-- Extends a weight splitting `u₁ + u₂ = w` on `S = (M₁.E ∩ M₂.E).toFinset` to all of `E` with
prescribed constant values `p₁` on `M₁.E \ S` and `p₂` on `M₂.E \ S`. -/
theorem exists_ext_split {E : Type u}
    {M₁ M₂ : Matroid E} (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ)
    (u₁ u₂ : hfin.toFinset → ℤ) (hu : ∀ s, u₁ s + u₂ s = w s.val) (p₁ p₂ : ℤ) :
    ∃ w₁ w₂ : E → ℤ, (∀ e, w₁ e + w₂ e = w e) ∧
      (∀ s : hfin.toFinset, w₁ s.val = u₁ s) ∧ (∀ e ∈ M₁.E, e ∉ hfin.toFinset → w₁ e = p₁) ∧
      (∀ s : hfin.toFinset, w₂ s.val = u₂ s) ∧ (∀ e ∈ M₂.E, e ∉ hfin.toFinset → w₂ e = p₂) := by
  classical
  let S := hfin.toFinset
  refine ⟨fun e => if h : e ∈ S then u₁ ⟨e, h⟩ else if e ∈ M₁.E then p₁ else w e - p₂,
    fun e => if h : e ∈ S then u₂ ⟨e, h⟩ else if e ∈ M₁.E then w e - p₁ else p₂,
    fun e => ?_, fun s => by simp [S, s.property], fun e he₁ heS => by simp [S, heS, he₁],
    fun s => by simp [S, s.property], fun e he₂ heS => by
      have he₁ : e ∉ M₁.E := fun h => heS (hfin.mem_toFinset.mpr ⟨h, he₂⟩)
      simp [S, heS, he₁]⟩
  by_cases heS : e ∈ S
  · simp only [heS, ↓reduceDIte]
    exact hu ⟨e, heS⟩
  · by_cases he₁ : e ∈ M₁.E <;> simp only [heS, ↓reduceDIte, he₁, ↓reduceIte] <;> ring

/-- Pushes fixed-cardinality weight optimality from `M.comap Subtype.val` on `S` to `M` when
elements of `M.E \ S` receive weight at most `-2 * ∑ s : S, |u s|`. -/
theorem isCardWeightOpt_push_subtype {E : Type u}
    (M : Matroid E) {S : Finset E} {I : Finset S} {u : S → ℤ} {w' : E → ℤ} {k : ℕ}
    (hw_in : ∀ s : S, w' s.val = u s)
    (hw_out : ∀ e ∈ M.E, e ∉ S → w' e ≤ -2 * ∑ s : S, |u s|)
    (hOpt : IsCardWeightOpt (M.comap Subtype.val) u k I) :
    IsCardWeightOpt M w' k (I.map (Function.Embedding.subtype (· ∈ S))) := by
  classical
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  refine ⟨(comap_subtype_indep_iff M I).mp hOpt.1, (Finset.card_map emb).trans hOpt.2.1,
    fun J hJ hJc => ?_⟩
  have hsum_I : ∑ e ∈ I.map emb, w' e = ∑ s ∈ I, u s :=
    Finset.sum_subtype_map_embedding fun s _ => hw_in s
  by_cases hne : (J.filter (· ∉ S)).Nonempty
  · have habs (T : Finset S) : |∑ s ∈ T, u s| ≤ ∑ s : S, |u s| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    have hout_le : ∑ e ∈ J.filter (· ∉ S), w' e ≤
        ((J.filter (· ∉ S)).card : ℤ) * (-2 * ∑ s : S, |u s|) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun e he =>
          hw_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
    rw [sum_split_subtype hw_in, hsum_I]
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset S)) fun s _ => abs_nonneg (u s),
      show (1 : ℤ) ≤ (J.filter (· ∉ S)).card from Int.ofNat_le.mpr (Finset.card_pos.mpr hne),
      (abs_le.mp (habs (J.subtype (· ∈ S)))).2, (abs_le.mp (habs I)).1]
  · have hJ_map : (J.subtype (· ∈ S)).map emb = J :=
      Finset.subtype_map_of_mem fun e he =>
        by_contra fun hnot => hne ⟨e, Finset.mem_filter.mpr ⟨he, hnot⟩⟩
    rw [← hJ_map, Finset.sum_subtype_map_embedding fun s _ => hw_in s, hsum_I]
    exact hOpt.2.2 (J.subtype (· ∈ S)) ((comap_subtype_indep_iff M _).mpr (hJ_map.symm ▸ hJ))
      (by rw [← Finset.card_map emb, hJ_map, hJc])

/-- Independence in `M.sum (Matroid.freeOn Set.univ)` on `E ⊕ α` depends only on the left
projection `S.toLeft`. -/
theorem sum_freeOn_indep_iff {E : Type u} {α : Type*} (M : Matroid E)
    (S : Finset (E ⊕ α)) :
    (M.sum (Matroid.freeOn Set.univ)).Indep (S : Set (E ⊕ α)) ↔
      M.Indep (S.toLeft : Set E) := by
  rw [Matroid.sum_indep_iff, Matroid.freeOn_indep_iff, and_iff_left (Set.subset_univ _)]
  congr! 1
  ext e
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_toLeft]

/-- Extracts unconstrained `IsWeightOpt M` from `k`-cardinality optimality (`S.card ≤ k ≤ |α|`) on
the free extension `(M.comap Subtype.val).sum (Matroid.freeOn Set.univ)` when dummy weights are
constant and elements outside `S` have nonpositive weight. -/
theorem isWeightOpt_of_sum_freeOn {E : Type u} {α : Type*} [Fintype α]
    (M : Matroid E) {S : Finset E} {k : ℕ} (hk_ge : S.card ≤ k) (hk_le : k ≤ Fintype.card α)
    {T : Finset (S ⊕ α)} {u : S ⊕ α → ℤ} {s : ℤ} {w' : E → ℤ}
    (hw'_in : ∀ x : S, w' x.val = u (.inl x) - s)
    (hw'_out : ∀ e ∈ M.E, e ∉ S → w' e ≤ 0)
    (hOpt : IsCardWeightOpt ((M.comap Subtype.val).sum (Matroid.freeOn Set.univ)) u k T)
    (hu_const : ∀ d : α, u (.inr d) = s) :
    IsWeightOpt M w' (T.toLeft.map (Function.Embedding.subtype (· ∈ S))) := by
  classical
  have hT_card : T.toLeft.card + T.toRight.card = k :=
    Finset.card_toLeft_add_card_toRight.trans hOpt.2.1
  refine ⟨(comap_subtype_indep_iff M T.toLeft).mp ((sum_freeOn_indep_iff _ T).mp hOpt.1),
    fun J hJ => ?_⟩
  let JS : Finset S := J.subtype (· ∈ S)
  have hJS_ind : (M.comap Subtype.val).Indep (JS : Set S) :=
    (comap_subtype_indep_iff M JS).mpr ((Finset.subtype_map (· ∈ S)).symm ▸
      hJ.subset (Finset.coe_subset.mpr (Finset.filter_subset _ J)))
  have hJS_le : JS.card ≤ S.card := (Finset.card_le_univ JS).trans_eq (Fintype.card_coe S)
  obtain ⟨DJ, _, hDJ_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α)) (n := k - JS.card)
    (by
      rw [Finset.card_univ]
      omega)
  have hSJ_le := hOpt.2.2 (JS.disjSum DJ)
    ((sum_freeOn_indep_iff _ _).mpr (by rwa [Finset.toLeft_disjSum]))
    ((Finset.card_disjSum _ _).trans (hDJ_card ▸ by omega))
  rw [Finset.sum_disjSum, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
    Finset.sum_congr rfl fun d _ => hu_const d, Finset.sum_congr rfl fun d _ => hu_const d,
    Finset.sum_const, Finset.sum_const, hDJ_card, nsmul_eq_mul, nsmul_eq_mul] at hSJ_le
  have hout_le : ∑ e ∈ J.filter (· ∉ S), w' e ≤ 0 := Finset.sum_nonpos fun e he =>
    hw'_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
  rw [sum_split_subtype hw'_in, Finset.sum_subtype_map_embedding fun x _ => hw'_in x]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [congrArg (· * s) (show ((k - JS.card : ℕ) : ℤ) + JS.card =
    T.toRight.card + T.toLeft.card by omega)]

/-! ### Transversal extraction and weak duality bounds -/

/-- Extracts an injective `M`-independent partial transversal `(J, f)` of `A` from a finite set
`S ⊆ ι × E` of incidences that is injective on `Prod.fst` and `M.comap Prod.snd`-independent. -/
theorem commonIndep_to_partialTransversal {E : Type u} {ι : Type v}
    (M : Matroid E) (A : ι → Finset E) {S : Finset (ι × E)}
    (hall : ∀ p ∈ S, p.snd ∈ A p.fst)
    (hinj₁ : Set.InjOn Prod.fst (S : Set (ι × E)))
    (h2 : (M.comap (Prod.snd : ι × E → E)).Indep (S : Set (ι × E))) :
    ∃ (J : Finset ι) (f : J → E),
      J.card = S.card ∧ Function.Injective f ∧ (∀ j : J, f j ∈ A j.val) ∧
      M.Indep (Set.range f) ∧
      ∀ w : ι → E → ℤ, (∑ j : J, w j.val (f j)) = ∑ p ∈ S, w p.fst p.snd := by
  classical
  rcases Matroid.comap_indep_iff.mp h2 with ⟨hindM, hinj₂⟩
  let J : Finset ι := S.image Prod.fst
  have hex (j : J) : ∃ p ∈ S, p.fst = j.val := Finset.mem_image.mp j.property
  let pairOf (j : J) : ι × E := (hex j).choose
  have hmem (j : J) : pairOf j ∈ S := (hex j).choose_spec.1
  have hfst (j : J) : (pairOf j).fst = j.val := (hex j).choose_spec.2
  have hpair_inj : Function.Injective pairOf := fun a b h =>
    Subtype.ext ((hfst a).symm.trans ((congrArg Prod.fst h).trans (hfst b)))
  have hrange : Set.range (fun j : J => (pairOf j).snd) = Prod.snd '' (S : Set (ι × E)) := by
    ext e
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ => ⟨pairOf j, hmem j, hj⟩, fun ⟨p, hpS, hp⟩ =>
      let j : J := ⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩
      ⟨j, (congrArg Prod.snd (hinj₁ (hmem j) hpS (hfst j))).trans hp⟩⟩
  refine ⟨J, fun j => (pairOf j).snd, Finset.card_image_of_injOn hinj₁,
    fun a b hab => hpair_inj (hinj₂ (hmem a) (hmem b) hab),
    fun j => hfst j ▸ hall (pairOf j) (hmem j), hrange ▸ hindM, fun w =>
      Finset.sum_bij (fun j _ => pairOf j) (fun j _ => hmem j) (fun _ _ _ _ h => hpair_inj h)
        (fun p hpS => ⟨⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩, Finset.mem_univ _,
          hinj₁ (hmem _) hpS (hfst _)⟩)
        (fun j _ => by rw [hfst j])⟩

/-- Weak duality for the Rado–Ore partial-transversal defect bound. -/
theorem rado_partial_transversal_weak {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) (A : ι → Finset E) (J : Finset ι) (f : J → E) (K : Finset ι)
    (hf_inj : Function.Injective f) (hfA : ∀ j : J, f j ∈ A j.val)
    (hInd : M.Indep (Set.range f)) :
    (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) +
      ((Fintype.card ι - K.card : ℕ) : ℕ∞) := by
  classical
  let J₁ : Finset J := Finset.univ.filter fun j : J => j.val ∈ K
  let J₂ : Finset J := Finset.univ.filter fun j : J => j.val ∉ K
  have hsplit : J₁.card + J₂.card = J.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J)) fun j : J => j.val ∈ K
  have hJ₁_le : (J₁.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) := by
    rw [← Finset.card_image_of_injective J₁ hf_inj, ← Set.encard_coe_eq_coe_finsetCard]
    refine (hInd.subset fun _ he => ?_).encard_le_eRk_of_subset fun _ he => ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨j, rfl⟩
    · obtain ⟨j, hj₁, rfl⟩ := Finset.mem_image.mp he
      exact Set.mem_iUnion₂.mpr ⟨j.val, (Finset.mem_filter.mp hj₁).2, hfA j⟩
  have hJ₂_le : J₂.card ≤ Fintype.card ι - K.card := by
    rw [← Finset.card_compl, ← Finset.card_image_of_injective J₂ Subtype.val_injective]
    exact Finset.card_le_card fun _ hi => by
      obtain ⟨j, hj₂, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj₂).2
  rw [← hsplit, Nat.cast_add]
  exact add_le_add hJ₁_le (Nat.cast_le.mpr hJ₂_le)

/-- Weak duality for pure-`ℤ` weighted Rado transversal potentials `(p, u)`. -/
theorem rado_weighted_weak {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) [M.Finite] (A : ι → Finset E) (w : ι → E → ℤ)
    (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ)
    (hf'_inj : Function.Injective f') (hf'A : ∀ j : J', f' j ∈ A j.val)
    (hInd' : M.Indep (Set.range f')) (hp'_nn : ∀ i : ι, 0 ≤ p' i)
    (hcov : ∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) :
    (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + maxIndepWeight M u' := by
  classical
  have hstep : (∑ j : J', w j.val (f' j)) ≤ (∑ j : J', p' j.val) + ∑ j : J', u' (f' j) :=
    (Finset.sum_le_sum fun j _ => hcov j.val (f' j) (hf'A j)).trans_eq Finset.sum_add_distrib
  have hp_le : (∑ j : J', p' j.val) ≤ ∑ i : ι, p' i :=
    (by simpa only [Finset.univ_eq_attach] using J'.sum_attach p' :
      (∑ j : J', p' j.val) = ∑ i ∈ J', p' i).trans_le (Finset.sum_le_univ_sum_of_nonneg hp'_nn)
  have hu_le : (∑ j : J', u' (f' j)) ≤ maxIndepWeight M u' := by
    rw [← Finset.sum_image fun _ _ _ _ h => hf'_inj h]
    exact sum_le_maxIndepWeight u'
      (by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hInd')
  linarith

end Cslib.Combinatorics.MatroidDuality
