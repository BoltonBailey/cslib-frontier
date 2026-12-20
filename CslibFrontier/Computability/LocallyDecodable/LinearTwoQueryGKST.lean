/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Matching
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Combinatorics.Additive.MatchingCut
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod

/-!
# Exponential Lower Bound for 2-Query `𝔽₂`-Linear Locally Decodable Codes (GKST)

This module proves the classical exponential blocklength lower bound of Goldreich, Karloff,
Schulman, and Trevisan ([GoldreichKarloffSchulmanTrevisan2006]) for 2-query `𝔽₂`-linear binary
locally decodable codes `C : (ι → Bool) → P → Bool` (`IsXorLinear C`), consuming the combinatorial
matching-cut inequality `Cslib.Combinatorics.Additive.gkst_matching_cut` and canonical hypergraph
matching extraction `Cslib.Code.DecodingMatching` (completing the end-to-end `IsLocallyDecodable`
bound beyond the combinatorial `IsLinearWeakLDC` lemma in
`CslibFrontier.Computability.LocallyDecodable.LinearTwoQuery`):

1. **Exact linear recovery on positive-bias edges**: for an `𝔽₂`-linear code `C`, if the `i`-th
   coordinate functional `x ↦ x i` does not lie in the `𝔽₂`-span of `{x ↦ C x p | p ∈ e}`, some
   kernel vector `d` satisfies `d i = true` and `∀ p ∈ e, C d p = false`. Pairing `x` with `x ⊕ d`
   forces every predictor reading only `e.restrict (C x)` to succeed with probability *exactly*
   `1 / 2`, so every edge of a `DecodingMatching C i 2 η` with *any* `η > 0` either contains a
   singleton recovery position `p ∈ e` (`coordCoeff C · p = δ_{i, ·}`) or has size `2`
   (`e = {u, v}`) with `coordCoeff C j u + coordCoeff C j v = δ_{i, j}` for all `j`.
2. **Matching-cut bound with singleton stripping** (`DecodingMatching.sum_card_le_of_isXorLinear`,
   `DecodingMatching.two_rpow_le_card_of_isXorLinear`): distinct singleton positions account for at
   most `|P|` edges across all `i : ι`, while the remaining 2-edges satisfy the `𝔽₂`-cut condition
   of `gkst_matching_cut`, giving `∑ i, |(M i).edges| ≤ |P| + (1 / 2) |P| log₂ |P|` and hence
   `2 ^ (2 (α |ι| - 1)) ≤ |P|` whenever `α |P| ≤ |(M i).edges|`, with no dependence on `η > 0` and
   no minimum-dimension threshold.
3. **Smooth and locally decodable corollaries**:
   * `IsSmoothDecoder.two_rpow_le_card_of_isXorLinear`,
     `IsSmoothCode.two_rpow_le_card_of_isXorLinear`: `2 ^ (ε / c · |ι| - 2) ≤ |P|`.
   * `IsLocalDecoder.two_rpow_le_card_of_nonadaptivePlan_isXorLinear`:
     `2 ^ (δ ε / 2 · |ι| - 2) ≤ |P|` for non-adaptive `(2, δ, ε)` linear LDCs.
   * `IsLocalDecoder.two_rpow_le_card_of_isXorLinear`,
     `IsLocallyDecodable.two_rpow_le_card_of_isXorLinear`:
     `2 ^ (δ ε / 4 · |ι| - 2) ≤ |P|` for arbitrary (possibly adaptive) `(2, δ, ε)` linear LDCs
     ([GoldreichKarloffSchulmanTrevisan2006]).

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, and L. Trevisan, *Lower Bounds for Linear Locally
  Decodable Codes and Private Information Retrieval*][GoldreichKarloffSchulmanTrevisan2006]
-/

public section

open scoped BigOperators

namespace Cslib.Code

open Cslib.Combinatorics.Additive Cslib.Probability

variable {ι P : Type}

/-- A binary code `C : (ι → Bool) → P → Bool` is `𝔽₂`-linear if encoding commutes with
coordinatewise Boolean XOR (`Bool.xor`). -/
@[expose] def IsXorLinear (C : (ι → Bool) → P → Bool) : Prop :=
  ∀ (x y : ι → Bool) (p : P), C (fun i => xor (x i) (y i)) p = xor (C x p) (C y p)

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem zmod2ToBool_add (a b : ZMod 2) :
    zmod2ToBool (a + b) = xor (zmod2ToBool a) (zmod2ToBool b) := by
  revert a b
  decide

/-- Codeword coordinate `p` lifted to a `ZMod 2`-linear functional on `ι → ZMod 2`. -/
private def coordLinearMap {C : (ι → Bool) → P → Bool} (hC : IsXorLinear C) (p : P) :
    (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := boolToZMod2 (C (fun i => zmod2ToBool (v i)) p)
  map_add' u v := by
    simp_rw [Pi.add_apply, zmod2ToBool_add]
    rw [hC, boolToZMod2_xor]
  map_smul' r v := by
    rcases eq_or_ne r 0 with rfl | hr
    · have h0 := hC (fun _ => false) (fun _ => false) p
      have hf : C (fun _ => false) p = false := by
        cases h : C (fun _ => false) p <;> simp [h] at h0
        rfl
      have harg : (fun i => zmod2ToBool (((0 : ZMod 2) • v) i)) = fun _ => false := by
        ext i
        simp [zmod2ToBool]
      change boolToZMod2 (C (fun i => zmod2ToBool (((0 : ZMod 2) • v) i)) p) = 0 * _
      rw [harg, hf, zero_mul]
      rfl
    · obtain rfl := ZMod.eq_one_of_ne_zero hr
      change boolToZMod2 (C (fun i => zmod2ToBool (((1 : ZMod 2) • v) i)) p) =
        1 * boolToZMod2 (C (fun i => zmod2ToBool (v i)) p)
      simp

/-- Generator entry `φ j p ∈ ZMod 2` recording the `j`-th coefficient of coordinate `p`. -/
private def coordCoeff [DecidableEq ι] (C : (ι → Bool) → P → Bool) (j : ι) (p : P) : ZMod 2 :=
  boolToZMod2 (C (fun k => decide (k = j)) p)

private theorem coordLinearMap_single [DecidableEq ι] {C : (ι → Bool) → P → Bool}
    (hC : IsXorLinear C) (j : ι) (p : P) :
    coordLinearMap hC p (Pi.single j (1 : ZMod 2)) = coordCoeff C j p := by
  change boolToZMod2 (C (fun k => zmod2ToBool ((Pi.single j (1 : ZMod 2) : ι → ZMod 2) k)) p) =
    boolToZMod2 (C (fun k => decide (k = j)) p)
  congr 2
  ext k
  by_cases hkj : k = j <;> simp [hkj, zmod2ToBool]

/-- If `d i = true` and `∀ p ∈ e, C d p = false`, pairing `x` with `x ⊕ d` forces any deterministic
predictor reading only `e.restrict (C x)` to recover `x i` with probability exactly `1 / 2`. -/
private theorem predict_prob_eq_half_of_kernel_shift [Fintype ι] [DecidableEq ι]
    {C : (ι → Bool) → P → Bool} (hC : IsXorLinear C) (i : ι) (e : Finset P)
    (pred : (e → Bool) → Bool) {d : ι → Bool} (hdi : d i = true) (hde : ∀ p ∈ e, C d p = false) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
      {x | pred (e.restrict (C x)) = x i}).toReal = 1 / 2 := by
  classical
  let ev : Set (ι → Bool) := {x | pred (e.restrict (C x)) = x i}
  let shift (x : ι → Bool) : ι → Bool := fun k => xor (x k) (d k)
  have hrest : ∀ x, e.restrict (C (shift x)) = e.restrict (C x) := fun x => by
    ext ⟨p, hp⟩
    change C (fun k => xor (x k) (d k)) p = C x p
    rw [hC, hde p hp, Bool.xor_false]
  have hflip : ∀ x, (if shift x ∈ ev then (1 : ℝ) else 0) = 1 - if x ∈ ev then 1 else 0 := by
    intro x
    change (if pred (e.restrict (C (shift x))) = shift x i then (1 : ℝ) else 0) =
      1 - if pred (e.restrict (C x)) = x i then 1 else 0
    simp only [hrest x, shift, hdi, Bool.xor_true]
    cases pred (e.restrict (C x)) <;> cases x i <;> norm_num
  have hbij : ∑ x : ι → Bool, (if shift x ∈ ev then (1 : ℝ) else 0) =
      ∑ x : ι → Bool, if x ∈ ev then (1 : ℝ) else 0 :=
    Fintype.sum_equiv
      { toFun := shift
        invFun := shift
        left_inv := fun x => funext fun k => by simp [shift]
        right_inv := fun x => funext fun k => by simp [shift] }
      _ _ fun _ => rfl
  simp_rw [hflip] at hbij
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hbij
  have hcard_ne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.sum_uniformOfFintype_toReal_mul_eq_div]
  change (∑ x : ι → Bool, (if x ∈ ev then (1 : ℝ) else 0)) / Fintype.card (ι → Bool) = 1 / 2
  rw [div_eq_iff hcard_ne]
  linarith

/-- Factorization over `ZMod 2`: if `ker L ≤ ker f`, then `f` factors linearly through `L`. -/
private theorem exists_linear_factor_of_ker_le {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (L : V →ₗ[ZMod 2] W) (f : V →ₗ[ZMod 2] ZMod 2) (hker : LinearMap.ker L ≤ LinearMap.ker f) :
    ∃ g : W →ₗ[ZMod 2] ZMod 2, ∀ v, g (L v) = f v := by
  obtain ⟨g₀, hg₀⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨((LinearMap.ker L).liftQ f hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap).comp g₀,
    fun v => ?_⟩
  have hg₀v : g₀ (L v) = ⟨L v, ⟨v, rfl⟩⟩ := LinearMap.congr_fun hg₀ ⟨L v, ⟨v, rfl⟩⟩
  simp only [LinearMap.comp_apply, hg₀v]
  change (LinearMap.ker L).liftQ f hker (L.quotKerEquivRange.symm ⟨L v, ⟨v, rfl⟩⟩) = f v
  have hq : L.quotKerEquivRange.symm ⟨L v, ⟨v, rfl⟩⟩ = Submodule.Quotient.mk v :=
    L.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  rw [hq]
  rfl

/-- Every edge of a 2-query `DecodingMatching C i 2 η` (`η > 0`) for an `𝔽₂`-linear code either
contains a singleton position recovering `x i` or is a 2-element pair `{u, v}` whose generator
vectors sum to `δ_{i, ·}`. -/
private theorem edge_singleton_or_pair_of_isXorLinear [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {C : (ι → Bool) → P → Bool} (hC : IsXorLinear C) {i : ι} {η : ℝ}
    (M : DecodingMatching C i 2 η) (hη : 0 < η) {e : Finset P} (he : e ∈ M.edges) :
    (∃ u ∈ e, ∀ j : ι, coordCoeff C j u = if i = j then 1 else 0) ∨
      ∃ u v : P, u ≠ v ∧ e = {u, v} ∧
        ∀ j : ι, coordCoeff C j u + coordCoeff C j v = if i = j then 1 else 0 := by
  let L : (ι → ZMod 2) →ₗ[ZMod 2] (e → ZMod 2) :=
    LinearMap.pi fun p => coordLinearMap hC p.val
  let projI : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  have hker : LinearMap.ker L ≤ LinearMap.ker projI := by
    intro v hv
    by_contra hvi
    have hvi1 : v i = 1 :=
      ZMod.eq_one_of_ne_zero hvi
    let d : ι → Bool := fun k => zmod2ToBool (v k)
    have hde : ∀ p ∈ e, C d p = false := fun p hp => by
      have h0 : boolToZMod2 (C d p) = 0 := congr_fun hv ⟨p, hp⟩
      cases hcd : C d p
      · rfl
      · simp [hcd, boolToZMod2] at h0
    have hhalf := predict_prob_eq_half_of_kernel_shift hC i e (M.predict e)
      (by simp [d, hvi1, zmod2ToBool]) hde
    have hcorr := M.correct e he
    rw [hhalf] at hcorr
    linarith
  obtain ⟨g, hg⟩ := exists_linear_factor_of_ker_le L projI hker
  let S : Finset P :=
    (e.attach.filter fun p => g (Pi.single p 1) = 1).map ⟨Subtype.val, Subtype.val_injective⟩
  have hSe : S ⊆ e := fun p hp => by
    rcases Finset.mem_map.mp hp with ⟨q, _, rfl⟩
    exact q.property
  have hSsum : ∀ j : ι, ∑ p ∈ S, coordCoeff C j p = if i = j then 1 else 0 := fun j => by
    have hgj := hg (Pi.single j 1)
    have hdecomp : L (Pi.single j 1) =
        ∑ p : e, coordCoeff C j p.val • Pi.single p (1 : ZMod 2) := by
      ext q
      simp [L, coordLinearMap_single, Pi.single_apply]
    rw [hdecomp, map_sum] at hgj
    simp_rw [map_smul, smul_eq_mul] at hgj
    have hsum_eq : ∑ p ∈ S, coordCoeff C j p =
        ∑ p : e, coordCoeff C j p.val * g (Pi.single p 1) := by
      simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.univ_eq_attach,
        mul_comm (coordCoeff C j _), ← smul_eq_mul, ForMathlib.sum_zmodTwo_smul_eq_sum_filter,
        ForMathlib.ZMod.ne_zero_iff_eq_one]
    rw [hsum_eq, hgj]
    by_cases hij : i = j <;> simp [projI, hij]
  have hScard : S.card ≤ 2 := (Finset.card_le_card hSe).trans (M.card_le_of_mem e he)
  have hSne : S.Nonempty := by
    by_contra hempty
    have h0 := hSsum i
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at h0
  rcases Nat.lt_or_eq_of_le hScard with hlt | h2
  · have h1 : S.card = 1 := by
      have := hSne.card_pos
      omega
    obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp h1
    refine Or.inl ⟨u, hSe (hSu ▸ Finset.mem_singleton_self u),
      fun j => by simpa [hSu] using hSsum j⟩
  · obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp h2
    have heq : e = {u, v} := (Finset.eq_of_subset_of_card_le (hSuv ▸ hSe)
      (by simpa [Finset.card_pair huv] using M.card_le_of_mem e he)).symm
    exact Or.inr ⟨u, v, huv, heq, fun j => by simpa [hSuv, Finset.sum_pair huv] using hSsum j⟩

/-- Singleton-recovery edges across all coordinates `i : ι` map injectively into `P`, so their
total count is at most `|P|`. -/
private theorem sum_card_singEdges_le [Fintype ι] [DecidableEq ι] [Fintype P]
    {C : (ι → Bool) → P → Bool} {η : ι → ℝ} (M : ∀ i, DecodingMatching C i 2 (η i)) :
    let isSing (i : ι) (e : Finset P) : Prop :=
      ∃ u ∈ e, ∀ j : ι, coordCoeff C j u = if i = j then 1 else 0
    ∑ i : ι, ((M i).edges.filter (isSing i)).card ≤ Fintype.card P := by
  classical
  intro isSing
  let singEdges (i : ι) : Finset (Finset P) := (M i).edges.filter (isSing i)
  change ∑ i : ι, (singEdges i).card ≤ Fintype.card P
  rw [← Finset.card_sigma]
  let pick (x : {s : Σ i : ι, Finset P // s ∈ Finset.univ.sigma singEdges}) : P :=
    ((Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).2).2).choose
  have hpick : Function.Injective pick := by
    intro a b hab
    have ha := ((Finset.mem_filter.mp (Finset.mem_sigma.mp a.property).2).2).choose_spec
    have hb := ((Finset.mem_filter.mp (Finset.mem_sigma.mp b.property).2).2).choose_spec
    have hEq : pick a = pick b := hab
    have hi : a.val.1 = b.val.1 := by
      by_contra hne
      have h1 := ha.2 a.val.1
      have h2 := hb.2 a.val.1
      change coordCoeff C a.val.1 (pick a) = _ at h1
      change coordCoeff C a.val.1 (pick b) = _ at h2
      rw [hEq, ite_eq_left rfl] at h1
      rw [ite_eq_right (Ne.symm hne)] at h2
      exact one_ne_zero (h1.symm.trans h2)
    have ha_mem : a.val.2 ∈ (M a.val.1).edges :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp a.property).2).1
    have hb_mem : b.val.2 ∈ (M a.val.1).edges :=
      hi ▸ (Finset.mem_filter.mp (Finset.mem_sigma.mp b.property).2).1
    have ha_in : pick a ∈ a.val.2 := ha.1
    have hb_in : pick a ∈ b.val.2 := hEq.symm ▸ hb.1
    have he : a.val.2 = b.val.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp ((M a.val.1).pairwiseDisjoint ha_mem hb_mem hne) ha_in hb_in
    exact Subtype.ext (Sigma.ext hi (heq_of_eq he))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hpick

/-- **GKST matching-size bound for 2-query `𝔽₂`-linear codes**
([GoldreichKarloffSchulmanTrevisan2006]): if `C : (ι → Bool) → P → Bool` is `𝔽₂`-linear and each
bit `i : ι` has a 2-query decoding matching `M i` with positive advantage `η i > 0`, then
`∑ i, |(M i).edges| ≤ |P| + (1 / 2) |P| log₂ |P|`. -/
theorem DecodingMatching.sum_card_le_of_isXorLinear [Fintype ι] [DecidableEq ι] [Fintype P]
    {C : (ι → Bool) → P → Bool} (hC : IsXorLinear C) {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (M : ∀ i, DecodingMatching C i 2 (η i)) :
    ∑ i : ι, ((M i).edges.card : ℝ) ≤
      (Fintype.card P : ℝ) +
        (1 / 2 : ℝ) * (Fintype.card P : ℝ) * Real.logb 2 (Fintype.card P : ℝ) := by
  classical
  let isSing (i : ι) (e : Finset P) : Prop :=
    ∃ u ∈ e, ∀ j : ι, coordCoeff C j u = if i = j then 1 else 0
  let singEdges (i : ι) : Finset (Finset P) := (M i).edges.filter (isSing i)
  let pairEdges (i : ι) : Finset (Finset P) := (M i).edges.filter fun e => ¬ isSing i e
  have hsplit (i : ι) : (M i).edges.card = (singEdges i).card + (pairEdges i).card :=
    (Finset.card_filter_add_card_filter_not (isSing i)).symm
  have hsing_le : ∑ i : ι, (singEdges i).card ≤ Fintype.card P := sum_card_singEdges_le M
  have hpair_spec (i : ι) {e : Finset P} (he : e ∈ pairEdges i) :
      ∃ u v : P, u ≠ v ∧ e = {u, v} ∧
        ∀ j : ι, coordCoeff C j u + coordCoeff C j v = if i = j then 1 else 0 := by
    rcases Finset.mem_filter.mp he with ⟨heM, hns⟩
    exact (edge_singleton_or_pair_of_isXorLinear hC (M i) (hη i) heM).resolve_left hns
  let toSym2 (i : ι) (e : {x // x ∈ pairEdges i}) : Sym2 P :=
    s((hpair_spec i e.property).choose, (hpair_spec i e.property).choose_spec.choose)
  have htoSym2_toFinset (i : ι) (e : {x // x ∈ pairEdges i}) : (toSym2 i e).toFinset = e.val := by
    rw [(hpair_spec i e.property).choose_spec.choose_spec.2.1]
    ext w
    simp [toSym2]
  let sym2Match (i : ι) : Finset (Sym2 P) := (pairEdges i).attach.image (toSym2 i)
  have hsym2_card (i : ι) : (pairEdges i).card = (sym2Match i).card := by
    rw [← Finset.card_attach]
    refine (Finset.card_image_of_injective _ fun a b hab => Subtype.ext ?_).symm
    rw [← htoSym2_toFinset i a, ← htoSym2_toFinset i b, hab]
  have hsym2_match (i : ι) : IsSym2Matching (sym2Match i) := by
    refine ⟨fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ hne w ⟨hw₁, hw₂⟩ => ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
      rcases (hpair_spec i e.property).choose_spec.choose_spec with ⟨huv, _, _⟩
      simpa [toSym2, Sym2.mk_isDiag_iff] using huv
    · rcases Finset.mem_image.mp hs₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨e₂, _, rfl⟩
      have hene : e₁.val ≠ e₂.val := fun heq => hne (congrArg (toSym2 i) (Subtype.ext heq))
      exact Finset.disjoint_left.mp
        ((M i).pairwiseDisjoint (Finset.mem_filter.mp e₁.property).1
          (Finset.mem_filter.mp e₂.property).1 hene)
        (htoSym2_toFinset i e₁ ▸ Sym2.mem_toFinset.mpr hw₁)
        (htoSym2_toFinset i e₂ ▸ Sym2.mem_toFinset.mpr hw₂)
  have hsym2_cut : ∀ i j u v, s(u, v) ∈ sym2Match i →
      coordCoeff C j u + coordCoeff C j v = if i = j then 1 else 0 := by
    intro i j u v hs
    rcases Finset.mem_image.mp hs with ⟨e, _, hse⟩
    have hcut' := (hpair_spec i e.property).choose_spec.choose_spec.2.2 j
    rcases Sym2.eq_iff.mp hse.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcut'
    · rwa [add_comm]
  have hgkst := gkst_matching_cut sym2Match (coordCoeff C) hsym2_match hsym2_cut
  have hsplit_sum : ∑ i : ι, ((M i).edges.card : ℝ) =
      (∑ i : ι, ((singEdges i).card : ℝ)) + ∑ i : ι, ((sym2Match i).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hsplit i, hsym2_card i, Nat.cast_add]
  have hsing_real : ∑ i : ι, ((singEdges i).card : ℝ) ≤ (Fintype.card P : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hsing_le
  linarith

/-- **Exponential blocklength bound from 2-query decoding matchings of an `𝔽₂`-linear code**
([GoldreichKarloffSchulmanTrevisan2006]): if each message bit `i : ι` admits a 2-query decoding
matching of size at least `α |P|` with any positive advantage `η i > 0`, then
`2 ^ (2 (α |ι| - 1)) ≤ |P|`. -/
theorem DecodingMatching.two_rpow_le_card_of_isXorLinear [Fintype ι] [DecidableEq ι] [Fintype P]
    [Nonempty P] {C : (ι → Bool) → P → Bool} (hC : IsXorLinear C) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (M : ∀ i, DecodingMatching C i 2 (η i)) {α : ℝ}
    (hM : ∀ i, α * Fintype.card P ≤ (M i).edges.card) :
    (2 : ℝ) ^ (2 * (α * Fintype.card ι - 1)) ≤ Fintype.card P := by
  have hP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hlow : (Fintype.card ι : ℝ) * (α * Fintype.card P) ≤
      ∑ i : ι, ((M i).edges.card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM i
  have hup := DecodingMatching.sum_card_le_of_isXorLinear hC hη M
  have hmul : 2 * (α * Fintype.card ι - 1) ≤ Real.logb 2 (Fintype.card P : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hP
  exact (Real.le_logb_iff_rpow_le one_lt_two hP).mp hmul

/-- **Exponential lower bound for `(2, c, ε)` smooth decoders of `𝔽₂`-linear codes**
([GoldreichKarloffSchulmanTrevisan2006]): `2 ^ (ε / c · |ι| - 2) ≤ |P|`. -/
theorem IsSmoothDecoder.two_rpow_le_card_of_isXorLinear [Fintype ι] [Fintype P] [DecidableEq P]
    [Nonempty P] {C : (ι → Bool) → P → Bool} {c ε : ℝ} {A : LocalDecoder ι P Bool}
    (hA : IsSmoothDecoder C 2 c ε A) (hC : IsXorLinear C) (hc : 0 < c) (hε : 0 < ε) :
    (2 : ℝ) ^ (ε / c * Fintype.card ι - 2) ≤ Fintype.card P := by
  classical
  choose M hM using hA.exists_decodingMatching hε
  have hbound : ∀ i, ε / (2 * c) * Fintype.card P ≤ (M i).edges.card := fun i => by
    rw [div_mul_eq_mul_div, div_le_iff₀' (mul_pos two_pos hc)]
    simpa only [Nat.cast_ofNat] using hM i
  have hexp : 2 * (ε / (2 * c) * Fintype.card ι - 1) = ε / c * Fintype.card ι - 2 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  exact hexp ▸ DecodingMatching.two_rpow_le_card_of_isXorLinear hC (fun _ => half_pos hε) M hbound

/-- **Exponential lower bound for `(2, c, ε)` smooth `𝔽₂`-linear codes**
([GoldreichKarloffSchulmanTrevisan2006]): `2 ^ (ε / c · |ι| - 2) ≤ |P|`. -/
theorem IsSmoothCode.two_rpow_le_card_of_isXorLinear [Fintype ι] [Fintype P] [DecidableEq P]
    [Nonempty P] {C : (ι → Bool) → P → Bool} {c ε : ℝ} (hS : IsSmoothCode C 2 c ε)
    (hC : IsXorLinear C) (hc : 0 < c) (hε : 0 < ε) :
    (2 : ℝ) ^ (ε / c * Fintype.card ι - 2) ≤ Fintype.card P := by
  obtain ⟨A, hA⟩ := isSmoothCode_iff.mp hS
  exact hA.two_rpow_le_card_of_isXorLinear hC hc hε

/-- **Exponential lower bound for non-adaptive 2-query `𝔽₂`-linear locally decodable codes**
([GoldreichKarloffSchulmanTrevisan2006]): `2 ^ (δ ε / 2 · |ι| - 2) ≤ |P|`. -/
theorem IsLocalDecoder.two_rpow_le_card_of_nonadaptivePlan_isXorLinear [Fintype ι] [Fintype P]
    [Nonempty P] {C : (ι → Bool) → P → Bool} {δ ε : ℝ}
    {planLaw : ι → ProbComp (NonadaptivePlan P Bool 2)}
    (hA : IsLocalDecoder C 2 δ ε fun i => nonadaptivePlan (planLaw i))
    (hC : IsXorLinear C) (hδ : 0 < δ) (hε : 0 < ε) :
    (2 : ℝ) ^ (δ * ε / 2 * Fintype.card ι - 2) ≤ Fintype.card P := by
  classical
  choose M hM using hA.exists_decodingMatching_of_nonadaptivePlan hδ hε
  have hbound : ∀ i, δ * ε / 4 * Fintype.card P ≤ (M i).edges.card := fun i => by
    have hi := hM i; norm_num at hi; linarith
  have hexp : 2 * (δ * ε / 4 * Fintype.card ι - 1) = δ * ε / 2 * Fintype.card ι - 2 := by ring
  exact hexp ▸ DecodingMatching.two_rpow_le_card_of_isXorLinear hC (fun _ => half_pos hε) M hbound

/-- **Exponential lower bound for arbitrary (possibly adaptive) 2-query `𝔽₂`-linear local
decoders** ([GoldreichKarloffSchulmanTrevisan2006]): `2 ^ (δ ε / 4 · |ι| - 2) ≤ |P|`. -/
theorem IsLocalDecoder.two_rpow_le_card_of_isXorLinear [Fintype ι] [Fintype P] [Nonempty P]
    {C : (ι → Bool) → P → Bool} {δ ε : ℝ} {A : LocalDecoder ι P Bool}
    (hA : IsLocalDecoder C 2 δ ε A) (hC : IsXorLinear C) (hδ : 0 < δ) (hε : 0 < ε) :
    (2 : ℝ) ^ (δ * ε / 4 * Fintype.card ι - 2) ≤ Fintype.card P := by
  classical
  choose M hM using hA.exists_decodingMatching hδ hε
  have hη : 0 < ε / (2 * (Fintype.card Bool : ℝ) ^ (2 - 1)) :=
    div_pos hε (mul_pos two_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _))
  have hbound : ∀ i, δ * ε / 8 * Fintype.card P ≤ (M i).edges.card := fun i => by
    have hi := hM i
    norm_num [Fintype.card_bool] at hi
    linarith
  have hexp : 2 * (δ * ε / 8 * Fintype.card ι - 1) = δ * ε / 4 * Fintype.card ι - 2 := by ring
  exact hexp ▸ DecodingMatching.two_rpow_le_card_of_isXorLinear hC (fun _ => hη) M hbound

/-- **Goldreich–Karloff–Schulman–Trevisan exponential lower bound for 2-query `𝔽₂`-linear LDCs**
([GoldreichKarloffSchulmanTrevisan2006]): every (possibly adaptive) `(2, δ, ε)` `𝔽₂`-linear binary
locally decodable code `C : (ι → Bool) → P → Bool` has blocklength
`2 ^ (δ ε / 4 · |ι| - 2) ≤ |P|` (with linear dependence on both `δ` and `ε` and no
minimum-dimension threshold). -/
theorem IsLocallyDecodable.two_rpow_le_card_of_isXorLinear [Fintype ι] [Fintype P] [Nonempty P]
    {C : (ι → Bool) → P → Bool} {δ ε : ℝ} (hLDC : IsLocallyDecodable C 2 δ ε)
    (hC : IsXorLinear C) (hδ : 0 < δ) (hε : 0 < ε) :
    (2 : ℝ) ^ (δ * ε / 4 * Fintype.card ι - 2) ≤ Fintype.card P := by
  obtain ⟨A, hA⟩ := isLocallyDecodable_iff.mp hLDC
  exact hA.two_rpow_le_card_of_isXorLinear hC hδ hε

end Cslib.Code
