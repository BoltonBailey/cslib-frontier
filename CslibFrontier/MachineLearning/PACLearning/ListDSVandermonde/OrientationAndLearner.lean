/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.HypergraphExcess
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Deterministic `L`-List One-Inclusion Orientations and Optimal Learners

Combines the sharp `L`-list one-inclusion hypergraph excess bound (`listOneInclusionExcess_le`),
the capacitated bipartite subgraph theorem
(`Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff`), and Tychonoff
compactness on `V → Finset W` to resolve the multiclass and `L`-list one-inclusion hypergraph
orientation conjecture ([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022];
Charikar and Pabst 2023) over arbitrary (possibly uncountable) domains and label spaces.

## Main results

- `exists_finite_listOneInclusionOrientation` (**Theorem 5**): every finite `C : Finset (ι → β)`
  with `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic `L`-list orientation with
  maximum out-degree at most `d`.
- `exists_transfinite_listOneInclusionOrientation` (**Theorem 6**): Tychonoff compactness lifts
  Theorem 5 to arbitrary (possibly uncountable) `α`, `β`, and `C : ConceptClass α β`.
- `exists_listOneInclusionLearner_leaveOneOut` (**Theorem 7**): deterministic sample-consistent
  `L`-list learner incurring at most `d` leave-one-out mistakes on every `(m + 1)`-tuple.
- `exists_listOneInclusionLearner_expectedError_le` (**Corollary 8**): deterministic `L`-list
  learner achieving expected `L`-list error at most `d / (m + 1)` on every discrete distribution.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [D. Haussler, N. Littlestone, M. K. Warmuth, *Predicting `{0, 1}`-Functions on Randomly Drawn
  Points*][HausslerLittlestoneWarmuth1994]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem expectedError_le_of_leaveOneOut_le {α β : Type*} [DecidableEq β] {d m : ℕ}
    (A : LabeledSample α β m → α → Finset β) (c : α → β)
    (hloo : ∀ (x : Fin (m + 1) → α),
      (Finset.univ.filter fun k : Fin (m + 1) =>
        c (x k) ∉ A (fun j : Fin m =>
          (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d)
    (D : Finset α) (p : α → ℝ) (hp0 : ∀ z ∈ D, 0 ≤ p z) (hp1 : ∑ z ∈ D, p z = 1) :
    discreteExpectedListError D p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  let pred (x : Fin (m + 1) → D) (k : Fin (m + 1)) : Prop :=
    c (x k).val ∈ A (fun j : Fin m =>
      ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
  let err (x : Fin (m + 1) → D) (k : Fin (m + 1)) : ℝ := if pred x k then 0 else 1
  have hexch (k : Fin (m + 1)) :
      ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) * err x k =
      discreteExpectedListError D p A c := by
    let e : (D × (Fin m → D)) ≃ (Fin (m + 1) → D) := Fin.insertNthEquiv (fun _ => D) k
    rw [← Fintype.sum_equiv e (fun q => (∏ i : Fin (m + 1), p (e q i).val) * err (e q) k)
      _ fun _ => rfl, Fintype.sum_prod_type_right]
    unfold discreteExpectedListError
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fin.prod_univ_succAbove _ k]
    simp only [err, pred, e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    by_cases hmem : c z.val ∈ A (fun j : Fin m => ((y j).val, c (y j).val)) z.val <;>
      simp only [hmem, ↓reduceIte, mul_zero, mul_one]
    ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  calc discreteExpectedListError D p A c * ((m : ℝ) + 1)
      = ∑ k : Fin (m + 1), ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) * err x k := by
          simp_rw [hexch]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_comm]
    _ = ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) * ∑ k : Fin (m + 1), err x k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) * (d : ℝ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            ((Finset.sum_congr rfl (g := fun k => if ¬ pred x k then (1 : ℝ) else 0) fun k _ => by
                by_cases h : pred x k <;>
                  simp only [err, h, ↓reduceIte, not_true_eq_false, not_false_eq_true]).trans_le <|
              (Finset.sum_boole (s := Finset.univ)
                (p := fun k : Fin (m + 1) => ¬ pred x k)).trans_le
                (Nat.cast_le.mpr (hloo fun i => (x i).val)))
            (Finset.prod_nonneg fun i _ => hp0 (x i).val (x i).property)
    _ = (d : ℝ) := by
          rw [← Finset.sum_mul, (Fintype.prod_sum fun (_ : Fin (m + 1)) (z : D) => p z.val).symm,
            Finset.prod_eq_one fun _ _ => by rwa [Finset.sum_coe_sort D p], one_mul]

private theorem orientation_hall_condition {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (ι → β)] {L d : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β))
    (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    [∀ i : ι, DecidableEq ({j : ι // j ≠ i} → β)]
    (U : Finset C) :
    let E := Σ i : ι, (C.image (dropCoord i))
    let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
    ∑ _v ∈ U, (Fintype.card ι - d) ≤ ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card := by
  intro E G
  let U' : Finset (ι → β) := U.image Subtype.val
  have hU'sub : U' ⊆ C := fun _ hc => by
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
    exact v.property
  have hU'ds : HasListDSDimLe L d (↑U' : ConceptClass ι β) := fun W ⟨P, hPcube, hPmem⟩ =>
    hC W ⟨P, hPcube, fun f hf =>
      let ⟨c, hcU', hcf⟩ := hPmem f hf
      ⟨c, Finset.mem_coe.mpr (hU'sub (Finset.mem_coe.mp hcU')), hcf⟩⟩
  have hfiltG (i : ι) (u : C.image (dropCoord i)) :
      (U.filter fun v => ((⟨i, u⟩ : E), v) ∈ G) = U.filter fun v : C => dropCoord i v.val = u.val :=
    Finset.filter_congr fun _ _ => by simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard (i : ι) (u : {j : ι // j ≠ i} → β) :
      (U.filter fun v : C => dropCoord i v.val = u).card =
        (U'.filter fun c => dropCoord i c = u).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext c
    simp only [U', Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨v, ⟨hvU, hvu⟩, hvc⟩ => ⟨⟨v, hvU, hvc⟩, hvc ▸ hvu⟩,
      fun ⟨⟨v, hvU, hvc⟩, hcu⟩ => ⟨v, ⟨hvU, hvc.symm ▸ hcu⟩, hvc⟩⟩
  have hsum_sigma (f : ℕ → ℕ) :
      ∑ e : E, f (U.filter fun v => (e, v) ∈ G).card =
        ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
          f (U.filter fun v : C => dropCoord i v.val = u).card := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      simp_rw [hfiltG]
      exact Finset.sum_coe_sort (C.image (dropCoord i))
        fun u => f (U.filter fun v : C => dropCoord i v.val = u).card
  have hsum_split :
      (∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)) +
      (∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card) = Fintype.card ι * U.card := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun e => (U.filter fun v => (e, v) ∈ G).card) fun _ _ => by omega,
      hsum_sigma fun n => n]
    simp_rw [(Finset.card_eq_sum_card_fiberwise
      fun (v : C) _ => Finset.mem_image_of_mem _ v.property).symm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hex_eq :
      ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L) = listOneInclusionExcess L U' := by
    rw [hsum_sigma (· - L), listOneInclusionExcess_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hcard]
    refine (Finset.sum_subset (Finset.image_subset_image hU'sub) fun u _ hnu => ?_).symm
    rw [show (U'.filter fun c => dropCoord i c = u) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun c hcU' hEq =>
        hnu (hEq ▸ Finset.mem_image_of_mem (dropCoord i) hcU')]
    simp only [Finset.card_empty, Nat.zero_sub]
  have hex_le_dU : listOneInclusionExcess L U' ≤ d * U.card := by
    classical
    exact (listOneInclusionExcess_le hL U' hU'ds).trans
      ((Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans_eq
        (by rw [Finset.card_image_of_injective _ Subtype.val_injective]))
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib,
    mul_comm U.card (Fintype.card ι), mul_comm U.card d, ← hex_eq] at *
  set S_ex := ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)
  set S_min := ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card
  omega

/-- **Theorem 5 (Exact Finite Deterministic `L`-List One-Inclusion Orientation):** Every finite
class `C : Finset (ι → β)` with `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic
`L`-list orientation of its one-inclusion hypergraph with maximum out-degree at most `d`. -/
theorem exists_finite_listOneInclusionOrientation {ι β : Type*} [Fintype ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : Finset (ι → β)) (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    ∃ ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β),
      (∀ i u, (ϕ i u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤ d := by
  classical
  let E := Σ i : ι, (C.image (dropCoord i))
  let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
  let r : C → ℕ := fun _ => Fintype.card ι - d
  obtain ⟨M, hMG, hMdegE, hMdegV⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff G (fun _ => L) r).mpr
      fun U => orientation_hall_condition hL C hC U
  let ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β) := fun i u =>
    if h : u ∈ C.image (dropCoord i) then
      (M.filter fun p => p.1 = ⟨i, ⟨u, h⟩⟩).image fun p => p.2.val i
    else ∅
  refine ⟨ϕ, fun i u => by
    dsimp only [ϕ]
    split_ifs with hu
    · exact Finset.card_image_le.trans (hMdegE ⟨i, ⟨u, hu⟩⟩)
    · simp only [Finset.card_empty, Nat.zero_le], fun c hcC => ?_⟩
  let v : C := ⟨c, hcC⟩
  let saved : Finset ι := Finset.univ.filter fun i : ι =>
    (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v) ∈ M
  have hsaved_card : saved.card = Fintype.card ι - d := (Finset.card_bij
      (fun i _ => (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v))
      (fun _ hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
      (fun _ _ _ _ h => congrArg (fun p : E × C => p.1.1) h) fun ⟨⟨i, u⟩, v'⟩ hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpM, rfl⟩
        have hpEq : (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩ : E) = ⟨i, u⟩ :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext (Finset.mem_filter.mp (hMG hpM)).2))
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq ▸ hpM⟩, Prod.ext hpEq rfl⟩).trans
      (hMdegV v)
  have hle_univ :
      saved.card + (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤
        Fintype.card ι := by
    refine (Finset.card_union_of_disjoint ?_).symm.trans_le (Finset.card_le_univ _)
    refine Finset.disjoint_left.mpr fun i hiS hiM => (Finset.mem_filter.mp hiM).2 ?_
    have hu : dropCoord i c ∈ C.image (dropCoord i) := Finset.mem_image_of_mem _ hcC
    simp only [ϕ, hu, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(⟨i, ⟨dropCoord i c, hu⟩⟩, v),
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2, rfl⟩, rfl⟩
  omega

private theorem compact_orientation_closed_nonempty {α β : Type*} [DecidableEq α]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α)
    [TopologicalSpace (Finset W)] [DiscreteTopology (Finset W)]
    [∀ x : W, DecidableEq ({y : W // y ≠ x} → β)]
    (U : Finset {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}) :
    let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
    let K : Set (V → Finset W) :=
      {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
    IsClosed K ∧ K.Nonempty := by
  intro V K
  refine ⟨?_, ?_⟩
  · let S : Set (U → Finset W) :=
      {J | (∀ v : U, (Finset.univ \ J v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.attach.filter fun v : U => dropCoord x v.val.val = u ∧ x ∈ J v).card ≤ L)}
    have _discU : DiscreteTopology (U → Finset W) := Pi.discreteTopology
    rw [show K = (fun (I : V → Finset W) (v : U) => I v.val) ⁻¹' S from Set.ext fun I => by
      simp only [K, S, Set.mem_ofPred_eq, Set.mem_preimage]
      have hcard_att (x : W) (u : {y : W // y ≠ x} → β) :
          (U.attach.filter fun v : U => dropCoord x v.val.val = u ∧ x ∈ I v.val).card =
            (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card :=
        card_attach_filter U fun v => dropCoord x v.val = u ∧ x ∈ I v
      simp_rw [hcard_att]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun v => h1 v.val v.property, h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun v hv => h1 ⟨v, hv⟩, h2⟩⟩]
    exact (isClosed_discrete S).preimage (continuous_pi fun v => continuous_apply v.val)
  · classical
    let U' : Finset (W → β) := U.image Subtype.val
    obtain ⟨ϕ, hϕcard, hϕout⟩ := exists_finite_listOneInclusionOrientation hL U' fun S hS => by
      simpa only [Finset.card_map] using hC _ <|
        listDSShatters_map_of_embedding ⟨Subtype.val, Subtype.val_injective⟩ (fun _ hu => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨v, _, rfl⟩
          exact v.property) hS
    let I : V → Finset W := fun v =>
      Finset.univ.filter fun x : W => v.val x ∈ ϕ x (dropCoord x v.val)
    refine ⟨I, fun v hvU => by
      rw [show Finset.univ \ I v =
          Finset.univ.filter fun x : W => v.val x ∉ ϕ x (dropCoord x v.val) from Finset.ext fun _ =>
        by simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]]
      exact hϕout v.val (Finset.mem_image_of_mem _ hvU), fun x u => ?_⟩
    let F := U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v
    have hinj : Set.InjOn (fun v : V => v.val x) (F : Set V) := fun v₁ hv₁ v₂ hv₂ hEq =>
      Subtype.ext <| eq_of_eval_eq_of_dropCoord_eq hEq <|
        (Finset.mem_filter.mp hv₁).2.1.trans (Finset.mem_filter.mp hv₂).2.1.symm
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card fun _ hy => by
      rcases Finset.mem_image.mp hy with ⟨v, hvF, rfl⟩
      rcases Finset.mem_filter.mp hvF with ⟨_, hdrop, hxI⟩
      simpa only [hdrop] using (Finset.mem_filter.mp hxI).2).trans (hϕcard x u)

/-- **Theorem 6 (Transfinite `L`-List One-Inclusion Orientation via Tychonoff Compactness):**
For arbitrary (possibly uncountable) domain `α` and label space `β`, `L ≥ 1`, any concept class
`C : ConceptClass α β` with `HasListDSDimLe L d C`, and any finite `W : Finset α`, there exists a
deterministic `L`-list orientation on `W` incurring at most `d` leave-one-out mistakes on every
`c ∈ C`. -/
theorem exists_transfinite_listOneInclusionOrientation {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α) :
    ∃ ϕ : (x : W) → (({y : W // y ≠ x} → β) → Finset β),
      (∀ x u, (ϕ x u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun x : W =>
        c x.val ∉ ϕ x (fun y => c y.val.val)).card ≤ d := by
  classical
  let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
  let _topFinsetW : TopologicalSpace (Finset W) := ⊥
  have _discFinsetW : DiscreteTopology (Finset W) := ⟨rfl⟩
  have _compFinsetW : CompactSpace (Finset W) := Finite.compactSpace
  let K (U : Finset V) : Set (V → Finset W) :=
    {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
      (∀ (x : W) (u : {y : W // y ≠ x} → β),
        (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
  have hK_cl_ne := compact_orientation_closed_nonempty hL C hC W
  have hK_mono {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) : K U₂ ⊆ K U₁ := fun _ hI =>
    ⟨fun v hv => hI.1 v (hsub hv), fun x u =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hI.2 x u)⟩
  obtain ⟨I, hI⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K (fun U₁ U₂ => ⟨U₁ ∪ U₂, hK_mono Finset.subset_union_left, hK_mono Finset.subset_union_right⟩)
    (fun U => (hK_cl_ne U).2) (fun U => (hK_cl_ne U).1.isCompact) (fun U => (hK_cl_ne U).1)
  have hI_mem : ∀ U : Finset V, I ∈ K U := Set.mem_iInter.mp hI
  have hsaved_fin (x : W) (u : {y : W // y ≠ x} → β) :
      ∃ S : Finset β, S.card ≤ L ∧ ∀ v : V, dropCoord x v.val = u → x ∈ I v → v.val x ∈ S := by
    let T : Set V := {v : V | dropCoord x v.val = u ∧ x ∈ I v}
    have hTfin : T.Finite := by_contra fun hinf => by
      obtain ⟨U, hUT, hUcard⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
      have hle := (hI_mem U).2 x u
      rw [Finset.filter_true_of_mem (p := fun v : V => dropCoord x v.val = u ∧ x ∈ I v)
        fun v hv => hUT hv, hUcard] at hle
      omega
    have hUle : hTfin.toFinset.card ≤ L := by
      have hle := (hI_mem hTfin.toFinset).2 x u
      rwa [Finset.filter_true_of_mem (p := fun v : V => dropCoord x v.val = u ∧ x ∈ I v)
        fun v hv => hTfin.mem_toFinset.mp hv] at hle
    exact ⟨hTfin.toFinset.image fun v => v.val x, Finset.card_image_le.trans hUle,
      fun v hdrop hxI => Finset.mem_image_of_mem _ (hTfin.mem_toFinset.mpr ⟨hdrop, hxI⟩)⟩
  choose ϕ hϕcard hϕcov using hsaved_fin
  refine ⟨ϕ, hϕcard, fun c hcC => ?_⟩
  let v : V := ⟨fun x : W => c x.val, ⟨c, hcC, fun _ => rfl⟩⟩
  refine (Finset.card_le_card fun x hx => ?_).trans ((hI_mem {v}).1 v (Finset.mem_singleton_self v))
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxI =>
    (Finset.mem_filter.mp hx).2 (hϕcov x (fun y => c y.val.val) v rfl hxI)⟩

private noncomputable def orientToLearner {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β)) :
    LabeledSample α β m → α → Finset β := fun S z =>
  if h : ∃ j : Fin m, (S j).1 = z then {(S h.choose).2}
  else
    let W : Finset α := insert z (Finset.univ.image fun j : Fin m => (S j).1)
    let zW : W := ⟨z, Finset.mem_insert_self z _⟩
    let u : {y : W // y ≠ zW} → β := fun y =>
      if hy : ∃ j : Fin m, (S j).1 = y.val.val then (S hy.choose).2
      else (by
        exfalso
        rcases Finset.mem_insert.mp y.val.property with hEq | hImg
        · exact y.property (Subtype.ext hEq)
        · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
          exact hy ⟨j, hj⟩)
    ϕ W zW u

private theorem orientToLearner_apply_unseen {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β))
    (c : α → β) (x : Fin (m + 1) → α) (k : Fin (m + 1))
    (hno : ∀ j : Fin m, x (k.succAbove j) ≠ x k) :
    orientToLearner ϕ (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k) =
      ϕ (Finset.univ.image x) ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
        (fun y => c y.val.val) := by
  let W : Finset α := Finset.univ.image x
  have hWeq : insert (x k) (Finset.univ.image fun j : Fin m => x (k.succAbove j)) = W := by
    ext z
    simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim (fun hz => ⟨k, hz.symm⟩) fun ⟨j, hj⟩ => ⟨k.succAbove j, hj⟩,
      fun ⟨i, hi⟩ => ?_⟩
    by_cases hik : i = k
    · exact Or.inl (hi ▸ congrArg x hik)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      exact Or.inr ⟨j, hi⟩
  have hu_eq : ∀ (W' : Finset α) (_ : W' = W) (zW' : W') (_ : zW'.val = x k)
      (u' : {y : W' // y ≠ zW'} → β) (_ : ∀ y, u' y = c y.val.val),
      ϕ W' zW' u' =
        ϕ W ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ (fun y => c y.val.val) := by
    rintro W' rfl zW' hz u' hu'
    obtain rfl : zW' = ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ := Subtype.ext hz
    exact congrArg _ (funext hu')
  simp only [orientToLearner, show ¬ ∃ j : Fin m, (x (k.succAbove j), c (x (k.succAbove j))).1 = x k
    from fun ⟨j, hj⟩ => hno j hj, ↓reduceDIte]
  refine hu_eq _ hWeq _ rfl _ fun y => ?_
  split_ifs with hy
  · exact congrArg c hy.choose_spec
  · rcases Finset.mem_insert.mp y.val.property with hEq | hImg
    · exact (y.property (Subtype.ext hEq)).elim
    · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
      exact (hy ⟨j, hj⟩).elim

/-- **Theorem 7 (Optimal Deterministic `L`-List One-Inclusion Learner):** For arbitrary `α, β`,
`L ≥ 1`, `C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`, there
exists a deterministic `L`-list learner `A` that is consistent on every realizable `m`-sample and
incurs at most `d` leave-one-out mistakes on every `(m + 1)`-tuple of instances (including
repetitions). -/
theorem exists_listOneInclusionLearner_leaveOneOut {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      (∀ c ∈ C, ∀ (x : Fin m → α) (i : Fin m),
        c (x i) ∈ A (fun j => (x j, c (x j))) (x i)) ∧
      (∀ c ∈ C, ∀ (x : Fin (m + 1) → α),
        (Finset.univ.filter fun k : Fin (m + 1) =>
          c (x k) ∉ A (fun j : Fin m =>
            (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d) := by
  classical
  choose ϕ hϕcard hϕout using fun W => exists_transfinite_listOneInclusionOrientation hL C hC W
  let A : LabeledSample α β m → α → Finset β := orientToLearner ϕ
  refine ⟨A, fun S z => by
    dsimp only [A, orientToLearner]
    split_ifs
    · simpa only [Finset.card_singleton] using hL
    · exact hϕcard _ _ _, fun c _ x i => by
    have hex : ∃ j : Fin m, (x j, c (x j)).1 = x i := ⟨i, rfl⟩
    simp only [A, orientToLearner, hex, ↓reduceDIte, Finset.mem_singleton]
    exact (congrArg c hex.choose_spec).symm, fun c hcC x => ?_⟩
  let W : Finset α := Finset.univ.image x
  let badIdx : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) =>
    c (x k) ∉ A (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k)
  have huniq : ∀ k ∈ badIdx, ∀ j : Fin m, x (k.succAbove j) ≠ x k := fun k hk j hEq =>
    (Finset.mem_filter.mp hk).2 <| by
      have hex : ∃ j' : Fin m, (x (k.succAbove j'), c (x (k.succAbove j'))).1 = x k := ⟨j, hEq⟩
      simp only [A, orientToLearner, hex, ↓reduceDIte, Finset.mem_singleton]
      exact (congrArg c hex.choose_spec).symm
  let toW (k : Fin (m + 1)) : W := ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
  have hinj : Set.InjOn toW (badIdx : Set (Fin (m + 1))) :=
      fun k₁ hk₁ k₂ _ hEq => by_contra fun hne => by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    exact huniq k₁ hk₁ j (hj ▸ (congrArg Subtype.val hEq).symm)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card fun _ hw => by
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      orientToLearner_apply_unseen ϕ c x k (huniq k hk) ▸ (Finset.mem_filter.mp hk).2⟩).trans
    (hϕout W c hcC)

/-- **Corollary 8 (Exact Expected `L`-List Error Upper Bound `≤ d / (m + 1)`):** For arbitrary
`α, β`, `L ≥ 1`, `C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`,
there exists a deterministic `L`-list learner `A` whose expected `L`-list error is at most
`d / (m + 1)` for every target `c ∈ C` and every discrete probability distribution `(D, p)`. -/
theorem exists_listOneInclusionLearner_expectedError_le {α β : Type*}
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      ∀ c ∈ C, ∀ (D : Finset α) (p : α → ℝ),
        (∀ z ∈ D, 0 ≤ p z) → (∑ z ∈ D, p z = 1) →
        discreteExpectedListError D p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  obtain ⟨A, hAcard, _, hAloo⟩ := exists_listOneInclusionLearner_leaveOneOut hL C hC m
  exact ⟨A, hAcard, fun c hcC D p hp0 hp1 =>
    expectedError_le_of_leaveOneOut_le A c (hAloo c hcC) D p hp0 hp1⟩

end Cslib.MachineLearning.PACLearning
