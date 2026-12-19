/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.Consistency
public import Mathlib.Algebra.Group.Fin.Basic
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Generic Inner Candidate-Pool Distributions, Symmetry Action, and Consistency Predicate

Generic `(seed, B)` candidate-pool distribution `innerPoolDist`, probe-capped consistency
`IsSeedConsistent`, key-permutation/value-shift symmetry `actSeed8Equiv`, equivariant pool
contexts `PoolCtx` (`sdiffPoolCtx`, `segRestPoolCtx`), density and event-probability laws, and
`< m / 2` intersection aggregation ([LiLiangYuZhou2023], Sections 4.2, 4.3, 5, and 8.1).

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.IsSeedConsistent`
* `Cslib.DataStructure.Dictionary.CellProbe.innerPoolDist`
* `Cslib.DataStructure.Dictionary.CellProbe.actSeed8Equiv`
* `Cslib.DataStructure.Dictionary.CellProbe.PoolCtx`
* `Cslib.DataStructure.Dictionary.CellProbe.sdiffPoolCtx`
* `Cslib.DataStructure.Dictionary.CellProbe.segRestPoolCtx`

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.mem_support_innerPoolDist_iff`
* `Cslib.DataStructure.Dictionary.CellProbe.prob_innerPoolDist_eq`
* `Cslib.DataStructure.Dictionary.CellProbe.toReal_innerPoolDist_apply`
* `Cslib.DataStructure.Dictionary.CellProbe.prob_and_expect_innerPoolDist_lt_half_le`
* `Cslib.DataStructure.Dictionary.CellProbe.toReal_innerPoolDist_actSeed8Equiv`
* `Cslib.DataStructure.Dictionary.CellProbe.PoolCtx.nonempty_slice_lt`

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, 5, and 8.1 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary Cslib.Probability
open scoped BigOperators ENNReal

/-- Single-segment probe-capped consistency on `HardKeyValSeed` ([LiLiangYuZhou2023], Definition 4.3
and Section 5.1, adapted with the deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t`). -/
@[expose] def IsSeedConsistent {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    Prop :=
  ∃ hB : B.card = m,
    IsCappedConsistent D_det (n + 3 * t₀) (D_det.runSeq (s.ops.take (n + 3 * t₀))).2 γ m t
      (elemSlice n 3 s.ops t₀ (t₀ + m)) (s.candidateOps t₀ m ht₀ B hB)

open Classical in
/-- Joint `(seed, B)` distribution drawing `s` uniformly from `HardKeyValSeed U V n` and `B`
uniformly from a nonempty candidate pool `F s`. -/
noncomputable def innerPoolDist {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  (PMF.uniformOfFintype (HardKeyValSeed U V n)).bind fun s =>
    letI : Nonempty ↥(F s) := (hne s).to_subtype
    (PMF.uniformOfFintype ↥(F s)).map fun B => (s, B.val)

/-- A seed and candidate occur in the pool distribution exactly when the candidate belongs
to that seed's pool. -/
theorem mem_support_innerPoolDist_iff {U V n : ℕ} {hU : 2 * n ≤ U} {hV : 1 ≤ V}
    {F : HardKeyValSeed U V n → Finset (Finset (Fin U))} {hne : ∀ s, (F s).Nonempty}
    {sb : HardKeyValSeed U V n × Finset (Fin U)} :
    sb ∈ (innerPoolDist hU hV F hne).support ↔ sb.2 ∈ F sb.1 := by
  classical
  rcases sb with ⟨s, B⟩
  simp [innerPoolDist, Subtype.exists]

open Classical in
/-- Event probability under `innerPoolDist` when every pool `F s` has constant cardinality `C`. -/
theorem prob_innerPoolDist_eq {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) {C : ℕ}
    (hC : ∀ s, (F s).card = C) (hne : ∀ s, (F s).Nonempty)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (((innerPoolDist hU hV F hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal =
      (C : ℝ)⁻¹ * ∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F s).filter (ev s)).card : ℝ) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, _root_.PMF.map_bind, PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [_root_.PMF.map_comp, PMF.map_apply_toReal]
  simp only [PMF.uniformOfFintype_apply_toReal, Fintype.card_coe, hC s, true_eq_decide_iff,
    Function.comp_def]
  rw [Finset.sum_coe_sort (F s) fun B => if ev s B then (C : ℝ)⁻¹ else 0, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- Pointwise probability mass of `innerPoolDist` at `(s, B)`. -/
theorem toReal_innerPoolDist_apply {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ((innerPoolDist hU hV F hne) (s, B)).toReal =
      if B ∈ F s then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / ((F s).card : ℝ)
      else 0 := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, PMF.bind_apply_toReal, Finset.sum_eq_single s (fun s' _ hs' => by
    have : Nonempty ↥(F s') := (hne s').to_subtype
    simp [Ne.symm hs']) (by simp)]
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [PMF.map_apply_toReal]
  split_ifs with hB
  · rw [Finset.sum_eq_single ⟨B, hB⟩
      (fun b _ hb => by simp [show B ≠ b.val from fun h => hb (Subtype.ext h.symm)]) (by simp)]
    simp [div_eq_mul_inv]
  · rw [Finset.sum_eq_zero fun b _ => by simp [show B ≠ b.val from fun h => hB (h ▸ b.property)],
      mul_zero]

open Classical in
/-- Generic `< m / 2` intersection aggregation over `innerPoolDist`: if an event `ev` has
probability at most `Bnd` on every fixed-intersection slice `|A ∩ B| = g` (`g < m / 2`) of
`(pool s).powersetCard m` (`(pool s).card = P_size ≥ 2 * m`, `A ⊆ pool s`), then `ev` has
probability at most `Bnd` on the `< m / 2` pool and expected count at most `C(P_size, m) * Bnd`. -/
theorem prob_and_expect_innerPoolDist_lt_half_le {U V n t₀ m P_size : ℕ} {Bnd : ℝ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (ht₀ : t₀ + m ≤ n)
    (hP_ge : 2 * m ≤ P_size) (hBnd_nn : 0 ≤ Bnd)
    (pool : HardKeyValSeed U V n → Finset (Fin U))
    (hcard_pool : ∀ s, (pool s).card = P_size)
    (hA_pool : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop)
    (hprob_eq : ∀ g (_hg : g < m / 2)
      (hne_g : ∀ s, (((pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty),
      (((innerPoolDist hU hV
        (fun s => ((pool s).powersetCard m).filter
          fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne_g).map
          fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist hU hV F_lt hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd ∧
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (P_size.choose m : ℝ) * Bnd := by
  dsimp only
  intro hne
  let s₀ : HardKeyValSeed U V n := ⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨s₀⟩
  set F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
  let Fg (g : ℕ) (s : HardKeyValSeed U V n) :=
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  let cg (g : ℕ) := m.choose g * (P_size - m).choose (m - g)
  have hFg_card (g : ℕ) (s : HardKeyValSeed U V n) : (Fg g s).card = cg g := by
    rw [card_inter_filter_powersetCard (hA_pool s) (card_insertedSet s ht₀), hcard_pool]
  have hcard_filter (P : Finset (Fin U) → Prop) (s : HardKeyValSeed U V n) :
      ((F_lt s).filter P).card = ∑ g ∈ Finset.range (m / 2), ((Fg g s).filter P).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun B => (s.insertedSet t₀ m ht₀ ∩ B).card)
      (t := Finset.range (m / 2))
      fun B hB => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2]
    refine Finset.sum_congr rfl fun g hg => congrArg Finset.card <| Finset.ext fun B => ?_
    simp only [Fg, Finset.mem_filter, Finset.mem_range] at hg ⊢
    exact ⟨fun ⟨⟨⟨hB, _⟩, hP⟩, heq⟩ => ⟨⟨hB, heq⟩, hP⟩,
      fun ⟨⟨hB, heq⟩, hP⟩ => ⟨⟨⟨hB, heq ▸ hg⟩, hP⟩, heq⟩⟩
  let clt := ∑ g ∈ Finset.range (m / 2), cg g
  have hcard_Flt (s : HardKeyValSeed U V n) : (F_lt s).card = clt := by
    simpa [hFg_card, clt] using hcard_filter (fun _ => True) s
  have hclt_le : (clt : ℝ) ≤ (P_size.choose m : ℝ) := by
    rw [← hcard_Flt s₀]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powersetCard, hcard_pool])
  have hexp_lt : (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      (((F_lt s).filter (ev s)).card : ℝ)) ≤ (clt : ℝ) * Bnd := by
    simp_rw [hcard_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun g => (cg g : ℝ) * Bnd) fun g hg => ?_).trans_eq <| by
      rw [← Finset.sum_mul]
      simp [clt]
    have hg_lt : g < m / 2 := Finset.mem_range.mp hg
    have hne_g (s : HardKeyValSeed U V n) : (Fg g s).Nonempty :=
      Finset.card_pos.mp (hFg_card g s ▸ mul_pos (Nat.choose_pos (by omega))
        (Nat.choose_pos (by omega)))
    have h1 := hprob_eq g hg_lt hne_g
    rw [prob_innerPoolDist_eq hU hV (Fg g) (hFg_card g) hne_g] at h1
    exact (inv_mul_le_iff₀
      (hFg_card g s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne_g s₀)))).mp h1
  refine ⟨?_, hexp_lt.trans (mul_le_mul_of_nonneg_right hclt_le hBnd_nn)⟩
  rw [prob_innerPoolDist_eq hU hV F_lt hcard_Flt hne]
  exact (inv_mul_le_iff₀
    (hcard_Flt s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne s₀)))).mpr hexp_lt

/-! ### Seed symmetry action and equivariant pool contexts -/

/-- Seed equivalence permuting keys by `τ` and shifting values by `δ`. -/
@[expose] def actSeed8Equiv {U V n : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V) :
    HardKeyValSeed U V n ≃ HardKeyValSeed U V n where
  toFun s :=
    { keys := s.keys.trans τ.toEmbedding
      kv := fun u => s.kv (τ.symm u) + δ u
      delPerm := s.delPerm }
  invFun s :=
    { keys := s.keys.trans τ.symm.toEmbedding
      kv := fun u => s.kv (τ u) - δ (τ u)
      delPerm := s.delPerm }
  left_inv s := by
    cases s
    exact HardKeyValSeed.ext (Function.Embedding.ext fun _ => Equiv.symm_apply_apply τ _)
      (funext fun _ => by simp) rfl
  right_inv s := by
    cases s
    exact HardKeyValSeed.ext (Function.Embedding.ext fun _ => Equiv.apply_symm_apply τ _)
      (funext fun _ => by simp) rfl

/-- `actSeed8Equiv τ δ` post-composes `segInsertedKeys` with `τ`. -/
theorem actSeed8Equiv_segInserted {U V n t₀ r : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (hr : t₀ + r ≤ n) :
    segInsertedKeys (actSeed8Equiv τ δ s).keys t₀ r hr =
      (segInsertedKeys s.keys t₀ r hr).trans τ.toEmbedding :=
  Function.Embedding.ext fun _ => by simp [actSeed8Equiv]

/-- `actSeed8Equiv τ δ` post-composes `segDeletedKeys` with `τ`. -/
theorem actSeed8Equiv_segDeleted {U V n t₀ m : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (ht₀ : t₀ + m ≤ n) :
    segDeletedKeys (actSeed8Equiv τ δ s).keys (actSeed8Equiv τ δ s).delPerm t₀ m ht₀ =
      (segDeletedKeys s.keys s.delPerm t₀ m ht₀).trans τ.toEmbedding :=
  Function.Embedding.ext fun _ => by simp [actSeed8Equiv]

/-- `actSeed8Equiv τ δ` maps `activeKeys` by `τ`. -/
theorem actSeed8Equiv_activeKeys {U V n : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (t₀ : ℕ) (ht : t₀ ≤ n) :
    (actSeed8Equiv τ δ s).activeKeys t₀ ht = (s.activeKeys t₀ ht).map τ.toEmbedding := by
  rw [HardKeyValSeed.activeKeys, HardKeyValSeed.activeKeys, Finset.map_map]
  congr 1
  ext k
  simp [HardKeyValSeed.permKeyEmb, actSeed8Equiv]

/-- `actSeed8Equiv τ δ` maps `insertedSet` by `τ`. -/
theorem actSeed8Equiv_insertedSet {U V n : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (t₀ r : ℕ) (hr : t₀ + r ≤ n) :
    (actSeed8Equiv τ δ s).insertedSet t₀ r hr = (s.insertedSet t₀ r hr).map τ.toEmbedding := by
  rw [HardKeyValSeed.insertedSet, actSeed8Equiv_segInserted, Finset.map_eq_image,
    HardKeyValSeed.insertedSet, Finset.image_image]
  rfl

/-- `actSeed8Equiv τ δ` maps the deleted key set by `τ`. -/
theorem actSeed8Equiv_deletedSet {U V n : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) :
    Finset.univ.image (segDeletedKeys (actSeed8Equiv τ δ s).keys (actSeed8Equiv τ δ s).delPerm
        t₀ m ht₀) =
      (Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).map τ.toEmbedding := by
  rw [actSeed8Equiv_segDeleted, Finset.map_eq_image, Finset.image_image]
  rfl

/-- Symmetry-closed candidate pool context shared by the Section 5 and Section 8.1 inner games. -/
structure PoolCtx (U V n t₀ m g P_size : ℕ) (ht₀ : t₀ + m ≤ n) where
  /-- Seed-indexed candidate pool of unused keys of cardinality `P_size`. -/
  pool : HardKeyValSeed U V n → Finset (Fin U)
  /-- Every seed's pool has constant cardinality `P_size`. -/
  hcard : ∀ s, (pool s).card = P_size
  /-- The segment's inserted key set lies inside the pool. -/
  hA : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s
  /-- The pool is disjoint from the active key set at round `t₀`. -/
  hdisj : ∀ s, Disjoint (pool s) (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀))
  /-- Equivariance of the pool under `actSeed8Equiv`. -/
  hact : ∀ [NeZero V] (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V) s,
    pool (actSeed8Equiv τ δ s) = (pool s).map τ.toEmbedding
  /-- Family of `m`-element subsets of `pool s` meeting `insertedSet` in `g` keys. -/
  Fg : HardKeyValSeed U V n → Finset (Finset (Fin U))
  /-- Slice characterization of `Fg`. -/
  hFg : ∀ s, Fg s = ((pool s).powersetCard m).filter fun B =>
    (s.insertedSet t₀ m ht₀ ∩ B).card = g
  /-- Nonemptiness of every seed's slice `Fg s`. -/
  hne : ∀ s, (Fg s).Nonempty

open Classical in
/-- Invariance of `innerPoolDist` pointwise mass under `actSeed8Equiv` for any `PoolCtx`. -/
theorem toReal_innerPoolDist_actSeed8Equiv {U V n t₀ m g P_size : ℕ} [NeZero V]
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) {ht₀ : t₀ + m ≤ n} (ctx : PoolCtx U V n t₀ m g P_size ht₀)
    (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    (innerPoolDist hU hV ctx.Fg ctx.hne (actSeed8Equiv τ δ s, B.map τ.toEmbedding)).toReal =
      (innerPoolDist hU hV ctx.Fg ctx.hne (s, B)).toReal := by
  have hFg_card (s' : HardKeyValSeed U V n) :
      (ctx.Fg s').card = m.choose g * (P_size - m).choose (m - g) := by
    rw [ctx.hFg s', card_inter_filter_powersetCard (ctx.hA s') (card_insertedSet s' ht₀),
      ctx.hcard s']
  have hmem_iff : B.map τ.toEmbedding ∈ ctx.Fg (actSeed8Equiv τ δ s) ↔ B ∈ ctx.Fg s := by
    rw [ctx.hFg, ctx.hFg, ctx.hact τ δ s, actSeed8Equiv_insertedSet]
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map,
      ← Finset.map_inter, Finset.map_subset_map]
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨s⟩
  simp only [toReal_innerPoolDist_apply, PMF.uniformOfFintype_apply_toReal, hFg_card, hmem_iff]

open Classical in
/-- Any `g = 0` pool context witnesses nonemptiness of the `< m / 2` intersection slice when
`2 ≤ m`. -/
theorem PoolCtx.nonempty_slice_lt {U V n t₀ m P : ℕ} {ht₀ : t₀ + m ≤ n}
    (ctx0 : PoolCtx U V n t₀ m 0 P ht₀) (hm : 2 ≤ m) (s : HardKeyValSeed U V n) :
    (((ctx0.pool s).powersetCard m).filter
      fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).Nonempty := by
  obtain ⟨B, hB⟩ := ctx0.hne s
  rw [ctx0.hFg] at hB
  obtain ⟨hBm, hB0⟩ := Finset.mem_filter.mp hB
  exact ⟨B, Finset.mem_filter.mpr ⟨hBm, by omega⟩⟩

open Classical in
/-- Equivariant `PoolCtx` for the complement pool `Finset.univ \ s.activeKeys t₀`
of size `U - n`. -/
@[expose] noncomputable def sdiffPoolCtx {U V n : ℕ} (t₀ m g : ℕ) (ht₀ : t₀ + m ≤ n)
    (hg : g ≤ m) (hU : n + (2 * m - g) ≤ U) : PoolCtx U V n t₀ m g (U - n) ht₀ where
  pool s := Finset.univ \ s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
  hcard s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_activeKeys s _]
  hA s := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, disjoint_insertedSet_activeKeys s ht₀⟩
  hdisj _ := Finset.sdiff_disjoint
  hact τ _ s := by simp [actSeed8Equiv_activeKeys, Finset.map_sdiff]
  Fg s := ((Finset.univ \ s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)).powersetCard m).filter
    fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  hFg _ := rfl
  hne s := by
    rw [← Finset.card_pos, card_inter_filter_powersetCard
      (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, disjoint_insertedSet_activeKeys s ht₀⟩)
      (card_insertedSet s ht₀), Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_activeKeys s _]
    exact mul_pos (Nat.choose_pos hg) (Nat.choose_pos (by omega))

open Classical in
/-- Equivariant `PoolCtx` for the remaining segment-inserted pool `s.insertedSet t₀ r_rest`
of size `r_rest`. -/
@[expose] noncomputable def segRestPoolCtx {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hrest : t₀ + r_rest ≤ n) (hg : g ≤ m) (hrest_ge : 2 * m - g ≤ r_rest) :
    PoolCtx U V n t₀ m g r_rest (by omega) where
  pool s := s.insertedSet t₀ r_rest hrest
  hcard s := card_insertedSet s hrest
  hA s _ hu := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr
      ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by simp [segInsertedKeys_apply]⟩
  hdisj s := disjoint_insertedSet_activeKeys s hrest
  hact τ δ s := actSeed8Equiv_insertedSet τ δ s t₀ r_rest hrest
  Fg s := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
    (s.insertedSet t₀ m (by omega) ∩ B).card = g
  hFg _ := rfl
  hne s := by
    rw [← Finset.card_pos, card_inter_filter_powersetCard (fun _ hu => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_image.mpr
          ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by simp [segInsertedKeys_apply]⟩)
      (card_insertedSet s _), card_insertedSet s hrest]
    exact mul_pos (Nat.choose_pos hg) (Nat.choose_pos (by omega))

end Cslib.DataStructure.Dictionary.CellProbe
