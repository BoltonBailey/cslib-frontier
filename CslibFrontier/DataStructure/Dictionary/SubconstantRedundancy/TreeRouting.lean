/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.NodeSeeds

/-!
# Sentinel Padding and Bijective Multi-Level Coordinate Routing

This file formalizes the sentinel-padded key space (`Section 4, Footnote 5`, PDF p. 12 / printed
p. 11; `Section 5`, PDF p. 26 / printed p. 25), forest node ancestry, and bijective level-by-level
`(node, id, quot)` coordinate pipeline (`Sections 5.1 & 5.4`, PDF pp. 27, 32 / printed pp. 26, 31)
for the subconstant-redundancy dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and
Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key* ([LiLiangYuZhou2024]).

## Main definitions

* `TreeSchedule.embedReal`, `TreeSchedule.sentinelKey`, `TreeSchedule.PaddedDict`: external and
  sentinel key embeddings into `Fin paddedUniv`.
* `TreeSchedule.childNodeEquiv`, `TreeSchedule.parentNode`, `TreeSchedule.ancestorAt`,
  `TreeSchedule.InSubtree`: forest node indexing, ancestor projections, and subtree membership.
* `TreeSchedule.LevelCoord`, `TreeSchedule.SeedAssignment`: level-`ℓ` routed `(node, id, quot)`
  coordinates and per-node hash seed assignments `g_u` across `0 ≤ ℓ ≤ depth`, with bijections
  `levelCoordEquiv` and `stepCoordEquiv`.

## Main results

* `TreeSchedule.SeedAssignment.primCoordAt_congr_ancestors`,
  `TreeSchedule.SeedAssignment.quotAt_congr_ancestors`,
  `TreeSchedule.SeedAssignment.activeAt_congr_ancestors`: strict-ancestor-only dependence of
  routed primitive IDs, quotients, and active key sets at level `ℓ` (`Section 5.5`).
* `TreeSchedule.SeedAssignment.activeAt_erase`,
  `TreeSchedule.SeedAssignment.activeAt_insert`: exact characterizations of `activeAt` under
  single-key `erase` and `insert`.
* `TreeSchedule.SeedAssignment.card_activeAt_one_eq_bucketLoad`,
  `TreeSchedule.SeedAssignment.card_activeAt_succ_succ_eq_bucketLoad`: level-`1` and
  level-`k + 2` active key counts equal parent-router bucket loads.
* `TreeSchedule.SeedAssignment.ancestorsGood_of_subtree_and_base`: strict-ancestor goodness inside
  a subtree given subtree-local goodness and agreement with a good base assignment outside.
* `TreeSchedule.SeedAssignment.injOn_primCoordAt_of_ancestorsGood`: injectivity of primary
  coordinates under strict-ancestor goodness, without top-level cardinality bounds.
* `TreeSchedule.SeedAssignment.card_primSetAt_bounds_of_ancestorsGood`: routed primitive-ID set
  cardinality bounds `[nLow ℓ, nHigh ℓ]` from strict-ancestor goodness.
* `TreeSchedule.SeedAssignment.load_bounds_of_allGoodSeeds`,
  `TreeSchedule.SeedAssignment.injOn_idAt_activeAt`,
  `TreeSchedule.SeedAssignment.allGoodSeeds_erase_iff`: load bounds, ID injectivity, and
  single-key deletion characterization of `AllGoodSeeds`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

/-- Fiberwise permutation equivalence `α × β ≃ α × β` via `Equiv.prodShear`. -/
private def fiberPermEquiv {α β : Type*} (perm : α → Equiv.Perm β) : Equiv.Perm (α × β) :=
  Equiv.prodShear (Equiv.refl _) perm

@[simp] private theorem fiberPermEquiv_apply {α β : Type*} (perm : α → Equiv.Perm β) (p : α × β) :
    fiberPermEquiv perm p = (p.1, perm p.1 p.2) := rfl

namespace TreeSchedule

variable (P : TreeSchedule)

instance instSubsingletonFinNumNodesZero : Subsingleton (Fin (P.numNodes 0)) :=
  ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; simp only [numNodes_zero] at *; omega)⟩

/-! ## Section 1: Sentinel-padded key universe and external dictionary correspondence -/

theorem univ_add_cap_le_paddedUniv : P.univ + P.cap ≤ P.paddedUniv := P.univ_le_padded

/-- Embed an external dictionary key `u : Fin P.univ` into `Fin P.paddedUniv`. -/
@[expose] def embedReal (u : Fin P.univ) : Fin P.paddedUniv :=
  ⟨u.val, u.isLt.trans_le ((Nat.le_add_right P.univ P.cap).trans P.univ_le_padded)⟩

/-- Value of an embedded external key `P.embedReal u`. -/
@[simp, scoped grind =]
theorem embedReal_val (u : Fin P.univ) : (P.embedReal u).val = u.val := rfl

theorem embedReal_injective : Function.Injective P.embedReal := fun _ _ h =>
  Fin.ext (by simpa only [embedReal_val] using congrArg Fin.val h)

/-- `i`-th sentinel padding key `P.univ + i` in `Fin P.paddedUniv` (`Section 4, Footnote 5`,
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 12 / printed p. 11). -/
@[expose] def sentinelKey (i : Fin P.cap) : Fin P.paddedUniv :=
  ⟨P.univ + i.val, (Nat.add_lt_add_left i.isLt P.univ).trans_le P.univ_le_padded⟩

/-- Value of a sentinel padding key `P.sentinelKey i`. -/
@[simp, scoped grind =]
theorem sentinelKey_val (i : Fin P.cap) : (P.sentinelKey i).val = P.univ + i.val := rfl

theorem sentinelKey_injective : Function.Injective P.sentinelKey := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (by simpa only [sentinelKey_val] using congrArg Fin.val h))

theorem embedReal_ne_sentinelKey (u : Fin P.univ) (i : Fin P.cap) :
    P.embedReal u ≠ P.sentinelKey i := fun h => by
  have := congrArg Fin.val h
  grind

/-- Internal padded dictionary mapping `Fin P.paddedUniv` to bounded values `Fin P.valBound`. -/
abbrev PaddedDict : Type := Fin P.paddedUniv → Option (Fin P.valBound)

/-- Active key domain `{x : Fin P.paddedUniv | (d x).isSome}` of a `PaddedDict`. -/
@[expose] def paddedDom (d : P.PaddedDict) : Finset (Fin P.paddedUniv) :=
  Finset.univ.filter fun x => (d x).isSome

@[simp, scoped grind =] theorem mem_paddedDom_iff (d : P.PaddedDict) (x : Fin P.paddedUniv) :
    x ∈ P.paddedDom d ↔ (d x).isSome := by simp [paddedDom]

@[simp, scoped grind =] theorem paddedDom_update_some (d : P.PaddedDict) (x : Fin P.paddedUniv)
    (v : Fin P.valBound) :
    P.paddedDom (Function.update d x (some v)) = Insert.insert x (P.paddedDom d) := by
  ext y; by_cases h : y = x <;> simp [h]

@[simp, scoped grind =] theorem paddedDom_update_none (d : P.PaddedDict) (x : Fin P.paddedUniv) :
    P.paddedDom (Function.update d x none) = (P.paddedDom d).erase x := by
  ext y; by_cases h : y = x <;> simp [h]

/-- Correspondence between an internal sentinel-padded dictionary `d`, active sentinel count
`sentCount ≤ P.cap`, and external `dict : Dictionary.State P.univ`. -/
structure MatchesExternal (d : P.PaddedDict) (sentCount : ℕ)
    (dict : Dictionary.State P.univ) : Prop where
  sentCount_le : sentCount ≤ P.cap
  card_lo : P.cap - 1 ≤ (P.paddedDom d).card
  card_hi : (P.paddedDom d).card ≤ P.cap
  real_eq : ∀ u : Fin P.univ, (d (P.embedReal u)).map Fin.val = dict u
  sentinel_eq : ∀ x : Fin P.paddedUniv, P.univ ≤ x.val →
    d x = if x.val < P.univ + sentCount then some ⟨0, P.val_pos⟩ else none

/-- Canonical empty-dictionary padded state containing all `P.cap` sentinel keys with value `0`. -/
@[expose]
def initPaddedDict : P.PaddedDict := fun x =>
  if P.univ ≤ x.val ∧ x.val < P.univ + P.cap then some ⟨0, P.val_pos⟩ else none

theorem paddedDom_eq_disjUnion {d : P.PaddedDict} {sentCount : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sentCount dict) :
    P.paddedDom d =
      (Dictionary.dom dict).map ⟨P.embedReal, P.embedReal_injective⟩ ∪
        ((Finset.range sentCount).attach.map
          ⟨fun i => P.sentinelKey
              ⟨i.val, (Finset.mem_range.mp i.property).trans_le hm.sentCount_le⟩,
            fun _ _ h => Subtype.ext (congrArg Fin.val (P.sentinelKey_injective h))⟩) := by
  ext x
  simp only [mem_paddedDom_iff, mem_union, mem_map, mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_range, Dictionary.dom, mem_filter,
    Finset.mem_univ, Fin.ext_iff, embedReal, sentinelKey]
  by_cases hx : x.val < P.univ
  · have h : (d x).map Fin.val = dict ⟨x, hx⟩ := hm.real_eq ⟨x, hx⟩
    refine ⟨fun hs => .inl ⟨⟨x, hx⟩, by rwa [← h, Option.isSome_map], rfl⟩, ?_⟩
    rintro (⟨a, ha, hax⟩ | ⟨a, -, hax⟩)
    · rwa [show a = ⟨x, hx⟩ from Fin.ext hax, ← h, Option.isSome_map] at ha
    · omega
  · rw [hm.sentinel_eq x (by omega)]
    split_ifs with hlt
    · exact iff_of_true rfl (.inr ⟨x - P.univ, by omega, by omega⟩)
    · refine iff_of_false (by simp) ?_
      rintro (⟨a, -, hax⟩ | ⟨a, ha, hax⟩) <;> omega

theorem card_paddedDom_eq {d : P.PaddedDict} {sentCount : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sentCount dict) :
    (P.paddedDom d).card = (Dictionary.dom dict).card + sentCount := by
  rw [P.paddedDom_eq_disjUnion hm, card_union_of_disjoint]
  · simp [card_map, card_attach, Finset.card_range]
  · simp only [Finset.disjoint_left, mem_map, not_exists, not_and]
    exact fun _ ⟨u, _, hu⟩ i _ hi => P.embedReal_ne_sentinelKey u _ (hu.trans hi.symm)

theorem matchesExternal_valuesBounded {d : P.PaddedDict} {sentCount : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sentCount dict) :
    Dictionary.ValuesBounded P.valBound dict := by
  intro u v hdu
  rw [← hm.real_eq u] at hdu
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hdu
  exact w.isLt

theorem matchesExternal_card_dom_le {d : P.PaddedDict} {sentCount : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sentCount dict) :
    (Dictionary.dom dict).card ≤ P.cap := by
  have hc := P.card_paddedDom_eq hm
  have hhi := hm.card_hi
  omega

theorem paddedDom_initPaddedDict :
    P.paddedDom P.initPaddedDict =
      (Finset.univ : Finset (Fin P.cap)).map ⟨P.sentinelKey, P.sentinelKey_injective⟩ := by
  ext x
  simp only [mem_paddedDom_iff, initPaddedDict, mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Fin.ext_iff, sentinelKey_val]
  refine ⟨fun hs => ?_, fun ⟨i, hi⟩ => by rw [ite_eq_left ⟨by omega, by omega⟩]; rfl⟩
  split_ifs at hs with h
  · exact ⟨⟨x.val - P.univ, by omega⟩, by dsimp only; omega⟩
  · simp at hs

theorem matchesExternal_initPaddedDict :
    P.MatchesExternal P.initPaddedDict P.cap (Dictionary.empty P.univ) where
  sentCount_le := le_rfl
  card_lo := by rw [P.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]; omega
  card_hi := by rw [P.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]
  real_eq u := by simp [initPaddedDict, Nat.not_le_of_lt u.isLt, Dictionary.empty]
  sentinel_eq x hge := by simp [initPaddedDict, hge]

/-! ## Section 2: Forest node indexing and ancestor topology -/

/-- Equivalence `(parent, branch) ≃ child` between level `ℓ` and level `ℓ + 1`. -/
def childNodeEquiv (ℓ : ℕ) :
    Fin (P.numNodes ℓ) × Fin (2 ^ P.branchBits ℓ) ≃ Fin (P.numNodes (ℓ + 1)) :=
  finProdFinEquiv.trans (finCongr (P.numNodes_succ ℓ).symm)

/-- Value formula for `childNodeEquiv`. -/
theorem val_childNodeEquiv (ℓ : ℕ) (p : Fin (P.numNodes ℓ))
    (b : Fin (2 ^ P.branchBits ℓ)) :
    (P.childNodeEquiv ℓ (p, b)).val = (p.val <<< P.branchBits ℓ) + b.val := by
  have h : (P.childNodeEquiv ℓ (p, b)).val = (finProdFinEquiv (p, b)).val := rfl
  rw [h, finProdFinEquiv_apply_val, Nat.shiftLeft_eq]
  dsimp only
  ring

/-- Parent node of `u : Fin (P.numNodes (ℓ + 1))` at level `ℓ`. -/
def parentNode (ℓ : ℕ) (u : Fin (P.numNodes (ℓ + 1))) : Fin (P.numNodes ℓ) :=
  ((P.childNodeEquiv ℓ).symm u).1

/-- Branch index `b ∈ Fin (2 ^ branchBits ℓ)` of `u : Fin (P.numNodes (ℓ + 1))` under its parent. -/
def childBranch (ℓ : ℕ) (u : Fin (P.numNodes (ℓ + 1))) : Fin (2 ^ P.branchBits ℓ) :=
  ((P.childNodeEquiv ℓ).symm u).2

@[simp, scoped grind =]
theorem childNodeEquiv_parent_branch (ℓ : ℕ) (u : Fin (P.numNodes (ℓ + 1))) :
    P.childNodeEquiv ℓ (P.parentNode ℓ u, P.childBranch ℓ u) = u :=
  (P.childNodeEquiv ℓ).apply_symm_apply u

/-- Value formula for `P.parentNode ℓ v` as floor division by `2 ^ P.branchBits ℓ`. -/
theorem parentNode_val (ℓ : ℕ) (v : Fin (P.numNodes (ℓ + 1))) :
    (P.parentNode ℓ v).val = v.val / 2 ^ P.branchBits ℓ := by
  dsimp only [parentNode, childNodeEquiv]
  rw [Equiv.symm_trans_apply, finProdFinEquiv_symm_apply]
  rfl

@[simp, scoped grind =]
theorem parentNode_childNodeEquiv (ℓ : ℕ) (p : Fin (P.numNodes ℓ))
    (b : Fin (2 ^ P.branchBits ℓ)) :
    P.parentNode ℓ (P.childNodeEquiv ℓ (p, b)) = p := by
  simp [parentNode]

@[simp]
theorem childBranch_childNodeEquiv (ℓ : ℕ) (p : Fin (P.numNodes ℓ))
    (b : Fin (2 ^ P.branchBits ℓ)) :
    P.childBranch ℓ (P.childNodeEquiv ℓ (p, b)) = b := by
  simp [childBranch]

/-- Ancestor of a level-`ℓ` node `u` at any level `j ≤ ℓ`. -/
def ancestorAt : ∀ {j ℓ : ℕ}, j ≤ ℓ → Fin (P.numNodes ℓ) → Fin (P.numNodes j)
  | _, 0, hj, u => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hj
    exact u
  | j, ℓ + 1, hj, u =>
    if h : j = ℓ + 1 then h ▸ u
    else ancestorAt (Nat.le_of_lt_succ (lt_of_le_of_ne hj h)) (P.parentNode ℓ u)

@[simp, scoped grind =]
theorem ancestorAt_refl {ℓ : ℕ} (u : Fin (P.numNodes ℓ)) :
    P.ancestorAt (le_rfl : ℓ ≤ ℓ) u = u := by
  cases ℓ <;> [rfl; simp [ancestorAt]]

theorem ancestorAt_succ {j ℓ : ℕ} (hj : j ≤ ℓ) (u : Fin (P.numNodes (ℓ + 1))) :
    P.ancestorAt (Nat.le_succ_of_le hj) u = P.ancestorAt hj (P.parentNode ℓ u) := by
  dsimp only [ancestorAt]; rw [dite_eq_right (by omega)]

/-- The level-`ℓ` ancestor of a level-`(ℓ + 1)` node is its `parentNode`. -/
@[simp, scoped grind =]
theorem ancestorAt_le_succ {ℓ : ℕ} (u : Fin (P.numNodes (ℓ + 1))) :
    P.ancestorAt (Nat.le_succ ℓ) u = P.parentNode ℓ u := by
  rw [P.ancestorAt_succ le_rfl, P.ancestorAt_refl]

@[scoped grind =]
theorem ancestorAt_trans {i j ℓ : ℕ} (hij : i ≤ j) (hjℓ : j ≤ ℓ) (u : Fin (P.numNodes ℓ)) :
    P.ancestorAt hij (P.ancestorAt hjℓ u) = P.ancestorAt (hij.trans hjℓ) u := by
  induction ℓ, hjℓ using Nat.le_induction with
  | base => simp
  | succ m hjm ih => rw [P.ancestorAt_succ hjm, P.ancestorAt_succ (hij.trans hjm), ih]

/-- Value formula for `P.ancestorAt h v` as floor division by
`2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀)`. -/
theorem ancestorAt_val :
    ∀ {ℓ₀ j : ℕ} (h : ℓ₀ ≤ j) (v : Fin (P.numNodes j)),
      (P.ancestorAt h v).val = v.val / 2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀)
  | ℓ₀, 0, h, v => by
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [P.ancestorAt_refl, Nat.sub_self, pow_zero, Nat.div_one]
  | ℓ₀, j + 1, h, v => by
    by_cases heq : ℓ₀ = j + 1
    · subst heq
      rw [P.ancestorAt_refl, Nat.sub_self, pow_zero, Nat.div_one]
    · have hle : ℓ₀ ≤ j := by omega
      have hcb : P.cumBranchBits ℓ₀ ≤ P.cumBranchBits j := P.cumBranchBits_mono hle
      have hpow : 2 ^ (P.cumBranchBits (j + 1) - P.cumBranchBits ℓ₀) =
          2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀) * 2 ^ P.branchBits j := by
        change 2 ^ (P.cumBranchBits j + P.branchBits j - P.cumBranchBits ℓ₀) = _
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [P.ancestorAt_succ hle, ancestorAt_val hle (P.parentNode j v),
        P.parentNode_val, Nat.div_div_eq_div_mul, Nat.mul_comm, hpow]

/-- Node `(ℓ, u)` lies in the subtree rooted at `(ℓ₀, u₀)` iff `ℓ₀ ≤ ℓ` and `ancestorAt u = u₀`. -/
@[expose]
def InSubtree (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀)) (ℓ : ℕ) (u : Fin (P.numNodes ℓ)) : Prop :=
  ∃ h : ℓ₀ ≤ ℓ, P.ancestorAt h u = u₀

instance instDecidableInSubtree (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀)) (ℓ : ℕ)
    (u : Fin (P.numNodes ℓ)) : Decidable (P.InSubtree ℓ₀ u₀ ℓ u) :=
  if h : ℓ₀ ≤ ℓ then
    decidable_of_iff (P.ancestorAt h u = u₀) ⟨fun he => ⟨h, he⟩, fun ⟨_, he⟩ => he⟩
  else
    isFalse fun ⟨h', _⟩ => h h'

theorem inSubtree_refl {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀)) :
    P.InSubtree ℓ₀ u₀ ℓ₀ u₀ :=
  ⟨le_rfl, P.ancestorAt_refl u₀⟩

theorem not_inSubtree_ancestor_of_not_inSubtree {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)} {j ℓ : ℕ}
    (hj : j ≤ ℓ) {u : Fin (P.numNodes ℓ)} (hnot : ¬ P.InSubtree ℓ₀ u₀ ℓ u) :
    ¬ P.InSubtree ℓ₀ u₀ j (P.ancestorAt hj u) := by
  rintro ⟨h0j, hanc⟩
  exact hnot ⟨h0j.trans hj, by rw [← P.ancestorAt_trans h0j hj u, hanc]⟩

theorem inSubtree_step_iff {ℓ j : ℕ} (u : Fin (P.numNodes ℓ)) (v : Fin (P.numNodes j)) :
    P.InSubtree ℓ u j v ↔
      (∃ h_eq : ℓ = j, h_eq ▸ u = v) ∨
        ∃ b : Fin (2 ^ P.branchBits ℓ), P.InSubtree (ℓ + 1) (P.childNodeEquiv ℓ (u, b)) j v := by
  constructor
  · rintro ⟨hℓj, hanc⟩
    rcases eq_or_lt_of_le hℓj with rfl | hlt
    · exact Or.inl ⟨rfl, by simpa using hanc.symm⟩
    · let w := P.ancestorAt hlt v
      refine Or.inr ⟨P.childBranch ℓ w, hlt, ?_⟩
      have hpw : P.parentNode ℓ w = u := by
        have := P.ancestorAt_trans (Nat.le_succ ℓ) hlt v; grind
      grind
  · rintro (⟨rfl, rfl⟩ | ⟨b, h1j, hanc⟩)
    · exact P.inSubtree_refl u
    · refine ⟨(Nat.le_succ ℓ).trans h1j, ?_⟩
      rw [← P.ancestorAt_trans (Nat.le_succ ℓ) h1j v, hanc]
      simp

/-! ## Section 3: Seed assignments and bijective coordinate pipeline -/

/-- Level-`ℓ` routed `(node, primitiveId)` coordinate (`0 ≤ ℓ ≤ depth`). -/
abbrev PrimCoord (ℓ : ℕ) : Type :=
  Fin (P.numNodes ℓ) × P.PrimId ℓ

/-- Level-`ℓ` routed `(node, id, quot)` coordinate (`1 ≤ ℓ ≤ depth`). -/
@[ext]
structure LevelCoord (P : TreeSchedule) (ℓ : ℕ) : Type where
  /-- Node index at level `ℓ`. -/
  node : Fin (P.numNodes ℓ)
  /-- Compressed-ID component at level `ℓ`. -/
  id : Fin (2 ^ P.idBits ℓ)
  /-- Quotient component at level `ℓ`. -/
  quot : Fin (P.quotUniv ℓ)

/-- Equality of routed level coordinates is decidable. -/
instance {P : TreeSchedule} {ℓ : ℕ} : DecidableEq (P.LevelCoord ℓ) := fun a b =>
  decidable_of_iff (a.node = b.node ∧ a.id = b.id ∧ a.quot = b.quot)
    ⟨fun ⟨hn, hi, hq⟩ => LevelCoord.ext hn hi hq, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Full-forest hash seed assignment storing `g_u : P.NodeSeed ℓ` at every node `0 ≤ ℓ ≤ depth`. -/
@[ext] structure SeedAssignment (P : TreeSchedule) where
  /-- Per-node hash seed `g_u` at `(ℓ, u)`. -/
  seed : ∀ (ℓ : ℕ), ℓ ≤ P.depth → Fin (P.numNodes ℓ) → P.NodeSeed ℓ

/-- Equivalence `Fin P.paddedUniv ≃ P.PrimCoord 0` at the top router (`numNodes 0 = 1`). -/
def paddedToPrimZeroEquiv : Fin P.paddedUniv ≃ P.PrimCoord 0 :=
  have hp : P.paddedUniv = 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
    P.two_pow_branchBits_mul_routerRightUniv_zero.symm
  ((finCongr hp).trans (FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0))).trans
    { toFun := fun y => (⟨0, P.numNodes_pos 0⟩, y)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨u, _⟩ => Prod.ext (Subsingleton.elim _ u) rfl }

/-- Coordinate values `(mod, div)` of `P.paddedToPrimZeroEquiv x` at level `0`. -/
theorem paddedToPrimZeroEquiv_snd (x : Fin P.paddedUniv)
    {u : Fin (P.numNodes 0)} {lo : Fin (2 ^ P.branchBits 0)} {hi : Fin (P.routerRightUniv 0)}
    (h : P.paddedToPrimZeroEquiv x = (u, (lo, hi))) :
    lo.val = x.val % 2 ^ P.branchBits 0 ∧ hi.val = x.val / 2 ^ P.branchBits 0 := by
  have hp : P.paddedUniv = 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
    P.two_pow_branchBits_mul_routerRightUniv_zero.symm
  have hm : FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
      (finCongr hp x) = (lo, hi) := by
    dsimp only [paddedToPrimZeroEquiv, Equiv.trans_apply, Equiv.coe_fn_mk] at h
    exact (Prod.mk.inj h).2
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun p => p.1.val) hm
    rw [FeistelPerm.val_mixedDomainEquiv_fst] at h1
    simpa only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow] using h1.symm
  · have h2 := congrArg (fun p => p.2.val) hm
    rw [FeistelPerm.val_mixedDomainEquiv_snd] at h2
    simpa only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient] using h2.symm

namespace SeedAssignment

variable {P : TreeSchedule}

/-- Top-level routing bijection `PrimCoord 0 ≃ PrimCoord 1` via `topSeed = seeds.seed 0 _ 0`. -/
noncomputable def primZeroToOneEquiv (seeds : P.SeedAssignment) :
    P.PrimCoord 0 ≃ P.PrimCoord 1 :=
  let h0 : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have hr : P.routerRightUniv 0 = 2 ^ P.idBits 1 * P.idCompRightUniv 1 := rfl
  (fiberPermEquiv
    (fun u₀ => P.routerPerm 0 (P.routerSeedOfNodeSeed h0 (seeds.seed 0 (Nat.zero_le _) u₀)))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (P.childNodeEquiv 0)
        ((finCongr hr).trans
          (FeistelPerm.mixedDomainEquiv (P.idBits 1) (P.idCompRightUniv 1)))))

theorem primZeroToOneEquiv_congr {s₁ s₂ : P.SeedAssignment} (p : P.PrimCoord 0)
    (hs : s₁.seed 0 (Nat.zero_le _) p.1 = s₂.seed 0 (Nat.zero_le _) p.1) :
    s₁.primZeroToOneEquiv p = s₂.primZeroToOneEquiv p := by
  simp only [primZeroToOneEquiv, Equiv.trans_apply, fiberPermEquiv_apply, hs]

theorem primZeroToOneEquiv_fst (seeds : P.SeedAssignment) (p : P.PrimCoord 0) :
    (seeds.primZeroToOneEquiv p).1 =
      P.childNodeEquiv 0 (p.1, FeistelPerm.feistelHead
        (P.routerRound 0 (P.routerSeedOfNodeSeed
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (seeds.seed 0 (Nat.zero_le _) p.1))) p.2) := by
  simp only [primZeroToOneEquiv, Equiv.trans_apply, fiberPermEquiv_apply, routerPerm_apply,
    FeistelPerm.feistelPair, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_fst]

/-- Top-level routing maps `p.2.2` to `PrimId 1` independently of the top seed. -/
theorem primZeroToOneEquiv_snd (seeds : P.SeedAssignment) (p : P.PrimCoord 0) :
    let (_, _, r) := p
    (seeds.primZeroToOneEquiv p).2 =
      FeistelPerm.mixedDomainEquiv (P.idBits 1) (P.idCompRightUniv 1)
        (finCongr (rfl : P.routerRightUniv 0 = 2 ^ P.idBits 1 * P.idCompRightUniv 1) r) := by
  simp only [primZeroToOneEquiv, Equiv.trans_apply, fiberPermEquiv_apply, routerPerm_apply,
    FeistelPerm.feistelPair, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_snd]
  rfl

/-- Level-1 ID compression bijection `PrimCoord 1 ≃ LevelCoord 1`. -/
noncomputable def primOneToCoordOneEquiv (seeds : P.SeedAssignment) :
    P.PrimCoord 1 ≃ P.LevelCoord 1 :=
  (fiberPermEquiv (fun u₁ => FeistelPerm.idCompressorPerm (P.idBits 1) (P.idCompRightUniv 1)
    (P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) u₁)))).trans
    { toFun := fun (u, i, q) => ⟨u, i, q⟩
      invFun := fun c => (c.node, c.id, c.quot)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem primOneToCoordOneEquiv_apply (seeds : P.SeedAssignment) (p : P.PrimCoord 1) :
    seeds.primOneToCoordOneEquiv p =
      let iq := FeistelPerm.feistelPair
        (FeistelPerm.idCompressorRound (P.idBits 1) (P.idCompRightUniv 1)
          (P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) p.1))) p.2
      ⟨p.1, iq.1, iq.2⟩ := by
  simp only [primOneToCoordOneEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, fiberPermEquiv_apply,
    FeistelPerm.idCompressorPerm_apply]

/-- Full level-1 coordinate bijection `Fin P.paddedUniv ≃ P.LevelCoord 1`. -/
noncomputable def levelOneCoordEquiv (seeds : P.SeedAssignment) :
    Fin P.paddedUniv ≃ P.LevelCoord 1 :=
  P.paddedToPrimZeroEquiv.trans (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv)

/-- Component evaluation formula for `levelOneCoordEquiv`. -/
theorem levelOneCoordEquiv_apply (seeds : P.SeedAssignment) (x : Fin P.paddedUniv) :
    seeds.levelOneCoordEquiv x =
      seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv (P.paddedToPrimZeroEquiv x)) := by
  rfl

/-- Child-routing bijection `(u_m, x_id_m) ≃ (u_{m + 1}, prim_{m + 1})` on edge `m → m + 1`
(`1 ≤ m < depth`). -/
noncomputable def routeIdToPrimEquiv (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) :
    (Fin (P.numNodes m) × Fin (2 ^ P.idBits m)) ≃ P.PrimCoord (m + 1) :=
  have hsL : P.branchBits m ≤ P.idBits m := by
    have := P.idBits_step_le m h1 hm; omega
  have hsId : P.idBits (m + 1) ≤ P.idBits m - P.branchBits m := by
    have := P.idBits_step_le m h1 hm; omega
  have hRight : 2 ^ (P.idBits m - P.branchBits m) = P.routerRightUniv m := by
    dsimp only [routerRightUniv]; rw [ite_eq_right (by omega)]
  have hComp : 2 ^ (P.idBits m - P.branchBits m - P.idBits (m + 1)) =
      P.idCompRightUniv (m + 1) := by
    dsimp only [idCompRightUniv, remBits]; rw [ite_eq_right (by omega)]; rfl
  let splitIn : (Fin (P.numNodes m) × Fin (2 ^ P.idBits m)) ≃
      (Fin (P.numNodes m) × (Fin (2 ^ P.branchBits m) × Fin (P.routerRightUniv m))) :=
    Equiv.prodCongr (Equiv.refl _)
      ((FeistelPerm.bitDomainEquiv hsL).trans (Equiv.prodCongr (Equiv.refl _) (finCongr hRight)))
  let permMid := fiberPermEquiv
    (fun u_m => P.routerPerm m (P.routerSeedOfNodeSeed hm (seeds.seed m hm.le u_m)))
  let splitOut : (Fin (P.numNodes m) × (Fin (2 ^ P.branchBits m) × Fin (P.routerRightUniv m))) ≃
      P.PrimCoord (m + 1) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (P.childNodeEquiv m)
        ((finCongr hRight.symm).trans
          ((FeistelPerm.bitDomainEquiv hsId).trans
            (Equiv.prodCongr (Equiv.refl _) (finCongr hComp)))))
  splitIn.trans (permMid.trans splitOut)

theorem routeIdToPrimEquiv_congr {s₁ s₂ : P.SeedAssignment} {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) (p : Fin (P.numNodes m) × Fin (2 ^ P.idBits m))
    (hs : s₁.seed m hm.le p.1 = s₂.seed m hm.le p.1) :
    s₁.routeIdToPrimEquiv h1 hm p = s₂.routeIdToPrimEquiv h1 hm p := by
  simp only [routeIdToPrimEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Equiv.refl_apply, fiberPermEquiv_apply, hs]

theorem routeIdToPrimEquiv_fst (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) (hsL : P.branchBits m ≤ P.idBits m)
    (hRight : 2 ^ (P.idBits m - P.branchBits m) = P.routerRightUniv m)
    (p : Fin (P.numNodes m) × Fin (2 ^ P.idBits m)) :
    (seeds.routeIdToPrimEquiv h1 hm p).1 =
      P.childNodeEquiv m (p.1, FeistelPerm.feistelHead
        (P.routerRound m (P.routerSeedOfNodeSeed hm (seeds.seed m hm.le p.1)))
        ((FeistelPerm.bitDomainEquiv hsL p.2).1,
          finCongr hRight (FeistelPerm.bitDomainEquiv hsL p.2).2)) := by
  simp only [routeIdToPrimEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Equiv.refl_apply, fiberPermEquiv_apply, routerPerm_apply, FeistelPerm.feistelPair,
    Equiv.prodAssoc_symm_apply]
  rfl

/-- Right-coordinate value formula for `routeIdToPrimEquiv`. -/
theorem routeIdToPrimEquiv_snd (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) (p : Fin (P.numNodes m) × Fin (2 ^ P.idBits m)) :
    let (_, primL, primR) := seeds.routeIdToPrimEquiv h1 hm p
    primL.val = (p.2.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1) ∧
    primR.val = (p.2.val >>> P.branchBits m) >>> P.idBits (m + 1) := by
  constructor <;> simp only [routeIdToPrimEquiv, Equiv.toFun_as_coe, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.prodAssoc_symm_apply,
    fiberPermEquiv_apply, routerPerm_apply, FeistelPerm.feistelPair, finCongr_apply, Fin.val_cast,
    FeistelPerm.bitDomainEquiv, FeistelPerm.val_mixedDomainEquiv_fst,
    FeistelPerm.val_mixedDomainEquiv_snd, FeistelQuotient.keyLow, FeistelQuotient.keyQuotient,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

/-- Level-`(m + 1)` ID compression bijection
`PrimCoord (m + 1) ≃ Fin (numNodes (m + 1)) × Fin (2 ^ idBits (m + 1)) × Fin (2 ^ remBits m)`. -/
noncomputable def primSuccToIdRemEquiv (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) :
    P.PrimCoord (m + 1) ≃
      Fin (P.numNodes (m + 1)) × Fin (2 ^ P.idBits (m + 1)) × Fin (2 ^ P.remBits m) :=
  have hComp : P.idCompRightUniv (m + 1) = 2 ^ P.remBits m := by
    dsimp only [idCompRightUniv]; rw [ite_eq_right (by omega)]; rfl
  (fiberPermEquiv (fun u_next => FeistelPerm.idCompressorPerm (P.idBits (m + 1))
    (P.idCompRightUniv (m + 1))
    (P.idSeedOfNodeSeed (seeds.seed (m + 1) hm u_next)))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (finCongr hComp)))

/-- Component characterization of `primSuccToIdRemEquiv`. -/
theorem primSuccToIdRemEquiv_apply (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) (p : P.PrimCoord (m + 1)) :
    let (u_next, id_next, rem_m) := seeds.primSuccToIdRemEquiv h1 hm p
    let (_, _, r_in) := p
    u_next = p.1 ∧
    id_next = (FeistelPerm.idCompressorPerm (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
      (P.idSeedOfNodeSeed (seeds.seed (m + 1) hm p.1)) p.2).1 ∧
    rem_m.val = r_in.val := by
  simp only [primSuccToIdRemEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Equiv.refl_apply, finCongr_apply, Fin.val_cast, fiberPermEquiv_apply,
    FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair, and_self]

/-- Quotient-remainder merge equivalence
`Fin (quotUniv m) × Fin (2 ^ remBits m) ≃ Fin (quotUniv (m + 1))` for `1 ≤ m`. -/
def quotMergeEquiv {m : ℕ} (h1 : 1 ≤ m) :
    Fin (P.quotUniv m) × Fin (2 ^ P.remBits m) ≃ Fin (P.quotUniv (m + 1)) :=
  finProdFinEquiv.trans (finCongr (P.quotUniv_succ_of_pos h1).symm)

/-- Value formula for `quotMergeEquiv`. -/
theorem val_quotMergeEquiv {m : ℕ} (h1 : 1 ≤ m) (q : Fin (P.quotUniv m))
    (r : Fin (2 ^ P.remBits m)) :
    (quotMergeEquiv (P := P) h1 (q, r)).val = (q.val <<< P.remBits m) + r.val := by
  have h : (quotMergeEquiv (P := P) h1 (q, r)).val = (finProdFinEquiv (q, r)).val := rfl
  rw [h, finProdFinEquiv_apply_val, Nat.shiftLeft_eq]
  dsimp only
  ring

/-- Single-edge coordinate bijection `LevelCoord m ≃ LevelCoord (m + 1)` (`1 ≤ m < depth`,
`Section 5.1` & `Algorithm 3` Line 14). -/
noncomputable def stepCoordEquiv (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) :
    P.LevelCoord m ≃ P.LevelCoord (m + 1) where
  toFun := fun ⟨u_m, id_m, q_m⟩ =>
    let prim_next := seeds.routeIdToPrimEquiv h1 hm (u_m, id_m)
    let ⟨u_next, id_next, rem_m⟩ := seeds.primSuccToIdRemEquiv h1 hm prim_next
    ⟨u_next, id_next, quotMergeEquiv h1 (q_m, rem_m)⟩
  invFun := fun ⟨u_next, id_next, q_next⟩ =>
    let qr := (quotMergeEquiv (P := P) h1).symm q_next
    let prim_next := (seeds.primSuccToIdRemEquiv h1 hm).symm (u_next, id_next, qr.2)
    let uid := (seeds.routeIdToPrimEquiv h1 hm).symm prim_next
    ⟨uid.1, uid.2, qr.1⟩
  left_inv := fun ⟨u_m, id_m, q_m⟩ => by simp [Prod.mk.eta]
  right_inv := fun ⟨u_next, id_next, q_next⟩ => by
    rcases hqr : (quotMergeEquiv (P := P) h1).symm q_next with ⟨q_m, rem_m⟩
    have hq_eq : quotMergeEquiv (P := P) h1 (q_m, rem_m) = q_next := by
      rw [← hqr, Equiv.apply_symm_apply]
    simp [hqr, hq_eq]

@[simp] theorem stepCoordEquiv_apply (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) (c : P.LevelCoord m) :
    seeds.stepCoordEquiv h1 hm c =
      let prim_next := seeds.routeIdToPrimEquiv h1 hm (c.node, c.id)
      let ⟨u_next, id_next, rem_m⟩ := seeds.primSuccToIdRemEquiv h1 hm prim_next
      ⟨u_next, id_next, quotMergeEquiv h1 (c.quot, rem_m)⟩ := by rfl

/-- Multi-level coordinate bijection `Fin P.paddedUniv ≃ P.LevelCoord ℓ` for `1 ≤ ℓ ≤ depth`. -/
noncomputable def levelCoordEquiv (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ P.depth → (Fin P.paddedUniv ≃ P.LevelCoord ℓ)
  | 0, h1, _ => False.elim (by omega)
  | 1, _, _ => seeds.levelOneCoordEquiv
  | m + 2, _, hℓ =>
    (seeds.levelCoordEquiv (m + 1) (by omega) (by omega)).trans
      (seeds.stepCoordEquiv (by omega) (by omega))

@[simp] theorem levelCoordEquiv_one (seeds : P.SeedAssignment) :
    seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) = seeds.levelOneCoordEquiv :=
  by rfl

theorem levelCoordEquiv_succ (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m) (hm : m < P.depth) :
    seeds.levelCoordEquiv (m + 1) (by omega) hm =
      (seeds.levelCoordEquiv m h1 hm.le).trans (seeds.stepCoordEquiv h1 hm) := by
  cases m with | zero => omega | succ _ => rfl

/-- Routed `(node, primId)` coordinate of `x : Fin P.paddedUniv` at level `0 ≤ ℓ ≤ depth`. -/
noncomputable def primCoordAt (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ), ℓ ≤ P.depth → Fin P.paddedUniv → P.PrimCoord ℓ
  | 0, _, x => P.paddedToPrimZeroEquiv x
  | 1, _, x => seeds.primZeroToOneEquiv (P.paddedToPrimZeroEquiv x)
  | m + 2, _, x =>
    let c := seeds.levelCoordEquiv (m + 1) (by omega) (by omega) x
    seeds.routeIdToPrimEquiv (by omega) (by omega) (c.node, c.id)

/-- At level `0`, `primCoordAt` is the seed-independent equivalence `P.paddedToPrimZeroEquiv`. -/
@[simp] theorem primCoordAt_zero (seeds : P.SeedAssignment) (x : Fin P.paddedUniv) :
    seeds.primCoordAt 0 (Nat.zero_le _) x = P.paddedToPrimZeroEquiv x := by rfl

/-- At level `1`, `primCoordAt` applies `primZeroToOneEquiv` to `paddedToPrimZeroEquiv x`. -/
@[simp] theorem primCoordAt_one (seeds : P.SeedAssignment) (h1 : 1 ≤ P.depth)
    (x : Fin P.paddedUniv) :
    seeds.primCoordAt 1 h1 x = seeds.primZeroToOneEquiv (P.paddedToPrimZeroEquiv x) := by
  rfl

/-- At level `m + 2 ≤ depth`, `primCoordAt` applies `routeIdToPrimEquiv` to
`(c.node, c.id)` from `levelCoordEquiv (m + 1)`. -/
theorem primCoordAt_succ_succ (seeds : P.SeedAssignment) {m : ℕ} (hm : m + 2 ≤ P.depth)
    (x : Fin P.paddedUniv) :
    let c := seeds.levelCoordEquiv (m + 1) (Nat.succ_pos m) (Nat.le_of_succ_le hm) x
    seeds.primCoordAt (m + 2) hm x =
      seeds.routeIdToPrimEquiv (Nat.succ_pos m) (Nat.lt_of_succ_le hm) (c.node, c.id) := by
  rfl

/-- Node reached by `x : Fin P.paddedUniv` at level `0 ≤ ℓ ≤ depth`. -/
@[expose] noncomputable def nodeAt (seeds : P.SeedAssignment) (ℓ : ℕ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) : Fin (P.numNodes ℓ) := (seeds.primCoordAt ℓ hℓ x).1

/-- Compressed `I_ℓ`-bit ID of `x : Fin P.paddedUniv` at level `1 ≤ ℓ ≤ depth`. -/
@[expose] noncomputable def idAt (seeds : P.SeedAssignment) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) : Fin (2 ^ P.idBits ℓ) := (seeds.levelCoordEquiv ℓ h1 hℓ x).id

/-- Quotient `x_quot^[ℓ]` of `x : Fin P.paddedUniv` at level `1 ≤ ℓ ≤ depth`. -/
@[expose] noncomputable def quotAt (seeds : P.SeedAssignment) (ℓ : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.depth) (x : Fin P.paddedUniv) : Fin (P.quotUniv ℓ) :=
  (seeds.levelCoordEquiv ℓ h1 hℓ x).quot

@[scoped grind =]
theorem levelCoordEquiv_node (seeds : P.SeedAssignment) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) : (seeds.levelCoordEquiv ℓ h1 hℓ x).node = seeds.nodeAt ℓ hℓ x := by
  rcases ℓ with _ | _ | _ <;> [omega; rfl; rfl]

theorem idAt_succ_eq_idCompressorHead (seeds : P.SeedAssignment) {k : ℕ} (hk : k + 1 ≤ P.depth)
    (x : Fin P.paddedUniv) :
    seeds.idAt (k + 1) (by omega) hk x =
      FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))
        (P.idSeedOfNodeSeed (seeds.seed (k + 1) hk (seeds.nodeAt (k + 1) hk x)))
        (seeds.primCoordAt (k + 1) hk x).2 := by
  rw [FeistelPerm.idCompressorHead_apply]
  cases k with
  | zero =>
    dsimp only [idAt, levelCoordEquiv, levelOneCoordEquiv, primCoordAt, nodeAt]
    rw [Equiv.trans_apply, Equiv.trans_apply, primOneToCoordOneEquiv_apply]
    rfl
  | succ m =>
    dsimp only [idAt, levelCoordEquiv, primCoordAt, nodeAt]
    rw [Equiv.trans_apply, stepCoordEquiv_apply]
    simp only [primSuccToIdRemEquiv, Equiv.trans_apply, fiberPermEquiv_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, Equiv.refl_apply, FeistelPerm.idCompressorPerm_apply]
    rfl

/-! ## Section 4: Routed key sets, ancestor-only dependence, and `AllGoodSeeds` invariants -/

theorem parentNode_nodeAt (seeds : P.SeedAssignment) {ℓ : ℕ} (hℓ : ℓ + 1 ≤ P.depth)
    (x : Fin P.paddedUniv) :
    P.parentNode ℓ (seeds.nodeAt (ℓ + 1) hℓ x) = seeds.nodeAt ℓ (by omega) x := by
  cases ℓ with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have hc := seeds.levelCoordEquiv_node (by omega : 1 ≤ m + 1) (by omega) x
    change P.parentNode (m + 1) (seeds.routeIdToPrimEquiv (by omega) (by omega)
      ((seeds.levelCoordEquiv (m + 1) (by omega) (by omega) x).node,
        (seeds.levelCoordEquiv (m + 1) (by omega) (by omega) x).id)).1 = _
    dsimp only [routeIdToPrimEquiv, fiberPermEquiv]
    simp [hc]

@[scoped grind =]
theorem ancestorAt_nodeAt (seeds : P.SeedAssignment) {j ℓ : ℕ} (hjℓ : j ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) :
    P.ancestorAt hjℓ (seeds.nodeAt ℓ hℓ x) = seeds.nodeAt j (hjℓ.trans hℓ) x := by
  induction ℓ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjℓ
    rfl
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; simp
    · have hj_le : j ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hjℓ hjm)
      rw [P.ancestorAt_succ hj_le, seeds.parentNode_nodeAt hℓ, ih hj_le (by omega)]

/-- Subset of `S : Finset (Fin P.paddedUniv)` routed to node `u` at level `ℓ`. -/
@[expose]
noncomputable def activeAt (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv)) (ℓ : ℕ)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) : Finset (Fin P.paddedUniv) :=
  S.filter fun x => seeds.nodeAt ℓ hℓ x = u

@[simp, scoped grind =]
theorem mem_activeAt_iff {seeds : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)} {ℓ : ℕ}
    {hℓ : ℓ ≤ P.depth} {u : Fin (P.numNodes ℓ)} {x : Fin P.paddedUniv} :
    x ∈ seeds.activeAt S ℓ hℓ u ↔ x ∈ S ∧ seeds.nodeAt ℓ hℓ x = u :=
  mem_filter

/-- Inserting `x` into `S` inserts `x` into `activeAt` at `x`'s own routed node. -/
@[simp]
theorem activeAt_insert_self (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
    (x : Fin P.paddedUniv) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    seeds.activeAt (Insert.insert x S) ℓ hℓ (seeds.nodeAt ℓ hℓ x) =
      Insert.insert x (seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)) := by
  ext y; grind

theorem activeAt_subset_ancestor (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    {j ℓ : ℕ} (hjℓ : j ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    seeds.activeAt S ℓ hℓ u ⊆ seeds.activeAt S j (hjℓ.trans hℓ) (P.ancestorAt hjℓ u) := by
  intro x hx; grind

theorem activeAt_zero (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
    (u₀ : Fin (P.numNodes 0)) :
    seeds.activeAt S 0 (Nat.zero_le _) u₀ = S := by
  ext x
  simp only [mem_activeAt_iff, and_iff_left_iff_imp]
  exact fun _ => Subsingleton.elim _ _

/-- Erasing `z` from `S` erases `z` from every node's active set at level `ℓ`. -/
theorem activeAt_erase (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
    (z : Fin P.paddedUniv) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    seeds.activeAt (S.erase z) ℓ hℓ u = (seeds.activeAt S ℓ hℓ u).erase z := by
  rw [activeAt, activeAt, filter_erase]

/-- Inserting `x` into `S` inserts `x` into `(nodeAt ℓ hℓ x)`'s active set and leaves every other
node's active set at level `ℓ` unchanged. -/
theorem activeAt_insert (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
    (x : Fin P.paddedUniv) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    seeds.activeAt (insert x S) ℓ hℓ u =
      if u = seeds.nodeAt ℓ hℓ x then insert x (seeds.activeAt S ℓ hℓ u)
      else seeds.activeAt S ℓ hℓ u := by
  ext y; grind

/-- A key routed through `(ℓ₀, u₀)` cannot be routed to any node `(j, w)` outside
`InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path. -/
theorem nodeAt_ne_of_off_subtree (seeds : P.SeedAssignment)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    {q : Fin P.paddedUniv} (hq : seeds.nodeAt ℓ₀ hℓ₀ q = u₀)
    {j : ℕ} (hj : j ≤ P.depth) {w : Fin (P.numNodes j)}
    (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ j w)
    (hnot_anc : ∀ hlt0 : j < ℓ₀, w ≠ P.ancestorAt hlt0.le u₀) :
    seeds.nodeAt j hj q ≠ w := by
  intro hqw
  by_cases hlt0 : j < ℓ₀
  · exact hnot_anc hlt0 (by rw [← hqw, ← hq, seeds.ancestorAt_nodeAt hlt0.le hℓ₀ q])
  · exact hnot_sub ⟨by omega, by rw [← hqw, seeds.ancestorAt_nodeAt (by omega) hj q, hq]⟩

/-- If `S'` agrees with `S` on all keys not routed through `(ℓ₀, u₀)`, then `activeAt` is
unchanged at every node `(j, w)` outside `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path. -/
theorem activeAt_eq_of_off_subtree_diff (seeds : P.SeedAssignment)
    {S S' : Finset (Fin P.paddedUniv)} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ seeds.nodeAt ℓ₀ hℓ₀ y = u₀)
    {j : ℕ} (hj : j ≤ P.depth) (w : Fin (P.numNodes j))
    (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ j w)
    (hnot_anc : ∀ hlt0 : j < ℓ₀, w ≠ P.ancestorAt hlt0.le u₀) :
    seeds.activeAt S' j hj w = seeds.activeAt S j hj w := by
  ext y
  simp only [mem_activeAt_iff]
  rcases hdiff y with hiff | hny0
  · rw [hiff]
  · simp [seeds.nodeAt_ne_of_off_subtree hℓ₀ hny0 hj hnot_sub hnot_anc]

/-- Primitive-ID finset `S_prim` arriving at node `u` at level `ℓ` (`Section 5.5`). -/
@[expose]
noncomputable def primSetAt (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv)) (ℓ : ℕ)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) : Finset (P.PrimId ℓ) :=
  (seeds.activeAt S ℓ hℓ u).image fun x => (seeds.primCoordAt ℓ hℓ x).2

/-- **Ancestor-only dependence (`Section 5.5` crucial property for `Claim 5.4` & `Lemma 5.3`)**:
if two seed assignments `s₁, s₂` agree at all strict ancestors `(j, ancestorAt hj u)` (`j < ℓ`) of
`u`, then `s₁` and `s₂` route the exact same keys to `u` with the exact same primitive IDs. -/
theorem primCoordAt_congr_ancestors {s₁ s₂ : P.SeedAssignment} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      s₁.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u) =
        s₂.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
    (x : Fin P.paddedUniv) :
    (s₁.nodeAt ℓ hℓ x = u ↔ s₂.nodeAt ℓ hℓ x = u) ∧
      (s₁.nodeAt ℓ hℓ x = u → s₁.primCoordAt ℓ hℓ x = s₂.primCoordAt ℓ hℓ x) := by
  induction ℓ with
  | zero =>
    exact ⟨⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, fun _ => rfl⟩
  | succ m ih =>
    let u_m := P.parentNode m u
    have hanc_m : ∀ (j : ℕ) (hj : j < m),
        s₁.seed j (hj.le.trans (by omega)) (P.ancestorAt hj.le u_m) =
          s₂.seed j (hj.le.trans (by omega)) (P.ancestorAt hj.le u_m) := fun j hj => by
      rw [← P.ancestorAt_succ hj.le u]; exact hanc j (Nat.lt_succ_of_lt hj)
    obtain ⟨hiff_m, heq_m⟩ := ih (by omega) u_m hanc_m
    have hseed_m : s₁.seed m (by omega) u_m = s₂.seed m (by omega) u_m := by
      simpa [u_m] using hanc m (Nat.lt_succ_self m)
    cases m with
    | zero =>
      have hp_eq : s₁.primCoordAt 1 hℓ x = s₂.primCoordAt 1 hℓ x :=
        primZeroToOneEquiv_congr _ (by rw [Subsingleton.elim (P.paddedToPrimZeroEquiv x).1 u_m,
          hseed_m])
      exact ⟨by dsimp only [nodeAt]; rw [hp_eq], fun _ => hp_eq⟩
    | succ k =>
      have hstep : ∀ (a b : P.SeedAssignment),
          a.nodeAt (k + 1) (by omega) x = u_m →
          a.primCoordAt (k + 1) (by omega) x = b.primCoordAt (k + 1) (by omega) x →
          a.seed (k + 1) (by omega) u_m = b.seed (k + 1) (by omega) u_m →
          a.primCoordAt (k + 2) hℓ x = b.primCoordAt (k + 2) hℓ x := by
        intro a b hna hpab hsab
        have hnb : b.nodeAt (k + 1) (by omega) x = u_m := by
          dsimp only [nodeAt] at hna ⊢; rw [← hpab, hna]
        have hid_ab : a.idAt (k + 1) (by omega) (by omega) x =
            b.idAt (k + 1) (by omega) (by omega) x := by
          rw [a.idAt_succ_eq_idCompressorHead (by omega) x,
            b.idAt_succ_eq_idCompressorHead (by omega) x, hna, hnb, hsab, hpab]
        have hc1_a := a.levelCoordEquiv_node (by omega : 1 ≤ k + 1) (by omega) x
        have hc1_b := b.levelCoordEquiv_node (by omega : 1 ≤ k + 1) (by omega) x
        change a.routeIdToPrimEquiv (by omega) (by omega)
            ((a.levelCoordEquiv (k + 1) (by omega) (by omega) x).node,
              a.idAt (k + 1) (by omega) (by omega) x) =
          b.routeIdToPrimEquiv (by omega) (by omega)
            ((b.levelCoordEquiv (k + 1) (by omega) (by omega) x).node,
              b.idAt (k + 1) (by omega) (by omega) x)
        rw [hc1_a, hc1_b, hna, hnb, hid_ab]
        exact routeIdToPrimEquiv_congr _ _ _ hsab
      refine ⟨⟨fun h1 => ?_, fun h2 => ?_⟩, fun h1 => ?_⟩
      · have hm1 : s₁.nodeAt (k + 1) (by omega) x = u_m := by
          rw [← s₁.parentNode_nodeAt hℓ x, h1]
        exact congrArg Prod.fst (hstep s₁ s₂ hm1 (heq_m hm1) hseed_m).symm |>.trans h1
      · have hm2 : s₂.nodeAt (k + 1) (by omega) x = u_m := by
          rw [← s₂.parentNode_nodeAt hℓ x, h2]
        have hm1 := hiff_m.mpr hm2
        exact congrArg Prod.fst (hstep s₁ s₂ hm1 (heq_m hm1) hseed_m) |>.trans h2
      · have hm1 : s₁.nodeAt (k + 1) (by omega) x = u_m := by
          rw [← s₁.parentNode_nodeAt hℓ x, h1]
        exact hstep s₁ s₂ hm1 (heq_m hm1) hseed_m

/-- Active key sets at `(ℓ, u)` depend only on strict-ancestor seeds at levels `< ℓ`. -/
theorem activeAt_congr_ancestors {s₁ s₂ : P.SeedAssignment} (S : Finset (Fin P.paddedUniv))
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      s₁.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u) =
        s₂.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u)) :
    s₁.activeAt S ℓ hℓ u = s₂.activeAt S ℓ hℓ u := by
  ext x
  simp only [mem_activeAt_iff, (primCoordAt_congr_ancestors hℓ u hanc x).1]

theorem primSetAt_congr_ancestors {s₁ s₂ : P.SeedAssignment} (S : Finset (Fin P.paddedUniv))
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      s₁.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u) =
        s₂.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u)) :
    s₁.primSetAt S ℓ hℓ u = s₂.primSetAt S ℓ hℓ u := by
  dsimp only [primSetAt]
  rw [activeAt_congr_ancestors S hℓ u hanc]
  refine Finset.image_congr fun x hx => ?_
  have hnx : s₂.nodeAt ℓ hℓ x = u := (mem_activeAt_iff.mp hx).2
  have hn1 : s₁.nodeAt ℓ hℓ x = u := (primCoordAt_congr_ancestors hℓ u hanc x).1.mpr hnx
  exact congrArg Prod.snd ((primCoordAt_congr_ancestors hℓ u hanc x).2 hn1)

/-- Level-`ℓ` coordinate congruence when `s₁, s₂` agree along `(0 .. ℓ)` of `u`'s path. -/
theorem levelCoordEquiv_congr_ancestors {s₁ s₂ : P.SeedAssignment} {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j ≤ ℓ),
      s₁.seed j (hj.trans hℓ) (P.ancestorAt hj u) =
        s₂.seed j (hj.trans hℓ) (P.ancestorAt hj u))
    (x : Fin P.paddedUniv) (hnx : s₁.nodeAt ℓ hℓ x = u) :
    s₁.levelCoordEquiv ℓ h1 hℓ x = s₂.levelCoordEquiv ℓ h1 hℓ x := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hprim := (primCoordAt_congr_ancestors hℓ u (fun j hj => hanc j hj.le) x).2 hnx
      have hs1 : s₁.seed 1 hℓ u = s₂.seed 1 hℓ u := by simpa using hanc 1 le_rfl
      change s₁.primOneToCoordOneEquiv (s₁.primCoordAt 1 hℓ x) =
        s₂.primOneToCoordOneEquiv (s₂.primCoordAt 1 hℓ x)
      rw [primOneToCoordOneEquiv_apply, primOneToCoordOneEquiv_apply, ← hprim,
        show (s₁.primCoordAt 1 hℓ x).1 = u from hnx, hs1]
    | succ k =>
      have hm_lt : k + 1 < P.depth := by omega
      let u_m := P.parentNode (k + 1) u
      have hanc_m : ∀ (j : ℕ) (hj : j ≤ k + 1),
          s₁.seed j (hj.trans hm_lt.le) (P.ancestorAt hj u_m) =
            s₂.seed j (hj.trans hm_lt.le) (P.ancestorAt hj u_m) := fun j hj => by
        rw [(P.ancestorAt_succ hj u).symm]; exact hanc j (Nat.le_succ_of_le hj)
      have hnx_m : s₁.nodeAt (k + 1) hm_lt.le x = u_m := by
        rw [← s₁.parentNode_nodeAt hℓ x, hnx]
      have heq_m := ih (by omega) hm_lt.le u_m hanc_m hnx_m
      have hprim := (primCoordAt_congr_ancestors hℓ u (fun j hj => hanc j hj.le) x).2 hnx
      have hn2 : s₂.nodeAt (k + 2) hℓ x = u :=
        (primCoordAt_congr_ancestors hℓ u (fun j hj => hanc j hj.le) x).1.mp hnx
      have hs_cur : s₁.seed (k + 2) hℓ u = s₂.seed (k + 2) hℓ u := by
        simpa using hanc (k + 2) le_rfl
      change ((s₁.levelCoordEquiv (k + 1) (by omega) hm_lt.le).trans
          (s₁.stepCoordEquiv (by omega) hm_lt)) x =
        ((s₂.levelCoordEquiv (k + 1) (by omega) hm_lt.le).trans
          (s₂.stepCoordEquiv (by omega) hm_lt)) x
      simp only [Equiv.trans_apply, stepCoordEquiv_apply]
      have hqm : (s₁.levelCoordEquiv (k + 1) (by omega) hm_lt.le x).quot =
          (s₂.levelCoordEquiv (k + 1) (by omega) hm_lt.le x).quot := by rw [heq_m]
      change (let ⟨u_next, id_next, rem_m⟩ :=
            s₁.primSuccToIdRemEquiv (by omega) hm_lt (s₁.primCoordAt (k + 2) hℓ x);
          LevelCoord.mk u_next id_next (quotMergeEquiv (by omega)
            ((s₁.levelCoordEquiv (k + 1) (by omega) hm_lt.le x).quot, rem_m))) =
        (let ⟨u_next, id_next, rem_m⟩ :=
            s₂.primSuccToIdRemEquiv (by omega) hm_lt (s₂.primCoordAt (k + 2) hℓ x);
          LevelCoord.mk u_next id_next (quotMergeEquiv (by omega)
            ((s₂.levelCoordEquiv (k + 1) (by omega) hm_lt.le x).quot, rem_m)))
      rw [hqm]
      simp only [primSuccToIdRemEquiv, Equiv.trans_apply, fiberPermEquiv_apply,
        Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply]
      have hp1 : (s₁.primCoordAt (k + 2) hℓ x).1 = u := hnx
      have hp2 : (s₂.primCoordAt (k + 2) hℓ x).1 = u := hn2
      rw [hp1, hp2, hs_cur, hprim]

/-- Level-`ℓ` quotient congruence when `s₁, s₂` agree at all strict ancestors
`(j, ancestorAt hj u)` (`j < ℓ`) of `u`: unlike `levelCoordEquiv_congr_ancestors`, agreement on the
level-`ℓ` seed is not needed because the level-`ℓ` ID compressor leaves the right coordinate of
`primCoordAt ℓ` unchanged. -/
theorem quotAt_congr_ancestors {s₁ s₂ : P.SeedAssignment} {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      s₁.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u) =
        s₂.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
    (x : Fin P.paddedUniv) (hnx : s₁.nodeAt ℓ hℓ x = u) :
    s₁.quotAt ℓ h1 hℓ x = s₂.quotAt ℓ h1 hℓ x := by
  rcases ℓ with _ | _ | k
  · exact (Nat.not_succ_le_zero 0 h1).elim
  · have hprim : s₁.primCoordAt 1 hℓ x = s₂.primCoordAt 1 hℓ x :=
      (primCoordAt_congr_ancestors hℓ u hanc x).2 hnx
    change (s₁.primOneToCoordOneEquiv (s₁.primCoordAt 1 hℓ x)).quot =
      (s₂.primOneToCoordOneEquiv (s₂.primCoordAt 1 hℓ x)).quot
    rw [primOneToCoordOneEquiv_apply, primOneToCoordOneEquiv_apply, ← hprim]
    rfl
  · have hm_lt : k + 1 < P.depth := Nat.lt_of_succ_le hℓ
    have hprim : s₁.primCoordAt (k + 2) hℓ x = s₂.primCoordAt (k + 2) hℓ x :=
      (primCoordAt_congr_ancestors hℓ u hanc x).2 hnx
    have heq_m := levelCoordEquiv_congr_ancestors (s₁ := s₁) (s₂ := s₂)
      (Nat.succ_pos k) hm_lt.le (P.parentNode (k + 1) u)
      (fun j hj => by
        rw [← P.ancestorAt_succ hj u]
        exact hanc j (Nat.lt_succ_of_le hj))
      x ((s₁.parentNode_nodeAt hℓ x).symm.trans (congrArg (P.parentNode (k + 1)) hnx))
    obtain ⟨-, -, hr1⟩ := s₁.primSuccToIdRemEquiv_apply (Nat.succ_pos k) hm_lt
      (s₁.primCoordAt (k + 2) hℓ x)
    obtain ⟨-, -, hr2⟩ := s₂.primSuccToIdRemEquiv_apply (Nat.succ_pos k) hm_lt
      (s₁.primCoordAt (k + 2) hℓ x)
    dsimp only [quotAt]
    rw [s₁.levelCoordEquiv_succ (Nat.succ_pos k) hm_lt,
      s₂.levelCoordEquiv_succ (Nat.succ_pos k) hm_lt,
      Equiv.trans_apply, Equiv.trans_apply, stepCoordEquiv_apply, stepCoordEquiv_apply]
    dsimp only
    rw [← s₁.primCoordAt_succ_succ hℓ x, ← s₂.primCoordAt_succ_succ hℓ x, ← hprim]
    apply congrArg (fun p => quotMergeEquiv (P := P) (Nat.succ_pos k) p)
    exact Prod.ext (congrArg LevelCoord.quot heq_m) (Fin.ext (hr1.trans hr2.symm))

/-- Global seed-goodness invariant on an active padded set `S`: `#S ∈ [nLow 0, nHigh 0]` and
every node `(ℓ, u)` (`0 ≤ ℓ ≤ depth`) satisfies `IsGoodNodeSeed` on `primSetAt S ℓ hℓ u`. -/
@[expose]
def AllGoodSeeds (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv)) : Prop :=
  (P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0) ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ u) (seeds.primSetAt S ℓ hℓ u)

/-- At a level `k + 1`, a good seed at `u` makes `idAt (k + 1)` injective on the active set of `u`
whenever the primary coordinates are injective there. -/
private theorem injOn_idAt_succ_of_good (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {k : ℕ} (hk : k + 1 ≤ P.depth) {u : Fin (P.numNodes (k + 1))}
    (hinj : Set.InjOn (fun x => (seeds.primCoordAt (k + 1) hk x).2) (seeds.activeAt S (k + 1) hk u))
    (hg : P.IsGoodNodeSeed (k + 1) (seeds.seed (k + 1) hk u) (seeds.primSetAt S (k + 1) hk u)) :
    Set.InjOn (seeds.idAt (k + 1) (by omega) hk) (seeds.activeAt S (k + 1) hk u) := by
  have hhead_inj : Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))
        (P.idSeedOfNodeSeed (seeds.seed (k + 1) hk u)))
      (seeds.primSetAt S (k + 1) hk u : Set (P.PrimId (k + 1))) := by
    rcases hs : seeds.seed (k + 1) hk u with _ | ⟨_, idS, _⟩ | ⟨_, idS⟩
    · rw [hs] at hg; exact hg.1
    · rw [hs] at hg; exact hg
  intro x hx y hy hxy
  have hnx : seeds.nodeAt (k + 1) hk x = u := (mem_activeAt_iff.mp hx).2
  have hny : seeds.nodeAt (k + 1) hk y = u := (mem_activeAt_iff.mp hy).2
  rw [seeds.idAt_succ_eq_idCompressorHead hk x, seeds.idAt_succ_eq_idCompressorHead hk y,
    hnx, hny] at hxy
  exact hinj hx hy (hhead_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy)

/-- The keys routed to a level-`(m + 1)` node `u` are those at its parent whose computed branch
`head x` is `u`'s branch, provided `head` determines the child node there. -/
private theorem activeAt_succ_eq_filter (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    {m : ℕ} (hm : m + 1 ≤ P.depth) (u : Fin (P.numNodes (m + 1)))
    (head : Fin P.paddedUniv → Fin (2 ^ P.branchBits m))
    (hnode : ∀ x, seeds.nodeAt m (by omega) x = P.parentNode m u →
      seeds.nodeAt (m + 1) hm x = P.childNodeEquiv m (P.parentNode m u, head x)) :
    seeds.activeAt S (m + 1) hm u = (seeds.activeAt S m (by omega) (P.parentNode m u)).filter
      fun x => head x = P.childBranch m u := by
  ext x
  simp only [mem_activeAt_iff, mem_filter]
  constructor
  · rintro ⟨hxS, hx⟩
    have hp : seeds.nodeAt m (by omega) x = P.parentNode m u := by
      rw [← seeds.parentNode_nodeAt hm x, hx]
    refine ⟨⟨hxS, hp⟩, ?_⟩
    simpa only [childBranch_childNodeEquiv, hx] using (congrArg (P.childBranch m) (hnode x hp)).symm
  · rintro ⟨⟨hxS, hp⟩, hb⟩
    exact ⟨hxS, by rw [hnode x hp, hb, childNodeEquiv_parent_branch]⟩

/-- At level `1`, the number of active keys routed to `u_next` equals the root-router bucket load
at `childBranch 0 u_next` on `primSetAt S 0 _ (parentNode 0 u_next)`. -/
theorem card_activeAt_one_eq_bucketLoad (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (u_next : Fin (P.numNodes 1))
    {r₀ : P.RouterSeed 0}
    (hs0 : seeds.seed 0 (Nat.zero_le _) (P.parentNode 0 u_next) = .top r₀) :
    #(seeds.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u_next) =
      FeistelPerm.bucketLoad (P.routerRound 0 r₀)
        (seeds.primSetAt S 0 (Nat.zero_le _) (P.parentNode 0 u_next))
        (P.childBranch 0 u_next) := by
  let u_m := P.parentNode 0 u_next
  let f0 : Fin P.paddedUniv → P.PrimId 0 := fun x => (seeds.primCoordAt 0 (Nat.zero_le _) x).2
  have hf0_inj : Set.InjOn f0 (seeds.activeAt S 0 (Nat.zero_le _) u_m) := fun x _ y _ hxy =>
    P.paddedToPrimZeroEquiv.injective (Prod.ext (Subsingleton.elim _ _) hxy)
  have hset0 : seeds.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u_next =
      (seeds.activeAt S 0 (Nat.zero_le _) u_m).filter fun x =>
        FeistelPerm.feistelHead (P.routerRound 0 r₀) (f0 x) = P.childBranch 0 u_next :=
    seeds.activeAt_succ_eq_filter (Nat.one_le_of_lt P.two_le_depth) u_next _ fun x _ => by
      have hp0 : (P.paddedToPrimZeroEquiv x).1 = u_m := Subsingleton.elim _ _
      change (seeds.primZeroToOneEquiv (P.paddedToPrimZeroEquiv x)).1 = _
      rw [seeds.primZeroToOneEquiv_fst, hp0, hs0]
      rfl
  rw [hset0, ← card_image_of_injOn (hf0_inj.mono (filter_subset _ _))]
  dsimp only [FeistelPerm.bucketLoad, primSetAt]
  rw [Finset.filter_image]

/-- At level `k + 2 ≤ depth`, when level-`k + 1` IDs on `activeAt S (k + 1)` are injective,
the number of active keys routed to child `childNodeEquiv (k + 1) (u_m, b)` equals the bucket
load at branch `b` on the bit-aligned compressed IDs. -/
theorem card_activeAt_succ_succ_eq_bucketLoad (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {k : ℕ} (hℓ : k + 2 ≤ P.depth)
    (u_m : Fin (P.numNodes (k + 1))) (b : Fin (2 ^ P.branchBits (k + 1)))
    (hinj_id : Set.InjOn (seeds.idAt (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hℓ))
      (seeds.activeAt S (k + 1) (Nat.le_of_succ_le hℓ) u_m))
    {idS_m : FeistelPerm.IdCompressorSeed (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))}
    {r_m : P.RouterSeed (k + 1)}
    (hsm : seeds.seed (k + 1) (Nat.le_of_succ_le hℓ) u_m = .inner hℓ idS_m r_m)
    (hsL : P.branchBits (k + 1) ≤ P.idBits (k + 1)) :
    let S_id := ((seeds.primSetAt S (k + 1) (Nat.le_of_succ_le hℓ) u_m).image
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS_m)).map
      (FeistelPerm.bitDomainEquiv (s := P.branchBits (k + 1)) (L := P.idBits (k + 1))
        hsL).toEmbedding
    #(seeds.activeAt S (k + 2) hℓ (P.childNodeEquiv (k + 1) (u_m, b))) =
      FeistelPerm.bucketLoad (P.routerRound (k + 1) r_m) S_id b := by
  intro S_id
  let u_next := P.childNodeEquiv (k + 1) (u_m, b)
  let f_emb : Fin P.paddedUniv →
      Fin (2 ^ P.branchBits (k + 1)) × Fin (P.routerRightUniv (k + 1)) :=
    fun x =>
      FeistelPerm.bitDomainEquiv hsL (seeds.idAt (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hℓ) x)
  have hf_inj : Set.InjOn f_emb (seeds.activeAt S (k + 1) (Nat.le_of_succ_le hℓ) u_m) :=
    fun x hx y hy h => hinj_id hx hy ((FeistelPerm.bitDomainEquiv hsL).injective h)
  have hSid_eq :
      S_id = (seeds.activeAt S (k + 1) (Nat.le_of_succ_le hℓ) u_m).image f_emb := by
    simp only [S_id, primSetAt, Finset.map_eq_image, Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    have hnx : seeds.nodeAt (k + 1) (Nat.le_of_succ_le hℓ) x = u_m := (mem_activeAt_iff.mp hx).2
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, f_emb]
    rw [seeds.idAt_succ_eq_idCompressorHead (Nat.le_of_succ_le hℓ) x, hnx, hsm]
    rfl
  have hset_eq : seeds.activeAt S (k + 2) hℓ u_next =
      (seeds.activeAt S (k + 1) (Nat.le_of_succ_le hℓ) u_m).filter fun x =>
        FeistelPerm.feistelHead (P.routerRound (k + 1) r_m) (f_emb x) = b := by
    have hfilt := seeds.activeAt_succ_eq_filter (S := S) hℓ u_next
        (fun x => FeistelPerm.feistelHead (P.routerRound (k + 1) r_m) (f_emb x)) fun x hpm => by
      rw [P.parentNode_childNodeEquiv] at hpm
      change (seeds.routeIdToPrimEquiv (Nat.succ_pos k) hℓ
          ((seeds.levelCoordEquiv (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hℓ) x).node,
            seeds.idAt (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hℓ) x)).1 = _
      rw [seeds.routeIdToPrimEquiv_fst (Nat.succ_pos k) hℓ hsL rfl,
        seeds.levelCoordEquiv_node (Nat.succ_pos k) (Nat.le_of_succ_le hℓ) x, hpm, hsm,
        P.parentNode_childNodeEquiv]
      rfl
    rwa [P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv] at hfilt
  rw [hset_eq, ← card_image_of_injOn (hf_inj.mono (filter_subset _ _))]
  dsimp only [FeistelPerm.bucketLoad]
  rw [hSid_eq, Finset.filter_image]

/-- Strict-ancestor goodness for any level-`ℓ` node `v` in `InSubtree ℓ₀ u₀` when `s` agrees with
`base` at levels `< ℓ₀`, is good inside `InSubtree ℓ₀ u₀` at levels `< ℓ`, and `base` is good
along `u₀`'s strict ancestors `< ℓ₀`. -/
theorem ancestorsGood_of_subtree_and_base {s base : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {ℓ₀ ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} {v : Fin (P.numNodes ℓ)} (hv : P.InSubtree ℓ₀ u₀ ℓ v)
    (hout : ∀ (j : ℕ) (hj : j < ℓ₀) (w : Fin (P.numNodes j)),
      s.seed j (hj.le.trans (hv.1.trans hℓ)) w = base.seed j (hj.le.trans (hv.1.trans hℓ)) w)
    (hsub : ∀ (j : ℕ) (hj : j < ℓ) (w : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j w →
        P.IsGoodNodeSeed j (s.seed j (hj.le.trans hℓ) w) (s.primSetAt S j (hj.le.trans hℓ) w))
    (hanc₀ : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (base.seed j (hj.le.trans (hv.1.trans hℓ)) (P.ancestorAt hj.le u₀))
        (base.primSetAt S j (hj.le.trans (hv.1.trans hℓ)) (P.ancestorAt hj.le u₀))) :
    ∀ (j : ℕ) (hj : j < ℓ),
      P.IsGoodNodeSeed j (s.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le v))
        (s.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le v)) := by
  intro j hj
  by_cases h0j : ℓ₀ ≤ j
  · exact hsub j hj (P.ancestorAt hj.le v)
      ⟨h0j, by rw [P.ancestorAt_trans h0j hj.le v]; exact hv.2⟩
  · have hjlt : j < ℓ₀ := Nat.lt_of_not_ge h0j
    have htr : P.ancestorAt hj.le v = P.ancestorAt hjlt.le u₀ := by
      rw [← hv.2, P.ancestorAt_trans hjlt.le hv.1 v]
    rw [hout j hjlt _,
      primSetAt_congr_ancestors S (hj.le.trans hℓ) _ fun i hi => hout i (hi.trans hjlt) _,
      htr]
    exact hanc₀ j hjlt

/-- Unpacks strict-ancestor goodness at `(m + 1, u)` into strict-ancestor goodness and node
goodness at `(m, parentNode m u)`. -/
private theorem ancestorsGood_parent (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
    {m : ℕ} (hℓ : m + 1 ≤ P.depth) (u : Fin (P.numNodes (m + 1)))
    (hanc : ∀ (j : ℕ) (hj : j < m + 1),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
        (seeds.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le u))) :
    (∀ (j : ℕ) (hj : j < m),
      P.IsGoodNodeSeed j
        (seeds.seed j (hj.le.trans (Nat.le_of_succ_le hℓ)) (P.ancestorAt hj.le (P.parentNode m u)))
        (seeds.primSetAt S j (hj.le.trans (Nat.le_of_succ_le hℓ))
          (P.ancestorAt hj.le (P.parentNode m u)))) ∧
    P.IsGoodNodeSeed m (seeds.seed m (Nat.le_of_succ_le hℓ) (P.parentNode m u))
      (seeds.primSetAt S m (Nat.le_of_succ_le hℓ) (P.parentNode m u)) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [show P.ancestorAt hj.le (P.parentNode m u) = P.ancestorAt (Nat.le_succ_of_le hj.le) u from
      (P.ancestorAt_succ hj.le u).symm]
    exact hanc j (Nat.lt_succ_of_lt hj)
  · simpa using hanc m (Nat.lt_succ_self m)

/-- Ancestor-local injectivity of primary coordinates and (when `u`'s seed is good) level-`ℓ`
compressed IDs, independent of top-level set cardinality `#S`. -/
private theorem ancestorsGood_inj_aux (seeds : P.SeedAssignment) (S : Finset (Fin P.paddedUniv)) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      (∀ (j : ℕ) (hj : j < ℓ),
        P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
          (seeds.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le u))) →
      Set.InjOn (fun x => (seeds.primCoordAt ℓ hℓ x).2) (seeds.activeAt S ℓ hℓ u) ∧
      (P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ u) (seeds.primSetAt S ℓ hℓ u) →
        ∀ h1 : 1 ≤ ℓ, Set.InjOn (seeds.idAt ℓ h1 hℓ) (seeds.activeAt S ℓ hℓ u)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ u₀ _
    exact ⟨fun x _ y _ hxy =>
        P.paddedToPrimZeroEquiv.injective (Prod.ext (Subsingleton.elim _ _) hxy),
      fun _ h1 => False.elim (by omega)⟩
  | succ m ih =>
    intro hℓ u_next hanc
    let u_m := P.parentNode m u_next
    obtain ⟨hanc_m, hgm⟩ := seeds.ancestorsGood_parent S hℓ u_next hanc
    have hinj_id_m_opt := (ih (by omega) u_m hanc_m).2 hgm
    cases m with
    | zero =>
      have hinj1 : Set.InjOn (fun x => (seeds.primCoordAt 1 hℓ x).2)
          (seeds.activeAt S 1 hℓ u_next) := fun x hx y hy hxy =>
        (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).injective
          (Prod.ext ((mem_activeAt_iff.mp hx).2.trans (mem_activeAt_iff.mp hy).2.symm) hxy)
      exact ⟨hinj1, fun hg1 _ => seeds.injOn_idAt_succ_of_good (k := 0) hℓ hinj1 hg1⟩
    | succ k =>
      have h1_m : 1 ≤ k + 1 := Nat.succ_pos k
      have hlt_m : k + 1 < P.depth := by omega
      have hinj_id_m := hinj_id_m_opt h1_m
      have hinj_prim_next : Set.InjOn (fun x => (seeds.primCoordAt (k + 2) hℓ x).2)
          (seeds.activeAt S (k + 2) hℓ u_next) := fun x hx y hy hxy => by
        have hx_m : x ∈ seeds.activeAt S (k + 1) hlt_m.le u_m := by
          simpa [u_m] using seeds.activeAt_subset_ancestor (Nat.le_succ (k + 1)) hℓ u_next hx
        have hy_m : y ∈ seeds.activeAt S (k + 1) hlt_m.le u_m := by
          simpa [u_m] using seeds.activeAt_subset_ancestor (Nat.le_succ (k + 1)) hℓ u_next hy
        exact hinj_id_m hx_m hy_m (congrArg Prod.snd
          ((seeds.routeIdToPrimEquiv h1_m hlt_m).injective
            (Prod.ext ((mem_activeAt_iff.mp hx).2.trans (mem_activeAt_iff.mp hy).2.symm) hxy)))
      exact ⟨hinj_prim_next,
        fun hg_next _ => seeds.injOn_idAt_succ_of_good (k := k + 1) hℓ hinj_prim_next hg_next⟩

/-- Whenever every strict ancestor `j < ℓ` of `u` has a good seed on `S` (without requiring
`#S ∈ [nLow 0, nHigh 0]`), `(primCoordAt ℓ hℓ ·).2` is injective on `activeAt S ℓ hℓ u`. -/
theorem injOn_primCoordAt_of_ancestorsGood (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
        (seeds.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le u))) :
    Set.InjOn (fun x => (seeds.primCoordAt ℓ hℓ x).2) (seeds.activeAt S ℓ hℓ u) :=
  (seeds.ancestorsGood_inj_aux S ℓ hℓ u hanc).1

/-- Ancestor-local routing invariants at `(ℓ, u)`: whenever `#S ∈ [nLow 0, nHigh 0]` and every
strict ancestor `j < ℓ` of `u` satisfies `IsGoodNodeSeed`, `(primCoordAt ℓ hℓ ·).2` is injective on
`activeAt S ℓ hℓ u`, `nLow ℓ ≤ #(activeAt S ℓ hℓ u) ≤ nHigh ℓ`, and (if `u`'s seed is good) `idAt ℓ`
is injective on `activeAt S ℓ hℓ u`. -/
theorem ancestorsGood_invariants (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hcard0 : P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      (∀ (j : ℕ) (hj : j < ℓ),
        P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
          (seeds.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le u))) →
      Set.InjOn (fun x => (seeds.primCoordAt ℓ hℓ x).2) (seeds.activeAt S ℓ hℓ u) ∧
      (P.nLow ℓ ≤ #(seeds.activeAt S ℓ hℓ u) ∧ #(seeds.activeAt S ℓ hℓ u) ≤ P.nHigh ℓ) ∧
      (P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ u) (seeds.primSetAt S ℓ hℓ u) →
        ∀ h1 : 1 ≤ ℓ, Set.InjOn (seeds.idAt ℓ h1 hℓ) (seeds.activeAt S ℓ hℓ u)) := by
  intro ℓ hℓ u hanc
  obtain ⟨hinj_prim, hinj_id⟩ := seeds.ancestorsGood_inj_aux S ℓ hℓ u hanc
  refine ⟨hinj_prim, ?_, hinj_id⟩
  cases ℓ with
  | zero =>
    rw [seeds.activeAt_zero S u]
    exact hcard0
  | succ m =>
    let u_m := P.parentNode m u
    obtain ⟨hanc_m, hgm⟩ := seeds.ancestorsGood_parent S hℓ u hanc
    cases m with
    | zero =>
      rcases hs0 : seeds.seed 0 (Nat.zero_le _) u_m with ⟨r₀⟩
      rw [hs0] at hgm
      exact (seeds.card_activeAt_one_eq_bucketLoad S u hs0).symm ▸ hgm (P.childBranch 0 u)
    | succ k =>
      have hlt_m : k + 1 < P.depth := by omega
      have hinj_id_m := (seeds.ancestorsGood_inj_aux S (k + 1) hlt_m.le u_m hanc_m).2 hgm
        (Nat.succ_pos k)
      rcases hsm : seeds.seed (k + 1) hlt_m.le u_m with _ | ⟨_, idS_m, r_m⟩ | ⟨hge, _⟩
      · rw [hsm] at hgm
        have hsL : P.branchBits (k + 1) ≤ P.idBits (k + 1) := by
          have := P.idBits_step_le (k + 1) (Nat.succ_pos k) hlt_m
          omega
        have hcard := seeds.card_activeAt_succ_succ_eq_bucketLoad S hℓ u_m (P.childBranch (k + 1) u)
          hinj_id_m hsm hsL
        rw [P.childNodeEquiv_parent_branch] at hcard
        exact hcard.symm ▸ hgm.2 (P.childBranch (k + 1) u)
      · exact False.elim (hge hlt_m)

/-- Whenever `#S ∈ [nLow 0, nHigh 0]` and every strict ancestor `j < ℓ` of `u` has a good seed on
`S`, the routed primitive-ID set `seeds.primSetAt S ℓ hℓ u` has cardinality in
`[nLow ℓ, nHigh ℓ]`. -/
theorem card_primSetAt_bounds_of_ancestorsGood (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} (hcard0 : P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
        (seeds.primSetAt S j (hj.le.trans hℓ) (P.ancestorAt hj.le u))) :
    P.nLow ℓ ≤ #(seeds.primSetAt S ℓ hℓ u) ∧ #(seeds.primSetAt S ℓ hℓ u) ≤ P.nHigh ℓ := by
  obtain ⟨hinj, hbds, _⟩ := seeds.ancestorsGood_invariants hcard0 ℓ hℓ u hanc
  rwa [primSetAt, card_image_of_injOn hinj]

theorem allGoodSeeds_invariants (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    Set.InjOn (fun x => (seeds.primCoordAt ℓ hℓ x).2) (seeds.activeAt S ℓ hℓ u) ∧
    (P.nLow ℓ ≤ #(seeds.activeAt S ℓ hℓ u) ∧ #(seeds.activeAt S ℓ hℓ u) ≤ P.nHigh ℓ) ∧
    (∀ h1 : 1 ≤ ℓ, Set.InjOn (seeds.idAt ℓ h1 hℓ) (seeds.activeAt S ℓ hℓ u)) :=
  let ⟨h1, h2, h3⟩ := seeds.ancestorsGood_invariants hgood.1 ℓ hℓ u
    fun j hj => hgood.2 j (hj.le.trans hℓ) (P.ancestorAt hj.le u)
  ⟨h1, h2, h3 (hgood.2 ℓ hℓ u)⟩

theorem card_primSetAt_eq (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    #(seeds.primSetAt S ℓ hℓ u) = #(seeds.activeAt S ℓ hℓ u) :=
  card_image_of_injOn (seeds.allGoodSeeds_invariants hgood ℓ hℓ u).1

theorem load_bounds_of_allGoodSeeds (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    P.nLow ℓ ≤ #(seeds.activeAt S ℓ hℓ u) ∧ #(seeds.activeAt S ℓ hℓ u) ≤ P.nHigh ℓ :=
  (seeds.allGoodSeeds_invariants hgood ℓ hℓ u).2.1

theorem injOn_idAt_activeAt (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    Set.InjOn (seeds.idAt ℓ h1 hℓ) (seeds.activeAt S ℓ hℓ u) :=
  (seeds.allGoodSeeds_invariants hgood ℓ hℓ u).2.2 h1

/-- Under `AllGoodSeeds S`, a key `x ∈ activeAt S ℓ u`'s level-`ℓ` ID belongs to the image of a
filtered subset `(activeAt S ℓ u).filter p` iff `p x` holds. -/
theorem mem_image_idAt_filter_iff (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    {u : Fin (P.numNodes ℓ)} {p : Fin P.paddedUniv → Prop} [DecidablePred p]
    {x : Fin P.paddedUniv} (hx : x ∈ seeds.activeAt S ℓ hℓ u) :
    seeds.idAt ℓ h1 hℓ x ∈ ((seeds.activeAt S ℓ hℓ u).filter p).image (seeds.idAt ℓ h1 hℓ) ↔
      p x := by
  rw [← mem_coe, coe_image,
    (seeds.injOn_idAt_activeAt hgood h1 hℓ u).mem_image_iff
      (coe_subset.mpr (filter_subset _ _)) (mem_coe.mpr hx),
    mem_coe, mem_filter]
  exact and_iff_right hx

/-- Erasing a key `z ∈ S` preserves `AllGoodSeeds` iff the top-level load stays at least
`P.nLow 0` and every node along `z`'s root-to-leaf path (`1 ≤ j ≤ depth`) currently holds
strictly more than `P.nLow j` keys. -/
theorem allGoodSeeds_erase_iff (seeds : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {z : Fin P.paddedUniv} (hz : z ∈ S) :
    seeds.AllGoodSeeds (S.erase z) ↔
      P.nLow 0 ≤ #(S.erase z) ∧
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hj : j ≤ P.depth),
        P.nLow j < #(seeds.activeAt S j hj (seeds.nodeAt j hj z)) := by
  constructor
  · intro hgood'
    refine ⟨hgood'.1.1, fun j _ hj => ?_⟩
    have hlo := (seeds.load_bounds_of_allGoodSeeds hgood' hj (seeds.nodeAt j hj z)).1
    rw [seeds.activeAt_erase] at hlo
    exact hlo.trans_lt (card_erase_lt_of_mem (mem_activeAt_iff.mpr ⟨hz, rfl⟩))
  · rintro ⟨hlo0, hgt⟩
    have hload_erase : ∀ {j : ℕ} (_hj1 : 1 ≤ j) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
        P.nLow j ≤ #(seeds.activeAt (S.erase z) j hj w) ∧
        #(seeds.activeAt (S.erase z) j hj w) ≤ P.nHigh j := fun {j} hj1 hj w => by
      have hb := seeds.load_bounds_of_allGoodSeeds hgood hj w
      rw [seeds.activeAt_erase]
      refine ⟨?_, (card_erase_le ..).trans hb.2⟩
      by_cases hw : w = seeds.nodeAt j hj z
      · subst hw
        have := hgt j hj1 hj
        rw [card_erase_of_mem (mem_activeAt_iff.mpr ⟨hz, rfl⟩)]; omega
      · rw [erase_eq_of_notMem (by grind)]; exact hb.1
    refine ⟨⟨hlo0, (card_erase_le ..).trans hgood.1.2⟩, fun ℓ hℓ u => ?_⟩
    have hg := hgood.2 ℓ hℓ u
    have hsub : seeds.primSetAt (S.erase z) ℓ hℓ u ⊆ seeds.primSetAt S ℓ hℓ u :=
      image_subset_image (seeds.activeAt_erase S z hℓ u ▸ erase_subset _ _)
    cases ℓ with
    | zero =>
      rcases hs0 : seeds.seed 0 hℓ u with ⟨r₀⟩
      intro b
      let u₁ := P.childNodeEquiv 0 (u, b)
      have hcard := seeds.card_activeAt_one_eq_bucketLoad (S.erase z) u₁
        (by rwa [P.parentNode_childNodeEquiv])
      rw [P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv] at hcard
      exact hcard ▸ hload_erase le_rfl (Nat.one_le_of_lt P.two_le_depth) u₁
    | succ k =>
      rcases hsk : seeds.seed (k + 1) hℓ u with _ | ⟨hlt, idS, r⟩ | ⟨hge, idS⟩
      · rw [hsk] at hg
        refine ⟨hg.1.mono (Finset.coe_subset.mpr hsub), fun b => ?_⟩
        have hsL : P.branchBits (k + 1) ≤ P.idBits (k + 1) := by
          have := P.idBits_step_le (k + 1) (Nat.succ_pos k) hlt
          omega
        have hinj_erase : Set.InjOn (seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le)
            (seeds.activeAt (S.erase z) (k + 1) hlt.le u) := by
          rw [seeds.activeAt_erase]
          exact (seeds.injOn_idAt_activeAt hgood (Nat.succ_pos k) hlt.le u).mono
            (Finset.coe_subset.mpr (erase_subset _ _))
        have hcard := seeds.card_activeAt_succ_succ_eq_bucketLoad (S.erase z) hlt u b
          hinj_erase hsk hsL
        dsimp only
        dsimp only at hcard
        rw [← hcard]
        exact hload_erase (by omega) hlt (P.childNodeEquiv (k + 1) (u, b))
      · rw [hsk] at hg
        exact hg.mono (Finset.coe_subset.mpr hsub)

end SeedAssignment

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
