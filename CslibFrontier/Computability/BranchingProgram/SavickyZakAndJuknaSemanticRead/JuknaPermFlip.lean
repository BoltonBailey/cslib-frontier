/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.JuknaUpper
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.Intervals
import Mathlib.Tactic.Linarith

/-!
# Exact midpoint rectangle covers and flip-embedding of `outDegOneHamMatrix` into permutations

Establishes:
1. Exact midpoint `(m / 2)`-rectangle covers (`IsCoordRect`, `ncard_coordRect_le_slice_prod`) for
   syntactic read-once `NBP`s.
2. Flip-embedding `{X | outDegOneHamMatrix n X = true}` into permutation matrices
   (`permMatrixOf`, `exists_permMatrix_rect_cover_of_outDegOneHam`,
   `factorial_sub_two_le_ncard_outDegOneHam`).
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms.JuknaInternal

open Finset

/-! ### Coordinate rectangles and exact midpoint `(m / 2)`-rectangle cover for read-once `NBP` -/

/-- A set `R ⊆ (Fin m → Bool)` is an `A`-coordinate rectangle if membership splits into a predicate
depending only on coordinates in `A` and a predicate depending only on coordinates outside `A`. -/
@[expose] def IsCoordRect {m : ℕ} (A : Finset (Fin m)) (R : Set (Fin m → Bool)) : Prop :=
  ∃ predA predB : (Fin m → Bool) → Prop,
    R = {x | predA x ∧ predB x} ∧
    (∀ x y, (∀ i ∈ A, x i = y i) → (predA x ↔ predA y)) ∧
    (∀ x y, (∀ i ∉ A, x i = y i) → (predB x ↔ predB y))

open scoped Classical in
/-- `S`-coordinate slice of `R'` through basepoint `x₀`: all `u ∈ R'` agreeing with `x₀` outside
`S`. -/
@[expose] noncomputable def coordSlice {m : ℕ} (x₀ : Fin m → Bool)
    (R' : Set (Fin m → Bool)) (S : Finset (Fin m)) : Finset (Fin m → Bool) :=
  univ.filter fun u => (∀ idx ∉ S, u idx = x₀ idx) ∧ u ∈ R'

/-- Any `A`-coordinate rectangle containing `x₀` has size at most the product of its `A`-slice and
`Aᶜ`-slice through `x₀`. -/
theorem ncard_coordRect_le_slice_prod {m : ℕ} (A : Finset (Fin m))
    {R' : Set (Fin m → Bool)} (hrect : IsCoordRect A R')
    {x₀ : Fin m → Bool} (hx₀R : x₀ ∈ R') :
    R'.ncard ≤ (coordSlice x₀ R' A).card * (coordSlice x₀ R' Aᶜ).card := by
  classical
  obtain ⟨pA, pB, hR_eq, hpA, hpB⟩ := hrect
  have hx₀_ab : pA x₀ ∧ pB x₀ := by rwa [hR_eq] at hx₀R
  let toPair (z : Fin m → Bool) : (Fin m → Bool) × (Fin m → Bool) :=
    (fun i => if i ∈ A then z i else x₀ i, fun i => if i ∈ A then x₀ i else z i)
  have hmaps :
      toPair '' R' ⊆ (((coordSlice x₀ R' A ×ˢ coordSlice x₀ R' Aᶜ) : Finset _) : Set _) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_ab : pA z ∧ pB z := by rwa [hR_eq] at hz
    rw [mem_coe, mem_product]
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [toPair, hi], ?_⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [toPair, not_not.mp (by simpa using hi)], ?_⟩⟩
    · rw [hR_eq]
      exact ⟨(hpA _ z fun i hi => by simp [toPair, hi]).mpr hz_ab.1,
        (hpB _ x₀ fun i hi => by simp [toPair, hi]).mpr hx₀_ab.2⟩
    · rw [hR_eq]
      exact ⟨(hpA _ x₀ fun i hi => by simp [toPair, hi]).mpr hx₀_ab.1,
        (hpB _ z fun i hi => by simp [toPair, hi]).mpr hz_ab.2⟩
  have hinj : Set.InjOn toPair R' := fun z₁ _ z₂ _ heq => funext fun i => by
    by_cases hi : i ∈ A
    · simpa [toPair, hi] using congrFun (congrArg Prod.fst heq) i
    · simpa [toPair, hi] using congrFun (congrArg Prod.snd heq) i
  calc R'.ncard = (toPair '' R').ncard := hinj.ncard_image.symm
    _ ≤ (((coordSlice x₀ R' A ×ˢ coordSlice x₀ R' Aᶜ) : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hmaps (Set.toFinite _)
    _ = (coordSlice x₀ R' A ×ˢ coordSlice x₀ R' Aᶜ).card := Set.ncard_coe_finset _
    _ = (coordSlice x₀ R' A).card * (coordSlice x₀ R' Aᶜ).card := card_product _ _

section ReadOneExactCover

private def edgeVarSet {m s : ℕ} {α : Type*} {P : NBP (Fin m) α s} (e : NBP.Edge P) :
    Finset (Fin m) :=
  match e.label with
  | none => ∅
  | some (i, _) => {i}

private theorem card_edgeVarSet_le {m s : ℕ} {α : Type*} {P : NBP (Fin m) α s}
    (e : NBP.Edge P) : (edgeVarSet e).card ≤ 1 := by
  unfold edgeVarSet
  cases e.label <;> simp

private theorem nbp_walk_active_iff_of_eq_on_reachVars {m s : ℕ} {P : NBP (Fin m) Bool s}
    {u v : Fin s} (π : NBP.Walk P u v) {x y : Fin m → Bool}
    (hxy : ∀ i ∈ P.reachVars u v, x i = y i) :
    π.Active x ↔ π.Active y := by
  rw [π.active_iff_all_tests x, π.active_iff_all_tests y]
  simp only [List.all_eq_true, decide_eq_true_eq]
  have hmem : ∀ p ∈ π.tests, x p.1 = y p.1 := fun p hp =>
    hxy p.1 ((P.mem_reachVars).mpr ⟨π, List.mem_map_of_mem hp⟩)
  exact ⟨fun h p hp => (hmem p hp).symm.trans (h p hp), fun h p hp => (hmem p hp).trans (h p hp)⟩

private theorem nbp_walk_exists_crossing {m s : ℕ} {P : NBP (Fin m) Bool s} {x : Fin m → Bool}
    (Q : Fin s → Prop) {u v : Fin s} (σ : NBP.Walk P u v)
    (hQu : Q u) (hQv : ¬ Q v) (hact : σ.Active x) :
    ∃ (e : NBP.Edge P) (σ₁ : NBP.Walk P u e.tail) (σ₂ : NBP.Walk P e.head v),
      Q e.tail ∧ ¬ Q e.head ∧ σ₁.Active x ∧ e.on x = true ∧ σ₂.Active x := by
  classical
  induction σ with
  | nil _ => exact absurd hQu hQv
  | cons e ht hh rest ih =>
    subst ht hh
    obtain ⟨he_on, hrest⟩ := hact
    by_cases hw : Q e.head
    · obtain ⟨e', σ₁', σ₂', hQt, hQh, ha1, hon, ha2⟩ := ih hw hQv hrest
      exact ⟨e', .cons e rfl rfl σ₁', σ₂', hQt, hQh, ⟨he_on, ha1⟩, hon, ha2⟩
    · exact ⟨e, .nil e.tail, rest, hQu, hw, trivial, he_on, hrest⟩

private theorem nbp_readOne_append_disjoint {m s : ℕ} {P : NBP (Fin m) Bool s}
    (hread : P.IsReadK 1) {u : Fin s} (σ₁ : NBP.Walk P P.sourceNode u)
    (σ₂ : NBP.Walk P u P.targetNode) {i : Fin m}
    (h1 : i ∈ σ₁.tests.map Prod.fst) (h2 : i ∈ σ₂.tests.map Prod.fst) : False := by
  have hfull := (P.isReadK_iff_walks).mp hread (σ₁.append σ₂) i
  rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hfull
  have := List.count_pos_iff.mpr h1
  have := List.count_pos_iff.mpr h2
  omega

private theorem nbp_readOne_reachVars_disjoint {m s : ℕ} {P : NBP (Fin m) Bool s}
    (hread : P.IsReadK 1) (v : Fin s) :
    Disjoint (P.reachVars P.sourceNode v) (P.reachVars v P.targetNode) :=
  disjoint_left.mpr fun _ hi₁ hi₂ => by
    obtain ⟨σ₁, hσ₁⟩ := (P.mem_reachVars).mp hi₁
    obtain ⟨σ₂, hσ₂⟩ := (P.mem_reachVars).mp hi₂
    exact nbp_readOne_append_disjoint hread σ₁ σ₂ hσ₁ hσ₂

private theorem nbp_readOne_prefix_subset_compl {m s : ℕ} {P : NBP (Fin m) Bool s}
    (hread : P.IsReadK 1) {e : NBP.Edge P} (hsuf : Nonempty (NBP.Walk P e.head P.targetNode)) :
    P.reachVars P.sourceNode e.tail ⊆ (P.reachVars e.head P.targetNode ∪ edgeVarSet e)ᶜ := by
  intro i hi_pre
  obtain ⟨π₂⟩ := hsuf
  obtain ⟨π₁, hπ₁⟩ := (P.mem_reachVars).mp hi_pre
  rw [mem_compl, mem_union]
  rintro (hi_suf | hi_edge)
  · obtain ⟨σ₂, hσ₂⟩ := (P.mem_reachVars).mp hi_suf
    exact nbp_readOne_append_disjoint hread π₁ (.cons e rfl rfl σ₂) hπ₁ <| by
      rw [NBP.Walk.tests, List.map_append]
      exact List.mem_append_right _ hσ₂
  · refine nbp_readOne_append_disjoint hread π₁ (.cons e rfl rfl π₂) hπ₁ ?_
    rw [NBP.Walk.tests, List.map_append]
    refine List.mem_append_left _ ?_
    cases hlab : e.label with
    | none => simp [edgeVarSet, hlab] at hi_edge
    | some p =>
      simp only [edgeVarSet, hlab, mem_singleton] at hi_edge
      simp [hi_edge]

private def validHalfCutEdge {m s : ℕ} (P : NBP (Fin m) Bool s) (e : NBP.Edge P) : Prop :=
  Nonempty (NBP.Walk P P.sourceNode e.tail) ∧
  Nonempty (NBP.Walk P e.head P.targetNode) ∧
  (P.reachVars P.sourceNode e.tail).card ≤ m / 2 ∧
  m / 2 ≤ ((P.reachVars e.head P.targetNode ∪ edgeVarSet e)ᶜ : Finset (Fin m)).card

private theorem isCoordRect_edgeWalkRect {m s : ℕ} {P : NBP (Fin m) Bool s}
    {e : NBP.Edge P} {A : Finset (Fin m)}
    (hpre : P.reachVars P.sourceNode e.tail ⊆ A)
    (hcompl : A ⊆ (P.reachVars e.head P.targetNode ∪ edgeVarSet e)ᶜ) :
    IsCoordRect A {x | (∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active x) ∧
      e.on x = true ∧ ∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active x} := by
  refine ⟨fun x => ∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active x,
    fun x => e.on x = true ∧ ∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active x, rfl,
    fun x y hxy => exists_congr fun π₁ =>
      nbp_walk_active_iff_of_eq_on_reachVars π₁ fun i hi => hxy i (hpre hi),
    fun x y hxy => and_congr ?_ (exists_congr fun π₂ =>
      nbp_walk_active_iff_of_eq_on_reachVars π₂ fun i hi =>
        hxy i fun hA => (mem_compl.mp (hcompl hA)) (subset_union_left hi))⟩
  suffices e.on x = e.on y by rw [this]
  change e.wire.on x = e.wire.on y
  cases hlab : e.wire.label with
  | none => simp [NBP.Wire.on, hlab]
  | some p =>
    have hp_in : p.1 ∈ edgeVarSet e := by
      unfold edgeVarSet NBP.Edge.label
      simp [hlab]
    have hp_not_A : p.1 ∉ A := fun hA => (mem_compl.mp (hcompl hA)) (subset_union_right hp_in)
    simp [NBP.Wire.on, hlab, hxy p.1 hp_not_A]

private theorem exists_validHalfCutEdge_of_accepts {m s : ℕ}
    {P : NBP (Fin m) Bool s} (hread : P.IsReadK 1) (hrej : ∃ y, ¬ P.Accepts y)
    {x : Fin m → Bool} (hx : P.Accepts x) :
    ∃ e : NBP.Edge P, validHalfCutEdge P e ∧
      (∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active x) ∧
      e.on x = true ∧ ∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active x := by
  obtain ⟨π, hπ⟩ := (P.accepts_iff_exists_active_walk x).mp hx
  have hsrc_ne_tgt : P.sourceNode ≠ P.targetNode := fun heq => by
    obtain ⟨y, hy⟩ := hrej
    exact hy ((P.accepts_iff_exists_active_walk y).mpr (heq ▸ ⟨.nil _, trivial⟩))
  by_cases htot : (P.reachVars P.sourceNode P.targetNode).card ≤ m / 2
  · obtain ⟨e, π₁, _, _, hh_not, hπ₁_act, he_on, _⟩ :=
      nbp_walk_exists_crossing (fun w => w ≠ P.targetNode) π hsrc_ne_tgt (not_not.mpr rfl) hπ
    have hh_tgt : e.head = P.targetNode := not_not.mp hh_not
    have hsub_t :=
      P.reachVars_subset_of_hasWalk_right (u := P.sourceNode) ⟨.cons e rfl hh_tgt (.nil _)⟩
    have hedge := card_edgeVarSet_le e
    have hvalid : validHalfCutEdge P e :=
      ⟨⟨π₁⟩, ⟨hh_tgt ▸ .nil _⟩, (card_le_card hsub_t).trans htot, by
        rw [hh_tgt, P.reachVars_self]
        finset_card [edgeVarSet e]⟩
    exact ⟨e, hvalid, ⟨π₁, hπ₁_act⟩, he_on, hh_tgt ▸ ⟨.nil _, trivial⟩⟩
  · obtain ⟨e, π₁, π₂, hle_tail, hgt_head, hπ₁_act, he_on, hπ₂_act⟩ :=
      nbp_walk_exists_crossing (fun w => (P.reachVars P.sourceNode w).card ≤ m / 2) π
        (by simp [P.reachVars_self]) htot hπ
    have hdisj := nbp_readOne_reachVars_disjoint hread e.head
    have hedge := card_edgeVarSet_le e
    have hvalid : validHalfCutEdge P e :=
      ⟨⟨π₁⟩, ⟨π₂⟩, hle_tail, by
        finset_card [P.reachVars P.sourceNode e.head, P.reachVars e.head P.targetNode,
          edgeVarSet e]⟩
    exact ⟨e, hvalid, ⟨π₁, hπ₁_act⟩, he_on, ⟨π₂, hπ₂_act⟩⟩

private theorem exists_exactHalf_rect_cover_of_isReadOne {m s : ℕ}
    (P : NBP (Fin m) Bool s) (hread : P.IsReadK 1) (hrej : ∃ y, ¬ P.Accepts y) :
    ∃ (t : ℕ) (A : Fin t → Finset (Fin m)) (R : Fin t → Set (Fin m → Bool)),
      t ≤ P.wireCount ∧
      (∀ r, (A r).card = m / 2) ∧
      (∀ r, IsCoordRect (A r) (R r)) ∧
      (∀ r, R r ⊆ {x | P.Accepts x}) ∧
      ({x | P.Accepts x} ⊆ ⋃ r : Fin t, R r) := by
  classical
  let E : Finset (NBP.Edge P) := univ.filter (validHalfCutEdge P)
  have hex_Ae (e : ↥E) : ∃ A : Finset (Fin m),
      P.reachVars P.sourceNode e.val.tail ⊆ A ∧
      A ⊆ (P.reachVars e.val.head P.targetNode ∪ edgeVarSet e.val)ᶜ ∧
      A.card = m / 2 := by
    obtain ⟨_, _, hsuf, h1, h2⟩ := mem_filter.mp e.property
    exact exists_subsuperset_card_eq (nbp_readOne_prefix_subset_compl hread hsuf) h1 h2
  choose Ae hAe_pre hAe_compl hAe_card using hex_Ae
  let Re (e : ↥E) : Set (Fin m → Bool) :=
    {x | (∃ π₁ : NBP.Walk P P.sourceNode e.val.tail, π₁.Active x) ∧
      e.val.on x = true ∧ ∃ π₂ : NBP.Walk P e.val.head P.targetNode, π₂.Active x}
  let eqv := Fintype.equivFin ↥E
  refine ⟨Fintype.card ↥E, fun r => Ae (eqv.symm r), fun r => Re (eqv.symm r),
    by calc Fintype.card ↥E = E.card := Fintype.card_coe E
         _ ≤ (univ : Finset (NBP.Edge P)).card := card_le_univ E
         _ = P.wireCount := by rw [card_univ, P.card_edge],
    fun r => hAe_card _, fun r => isCoordRect_edgeWalkRect (hAe_pre _) (hAe_compl _),
    fun r x ⟨⟨π₁, hπ₁⟩, he_on, ⟨π₂, hπ₂⟩⟩ => (P.accepts_iff_exists_active_walk x).mpr
      ⟨π₁.append (.cons (eqv.symm r).val rfl rfl π₂), (π₁.active_append x _).mpr ⟨hπ₁, he_on, hπ₂⟩⟩,
    fun x hx => by
      obtain ⟨e, hvalid, hmem⟩ := exists_validHalfCutEdge_of_accepts hread hrej hx
      let eE : ↥E := ⟨e, mem_filter.mpr ⟨mem_univ e, hvalid⟩⟩
      refine Set.mem_iUnion.mpr ⟨eqv eE, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact hmem⟩

private theorem ncard_le_sum_of_subset_iUnion {M t : ℕ} {W : Set (Fin M → Bool)}
    {R : Fin t → Set (Fin M → Bool)} (hcover : W ⊆ ⋃ r, R r) :
    W.ncard ≤ ∑ r : Fin t, (R r).ncard := by
  classical
  have hsub : W.toFinset ⊆ univ.biUnion fun r : Fin t => (R r).toFinset := fun x hx => by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcover (Set.mem_toFinset.mp hx))
    exact mem_biUnion.mpr ⟨r, mem_univ r, Set.mem_toFinset.mpr hr⟩
  calc W.ncard = W.toFinset.card := Set.ncard_eq_toFinset_card' W
    _ ≤ (univ.biUnion fun r : Fin t => (R r).toFinset).card := card_le_card hsub
    _ ≤ ∑ r : Fin t, (R r).toFinset.card := card_biUnion_le
    _ = ∑ r : Fin t, (R r).ncard :=
        sum_congr rfl fun r _ => (Set.ncard_eq_toFinset_card' (R r)).symm

end ReadOneExactCover

/-! ### Flip-embedding `outDegOneHamMatrix` into `Equiv.Perm (Fin n)` and `(n - 2)!` count -/

/-- Row-major Boolean permutation matrix associated with `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permMatrixOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun idx => decide ((σ ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩).val =
    idx.val % n)

/-- Cell `(i, j)` of `permMatrixOf σ` equals `decide (σ i = j)`. -/
@[simp]
theorem permMatrixOf_cell {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrixOf σ (juknaCell i.val j.val i.isLt j.isLt) = decide (σ i = j) := by
  unfold permMatrixOf
  have hfin : (⟨(juknaCell i.val j.val i.isLt j.isLt).val / n,
      Nat.div_lt_of_lt_mul (by linarith [(juknaCell i.val j.val i.isLt j.isLt).isLt])⟩ : Fin n) =
      i := Fin.ext (juknaCell_div_n i.isLt j.isLt)
  rw [hfin, juknaCell_mod_n]
  simp [Fin.ext_iff]

section PermFlipBridge

private theorem permMatrixOf_injective {n : ℕ} :
    Function.Injective (permMatrixOf (n := n)) := fun σ₁ σ₂ h => Equiv.ext fun i => by
  have h1 := congrFun h (juknaCell i.val (σ₁ i).val i.isLt (σ₁ i).isLt)
  rw [permMatrixOf_cell, permMatrixOf_cell] at h1
  have h2 : decide (σ₂ i = σ₁ i) = true := by simpa using h1.symm
  exact (of_decide_eq_true h2).symm

private def flipLastZero {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  let c₀ := juknaCell (n - 1) 0 (by omega) (by omega)
  fun idx => if idx = c₀ then !X idx else X idx

private theorem flipLastZero_involutive {n : ℕ} (hn : 2 ≤ n) :
    Function.Involutive (flipLastZero hn) := fun X => funext fun idx => by
  unfold flipLastZero
  by_cases h : idx = juknaCell (n - 1) 0 (by omega) (by omega) <;> simp [h]

@[local simp]
private theorem flipLastZero_cell_of_lt {n r c : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool)
    (hr : r < n - 1) (hc : c < n) :
    flipLastZero hn X (juknaCell r c (by omega) hc) = X (juknaCell r c (by omega) hc) := by
  unfold flipLastZero
  have hne : juknaCell r c (by omega) hc ≠ juknaCell (n - 1) 0 (by omega) (by omega) := by grind
  simp [hne]

@[local simp]
private theorem flipLastZero_cell_last {n c : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool)
    (hc : c < n) :
    flipLastZero hn X (juknaCell (n - 1) c (by omega) hc) =
      if c = 0 then !X (juknaCell (n - 1) c (by omega) hc)
      else X (juknaCell (n - 1) c (by omega) hc) := by
  unfold flipLastZero
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hne : juknaCell (n - 1) c (by omega) hc ≠
        juknaCell (n - 1) 0 (by omega) (by omega) := by grind
    simp [hc0, hne]

private theorem isCoordRect_image_flipLastZero {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin (n * n)))
    {R : Set (Fin (n * n) → Bool)} (hR : IsCoordRect A R) :
    IsCoordRect A (flipLastZero hn '' R) := by
  obtain ⟨pA, pB, rfl, hpA, hpB⟩ := hR
  refine ⟨fun y => pA (flipLastZero hn y), fun y => pB (flipLastZero hn y), ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_image]
    refine ⟨?_, fun hy => ⟨flipLastZero hn y, hy, flipLastZero_involutive hn y⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [flipLastZero_involutive hn x] using hx
  · exact fun x y hxy => hpA _ _ fun i hi => by
      unfold flipLastZero
      rw [hxy i hi]
  · exact fun x y hxy => hpB _ _ fun i hi => by
      unfold flipLastZero
      rw [hxy i hi]

private def shiftCyclePerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun t := ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun t := ⟨(t.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv t := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, show t.val + 1 + (n - 1) = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt])
  right_inv t := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, show t.val + (n - 1) + 1 = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt])

@[local simp]
private theorem shiftCyclePerm_apply_lt {n : ℕ} (hn : 2 ≤ n) {t : Fin n} (ht : t.val < n - 1) :
    shiftCyclePerm hn t = ⟨t.val + 1, by omega⟩ :=
  Fin.ext (by simp [shiftCyclePerm, Nat.mod_eq_of_lt (by omega : t.val + 1 < n)])

@[local simp, local grind =]
private theorem shiftCyclePerm_apply_last {n : ℕ} (hn : 2 ≤ n) :
    shiftCyclePerm hn ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
  Fin.ext (by simp [shiftCyclePerm, show n - 1 + 1 = n by omega])

private theorem hamStep_some_isSome_iff {n : ℕ} (X : Fin (n * n) → Bool) (v k : ℕ) :
    (hamStep n X (some v) k).isSome = true ↔
      ∃ w, hamRowUnique n X v = some w ∧
        (k + 1 < n - 1 → w ≠ n - 1) ∧ (¬ k + 1 < n - 1 → w = n - 1) := by
  dsimp only [hamStep]
  cases hru : hamRowUnique n X v with
  | none => by_cases hk : k + 1 < n - 1 <;> simp [hk]
  | some w =>
    by_cases hk : k + 1 < n - 1 <;> by_cases hw : w = n - 1 <;> simp [hk, hw]

private theorem hamFold_exists_path {n : ℕ} (hn : 2 ≤ n) {X : Fin (n * n) → Bool}
    (hfold_some : ((List.range (n - 1)).foldl (hamStep n X) (some 0)).isSome = true) :
    ∃ v : Fin n → Fin n,
      (v ⟨0, by omega⟩).val = 0 ∧
      (v ⟨n - 1, by omega⟩).val = n - 1 ∧
      ∀ k : ℕ, (hk : k < n - 1) →
        (v ⟨k, by omega⟩).val < n - 1 ∧
        hamRowUnique n X (v ⟨k, by omega⟩).val = some (v ⟨k + 1, by omega⟩).val := by
  let foldAt (k : ℕ) : Option ℕ := (List.range k).foldl (hamStep n X) (some 0)
  have hsome (k : ℕ) (hk : k ≤ n - 1) : (foldAt k).isSome = true := by
    by_contra hfalse
    have hnone : foldAt k = none := Option.not_isSome_iff_eq_none.mp (by simpa using hfalse)
    have hsplit : List.range (n - 1) = List.range k ++ List.Ico k (n - 1) := by
      rw [← List.Ico.zero_bot, ← List.Ico.zero_bot, List.Ico.append_consecutive (Nat.zero_le _) hk]
    rw [hsplit, List.foldl_append,
      show (List.range k).foldl (hamStep n X) (some 0) = none from hnone,
      hamStep_foldl_none] at hfold_some
    simp at hfold_some
  choose vNat hvNat using fun k (hk : k ≤ n - 1) => Option.isSome_iff_exists.mp (hsome k hk)
  have hv0 : vNat 0 (Nat.zero_le _) = 0 := Option.some.inj (hvNat 0 (Nat.zero_le _)).symm
  have hstep (k : ℕ) (hk : k < n - 1) :
      hamRowUnique n X (vNat k (by omega)) = some (vNat (k + 1) (by omega)) ∧
      vNat (k + 1) (by omega) < n ∧
      (k + 1 < n - 1 → vNat (k + 1) (by omega) < n - 1) ∧
      (¬ k + 1 < n - 1 → vNat (k + 1) (by omega) = n - 1) := by
    have hfk1 : hamStep n X (some (vNat k (by omega))) k = some (vNat (k + 1) (by omega)) := by
      rw [← hvNat k (by omega), ← hvNat (k + 1) (by omega)]
      simp [foldAt, List.range_succ]
    obtain ⟨w, hru, hw_ne, hw_eq⟩ :=
      (hamStep_some_isSome_iff X (vNat k (by omega)) k).mp ((congrArg Option.isSome hfk1).trans rfl)
    have hw_lt : w < n := ((hamRowUnique_eq_some_iff X _ w).mp hru).1
    have hvw : vNat (k + 1) (by omega) = w := Option.some.inj <| hfk1.symm.trans <| by
      dsimp only [hamStep]
      rw [hru]
      by_cases hk1 : k + 1 < n - 1
      · simp [hk1, hw_ne hk1]
      · simp [hk1, hw_eq hk1]
    rw [hvw]
    exact ⟨hru, hw_lt, fun h => Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hw_lt) (hw_ne h), hw_eq⟩
  have hlt_n (t : Fin n) : vNat t.val (Nat.le_sub_one_of_lt t.isLt) < n := by
    rcases t with ⟨_ | k, ht⟩
    · rw [hv0]
      omega
    · exact (hstep k (by omega)).2.1
  refine ⟨fun t => ⟨vNat t.val (Nat.le_sub_one_of_lt t.isLt), hlt_n t⟩, hv0, ?_, fun k hk => ?_⟩
  · simpa only [show n - 2 + 1 = n - 1 by omega] using (hstep (n - 2) (by omega)).2.2.2 (by omega)
  · refine ⟨?_, (hstep k hk).1⟩
    rcases k with _ | k'
    · dsimp only
      rw [hv0]
      omega
    · exact (hstep k' (by omega)).2.2.1 hk

private theorem flipLastZero_mem_range_permMatrixOf {n : ℕ} (hn : 2 ≤ n)
    {X : Fin (n * n) → Bool} (hX : outDegOneHamMatrix n X = true) :
    flipLastZero hn X ∈ Set.range (permMatrixOf (n := n)) := by
  rw [outDegOneHamMatrix_eq_of_two_le hn, Bool.and_eq_true] at hX
  obtain ⟨hfold_some, hall_last⟩ := hX
  obtain ⟨v, hv0, hv_end, hstep_v⟩ := hamFold_exists_path hn hfold_some
  let e_v : Equiv.Perm (Fin n) := Equiv.ofBijective v <|
    Finite.injective_iff_bijective.mp
      (functional_path_injective (by omega) (hamRowUnique n X) hstep_v hv_end)
  let σ : Equiv.Perm (Fin n) := e_v.symm.trans ((shiftCyclePerm hn).trans e_v)
  have hσ_apply (t : Fin n) : σ (e_v t) = v (shiftCyclePerm hn t) := by
    change e_v (shiftCyclePerm hn (e_v.symm (e_v t))) = e_v (shiftCyclePerm hn t)
    rw [Equiv.symm_apply_apply]
  refine ⟨σ, funext fun idx => ?_⟩
  let r : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩
  let c : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
  have hidx_eq : idx = juknaCell r.val c.val r.isLt c.isLt := Fin.ext <| by
    simp only [juknaCell, r, c]
    linarith [Nat.div_add_mod idx.val n]
  obtain ⟨t, ht_eq⟩ := e_v.surjective r
  rw [hidx_eq, permMatrixOf_cell, ← ht_eq, hσ_apply t, ht_eq]
  by_cases ht_last : t.val = n - 1
  · have ht_fin : t = ⟨n - 1, by omega⟩ := Fin.ext ht_last
    have hr_val : r.val = n - 1 := by
      rw [← ht_eq, ht_fin]
      exact hv_end
    have hv_next : v (shiftCyclePerm hn t) = ⟨0, by omega⟩ :=
      (congrArg v <| (congrArg (shiftCyclePerm hn) ht_fin).trans
        (shiftCyclePerm_apply_last hn)).trans (Fin.ext hv0)
    have hrow_false : X (juknaCell (n - 1) c.val (by omega) c.isLt) = false := by
      have hall := List.all_eq_true.mp hall_last c.val (List.mem_range.mpr c.isLt)
      rwa [Bool.not_eq_true', hamEntry_juknaCell X (by omega) c.isLt] at hall
    rw [hv_next, show juknaCell r.val c.val r.isLt c.isLt =
        juknaCell (n - 1) c.val (by omega) c.isLt from Fin.ext (by simp [juknaCell, hr_val]),
      flipLastZero_cell_last hn X c.isLt, hrow_false]
    by_cases hc0 : c.val = 0 <;> simp [hc0, Fin.ext_iff, eq_comm]
  · have ht_lt : t.val < n - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt t.isLt) ht_last
    have hru_t : hamRowUnique n X r.val = some (v (shiftCyclePerm hn t)).val := by
      rw [← ht_eq, shiftCyclePerm_apply_lt hn ht_lt]
      exact (hstep_v t.val ht_lt).2
    have hentry := ((hamRowUnique_eq_some_iff X r.val _).mp hru_t).2 c.val c.isLt
    rw [hamEntry_juknaCell X r.isLt c.isLt] at hentry
    rw [flipLastZero_cell_of_lt hn X (ht_eq ▸ (hstep_v t.val ht_lt).1) c.isLt, hentry,
      decide_eq_decide, Fin.ext_iff, eq_comm]

private def hamPathVec {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) : Fin n → Fin n :=
  fun t =>
    if h0 : t.val = 0 then ⟨0, by omega⟩
    else if ht : t.val < n - 1 then
      ⟨(τ ⟨t.val - 1, by omega⟩).val + 1, by
        have := (τ ⟨t.val - 1, by omega⟩).isLt
        omega⟩
    else ⟨n - 1, by omega⟩

@[local simp, local grind =]
private theorem hamPathVec_zero {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    hamPathVec hn τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp [hamPathVec]

@[local simp, local grind =]
private theorem hamPathVec_last {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    hamPathVec hn τ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  simp [hamPathVec, show n - 1 ≠ 0 by omega]

private theorem hamPathVec_mid {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    {t : Fin n} (h0 : t.val ≠ 0) (ht : t.val < n - 1) :
    (hamPathVec hn τ t).val = (τ ⟨t.val - 1, by omega⟩).val + 1 := by
  simp [hamPathVec, h0, ht]

private theorem hamPathVec_symm_left_inv {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    (t : Fin n) : hamPathVec hn τ.symm (hamPathVec hn τ t) = t := by
  have ht_lt := t.isLt
  by_cases h0 : t.val = 0
  · exact Fin.ext (by simp [hamPathVec, h0])
  · by_cases ht : t.val < n - 1
    · have hmid := hamPathVec_mid hn τ h0 ht
      have hτ_lt := (τ ⟨t.val - 1, by omega⟩).isLt
      have hmid2 := hamPathVec_mid hn τ.symm (t := hamPathVec hn τ t) (by omega) (by omega)
      have hsub : (⟨(hamPathVec hn τ t).val - 1, by omega⟩ : Fin (n - 2)) =
          τ ⟨t.val - 1, by omega⟩ := Fin.ext (show (hamPathVec hn τ t).val - 1 = _ by omega)
      rw [hsub, τ.symm_apply_apply] at hmid2
      exact Fin.ext (by
        rw [hmid2]
        change t.val - 1 + 1 = t.val
        omega)
    · have hteq : t = ⟨n - 1, by omega⟩ := Fin.ext (show t.val = n - 1 by omega)
      rw [hteq, hamPathVec_last, hamPathVec_last]

private def hamPathEquiv {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    Equiv.Perm (Fin n) where
  toFun := hamPathVec hn τ
  invFun := hamPathVec hn τ.symm
  left_inv := hamPathVec_symm_left_inv hn τ
  right_inv := hamPathVec_symm_left_inv hn τ.symm

private def hamEmbedPath {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    Equiv.Perm (Fin n) :=
  (hamPathEquiv hn τ).symm.trans ((shiftCyclePerm hn).trans (hamPathEquiv hn τ))

private theorem hamEmbedPath_apply {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    (t : Fin n) :
    hamEmbedPath hn τ (hamPathVec hn τ t) = hamPathVec hn τ (shiftCyclePerm hn t) := by
  change hamPathEquiv hn τ (shiftCyclePerm hn ((hamPathEquiv hn τ).symm (hamPathEquiv hn τ t))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem hamEmbedPath_rowUnique {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    {i : ℕ} (hi : i < n - 1) :
    hamRowUnique n (flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))) i =
      some (hamEmbedPath hn τ ⟨i, by omega⟩).val := by
  rw [hamRowUnique_eq_some_iff]
  refine ⟨(hamEmbedPath hn τ ⟨i, by omega⟩).isLt, fun j hj => ?_⟩
  rw [hamEntry_juknaCell _ (by omega) hj, flipLastZero_cell_of_lt hn _ hi hj,
    permMatrixOf_cell _ ⟨i, by omega⟩ ⟨j, hj⟩, decide_eq_decide, Fin.ext_iff, eq_comm]

private theorem hamPathVec_lt {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    {k : ℕ} (hk : k < n - 1) : (hamPathVec hn τ ⟨k, by omega⟩).val < n - 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [hamPathVec_zero]
    dsimp only
    omega
  · rw [hamPathVec_mid hn τ hk0 hk]
    have := (τ ⟨k - 1, by omega⟩).isLt
    omega

private theorem hamEmbedPath_foldl {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    ∀ k : ℕ, (hk : k ≤ n - 1) →
      (List.range k).foldl (hamStep n (flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))))
        (some 0) = some (hamPathVec hn τ ⟨k, by omega⟩).val
  | 0, _ => by simp
  | k + 1, hk => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hamEmbedPath_foldl hn τ k (by omega)]
      have hnext : hamEmbedPath hn τ (hamPathVec hn τ ⟨k, by omega⟩) =
          hamPathVec hn τ ⟨k + 1, by omega⟩ := by
        simpa only [shiftCyclePerm_apply_lt hn (t := ⟨k, by omega⟩) (show k < n - 1 by omega)] using
          hamEmbedPath_apply hn τ ⟨k, by omega⟩
      have hru : hamRowUnique n (flipLastZero hn (permMatrixOf (hamEmbedPath hn τ)))
          (hamPathVec hn τ ⟨k, by omega⟩).val = some (hamPathVec hn τ ⟨k + 1, by omega⟩).val := by
        simpa only [Fin.eta, hnext] using
          hamEmbedPath_rowUnique hn τ (hamPathVec_lt hn τ (by omega : k < n - 1))
      dsimp only [hamStep]
      rw [hru]
      by_cases hk1 : k + 1 < n - 1
      · simp [hk1, Nat.ne_of_lt (hamPathVec_lt hn τ hk1)]
      · have hv_eq : (hamPathVec hn τ ⟨k + 1, by omega⟩).val = n - 1 := by
          rw [show (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
              Fin.ext (show k + 1 = n - 1 by omega), hamPathVec_last]
        simp [hk1, hv_eq]

private theorem hamEmbedPath_accepts {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    outDegOneHamMatrix n (flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))) = true := by
  let σ := hamEmbedPath hn τ
  have hσ_last : σ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    have h := hamEmbedPath_apply hn τ ⟨n - 1, by omega⟩
    grind
  have hlast_all : (List.range n).all
      (fun j => !hamEntry n (flipLastZero hn (permMatrixOf σ)) (n - 1) j) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hj_lt : j < n := List.mem_range.mp hj
    rw [hamEntry_juknaCell _ (by omega) hj_lt, flipLastZero_cell_last hn _ hj_lt,
      permMatrixOf_cell σ ⟨n - 1, by omega⟩ ⟨j, hj_lt⟩, hσ_last]
    by_cases hj0 : j = 0 <;> simp [hj0, Fin.ext_iff, eq_comm]
  rw [outDegOneHamMatrix_eq_of_two_le hn, hamEmbedPath_foldl hn τ (n - 1) le_rfl, hlast_all]
  simp

private theorem hamEmbedPath_mat_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun τ : Equiv.Perm (Fin (n - 2)) =>
      flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))) := by
  intro τ₁ τ₂ hEq
  have hperm_eq : hamEmbedPath hn τ₁ = hamEmbedPath hn τ₂ :=
    permMatrixOf_injective ((flipLastZero_involutive hn).injective hEq)
  let rec hit_v (τ : Equiv.Perm (Fin (n - 2))) : ∀ (s : ℕ) (hs : s < n),
      (hamEmbedPath hn τ)^[s] ⟨0, by omega⟩ = hamPathVec hn τ ⟨s, hs⟩
    | 0, _ => by simp
    | s + 1, hs => by
      rw [Function.iterate_succ_apply', hit_v τ s (by omega), hamEmbedPath_apply hn τ]
      congr 1
      exact shiftCyclePerm_apply_lt hn (t := ⟨s, by omega⟩) (show s < n - 1 by omega)
  refine Equiv.ext fun i => ?_
  have hi_lt : i.val + 1 < n - 1 := by
    have := i.isLt
    omega
  have h1 := congrArg Fin.val (hit_v τ₁ (i.val + 1) (by omega))
  have h2 := congrArg Fin.val (hit_v τ₂ (i.val + 1) (by omega))
  rw [hperm_eq] at h1
  have heq := h1.symm.trans h2
  rw [hamPathVec_mid hn τ₁ (Nat.succ_ne_zero _) hi_lt,
    hamPathVec_mid hn τ₂ (Nat.succ_ne_zero _) hi_lt] at heq
  have hidx_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 2)) = i := Fin.ext (Nat.add_sub_cancel _ _)
  simp only [hidx_eq] at heq
  exact Fin.ext (by omega)

private theorem exists_not_accepts_of_outDegOneHam {n s : ℕ} (hn : 2 ≤ n)
    {P : NBP (Fin (n * n)) Bool s}
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    ∃ y, ¬ P.Accepts y := by
  refine ⟨fun _ => false, ?_⟩
  rw [hcomp, outDegOneHamMatrix_eq_of_two_le hn]
  have hru0 : hamRowUnique n (fun _ => false) 0 = none := by
    unfold hamRowUnique
    rw [List.filter_eq_nil_iff.mpr fun j _ => by simp [hamEntry]]
  rw [show List.range (n - 1) = 0 :: List.Ico 1 (n - 1) by
    rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega)], List.foldl_cons]
  simp [hamStep, hru0]

end PermFlipBridge

/-- At least `(n - 2)!` binary `n × n` matrices satisfy `outDegOneHamMatrix n X = true`. -/
theorem factorial_sub_two_le_ncard_outDegOneHam {n : ℕ} (hn : 2 ≤ n) :
    (n - 2).factorial ≤ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true}.ncard := by
  classical
  let mkMat (τ : Equiv.Perm (Fin (n - 2))) : Fin (n * n) → Bool :=
    flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))
  have hsub : Set.range mkMat ⊆ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true} := by
    rintro _ ⟨τ, rfl⟩
    exact hamEmbedPath_accepts hn τ
  calc (n - 2).factorial = Fintype.card (Equiv.Perm (Fin (n - 2))) := by
          rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Set.univ : Set (Equiv.Perm (Fin (n - 2)))).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (mkMat '' Set.univ).ncard :=
          (Set.ncard_image_of_injective Set.univ (hamEmbedPath_mat_injective hn)).symm
    _ ≤ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true}.ncard := by
          rw [Set.image_univ]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Any syntactic read-once `NBP` recognizing `outDegOneHamMatrix n` (`2 ≤ n`) induces a family of
at most `P.wireCount` exact-half coordinate rectangles inside `Set.range permMatrixOf` whose
cardinalities sum to at least `{x | outDegOneHamMatrix n x = true}.ncard`. -/
theorem exists_permMatrix_rect_cover_of_outDegOneHam {n s : ℕ} (hn : 2 ≤ n)
    (P : NBP (Fin (n * n)) Bool s) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    ∃ (t : ℕ) (A : Fin t → Finset (Fin (n * n))) (R' : Fin t → Set (Fin (n * n) → Bool)),
      t ≤ P.wireCount ∧
      (∀ r, (A r).card = n * n / 2) ∧
      (∀ r, IsCoordRect (A r) (R' r)) ∧
      (∀ r, R' r ⊆ Set.range (permMatrixOf (n := n))) ∧
      {x | outDegOneHamMatrix n x = true}.ncard ≤ ∑ r : Fin t, (R' r).ncard := by
  have hrej := exists_not_accepts_of_outDegOneHam hn hcomp
  obtain ⟨t, A, R, ht_le, hA_card, hrect, hsub_P, hcover⟩ :=
    exists_exactHalf_rect_cover_of_isReadOne P hread hrej
  have hW_eq : {x | P.Accepts x} = {x | outDegOneHamMatrix n x = true} := Set.ext hcomp
  rw [hW_eq] at hsub_P hcover
  refine ⟨t, A, fun r => flipLastZero hn '' R r, ht_le, hA_card,
    fun r => isCoordRect_image_flipLastZero hn (A r) (hrect r),
    fun r _ ⟨_, hx, h⟩ => h ▸ flipLastZero_mem_range_permMatrixOf hn (hsub_P r hx), ?_⟩
  have hncard (r : Fin t) : (flipLastZero hn '' R r).ncard = (R r).ncard :=
    Set.ncard_image_of_injective (R r) (flipLastZero_involutive hn).injective
  simpa only [hncard] using ncard_le_sum_of_subset_iUnion hcover

end Cslib.BranchingPrograms.JuknaInternal

end
