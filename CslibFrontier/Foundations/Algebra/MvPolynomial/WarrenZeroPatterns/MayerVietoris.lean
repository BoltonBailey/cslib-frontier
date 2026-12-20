/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Finite-Graph `b₀` Mayer–Vietoris and Double-Tube Wall Splitting

Elementary general-topology component-counting bounds used in the Warren sign-pattern proof,
bypassing algebraic topology and homology.

## Main results

* `Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns.CompSeparated`: a finite set of points in
  pairwise distinct connected components of a subspace `Y`.
* `Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns.CompBound`: upper bound on the cardinality of
  any `CompSeparated` subset of `Y`.
* `Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns.CompSeparated.eq_of_mem_connectedComponentIn`:
  uniqueness of the representative in `F` whose connected component contains a given point `z`.
* `Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns.doubleTube_compBound`: excising a double tube
  around the zero set of a continuous function `h : X → ℝ` increases the component bound by at most
  `cp + cm`.

## Implementation notes

* `CompSeparated` is formulated as a `Prop`-valued `structure` with named fields `subset` and
  `separated`, together with `CompSeparated.eq_of_mem_connectedComponentIn` for identifying two
  representatives of the same component.
* Internally, `mayerVietoris_compBound` proves the finite-graph `b₀` Mayer–Vietoris inequality
  (`#FA + #FB ≤ cU + cAB` for open sets `A, B` in a locally connected space) by constructing the
  finite bipartite intersection graph on extended component representatives of `A` and `B`,
  bounding its connected components by `card_le_card_eqvGen_add_length`, and realizing distinct
  graph components as disjoint clopen subsets of `A ∪ B`; `doubleTube_compBound` invokes it three
  times and is the sole cross-submodule entry point.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

open Finset

section CompSeparated

variable {X : Type*} [TopologicalSpace X]

/-- A finite set `F` of points in `Y` lying in pairwise distinct connected components of `Y`. -/
structure CompSeparated (Y : Set X) (F : Finset X) : Prop where
  /-- Every point of `F` belongs to `Y`. -/
  subset : ∀ x ∈ F, x ∈ Y
  /-- Distinct points of `F` lie in distinct connected components of `Y`. -/
  separated : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → b ∉ connectedComponentIn Y a

/-- Upper bound `c` on the number of pairwise distinct connected components of `Y`. -/
abbrev CompBound (Y : Set X) (c : ℕ) : Prop :=
  ∀ F : Finset X, CompSeparated Y F → #F ≤ c

/-- Membership in `connectedComponentIn Y` is symmetric on points of `Y`. -/
private lemma mem_connectedComponentIn_symm {Y : Set X} {a b : X}
    (ha : a ∈ Y) (hb : b ∈ connectedComponentIn Y a) :
    a ∈ connectedComponentIn Y b := by
  have heq : connectedComponentIn Y a = connectedComponentIn Y b := connectedComponentIn_eq hb
  rw [← heq]
  exact mem_connectedComponentIn ha

/-- The empty finset is trivially component-separated in any subset `Y`. -/
private lemma CompSeparated.empty (Y : Set X) : CompSeparated Y ∅ where
  subset _ h := absurd h (Finset.notMem_empty _)
  separated _ h := absurd h (Finset.notMem_empty _)

/-- Two points of a component-separated set `F` whose components in `Y` share a point `z` must
coincide. -/
lemma CompSeparated.eq_of_mem_connectedComponentIn {Y : Set X} {F : Finset X}
    (hF : CompSeparated Y F) {a₁ a₂ z : X} (ha₁ : a₁ ∈ F) (ha₂ : a₂ ∈ F)
    (h1 : z ∈ connectedComponentIn Y a₁) (h2 : z ∈ connectedComponentIn Y a₂) :
    a₁ = a₂ := by
  by_contra h12
  have hcc : connectedComponentIn Y a₁ = connectedComponentIn Y a₂ :=
    (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  have hmem : a₂ ∈ connectedComponentIn Y a₁ := by
    rw [hcc]
    exact mem_connectedComponentIn (hF.subset a₂ ha₂)
  exact hF.separated a₁ ha₁ a₂ ha₂ h12 hmem

/-- Inserting a point of `Y` outside all components represented by `F` preserves `CompSeparated`. -/
private lemma CompSeparated.insert_of_notMem [DecidableEq X] {Y : Set X} {F : Finset X}
    (hF : CompSeparated Y F) {z : X} (hzY : z ∈ Y)
    (hz : ∀ a ∈ F, z ∉ connectedComponentIn Y a) :
    CompSeparated Y (insert z F) := by
  refine ⟨fun x hx => ?_, fun a ha b hb hab hmem => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hzY
    · exact hF.subset x hxF
  · rcases Finset.mem_insert.mp ha with rfl | haF
    · rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact hab rfl
      · exact hz b hbF (mem_connectedComponentIn_symm hzY hmem)
    · rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact hz a haF hmem
      · exact hF.separated a haF b hbF hab hmem

/-- A finite cover of `Y` by connected components yields a `CompBound` equal to its size. -/
private lemma CompBound.of_cover {Y : Set X} {E : Finset X}
    (hcov : ∀ x ∈ Y, ∃ e ∈ E, x ∈ connectedComponentIn Y e) :
    CompBound Y #E := by
  classical
  intro G hG
  let gMap : {x // x ∈ G} → {e // e ∈ E} := fun x =>
    ⟨(hcov x.val (hG.subset x.val x.property)).choose,
      (hcov x.val (hG.subset x.val x.property)).choose_spec.1⟩
  have hgMap_inj : Function.Injective gMap := fun x y hxy => by
    have hx : x.val ∈ connectedComponentIn Y (gMap x).val :=
      (hcov x.val (hG.subset x.val x.property)).choose_spec.2
    have hy : y.val ∈ connectedComponentIn Y (gMap y).val :=
      (hcov y.val (hG.subset y.val y.property)).choose_spec.2
    rw [← congrArg Subtype.val hxy] at hy
    exact Subtype.ext (hG.eq_of_mem_connectedComponentIn x.property y.property
      (mem_connectedComponentIn (hG.subset x.val x.property))
      (connectedComponentIn_eq hy ▸ hx))
  calc #G = Fintype.card {x // x ∈ G} := (Fintype.card_coe G).symm
    _ ≤ Fintype.card {e // e ∈ E} := Fintype.card_le_of_injective gMap hgMap_inj
    _ = #E := Fintype.card_coe E

/-- Every space with `CompBound Y c` admits a maximal component-separated set `F` covering all
connected components of `Y`. -/
private lemma CompBound.exists_max {Y : Set X} {c : ℕ} (hY : CompBound Y c) :
    ∃ F : Finset X, CompSeparated Y F ∧ #F ≤ c ∧
      ∀ z ∈ Y, ∃ e ∈ F, z ∈ connectedComponentIn Y e := by
  classical
  let S : Finset ℕ := (Finset.range (c + 1)).filter fun k =>
    ∃ F : Finset X, CompSeparated Y F ∧ #F = k
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ c), ∅, .empty Y, rfl⟩⟩
  let m : ℕ := S.max' hS_ne
  obtain ⟨_, F, hF_sep, hF_card⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨F, hF_sep, hY F hF_sep, fun z hzY => ?_⟩
  by_contra hnone
  push Not at hnone
  have hz_not : z ∉ F := fun hzF => hnone z hzF (mem_connectedComponentIn hzY)
  have hins_sep : CompSeparated Y (insert z F) := hF_sep.insert_of_notMem hzY hnone
  have hins_card : #(insert z F) = m + 1 := by
    rw [Finset.card_insert_of_notMem hz_not, hF_card]
  have hm1_le : m + 1 ≤ c := hins_card ▸ hY (insert z F) hins_sep
  have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le), insert z F, hins_sep, hins_card⟩
  have hle := Finset.le_max' S (m + 1) hm1_mem
  omega

/-- Any component-separated set `F` in `Y` extends to one covering a given finite subset `E ⊆ Y`. -/
private lemma CompSeparated.extend {Y : Set X} (F E : Finset X)
    (hF : CompSeparated Y F) (hE : ∀ e ∈ E, e ∈ Y) :
    ∃ F' : Finset X, F ⊆ F' ∧ CompSeparated Y F' ∧
      ∀ e ∈ E, ∃ a ∈ F', e ∈ connectedComponentIn Y a := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨F, Finset.Subset.rfl, hF, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert e E _ ih =>
    obtain ⟨F', hFF', hF'_sep, hF'_cov⟩ :=
      ih fun x hx => hE x (Finset.mem_insert_of_mem hx)
    by_cases hex : ∃ a ∈ F', e ∈ connectedComponentIn Y a
    · refine ⟨F', hFF', hF'_sep, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hex
      · exact hF'_cov x hxE
    · push Not at hex
      have heY : e ∈ Y := hE e (Finset.mem_insert_self e E)
      refine ⟨insert e F', hFF'.trans (Finset.subset_insert e F'),
        hF'_sep.insert_of_notMem heY hex, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact ⟨x, Finset.mem_insert_self x F', mem_connectedComponentIn heY⟩
      · obtain ⟨a, ha, hmem⟩ := hF'_cov x hxE
        exact ⟨a, Finset.mem_insert_of_mem ha, hmem⟩

end CompSeparated

/-! ### Finite-graph `b₀` bound -/

/-- Adding a single edge `(u, v)` to an edge list `L'` can only merge the equivalence classes of
`u` and `v`. -/
private lemma eqvGen_cons_cases {V : Type*} (L' : List (V × V)) (u v x y : V)
    (hxy : Relation.EqvGen (fun a b => (a, b) ∈ (u, v) :: L') x y) :
    Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') x =
        Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') y ∨
      (Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') x =
          Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') u ∧
        Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') y =
          Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') v) ∨
      (Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') x =
          Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') v ∧
        Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') y =
          Quotient.mk (Relation.EqvGen.setoid fun a b : V => (a, b) ∈ L') u) := by
  induction hxy with
  | rel a b hab =>
    rcases List.mem_cons.mp hab with hEq | hL'
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Quotient.sound (Relation.EqvGen.rel a b hL'))
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, h3.symm.trans h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h4⟩)
    · exact Or.inl (h1.trans h4.symm)
    · exact Or.inr (Or.inr ⟨h1, h3.symm.trans h2⟩)
    · exact Or.inl (h1.trans h4.symm)
    · exact Or.inr (Or.inr ⟨h1, h4⟩)

/-- Adding one edge to a finite graph decreases the number of components by at most `1`. -/
private lemma card_quotient_eqvGen_le_add_one {V : Type*} (L' : List (V × V)) (u v : V)
    [Fintype (Quotient (Relation.EqvGen.setoid fun x y : V => (x, y) ∈ L'))]
    [Fintype (Quotient (Relation.EqvGen.setoid fun x y : V => (x, y) ∈ (u, v) :: L'))] :
    Fintype.card (Quotient (Relation.EqvGen.setoid fun x y : V => (x, y) ∈ L')) ≤
      Fintype.card (Quotient (Relation.EqvGen.setoid fun x y : V => (x, y) ∈ (u, v) :: L')) +
        1 := by
  classical
  let s' := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ L'
  let s := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ (u, v) :: L'
  have hmono : ∀ x y : V, Relation.EqvGen (fun a b => (a, b) ∈ L') x y →
      Relation.EqvGen (fun a b => (a, b) ∈ (u, v) :: L') x y :=
    Relation.EqvGen.mono fun _ _ hab => List.mem_cons_of_mem _ hab
  let f : Quotient s' → Quotient s :=
    Quotient.lift (Quotient.mk s) fun x y hxy => Quotient.sound (hmono x y hxy)
  let qV : Quotient s' := Quotient.mk s' v
  -- The projection `f` is injective on all classes other than `qV`.
  have hinj_sub : Function.Injective fun c : {c : Quotient s' // c ≠ qV} => f c.val := by
    intro c₁ c₂ hEq
    obtain ⟨x, hx⟩ := Quotient.exists_rep c₁.val
    obtain ⟨y, hy⟩ := Quotient.exists_rep c₂.val
    have hfx : f c₁.val = Quotient.mk s x := by
      rw [← hx]
      rfl
    have hfy : f c₂.val = Quotient.mk s y := by
      rw [← hy]
      rfl
    have hEq' : Quotient.mk s x = Quotient.mk s y := hfx.symm.trans (hEq.trans hfy)
    have hrel := eqvGen_cons_cases L' u v x y (Quotient.exact hEq')
    change Quotient.mk s' x = Quotient.mk s' y ∨
      (Quotient.mk s' x = Quotient.mk s' u ∧ Quotient.mk s' y = qV) ∨
      (Quotient.mk s' x = qV ∧ Quotient.mk s' y = Quotient.mk s' u) at hrel
    rw [hx, hy] at hrel
    rcases hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd h2 c₂.property
    · exact absurd h1 c₁.property
  have hcard_sub :
      Fintype.card {c : Quotient s' // c ≠ qV} = Fintype.card (Quotient s') - 1 := by
    have h := Fintype.card_subtype_compl (fun c : Quotient s' => c = qV)
    have h1 : Fintype.card {c : Quotient s' // c = qV} = 1 := by simp
    rw [h1] at h
    exact h
  have hle : Fintype.card {c : Quotient s' // c ≠ qV} ≤ Fintype.card (Quotient s) :=
    Fintype.card_le_of_injective _ hinj_sub
  have hpos : 1 ≤ Fintype.card (Quotient s') := Fintype.card_pos_iff.mpr ⟨qV⟩
  change Fintype.card (Quotient s') ≤ Fintype.card (Quotient s) + 1
  omega

/-- A finite graph on `V` with `L.length` edges has at least `card V - L.length` connected
components. -/
private lemma card_le_card_eqvGen_add_length {V : Type*} [Fintype V] (L : List (V × V))
    [Fintype (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ L))] :
    Fintype.card V ≤
      Fintype.card (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ L)) + L.length := by
  classical
  have hmain : ∀ (M : List (V × V))
      (instM : Fintype (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ M))),
      Fintype.card V ≤
        @Fintype.card (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ M)) instM +
          M.length := by
    intro M
    induction M with
    | nil =>
      intro instM
      simp only [List.length_nil, add_zero]
      let s := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ ([] : List (V × V))
      have hinj : Function.Injective (Quotient.mk s) := fun x y hxy =>
        eq_equivalence.eqvGen_iff.mp
          (Relation.EqvGen.mono (p := Eq) (fun _ _ h => absurd h List.not_mem_nil) x y
            (Quotient.exact hxy))
      exact @Fintype.card_le_of_injective V (Quotient s) _ instM (Quotient.mk s) hinj
    | cons e L' ih =>
      intro instM
      rcases e with ⟨u, v⟩
      let instL' : Fintype (Quotient (Relation.EqvGen.setoid fun x y : V => (x, y) ∈ L')) :=
        inferInstance
      have hstep := @card_quotient_eqvGen_le_add_one V L' u v instL' instM
      have hih := ih instL'
      simp only [List.length_cons]
      omega
  exact hmain L _

/-! ### Finite-graph `b₀` Mayer–Vietoris and double-tube wall splitting -/

section MayerVietoris

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- Finite-graph `b₀` Mayer–Vietoris inequality: for open sets `A, B` in a locally connected space
with `CompBound (A ∪ B) cU` and `CompBound (A ∩ B) cAB`, any component-separated sets `FA ⊆ A` and
`FB ⊆ B` satisfy `#FA + #FB ≤ cU + cAB`. -/
private lemma mayerVietoris_compBound
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {cU cAB : ℕ}
    (hU : CompBound (A ∪ B) cU) (hAB : CompBound (A ∩ B) cAB)
    (FA FB : Finset X) (hFA : CompSeparated A FA) (hFB : CompSeparated B FB) :
    #FA + #FB ≤ cU + cAB := by
  classical
  -- Step 1: Choose maximal component representatives of `A ∩ B` and extend `FA`, `FB` to cover it.
  obtain ⟨FAB, hFAB_sep, hFAB_card, hFAB_cov⟩ := hAB.exists_max
  obtain ⟨FA', hFA_sub, hFA'_sep, hFA'_cov⟩ :=
    hFA.extend FA FAB fun e he => (hFAB_sep.subset e he).1
  obtain ⟨FB', hFB_sub, hFB'_sep, hFB'_cov⟩ :=
    hFB.extend FB FAB fun e he => (hFAB_sep.subset e he).2
  let V := {a // a ∈ FA'} ⊕ {b // b ∈ FB'}
  let aOf : {e // e ∈ FAB} → {a // a ∈ FA'} := fun e =>
    ⟨(hFA'_cov e.val e.property).choose, (hFA'_cov e.val e.property).choose_spec.1⟩
  let bOf : {e // e ∈ FAB} → {b // b ∈ FB'} := fun e =>
    ⟨(hFB'_cov e.val e.property).choose, (hFB'_cov e.val e.property).choose_spec.1⟩
  have haOf_mem : ∀ e : {e // e ∈ FAB}, e.val ∈ connectedComponentIn A (aOf e).val :=
    fun e => (hFA'_cov e.val e.property).choose_spec.2
  have hbOf_mem : ∀ e : {e // e ∈ FAB}, e.val ∈ connectedComponentIn B (bOf e).val :=
    fun e => (hFB'_cov e.val e.property).choose_spec.2
  have haOf_uniq : ∀ (e : {e // e ∈ FAB}) (a : {a // a ∈ FA'}),
      e.val ∈ connectedComponentIn A a.val → aOf e = a := fun e a ha =>
    Subtype.ext (hFA'_sep.eq_of_mem_connectedComponentIn (aOf e).property a.property
      (haOf_mem e) ha)
  have hbOf_uniq : ∀ (e : {e // e ∈ FAB}) (b : {b // b ∈ FB'}),
      e.val ∈ connectedComponentIn B b.val → bOf e = b := fun e b hb =>
    Subtype.ext (hFB'_sep.eq_of_mem_connectedComponentIn (bOf e).property b.property
      (hbOf_mem e) hb)
  -- Step 2: Form the bipartite intersection graph on `V` with one edge per `e ∈ FAB`.
  let L : List (V × V) :=
    FAB.attach.toList.map fun e => (Sum.inl (aOf e), Sum.inr (bOf e))
  have hL_len : L.length = #FAB := by simp [L]
  let sV : Setoid V := Relation.EqvGen.setoid fun x y => (x, y) ∈ L
  let Q := Quotient sV
  have hedge : ∀ e : {e // e ∈ FAB},
      Quotient.mk sV (Sum.inl (aOf e)) = Quotient.mk sV (Sum.inr (bOf e)) := by
    intro e
    refine Quotient.sound (Relation.EqvGen.rel _ _ ?_)
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
    exact ⟨e, rfl⟩
  have hAB_link : ∀ {z : X} (a : {a // a ∈ FA'}) (b : {b // b ∈ FB'}),
      z ∈ connectedComponentIn A a.val → z ∈ connectedComponentIn B b.val →
      Quotient.mk sV (Sum.inl a) = Quotient.mk sV (Sum.inr b) := by
    intro z a b hza hzb
    have hzAB : z ∈ A ∩ B :=
      ⟨connectedComponentIn_subset A a.val hza, connectedComponentIn_subset B b.val hzb⟩
    obtain ⟨e, heFAB, hze⟩ := hFAB_cov z hzAB
    have hzeA : z ∈ connectedComponentIn A e :=
      connectedComponentIn_mono e Set.inter_subset_left hze
    have hzeB : z ∈ connectedComponentIn B e :=
      connectedComponentIn_mono e Set.inter_subset_right hze
    have hea : e ∈ connectedComponentIn A a.val := by
      rw [connectedComponentIn_eq hza, ← connectedComponentIn_eq hzeA]
      exact mem_connectedComponentIn (hFAB_sep.subset e heFAB).1
    have heb : e ∈ connectedComponentIn B b.val := by
      rw [connectedComponentIn_eq hzb, ← connectedComponentIn_eq hzeB]
      exact mem_connectedComponentIn (hFAB_sep.subset e heFAB).2
    rw [← haOf_uniq ⟨e, heFAB⟩ a hea, ← hbOf_uniq ⟨e, heFAB⟩ b heb]
    exact hedge ⟨e, heFAB⟩
  -- Step 3: Realize each graph component `C : Q` as an open subset `Ω C ⊆ A ∪ B`.
  let Ω : Q → Set X := fun C =>
    (⋃ (a : {a // a ∈ FA'}) (_ : Quotient.mk sV (Sum.inl a) = C),
      connectedComponentIn A a.val) ∪
    (⋃ (b : {b // b ∈ FB'}) (_ : Quotient.mk sV (Sum.inr b) = C),
      connectedComponentIn B b.val)
  have hΩ_sub : ∀ C : Q, Ω C ⊆ A ∪ B := by
    intro C x hx
    rcases hx with hxA | hxB
    · rcases Set.mem_iUnion₂.mp hxA with ⟨a, _, ha⟩
      exact Or.inl (connectedComponentIn_subset A a.val ha)
    · rcases Set.mem_iUnion₂.mp hxB with ⟨b, _, hb⟩
      exact Or.inr (connectedComponentIn_subset B b.val hb)
  have hΩ_ne : ∀ C : Q, (Ω C).Nonempty := by
    intro C
    obtain ⟨v, hv⟩ := Quotient.exists_rep C
    rcases v with a | b
    · exact ⟨a.val, Or.inl (Set.mem_iUnion₂.mpr
        ⟨a, hv, mem_connectedComponentIn (hFA'_sep.subset a.val a.property)⟩)⟩
    · exact ⟨b.val, Or.inr (Set.mem_iUnion₂.mpr
        ⟨b, hv, mem_connectedComponentIn (hFB'_sep.subset b.val b.property)⟩)⟩
  have hΩ_open : ∀ C : Q, IsOpen (Ω C) := fun C =>
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => hA.connectedComponentIn).union
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => hB.connectedComponentIn)
  have hΩ_disj : ∀ C₁ C₂ : Q, C₁ ≠ C₂ → Disjoint (Ω C₁) (Ω C₂) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with hz₁A | hz₁B <;> rcases hz₂ with hz₂A | hz₂B
    · rcases Set.mem_iUnion₂.mp hz₁A with ⟨a₁, h1, ha₁⟩
      rcases Set.mem_iUnion₂.mp hz₂A with ⟨a₂, h2, ha₂⟩
      have haeq : a₁ = a₂ :=
        Subtype.ext (hFA'_sep.eq_of_mem_connectedComponentIn a₁.property a₂.property ha₁ ha₂)
      exact hne (h1.symm.trans (haeq ▸ h2))
    · rcases Set.mem_iUnion₂.mp hz₁A with ⟨a₁, h1, ha₁⟩
      rcases Set.mem_iUnion₂.mp hz₂B with ⟨b₂, h2, hb₂⟩
      exact hne (h1.symm.trans ((hAB_link a₁ b₂ ha₁ hb₂).trans h2))
    · rcases Set.mem_iUnion₂.mp hz₁B with ⟨b₁, h1, hb₁⟩
      rcases Set.mem_iUnion₂.mp hz₂A with ⟨a₂, h2, ha₂⟩
      exact hne (h1.symm.trans ((hAB_link a₂ b₁ ha₂ hb₁).symm.trans h2))
    · rcases Set.mem_iUnion₂.mp hz₁B with ⟨b₁, h1, hb₁⟩
      rcases Set.mem_iUnion₂.mp hz₂B with ⟨b₂, h2, hb₂⟩
      have hbeq : b₁ = b₂ :=
        Subtype.ext (hFB'_sep.eq_of_mem_connectedComponentIn b₁.property b₂.property hb₁ hb₂)
      exact hne (h1.symm.trans (hbeq ▸ h2))
  -- Step 4: Each `Ω C` is clopen in `A ∪ B`, so distinct graph components lie in distinct
  -- topological components of `A ∪ B`.
  have hΩ_compl_open : ∀ C : Q, IsOpen ((A ∪ B) \ Ω C) := by
    -- Any point in `A` (resp. `B`) sharing its `A`- (resp. `B`-)component with a point of `Ω C`
    -- already lies in `Ω C`.
    have hmem_of_cc : ∀ {S : Set X} {u v w : X}, u ∈ S →
        v ∈ connectedComponentIn S u → v ∈ connectedComponentIn S w →
        u ∈ connectedComponentIn S w := fun hu hvu hvw => by
      rw [connectedComponentIn_eq hvw, ← connectedComponentIn_eq hvu]
      exact mem_connectedComponentIn hu
    intro C
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxU, hxnot⟩
    rcases hxU with hxA | hxB
    · refine ⟨connectedComponentIn A x, ?_, hA.connectedComponentIn,
        mem_connectedComponentIn hxA⟩
      intro z hz
      refine ⟨Or.inl (connectedComponentIn_subset A x hz), fun hzΩ => hxnot ?_⟩
      rcases hzΩ with hzA | hzB
      · rcases Set.mem_iUnion₂.mp hzA with ⟨a, hC, ha⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hC, hmem_of_cc hxA hz ha⟩)
      · rcases Set.mem_iUnion₂.mp hzB with ⟨b, hC, hb⟩
        obtain ⟨e, heFAB, hze⟩ := hFAB_cov z
          ⟨connectedComponentIn_subset A x hz, connectedComponentIn_subset B b.val hb⟩
        have hza : z ∈ connectedComponentIn A (aOf ⟨e, heFAB⟩).val :=
          connectedComponentIn_eq (haOf_mem ⟨e, heFAB⟩) ▸
            connectedComponentIn_mono e Set.inter_subset_left hze
        exact Or.inl (Set.mem_iUnion₂.mpr
          ⟨aOf ⟨e, heFAB⟩, (hAB_link (aOf ⟨e, heFAB⟩) b hza hb).trans hC, hmem_of_cc hxA hz hza⟩)
    · refine ⟨connectedComponentIn B x, ?_, hB.connectedComponentIn,
        mem_connectedComponentIn hxB⟩
      intro z hz
      refine ⟨Or.inr (connectedComponentIn_subset B x hz), fun hzΩ => hxnot ?_⟩
      rcases hzΩ with hzA | hzB
      · rcases Set.mem_iUnion₂.mp hzA with ⟨a, hC, ha⟩
        obtain ⟨e, heFAB, hze⟩ := hFAB_cov z
          ⟨connectedComponentIn_subset A a.val ha, connectedComponentIn_subset B x hz⟩
        have hzb : z ∈ connectedComponentIn B (bOf ⟨e, heFAB⟩).val :=
          connectedComponentIn_eq (hbOf_mem ⟨e, heFAB⟩) ▸
            connectedComponentIn_mono e Set.inter_subset_right hze
        exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨bOf ⟨e, heFAB⟩, (hAB_link a (bOf ⟨e, heFAB⟩) ha hzb).symm.trans hC,
            hmem_of_cc hxB hz hzb⟩)
      · rcases Set.mem_iUnion₂.mp hzB with ⟨b, hC, hb⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, hC, hmem_of_cc hxB hz hb⟩)
  -- Step 5: Pick one representative per graph component and apply `card_le_card_eqvGen_add_length`.
  let pick : Q → X := fun C => (hΩ_ne C).choose
  have hpick_mem : ∀ C : Q, pick C ∈ Ω C := fun C => (hΩ_ne C).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro C₁ C₂ hEq
    by_contra hne
    exact Set.disjoint_left.mp (hΩ_disj C₁ C₂ hne) (hpick_mem C₁) (hEq ▸ hpick_mem C₂)
  have hpick_sep : CompSeparated (A ∪ B) (Finset.univ.image pick) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy hconn => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨C, _, rfl⟩
      exact hΩ_sub C (hpick_mem C)
    · rcases Finset.mem_image.mp hx with ⟨C₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨C₂, _, rfl⟩
      have hCne : C₁ ≠ C₂ := fun h => hxy (by rw [h])
      have hcc_sub : connectedComponentIn (A ∪ B) (pick C₁) ⊆ Ω C₁ := by
        have hpc : IsPreconnected (connectedComponentIn (A ∪ B) (pick C₁)) :=
          isPreconnected_connectedComponentIn
        have hcov : connectedComponentIn (A ∪ B) (pick C₁) ⊆ Ω C₁ ∪ ((A ∪ B) \ Ω C₁) := by
          intro z hz
          by_cases h : z ∈ Ω C₁
          · exact Or.inl h
          · exact Or.inr ⟨connectedComponentIn_subset _ _ hz, h⟩
        have hnot_right :
            ¬ (connectedComponentIn (A ∪ B) (pick C₁) ∩ ((A ∪ B) \ Ω C₁)).Nonempty := by
          intro hne_r
          obtain ⟨z, _, hz1, _, hz2⟩ :=
            hpc (Ω C₁) ((A ∪ B) \ Ω C₁) (hΩ_open C₁) (hΩ_compl_open C₁) hcov
              ⟨pick C₁, mem_connectedComponentIn (hΩ_sub C₁ (hpick_mem C₁)), hpick_mem C₁⟩ hne_r
          exact hz2 hz1
        intro z hz
        by_contra hznot
        exact hnot_right ⟨z, hz, connectedComponentIn_subset _ _ hz, hznot⟩
      exact Set.disjoint_left.mp (hΩ_disj C₁ C₂ hCne) (hcc_sub hconn) (hpick_mem C₂)
  have hQ_le : Fintype.card Q ≤ cU := by
    have hcard := hU (Finset.univ.image pick) hpick_sep
    rwa [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ] at hcard
  calc #FA + #FB
      ≤ #FA' + #FB' := Nat.add_le_add (Finset.card_le_card hFA_sub) (Finset.card_le_card hFB_sub)
    _ = Fintype.card V := by simp [V]
    _ ≤ Fintype.card Q + L.length := card_le_card_eqvGen_add_length L
    _ ≤ cU + cAB := Nat.add_le_add hQ_le (hL_len ▸ hFAB_card)

/-- Double-tube wall-splitting bound: removing the closed strip `-(εm - τ) ≤ h x ≤ εp - τ` from an
open set `U` adds at most `cp + cm` connected components, where `cp` and `cm` bound the components
of the two thin tubes `|h x - εp| < τ` and `|-h x - εm| < τ`. -/
theorem doubleTube_compBound
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hh : Continuous h) {τ εp εm : ℝ}
    (hτ : 0 < τ) {c0 cp cm : ℕ}
    (hc0 : CompBound U c0)
    (hcp : CompBound {x ∈ U | |h x - εp| < τ} cp)
    (hcm : CompBound {x ∈ U | |-h x - εm| < τ} cm) :
    CompBound {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} (c0 + cp + cm) := by
  classical
  by_cases hsep : -(εm - τ) ≤ εp - τ
  · -- Decompose `U = Ap ∪ Bp` and `Bp = Am ∪ M` along the two shifted level tubes.
    let Ap : Set X := {x ∈ U | εp - τ < h x}
    let Bp : Set X := {x ∈ U | h x < εp + τ}
    let Am : Set X := {x ∈ U | h x < -(εm - τ)}
    let M : Set X := {x ∈ Bp | -(εm + τ) < h x}
    have hAp_open : IsOpen Ap := hU.inter (isOpen_lt continuous_const hh)
    have hBp_open : IsOpen Bp := hU.inter (isOpen_lt hh continuous_const)
    have hAm_open : IsOpen Am := hU.inter (isOpen_lt hh continuous_const)
    have hM_open : IsOpen M := hBp_open.inter (isOpen_lt continuous_const hh)
    have hAB_union : Ap ∪ Bp = U := Set.Subset.antisymm
      (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
      fun x hxU => if hgt : εp - τ < h x then Or.inl ⟨hxU, hgt⟩ else Or.inr ⟨hxU, by linarith⟩
    have hAB_inter : Ap ∩ Bp = {x ∈ U | |h x - εp| < τ} := by
      ext x
      simp only [Ap, Bp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
      constructor
      · rintro ⟨⟨hxU, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hxU, by linarith, by linarith⟩
      · rintro ⟨hxU, h1, h2⟩
        exact ⟨⟨hxU, by linarith⟩, ⟨hxU, by linarith⟩⟩
    have hAM_union : Am ∪ M = Bp := Set.Subset.antisymm
      (Set.union_subset (fun _ ⟨hxU, hlt⟩ => ⟨hxU, by linarith⟩) fun _ hx => hx.1)
      fun x hxB => if hlt : h x < -(εm - τ) then Or.inl ⟨hxB.1, hlt⟩ else Or.inr ⟨hxB, by linarith⟩
    have hAM_inter : Am ∩ M = {x ∈ U | |-h x - εm| < τ} := by
      ext x
      simp only [Am, M, Bp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
      constructor
      · rintro ⟨⟨hxU, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hxU, by linarith, by linarith⟩
      · rintro ⟨hxU, h1, h2⟩
        exact ⟨⟨hxU, by linarith⟩, ⟨⟨hxU, by linarith⟩, by linarith⟩⟩
    -- Pick a maximal component-separated set `FBp` for `Bp` via a first Mayer–Vietoris bound.
    have hBp_bound : CompBound Bp (c0 + cp) := by
      intro FB hFB
      have hmv := mayerVietoris_compBound hAp_open hBp_open (hAB_union.symm ▸ hc0)
        (hAB_inter.symm ▸ hcp) ∅ FB (.empty Ap) hFB
      simpa using hmv
    obtain ⟨FBp, hFBp_sep, _, hFBp_cov⟩ := hBp_bound.exists_max
    have hBp_exact : CompBound Bp #FBp := CompBound.of_cover hFBp_cov
    -- Split any separated subset `F` into positive (`Fp ⊆ Ap`) and negative (`Fm ⊆ Am`) parts.
    intro F hF
    let Fp : Finset X := F.filter fun x => εp - τ < h x
    let Fm : Finset X := F.filter fun x => h x < -(εm - τ)
    have hF_split : #F = #Fp + #Fm := by
      have hunion : Fp ∪ Fm = F := by
        ext x
        simp only [Fp, Fm, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases (hF.subset x hx).2 with hpos | hneg
          · exact Or.inl ⟨hx, hpos⟩
          · exact Or.inr ⟨hx, hneg⟩
      have hdisj : Disjoint Fp Fm := by
        rw [Finset.disjoint_left]
        intro x hxp hxm
        simp only [Fp, Fm, Finset.mem_filter] at hxp hxm
        linarith
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsep_filt : ∀ {S : Set X} {p : X → Prop} [DecidablePred p],
        S ⊆ {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} →
        (∀ x ∈ F, p x → x ∈ S) → CompSeparated S (F.filter p) := by
      intro S p _ hsub hmem
      refine ⟨fun x hx => hmem x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2,
        fun a ha b hb hab hcc => hF.separated a (Finset.mem_filter.mp ha).1
          b (Finset.mem_filter.mp hb).1 hab (connectedComponentIn_mono a hsub hcc)⟩
    have hFp_sep : CompSeparated Ap Fp :=
      hsep_filt (fun _ hz => ⟨hz.1, Or.inl hz.2⟩) (fun x hx hgt => ⟨(hF.subset x hx).1, hgt⟩)
    have hFm_sep : CompSeparated Am Fm :=
      hsep_filt (fun _ hz => ⟨hz.1, Or.inr hz.2⟩) (fun x hx hlt => ⟨(hF.subset x hx).1, hlt⟩)
    have h1 := mayerVietoris_compBound hAp_open hBp_open (hAB_union.symm ▸ hc0)
      (hAB_inter.symm ▸ hcp) Fp FBp hFp_sep hFBp_sep
    have h2 := mayerVietoris_compBound hAm_open hM_open (hAM_union.symm ▸ hBp_exact)
      (hAM_inter.symm ▸ hcm) Fm ∅ hFm_sep (.empty M)
    simp only [Finset.card_empty, add_zero] at h2
    omega
  · -- When the two open half-spaces overlap, the excised region is all of `U`.
    have hcov : {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} = U := Set.Subset.antisymm
      (fun _ hx => hx.1) fun x hx =>
        ⟨hx, if hgt : εp - τ < h x then Or.inl hgt else Or.inr (by linarith)⟩
    rw [hcov]
    exact fun F hF => (hc0 F hF).trans (by omega)

end MayerVietoris

end Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

end
