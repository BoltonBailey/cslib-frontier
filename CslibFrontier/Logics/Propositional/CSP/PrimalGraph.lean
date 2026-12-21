/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CSP
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

/-!
# Primal graphs of constraint satisfaction problems and nice-tree DP invariants

For a constraint satisfaction problem `F : CSP Rel V`, the **primal graph** `CSP.primalGraph F`
places an edge between distinct variables that appear together in the scope of some constraint of
`F`. Every constraint scope is therefore a clique of `CSP.primalGraph F`, so every constraint
scope is covered by some bag of any `RootedTreeDecomposition` or `NiceTreeDecomposition` of
`CSP.primalGraph F` (and likewise for `CSP.activePrimalGraph F` on `F.vars.toFinset`, which
remains finite even when `V` is infinite).

Over any valid `SimpleGraph.NiceTree V` covering all constraint scopes of `F`, we define the exact
partial-assignment count `CSP.subtreeSatCount` and recursive dynamic-programming specification
`CSP.specDPCount` / `CSP.specDPDecide`, proving the leaf, introduce, forget, and join recurrences
and the root identity `CSP.specDPCount = F.modelCount sem`.

## Main definitions

* `Cslib.Logic.PL.CSP.primalGraph`: primal graph on `V`.
* `Cslib.Logic.PL.CSP.activePrimalGraph`: induced primal graph on `F.vars.toFinset`.
* `Cslib.Logic.PL.CSP.subtreeSatCount`: count of satisfying partial extensions of a bag assignment.
* `Cslib.Logic.PL.CSP.specDPCount`, `Cslib.Logic.PL.CSP.specDPDecide`: nice-tree DP
  specifications.

## Main results

* `Cslib.Logic.PL.CSP.isClique_scope_of_mem`,
  `Cslib.Logic.PL.CSP.exists_coversFinset_scope_of_mem`: constraint scopes form cliques and lie in
  some bag.
* `Cslib.Logic.PL.CSP.subtreeSatCount_leaf`, `Cslib.Logic.PL.CSP.subtreeSatCount_introduce`,
  `Cslib.Logic.PL.CSP.subtreeSatCount_forget`, `Cslib.Logic.PL.CSP.subtreeSatCount_join`: exact
  DP recurrences.
* `Cslib.Logic.PL.CSP.specDPCount_eq_modelCount`,
  `Cslib.Logic.PL.CSP.specDPDecide_eq_true_iff_satisfiable`: correctness of the DP specification.
-/

public section

namespace Cslib.Logic.PL

namespace CSP

open SimpleGraph

section PrimalGraph

variable {Rel : Type*} {V : Type*}

/-- The primal graph of `F`: distinct variables sharing a constraint scope are adjacent. -/
@[expose] def primalGraph (F : CSP Rel V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ c ∈ F, u ∈ c.scope ∧ v ∈ c.scope
  symm := ⟨fun _ _ ⟨hne, c, hc, hu, hv⟩ => ⟨hne.symm, c, hc, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem primalGraph_adj {F : CSP Rel V} {u v : V} :
    F.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ c ∈ F, u ∈ c.scope ∧ v ∈ c.scope :=
  Iff.rfl

/-- Decidable adjacency on `F.primalGraph`. -/
instance instDecidableRelPrimalGraphAdj [DecidableEq V] (F : CSP Rel V) :
    DecidableRel F.primalGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ c ∈ F, u ∈ c.scope ∧ v ∈ c.scope))

/-- The scope of every constraint of `F` forms a clique in `F.primalGraph`. -/
theorem isClique_scope_of_mem [DecidableEq V] (F : CSP Rel V) {c : Constraint Rel V}
    (hc : c ∈ F) : F.primalGraph.IsClique (c.scope.toFinset : Set V) := fun _ hu _ hv huv =>
  ⟨huv, c, hc, List.mem_toFinset.1 hu, List.mem_toFinset.1 hv⟩

/-- Every constraint scope of `F` lies in some bag of any nice tree decomposition of
`F.primalGraph`. -/
theorem exists_coversFinset_scope_of_mem [DecidableEq V] {F : CSP Rel V}
    (N : F.primalGraph.NiceTreeDecomposition) {c : Constraint Rel V} (hc : c ∈ F) :
    N.tree.CoversFinset c.scope.toFinset :=
  N.exists_coversFinset_of_isClique (F.isClique_scope_of_mem hc)

/-- Every constraint scope of `F` lies in some bag of any rooted tree decomposition of
`F.primalGraph`. -/
theorem exists_bag_subset_scope_of_mem [DecidableEq V] {F : CSP Rel V} {n : ℕ}
    (R : F.primalGraph.RootedTreeDecomposition n) {c : Constraint Rel V} (hc : c ∈ F) :
    ∃ i, c.scope.toFinset ⊆ R.bag i :=
  R.exists_subset_bag_of_isClique (F.isClique_scope_of_mem hc)

/-- The primal graph induced on the active variables `F.vars.toFinset`. -/
@[expose] def activePrimalGraph [DecidableEq V] (F : CSP Rel V) :
    SimpleGraph {v : V // v ∈ F.vars.toFinset} :=
  F.primalGraph.induce (F.vars.toFinset : Set V)

/-- Decidable adjacency on `F.activePrimalGraph`. -/
instance instDecidableRelActivePrimalGraphAdj [DecidableEq V] (F : CSP Rel V) :
    DecidableRel F.activePrimalGraph.Adj := fun u v =>
  F.instDecidableRelPrimalGraphAdj u.val v.val

theorem mem_vars_finset_of_mem [DecidableEq V] {F : CSP Rel V} {c : Constraint Rel V}
    (hc : c ∈ F) {v : V} (hv : v ∈ c.scope) : v ∈ F.vars.toFinset :=
  List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, hv⟩)

/-- Lift a nice tree decomposition of `F.activePrimalGraph` into `NiceTree V` preserving validity,
empty root bag, width, size, and constraint-scope coverage. -/
@[expose] def liftActiveNiceTree [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) : NiceTree V :=
  N.tree.map Subtype.val

theorem liftActiveNiceTree_localValid [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) : (liftActiveNiceTree N).LocalValid :=
  NiceTree.localValid_map Subtype.val_injective N.localValid

theorem liftActiveNiceTree_bag [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) : (liftActiveNiceTree N).bag = ∅ := by
  rw [liftActiveNiceTree, NiceTree.bag_map Subtype.val_injective, N.bag_root, Finset.image_empty]

theorem liftActiveNiceTree_subtreeVerts [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) :
    (liftActiveNiceTree N).subtreeVerts = F.vars.toFinset := by
  ext v
  simp [liftActiveNiceTree, NiceTree.subtreeVerts_map, N.exists_mem_bag]

theorem liftActiveNiceTree_coversFinset [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) {c : Constraint Rel V} (hc : c ∈ F) :
    (liftActiveNiceTree N).CoversFinset c.scope.toFinset := by
  have hK : F.activePrimalGraph.IsClique
      ((c.scope.toFinset.subtype (· ∈ F.vars.toFinset)) : Set _) :=
    fun _ hu _ hw huw => F.isClique_scope_of_mem hc (Finset.mem_subtype.1 hu)
      (Finset.mem_subtype.1 hw) (mt Subtype.ext huw)
  have hImg : (c.scope.toFinset.subtype (· ∈ F.vars.toFinset)).image Subtype.val =
      c.scope.toFinset := Finset.ext fun v => by
    simpa [Finset.mem_subtype] using fun hv => F.mem_vars_finset_of_mem hc (List.mem_toFinset.1 hv)
  exact hImg ▸ NiceTree.coversFinset_map Subtype.val_injective
    (N.exists_coversFinset_of_isClique hK)

theorem liftActiveNiceTree_width [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) : (liftActiveNiceTree N).width = N.width :=
  NiceTree.width_map Subtype.val_injective N.tree

theorem liftActiveNiceTree_size [DecidableEq V] {F : CSP Rel V}
    (N : F.activePrimalGraph.NiceTreeDecomposition) : (liftActiveNiceTree N).size = N.size :=
  NiceTree.size_map Subtype.val N.tree

end PrimalGraph

/-! ### Exact subtree counting and DP recurrences -/

section TreeDP

variable {Rel V D : Type*} [DecidableEq V]

/-- Extend a partial assignment `σ` on `S ∩ U` with fallback assignment `α` outside `S ∩ U`. -/
@[expose] def extendSubtree (S U : Finset V) (σ : ↑(S ∩ U) → D) (α : V → D) : V → D :=
  fun v => if hv : v ∈ S ∩ U then σ ⟨v, hv⟩ else α v

open Classical in
/-- Finite set of partial assignments on `S ∩ U` agreeing with `α` on `B` and satisfying every
constraint of `F` whose scope lies inside `S`. -/
@[expose] noncomputable def subtreeSatSet [Finite D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) (U S B : Finset V) (α : V → D) : Finset (↑(S ∩ U) → D) :=
  letI := Fintype.ofFinite (↑(S ∩ U) → D)
  Finset.univ.filter fun σ =>
    (∀ v : ↑(S ∩ U), v.val ∈ B → σ v = α v.val) ∧
      ∀ c ∈ F, c.scope.toFinset ⊆ S → c.eval sem (extendSubtree S U σ α) = true

/-- Number of satisfying partial extensions of `α` on `S ∩ U`. -/
@[expose] noncomputable def subtreeSatCount [Finite D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) (U S B : Finset V) (α : V → D) : ℕ :=
  (subtreeSatSet sem F U S B α).card

/-- `subtreeSatCount` equals the cardinality of `subtreeSatSet`. -/
theorem subtreeSatCount_eq [Finite D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) (U S B : Finset V) (α : V → D) :
    subtreeSatCount sem F U S B α = (subtreeSatSet sem F U S B α).card :=
  rfl

/-- Membership characterization for `subtreeSatSet`. -/
theorem mem_subtreeSatSet [Finite D] {sem : Rel → List D → Bool} {F : CSP Rel V}
    {U S B : Finset V} {α : V → D} {σ : ↑(S ∩ U) → D} :
    σ ∈ subtreeSatSet sem F U S B α ↔
      (∀ v : ↑(S ∩ U), v.val ∈ B → σ v = α v.val) ∧
        ∀ c ∈ F, c.scope.toFinset ⊆ S → c.eval sem (extendSubtree S U σ α) = true := by
  classical
  simp [subtreeSatSet]

private theorem extendSubtree_eval_congr {sem : Rel → List D → Bool} {F : CSP Rel V}
    {U S₁ S₂ : Finset V} (hU : F.vars.toFinset ⊆ U) {c : Constraint Rel V} (hc : c ∈ F)
    (hc1 : c.scope.toFinset ⊆ S₁) (hc2 : c.scope.toFinset ⊆ S₂)
    {σ₁ : ↑(S₁ ∩ U) → D} {σ₂ : ↑(S₂ ∩ U) → D} {α₁ α₂ : V → D}
    (hagree : ∀ v (hv1 : v ∈ S₁ ∩ U) (hv2 : v ∈ S₂ ∩ U), v ∈ c.scope → σ₁ ⟨v, hv1⟩ = σ₂ ⟨v, hv2⟩) :
    c.eval sem (extendSubtree S₁ U σ₁ α₁) = c.eval sem (extendSubtree S₂ U σ₂ α₂) :=
  Constraint.eval_congr fun v hv => by
    have hvU := hU (F.mem_vars_finset_of_mem hc hv)
    simp [extendSubtree, hc1 (List.mem_toFinset.2 hv), hc2 (List.mem_toFinset.2 hv),
      hvU, hagree _ _ _ hv]

private theorem extendSubtree_eval_bag {sem : Rel → List D → Bool} {F : CSP Rel V}
    {U S B : Finset V} (hU : F.vars.toFinset ⊆ U) {c : Constraint Rel V} (hc : c ∈ F)
    (hcS : c.scope.toFinset ⊆ S) (hcB : c.scope.toFinset ⊆ B)
    {σ : ↑(S ∩ U) → D} {α : V → D} (hσB : ∀ v : ↑(S ∩ U), v.val ∈ B → σ v = α v.val) :
    c.eval sem (extendSubtree S U σ α) = c.eval sem α :=
  Constraint.eval_congr fun v hv => by
    have hvS : v ∈ S ∩ U :=
      Finset.mem_inter.2 ⟨hcS (List.mem_toFinset.2 hv), hU (F.mem_vars_finset_of_mem hc hv)⟩
    simpa [extendSubtree, hvS] using hσB ⟨v, hvS⟩ (hcB (List.mem_toFinset.2 hv))

/-- Satisfaction of the constraints inside `S` does not depend on the values outside `S ∩ U`. -/
private theorem forall_eval_extendSubtree_iff {sem : Rel → List D → Bool} {F : CSP Rel V}
    {U S : Finset V} (hU : F.vars.toFinset ⊆ U) {σ : ↑(S ∩ U) → D} {α β : V → D} :
    (∀ c ∈ F, c.scope.toFinset ⊆ S → c.eval sem (extendSubtree S U σ α) = true) ↔
      ∀ c ∈ F, c.scope.toFinset ⊆ S → c.eval sem (extendSubtree S U σ β) = true :=
  forall₂_congr fun _ hc => forall_congr' fun hcS => by
    rw [extendSubtree_eval_congr hU hc hcS hcS (α₂ := β) fun _ _ _ _ => rfl]

theorem subtreeSatCount_congr [Finite D] (sem : Rel → List D → Bool) {F : CSP Rel V}
    {U S B : Finset V} (hU : F.vars.toFinset ⊆ U) {α β : V → D}
    (h : ∀ v ∈ B ∩ U, α v = β v) :
    subtreeSatCount sem F U S B α = subtreeSatCount sem F U S B β := by
  refine congrArg Finset.card (Finset.ext fun σ => ?_)
  rw [mem_subtreeSatSet, mem_subtreeSatSet, forall_eval_extendSubtree_iff hU (α := α) (β := β)]
  grind

theorem subtreeSatCount_empty_eq_modelCountOn [Fintype D] [Inhabited D]
    (sem : Rel → List D → Bool) {F : CSP Rel V}
    {U S : Finset V} (hU : F.vars.toFinset ⊆ U) (hF : ∀ c ∈ F, c.scope.toFinset ⊆ S) (α : V → D) :
    subtreeSatCount sem F U S ∅ α = CSP.modelCountOn sem F (S ∩ U) := by
  refine congrArg Finset.card (Finset.ext fun σ => ?_)
  simp only [mem_subtreeSatSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, false_implies, implies_true, CSP.eval, List.all_eq_true]
  refine forall₂_congr fun c hc => ?_
  rw [forall_prop_of_true (hF c hc)]
  exact Eq.congr_left (Constraint.eval_congr fun v hv => by
    simp [extendSubtree, hF c hc (List.mem_toFinset.2 hv), hU (F.mem_vars_finset_of_mem hc hv)])

theorem subtreeSatCount_root_eq_modelCount [Fintype D] [Inhabited D]
    (sem : Rel → List D → Bool) {F : CSP Rel V}
    {S : Finset V} (hS : F.vars.toFinset ⊆ S) (α : V → D) :
    subtreeSatCount sem F F.vars.toFinset S ∅ α = CSP.modelCount sem F := by
  rw [subtreeSatCount_empty_eq_modelCountOn sem Finset.Subset.rfl
    (fun c hc v hv => hS (F.mem_vars_finset_of_mem hc (List.mem_toFinset.1 hv))) α,
    Finset.inter_eq_right.2 hS, modelCount]

private theorem mem_subtreeSatSet_restrict [Finite D] {sem : Rel → List D → Bool}
    {F : CSP Rel V} {U S S' B B' : Finset V} (hS : S' ⊆ S) (hB : B' ⊆ B)
    (hU : F.vars.toFinset ⊆ U) {α : V → D} {σ : ↑(S ∩ U) → D}
    (hσ : σ ∈ subtreeSatSet sem F U S B α) :
    (fun x : ↑(S' ∩ U) => σ ⟨x.val, by grind⟩) ∈ subtreeSatSet sem F U S' B' α :=
  mem_subtreeSatSet.2 ⟨fun _ hx => (mem_subtreeSatSet.1 hσ).1 _ (hB hx), fun c hc hcS' =>
    (extendSubtree_eval_congr hU hc hcS' (hcS'.trans hS) fun _ _ _ _ => rfl).trans
      ((mem_subtreeSatSet.1 hσ).2 c hc (hcS'.trans hS))⟩

theorem subtreeSatCount_leaf [Finite D] [Inhabited D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) (U : Finset V) (α : V → D) :
    subtreeSatCount sem F U ∅ ∅ α =
      if ∀ c ∈ F, c.scope = [] → c.eval sem (fun _ => default) = true then 1 else 0 := by
  classical
  have : IsEmpty ↑((∅ : Finset V) ∩ U) := ⟨fun x => by simpa using x.property⟩
  split_ifs with h
  · exact (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun σ => by
      simpa +contextual [mem_subtreeSatSet, Constraint.eval] using h)).trans (by simp)
  · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
      h (by simpa +contextual [mem_subtreeSatSet, Constraint.eval] using hσ))

theorem subtreeSatCount_introduce [Finite D] (sem : Rel → List D → Bool) {F : CSP Rel V}
    {U S B : Finset V} {v : V} (hvS : v ∉ S) (hBS : B ⊆ S) (hU : F.vars.toFinset ⊆ U)
    (hcov : ∀ c ∈ F, c.scope.toFinset ⊆ insert v S →
      c.scope.toFinset ⊆ S ∨ c.scope.toFinset ⊆ insert v B)
    (α : V → D) :
    subtreeSatCount sem F U (insert v S) (insert v B) α =
      if ∀ c ∈ F, c.scope.toFinset ⊆ insert v B → v ∈ c.scope → c.eval sem α = true then
        subtreeSatCount sem F U S B α
      else 0 := by
  classical
  split_ifs with hAll
  · refine Finset.card_nbij'
      (fun σ x => σ ⟨x.val, by grind⟩)
      (fun τ x => if hx : x.val ∈ S ∩ U then τ ⟨x.val, hx⟩ else α x.val)
      (fun _ hσ => mem_subtreeSatSet_restrict (Finset.subset_insert v S)
        (Finset.subset_insert v B) hU hσ)
      (fun τ hτ => ?_)
      (fun σ hσ => funext fun x => by
        have := (mem_subtreeSatSet.1 (Finset.mem_coe.1 hσ)).1 x
        grind)
      (fun _ _ => funext fun x => dite_eq_left x.property)
    simp only [Finset.mem_coe, mem_subtreeSatSet] at hτ ⊢
    have hσB (x : ↑(insert v S ∩ U)) (hxB : x.val ∈ insert v B) :
        (if hx : x.val ∈ S ∩ U then τ ⟨x.val, hx⟩ else α x.val) = α x.val := by grind
    refine ⟨hσB, fun c hc hcIS => ?_⟩
    by_cases hvc : v ∈ c.scope
    · have hcIB := (hcov c hc hcIS).resolve_left fun h => hvS (h (List.mem_toFinset.2 hvc))
      exact (extendSubtree_eval_bag hU hc hcIS hcIB hσB).trans (hAll c hc hcIB hvc)
    · have hcS : c.scope.toFinset ⊆ S := by grind [List.mem_toFinset]
      exact (extendSubtree_eval_congr hU hc hcIS hcS fun _ _ hwS _ => dite_eq_left hwS).trans
        (hτ.2 c hc hcS)
  · obtain ⟨c, hc, hcIB, -, hcEval⟩ : ∃ c ∈ F, c.scope.toFinset ⊆ insert v B ∧ v ∈ c.scope ∧
        c.eval sem α ≠ true := by simpa using hAll
    exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun σ hσ => hcEval <|
      (extendSubtree_eval_bag hU hc (hcIB.trans (Finset.insert_subset_insert v hBS)) hcIB
        (mem_subtreeSatSet.1 hσ).1).symm.trans
        ((mem_subtreeSatSet.1 hσ).2 c hc (hcIB.trans (Finset.insert_subset_insert v hBS))))

theorem subtreeSatCount_forget [Fintype D] [Inhabited D] (sem : Rel → List D → Bool)
    {F : CSP Rel V} {U S B : Finset V}
    {v : V} (hvB : v ∈ B) (hvS : v ∈ S) (hU : F.vars.toFinset ⊆ U) (α : V → D) :
    subtreeSatCount sem F U S (B.erase v) α =
      if v ∈ U then ∑ d : D, subtreeSatCount sem F U S B (Function.update α v d)
      else subtreeSatCount sem F U S B (Function.update α v default) := by
  classical
  split_ifs with hvU
  · have hvSU : v ∈ S ∩ U := Finset.mem_inter.2 ⟨hvS, hvU⟩
    rw [subtreeSatCount, Finset.card_eq_sum_card_fiberwise
      (f := fun σ : ↑(S ∩ U) → D => σ ⟨v, hvSU⟩) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun d _ => congrArg Finset.card (Finset.ext fun σ => ?_)
    simp only [Finset.mem_filter, mem_subtreeSatSet,
      forall_eval_extendSubtree_iff hU (α := α) (β := Function.update α v d)]
    grind [Function.update_apply, Subtype.ext_iff]
  · refine congrArg Finset.card (Finset.ext fun σ => ?_)
    rw [mem_subtreeSatSet, mem_subtreeSatSet,
      forall_eval_extendSubtree_iff hU (α := α) (β := Function.update α v default)]
    grind [Function.update_apply]

theorem subtreeSatCount_join [Finite D] (sem : Rel → List D → Bool) {F : CSP Rel V}
    {U S_L S_R B : Finset V} (hdisj : Disjoint (S_L \ B) S_R) (hU : F.vars.toFinset ⊆ U)
    (hcov : ∀ c ∈ F, c.scope.toFinset ⊆ S_L ∪ S_R → c.scope.toFinset ⊆ S_L ∨ c.scope.toFinset ⊆ S_R)
    (α : V → D) :
    subtreeSatCount sem F U (S_L ∪ S_R) B α =
      subtreeSatCount sem F U S_L B α * subtreeSatCount sem F U S_R B α := by
  classical
  rw [subtreeSatCount, subtreeSatCount, subtreeSatCount, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun σ => (fun x => σ ⟨x.val, by grind⟩, fun x => σ ⟨x.val, by grind⟩))
    (fun p x => if hxL : x.val ∈ S_L then p.1 ⟨x.val, by grind⟩ else p.2 ⟨x.val, by grind⟩)
    (fun _ hσ => Finset.mem_coe.2 (Finset.mem_product.2
      ⟨mem_subtreeSatSet_restrict Finset.subset_union_left Finset.Subset.rfl hU hσ,
        mem_subtreeSatSet_restrict Finset.subset_union_right Finset.Subset.rfl hU hσ⟩))
    (fun ⟨σL, σR⟩ hp => ?_)
    (fun _ _ => funext fun _ => by grind)
    (fun ⟨σL, σR⟩ hp => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_subtreeSatSet] at hp
      exact Prod.ext (funext fun x => by grind)
        (funext fun x => by grind [Finset.disjoint_left]))
  simp only [Finset.mem_coe, Finset.mem_product, mem_subtreeSatSet] at hp ⊢
  rcases hp with ⟨⟨hLB, hLF⟩, ⟨hRB, hRF⟩⟩
  refine ⟨fun x hxB => by grind, fun c hc hcU => ?_⟩
  rcases hcov c hc hcU with hcL | hcR
  · exact (extendSubtree_eval_congr hU hc hcU hcL fun _ _ _ _ => by grind).trans (hLF c hc hcL)
  · exact (extendSubtree_eval_congr hU hc hcU hcR fun _ _ _ _ => by
      grind [Finset.disjoint_left]).trans (hRF c hc hcR)

section FintypeDomain

variable [Fintype D] [Inhabited D]

/-- Nice-tree dynamic programming specification returning the exact number of satisfying partial
extensions on `T.subtreeVerts ∩ U` extending `α` on `T.bag`. -/
@[expose] noncomputable def specDPCount (sem : Rel → List D → Bool) (F : CSP Rel V)
    (U : Finset V) : NiceTree V → (V → D) → ℕ
  | .leaf, _ =>
    if ∀ c ∈ F, c.scope = [] → c.eval sem (fun _ => default) = true then 1 else 0
  | .introduce v child, α =>
    if ∀ c ∈ F, c.scope.toFinset ⊆ insert v child.bag → v ∈ c.scope → c.eval sem α = true then
      specDPCount sem F U child α
    else 0
  | .forget v child, α =>
    if v ∈ U then ∑ d : D, specDPCount sem F U child (Function.update α v d)
    else specDPCount sem F U child (Function.update α v default)
  | .join left right, α =>
    specDPCount sem F U left α * specDPCount sem F U right α

/-- Nice-tree dynamic programming specification for satisfiability. -/
@[expose] noncomputable def specDPDecide (sem : Rel → List D → Bool) (F : CSP Rel V)
    (U : Finset V) : NiceTree V → (V → D) → Bool
  | .leaf, _ =>
    F.all fun c => !decide (c.scope = []) || c.eval sem (fun _ => default)
  | .introduce v child, α =>
    (F.all fun c =>
      !(decide (c.scope.toFinset ⊆ insert v child.bag) && decide (v ∈ c.scope)) || c.eval sem α) &&
      specDPDecide sem F U child α
  | .forget v child, α =>
    if v ∈ U then decide (∃ d : D, specDPDecide sem F U child (Function.update α v d) = true)
    else specDPDecide sem F U child (Function.update α v default)
  | .join left right, α =>
    specDPDecide sem F U left α && specDPDecide sem F U right α

theorem specDPCount_eq_subtreeSatCount (sem : Rel → List D → Bool) {F : CSP Rel V}
    {U : Finset V} (hU : F.vars.toFinset ⊆ U) :
    ∀ {T : NiceTree V}, T.LocalValid →
      (∀ c ∈ F, c.scope.toFinset ⊆ T.subtreeVerts → T.CoversFinset c.scope.toFinset) →
      ∀ α, specDPCount sem F U T α = subtreeSatCount sem F U T.subtreeVerts T.bag α
  | .leaf, _, _, α => (subtreeSatCount_leaf sem F U α).symm
  | .introduce v child, hval, hcov, α => by
    rw [specDPCount, NiceTree.subtreeVerts, NiceTree.bag,
      subtreeSatCount_introduce sem hval.1 child.bag_subset_subtreeVerts hU
        (fun c hc h => ((hcov c hc h).imp_right NiceTree.coversFinset_subset_subtreeVerts).symm) α,
      specDPCount_eq_subtreeSatCount sem hU hval.2 (fun c hc h =>
        (hcov c hc (h.trans (Finset.subset_insert _ _))).elim (fun hb =>
          NiceTree.coversFinset_of_subset_bag fun _ hw =>
            (Finset.mem_insert.1 (hb hw)).resolve_left fun h' => hval.1 (h' ▸ h hw)) id) α]
  | .forget v child, hval, hcov, α => by
    simp only [specDPCount, NiceTree.subtreeVerts, NiceTree.bag,
      specDPCount_eq_subtreeSatCount sem hU hval.2 fun c hc h =>
        (hcov c hc h).elim
          (fun hb => NiceTree.coversFinset_of_subset_bag (hb.trans (Finset.erase_subset v _))) id]
    exact (subtreeSatCount_forget sem hval.1 (child.bag_subset_subtreeVerts hval.1) hU α).symm
  | .join left right, ⟨hbag, hdisj, hcL, hcR⟩, hcov, α => by
    have hbranch {A B : NiceTree V} (hd : Disjoint (A.subtreeVerts \ A.bag) B.subtreeVerts)
        {K : Finset V} (hA : K ⊆ A.subtreeVerts)
        (h : K ⊆ A.bag ∨ A.CoversFinset K ∨ B.CoversFinset K) : A.CoversFinset K :=
      h.elim NiceTree.coversFinset_of_subset_bag fun h' =>
        h'.elim id fun hB => NiceTree.coversFinset_of_subset_bag fun v hv => by
          have := NiceTree.coversFinset_subset_subtreeVerts hB hv
          grind [Finset.disjoint_left]
    rw [specDPCount, NiceTree.subtreeVerts, NiceTree.bag,
      subtreeSatCount_join sem hdisj hU (fun c hc h =>
        (hcov c hc h).elim (fun hb => .inl (hb.trans left.bag_subset_subtreeVerts))
          (Or.imp NiceTree.coversFinset_subset_subtreeVerts
            NiceTree.coversFinset_subset_subtreeVerts)) α,
      specDPCount_eq_subtreeSatCount sem hU hcL (fun c hc h =>
        hbranch hdisj h (hcov c hc (h.trans Finset.subset_union_left))) α,
      specDPCount_eq_subtreeSatCount sem hU hcR (fun c hc h =>
        hbranch (NiceTree.disjoint_join_right hbag hdisj) h
          ((hcov c hc (h.trans Finset.subset_union_right)).imp (hbag ▸ ·) Or.symm)) α, hbag]

theorem specDPCount_pos_iff_specDPDecide (sem : Rel → List D → Bool) (F : CSP Rel V)
    (U : Finset V) (T : NiceTree V) (α : V → D) :
    0 < specDPCount sem F U T α ↔ specDPDecide sem F U T α = true := by
  classical
  induction T generalizing α <;> simp only [specDPCount, specDPDecide]
  · split_ifs <;> simp_all [imp_iff_not_or]
  · split_ifs <;> simp_all [imp_iff_not_or, or_assoc]
  · split_ifs
    · rw [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
      simp [← Nat.pos_iff_ne_zero, *]
    · simp [*]
  · simp_all [Nat.pos_iff_ne_zero]

theorem specDPCount_eq_modelCount (sem : Rel → List D → Bool) {F : CSP Rel V}
    {T : NiceTree V} (hval : T.LocalValid) (hbag : T.bag = ∅)
    (hsub : F.vars.toFinset ⊆ T.subtreeVerts) (hcov : ∀ c ∈ F, T.CoversFinset c.scope.toFinset)
    (α : V → D) :
    specDPCount sem F F.vars.toFinset T α = CSP.modelCount sem F := by
  rw [specDPCount_eq_subtreeSatCount sem Finset.Subset.rfl hval (fun c hc _ => hcov c hc) α,
    hbag, subtreeSatCount_root_eq_modelCount sem hsub α]

theorem specDPDecide_eq_true_iff_satisfiable (sem : Rel → List D → Bool) {F : CSP Rel V}
    {T : NiceTree V} (hval : T.LocalValid) (hbag : T.bag = ∅)
    (hsub : F.vars.toFinset ⊆ T.subtreeVerts) (hcov : ∀ c ∈ F, T.CoversFinset c.scope.toFinset)
    (α : V → D) :
    specDPDecide sem F F.vars.toFinset T α = true ↔ CSP.Satisfiable sem F := by
  rw [← specDPCount_pos_iff_specDPDecide, specDPCount_eq_modelCount sem hval hbag hsub hcov α,
    CSP.modelCount_pos_iff]

theorem specDPCount_primalGraph_eq_modelCount (sem : Rel → List D → Bool)
    {F : CSP Rel V} (N : F.primalGraph.NiceTreeDecomposition) (α : V → D) :
    specDPCount sem F F.vars.toFinset N.tree α = CSP.modelCount sem F :=
  specDPCount_eq_modelCount sem N.localValid N.bag_root
    (fun v _ => N.exists_mem_bag v) (fun _ hc => F.exists_coversFinset_scope_of_mem N hc) α

theorem specDPCount_activePrimalGraph_eq_modelCount (sem : Rel → List D → Bool)
    {F : CSP Rel V} (N : F.activePrimalGraph.NiceTreeDecomposition) (α : V → D) :
    specDPCount sem F F.vars.toFinset (liftActiveNiceTree N) α = CSP.modelCount sem F :=
  specDPCount_eq_modelCount sem (liftActiveNiceTree_localValid N) (liftActiveNiceTree_bag N)
    (by rw [liftActiveNiceTree_subtreeVerts])
    (fun _ hc => liftActiveNiceTree_coversFinset N hc) α

end FintypeDomain

end TreeDP

end CSP

end Cslib.Logic.PL
