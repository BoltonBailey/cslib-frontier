/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Tactic.GCongr
public import CslibFrontier.Algorithms.PRAM.Unification.BinaryFinish
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.IndexedPrincipalTyping
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenTyping
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelSetup

/-!
# Conditional parallel inference for closed STLC

The program accepts a scope-resolved array in any row order. The compiler,
component labeler, saturation loop and final cycle test leave the shared
principal type DAG indexed by the original result and binder ports on success.
The kernels certify labeling and descriptor publication under the same write rule.

## Main results

* `InferenceLayout.program_spec` characterizes acceptance by finite principal
  depth. For *n* source rows, `d = 3 * n` always suffices. On success any
  upper bound *d* on the joint principal depth suffices. The resource bound
  `InferenceLayout.limit` uses at most `d + 1` rounds and `d + 1` peeling waves.
* `InferenceResult.principal` characterizes the source typings by substitution.
  `InferenceResult.joint_readback` characterizes simultaneous typings of all
  occurrences and binders by one substitution into the returned descriptor table.
* `InferenceResult.waves_eq_principalDepth` proves that the first complete
  peeling wave of an accepted input is exactly one past its joint principal depth.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM FirstOrder Relation TermRewriting.RankedTermGraph Untyped
open TermRewriting.RankedTermGraph.Parallel
open TermRewriting (RankedTermGraph)

universe u

variable {n M P w : ℕ} {rule : WriteRule} {Base : Type*}

/-- Zero identifies a variable and one identifies an arrow. Atoms in
the type language have no separate tag in the binary graph. -/
private theorem arrowTagEncoding (Base : Type*) (rows : Fin n → ScopedRow n) :
    TagEncoding (graph Base rows) (tag rows) where
  zero := tag_eq_zero_iff rows
  same := by
    intro i j a b f g xs ys hi hj
    have one {v : Fin (3 * n)} {arity : ℕ} {sym : (typeLanguage Base).Functions arity}
        {args : Fin arity → Fin (3 * n)} (app : (graph Base rows).node v = .app sym args) :
        tag rows v = 1 := by
      obtain ⟨p | k, rfl⟩ := (vertexEquiv n).surjective v
      · change (graph Base rows).node (port p) = _ at app
        rw [node_port] at app
        cases app
      · change (graph Base rows).node (helper k) = _ at app
        change tag rows (helper k) = 1
        rw [node_helper] at app
        rw [tag_helper]
        cases e : (rows k).constraint k with
        | same => rw [e] at app; cases app
        | arrow => rfl
    exact iff_of_true ((one hi).trans (one hj).symm) (graph_clashFree Base rows ⊤ hi hj trivial)

/-- The loop fuel is fixed by the number of vertices. The exit tests determine
how many iterations the program executes. -/
def InferenceLayout.program (layout : InferenceLayout n M) {rule : WriteRule}
    (kernels : layout.finish.round.Kernels rule P w) : Program P :=
  (layout.setup kernels.labeling.code).seq (layout.finish.solve kernels (3 * n + 1))

/-- The bound includes setup, saturation and the final quotient test. -/
@[expose] def InferenceLayout.limit (layout : InferenceLayout n M) {rule : WriteRule}
    (kernels : layout.finish.round.Kernels rule P w) (rounds waves : ℕ) : Usage :=
  (setupLimit n M kernels.labeling.limit).thenDo
    (((⟨3, 3, M + 1⟩ : Usage).loopLimit
      (layout.finish.round.limit kernels.publisher.limit kernels.labeling.limit)
      (rounds + 1)).thenDo
      (layout.finish.limit kernels.publisher.limit waves))

/-- The output retains the least flat partition and its ordered descriptors.
The root and all reported ports are located through the same label column. -/
abbrev InferenceResult (layout : InferenceLayout n M) (Base : Type*)
    (rows : Fin n → ScopedRow n) (memory : Memory M w) (waves : ℕ) : Prop :=
  BinarySolveResult layout.finish (graph Base rows) TypeSymbol.arrow (requests rows) memory waves

/-- The status word is zero exactly on acceptance. -/
@[expose] def InferenceLayout.Accepts (layout : InferenceLayout n M) (memory : Memory M w) : Prop :=
  (memory layout.finish.peel.flagRoot).val = 0

/-- On acceptance, a type over any carrier of unknowns is a typing of
the input precisely when it is an instance of the principal type. -/
theorem InferenceResult.principal {layout : InferenceLayout n M}
    {rows : Fin n → ScopedRow n} {memory : Memory M w} {waves : ℕ}
    (result : InferenceResult layout Base rows memory waves)
    {Var : Type*} [HasFresh Var] {row : Fin n} {t : Term Var}
    (source : ResolvedLayout rows [] row t) (covers : source.preorder.Perm (List.finRange n))
    (accepted : layout.Accepts memory) :
    ∃ h : WellFounded (quotient Base rows).Child,
      let principal := principalTypes Base rows h (ScopedRow.resultPort row)
      Typing [] t principal ∧ ∀ {Meta : Type u} (A : Ty (Base ⊕ Meta)),
        Typing [] t A ↔ ∃ σ : Classes Base rows → Ty (Base ⊕ Meta),
          principal.subst σ = A := by
  let h := wellFounded_child (result.accepts.mp accepted)
  have typing := source.typing_of_indexed_principalTypes h
  refine ⟨h, typing, fun _ => ⟨fun ht => source.indexed_principalTypes_factor_typing covers h ht,
    ?_⟩⟩
  rintro ⟨σ, rfl⟩
  exact typing.liftTypes (Ty.subst σ ∘ Ty.base)

/-- The returned label column locates the principal type of every numerical port
in the descriptor table. Readback names the remaining unknowns by their label
addresses, with distinct addresses for distinct canonical classes. -/
theorem InferenceResult.readback_matches_principalTypes {layout : InferenceLayout n M}
    {rows : Fin n → ScopedRow n} {memory : Memory M w} {waves : ℕ}
    (result : InferenceResult layout Base rows memory waves)
    (h : WellFounded (quotient Base rows).Child) :
    let returned :=
      decodeBinaryGraph layout.finish.peel.binary memory (TypeSymbol.arrow (Base := Base))
    ∃ (labels : Fin (3 * n) → Fin (3 * n))
      (address : Classes Base rows ↪ Fin (3 * n))
      (dag : WellFounded returned.Child),
      layout.finish.round.graph.components.ReadsFlatLabels memory labels ∧
      (∀ i, address (Quotient.mk _ i) = labels i) ∧
      ∀ p, typeTermEquiv.symm (returned.readback dag (labels (port p))) =
        (principalTypes Base rows h p).subst (fun c => .base (.inr (address c))) := by
  obtain ⟨labels, address, dag, flat, atLabel, readback⟩ := result.readback h
  refine ⟨labels, address, dag, flat, atLabel, ?_⟩
  intro p
  apply typeTermEquiv.injective
  rw [Equiv.apply_symm_apply, readback, ← typeTermEquiv_subst,
    principalTypes, portTypes, Equiv.apply_symm_apply]
  simp only [typeTermEquiv_meta, TermRewriting.relabel_eq_subst]

/-- The labels and ordered descriptors in an accepted memory give a joint
principal assignment for the empty stack. `IsPrincipalAssignment.assignment_iff`
recovers simultaneous typings by substitution at all slots. -/
theorem InferenceResult.joint_readback {layout : InferenceLayout n M}
    {rows : Fin n → ScopedRow n} {mem : Memory M w} {waves : ℕ}
    (result : InferenceResult layout Base rows mem waves)
    {Var : Type*} [DecidableEq Var] {root : Fin n} {t : Term Var}
    (source : ResolvedLayout rows [] root t)
    (covers : source.preorder.Perm (List.finRange n)) (accepted : layout.Accepts mem) :
    let returned :=
      decodeBinaryGraph layout.finish.peel.binary mem (TypeSymbol.arrow (Base := Base))
    ∃ (labels : Fin (3 * n) → Fin (3 * n)) (dag : WellFounded returned.Child),
      let ty := fun p => typeTermEquiv.symm (returned.readback dag (labels (port p)))
      layout.finish.round.graph.components.ReadsFlatLabels mem labels ∧
      IsPrincipalAssignment ([] : List (Ty (Base ⊕ Empty))) t [] (ty ∘ source.ports) := by
  dsimp only
  have h := wellFounded_child (result.accepts.mp accepted)
  obtain ⟨labels, addr, dag, flat, _, read⟩ := result.readback_matches_principalTypes h
  refine ⟨labels, dag, flat, ⟨Empty.elim, rfl⟩, ?_, ?_⟩
  · rw [funext read]
    have base := (source.satisfies_ofSlots_iff_constraints covers.symm.subset _).mpr
      (principalTypes_solves rows h)
    simpa only [TypeAssignment.atSlot_ofSlots, Function.comp_def, List.map_nil] using
      base.subst (fun c => .base (Sum.inr (addr c)))
  · rintro _ a ⟨_, rfl⟩ sat
    obtain ⟨σ, factor⟩ := source.indexed_principalTypes_factor_assignment covers h sat
    let fallback := fun _ : Fin (3 * n) => a.root
    refine ⟨Function.extend addr σ fallback, rfl, fun s => ?_⟩
    rw [Function.comp_apply, read, Ty.subst_subst, ← factor s]
    congr 1
    exact funext (fun c => addr.injective.extend_apply σ fallback c)

/-- Success bounds the peeling count by the maximum quotient height plus one. -/
theorem InferenceResult.waves_le_height {layout : InferenceLayout n M}
    {rows : Fin n → ScopedRow n} {memory : Memory M w} {waves d : ℕ}
    (result : InferenceResult layout Base rows memory waves)
    (h : WellFounded (quotient Base rows).Child)
    (depth : ∀ q, (quotient Base rows).height h q ≤ d) :
    waves ≤ d + 1 := by
  apply (result.isLeast_complete ⟨h.transGen.irrefl.irrefl⟩).2
  exact fun q => (peeled_iff_height_lt h _ q).mpr (Nat.lt_succ_of_le (depth q))

/-- Peeling includes the initial wave of leaves. For a resolved closed input
with acyclic quotient, the first complete wave is at joint principal depth plus one. -/
theorem InferenceResult.waves_eq_principalDepth {layout : InferenceLayout n M}
    {rows : Fin n → ScopedRow n} {memory : Memory M w} {waves : ℕ}
    (result : InferenceResult layout Base rows memory waves)
    {Var : Type*} {row : Fin n} {t : Term Var}
    (source : ResolvedLayout rows [] row t) (covers : source.preorder.Perm (List.finRange n))
    (accepted : layout.Accepts memory) :
    (waves : ℕ∞) = principalDepth t + 1 := by
  have acyclic := result.accepts.mp accepted
  let h := wellFounded_child acyclic
  let : Fintype (Classes Base rows) := Fintype.ofFinite _
  let : Nonempty (Classes Base rows) := ⟨Quotient.mk _ (port (ScopedRow.resultPort row))⟩
  rw [← source.indexedGraph_height_sup_eq covers h]
  suffices waves = Finset.univ.sup ((quotient Base rows).height h) + 1 by exact_mod_cast this
  refine Nat.le_antisymm (result.waves_le_height h fun q =>
    Finset.le_sup (f := (quotient Base rows).height h) (Finset.mem_univ q)) ?_
  exact (peeled_all_iff_height_lt h waves).mp (result.isLeast_complete acyclic).1

/-- A finite principal depth gives a model of the indexed equations. Conversely,
acyclicity realizes the depth as the maximum height of a finite quotient. -/
private theorem wellFounded_iff_principalDepth_lt_top {Var : Type*} {row : Fin n} {t : Term Var}
    {rows : Fin n → ScopedRow n} (source : ResolvedLayout rows [] row t)
    (covers : source.preorder.Perm (List.finRange n)) :
    WellFounded (quotient Base rows).Child ↔ principalDepth t < ⊤ := by
  classical
  constructor
  · intro h
    let : Fintype (Classes Base rows) := Fintype.ofFinite _
    rw [← source.indexedGraph_height_sup_eq covers h]
    exact ENat.natCast_lt_top _
  · intro h
    obtain ⟨d, depth⟩ := ENat.ne_top_iff_exists.mp h.ne
    obtain ⟨a, valid, _⟩ := (principalDepth_le_iff (Base := Base ⊕ Unit)).mp depth.ge
    obtain ⟨τ, _, solves⟩ := source.numericSolution_of_assignment covers a valid
    obtain ⟨_, model, _⟩ := (numeric_iff_model rows τ).mp solves
    exact wellFounded_child model.closure_clashFree_acyclic.2

private theorem phase_bounds {rows : Fin n → ScopedRow n} {d : ℕ}
    (bound : 3 * n ≤ d ∨ ∃ h : WellFounded (quotient Base rows).Child,
      ∀ q, (quotient Base rows).height h q ≤ d) :
    (graph Base rows).rounds (requests rows) (min d (3 * n)) =
      (graph Base rows).closure (requests rows) ∧
    (∀ {layout : InferenceLayout n M} {m : Memory M w} {waves : ℕ},
      InferenceResult layout Base rows m waves → waves ≤ d + 1) := by
  by_cases size : 3 * n ≤ d
  · rw [min_eq_right size]
    exact ⟨by simpa using (graph Base rows).rounds_eq_closure_card (requests rows),
      fun {_ _ _} result => (result.waveBound.trans size).trans (Nat.le_succ d)⟩
  rw [min_eq_left (le_of_not_ge size)]
  obtain ⟨h, heights⟩ := bound.resolve_left size
  exact ⟨rounds_eq_closure_of_height_bound (graph_clashFree Base rows _) h heights,
    fun {_ _ _} result => result.waves_le_height h heights⟩

/-- Solve an arbitrary table of binary rows. The vertex count always suffices.
A height bound on an acyclic quotient bounds both saturation and peeling. -/
theorem InferenceLayout.binary_spec (layout : InferenceLayout n M)
    (kernels : layout.finish.round.Kernels rule P w) (lanes : 16 * (n + 1) ≤ P)
    (worker : 2 ^ layout.finish.round.exponent ≤ P)
    {rows : Fin n → ScopedRow n} (memory : Memory M w)
    (encoded : layout.compiler.Encodes memory rows)
    (width : M ≤ 2 ^ w) (Base : Type*) {d : ℕ}
    (bound : 3 * n ≤ d ∨ ∃ h : WellFounded (quotient Base rows).Child,
      ∀ q, (quotient Base rows).height h q ≤ d) :
    (layout.program kernels).FramedSpec rule memory Set.univ
      (layout.limit kernels d (d + 1)) (fun m =>
        ∃ waves, InferenceResult layout Base rows m waves) := by
  obtain ⟨stable, wavesLe⟩ := phase_bounds (M := M) (w := w) bound
  obtain ⟨ready, setup, _, cost, label, labels, initial, data, running, clash⟩ :=
    layout.setup_spec lanes kernels memory encoded width Base
  have eq := packedInputs_label rows label (fun _ => 0)
  obtain ⟨waves, out, solved, _, solveCost, result⟩ :=
    layout.finish.solve_spec (graph Base rows) TypeSymbol.arrow (graph_binary Base rows)
      (requests rows) rule kernels worker ready.memory width _
      (packed rows label (fun _ => 0)) (arrowTagEncoding Base rows) data
      (by rw [eq]; exact labels) (by rw [eq]; exact initial) running clash
      (Nat.add_le_add_right (min_le_right _ _) 1) stable
  refine ⟨_, Program.run_seq setup solved, fun a h => (h (Set.mem_univ a)).elim,
    (Usage.thenDo_mono cost solveCost).trans ?_, waves, result⟩
  unfold InferenceLayout.limit FinishLayout.limit
  have hw := wavesLe result
  gcongr
  · exact min_le_left _ _
  · exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _,
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _, le_rfl⟩

/-- The vertex count bounds the number of strict rounds for any input.
A bound on principal depth suffices for both phases on a well-typed input.
The shared output determines acceptance and the first stopping wave. -/
theorem InferenceLayout.program_spec (layout : InferenceLayout n M)
    (kernels : layout.finish.round.Kernels rule P w) (lanes : 16 * (n + 1) ≤ P)
    (worker : 2 ^ layout.finish.round.exponent ≤ P)
    {Var : Type*} {row : Fin n} {t : Term Var} {rows : Fin n → ScopedRow n}
    (source : ResolvedLayout rows [] row t) (covers : source.preorder.Perm (List.finRange n))
    (memory : Memory M w) (encoded : layout.compiler.Encodes memory rows)
    (width : M ≤ 2 ^ w) (Base : Type*)
    {d : ℕ} (bound : 3 * n ≤ d ∨ principalDepth t ≤ d) :
    (layout.program kernels).FramedSpec rule memory Set.univ
      (layout.limit kernels d (d + 1)) (fun m =>
        (layout.Accepts m ↔ principalDepth t < ⊤) ∧
        ∃ waves, InferenceResult layout Base rows m waves) := by
  refine (layout.binary_spec kernels lanes worker memory encoded width Base
    (d := d) (bound.imp_right ?_)).map ?_
  · intro depth
    have h := (wellFounded_iff_principalDepth_lt_top (Base := Base) source covers).mpr
      (depth.trans_lt (ENat.natCast_lt_top d))
    let : Fintype (Classes Base rows) := Fintype.ofFinite _
    rw [← source.indexedGraph_height_sup_eq covers h, ENat.natCast_le_natCast] at depth
    exact ⟨h, fun q =>
      (Finset.le_sup (f := (quotient Base rows).height h) (Finset.mem_univ q)).trans depth⟩
  · rintro m ⟨waves, result⟩
    refine ⟨?_, waves, result⟩
    rw [InferenceLayout.Accepts, result.accepts,
      ← wellFounded_iff_principalDepth_lt_top (Base := Base) source covers]
    exact ⟨wellFounded_child, fun h => ⟨h.transGen.irrefl.irrefl⟩⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
