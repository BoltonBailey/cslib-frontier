/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Restricting parameters and deleting constraints

The simplifications of a fair semi-circuit, each preserving well-formedness:

* `SemiCircuit.restrict`: restricting a parameter to a constant or to a literal of another
  parameter, the restrictions (UF) and (PF) of [Mishra and Santhanam][MishraSanthanam2026];
* `SemiCircuit.deleteGate`: deleting a gate that computes a literal of one of its inputs, or a
  constant, or that is unused, rerouting its uses, the deletions (D1) and (D2);
* `SemiCircuit.deleteEqn`: deleting an equation `v = ℓ` together with its auxiliary variable `v`,
  rerouting `v` to `ℓ`, the deletion (D3);
* `SemiCircuit.dropEqn`: deleting an equation together with an auxiliary variable occurring
  nowhere else, the second half of (D4), and `SemiCircuit.dropTrivialEqn`: deleting an equation
  without terms.

A consistent assignment of a restriction is consistent for the original semi-circuit once the
restricted parameter takes the value of its literal (`SemiCircuit.consistent_restrict`), and
consistent assignments of the deletions lift to the original semi-circuit
(`SemiCircuit.DeleteGateOK.liftsTo`, `SemiCircuit.DeleteEqnOK.liftsTo`,
`SemiCircuit.DropEqnOK.liftsTo`, `SemiCircuit.liftsTo_dropTrivialEqn`).

## Main definitions

* `Cslib.Circuits.Boolean.SemiCircuit.restrict`, `Cslib.Circuits.Boolean.SemiCircuit.deleteGate`,
  `Cslib.Circuits.Boolean.SemiCircuit.DeleteGateOK`,
  `Cslib.Circuits.Boolean.SemiCircuit.deleteEqn`,
  `Cslib.Circuits.Boolean.SemiCircuit.DeleteEqnOK`,
  `Cslib.Circuits.Boolean.SemiCircuit.dropEqn`,
  `Cslib.Circuits.Boolean.SemiCircuit.DropEqnOK`,
  `Cslib.Circuits.Boolean.SemiCircuit.dropTrivialEqn`: the simplifications and their preconditions.

## Main results

* `Cslib.Circuits.Boolean.SemiCircuit.WellFormed.restrict`, `WellFormed.deleteGate_of_reads`,
  `WellFormed.deleteGate`, `WellFormed.deleteEqn`, `WellFormed.dropEqn`,
  `WellFormed.dropTrivialEqn`: the simplifications preserve well-formedness.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 3.5n − o(n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2026]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.SemiCircuit

open Finset

variable {C : SemiCircuit}

/-! ### Restricting a parameter -/

/-- Restrict the parameter `x` to the literal `ℓ`: reroute `x` to `ℓ` and remove it from the
parameters. -/
def restrict (C : SemiCircuit) (x : ℕ) (ℓ : Lit) : SemiCircuit :=
  { C.subst x ℓ with params := C.params.erase x }

/-- Any live node of `C` distinct from `x` remains live in `C.restrict x ℓ`. -/
theorem mem_live_restrict {x : ℕ} {ℓ : Lit} {i : ℕ} (hi : i ∈ C.live) (hix : i ≠ x) :
    i ∈ (C.restrict x ℓ).live := by
  simp only [live, restrict, subst, Finset.mem_union, Finset.mem_erase] at hi ⊢; tauto

/-- Restricting a parameter to a literal reading at most another parameter preserves
well-formedness. -/
theorem WellFormed.restrict (hC : C.WellFormed) {x : ℕ} {ℓ : Lit} (hx : x ∈ C.params)
    (hℓ : ∀ y, ℓ.Reads y → y ∈ C.params ∧ y ≠ x) : (C.restrict x ℓ).WellFormed := by
  have hℓx : ℓ.arg ≠ .node x := fun he => (hℓ x he).2 rfl
  have hℓeval : ∀ val val' : ℕ → Bool, (∀ j ∈ C.params.erase x, val j = val' j) →
      ℓ.eval val = ℓ.eval val' := fun val val' hv =>
    Lit.eval_congr fun y hy => hv y (Finset.mem_erase.2 ⟨(hℓ y hy).2, (hℓ y hy).1⟩)
  have hlive : ∀ i, ℓ.Reads i → i ∈ C.live := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hℓ i hi).1)
  refine
    { disjoint_params_aux := Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        hC.disjoint_params_aux
      disjoint_params_gates := Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        hC.disjoint_params_gates
      disjoint_aux_gates := hC.disjoint_aux_gates
      reads_lt := fun J hJ i hi hr => ?_
      reads_live := fun J hJ i hr => ?_
      terms_subset := fun e he z hz => ?_
      card_terms_le := fun e he => Equation.card_subst_le.trans (hC.card_terms_le e he)
      out_live := fun i hi => ?_
      solvable := fun u => ?_
      unique := fun val val' hagree heq heq' v hv => ?_ }
  · rcases Gate.reads_of_reads_subst hr with hr | ⟨-, hr⟩
    · exact hC.reads_lt J hJ i hi hr
    · exact absurd hi (hC.notMem_gates_of_mem_params (hℓ i hr).1)
  · exact mem_live_restrict ((Gate.reads_of_reads_subst hr).elim (hC.reads_live J hJ i)
      fun h => hlive i h.2) fun he => Gate.not_reads_subst hℓx (he ▸ hr)
  · have hzx : z ≠ x := fun he => Equation.notMem_subst hℓx (he ▸ hz)
    rcases Equation.mem_of_mem_subst hz with hz | ⟨-, hz⟩
    · exact (Finset.mem_union.1 (hC.terms_subset e he hz)).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzx, h⟩))
        (Finset.mem_union_right _)
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzx, (hℓ z hz).1⟩)
  · exact mem_live_restrict ((Lit.reads_of_reads_subst hi).elim (hC.out_live i)
      fun h => hlive i h.2) fun he => Lit.not_reads_subst hℓx (he ▸ hi)
  · obtain ⟨val, hu, heq⟩ := hC.solvable (Function.update u x (ℓ.eval u))
    have hvx : val x = ℓ.eval val := by grind
    refine ⟨val, fun j hj => ?_, fun e he => (Equation.holds_subst hvx).2 (heq e he)⟩
    rw [hu j (Finset.mem_of_mem_erase hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · have hold : ∀ w : ℕ → Bool, (C.restrict x ℓ).EqnsHold w →
        C.EqnsHold (Function.update w x (ℓ.eval w)) := fun w hw e he =>
      (Equation.holds_subst_update hℓx w).1 (hw e he)
    have := hC.unique _ _ (fun j hj => by
        rcases eq_or_ne j x with rfl | hjx
        · simpa only [Function.update_self] using hℓeval _ _ hagree
        · simpa only [Function.update_of_ne hjx] using hagree j (Finset.mem_erase.2 ⟨hjx, hj⟩))
      (hold val heq) (hold val' heq') v hv
    have hvx : v ≠ x := fun he => hC.notMem_aux_of_mem_params hx (he ▸ hv)
    rwa [Function.update_of_ne hvx, Function.update_of_ne hvx] at this

/-- A consistent assignment of a restriction, with the restricted parameter given the value of
its literal, is consistent for the original semi-circuit. -/
theorem consistent_restrict (hC : C.WellFormed) {x : ℕ} {ℓ : Lit} (hx : x ∈ C.params)
    (hℓ : ℓ.arg ≠ .node x) {val : ℕ → Bool} (h : (C.restrict x ℓ).Consistent val) :
    C.Consistent (Function.update val x (ℓ.eval val)) :=
  consistent_of_subst (hC.notMem_gates_of_mem_params hx) hℓ h

/-- Evaluating the output of `C.restrict x ℓ` under `val` equals evaluating the output of `C`
after updating `x` to `ℓ.eval val`. -/
theorem out_restrict {x : ℕ} {ℓ : Lit} (hℓ : ℓ.arg ≠ .node x) (val : ℕ → Bool) :
    (C.restrict x ℓ).out.eval val = C.out.eval (Function.update val x (ℓ.eval val)) :=
  Lit.eval_subst_update hℓ val

/-! ### Deleting a gate -/

/-- Delete the gate `J`, rerouting its uses to the literal `ℓ`. -/
def deleteGate (C : SemiCircuit) (J : ℕ) (ℓ : Lit) : SemiCircuit :=
  { C.subst J ℓ with gates := C.gates.erase J }

/-- The hypotheses of a gate deletion: `J` is a gate, `ℓ` reads at most an input of `J`, and
either `J` computes `ℓ` on the solutions of the affine system or nothing reads `J`. -/
structure DeleteGateOK (C : SemiCircuit) (J : ℕ) (ℓ : Lit) : Prop where
  mem : J ∈ C.gates
  reads : ∀ t, ℓ.Reads t → (C.gate J).Reads t
  value : (∀ val, C.EqnsHold val → (C.gate J).eval val = ℓ.eval val) ∨
    ((∀ K ∈ C.gates, ¬ (C.gate K).Reads J) ∧ ¬ C.out.Reads J)

private theorem DeleteGateOK.not_reads (hC : C.WellFormed) {J : ℕ} {ℓ : Lit}
    (h : C.DeleteGateOK J ℓ) :
    ℓ.arg ≠ .node J := fun he => hC.not_reads_self h.mem (h.reads J he)

private theorem eqnsHold_deleteGate (hC : C.WellFormed) {J : ℕ} {ℓ : Lit} (hJ : J ∈ C.gates)
    (val : ℕ → Bool) : (C.deleteGate J ℓ).EqnsHold val ↔ C.EqnsHold val :=
  forall₂_congr fun e he => by
    change ((C.eqn e).subst J ℓ).Holds val ↔ _
    rw [Equation.subst_of_notMem (hC.notMem_terms_of_mem_gates hJ he)]

/-- Any live node of `C` distinct from `J` remains live in `C.deleteGate J ℓ`. -/
theorem mem_live_deleteGate {J : ℕ} {ℓ : Lit} {i : ℕ} (hi : i ∈ C.live) (hiJ : i ≠ J) :
    i ∈ (C.deleteGate J ℓ).live := by
  simp only [live, deleteGate, subst, Finset.mem_union, Finset.mem_erase] at hi ⊢; tauto

/-- Deleting a gate whose replacement literal reads only inputs of `J` preserves well-formedness. -/
theorem WellFormed.deleteGate_of_reads (hC : C.WellFormed) {J : ℕ} {ℓ : Lit}
    (hJ : J ∈ C.gates) (hreads : ∀ t, ℓ.Reads t → (C.gate J).Reads t) :
    (C.deleteGate J ℓ).WellFormed := by
  have hℓJ : ℓ.arg ≠ .node J := fun he => hC.not_reads_self hJ (hreads J he)
  have heqn : ∀ e ∈ C.eqns, (C.eqn e).subst J ℓ = C.eqn e := fun e he =>
    Equation.subst_of_notMem (hC.notMem_terms_of_mem_gates hJ he)
  have hreads_live : ∀ t, ℓ.Reads t → t ∈ C.live := fun t ht =>
    hC.reads_live J hJ t (hreads t ht)
  refine
    { disjoint_params_aux := hC.disjoint_params_aux
      disjoint_params_gates := Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        hC.disjoint_params_gates
      disjoint_aux_gates := Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        hC.disjoint_aux_gates
      reads_lt := fun K hK i hi hr => ?_
      reads_live := fun K hK i hr => ?_
      terms_subset := fun e he => by
        simpa only [deleteGate, subst, heqn e he] using hC.terms_subset e he
      card_terms_le := fun e he => Equation.card_subst_le.trans (hC.card_terms_le e he)
      out_live := fun i hi => ?_
      solvable := fun u => (hC.solvable u).imp fun val h =>
        ⟨h.1, (eqnsHold_deleteGate hC hJ val).2 h.2⟩
      unique := fun val val' hagree heq heq' =>
        hC.unique val val' hagree ((eqnsHold_deleteGate hC hJ val).1 heq)
          ((eqnsHold_deleteGate hC hJ val').1 heq') }
  · have hK' := Finset.mem_of_mem_erase hK
    have hi' := Finset.mem_of_mem_erase hi
    rcases Gate.reads_of_reads_subst hr with hr | ⟨hrJ, hr⟩
    · exact hC.reads_lt K hK' i hi' hr
    · exact (hC.reads_lt J hJ i hi' (hreads i hr)).trans (hC.reads_lt K hK' J hJ hrJ)
  · exact mem_live_deleteGate ((Gate.reads_of_reads_subst hr).elim
      (hC.reads_live K (Finset.mem_of_mem_erase hK) i) fun h => hreads_live i h.2)
      fun he => Gate.not_reads_subst hℓJ (he ▸ hr)
  · exact mem_live_deleteGate ((Lit.reads_of_reads_subst hi).elim (hC.out_live i)
      fun h => hreads_live i h.2) fun he => Lit.not_reads_subst hℓJ (he ▸ hi)

/-- Deleting a gate preserves well-formedness. -/
theorem WellFormed.deleteGate (hC : C.WellFormed) {J : ℕ} {ℓ : Lit} (h : C.DeleteGateOK J ℓ) :
    (C.deleteGate J ℓ).WellFormed :=
  hC.deleteGate_of_reads h.mem h.reads

/-- A consistent assignment of a gate deletion lifts, by giving the deleted gate its value. -/
theorem DeleteGateOK.liftsTo (hC : C.WellFormed) {J : ℕ} {ℓ : Lit} (h : C.DeleteGateOK J ℓ) :
    (C.deleteGate J ℓ).LiftsTo C := by
  intro val hval
  have hℓJ := h.not_reads hC
  set w := Function.update val J ((C.gate J).eval val)
  have hw : ∀ i, i ≠ J → w i = val i := fun i hi => Function.update_of_ne hi _ _
  have hwJval : w J = (C.gate J).eval val := Function.update_self _ _ _
  have hℓw : ℓ.eval w = ℓ.eval val := Lit.eval_congr fun i hi => hw i fun he => hℓJ (he ▸ hi)
  have hJw : (∀ val', C.EqnsHold val' → (C.gate J).eval val' = ℓ.eval val') → w J = ℓ.eval w :=
    fun hv => by rw [hwJval, hv val ((eqnsHold_deleteGate hC h.mem val).1 hval.1), hℓw]
  refine ⟨w, ⟨fun e he => ?_, fun K hK => ?_⟩, fun j hj =>
    hw j fun he => hC.notMem_gates_of_mem_params hj (he ▸ h.mem), ?_⟩
  · refine (Equation.holds_congr fun i hi => hw i fun he' => ?_).2
      ((eqnsHold_deleteGate hC h.mem val).1 hval.1 e he)
    exact hC.notMem_terms_of_mem_gates h.mem he (he' ▸ hi)
  · rcases eq_or_ne K J with rfl | hKJ
    · exact hwJval.trans <| Gate.eval_congr fun i hi =>
        (hw i fun he => hC.not_reads_self h.mem (he ▸ hi)).symm
    · rw [hw K hKJ, hval.2 K (Finset.mem_erase.2 ⟨hKJ, hK⟩)]
      change ((C.gate K).subst J ℓ).eval val = _
      rcases h.value with hv | ⟨hun, -⟩
      · rw [← Gate.eval_subst (hJw hv)]
        exact Gate.eval_congr fun i hi =>
          (hw i fun he => Gate.not_reads_subst hℓJ (he ▸ hi)).symm
      · rw [Gate.eval_subst_of_not_reads (hun K hK)]
        exact Gate.eval_congr fun i hi => (hw i fun he => hun K hK (he ▸ hi)).symm
  · change (C.out.subst J ℓ).eval val = _
    rcases h.value with hv | ⟨-, hun⟩
    · rw [← Lit.eval_subst (hJw hv)]
      exact Lit.eval_congr fun i hi => (hw i fun he => Lit.not_reads_subst hℓJ (he ▸ hi)).symm
    · rw [Lit.subst_of_not_reads hun]
      exact Lit.eval_congr fun i hi => (hw i fun he => hun (he ▸ hi)).symm

/-! ### Deleting an equation -/

/-- Delete the equation `e`, which reads `v = ℓ`, and the auxiliary variable `v`, rerouting `v`
to `ℓ`. -/
def deleteEqn (C : SemiCircuit) (e v : ℕ) (ℓ : Lit) : SemiCircuit :=
  { C.subst v ℓ with aux := C.aux.erase v, eqns := C.eqns.erase e }

/-- The hypotheses of deleting an equation: `e` is an equation stating `v = ℓ` for an auxiliary
variable `v` and a literal `ℓ` reading at most another term of `e`. -/
structure DeleteEqnOK (C : SemiCircuit) (e v : ℕ) (ℓ : Lit) : Prop where
  mem : e ∈ C.eqns
  aux : v ∈ C.aux
  holds : ∀ val, (C.eqn e).Holds val ↔ val v = ℓ.eval val
  reads : ∀ t, ℓ.Reads t → t ∈ (C.eqn e).terms ∧ t ≠ v

/-- Any live node of `C` distinct from `v` remains live in `C.deleteEqn e v ℓ`. -/
theorem mem_live_deleteEqn {e v : ℕ} {ℓ : Lit} {i : ℕ} (hi : i ∈ C.live) (hiv : i ≠ v) :
    i ∈ (C.deleteEqn e v ℓ).live := by
  simp only [live, deleteEqn, subst, Finset.mem_union, Finset.mem_erase] at hi ⊢; tauto

/-- A solution of the affine system after deleting `v = ℓ` extends to a solution of the original
system by giving `v` the value of `ℓ`. -/
private theorem DeleteEqnOK.eqnsHold {e v : ℕ} {ℓ : Lit} (h : C.DeleteEqnOK e v ℓ) {val : ℕ → Bool}
    (hval : (C.deleteEqn e v ℓ).EqnsHold val) :
    C.EqnsHold (Function.update val v (ℓ.eval val)) := by
  have hℓv : ℓ.arg ≠ .node v := fun he => (h.reads v he).2 rfl
  intro e' he'
  by_cases hee : e' = e
  · subst hee
    exact (h.holds _).2 ((Function.update_self ..).trans (Lit.eval_congr fun i hi =>
      (Function.update_of_ne (fun he : i = v => hℓv (he ▸ hi)) _ _).symm))
  · exact (Equation.holds_subst_update hℓv val).1 (hval e' (Finset.mem_erase.2 ⟨hee, he'⟩))

/-- Deleting an equation `v = ℓ` with its auxiliary variable preserves well-formedness. -/
theorem WellFormed.deleteEqn (hC : C.WellFormed) {e v : ℕ} {ℓ : Lit} (h : C.DeleteEqnOK e v ℓ) :
    (C.deleteEqn e v ℓ).WellFormed := by
  have hℓv : ℓ.arg ≠ .node v := fun he => (h.reads v he).2 rfl
  have hℓpa : ∀ t, ℓ.Reads t → t ∈ C.params ∪ C.aux := fun t ht =>
    hC.terms_subset e h.mem (h.reads t ht).1
  have hvp : v ∉ C.params := hC.notMem_params_of_mem_aux h.aux
  refine
    { disjoint_params_aux := Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        hC.disjoint_params_aux
      disjoint_params_gates := hC.disjoint_params_gates
      disjoint_aux_gates := Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        hC.disjoint_aux_gates
      reads_lt := fun K hK i hi hr => ?_
      reads_live := fun K hK i hr => ?_
      terms_subset := fun e' he' z hz => ?_
      card_terms_le := fun e' he' => Equation.card_subst_le.trans
        (hC.card_terms_le e' (Finset.mem_of_mem_erase he'))
      out_live := fun i hi => ?_
      solvable := fun u => ?_
      unique := fun val val' hagree heq heq' a ha => ?_ }
  · rcases Gate.reads_of_reads_subst hr with hr | ⟨-, hr⟩
    · exact hC.reads_lt K hK i hi hr
    · exact ((Finset.mem_union.1 (hℓpa i hr)).elim (hC.notMem_gates_of_mem_params · hi)
        (hC.notMem_gates_of_mem_aux · hi)).elim
  · exact mem_live_deleteEqn ((Gate.reads_of_reads_subst hr).elim (hC.reads_live K hK i)
      fun h => Finset.mem_union_left _ (hℓpa i h.2)) fun he => Gate.not_reads_subst hℓv (he ▸ hr)
  · have hzv : z ≠ v := fun he => Equation.notMem_subst hℓv (he ▸ hz)
    have hmem : z ∈ C.params ∪ C.aux := (Equation.mem_of_mem_subst hz).elim
      (fun h => hC.terms_subset e' (Finset.mem_of_mem_erase he') h) fun h => hℓpa z h.2
    exact (Finset.mem_union.1 hmem).elim (Finset.mem_union_left _)
      fun h => Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hzv, h⟩)
  · exact mem_live_deleteEqn ((Lit.reads_of_reads_subst hi).elim (hC.out_live i)
      fun h => Finset.mem_union_left _ (hℓpa i h.2)) fun he => Lit.not_reads_subst hℓv (he ▸ hi)
  · obtain ⟨val, hu, heq⟩ := hC.solvable u
    have hv : val v = ℓ.eval val := (h.holds val).1 (heq e h.mem)
    exact ⟨val, hu, fun e' he' =>
      (Equation.holds_subst hv).2 (heq e' (Finset.mem_of_mem_erase he'))⟩
  · simpa only [Function.update_of_ne (Finset.ne_of_mem_erase ha)] using
      hC.unique _ _ (fun j hj => by
        simpa only [Function.update_of_ne fun he : j = v => hvp (he ▸ hj)] using hagree j hj)
        (h.eqnsHold heq) (h.eqnsHold heq') a (Finset.mem_of_mem_erase ha)

/-- A consistent assignment after deleting `v = ℓ` lifts, by giving `v` the value of `ℓ`. -/
theorem DeleteEqnOK.liftsTo (hC : C.WellFormed) {e v : ℕ} {ℓ : Lit} (h : C.DeleteEqnOK e v ℓ) :
    (C.deleteEqn e v ℓ).LiftsTo C := by
  intro val hval
  have hℓv : ℓ.arg ≠ .node v := fun he => (h.reads v he).2 rfl
  refine ⟨Function.update val v (ℓ.eval val), ⟨h.eqnsHold hval.1, fun K hK => ?_⟩,
    fun j hj => Function.update_of_ne
      (fun he : j = v => hC.notMem_params_of_mem_aux h.aux (he ▸ hj)) _ _,
    Lit.eval_subst_update hℓv val⟩
  rw [Function.update_of_ne (fun he : K = v => hC.notMem_gates_of_mem_aux h.aux (he ▸ hK)),
    hval.2 K hK]
  exact Gate.eval_subst_update hℓv val

/-! ### Dropping an equation -/

/-- Delete the equation `e` together with an auxiliary variable `v` occurring nowhere else. -/
def dropEqn (C : SemiCircuit) (e v : ℕ) : SemiCircuit :=
  { C with aux := C.aux.erase v, eqns := C.eqns.erase e }

/-- The hypotheses of dropping an equation: the auxiliary variable `v` occurs in the equation
`e` and nowhere else. -/
structure DropEqnOK (C : SemiCircuit) (e v : ℕ) : Prop where
  mem : e ∈ C.eqns
  aux : v ∈ C.aux
  mem_terms : v ∈ (C.eqn e).terms
  only : ∀ e' ∈ C.eqns, e' ≠ e → v ∉ (C.eqn e').terms
  gates : ∀ K ∈ C.gates, ¬ (C.gate K).Reads v
  out : ¬ C.out.Reads v

/-- The value of the dropped auxiliary variable solving its equation. -/
private def dropEqnValue (C : SemiCircuit) (e v : ℕ) (val : ℕ → Bool) : ℕ → Bool :=
  Function.update val v ((C.eqn e).rhs + ∑ i ∈ (C.eqn e).terms.erase v, val i)

private theorem DropEqnOK.eqnsHold {e v : ℕ} (h : C.DropEqnOK e v) {val : ℕ → Bool}
    (hval : (C.dropEqn e v).EqnsHold val) : C.EqnsHold (C.dropEqnValue e v val) := by
  have hext : ∀ i, i ≠ v → C.dropEqnValue e v val i = val i := fun i hi =>
    Function.update_of_ne hi _ _
  intro e' he'
  by_cases hee : e' = e
  · subst hee
    unfold Equation.Holds dropEqnValue
    rw [Finset.sum_update_of_mem h.mem_terms, Finset.sdiff_singleton_eq_erase,
      add_assoc, BooleanRing.add_self, add_zero]
  · exact (Equation.holds_congr fun i hi => hext i fun he => h.only e' he' hee (he ▸ hi)).2
      (hval e' (Finset.mem_erase.2 ⟨hee, he'⟩))

/-- Dropping an equation with an auxiliary variable occurring only there preserves
well-formedness. -/
theorem WellFormed.dropEqn (hC : C.WellFormed) {e v : ℕ} (h : C.DropEqnOK e v) :
    (C.dropEqn e v).WellFormed := by
  have hvp : v ∉ C.params := hC.notMem_params_of_mem_aux h.aux
  have hlive : ∀ i, i ∈ C.live → i ≠ v → i ∈ (C.dropEqn e v).live :=
    fun _ hi hiv => mem_live_deleteEqn (e := e) (ℓ := .const false) hi hiv
  refine
    { disjoint_params_aux := Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
        hC.disjoint_params_aux
      disjoint_params_gates := hC.disjoint_params_gates
      disjoint_aux_gates := Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        hC.disjoint_aux_gates
      reads_lt := hC.reads_lt
      reads_live := fun K hK i hr =>
        hlive i (hC.reads_live K hK i hr) fun he => h.gates K hK (he ▸ hr)
      terms_subset := fun e' he' z hz => ?_
      card_terms_le := fun e' he' => hC.card_terms_le e' (Finset.mem_of_mem_erase he')
      out_live := fun i hi => hlive i (hC.out_live i hi) fun he => h.out (he ▸ hi)
      solvable := fun u => (hC.solvable u).imp fun _ h =>
        ⟨h.1, fun e' he' => h.2 e' (Finset.mem_of_mem_erase he')⟩
      unique := fun val val' hagree heq heq' a ha => ?_ }
  · have := hC.terms_subset e' (Finset.mem_of_mem_erase he') hz
    have hzv : z ≠ v := fun he =>
      h.only e' (Finset.mem_of_mem_erase he') (Finset.ne_of_mem_erase he') (he ▸ hz)
    change z ∈ C.params ∪ C.aux.erase v
    simp only [Finset.mem_union, Finset.mem_erase] at this ⊢; tauto
  · have hext (w : ℕ → Bool) {i : ℕ} (hi : i ≠ v) : C.dropEqnValue e v w i = w i :=
      Function.update_of_ne hi _ _
    simpa only [hext _ (Finset.ne_of_mem_erase ha)] using hC.unique _ _
      (fun j hj => by simpa only [hext _ fun he => hvp (he ▸ hj)] using hagree j hj)
      (h.eqnsHold heq) (h.eqnsHold heq') a (Finset.mem_of_mem_erase ha)

/-- A consistent assignment after dropping an equation lifts, by solving the equation for the
dropped auxiliary variable. -/
theorem DropEqnOK.liftsTo (hC : C.WellFormed) {e v : ℕ} (h : C.DropEqnOK e v) :
    (C.dropEqn e v).LiftsTo C := by
  intro val hval
  have hext : ∀ i, i ≠ v → C.dropEqnValue e v val i = val i := fun i hi =>
    Function.update_of_ne hi _ _
  refine ⟨C.dropEqnValue e v val, ⟨h.eqnsHold hval.1, fun K hK => ?_⟩,
    fun j hj => hext j fun he => hC.notMem_params_of_mem_aux h.aux (he ▸ hj),
    Lit.eval_congr fun i hi => (hext i fun he => h.out (he ▸ hi)).symm⟩
  rw [hext K fun he => hC.notMem_gates_of_mem_aux h.aux (he ▸ hK), hval.2 K hK]
  exact Gate.eval_congr fun i hi => (hext i fun he => h.gates K hK (he ▸ hi)).symm

/-- Delete an equation without terms. -/
def dropTrivialEqn (C : SemiCircuit) (e : ℕ) : SemiCircuit :=
  { C with eqns := C.eqns.erase e }

/-- An equation without terms of a well-formed semi-circuit always holds, so dropping it keeps
the solutions of the affine system. -/
private theorem eqnsHold_dropTrivialEqn (hC : C.WellFormed) {e : ℕ} (he : e ∈ C.eqns)
    (hterms : (C.eqn e).terms = ∅) (val : ℕ → Bool) :
    (C.dropTrivialEqn e).EqnsHold val ↔ C.EqnsHold val := by
  obtain ⟨val₀, -, heq⟩ := hC.solvable 0
  have htriv : (C.eqn e).Holds val := by
    simpa only [Equation.Holds, hterms, Finset.sum_empty] using heq e he
  refine ⟨fun h e' he' =>
      if hee : e' = e then hee ▸ htriv else h e' (Finset.mem_erase.2 ⟨hee, he'⟩),
    fun h e' he' => h e' (Finset.mem_of_mem_erase he')⟩

/-- Dropping an equation with no terms preserves well-formedness. -/
theorem WellFormed.dropTrivialEqn (hC : C.WellFormed) {e : ℕ} (he : e ∈ C.eqns)
    (hterms : (C.eqn e).terms = ∅) : (C.dropTrivialEqn e).WellFormed where
  disjoint_params_aux := hC.disjoint_params_aux
  disjoint_params_gates := hC.disjoint_params_gates
  disjoint_aux_gates := hC.disjoint_aux_gates
  reads_lt := hC.reads_lt
  reads_live := hC.reads_live
  terms_subset := fun e' he' => hC.terms_subset e' (Finset.mem_of_mem_erase he')
  card_terms_le := fun e' he' => hC.card_terms_le e' (Finset.mem_of_mem_erase he')
  out_live := hC.out_live
  solvable := fun u => by
    obtain ⟨val, hu, heq⟩ := hC.solvable u
    exact ⟨val, hu, (eqnsHold_dropTrivialEqn hC he hterms val).2 heq⟩
  unique := fun val val' hagree heq heq' =>
    hC.unique val val' hagree ((eqnsHold_dropTrivialEqn hC he hterms val).1 heq)
      ((eqnsHold_dropTrivialEqn hC he hterms val').1 heq')

/-- Every consistent assignment after dropping an equation with no terms is consistent for the
original semi-circuit. -/
theorem liftsTo_dropTrivialEqn (hC : C.WellFormed) {e : ℕ} (he : e ∈ C.eqns)
    (hterms : (C.eqn e).terms = ∅) : (C.dropTrivialEqn e).LiftsTo C := fun val hval =>
  ⟨val, ⟨(eqnsHold_dropTrivialEqn hC he hterms val).1 hval.1, hval.2⟩, fun _ _ => rfl, rfl⟩

end Cslib.Circuits.Boolean.SemiCircuit
