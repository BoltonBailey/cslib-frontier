/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Step
public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n
public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Refuter
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterAffineRep
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSearch

/-!
# Correctness of the `4n - 9d` refuter

Every step chosen by `chooseStep?` is a step of gate elimination adding no gate, or a preparatory
operation removing a gate or lowering the auxiliary inputs of the minimal gate (`RefuterStep`). In
either case `refuterMeasure` decreases, so `refuterLoop` reaches a terminal state, preserving the
potential invariant `ΔW ≤ 9 Δa`. With `C.program.cost binaryB2Cost + 9 * d < 4 * n` (and hence
with `C.size + 9 * d < 4 * n`), the terminal state still has `d < a`, and `findCounterexample`
succeeds (`RefuterSearch.lean`).

## Main results

* `Cslib.Circuits.Boolean.AffineDisperser4n.applyStep_valid`: one refuter step.
* `Cslib.Circuits.Boolean.AffineDisperser4n.StepFacts`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.chooseStep?_stepFacts`: what a chosen step satisfies,
  in terms of the state.
* `Cslib.Circuits.Boolean.AffineDisperser4n.refuterLoop_valid`: the refuter loop.
* `Cslib.Circuits.Boolean.AffineDisperser4n.mem_gates_of_chooseStep?_moveAffine`: a chosen
  `moveAffine` step moves a gate of the state.
* `Cslib.Circuits.Boolean.AffineDisperser4n.refuteSearch_spec`: every point the search returns is
  a disagreement, for any circuit and function.
* `Cslib.Circuits.Boolean.AffineDisperser4n.refuteSearch_isSome_of_cost_lt`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.refuteSearch_isSome`: the search returns a point for
  any circuit with `C.program.cost binaryB2Cost + 9 * d < 4 * n` (or `C.size + 9 * d < 4 * n`) and
  any `d`-affine disperser.
* `Cslib.Circuits.Boolean.AffineDisperser4n.refute_correct_of_cost_lt`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.refute_correct`: `refute` finds a disagreeing input
  for any circuit with `C.program.cost binaryB2Cost + 9 * d < 4 * n` (or `C.size + 9 * d < 4 * n`)
  and any `d`-affine disperser.

The `poly(n, 2^d)` running time of the refuter is not formalized.
-/

public section

namespace Cslib.Circuits.Boolean.AffineDisperser4n

open Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Circuits.Boolean.AffineDisperserCore.State
open Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Complexity.XORSAT.Dense Cslib.Circuits Cslib.BitString
open Finset AffineDisperserCore State

variable {n : ℕ} {f : BooleanFunction n}


/-! ### Searches -/

private theorem find?_sort_eq_some {s : Finset ℕ} {p : ℕ → Bool} {x : ℕ}
    (h : (s.sort (· ≤ ·)).find? p = some x) : x ∈ s ∧ p x = true :=
  ⟨(Finset.mem_sort (· ≤ ·)).1 (List.mem_of_find?_eq_some h), List.find?_some h⟩

private theorem find?_sort_eq_none {s : Finset ℕ} {p : ℕ → Bool}
    (h : (s.sort (· ≤ ·)).find? p = none) : ∀ x ∈ s, p x = false :=
  fun _ hx => Bool.eq_false_iff.2 (List.find?_eq_none.1 h _ ((Finset.mem_sort (· ≤ ·)).2 hx))

/-- `isDegenerate` decides `Gate.Degenerate`. -/
theorem isDegenerate_iff (g : Gate) : isDegenerate g = true ↔ g.Degenerate := by
  rcases g with ⟨_, _ | _, _ | _⟩ <;> simp [isDegenerate, Gate.Degenerate]

/-! ### Pairs and children -/

private theorem exists_findPair {S : State n} (hS : S.Valid f) {p : ℕ} (hp : S.Paired p) :
    ∃ pr, findPair S p = some pr ∧ pr ∈ S.pairs ∧ pr.Contains p :=
  hp.elim fun _ h => (Option.isSome_iff_exists.1 (findPair_isSome hS h.1 h.2)).elim fun pr hpr =>
    ⟨pr, hpr, findPair_spec hpr⟩

/-- In a valid state, a parameter for which `findPair` finds nothing is unpaired. -/
theorem findPair_eq_none {S : State n} (hS : S.Valid f) {p : ℕ} (h : findPair S p = none) :
    ¬ S.Paired p := fun hp =>
  (exists_findPair hS hp).elim fun _ hpr => Option.some_ne_none _ (hpr.1.symm.trans h)

/-- The children listed by `getChildren`. -/
theorem mem_getChildren {S : State n} {p : ℕ} {N : ℕ ⊕ ℕ} :
    N ∈ getChildren S p ↔ N ∈ S.children p := by
  rcases N with J | e <;>
    simp [getChildren, SemiCircuit.inl_mem_children, SemiCircuit.inr_mem_children]

/-- The first listed child is a child. -/
theorem mem_children_of_getChildren_eq_cons {S : State n} {p : ℕ} {N : ℕ ⊕ ℕ} {l : List (ℕ ⊕ ℕ)}
    (h : getChildren S p = N :: l) : N ∈ S.children p :=
  mem_getChildren.1 (h ▸ List.mem_cons_self)

/-- `getChildren` lists each child once. -/
theorem nodup_getChildren (S : State n) (p : ℕ) : (getChildren S p).Nodup :=
  List.nodup_append.2
    ⟨(Finset.sort_nodup _ _).filterMap fun _ _ _ _ _ => by grind,
     (Finset.sort_nodup _ _).filterMap fun _ _ _ _ _ => by grind, fun _ _ _ _ => by grind⟩

/-- The number of listed children is the degree. -/
theorem length_getChildren (S : State n) (p : ℕ) : (getChildren S p).length = S.deg p :=
  (List.toFinset_card_of_nodup (nodup_getChildren S p)).symm.trans <|
    congrArg Finset.card (Finset.ext fun _ => List.mem_toFinset.trans mem_getChildren)

/-- A parameter of degree at least `1` has a listed child. -/
theorem exists_getChildren_cons {S : State n} {p : ℕ} (h : 1 ≤ S.deg p) :
    ∃ N l, getChildren S p = N :: l :=
  List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (length_getChildren S p ▸ h))

/-- A parameter of degree at least `2` has two listed children. -/
theorem exists_getChildren_cons_cons {S : State n} {p : ℕ} (h : 2 ≤ S.deg p) :
    ∃ N₁ N₂ l, getChildren S p = N₁ :: N₂ :: l := by
  match h' : getChildren S p, length_getChildren S p ▸ h with
  | N₁ :: N₂ :: l, _ => exact ⟨N₁, N₂, l, rfl⟩


/-! ### The step chosen -/

/-- None of the deletions `(D1)`–`(D4)` and no move applies. -/
def NoDeletion (S : State n) : Prop :=
  findD1 S = none ∧ findD2 S = none ∧ findD3 S = none ∧ findD4 S = none ∧ findMovable S = none

/-- What `chooseStep? S = some c` records about the searches. -/
def ChoiceSpec (S : State n) (u : ℕ) : StepChoice → Prop
  | .deleteConstantGate J => findD1 S = some J
  | .deleteDeadGate J => findD1 S = none ∧ findD2 S = some J
  | .deleteShortEqn e => findD1 S = none ∧ findD2 S = none ∧ findD3 S = some e
  | .deleteUnitParam x e =>
    findD1 S = none ∧ findD2 S = none ∧ findD3 S = none ∧ findD4 S = some (x, e)
  | .moveAffine J =>
    findD1 S = none ∧ findD2 S = none ∧ findD3 S = none ∧ findD4 S = none ∧
      findMovable S = some J
  | .degeneratePair p => NoDeletion S ∧ findDegeneratePair S = some p
  | .partnersShareChild p =>
    NoDeletion S ∧ findDegeneratePair S = none ∧ findPartnersShareChild S = some p
  | .pairInSystem p =>
    NoDeletion S ∧ findDegeneratePair S = none ∧ findPartnersShareChild S = none ∧
      findPairInSystem S = some p
  | .andOnPair G p =>
    NoDeletion S ∧ findDegeneratePair S = none ∧ findPartnersShareChild S = none ∧
      findPairInSystem S = none ∧ findAndOnPair S = some (G, p) ∧ u ≠ G
  | .swapAuxIn G =>
    NoDeletion S ∧ findDegeneratePair S = none ∧ findPartnersShareChild S = none ∧
      findPairInSystem S = none ∧ findAndOnPair S = none ∧
      ∃ hne : S.gates.Nonempty, G = S.gates.min' hne ∧ 0 < S.auxIn G
  | .pairCreation G =>
    NoDeletion S ∧ findDegeneratePair S = none ∧ findPartnersShareChild S = none ∧
      findPairInSystem S = none ∧ findAndOnPair S = none ∧
      ∃ hne : S.gates.Nonempty, G = S.gates.min' hne ∧ S.auxIn G = 0 ∧ u ≠ G

/-- Inversion of `chooseStep?`. -/
theorem chooseStep?_spec {S : State n} {c : StepChoice} (h : chooseStep? S = some c) :
    ∃ u, S.out.arg = .node u ∧ u ∉ S.params ∧ ChoiceSpec S u c := by
  unfold chooseStep? at h
  rcases hout : S.out.arg with _ | u
  · simp [hout] at h
  by_cases hu : u ∈ S.params
  · simp [hout, hu] at h
  simp only [hout, hu, ite_false] at h
  refine ⟨u, rfl, hu, ?_⟩
  repeat' (first | split at h | cases h)
  all_goals simp_all [ChoiceSpec, NoDeletion, Option.eq_none_iff_forall_ne_some]

/-! ### Consequences of failed searches -/

private theorem findD1_eq_none {S : State n} (h : findD1 S = none) :
    ∀ J ∈ S.gates, ¬ (S.gate J).Degenerate :=
  fun _ hJ hd => by simpa [(isDegenerate_iff _).2 hd] using find?_sort_eq_none h _ hJ

private theorem findD4_eq_some {S : State n} {x e : ℕ} (h : findD4 S = some (x, e)) :
    x ∈ S.unpaired ∧ ¬ S.out.Reads x ∧ e ∈ S.eqns ∧ S.children x = {.inr e} := by
  obtain ⟨_, hx', hg⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hg with hout
  obtain ⟨_, he', hg'⟩ := List.exists_of_findSome?_eq_some hg
  split_ifs at hg' with hch
  simp_all [Finset.mem_sort, Lit.Reads]

private theorem findDegeneratePair_eq_none {S : State n} (hS : S.Valid f)
    (h : findDegeneratePair S = none) : ¬ S.DegeneratePair :=
  fun ⟨p, hp, hd⟩ =>
    of_decide_eq_false (find?_sort_eq_none h p (hS.mem_params_of_paired hp)) ⟨hp, hd⟩

private theorem findPartnersShareChild_eq_none {S : State n} (hS : S.Valid f)
    (h : findPartnersShareChild S = none) : ¬ S.PartnersShareChild :=
  fun ⟨pr, hpr, hsh⟩ =>
    of_decide_eq_false (find?_sort_eq_none h pr.fst (hS.pair_mem pr hpr).1) ⟨pr, hpr, rfl, hsh⟩


/-! ### Steps of the refuter -/

/-- A step of the refuter: a gate-elimination step adding no gate, or a preparatory operation
that removes a gate or keeps the gates and lowers the auxiliary inputs of the minimal gate. -/
def RefuterStep (f : BooleanFunction n) (S S' : State n) : Prop :=
  (Step f S S' ∧ S'.gates ⊆ S.gates) ∨
  (Preparation f S S' ∧ (S'.gates.card < S.gates.card ∨
    (S'.gates = S.gates ∧ ∃ hne : S.gates.Nonempty,
      auxIn S' (S.gates.min' hne) < S.auxIn (S.gates.min' hne))))

/-- A refuter step lowers `refuterMeasure`, keeps validity, does not increase `a`, and satisfies
`ΔW ≤ 9 Δa`. -/
theorem RefuterStep.spec {S S' : State n} (h : RefuterStep f S S') :
    refuterMeasure S' < refuterMeasure S ∧ S'.Valid f ∧ S'.W + 9 * S.a ≤ S.W + 9 * S'.a ∧
      S'.a ≤ S.a := by
  have hle (T : State n) : (if h : T.gates.Nonempty then T.auxIn (T.gates.min' h) else 0) ≤ 2 := by
    have ha (a : Arg) : T.auxArg a ≤ 1 := by cases a <;> grind [auxArg]
    split_ifs
    exacts [Nat.add_le_add (ha _) (ha _), Nat.zero_le 2]
  have ⟨_, _⟩ := And.intro (hle S) (hle S')
  rcases h with ⟨⟨hval, _, ha_le, _, hpot⟩, hg⟩ | ⟨hp, hcase⟩
  · have := Finset.card_le_card hg
    exact ⟨by dsimp only [refuterMeasure]; omega, hval, by simpa only [config_ca] using hpot, ha_le⟩
  · have ⟨ha, ⟨hval, _, _, _, _⟩⟩ := And.intro hp.a_eq hp
    exact ⟨hcase.elim (fun _ => by dsimp only [refuterMeasure]; omega)
      (fun ⟨hg, hne, _⟩ => by simp only [refuterMeasure, dite_eq_left hne, hg]; omega),
      hval, by omega, ha.le⟩

/-! #### Deletions and moves -/

/-- The auxiliary variable chosen by `unitDelete`. -/
private theorem unitDelete_eq {S : State n} (hS : S.Valid f) {x e : ℕ} (hx : x ∈ S.params)
    (he : e ∈ S.eqns) (hxe : x ∈ (S.eqn e).terms) :
    ∃ Q ∈ S.aux, x ∈ (findAffineRep S Q).2 ∧ unitDelete S x e =
      (S.swap x Q (findAffineRep S Q).1 (findAffineRep S Q).2).dropEqn e x := by
  obtain ⟨Q₀, hQ₀, _, _, haff₀, hxT₀⟩ := SemiCircuit.exists_affineIn_of_mem_terms hS.wf hx he hxe
  rcases hf : (S.aux.sort (· ≤ ·)).find? (fun Q => decide (x ∈ (findAffineRep S Q).2)) with _ | Q
  · simpa [(SemiCircuit.AffineIn.unique (C := S.toSemiCircuit) hS.wf
      (findAffineRep_spec hS.wf hQ₀) haff₀).2, hxT₀] using find?_sort_eq_none hf Q₀ hQ₀
  · exact ⟨Q, (find?_sort_eq_some hf).1, of_decide_eq_true (find?_sort_eq_some hf).2,
      by simp only [unitDelete, hf]⟩

/-! #### Pair cases -/

/-- When no pair is degenerate, a paired name has a first listed child. -/
theorem exists_getChildren_cons_of_paired {S : State n} (hndeg : ¬ S.DegeneratePair)
    {x : ℕ} (hx : S.Paired x) : ∃ H l, getChildren S x = H :: l ∧ H ∈ S.children x :=
  let ⟨H, l, hl⟩ := exists_getChildren_cons (S := S) (p := x) (by rw [Paired.deg_eq_one hndeg hx])
  ⟨H, l, hl, mem_children_of_getChildren_eq_cons hl⟩

private theorem exists_getChildren_of_mem_paired {S : State n} (hndeg : ¬ S.DegeneratePair)
    {p : ℕ} (hp : S.Paired p) {H : ℕ ⊕ ℕ} (hH : H ∈ S.children p) :
    ∃ l, getChildren S p = H :: l :=
  let ⟨_, l, hl, hN⟩ := exists_getChildren_cons_of_paired hndeg hp
  ⟨l, Finset.mem_singleton.1
    (AffineDisperserCore.State.children_eq_singleton (Paired.deg_eq_one hndeg hp).le hH ▸ hN) ▸ hl⟩

private theorem refuterStep_degeneratePair {S : State n} (hS : S.Valid f) {p : ℕ}
    (h : findDegeneratePair S = some p) :
    RefuterStep f S (applyStep S (.degeneratePair p)) := by
  obtain ⟨hp, hdeg⟩ := of_decide_eq_true (find?_sort_eq_some h).2
  obtain ⟨pr, hpr, hprm, hprp⟩ := exists_findPair hS hp
  simp only [applyStep, hpr]
  split_ifs with h0
  · exact Or.inl ⟨Valid.step_degeneratePair_zero hS hprm hprp h0, subset_rfl⟩
  · obtain ⟨_, _, _, hl⟩ := exists_getChildren_cons_cons (S := S) (p := p) (by omega)
    rw [hl]
    exact Or.inl ⟨Valid.step_degeneratePair_two hS hprm hprp (mem_getChildren.1 (by simp [hl]))
      (mem_getChildren.1 (by simp [hl]))
      (fun he => (List.nodup_cons.1 (hl ▸ nodup_getChildren S p)).1 (he ▸ List.mem_cons_self)),
      (deleteConstraint_gates_subset _ _).trans (deleteConstraint_gates_subset _ _)⟩

private theorem refuterStep_partnersShareChild {S : State n} (hS : S.Valid f) {p : ℕ}
    (hD3 : findD3 S = none) (hDP : findDegeneratePair S = none)
    (h : findPartnersShareChild S = some p) :
    RefuterStep f S (applyStep S (.partnersShareChild p)) := by
  have hndeg := findDegeneratePair_eq_none hS hDP
  obtain ⟨pr, hpr, rfl, H, hH⟩ := of_decide_eq_true (find?_sort_eq_some h).2
  obtain ⟨pr', hpr', hprm', hprp'⟩ := exists_findPair hS ⟨pr, hpr, Or.inl rfl⟩
  obtain rfl : pr' = pr := hS.pair_unique hprm' hpr hprp' (Or.inl rfl)
  obtain ⟨_, hl⟩ :=
    exists_getChildren_of_mem_paired hndeg ⟨pr', hpr, Or.inl rfl⟩ (Finset.mem_inter.1 hH).1
  simp only [applyStep, hpr', hl]
  refine Or.inl ⟨Valid.step_partnersShareChild_of hS
    (fun e he => by simpa using find?_sort_eq_none hD3 e he)
    hndeg hpr (Finset.mem_inter.1 hH).1 (Finset.mem_inter.1 hH).2, ?_⟩
  rcases H with G | e
  · simp only [partnersShareChildStep]
    split_ifs <;> exact Finset.erase_subset _ _
  · exact deleteConstraint_gates_subset _ _

private theorem refuterStep_pairInSystem {S : State n} (hS : S.Valid f) {u p : ℕ}
    (hout : S.out.arg = .node u) (hu : u ∉ S.params) (hDP : findDegeneratePair S = none)
    (hPSC : findPartnersShareChild S = none) (h : findPairInSystem S = some p) :
    RefuterStep f S (applyStep S (.pairInSystem p)) := by
  have hndeg := findDegeneratePair_eq_none hS hDP
  obtain ⟨hp, e, he, hpe⟩ := of_decide_eq_true (find?_sort_eq_some h).2
  obtain ⟨pr, hpr, hprm, hprp⟩ := exists_findPair hS hp
  obtain ⟨Hr, _, hl, hHr⟩ :=
    exists_getChildren_cons_of_paired hndeg ⟨pr, hprm, pr.contains_partner hprp⟩
  obtain ⟨_, hgp⟩ :=
    exists_getChildren_of_mem_paired hndeg hp ((SemiCircuit.inr_mem_children _).2 ⟨he, hpe⟩)
  obtain ⟨hS₂, hpunp, hch, h0, hne0⟩ := Valid.step_pairInSystem_of hS hndeg
    (findPartnersShareChild_eq_none hS hPSC) hprm hprp he hpe
    (fun hr => hu (Arg.node.inj (hout.symm.trans hr) ▸ hS.mem_params_of_paired hp)) hHr
  simp only [applyStep, hpr, hl, hgp]
  split_ifs with hd
  · exact Or.inl ⟨h0 hd, deleteConstraint_gates_subset _ _⟩
  · obtain ⟨he₂, hpe₂⟩ := (SemiCircuit.inr_mem_children _).1
      (((Finset.card_pos.1 (Nat.pos_of_ne_zero hd)).subset_singleton_iff.1 hch) ▸
        Finset.mem_singleton_self _)
    obtain ⟨Q, hQ, hpQ, heq⟩ := unitDelete_eq hS₂ (mem_unpaired.1 hpunp).1 he₂ hpe₂
    exact heq ▸ Or.inl ⟨hne0 hd Q _ _ hQ (findAffineRep_spec hS₂.wf hQ) hpQ,
      deleteConstraint_gates_subset _ _⟩

private theorem exists_find_reader_gate {S : State n} (hS : S.Valid f) {u G : ℕ}
    (hG : G ∈ S.gates) (hout : S.out.arg = .node u) (hD2 : findD2 S = none) (huG : u ≠ G) :
    ∃ K, findReader S G = some K ∧ K ∈ S.gates ∧ (S.gate K).Reads G := by
  obtain ⟨K₀, hK₀, hK₀r⟩ : ∃ K ∈ S.gates, (S.gate K).Reads G := by
    simpa [hout, huG] using find?_sort_eq_none hD2 G hG
  rcases hfK : findReader S G with _ | K
  · simpa [show K₀ ≠ G from fun he => hS.not_reads_self hK₀ (he ▸ hK₀r), hK₀r] using
      find?_sort_eq_none hfK K₀ hK₀
  · exact ⟨K, rfl, (findReader_spec hfK).1, (findReader_spec hfK).2.2⟩

private theorem refuterStep_andOnPair {S : State n} (hS : S.Valid f) {u G p : ℕ}
    (hout : S.out.arg = .node u) (hD2 : findD2 S = none)
    (hDP : findDegeneratePair S = none) (hPSC : findPartnersShareChild S = none)
    (h : findAndOnPair S = some (G, p)) (huG : u ≠ G) :
    RefuterStep f S (applyStep S (.andOnPair G p)) := by
  have hndeg := findDegeneratePair_eq_none hS hDP
  obtain ⟨hG, hna, hp, w, hpw, _, hwpar, hGp, hGw, hw⟩ := findAndOnPair_eq_some h
  obtain ⟨pr, hpr, hprm, hprp⟩ := exists_findPair hS hp
  obtain ⟨Hr, _, hl, hHr⟩ :=
    exists_getChildren_cons_of_paired hndeg ⟨pr, hprm, pr.contains_partner hprp⟩
  obtain ⟨K, hfK, hK_mem, hKr⟩ := exists_find_reader_gate hS hG hout hD2 huG
  simp only [applyStep, hpr, hl, hw, hfK, Option.getD_some]
  refine Or.inl ⟨Valid.step_andOnPair_of hS hndeg (findPartnersShareChild_eq_none hS hPSC) hG hprm
    hprp hwpar hpw hGp hGw (findPair_eq_none hS) (fun _ => findPair_spec)
    (fixArg_spec hna hpw (Gate.args_of_reads hpw hGp hGw)) hHr (fun _ _ _ => ⟨hK_mem, hKr⟩)
    (fun q hq _ => by
      obtain ⟨_, _, hlw', hHw'⟩ := exists_getChildren_cons_of_paired hndeg
        ⟨q, (findPair_spec hq).1, q.contains_partner (findPair_spec hq).2⟩
      simpa only [hq, hlw', List.headD_cons] using hHw'), ?_⟩
  rcases findPair S w with _ | q <;> dsimp only [andOnPairStep] <;> (try split) <;>
    (try exact (deleteConstraint_gates_subset _ _).trans (Finset.erase_subset _ _))
  exact (deleteConstraint_gates_subset _ _).trans
    ((deleteConstraint_gates_subset _ _).trans (Finset.erase_subset _ _))

/-! #### The minimal gate -/

/-- A non-degenerate gate reads two distinct internal values. -/
private theorem exists_args_of_not_degenerate {g : Gate} (hg : ¬ g.Degenerate) :
    ∃ u v, g.left = .node u ∧ g.right = .node v ∧ u ≠ v := by
  rcases hl : g.left with c | u <;> rcases hr : g.right with c' | v
  all_goals grind [Gate.Degenerate]

private theorem refuterStep_swapAuxIn {S : State n} (hS : S.Valid f) (hD1 : findD1 S = none)
    (hPIS : findPairInSystem S = none) (hne : S.gates.Nonempty)
    (hpos : 0 < S.auxIn (S.gates.min' hne)) :
    RefuterStep f S (applyStep S (.swapAuxIn (S.gates.min' hne))) := by
  set G := S.gates.min' hne
  obtain ⟨u, v, hl, hr, huv⟩ :=
    exists_args_of_not_degenerate (findD1_eq_none hD1 G (Finset.min'_mem _ _))
  obtain ⟨a, b, hab, hGa, hGb, ha, hargs⟩ : ∃ a b, a ≠ b ∧ (S.gate G).Reads a ∧
      (S.gate G).Reads b ∧ a ∈ S.aux ∧ auxArgs S (S.gate G) = some (a, b) :=
    if hua : u ∈ S.aux then ⟨u, v, huv, .inl hl, .inr hr, hua, by simp [auxArgs, hl, hr, hua]⟩
    else have hva : v ∈ S.aux :=
        by_contra fun hva => by simp [auxIn, auxArg, hl, hr, hua, hva] at hpos
      ⟨v, u, huv.symm, .inr hr, .inl hl, hva, by simp [auxArgs, hl, hr, hua, hva]⟩
  have haff := findAffineRep_spec hS.wf ha
  simp only [applyStep, hargs]
  split
  · exact Or.inl ⟨Valid.step_deleteGate_affineIn hS (Finset.min'_mem _ _) hab hGa hGb haff ‹_›,
      Finset.erase_subset _ _⟩
  · obtain ⟨y, hyT, hyb⟩ := Finset.not_subset.1 ‹_›
    rcases hf : ((findAffineRep S a).2.sort (· ≤ ·)).find?
        (fun y => decide (y ≠ b ∧ y ∈ S.unpaired)) with _ | y'
    · exact absurd (by simpa [Finset.mem_singleton.not.1 hyb, mem_unpaired, haff.1 hyT] using
          find?_sort_eq_none hf y hyT) fun hp =>
        of_decide_eq_false (find?_sort_eq_none hPIS y (hS.mem_params_of_paired hp))
          ⟨hp, haff.mem_terms hS.wf (fun hp => hS.wf.notMem_aux_of_mem_params hp ha) hyT⟩
    · exact let ⟨hy'T, hy'⟩ := find?_sort_eq_some hf
        let ⟨hprep, hgeq, hlt⟩ := Valid.preparation_swap_auxIn_of hS hne hab hGa hGb ha haff hy'T
          (of_decide_eq_true hy').1 (of_decide_eq_true hy').2
        Or.inr ⟨hprep, Or.inr ⟨hgeq, hne, hlt⟩⟩

/-- In pair creation the minimal gate is not affine and its two arguments are distinct unpaired
parameters. -/
private theorem exists_args_minGate {S : State n} (hS : S.Valid f) (hN : NoDeletion S)
    (hAOP : findAndOnPair S = none) (hne : S.gates.Nonempty)
    (haux : S.auxIn (S.gates.min' hne) = 0) :
    ∃ t₁ t₂, (S.gate (S.gates.min' hne)).left = .node t₁ ∧
      (S.gate (S.gates.min' hne)).right = .node t₂ ∧ t₁ ≠ t₂ ∧ t₁ ∈ S.unpaired ∧
      t₂ ∈ S.unpaired ∧ ¬ IsAffineOp (S.gate (S.gates.min' hne)).op := by
  set G := S.gates.min' hne
  obtain ⟨hG, hmin⟩ := Valid.minGate_reads hS hne
  obtain ⟨t₁, t₂, hl, hr, htne⟩ := exists_args_of_not_degenerate (findD1_eq_none hN.1 G hG)
  have hpar {t} (ht : (S.gate G).Reads t) (hta : t ∉ S.aux) : t ∈ S.params :=
    (Finset.mem_union.1 ((Finset.mem_union.1 (hS.wf.reads_live G hG t ht)).resolve_right
      (hmin t ht))).resolve_right hta
  simp only [auxIn, auxArg, hl, hr] at haux
  split_ifs at haux
  have ⟨ht₁, ht₂⟩ := And.intro (hpar (.inl hl) ‹_›) (hpar (.inr hr) ‹_›)
  have hna : ¬ IsAffineOp (S.gate G).op := fun haff => by
    simpa [haff, hl, hr, isGate, hmin t₁ (.inl hl), hmin t₂ (.inr hr)] using
      find?_sort_eq_none hN.2.2.2.2 G hG
  have hu := List.findSome?_eq_none_iff.1 hAOP G ((Finset.mem_sort (· ≤ ·)).2 hG)
  simp only [hna, not_false_eq_true, ite_true, hl, hr, htne, ht₁, ht₂, ne_eq, and_self] at hu
  split_ifs at hu with h1 h2
  exact ⟨t₁, t₂, hl, hr, htne, mem_unpaired.2 ⟨ht₁, h1⟩, mem_unpaired.2 ⟨ht₂, h2⟩, hna⟩

/-- Every choice of `chooseStep?` is a refuter step. -/
theorem refuterStep_applyStep {S : State n} (hS : S.Valid f) {c : StepChoice}
    (h : chooseStep? S = some c) : RefuterStep f S (applyStep S c) := by
  obtain ⟨u, hout, hu, hc⟩ := chooseStep?_spec h
  cases c with
  | deleteConstantGate J => exact Or.inl ⟨Reduction.step_of_delete (hS.reduction_deleteConstraint
      (N := .inl J) ((find?_sort_eq_some hc).imp_right (isDegenerate_iff _).1)) hS,
      S.deleteConstraint_gates_subset _⟩
  | deleteDeadGate J =>
    obtain ⟨hJ, hK, hout⟩ :
        J ∈ S.gates ∧ (∀ K ∈ S.gates, ¬ (S.gate K).Reads J) ∧ ¬ S.out.Reads J := by
      simpa [and_assoc, Lit.Reads] using find?_sort_eq_some hc.2
    exact Or.inl ⟨Reduction.step_of_delete (hS.reduction_deleteGate (ℓ := Lit.const false)
      ⟨hJ, nofun, Or.inr ⟨hK, hout⟩⟩ nofun) hS, Finset.erase_subset _ _⟩
  | deleteShortEqn e => exact Or.inl ⟨Reduction.step_of_delete (hS.reduction_deleteConstraint
      (N := .inr e) ((find?_sort_eq_some hc.2.2).imp_right of_decide_eq_true)) hS,
      S.deleteConstraint_gates_subset _⟩
  | deleteUnitParam x e =>
    obtain ⟨hx, hxout, he, hcx⟩ := findD4_eq_some hc.2.2.2
    obtain ⟨Q, hQ, hxQ, heq⟩ := unitDelete_eq hS (mem_unpaired.1 hx).1 he
      ((SemiCircuit.inr_mem_children _).1 (hcx ▸ Finset.mem_singleton_self _)).2
    obtain ⟨hS', hm, hs, _, ha, hW⟩ :=
      Valid.unitDelete hS hx hcx hxout hQ (findAffineRep_spec hS.wf hQ) hxQ
    rw [applyStep, heq]
    exact Or.inl ⟨⟨hS', by omega, by omega, by omega, by simp only [ha]; omega⟩, subset_rfl⟩
  | moveAffine J =>
    obtain ⟨hJ, hd⟩ := find?_sort_eq_some hc.2.2.2.2
    exact Or.inr ((Valid.preparation_moveAffine hS hJ (by simp_all) fun _ hi hig => by
      rcases hi with hi | hi <;> simp_all [isGate]).imp_right Or.inl)
  | degeneratePair p => exact refuterStep_degeneratePair hS hc.2
  | partnersShareChild p => exact refuterStep_partnersShareChild hS hc.1.2.2.1 hc.2.1 hc.2.2
  | pairInSystem p => exact refuterStep_pairInSystem hS hout hu hc.2.1 hc.2.2.1 hc.2.2.2
  | andOnPair _ _ =>
      exact refuterStep_andOnPair hS hout hc.1.2.1 hc.2.1 hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  | swapAuxIn _ => exact let ⟨hN, _, _, hPIS, _, hne, hG, hpos⟩ := hc
      hG ▸ refuterStep_swapAuxIn hS hN.1 hPIS hne (hG ▸ hpos)
  | pairCreation G =>
    obtain ⟨hN, -, -, -, hAOP, hne, rfl, haux, huG⟩ := hc
    obtain ⟨_, _, hl, hr, htne, ht₁, ht₂, hna⟩ := exists_args_minGate hS hN hAOP hne haux
    obtain ⟨_, hf, hK', hK'r⟩ := exists_find_reader_gate hS (Finset.min'_mem _ hne) hout hN.2.1 huG
    simp only [applyStep, hl, hr, hf]
    exact Or.inl ⟨Valid.step_pairCreation_of hS (Finset.min'_mem _ hne) htne (Or.inl hl) (Or.inr hr)
      ht₁ ht₂ (fun val => (Gate.eval_of_args hl hr val).trans (and_form_spec hna _ _)) hK' hK'r,
      (deleteConstraint_gates_subset _ _).trans (Finset.erase_subset _ _)⟩

/-! ### Facts of the chosen step -/

/-- What a step chosen by `chooseStep?` on a valid state satisfies, in terms of the state
(`chooseStep?_stepFacts`): the names it acts on are gates, equations, parameters or paired
parameters of the state. In Case 4 and Case 5a the earlier pair cases do not apply. In Case 5a
the gate `G` reads `p` and the parameter `otherArg (S.gate G) p`, and the reader search
`findReader S G` of `applyStep` finds a gate reading `G`. In pair creation the gate reads unpaired
parameters only. -/
@[expose] def StepFacts (S : State n) : StepChoice → Prop
  | .deleteConstantGate J => J ∈ S.gates
  | .deleteDeadGate J => J ∈ S.gates
  | .deleteShortEqn e => e ∈ S.eqns
  | .deleteUnitParam x e => x ∈ S.params ∧ e ∈ S.eqns
  | .moveAffine J => J ∈ S.gates
  | .degeneratePair p => S.Paired p
  | .partnersShareChild p => S.Paired p
  | .pairInSystem p =>
    S.Paired p ∧ ¬ S.DegeneratePair ∧ ¬ S.PartnersShareChild ∧ ¬ S.out.Reads p
  | .andOnPair G p =>
    G ∈ S.gates ∧ ¬ S.DegeneratePair ∧ ¬ S.PartnersShareChild ∧ S.Paired p ∧
      p ≠ otherArg (S.gate G) p ∧ otherArg (S.gate G) p ∈ S.params ∧ (S.gate G).Reads p ∧
      (S.gate G).Reads (otherArg (S.gate G) p) ∧
      ∃ K ∈ S.gates, (S.gate K).Reads G ∧ findReader S G = some K
  | .swapAuxIn G => G ∈ S.gates
  | .pairCreation G => G ∈ S.gates ∧ ∀ t, (S.gate G).Reads t → t ∈ S.unpaired

/-- A step chosen by `chooseStep?` on a valid state satisfies `StepFacts`. -/
theorem chooseStep?_stepFacts {S : State n} (hS : S.Valid f) {c : StepChoice}
    (h : chooseStep? S = some c) : StepFacts S c := by
  obtain ⟨u, hout, hu, hc⟩ := chooseStep?_spec h
  cases c with
  | deleteConstantGate _ => exact (find?_sort_eq_some hc).1
  | deleteDeadGate _ => exact (find?_sort_eq_some hc.2).1
  | deleteShortEqn _ => exact (find?_sort_eq_some hc.2.2).1
  | deleteUnitParam _ _ =>
    exact let h := findD4_eq_some hc.2.2.2
      ⟨(mem_unpaired.1 h.1).1, h.2.2.1⟩
  | moveAffine _ => exact (find?_sort_eq_some hc.2.2.2.2).1
  | degeneratePair _ => exact (of_decide_eq_true (find?_sort_eq_some hc.2).2).1
  | partnersShareChild _ =>
    exact (of_decide_eq_true (find?_sort_eq_some hc.2.2).2).elim fun pr h => ⟨pr, h.1, Or.inl h.2.1⟩
  | pairInSystem _ =>
    exact let hp := (of_decide_eq_true (find?_sort_eq_some hc.2.2.2).2).1
      ⟨hp, findDegeneratePair_eq_none hS hc.2.1, findPartnersShareChild_eq_none hS hc.2.2.1,
        fun hr => hu (Arg.node.inj (hout.symm.trans hr) ▸ hS.mem_params_of_paired hp)⟩
  | andOnPair _ _ =>
    obtain ⟨hG, -, hp, w, hpw, -, hwpar, hGp, hGw, rfl⟩ := findAndOnPair_eq_some hc.2.2.2.2.1
    obtain ⟨K, hfK, hK, hKr⟩ := exists_find_reader_gate hS hG hout hc.1.2.1 hc.2.2.2.2.2
    exact ⟨hG, findDegeneratePair_eq_none hS hc.2.1, findPartnersShareChild_eq_none hS hc.2.2.1,
      hp, hpw, hwpar, hGp, hGw, K, hK, hKr, hfK⟩
  | swapAuxIn _ => exact hc.2.2.2.2.2.elim fun hne h => h.1 ▸ Finset.min'_mem _ hne
  | pairCreation _ =>
    obtain ⟨hN, -, -, -, hAOP, hne, rfl, haux, -⟩ := hc
    obtain ⟨_, _, hl, hr, -, ht₁, ht₂, -⟩ := exists_args_minGate hS hN hAOP hne haux
    exact ⟨Finset.min'_mem _ hne, fun _ ht => by rcases ht with h | h <;> grind⟩

/-! ### Main theorems -/

/-- Every step chosen by the refuter lowers `refuterMeasure`, keeps validity, does not increase
`a`, and satisfies `ΔW ≤ 9 Δa`. -/
theorem applyStep_valid {n} {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    (choice : StepChoice) (hchoice : chooseStep? S = some choice) :
    refuterMeasure (applyStep S choice) < refuterMeasure S ∧
    (applyStep S choice).Valid f ∧
    (applyStep S choice).W + 9 * S.a ≤ S.W + 9 * (applyStep S choice).a ∧
    (applyStep S choice).a ≤ S.a :=
  (refuterStep_applyStep hS hchoice).spec

/-- Running the refuter loop from a valid state with fuel at least `refuterMeasure S` ends in a
terminal valid state, with `ΔW ≤ 9 Δa` and `a` not increased. -/
theorem refuterLoop_valid {n} {f : BooleanFunction n} {S : State n}
    (hS : S.Valid f) (fuel : ℕ) (hfuel : refuterMeasure S ≤ fuel) :
    chooseStep? (refuterLoop S fuel) = none ∧
    (refuterLoop S fuel).Valid f ∧
    (refuterLoop S fuel).W + 9 * S.a ≤ S.W + 9 * (refuterLoop S fuel).a ∧
    (refuterLoop S fuel).a ≤ S.a := by
  unfold refuterLoop
  generalize 0 = steps
  fun_induction refuterRun S fuel steps with
  | case1 S _ => exact ⟨Option.eq_none_iff_forall_ne_some.2 fun _ hc =>
      absurd (refuterStep_applyStep hS hc).spec.1 (by omega), hS, le_rfl, le_rfl⟩
  | case2 S _ k c hc ih =>
    obtain ⟨hlt, hS', hpot, ha⟩ := (refuterStep_applyStep hS hc).spec
    obtain ⟨h1, h2, h3, h4⟩ := ih hS' (by omega)
    exact ⟨h1, h2, by omega, by omega⟩
  | case3 S _ k hc => exact ⟨hc, hS, le_rfl, le_rfl⟩

/-- A `moveAffine` step chosen by the refuter moves a gate of the state. -/
theorem mem_gates_of_chooseStep?_moveAffine {n} {S : State n} {J : ℕ}
    (h : chooseStep? S = some (.moveAffine J)) : J ∈ S.gates :=
  (find?_sort_eq_some (chooseStep?_spec h).choose_spec.2.2.2.2.2.2).1

/-- Every point returned by `refuteSearch` is an input on which `C` and `f` disagree. No
hypothesis on `C`, `f` or `d` is needed. -/
theorem refuteSearch_spec {n d : ℕ} {C : Circuit (fullSignature 2 Bool) n 1}
    {f : BitString n → Bool} {x : BitString n} (h : refuteSearch C f d = some x) :
    C.eval fullInterpretation x 0 ≠ f x :=
  findCounterexample_spec C f _ h

/-- The search of the refuter returns a point for any circuit satisfying
`C.program.cost binaryB2Cost + 9 * d < 4 * n` and any `d`-affine disperser. -/
theorem refuteSearch_isSome_of_cost_lt {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d)
    (hC : C.program.cost binaryB2Cost + 9 * d < 4 * n) : (refuteSearch C f d).isSome := by
  obtain ⟨hterm, hval, hpot, -⟩ := refuterLoop_valid
    (initialState_valid (C := C) (f := fun x => C.eval fullInterpretation x 0)
      fun x => funext fun i => congrArg (C.eval fullInterpretation x) (Fin.eq_zero i))
    (refuterMeasure (initialState C)) le_rfl
  have ⟨ha, hW⟩ := And.intro (initialState_a C) (initialState_W_le C)
  exact findCounterexample_isSome C f hf hval hterm (by omega) fun _ => findAffineRep_spec hval.wf

/-- The search of the refuter returns a point for any circuit of size `< 4n - 9d` and any
`d`-affine disperser. -/
theorem refuteSearch_isSome {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d) (hC : C.size + 9 * d < 4 * n) :
    (refuteSearch C f d).isSome :=
  refuteSearch_isSome_of_cost_lt C f hf
    ((Nat.add_le_add_right (cost_binaryB2Cost_le_size C) _).trans_lt hC)

/-- The refuter finds an input on which any circuit satisfying
`C.program.cost binaryB2Cost + 9 * d < 4 * n` disagrees with a `d`-affine disperser. -/
theorem refute_correct_of_cost_lt {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d)
    (hC : C.program.cost binaryB2Cost + 9 * d < 4 * n) :
    C.eval fullInterpretation (@refute n d C f) 0 ≠ f (@refute n d C f) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (refuteSearch_isSome_of_cost_lt C f hf hC)
  simpa [refute, hx] using refuteSearch_spec hx

/-- The refuter finds an input on which a circuit of size `< 4n - 9d` disagrees with a
`d`-affine disperser. -/
theorem refute_correct {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d)
    (hC : C.size + 9 * d < 4 * n) :
    C.eval fullInterpretation (@refute n d C f) 0 ≠ f (@refute n d C f) :=
  refute_correct_of_cost_lt C f hf
    ((Nat.add_le_add_right (cost_binaryB2Cost_le_size C) _).trans_lt hC)

end Cslib.Circuits.Boolean.AffineDisperser4n
