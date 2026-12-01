/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.Circuit.Decomposable
public import CslibFrontier.Computability.Circuit.NNF.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Read-once branching programs as d-DNNFs and decomposable DAGs

A read-once branching program `P` of length `L` with states `S` over the alphabet `Bool`
(`Cslib.BranchingPrograms.ReadOnceProgram`), together with a variable order `ord : Fin L → ι`,
computes `x ↦ P.eval (x ∘ ord)`: an ordered binary decision diagram reading `x (ord 0)`,
`x (ord 1)`, …. When the order is injective, this function is computed by a d-DNNF with
`(L + 1) |S| + 2L + 2L |S|` nodes (`ReadOnceProgram.toNNF`, `ReadOnceProgram.card_nnfNode`), the
compilation of ordered binary decision diagrams into d-DNNFs
[ArenasBroadrickLiewVanDenBroeck2026, Fact 3.3].

The circuit has a node `(t, q)` for each time `t ≤ L` and state `q`, computing whether the program
accepts from state `q` at time `t` (`ReadOnceProgram.eval_state`): at `t = L` it is the constant
`accept q`, and before it is
`(¬x_{ord t} ∧ (t + 1, step t q false)) ∨ (x_{ord t} ∧ (t + 1, step t q true))`. The `∨` is
deterministic because its children disagree on `x_{ord t}`, and the `∧` is decomposable because
`ord t` is not read again.

Over an arbitrary finite alphabet `U`, the same construction compiles a read-once program (an
ordered multi-valued decision diagram, MDD) directly into a deterministic `DecomposableDAG ι U`
(`ReadOnceProgram.toDecomposableDAG`, `ReadOnceProgram.accepted_toDecomposableDAG`,
`ReadOnceProgram.isDeterministic_toDecomposableDAG`) of size `2 L |S| |U|`
(`ReadOnceProgram.size_toDecomposableDAG`), which is also smooth whenever `ord` is surjective
(`ReadOnceProgram.isSmooth_toDecomposableDAG`).

Programs reading a list of labelled variables with a label-dependent transition
(`ReadOnceProgram.ofList`, `ReadOnceProgram.listOrder`) evaluate by a left fold over the list
(`ReadOnceProgram.eval_ofList`).

## Main definitions

* `Cslib.BranchingPrograms.ReadOnceProgram.toNNF`: the d-DNNF of a Boolean program and a variable
  order.
* `Cslib.BranchingPrograms.ReadOnceProgram.toDecomposableDAG`: the deterministic decomposable DAG
  (MDD) of a program over an arbitrary finite alphabet `U` and an injective variable order.
* `Cslib.BranchingPrograms.ReadOnceProgram.ofList`,
  `Cslib.BranchingPrograms.ReadOnceProgram.listOrder`: the program reading a list of labelled
  variables.

## Main results

* `Cslib.BranchingPrograms.ReadOnceProgram.toFun_toNNF`: the circuit computes the program.
* `Cslib.BranchingPrograms.ReadOnceProgram.isDecomposable_toNNF`,
  `Cslib.BranchingPrograms.ReadOnceProgram.isDeterministic_toNNF`: it is a d-DNNF for an injective
  order.
* `Cslib.BranchingPrograms.ReadOnceProgram.card_nnfNode`: its size.
* `Cslib.BranchingPrograms.ReadOnceProgram.accepted_toDecomposableDAG`,
  `Cslib.BranchingPrograms.ReadOnceProgram.isDeterministic_toDecomposableDAG`,
  `Cslib.BranchingPrograms.ReadOnceProgram.isSmooth_toDecomposableDAG`,
  `Cslib.BranchingPrograms.ReadOnceProgram.size_toDecomposableDAG`: correctness, determinism,
  smoothness and size of the multi-valued decomposable DAG.
* `Cslib.BranchingPrograms.ReadOnceProgram.eval_ofList`: list programs evaluate by a fold.

## References

* [M. Arenas, O. Broadrick, V. Liew, G. Van den Broeck, *d-DNNF is not polynomially closed under
  negation*][ArenasBroadrickLiewVanDenBroeck2026]
-/

@[expose] public section

namespace Cslib.BranchingPrograms.ReadOnceProgram

open Cslib.Circuits

variable {L : ℕ} {S ι : Type*} (P : ReadOnceProgram L S Bool) (ord : Fin L → ι)

variable (L S) in
/-- The nodes of the d-DNNF of a program: states at each time, literals at each time, and the
conjunctions of a literal with the next state. -/
abbrev NNFNode : Type _ :=
  (Fin (L + 1) × S) ⊕ (Fin L × Bool) ⊕ (Fin L × S × Bool)

/-- The gate at a node of the d-DNNF of a program. -/
def nnfGate : NNFNode L S → NNF.Gate ι (NNFNode L S)
  | .inl (t, q) =>
    if h : t.val < L then .or (.inr (.inr (⟨t, h⟩, q, false))) (.inr (.inr (⟨t, h⟩, q, true)))
    else .const (P.accept q)
  | .inr (.inl (t, b)) => .lit (ord t) b
  | .inr (.inr (t, q, b)) => .and (.inr (.inl (t, b))) (.inl (t.succ, P.step t q b))

/-- The rank of a node: decreasing along time. -/
def nnfRank : NNFNode L S → ℕ
  | .inl (t, _) => 3 * (L - t) + 2
  | .inr (.inl _) => 0
  | .inr (.inr (t, _, _)) => 3 * (L - t) + 1

theorem nnfGate_and {v l r : NNFNode L S} (h : P.nnfGate ord v = .and l r) :
    nnfRank l < nnfRank v ∧ nnfRank r < nnfRank v := by
  rcases v with ⟨t, q⟩ | ⟨t, b⟩ | ⟨t, q, b⟩
  · simp only [nnfGate] at h
    split at h <;> cases h
  · cases h
  · cases h
    have := t.isLt
    simp only [nnfRank, Fin.val_succ]; omega

theorem nnfGate_or {v l r : NNFNode L S} (h : P.nnfGate ord v = .or l r) :
    nnfRank l < nnfRank v ∧ nnfRank r < nnfRank v := by
  rcases v with ⟨t, q⟩ | ⟨t, b⟩ | ⟨t, q, b⟩
  · simp only [nnfGate] at h
    split at h <;> cases h
    simp [nnfRank]
  · cases h
  · cases h

/-- The d-DNNF of a program reading the variables in the order `ord`. -/
def toNNF : NNF ι (NNFNode L S) where
  gate := P.nnfGate ord
  rank := nnfRank
  and_lt _ _ _ h := P.nnfGate_and ord h
  or_lt _ _ _ h := P.nnfGate_or ord h
  root := .inl (0, P.start)

/-- **The state nodes compute the program**: the node `(t, q)` accepts exactly when the program
accepts from the state `q` at time `t`. -/
theorem eval_state (x : ι → Bool) :
    ∀ (k : ℕ) (t : Fin (L + 1)) (q : S), L - t = k →
      (P.toNNF ord).eval x (.inl (t, q)) = P.accept (P.runFrom (x ∘ ord) t q) := by
  intro k
  induction k with
  | zero =>
    intro t q hk
    have ht : L ≤ t := by omega
    rw [NNF.eval_const (b := P.accept q) (by simp [toNNF, nnfGate, not_lt.mpr ht]),
      P.runFrom_of_le _ ht]
  | succ k ih =>
    intro t q hk
    have ht : t.val < L := by omega
    have hnext (b : Bool) := ih (⟨t, ht⟩ : Fin L).succ (P.step ⟨t, ht⟩ q b)
      (by simp only [Fin.val_succ]; omega)
    rw [NNF.eval_or (show (P.toNNF ord).gate (.inl (t, q)) = _ from dite_eq_left ht),
      NNF.eval_and (show (P.toNNF ord).gate (.inr (.inr (⟨t, ht⟩, q, false))) = _ from rfl),
      NNF.eval_and (show (P.toNNF ord).gate (.inr (.inr (⟨t, ht⟩, q, true))) = _ from rfl),
      NNF.eval_lit (show (P.toNNF ord).gate (.inr (.inl (⟨t, ht⟩, false))) = _ from rfl),
      NNF.eval_lit (show (P.toNNF ord).gate (.inr (.inl (⟨t, ht⟩, true))) = _ from rfl),
      hnext, hnext, P.runFrom_step (x ∘ ord) ht q]
    simp only [Fin.val_succ, Function.comp_apply]
    cases x (ord ⟨t, ht⟩) <;> simp

/-- **The circuit computes the program** on the variables in the order `ord`. -/
theorem toFun_toNNF (x : ι → Bool) : (P.toNNF ord).toFun x = P.eval (x ∘ ord) := by
  rw [NNF.toFun, show (P.toNNF ord).root = .inl (0, P.start) from rfl,
    P.eval_state ord x _ 0 P.start rfl]
  simp only [Fin.val_zero, eval, runFrom_zero]

variable [DecidableEq ι]

/-- The state node at time `t` mentions only the variables read from time `t` on. -/
theorem vars_state_subset :
    ∀ (k : ℕ) (t : Fin (L + 1)) (q : S), L - t = k →
      (P.toNNF ord).vars (.inl (t, q)) ⊆
        (Finset.univ.filter fun j : Fin L => t.val ≤ j.val).image ord := by
  intro k
  induction k with
  | zero =>
    intro t q hk
    have ht : L ≤ t := by omega
    rw [NNF.vars_const (b := P.accept q) (by simp [toNNF, nnfGate, not_lt.mpr ht])]
    exact Finset.empty_subset _
  | succ k ih =>
    intro t q hk
    have ht : t.val < L := by omega
    have hsub (b : Bool) : (P.toNNF ord).vars (.inr (.inr (⟨t, ht⟩, q, b))) ⊆
        (Finset.univ.filter fun j : Fin L => t.val ≤ j.val).image ord := by
      rw [NNF.vars_and (show (P.toNNF ord).gate (.inr (.inr (⟨t, ht⟩, q, b))) = _ from rfl),
        NNF.vars_lit (show (P.toNNF ord).gate (.inr (.inl (⟨t, ht⟩, b))) = _ from rfl)]
      refine Finset.union_subset (Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem _ (by simp)))
        ((ih _ _ (by simp only [Fin.val_succ]; omega)).trans
          (Finset.image_subset_image fun j hj => ?_))
      simp only [Fin.val_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    rw [NNF.vars_or (show (P.toNNF ord).gate (.inl (t, q)) = _ from dite_eq_left ht)]
    exact Finset.union_subset (hsub false) (hsub true)

/-- **The circuit is decomposable** when the order reads every variable at most once. -/
theorem isDecomposable_toNNF (hord : Function.Injective ord) : (P.toNNF ord).IsDecomposable := by
  rintro (⟨t, q⟩ | ⟨t, b⟩ | ⟨t, q, b⟩) l r hg
  · simp only [toNNF, nnfGate] at hg
    split at hg <;> cases hg
  · cases hg
  · obtain ⟨rfl, rfl⟩ := NNF.Gate.and.inj hg
    rw [NNF.vars_lit (i := ord t) (b := b) rfl, Finset.disjoint_singleton_left]
    intro hmem
    obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp (P.vars_state_subset ord _ t.succ _ rfl hmem)
    rw [hord hjt] at hj
    simp at hj

omit [DecidableEq ι] in
/-- **The circuit is deterministic**: the two branches of a state node disagree on the variable
read. -/
theorem isDeterministic_toNNF : (P.toNNF ord).IsDeterministic := by
  rintro (⟨t, q⟩ | ⟨t, b⟩ | ⟨t, q, b⟩) l r hg x ⟨hl, hr⟩
  · simp only [toNNF, nnfGate] at hg
    split at hg <;> cases hg
    rename_i ht
    rw [NNF.eval_and rfl, NNF.eval_lit rfl] at hl hr
    cases hx : x (ord ⟨t, ht⟩) <;> simp_all
  · cases hg
  · cases hg

omit [DecidableEq ι] in
/-- **Size**: the d-DNNF of a program of length `L` with `|S|` states has
`(L + 1) |S| + 2L + 2L |S|` nodes. -/
theorem card_nnfNode [Fintype S] :
    Fintype.card (NNFNode L S) = (L + 1) * Fintype.card S + 2 * L + 2 * L * Fintype.card S := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### Programs reading a list of labelled variables -/

variable {Λ : Type*}

/-- The program reading the list `items` of labelled variables in order, moving from state `s`
to `step λ s b` on reading the value `b` of a variable labelled `λ`. -/
def ofList (items : List (ι × Λ)) (start : S) (step : Λ → S → Bool → S) (accept : S → Bool) :
    ReadOnceProgram items.length S Bool where
  start := start
  step t s b := step items[t].2 s b
  accept := accept

/-- The variable order of a list of labelled variables. -/
def listOrder (items : List (ι × Λ)) : Fin items.length → ι :=
  fun t => items[t].1

omit [DecidableEq ι] in
/-- The order of a list of distinct variables is injective. -/
theorem listOrder_injective {items : List (ι × Λ)} (h : (items.map Prod.fst).Nodup) :
    Function.Injective (listOrder items) := fun i j hij =>
  Fin.ext ((List.Nodup.getElem_inj_iff h (hi := by simp) (hj := by simp)).mp
    (by simpa [listOrder] using hij))

omit [DecidableEq ι] in
/-- **List programs evaluate by a fold** over the labelled variables. -/
theorem eval_ofList (items : List (ι × Λ)) (start : S) (step : Λ → S → Bool → S)
    (accept : S → Bool) (x : ι → Bool) :
    (ofList items start step accept).eval (x ∘ listOrder items) =
      accept (items.foldl (fun s a => step a.2 s (x a.1)) start) := by
  set P := ofList items start step accept
  have key (pre suf : List (ι × Λ)) (h : items = pre ++ suf) (s : S) :
      suf.foldlIdx (fun i s a => P.stepAt i s (x a.1)) s pre.length =
        suf.foldl (fun s a => step a.2 s (x a.1)) s := by
    induction suf generalizing pre s with
    | nil => rfl
    | cons a suf ih =>
      rw [List.foldlIdx_cons, List.foldl_cons, ← ih (pre ++ [a]) (by simp [h])]
      simp [P, stepAt, ofList, h]
  have hofn : List.ofFn (x ∘ listOrder items) = items.map (x ·.1) :=
    List.ofFn_getElem_eq_map items (x ·.1)
  rw [eval, finalState_eq, hofn, List.foldlIdx_map]
  exact congrArg accept (key [] items rfl P.start)

end Cslib.BranchingPrograms.ReadOnceProgram

end

/-! ### Multi-valued read-once programs as decomposable DAGs -/

public section

namespace Cslib.BranchingPrograms.ReadOnceProgram

open Cslib.Circuits

section DecomposableDAG

variable {L : ℕ} {S U ι : Type*} (P : ReadOnceProgram L S U) (ord : Fin L → ι)

variable (L S U) in
/-- The nodes of the decomposable DAG (MDD) of a read-once program over alphabet `U`: states at
each time, letter tests at each time, and products of a letter test with the next state. -/
abbrev DAGNode : Type _ :=
  (Fin (L + 1) × S) ⊕ (Fin L × U) ⊕ (Fin L × S × U)

/-- The variable scope of each node of the decomposable DAG. -/
private def dagScope : DAGNode L S U → Set ι
  | .inl (t, _) => {i | ∃ j : Fin L, t.val ≤ j.val ∧ ord j = i}
  | .inr (.inl (t, _)) => {ord t}
  | .inr (.inr (t, _, _)) => {i | ∃ j : Fin L, t.val ≤ j.val ∧ ord j = i}

/-- The gate at each node of the decomposable DAG. -/
private def dagGate [Fintype U] [DecidableEq S] [DecidableEq U] :
    DAGNode L S U → DecomposableDAG.Gate (DAGNode L S U)
  | .inl (t, q) =>
    if h : t.val < L then
      .union (Finset.univ.image fun a : U => .inr (.inr (⟨t, h⟩, q, a)))
    else .leaf
  | .inr (.inl _) => .leaf
  | .inr (.inr (t, q, a)) => .product (.inr (.inl (t, a))) (.inl (t.succ, P.step t q a))

/-- The rank of each node: decreasing along time. -/
private def dagRank : DAGNode L S U → ℕ
  | .inl (t, _) => 3 * (L - t) + 2
  | .inr (.inl _) => 0
  | .inr (.inr (t, _, _)) => 3 * (L - t) + 1

/-- The inputs accepted by each node of the decomposable DAG. -/
private def dagAccepts : DAGNode L S U → Set (ι → U)
  | .inl (t, q) => {x | P.accept (P.runFrom (x ∘ ord) t.val q) = true}
  | .inr (.inl (t, a)) => {x | x (ord t) = a}
  | .inr (.inr (t, q, a)) =>
    {x | x (ord t) = a ∧ P.accept (P.runFrom (x ∘ ord) t.succ.val (P.step t q a)) = true}

private theorem runFrom_congr {x y : ι → U} :
    ∀ (k : ℕ) (t : Fin (L + 1)) (q : S), L - t.val = k →
      (∀ j : Fin L, t.val ≤ j.val → x (ord j) = y (ord j)) →
      P.runFrom (x ∘ ord) t.val q = P.runFrom (y ∘ ord) t.val q
  | 0, t, q, hk, _ => by
    have ht : L ≤ t.val := by omega
    rw [P.runFrom_of_le _ ht, P.runFrom_of_le _ ht]
  | k + 1, t, q, hk, hxy => by
    have ht : t.val < L := by omega
    rw [P.runFrom_step (x ∘ ord) ht q, P.runFrom_step (y ∘ ord) ht q]
    simp only [Function.comp_apply]
    rw [hxy ⟨t.val, ht⟩ le_rfl]
    exact runFrom_congr k (⟨t.val, ht⟩ : Fin L).succ _ (by simp only [Fin.val_succ]; omega)
      fun j hj => hxy j (by simp only [Fin.val_succ] at hj; omega)

private theorem dagAccepts_congr {v : DAGNode L S U} {x y : ι → U}
    (h : Set.EqOn x y (dagScope ord v)) : x ∈ dagAccepts P ord v ↔ y ∈ dagAccepts P ord v := by
  rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
  · have hr := P.runFrom_congr ord (L - t.val) t q rfl fun j hj => h ⟨j, hj, rfl⟩
    simp only [dagAccepts, Set.mem_ofPred_eq, hr]
  · have ht : x (ord t) = y (ord t) := h (Set.mem_singleton (ord t))
    simp only [dagAccepts, Set.mem_ofPred_eq, ht]
  · have ht : x (ord t) = y (ord t) := h ⟨t, le_rfl, rfl⟩
    have hr := P.runFrom_congr ord (L - t.succ.val) t.succ (P.step t q a) rfl fun j hj =>
      h ⟨j, Nat.le_trans (Nat.le_succ _) hj, rfl⟩
    simp only [dagAccepts, Set.mem_ofPred_eq, ht, hr]

private theorem mem_domRestrict_dagAccepts_iff (v : DAGNode L S U) (x : ι → U) :
    (dagScope ord v).domRestrict x ∈ (dagScope ord v).domRestrict '' dagAccepts P ord v ↔
      x ∈ dagAccepts P ord v := by
  refine ⟨fun ⟨y, hy, hxy⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  exact (P.dagAccepts_congr ord fun i hi => (congrFun hxy ⟨i, hi⟩).symm).mpr hy

/-- Compile a read-once branching program over an arbitrary finite alphabet `U` (an ordered MDD)
under an injective variable order into a deterministic `DecomposableDAG`. -/
def toDecomposableDAG [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) : DecomposableDAG ι U (DAGNode L S U) where
  scope := dagScope ord
  root := .inl (0, P.start)
  gate := P.dagGate
  rank := dagRank
  values v := (dagScope ord v).domRestrict '' dagAccepts P ord v
  values_subsingleton v hg := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg
      split_ifs at hg with ht
      funext ⟨i, j, hj, _⟩
      have := j.isLt
      omega
    · funext ⟨i, hi⟩
      have hi' : i = ord t := Set.mem_singleton_iff.mp hi
      subst hi'
      exact hx.trans hy.symm
    · cases hg
  scope_union v c hg u hu := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg
      split_ifs at hg with ht
      injection hg with hc
      subst hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
      exact Set.Subset.rfl
    · cases hg
    · cases hg
  rank_union v c hg u hu := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg
      split_ifs at hg with ht
      injection hg with hc
      subst hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
      simp only [dagRank]
      omega
    · cases hg
    · cases hg
  values_union v c hg x := by
    rw [mem_domRestrict_dagAccepts_iff]
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg
      split_ifs at hg with ht
      injection hg with hc
      subst hc
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change P.accept (P.runFrom (x ∘ ord) t.val q) = true ↔ _
      rw [P.runFrom_step (x ∘ ord) ht q]
      constructor
      · intro hacc
        refine ⟨.inr (.inr (⟨t, ht⟩, q, x (ord ⟨t, ht⟩))), ⟨x (ord ⟨t, ht⟩), rfl⟩, ?_⟩
        rw [mem_domRestrict_dagAccepts_iff]
        exact ⟨rfl, hacc⟩
      · rintro ⟨_, ⟨a, rfl⟩, hacc⟩
        rw [mem_domRestrict_dagAccepts_iff] at hacc
        obtain ⟨ha, hrun⟩ := hacc
        simpa only [Function.comp_apply, ha, Fin.val_succ] using hrun
    · cases hg
    · cases hg
  scope_product v l r hg := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg; split_ifs at hg
    · cases hg
    · obtain ⟨rfl, rfl⟩ := DecomposableDAG.Gate.product.inj hg
      ext i
      simp only [dagScope, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.val_succ]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with htj | htj
        · exact .inl (congrArg ord (Fin.ext htj.symm))
        · exact .inr ⟨j, htj, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨t, le_rfl, rfl⟩
        · exact ⟨j, Nat.le_of_succ_le hj, rfl⟩
  disjoint_product v l r hg := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg; split_ifs at hg
    · cases hg
    · obtain ⟨rfl, rfl⟩ := DecomposableDAG.Gate.product.inj hg
      simp only [dagScope, Set.disjoint_singleton_left]
      rintro ⟨j, hj, hjt⟩
      have := hord hjt
      simp only [Fin.val_succ] at hj
      omega
  rank_product v l r hg := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg; split_ifs at hg
    · cases hg
    · obtain ⟨rfl, rfl⟩ := DecomposableDAG.Gate.product.inj hg
      have := t.isLt
      simp only [dagRank, Fin.val_succ]
      omega
  values_product v l r hg x := by
    rw [mem_domRestrict_dagAccepts_iff, mem_domRestrict_dagAccepts_iff,
      mem_domRestrict_dagAccepts_iff]
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [dagGate] at hg; split_ifs at hg
    · cases hg
    · obtain ⟨rfl, rfl⟩ := DecomposableDAG.Gate.product.inj hg
      rfl

/-- Each node of `P.toDecomposableDAG ord hord` accepts its corresponding input set. -/
private theorem accepts_toDecomposableDAG [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) (v : DAGNode L S U) :
    (P.toDecomposableDAG ord hord).accepts v = dagAccepts P ord v :=
  Set.ext fun x => P.mem_domRestrict_dagAccepts_iff ord v x

/-- **Correctness of the MDD compilation**: `P.toDecomposableDAG ord hord` accepts exactly the
inputs accepted by `P` under the variable order `ord`. -/
theorem accepted_toDecomposableDAG [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) :
    (P.toDecomposableDAG ord hord).accepted = {x | P.eval (x ∘ ord) = true} := by
  ext x
  rw [DecomposableDAG.accepted, accepts_toDecomposableDAG]
  simp only [toDecomposableDAG, dagAccepts, Set.mem_ofPred_eq, Fin.val_zero, P.runFrom_zero, eval]

/-- **Determinism of the MDD compilation**: distinct outgoing letters at each state node are
disjoint. -/
theorem isDeterministic_toDecomposableDAG [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) : (P.toDecomposableDAG ord hord).IsDeterministic := by
  intro v c hg u₁ hu₁ u₂ hu₂ hne
  rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
  · simp only [toDecomposableDAG, dagGate] at hg
    split_ifs at hg with ht
    injection hg with hc
    subst hc
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp hu₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [accepts_toDecomposableDAG] at hx₁ hx₂
    have ha : a₁ = a₂ := hx₁.1.symm.trans hx₂.1
    exact hne (by subst ha; rfl)
  · cases hg
  · cases hg

/-- **Smoothness of the MDD compilation**: every union is already smooth, so the DAG is smooth over
all coordinates whenever `ord` is surjective (in particular for `ord = id`). -/
theorem isSmooth_toDecomposableDAG [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) (hsurj : Function.Surjective ord) :
    (P.toDecomposableDAG ord hord).IsSmooth where
  scope_root := Set.eq_univ_iff_forall.mpr fun i => by
    obtain ⟨j, rfl⟩ := hsurj i
    exact ⟨j, Nat.zero_le _, rfl⟩
  scope_union v c hg u hu := by
    rcases v with ⟨t, q⟩ | ⟨t, a⟩ | ⟨t, q, a⟩
    · simp only [toDecomposableDAG, dagGate] at hg
      split_ifs at hg with ht
      injection hg with hc
      subst hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
      rfl
    · cases hg
    · cases hg

/-- **Size of the MDD compilation**: `L |S| |U|` union edges and `L |S| |U|` products, for a total
size of `2 L |S| |U|`. -/
theorem size_toDecomposableDAG [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    (hord : Function.Injective ord) :
    (P.toDecomposableDAG ord hord).size = 2 * L * Fintype.card S * Fintype.card U := by
  let w : DecomposableDAG.Gate (DAGNode L S U) → ℕ
    | .leaf => 0
    | .union c => c.card
    | .product _ _ => 1
  have hw : (P.toDecomposableDAG ord hord).size = ∑ v : DAGNode L S U, w (P.dagGate v) := by
    rw [DecomposableDAG.size, DecomposableDAG.unionEdges, DecomposableDAG.products,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      cases h : P.dagGate v <;> simp [toDecomposableDAG, w, h]
  rw [hw, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ v : Fin (L + 1) × S, w (P.dagGate (.inl v)) =
      L * Fintype.card S * Fintype.card U := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast : ∑ s : S, w (P.dagGate (.inl (Fin.last L, s))) = 0 := by simp [w, dagGate]
    have hstep : ∀ (t : Fin L) (s : S), w (P.dagGate (.inl (t.castSucc, s))) = Fintype.card U :=
      fun t s => by
        simp only [w, dagGate, Fin.val_castSucc, t.isLt, dite_true]
        rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          injection h with h'; injection h' with h''; exact (Prod.mk.inj (Prod.mk.inj h'').2).2),
          Finset.card_univ]
    simp [hlast, hstep, mul_assoc]
  have h2 : ∑ v : Fin L × U, w (P.dagGate (.inr (.inl v))) = 0 := by simp [w, dagGate]
  have h3 : ∑ v : Fin L × S × U, w (P.dagGate (.inr (.inr v))) =
      L * Fintype.card S * Fintype.card U := by simp [w, dagGate, mul_assoc]
  rw [h1, h2, h3]
  ring

end DecomposableDAG

end Cslib.BranchingPrograms.ReadOnceProgram

end
