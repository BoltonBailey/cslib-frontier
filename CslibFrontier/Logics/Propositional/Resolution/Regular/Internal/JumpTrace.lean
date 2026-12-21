/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DecisionDAG
public import CslibFrontier.Logics.Propositional.Resolution.Regular.Internal.XorPath
import CslibFrontier.Tactic.FinsetCard

/-!
# Decision-DAG prefix traversal, regularity disjointness, and the `JumpHit` bound

Internal traversal and first-jump machinery for the exponential regular Resolution lower bound on
`binaryStoneCNF`. Defines live variables (`isLiveVar`), prefix traces (`tracePrefix`,
`PrefixPath`), stopping predicates (`touchedLayer1`, `queriedRedVerts`, `stopPred`), unused bits
(`DeadRed`, `unusedBit`), and the first-jump shift-fiber argument (`firstJumpTrace`,
`jumpHit_card_le`).

## Main definitions

* `Cslib.Logic.PL.Regular.Internal.isLiveVar`, `Cslib.Logic.PL.Regular.Internal.PrefixPath`,
  `Cslib.Logic.PL.Regular.Internal.tracePrefix`, `Cslib.Logic.PL.Regular.Internal.stoneTrace`:
  live-variable predicates and stopping prefix traces of a `DecisionDAG`.
* `Cslib.Logic.PL.Regular.Internal.DeadRed`, `Cslib.Logic.PL.Regular.Internal.unusedBit`,
  `Cslib.Logic.PL.Regular.Internal.touchedLayer1`,
  `Cslib.Logic.PL.Regular.Internal.queriedRedVerts`, `Cslib.Logic.PL.Regular.Internal.stopPred`:
  trace accounting sets and stopping predicate.
* `Cslib.Logic.PL.Regular.Internal.JumpWitness`,
  `Cslib.Logic.PL.Regular.Internal.firstJumpTrace`: first-jump trace witness along a read-once
  search DAG.

## Main results

* `Cslib.Logic.PL.Regular.Internal.evalFrom_eq_of_eq_on_live`,
  `Cslib.Logic.PL.Regular.Internal.eval_eq_evalFrom_of_agree_trace`: DAG evaluation invariance.
* `Cslib.Logic.PL.Regular.Internal.not_isOnPath_of_firstJumpTrace_none`: absence of a jump forces
  all queried red vertices below block `28 * 2 ^ (r - 7)` off the path.
* `Cslib.Logic.PL.Regular.Internal.jumpHit_card_le`: at most a `1/63` fraction of XOR-grid paths
  trigger a first jump.
-/

public section

namespace Cslib.Logic.PL.Regular.Internal

open Cslib.Logic.PL
open scoped Cslib.Logic.PL Finset

/-! ### 1. Live variables, `PrefixPath`, and `tracePrefix` -/

section TracePrefix

variable {V α : Type*}

/-- Variable `v` is live at node `u` of `D` if some path from `u` to a leaf queries `v`. -/
def isLiveVar (D : DecisionDAG V α) (u : Fin D.size) (v : V) : Prop :=
  ∃ vs, D.Path u vs ∧ v ∈ vs

private def branchNext {D : DecisionDAG V α} {i : Fin D.size}
    (b : Bool) (zero one : Fin i.val) : Fin D.size :=
  if b then ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ else ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩

private theorem branchNext_lt {D : DecisionDAG V α} {i : Fin D.size}
    (b : Bool) (zero one : Fin i.val) : (branchNext (D := D) b zero one).val < i.val :=
  Bool.casesOn b zero.isLt one.isLt

private theorem path_branch {D : DecisionDAG V α} {i : Fin D.size} {v : V} {z o : Fin i.val}
    (b : Bool) (hs : D.step i = .branch v z o) {vs : List V}
    (hvs : D.Path (branchNext (D := D) b z o) vs) : D.Path i (v :: vs) :=
  match b, hvs with | false, hvs => .branch_zero hs hvs | true, hvs => .branch_one hs hvs

private theorem evalFrom_branch {D : DecisionDAG V α} {i : Fin D.size} {v : V} {z o : Fin i.val}
    (hs : D.step i = .branch v z o) (σ : V → Bool) :
    D.evalFrom i σ = D.evalFrom (branchNext (D := D) (σ v) z o) σ := by
  cases hb : σ v <;> simp [DecisionDAG.evalFrom, decisionDAGEval_branch _ hs, branchNext, hb]

/-- Two assignments agreeing on all live variables at `u` yield the same `evalFrom u`. -/
theorem evalFrom_eq_of_eq_on_live (D : DecisionDAG V α) {u : Fin D.size} {σ τ : V → Bool}
    (h : ∀ v, isLiveVar D u v → σ v = τ v) : D.evalFrom u σ = D.evalFrom u τ :=
  Fin.strong_induction_on (fun u ih h => by
    cases hs : D.step u with
    | leaf a => simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hs]
    | branch v z o =>
      obtain ⟨vs, hvs⟩ := D.exists_path_from (branchNext (D := D) false z o)
      rw [evalFrom_branch hs, evalFrom_branch hs,
        h v ⟨_, path_branch false hs hvs, List.mem_cons_self⟩]
      exact ih _ (branchNext_lt _ z o) fun w ⟨_, hws, hw⟩ =>
        h w ⟨_, path_branch _ hs hws, List.mem_cons_of_mem _ hw⟩) u h

/-- Directed prefix path from node `i` to node `j` recording the queried variables in order. -/
inductive PrefixPath (D : DecisionDAG V α) : Fin D.size → Fin D.size → List V → Prop
  | refl (i : Fin D.size) : PrefixPath D i i []
  | step_zero {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ j vs → PrefixPath D i j (v :: vs)
  | step_one {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ j vs → PrefixPath D i j (v :: vs)

private theorem PrefixPath.step_branch {D : DecisionDAG V α} {i j : Fin D.size} {v : V}
    {z o : Fin i.val} {vs : List V} (b : Bool) (hs : D.step i = .branch v z o)
    (hp : PrefixPath D (branchNext (D := D) b z o) j vs) : PrefixPath D i j (v :: vs) :=
  match b, hp with | false, hp => .step_zero hs hp | true, hp => .step_one hs hp

private theorem PrefixPath.append_path {D : DecisionDAG V α} {i u : Fin D.size}
    {pvars svars : List V} (hp : PrefixPath D i u pvars) (hs : D.Path u svars) :
    D.Path i (pvars ++ svars) :=
  match hp with
  | .refl _ => hs
  | .step_zero h hp => .branch_zero h (hp.append_path hs)
  | .step_one h hp => .branch_one h (hp.append_path hs)

private theorem PrefixPath.snoc_branch {D : DecisionDAG V α} {i j : Fin D.size} {pvars : List V}
    {v : V} {zero one : Fin j.val} (b : Bool) (hp : PrefixPath D i j pvars)
    (hj : D.step j = .branch v zero one) :
    PrefixPath D i (branchNext (D := D) b zero one) (pvars ++ [v]) := by
  induction hp with
  | refl _ => exact .step_branch b hj (.refl _)
  | step_zero h _ ih => exact .step_zero h (ih hj)
  | step_one h _ ih => exact .step_one h (ih hj)

/-- In a read-once DAG, no variable queried along a prefix from `start` to `u` is live at `u`. -/
theorem PrefixPath.not_isLiveVar {D : DecisionDAG V α} (hro : D.IsReadOnce) {u : Fin D.size}
    {pvars : List V} (hp : PrefixPath D D.start u pvars) {v : V} (hv : v ∈ pvars) :
    ¬ isLiveVar D u v := fun ⟨_, hs, hvs⟩ =>
  (List.nodup_append.1 (hro _ (hp.append_path hs))).2.2 v hv v hvs rfl

/-- Trace `D` on assignment `σ` starting at node `i` with reversed query log `acc`, stopping as
soon as `stop i acc` holds or a leaf is reached. -/
def tracePrefix (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool) (σ : V → Bool)
    (i : Fin D.size) (acc : List V) : Fin D.size × List V :=
  if stop i acc then (i, acc)
  else match D.step i with
    | .leaf _ => (i, acc)
    | .branch v zero one => tracePrefix D stop σ (branchNext (D := D) (σ v) zero one) (v :: acc)
termination_by i.val
decreasing_by exact branchNext_lt _ _ _

/-- Structural specification of `tracePrefix`: returns a prefix path, evaluation preservation under
assignments agreeing on the traced suffix, and the stopping/leaf termination condition. -/
theorem tracePrefix_spec (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool) (σ : V → Bool)
    (i : Fin D.size) (acc : List V) :
    let u := (tracePrefix D stop σ i acc).1
    let res := (tracePrefix D stop σ i acc).2
    ∃ suff : List V, res = suff.reverse ++ acc ∧ PrefixPath D i u suff ∧
      (∀ τ : V → Bool, (∀ v ∈ suff, τ v = σ v) → D.evalFrom i τ = D.evalFrom u τ) ∧
      (stop u res = true ∨ ∃ a, D.step u = .leaf a) := by
  refine Fin.strong_induction_on (fun i ih acc => ?_) i acc
  generalize htp : tracePrefix D stop σ i acc = p
  rw [tracePrefix] at htp
  split_ifs at htp with hstop
  · exact htp ▸ ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inl hstop⟩
  · cases hst : D.step i with
    | leaf a => exact (by simpa [hst] using htp : (i, acc) = p) ▸
        ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inr ⟨a, hst⟩⟩
    | branch v z o =>
      obtain rfl : tracePrefix D stop σ (branchNext (D := D) (σ v) z o) (v :: acc) = p := by
        simpa [hst] using htp
      obtain ⟨suff, hres, hp, heval, hterm⟩ := ih _ (branchNext_lt _ z o) (v :: acc)
      exact ⟨v :: suff, by simp [hres], .step_branch _ hst hp, fun τ hτ => by
        rw [evalFrom_branch hst, hτ v List.mem_cons_self]
        exact heval τ fun w hw => hτ w (List.mem_cons_of_mem _ hw), hterm⟩

private theorem tracePrefix_acc_subset (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    (σ : V → Bool) (i : Fin D.size) (acc : List V) : acc ⊆ (tracePrefix D stop σ i acc).2 :=
  (tracePrefix_spec D stop σ i acc).elim fun _ ⟨hres, _⟩ _ hx => hres ▸ List.mem_append_right _ hx

/-- If `τ` agrees with `σ` on all variables logged by `tracePrefix D stop σ D.start []`, then
`D.eval τ` equals `D.evalFrom u τ` at the stopping node `u`. -/
theorem eval_eq_evalFrom_of_agree_trace (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    {σ τ : V → Bool} (hagree : ∀ v ∈ (tracePrefix D stop σ D.start []).2, τ v = σ v) :
    D.eval τ = D.evalFrom (tracePrefix D stop σ D.start []).1 τ := by
  obtain ⟨_, hres, _, heval, _⟩ := tracePrefix_spec D stop σ D.start []
  exact heval τ fun v hv => hagree v (hres ▸ List.mem_append_left _ (List.mem_reverse.2 hv))

end TracePrefix

/-! ### 2. Trace accounting sets, `stopPred`, and `cleanBlocksAbove` -/

section StoneTraces

variable {r : ℕ}

open scoped Classical in
/-- Stones whose red-variable `.inr s` is dead (never queried below node `u`). -/
noncomputable def DeadRed (D : StoneDAG r) (u : Fin D.size) : Finset (StoneId r) :=
  Finset.univ.filter fun s => ¬ isLiveVar D u (.inr s)

/-- Membership characterization for `DeadRed`. -/
@[simp]
theorem mem_deadRed_iff (D : StoneDAG r) (u : Fin D.size) (s : StoneId r) :
    s ∈ DeadRed D u ↔ ¬ isLiveVar D u (.inr s) := by
  simp only [DeadRed, Finset.mem_filter, Finset.mem_univ, true_and]

open scoped Classical in
private noncomputable def UsedBits (D : StoneDAG r) (u : Fin D.size) (v : XorDagVertex r) :
    Finset (Fin (stoneBits r)) :=
  Finset.univ.filter fun j => isLiveVar D u (.inl (v, j))

/-- Canonical bit index of vertex `v` that is dead at node `u` (when one exists). -/
noncomputable def unusedBit (D : StoneDAG r) (u : Fin D.size) (v : XorDagVertex r) :
    Fin (stoneBits r) :=
  if h : (Finset.univ \ UsedBits D u v).Nonempty then (Finset.univ \ UsedBits D u v).min' h
  else ⟨0, by grind⟩

/-- Whenever some bit of `v` was queried along a prefix to `u` in a read-once DAG, `unusedBit D u v`
is dead at `u`. -/
theorem unusedBit_not_live {D : StoneDAG r} (hro : D.IsReadOnce) {u : Fin D.size}
    {pvars : TraceLog r} (hp : PrefixPath D D.start u pvars) {v : XorDagVertex r}
    {j₀ : Fin (stoneBits r)} (hj₀ : .inl (v, j₀) ∈ pvars) :
    ¬ isLiveVar D u (.inl (v, unusedBit D u v)) := by
  have hne : (Finset.univ \ UsedBits D u v).Nonempty :=
    ⟨j₀, by simpa [UsedBits] using PrefixPath.not_isLiveVar hro hp hj₀⟩
  have hmem := Finset.min'_mem _ hne
  simp only [unusedBit, hne, ↓reduceDIte]
  simpa [UsedBits] using hmem

open scoped Classical in
/-- Layer-1 grid columns touched by any bit query in `acc`. -/
noncomputable def touchedLayer1 (acc : TraceLog r) : Finset (GridCol r) :=
  Finset.univ.filter fun x =>
    ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1) (j : Fin (stoneBits r)), .inl (.grid ⟨1, hl1⟩ x, j) ∈ acc

/-- Membership characterization for `touchedLayer1`. -/
@[simp]
theorem mem_touchedLayer1_iff (acc : TraceLog r) (x : GridCol r) :
    x ∈ touchedLayer1 acc ↔
      ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1) (j : Fin (stoneBits r)),
        .inl (.grid ⟨1, hl1⟩ x, j) ∈ acc := by
  simp only [touchedLayer1, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_touchedLayer1_cons_le (var : StoneV r) (acc : TraceLog r) :
    (touchedLayer1 (var :: acc)).card ≤ (touchedLayer1 acc).card + 1 := by
  rcases var with ⟨⟨⟨_ | _ | _, _⟩, x⟩ | ⟨_, _⟩, _⟩ | _
  all_goals try exact (Finset.card_le_card fun y hy => by
    simpa [mem_touchedLayer1_iff] using hy).trans (Nat.le_succ _)
  exact (Finset.card_le_card (t := insert x (touchedLayer1 acc)) fun y hy => by
    simp only [mem_touchedLayer1_iff, List.mem_cons, Finset.mem_insert] at hy ⊢; grind).trans
    (Finset.card_insert_le _ _)

open scoped Classical in
/-- Vertices whose stone's red-variable was queried in `acc`. -/
noncomputable def queriedRedVerts (π : StoneEmb r) (acc : TraceLog r) : Finset (XorDagVertex r) :=
  Finset.univ.filter fun v => .inr (π v) ∈ acc

/-- Membership characterization for `queriedRedVerts`. -/
@[simp]
theorem mem_queriedRedVerts_iff (π : StoneEmb r) (acc : TraceLog r) (v : XorDagVertex r) :
    v ∈ queriedRedVerts π acc ↔ .inr (π v) ∈ acc := by
  simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and]

@[local simp]
private theorem queriedRedVerts_nil (π : StoneEmb r) : queriedRedVerts π [] = ∅ :=
  Finset.filter_false_of_mem fun _ _ => List.not_mem_nil

/-- Stopping predicate for prefix traversal: either `32 * 2 ^ (r - 7)` layer-1 columns are touched
or `2 * 2 ^ (r - 7)` vertex stones have their red-variable queried. -/
noncomputable def stopPred (D : StoneDAG r) (π : StoneEmb r) (_ : Fin D.size)
    (acc : TraceLog r) : Bool :=
  decide ((touchedLayer1 acc).card = 32 * 2 ^ (r - 7) ∨
    (queriedRedVerts π acc).card = 2 * 2 ^ (r - 7))

/-- Characterization of when `stopPred` fires. -/
@[simp]
theorem stopPred_eq_true_iff (D : StoneDAG r) (π : StoneEmb r) (i : Fin D.size)
    (acc : TraceLog r) :
    stopPred D π i acc = true ↔
      (touchedLayer1 acc).card = 32 * 2 ^ (r - 7) ∨
      (queriedRedVerts π acc).card = 2 * 2 ^ (r - 7) := by
  simp only [stopPred, decide_eq_true_eq]

/-- Prefix trace of `D` on `stoneAssign π P ρ` under `stopPred D π` from `D.start`. -/
noncomputable abbrev stoneTrace (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r)
    (ρ : StoneColor r) : Fin D.size × TraceLog r :=
  tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []

private noncomputable def cleanBlocksAbove (P : XorPath r) (rv : Finset (XorDagVertex r))
    (v : XorDagVertex r) : Finset ℕ :=
  let onBlocks := (rv.filter fun u => isOnPath P u).image (blockOfVertex r)
  let jMin := (insert (2 ^ (r - 2)) onBlocks).min' (Finset.insert_nonempty _ _)
  (Finset.range (2 ^ (r - 2))).filter fun j =>
    blockOfVertex r v < j ∧ j < jMin ∧ ∀ u ∈ rv, blockOfVertex r u ≠ j

private theorem queriedRedVerts_insert (π : StoneEmb r) (var : StoneV r) (acc : TraceLog r) :
    queriedRedVerts π (var :: acc) =
      match redVertOfVar π var with
      | some v => insert v (queriedRedVerts π acc)
      | none => queriedRedVerts π acc := by
  ext v
  cases h : redVertOfVar π var with
  | none =>
    simp only [mem_queriedRedVerts_iff, List.mem_cons, or_iff_right_iff_imp]
    exact fun heq => absurd ((redVertOfVar_eq_some_iff π).2 heq.symm) (by simp [h])
  | some w => simp [((redVertOfVar_eq_some_iff π).1 h), π.injective.eq_iff]

private theorem queriedRedVerts_mono (π : StoneEmb r) {acc₁ acc₂ : TraceLog r} (h : acc₁ ⊆ acc₂) :
    queriedRedVerts π acc₁ ⊆ queriedRedVerts π acc₂ := fun _ hv =>
  (mem_queriedRedVerts_iff π acc₂ _).2 (h ((mem_queriedRedVerts_iff π acc₁ _).1 hv))

private theorem card_queriedRedVerts_cons_le (π : StoneEmb r) (var : StoneV r) (acc : TraceLog r) :
    (queriedRedVerts π (var :: acc)).card ≤ (queriedRedVerts π acc).card + 1 := by
  rw [queriedRedVerts_insert]
  cases redVertOfVar π var <;> simp [Finset.card_insert_le]

/-- At termination of `tracePrefix D (stopPred D π)`, neither counter exceeds its stopping
threshold. -/
theorem tracePrefix_stop_card_le (D : StoneDAG r) (π : StoneEmb r) (σ : StoneV r → Bool) :
    let res := (tracePrefix D (stopPred D π) σ D.start []).2
    (touchedLayer1 res).card ≤ 32 * 2 ^ (r - 7) ∧
    (queriedRedVerts π res).card ≤ 2 * 2 ^ (r - 7) := by
  let P (acc : TraceLog r) :=
    (touchedLayer1 acc).card ≤ 32 * 2 ^ (r - 7) ∧ (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7)
  suffices ∀ i acc, P acc → P (tracePrefix D (stopPred D π) σ i acc).2 from
    this D.start [] ⟨by simp [touchedLayer1], by simp⟩
  refine fun i => Fin.strong_induction_on (fun i ih acc h => ?_) i
  rw [tracePrefix]
  split_ifs with hstop
  · exact h
  · cases D.step i with
    | leaf _ => exact h
    | branch var z o =>
      simp only [stopPred_eq_true_iff, not_or] at hstop
      exact ih _ (branchNext_lt _ z o) (var :: acc)
        ⟨(card_touchedLayer1_cons_le var acc).trans (by omega),
         (card_queriedRedVerts_cons_le π var acc).trans (by omega)⟩

/-! ### 3. First-jump trace witness and the `JumpHit` bound -/

/-- Witness data recorded at the first clean-block jump along a DAG trace. -/
structure JumpWitness (r : ℕ) where
  /-- Number of distinct vertex red-variables queried strictly before the jump. -/
  tStep : ℕ
  /-- Highest clean block strictly above `wTarget` and below previously queried on-path nodes. -/
  jStar : ℕ
  /-- On-path vertex whose red-variable triggers the jump. -/
  wTarget : XorDagVertex r
  /-- Set of vertex stones queried strictly before the jump. -/
  rvBefore : Finset (XorDagVertex r)

/-- Scan along the stopped trace of `D` on `stoneAssign π P ρ` and return the first `JumpWitness`,
if any. -/
noncomputable def firstJumpTrace (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r)
    (ρ : StoneColor r) (i : Fin D.size) (acc : TraceLog r) : Option (JumpWitness r) :=
  if stopPred D π i acc then none
  else match D.step i with
    | .leaf _ => none
    | .branch var zero one =>
      let next := firstJumpTrace D π P ρ
        (branchNext (D := D) (stoneAssign π P ρ var) zero one) (var :: acc)
      match redVertOfVar π var with
      | some v =>
        let rv := queriedRedVerts π acc
        let cb := cleanBlocksAbove P rv v
        if hcb : isOnPath P v = true ∧ cb.Nonempty then some ⟨rv.card, cb.max' hcb.2, v, rv⟩
        else next
      | none => next
termination_by i.val
decreasing_by exact branchNext_lt _ _ _

private noncomputable def nthRedStep (D : StoneDAG r) (π : StoneEmb r) (σ : StoneV r → Bool)
    (tStep : ℕ) (i : Fin D.size) (acc : TraceLog r) :
    Option (Finset (XorDagVertex r) × XorDagVertex r) :=
  if stopPred D π i acc then none
  else match D.step i with
    | .leaf _ => none
    | .branch var zero one =>
      let next := nthRedStep D π σ tStep (branchNext (D := D) (σ var) zero one) (var :: acc)
      match redVertOfVar π var with
      | some v => if (queriedRedVerts π acc).card = tStep then some (queriedRedVerts π acc, v)
                  else next
      | none => next
termination_by i.val
decreasing_by exact branchNext_lt _ _ _

private theorem mem_cleanBlocksAbove_iff {P : XorPath r} {rv : Finset (XorDagVertex r)}
    {v : XorDagVertex r} {j : ℕ} :
    j ∈ cleanBlocksAbove P rv v ↔ j < 2 ^ (r - 2) ∧ blockOfVertex r v < j ∧
      (∀ u ∈ rv, isOnPath P u = true → j < blockOfVertex r u) ∧
      (∀ u ∈ rv, blockOfVertex r u ≠ j) := by
  simp only [cleanBlocksAbove, Finset.mem_filter, Finset.mem_range, Finset.lt_min'_iff,
    Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp]
  grind

private theorem clean_block_lt_of_firstJumpTrace_none {D : StoneDAG r} {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (i : Fin D.size) (acc : TraceLog r)
    (hjmp : firstJumpTrace D π P ρ i acc = none) {j : ℕ} (hj : j < 2 ^ (r - 2))
    (hclean : ∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2,
      blockOfVertex r u ≠ j)
    (hpre : ∀ u ∈ queriedRedVerts π acc, isOnPath P u = true → j < blockOfVertex r u) :
    ∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2,
      isOnPath P u = true → j < blockOfVertex r u := by
  refine Fin.strong_induction_on (fun i ih acc hjmp hclean hpre => ?_) i acc hjmp hclean hpre
  rw [tracePrefix] at hclean ⊢
  rw [firstJumpTrace] at hjmp
  split_ifs at hclean hjmp ⊢ with hstop
  · exact hpre
  · cases hst : D.step i with
    | leaf _ => exact hpre
    | branch var z o =>
      simp only [hst] at hclean hjmp ⊢
      have hsub := queriedRedVerts_mono π (tracePrefix_acc_subset D (stopPred D π)
        (stoneAssign π P ρ) (branchNext (D := D) (stoneAssign π P ρ var) z o) (var :: acc))
      cases hsv : redVertOfVar π var with
      | none =>
        exact ih _ (branchNext_lt _ z o) _ (by simpa [hsv] using hjmp) hclean
          (by simpa [queriedRedVerts_insert, hsv] using hpre)
      | some v =>
        simp only [hsv] at hjmp
        split_ifs at hjmp with hcb
        refine ih _ (branchNext_lt _ z o) _ hjmp hclean fun w hw hwon => ?_
        rcases Finset.mem_insert.1 (by rwa [queriedRedVerts_insert, hsv] at hw) with rfl | hw
        · by_contra hle
          exact hcb ⟨hwon, j, mem_cleanBlocksAbove_iff.2 ⟨hj,
            lt_of_le_of_ne (not_lt.1 hle) (hclean w (hsub (by simp [queriedRedVerts_insert, hsv]))),
            hpre, fun w' hw' => hclean w' (hsub (by simp [queriedRedVerts_insert, hsv, hw']))⟩⟩
        · exact hpre w hw hwon

/-- If `firstJumpTrace` returns `none`, every queried red vertex in block `≤ 28 * 2 ^ (r - 7)`
lies off `P`. -/
theorem not_isOnPath_of_firstJumpTrace_none (hr10 : 10 ≤ r) {D : StoneDAG r}
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r}
    (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    ∀ v ∈ queriedRedVerts π (stoneTrace D π P ρ).2, blockOfVertex r v ≤ 28 * 2 ^ (r - 7) →
      isOnPath P v = false := fun v hv hle => by
  by_contra htrue
  have hcards := (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).2
  have hB := two_pow_sub_two_eq hr10
  have h1 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
  have hico := Nat.card_Ico (blockOfVertex r v + 1) (2 ^ (r - 2))
  obtain ⟨j, hj_int, hj_not⟩ : ∃ j ∈ Finset.Ico (blockOfVertex r v + 1) (2 ^ (r - 2)),
      j ∉ (queriedRedVerts π (stoneTrace D π P ρ).2).image (blockOfVertex r) := by finset_card
  exact absurd (clean_block_lt_of_firstJumpTrace_none D.start [] hnone (Finset.mem_Ico.1 hj_int).2
    (fun u hu heq => hj_not (Finset.mem_image.2 ⟨u, hu, heq⟩)) (by simp)
    v hv (Bool.eq_true_of_not_eq_false htrue))
    (not_lt_of_ge (Nat.le_of_succ_le (Finset.mem_Ico.1 hj_int).1))

private theorem isOnPath_shiftBlock_eq_of_mem_rv {P : XorPath r} {jStar : ℕ} {δ : GridCol r}
    {wTarget : XorDagVertex r} {rvBefore : Finset (XorDagVertex r)}
    (hjcb : jStar ∈ cleanBlocksAbove P rvBefore wTarget)
    (hq : ∀ u ∈ rvBefore, blockOfVertex r u < jStar → isOnPath (shiftBlock P jStar δ) u = false)
    {u : XorDagVertex r} (hu : u ∈ rvBefore) :
    isOnPath (shiftBlock P jStar δ) u = isOnPath P u :=
  let ⟨_, _, hjgt, hne⟩ := mem_cleanBlocksAbove_iff.1 hjcb
  (lt_or_gt_of_ne (hne u hu)).elim
    (fun hlt => match hpv : isOnPath P u with
      | false => hq u hu hlt
      | true => absurd (hjgt u hu hpv) (not_lt_of_gt hlt))
    isOnPath_shiftBlock_gt

private theorem not_mem_queriedRedVerts_of_readOnce {D : StoneDAG r} (hro : D.IsReadOnce)
    {π : StoneEmb r} {i : Fin D.size} {acc : TraceLog r} {var : StoneV r} {zero one : Fin i.val}
    {v : XorDagVertex r} (hpre : PrefixPath D D.start i acc.reverse)
    (hst : D.step i = .branch var zero one) (hv_eq : redVertOfVar π var = some v) :
    v ∉ queriedRedVerts π acc := fun hmem => by
  obtain ⟨svars, hsvars⟩ := D.exists_path_from (branchNext (D := D) false zero one)
  exact PrefixPath.not_isLiveVar hro hpre
    (List.mem_reverse.2 ((mem_queriedRedVerts_iff π acc v).1 hmem))
    ⟨_ :: svars, path_branch false ((redVertOfVar_eq_some_iff π).1 hv_eq ▸ hst) hsvars,
      List.mem_cons_self⟩

private def FirstJumpProp (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (w : JumpWitness r) (i : Fin D.size) (acc : TraceLog r) : Prop :=
  (w.tStep < 2 * 2 ^ (r - 7) ∧ w.rvBefore.card = w.tStep ∧ isOnPath P w.wTarget = true ∧
   w.jStar ∈ cleanBlocksAbove P w.rvBefore w.wTarget ∧
   ∀ j ∈ cleanBlocksAbove P w.rvBefore w.wTarget, j ≤ w.jStar) ∧
  queriedRedVerts π acc ⊆ w.rvBefore ∧
  ∀ δ : GridCol r,
    (∀ u ∈ w.rvBefore, blockOfVertex r u < w.jStar →
      isOnPath (shiftBlock P w.jStar δ) u = false) →
    isOnPath (shiftBlock P w.jStar δ) w.wTarget = false →
    nthRedStep D π (stoneAssign π (shiftBlock P w.jStar δ) ρ) w.tStep i acc =
      some (w.rvBefore, w.wTarget)

private theorem firstJumpTrace_props_aux {D : StoneDAG r} (hro : D.IsReadOnce)
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r} {w : JumpWitness r} (i : Fin D.size)
    (acc : TraceLog r) (hrv : (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7))
    (hpre : PrefixPath D D.start i acc.reverse) (hjmp : firstJumpTrace D π P ρ i acc = some w) :
    FirstJumpProp D π P ρ w i acc := by
  refine Fin.strong_induction_on (fun i ih acc hrv hpre hjmp => ?_) i acc hrv hpre hjmp
  rw [firstJumpTrace] at hjmp
  split_ifs at hjmp with hstop
  cases hst : D.step i with
  | leaf _ => simp [hst] at hjmp
  | branch var z o =>
    simp only [hst] at hjmp
    have hrv_lt := lt_of_le_of_ne hrv fun h => hstop ((stopPred_eq_true_iff ..).2 (Or.inr h))
    have hih := ih _ (branchNext_lt (stoneAssign π P ρ var) z o) (var :: acc)
      ((card_queriedRedVerts_cons_le π var acc).trans hrv_lt)
      (List.reverse_cons ▸ hpre.snoc_branch _ hst)
    cases hsv : redVertOfVar π var with
    | none =>
      obtain ⟨hinv, hsub, hnth⟩ := hih (by simpa [hsv] using hjmp)
      refine ⟨hinv, (queriedRedVerts_mono π (List.subset_cons_self _ _)).trans hsub,
        fun δ hq hw => ?_⟩
      rw [nthRedStep]
      simp only [hstop, Bool.false_eq_true, ↓reduceIte, hst, hsv,
        stoneAssign_eq_of_redVertOfVar_none π _ P ρ hsv, hnth δ hq hw]
    | some v =>
      simp only [hsv] at hjmp
      split_ifs at hjmp with hcb
      · cases hjmp
        refine ⟨⟨hrv_lt, rfl, hcb.1, Finset.max'_mem _ hcb.2, fun j => Finset.le_max' _ j⟩,
          subset_rfl, fun _ _ _ => ?_⟩
        rw [nthRedStep]
        simp [hstop, hst, hsv]
      · obtain ⟨hinv, hsub, hnth⟩ := hih hjmp
        have hins : insert v (queriedRedVerts π acc) ⊆ w.rvBefore := by
          simpa only [queriedRedVerts_insert, hsv] using hsub
        obtain rfl := (redVertOfVar_eq_some_iff π).1 hsv
        refine ⟨hinv, (Finset.subset_insert ..).trans hins, fun δ hq hw => ?_⟩
        rw [nthRedStep]
        simpa only [hstop, Bool.false_eq_true, ↓reduceIte, hst, hsv, stoneAssign_inr_image,
          ne_of_lt (hinv.2.1 ▸ (Finset.card_lt_card (Finset.ssubset_insert
            (not_mem_queriedRedVerts_of_readOnce hro hpre hst hsv))).trans_le
            (Finset.card_le_card hins)),
          isOnPath_shiftBlock_eq_of_mem_rv hinv.2.2.2.1 hq
            (hins (Finset.mem_insert_self _ _))] using hnth δ hq hw

open scoped Classical in
private noncomputable def jumpGoodShifts (D : StoneDAG r) (π : StoneEmb r) (ρ : StoneColor r)
    (P : XorPath r) : Finset (GridCol r) :=
  match firstJumpTrace D π P ρ D.start [] with
  | none => ∅
  | some w =>
    Finset.univ.filter fun δ : GridCol r =>
      (∀ u ∈ w.rvBefore, blockOfVertex r u < w.jStar →
        isOnPath (shiftBlock P w.jStar δ) u = false) ∧
      isOnPath (shiftBlock P w.jStar δ) w.wTarget = false

open scoped Classical in
private noncomputable def jumpFiber (D : StoneDAG r) (π : StoneEmb r) (ρ : StoneColor r)
    (P : XorPath r) : Finset (XorPath r) :=
  match firstJumpTrace D π P ρ D.start [] with
  | none => ∅
  | some w => (jumpGoodShifts D π ρ P).image (shiftBlock P w.jStar)

open scoped Classical in
private theorem jumpFiber_card_ge (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) {P : XorPath r} {w : JumpWitness r}
    (hjmp : firstJumpTrace D π P ρ D.start [] = some w) :
    126 * 2 ^ (r - 7) ≤ (jumpFiber D π ρ P).card := by
  obtain ⟨⟨ht, hcard, -, hjcb, -⟩, -⟩ :=
    firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp
  obtain ⟨hjB, hw_lt, _, _⟩ := mem_cleanBlocksAbove_iff.1 hjcb
  rw [show (jumpFiber D π ρ P).card = (jumpGoodShifts D π ρ P).card by
    simpa only [jumpFiber, hjmp] using
      Finset.card_image_of_injective _ (shiftBlock_inj (by omega) P hjB)]
  let bad := (insert w.wTarget (w.rvBefore.filter fun u => blockOfVertex r u < w.jStar)).biUnion
    fun u => Finset.univ.filter fun δ => isOnPath (shiftBlock P w.jStar δ) u = true
  have hsub : Finset.univ \ bad ⊆ jumpGoodShifts D π ρ P := fun δ hδ => by
    simp only [bad, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_filter, true_and, not_exists, not_and, Bool.not_eq_true,
      jumpGoodShifts, hjmp] at hδ ⊢
    exact ⟨fun u hu hlt => hδ u (Or.inr ⟨hu, hlt⟩), hδ _ (Or.inl rfl)⟩
  have hbad : bad.card ≤ w.rvBefore.card + 1 := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun u hu => Finset.card_le_one.2 fun _ h1 _ h2 =>
      isOnPath_grid_lt_inj (by omega) hjB ((Finset.mem_insert.1 hu).elim (· ▸ hw_lt)
        fun h => (Finset.mem_filter.1 h).2)
        (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2).trans <| by
      simpa using (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)
  have hcard_u : (Finset.univ : Finset (GridCol r)).card = 128 * 2 ^ (r - 7) :=
    (Finset.card_univ.trans (Fintype.card_fin _)).trans (two_pow_r_eq hr10)
  finset_card

open scoped Classical in
private theorem jumpFiber_pairwiseDisjoint (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) (tStep : ℕ) :
    ((Finset.univ.filter fun P : XorPath r =>
        (firstJumpTrace D π P ρ D.start []).map JumpWitness.tStep = some tStep :
        Set (XorPath r))).PairwiseDisjoint (jumpFiber D π ρ) := fun P₁ hP₁ P₂ hP₂ hne =>
  Finset.disjoint_left.2 fun Q hQ₁ hQ₂ => hne <| by
    obtain ⟨w₁, hjmp₁, ht₁⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hP₁).2
    obtain ⟨w₂, hjmp₂, ht₂⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hP₂).2
    simp only [jumpFiber, hjmp₁, hjmp₂, jumpGoodShifts, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hQ₁ hQ₂
    obtain ⟨δ₁, ⟨hδ₁_rv, hδ₁_w⟩, rfl⟩ := hQ₁
    obtain ⟨δ₂, ⟨hδ₂_rv, hδ₂_w⟩, hQeq⟩ := hQ₂
    obtain ⟨⟨_, _, hw₁_on, hjcb₁, hjmax₁⟩, _, hnth₁⟩ :=
      firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp₁
    obtain ⟨⟨_, _, hw₂_on, hjcb₂, hjmax₂⟩, _, hnth₂⟩ :=
      firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp₂
    obtain ⟨hrv_eq, hw_eq⟩ := Prod.mk.inj <| Option.some.inj <|
      (hnth₁ δ₁ hδ₁_rv hδ₁_w).symm.trans <| by
        rw [← hQeq, ht₁.trans ht₂.symm, hnth₂ δ₂ hδ₂_rv hδ₂_w]
    have hcb_eq : cleanBlocksAbove P₁ w₁.rvBefore w₁.wTarget =
        cleanBlocksAbove P₂ w₂.rvBefore w₂.wTarget := by
      have hon : ∀ u ∈ w₂.rvBefore, isOnPath P₁ u = isOnPath P₂ u := fun u hu => by
        rw [← isOnPath_shiftBlock_eq_of_mem_rv hjcb₁ hδ₁_rv (hrv_eq ▸ hu), ← hQeq,
          isOnPath_shiftBlock_eq_of_mem_rv hjcb₂ hδ₂_rv hu]
      ext j
      simp only [mem_cleanBlocksAbove_iff, hrv_eq, hw_eq]
      grind
    have hP₂_eq : P₂ = shiftBlock (shiftBlock P₁ w₁.jStar δ₁) w₁.jStar δ₂ := by
      rw [← hQeq, le_antisymm (hjmax₂ _ (hcb_eq ▸ hjcb₁)) (hjmax₁ _ (hcb_eq.symm ▸ hjcb₂)),
        shiftBlock_idem]
    rw [hP₂_eq, ← (isOnPath_grid_lt_inj (by omega) (mem_cleanBlocksAbove_iff.1 hjcb₁).1
      (mem_cleanBlocksAbove_iff.1 hjcb₁).2.1 ((shiftBlock_idem P₁ w₁.jStar δ₁).symm ▸ hw₁_on)
      (hP₂_eq ▸ hw_eq ▸ hw₂_on) : δ₁ = δ₂), shiftBlock_idem]

open scoped Classical in
/-- For fixed `(π, ρ)`, at most a `1/63` fraction of all `XorPath r` trigger a first jump. -/
theorem jumpHit_card_le (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) :
    (Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D π P ρ D.start []).isSome).card * 63 ≤ Fintype.card (XorPath r) := by
  let T := 2 * 2 ^ (r - 7)
  let slice (t : ℕ) := Finset.univ.filter fun P : XorPath r =>
    (firstJumpTrace D π P ρ D.start []).map JumpWitness.tStep = some t
  refine Nat.le_of_mul_le_mul_right (c := T) ?_ (by positivity)
  calc _ = (Finset.univ.filter fun P : XorPath r =>
        (firstJumpTrace D π P ρ D.start []).isSome).card * (126 * 2 ^ (r - 7)) := by
        rw [mul_assoc, show 63 * T = 126 * 2 ^ (r - 7) by omega]
    _ ≤ (∑ t ∈ Finset.range T, (slice t).card) * (126 * 2 ^ (r - 7)) :=
        Nat.mul_le_mul_right _ <| (Finset.card_le_card fun P hP => by
          obtain ⟨w, hjmp⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hP).2
          exact Finset.mem_biUnion.2 ⟨w.tStep, Finset.mem_range.2
            (firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp).1.1,
            by simp [slice, hjmp]⟩).trans Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range T, Fintype.card (XorPath r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun t _ => (Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          jumpFiber_card_ge hr10 hro π ρ
            (Option.map_eq_some_iff.1 (Finset.mem_filter.1 hP).2).choose_spec.1).trans
          ((Finset.card_biUnion (jumpFiber_pairwiseDisjoint hr10 hro π ρ t)).symm.trans_le
            (Finset.card_le_univ _))
    _ = Fintype.card (XorPath r) * T := by simp [mul_comm]

end StoneTraces

end Cslib.Logic.PL.Regular.Internal
