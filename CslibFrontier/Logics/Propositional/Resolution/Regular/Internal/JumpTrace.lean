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
import Mathlib.Tactic.Ring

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
    (b : Bool) (zero one : Fin i.val) : (branchNext (D := D) b zero one).val < i.val := by
  cases b
  · exact zero.isLt
  · exact one.isLt

/-- Two assignments agreeing on all live variables at `u` yield the same `evalFrom u`. -/
theorem evalFrom_eq_of_eq_on_live (D : DecisionDAG V α) {u : Fin D.size} {σ τ : V → Bool}
    (h : ∀ v, isLiveVar D u v → σ v = τ v) : D.evalFrom u σ = D.evalFrom u τ := by
  induction u using Fin.strong_induction_on with
  | _ u ih =>
    cases hs : D.step u with
    | leaf a => simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hs]
    | branch v z o =>
      simp only [DecisionDAG.evalFrom, decisionDAGEval_branch _ hs]
      obtain ⟨vs, hvs⟩ := D.exists_path_from ⟨z.val, Nat.lt_trans z.isLt u.isLt⟩
      rw [h v ⟨v :: vs, .branch_zero hs hvs, List.mem_cons_self⟩]
      cases τ v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ z.isLt fun w ⟨ws, hws, hw⟩ =>
          h w ⟨v :: ws, .branch_zero hs hws, List.mem_cons_of_mem _ hw⟩
      · simp only [↓reduceIte]
        exact ih _ o.isLt fun w ⟨ws, hws, hw⟩ =>
          h w ⟨v :: ws, .branch_one hs hws, List.mem_cons_of_mem _ hw⟩

/-- Directed prefix path from node `i` to node `j` recording the queried variables in order. -/
inductive PrefixPath (D : DecisionDAG V α) : Fin D.size → Fin D.size → List V → Prop
  | refl (i : Fin D.size) : PrefixPath D i i []
  | step_zero {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ j vs → PrefixPath D i j (v :: vs)
  | step_one {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ j vs → PrefixPath D i j (v :: vs)

private theorem PrefixPath.append_path {D : DecisionDAG V α} {i u : Fin D.size}
    {pvars svars : List V} (hp : PrefixPath D i u pvars) (hs : D.Path u svars) :
    D.Path i (pvars ++ svars) := by
  induction hp with
  | refl _ => exact hs
  | step_zero h _ ih => exact .branch_zero h (ih hs)
  | step_one h _ ih => exact .branch_one h (ih hs)

private theorem PrefixPath.snoc_branch {D : DecisionDAG V α} {i j : Fin D.size} {pvars : List V}
    {v : V} {zero one : Fin j.val} (b : Bool) (hp : PrefixPath D i j pvars)
    (hj : D.step j = .branch v zero one) :
    PrefixPath D i (branchNext (D := D) b zero one) (pvars ++ [v]) := by
  induction hp with
  | refl _ =>
    cases b
    · exact .step_zero hj (.refl _)
    · exact .step_one hj (.refl _)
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

private theorem tracePrefix_stop (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    (σ : V → Bool) {i : Fin D.size} {acc : List V} (h : stop i acc = true) :
    tracePrefix D stop σ i acc = (i, acc) := by
  rw [tracePrefix]
  simp only [h, ↓reduceIte]

private theorem tracePrefix_leaf (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    (σ : V → Bool) {i : Fin D.size} {acc : List V} {a : α} (hsf : stop i acc = false)
    (hst : D.step i = .leaf a) : tracePrefix D stop σ i acc = (i, acc) := by
  rw [tracePrefix]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]

private theorem tracePrefix_branch (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    (σ : V → Bool) {i : Fin D.size} {acc : List V} {v : V} {zero one : Fin i.val}
    (hsf : stop i acc = false) (hst : D.step i = .branch v zero one) :
    tracePrefix D stop σ i acc =
      tracePrefix D stop σ (branchNext (D := D) (σ v) zero one) (v :: acc) := by
  conv_lhs => rw [tracePrefix]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]

/-- Structural specification of `tracePrefix`: returns a prefix path, evaluation preservation under
assignments agreeing on the traced suffix, and the stopping/leaf termination condition. -/
theorem tracePrefix_spec (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool) (σ : V → Bool)
    (i : Fin D.size) (acc : List V) :
    let u := (tracePrefix D stop σ i acc).1
    let res := (tracePrefix D stop σ i acc).2
    ∃ suff : List V, res = suff.reverse ++ acc ∧ PrefixPath D i u suff ∧
      (∀ τ : V → Bool, (∀ v ∈ suff, τ v = σ v) → D.evalFrom i τ = D.evalFrom u τ) ∧
      (stop u res = true ∨ ∃ a, D.step u = .leaf a) := by
  dsimp only
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    cases hstop : stop i acc
    · cases hst : D.step i with
      | leaf a =>
        rw [tracePrefix_leaf D stop σ hstop hst]
        exact ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inr ⟨a, hst⟩⟩
      | branch v z o =>
        rw [tracePrefix_branch D stop σ hstop hst]
        obtain ⟨suff, hres, hp, heval, hterm⟩ :=
          ih (branchNext (D := D) (σ v) z o) (branchNext_lt _ z o) (v :: acc)
        refine ⟨v :: suff, by simp [hres], ?_, fun τ hτ => ?_, hterm⟩
        · cases hσ : σ v <;> simp only [hσ, branchNext, Bool.false_eq_true, ↓reduceIte] at hp
          · exact .step_zero hst hp
          · exact .step_one hst hp
        · have hev : D.evalFrom i τ = D.evalFrom (branchNext (D := D) (σ v) z o) τ := by
            rw [DecisionDAG.evalFrom, decisionDAGEval_branch _ hst, hτ v List.mem_cons_self]
            cases σ v <;> rfl
          rw [hev]
          exact heval τ fun w hw => hτ w (List.mem_cons_of_mem _ hw)
    · rw [tracePrefix_stop D stop σ hstop]
      exact ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inl hstop⟩

private theorem tracePrefix_acc_subset (D : DecisionDAG V α) (stop : Fin D.size → List V → Bool)
    (σ : V → Bool) (i : Fin D.size) (acc : List V) : acc ⊆ (tracePrefix D stop σ i acc).2 := by
  obtain ⟨_, hres, -, -⟩ := tracePrefix_spec D stop σ i acc
  exact fun _ hx => hres ▸ List.mem_append_right _ hx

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
  classical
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
  have hne : (Finset.univ \ UsedBits D u v).Nonempty := ⟨j₀, by
    simp only [Finset.mem_sdiff, Finset.mem_univ, UsedBits, Finset.mem_filter, true_and]
    exact PrefixPath.not_isLiveVar hro hp hj₀⟩
  have hmin : unusedBit D u v ∈ Finset.univ \ UsedBits D u v := by
    simp only [unusedBit, hne, ↓reduceDIte]
    exact Finset.min'_mem _ hne
  simpa only [Finset.mem_sdiff, Finset.mem_univ, UsedBits, Finset.mem_filter, true_and] using hmin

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
  classical
  simp only [touchedLayer1, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_touchedLayer1_cons_le (var : StoneV r) (acc : TraceLog r) :
    (touchedLayer1 (var :: acc)).card ≤ (touchedLayer1 acc).card + 1 := by
  let target : Finset (GridCol r) := match var with
    | .inl (.grid ⟨1, _⟩ x, _) => insert x (touchedLayer1 acc)
    | _ => touchedLayer1 acc
  have hsub : touchedLayer1 (var :: acc) ⊆ target := fun y hy => by
    obtain ⟨hl1, j, hmem⟩ := (mem_touchedLayer1_iff (var :: acc) y).1 hy
    rcases List.mem_cons.1 hmem with rfl | hmem
    · simp only [target, Finset.mem_insert, true_or]
    · have hy0 : y ∈ touchedLayer1 acc := (mem_touchedLayer1_iff acc y).2 ⟨hl1, j, hmem⟩
      rcases var with ⟨⟨⟨_ | _ | _, _⟩, _⟩ | ⟨_, _⟩, _⟩ | _ <;> simp [target, hy0]
  refine (Finset.card_le_card hsub).trans ?_
  rcases var with ⟨⟨⟨_ | _ | _, _⟩, _⟩ | ⟨_, _⟩, _⟩ | _ <;> simp [target, Finset.card_insert_le]

open scoped Classical in
/-- Vertices whose stone's red-variable was queried in `acc`. -/
noncomputable def queriedRedVerts (π : StoneEmb r) (acc : TraceLog r) : Finset (XorDagVertex r) :=
  Finset.univ.filter fun v => .inr (π v) ∈ acc

/-- Membership characterization for `queriedRedVerts`. -/
@[simp]
theorem mem_queriedRedVerts_iff (π : StoneEmb r) (acc : TraceLog r) (v : XorDagVertex r) :
    v ∈ queriedRedVerts π acc ↔ .inr (π v) ∈ acc := by
  classical
  simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and]

@[local simp]
private theorem queriedRedVerts_nil (π : StoneEmb r) : queriedRedVerts π [] = ∅ := by
  ext v
  simp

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
  cases h : redVertOfVar π var with
  | none =>
    ext v
    simp only [mem_queriedRedVerts_iff, List.mem_cons]
    refine ⟨fun hm => hm.elim (fun heq => ?_) id, Or.inr⟩
    have := (redVertOfVar_eq_some_iff π).2 heq.symm
    rw [h] at this
    cases this
  | some w =>
    have hw := (redVertOfVar_eq_some_iff π).1 h
    ext v
    simp only [mem_queriedRedVerts_iff, List.mem_cons, Finset.mem_insert, hw, Sum.inr.injEq,
      π.injective.eq_iff, eq_comm]

private theorem queriedRedVerts_mono (π : StoneEmb r) {acc₁ acc₂ : TraceLog r} (h : acc₁ ⊆ acc₂) :
    queriedRedVerts π acc₁ ⊆ queriedRedVerts π acc₂ := fun _ hv =>
  (mem_queriedRedVerts_iff π acc₂ _).2 (h ((mem_queriedRedVerts_iff π acc₁ _).1 hv))

private theorem card_queriedRedVerts_cons_le (π : StoneEmb r) (var : StoneV r) (acc : TraceLog r) :
    (queriedRedVerts π (var :: acc)).card ≤ (queriedRedVerts π acc).card + 1 := by
  rw [queriedRedVerts_insert]
  cases redVertOfVar π var
  · exact Nat.le_succ _
  · exact Finset.card_insert_le _ _

/-- At termination of `tracePrefix D (stopPred D π)`, neither counter exceeds its stopping
threshold. -/
theorem tracePrefix_stop_card_le (D : StoneDAG r) (π : StoneEmb r) (σ : StoneV r → Bool) :
    let res := (tracePrefix D (stopPred D π) σ D.start []).2
    (touchedLayer1 res).card ≤ 32 * 2 ^ (r - 7) ∧
    (queriedRedVerts π res).card ≤ 2 * 2 ^ (r - 7) := by
  have hind : ∀ (i : Fin D.size) (acc : TraceLog r),
      (touchedLayer1 acc).card ≤ 32 * 2 ^ (r - 7) →
      (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7) →
      (touchedLayer1 (tracePrefix D (stopPred D π) σ i acc).2).card ≤ 32 * 2 ^ (r - 7) ∧
      (queriedRedVerts π (tracePrefix D (stopPred D π) σ i acc).2).card ≤ 2 * 2 ^ (r - 7) := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      intro acc htb hrv
      cases hstop : stopPred D π i acc
      · cases hst : D.step i with
        | leaf _ =>
          rw [tracePrefix_leaf D _ σ hstop hst]
          exact ⟨htb, hrv⟩
        | branch var z o =>
          have hstop' := hstop
          simp only [stopPred, decide_eq_false_iff_not, not_or] at hstop'
          rw [tracePrefix_branch D _ σ hstop hst]
          exact ih _ (branchNext_lt _ z o) (var :: acc)
            ((card_touchedLayer1_cons_le var acc).trans (by omega))
            ((card_queriedRedVerts_cons_le π var acc).trans (by omega))
      · rw [tracePrefix_stop D _ σ hstop]
        exact ⟨htb, hrv⟩
  exact hind D.start [] (by simp [touchedLayer1]) (by simp [queriedRedVerts])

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

private theorem clean_block_lt_of_firstJumpTrace_none {D : StoneDAG r} {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (i : Fin D.size) (acc : TraceLog r)
    (hjmp : firstJumpTrace D π P ρ i acc = none) {j : ℕ} (hj : j < 2 ^ (r - 2))
    (hclean : ∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2,
      blockOfVertex r u ≠ j)
    (hpre : ∀ u ∈ queriedRedVerts π acc, isOnPath P u = true → j < blockOfVertex r u) :
    ∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2,
      isOnPath P u = true → j < blockOfVertex r u := by
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    intro u hu hon
    cases hstop : stopPred D π i acc
    · cases hst : D.step i with
      | leaf _ =>
        rw [tracePrefix_leaf D _ _ hstop hst] at hu
        exact hpre u hu hon
      | branch var zero one =>
        rw [tracePrefix_branch D (stopPred D π) (stoneAssign π P ρ) hstop hst] at hu hclean
        let nxt := branchNext (D := D) (stoneAssign π P ρ var) zero one
        have hsub_step := queriedRedVerts_mono π (tracePrefix_acc_subset D (stopPred D π)
          (stoneAssign π P ρ) nxt (var :: acc))
        rw [firstJumpTrace] at hjmp
        simp only [hstop, Bool.false_eq_true, ↓reduceIte, hst] at hjmp
        have ⟨hpre', hjmp'⟩ :
            (∀ w ∈ queriedRedVerts π (var :: acc), isOnPath P w = true → j < blockOfVertex r w) ∧
            firstJumpTrace D π P ρ nxt (var :: acc) = none := by
          cases hsv : redVertOfVar π var with
          | none =>
            simp only [hsv] at hjmp
            exact ⟨by simpa only [queriedRedVerts_insert, hsv] using hpre, hjmp⟩
          | some v =>
            simp only [hsv] at hjmp
            by_cases hcb : isOnPath P v = true ∧
                (cleanBlocksAbove P (queriedRedVerts π acc) v).Nonempty
            · simp only [hcb, and_self, ↓reduceDIte, reduceCtorEq] at hjmp
            · simp only [hcb, ↓reduceDIte] at hjmp
              refine ⟨?_, hjmp⟩
              simp only [queriedRedVerts_insert, hsv]
              intro w hw hwon
              rcases Finset.mem_insert.1 hw with rfl | hw_acc
              · by_contra hle
                have hne_j := hclean w (hsub_step (by simp [queriedRedVerts_insert, hsv]))
                refine hcb ⟨hwon, ⟨j, ?_⟩⟩
                simp only [cleanBlocksAbove, Finset.mem_filter, Finset.mem_range, hj, true_and]
                refine ⟨by omega, (Finset.lt_min'_iff _ _).2 fun b hb => ?_, fun w' hw' =>
                  hclean w' (hsub_step (by simp [queriedRedVerts_insert, hsv, hw']))⟩
                rcases Finset.mem_insert.1 hb with rfl | hb
                · exact hj
                · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hb
                  exact hpre w' (Finset.mem_filter.1 hw').1 (Finset.mem_filter.1 hw').2
              · exact hpre w hw_acc hwon
        exact ih nxt (branchNext_lt _ zero one) (var :: acc) hjmp' hclean hpre' u hu hon
    · rw [tracePrefix_stop D _ _ hstop] at hu
      exact hpre u hu hon

/-- If `firstJumpTrace` returns `none`, every queried red vertex in block `≤ 28 * 2 ^ (r - 7)`
lies off `P`. -/
theorem not_isOnPath_of_firstJumpTrace_none (hr10 : 10 ≤ r) {D : StoneDAG r}
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r}
    (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    ∀ v ∈ queriedRedVerts π (stoneTrace D π P ρ).2, blockOfVertex r v ≤ 28 * 2 ^ (r - 7) →
      isOnPath P v = false := by
  intro v hv hle
  by_contra htrue
  have hon : isOnPath P v = true := Bool.eq_true_of_not_eq_false htrue
  have hcards := (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).2
  change (queriedRedVerts π (stoneTrace D π P ρ).2).card ≤ 2 * 2 ^ (r - 7) at hcards
  let blocks := (queriedRedVerts π (stoneTrace D π P ρ).2).image (blockOfVertex r)
  have hgt : blocks.card < (Finset.Ico (blockOfVertex r v + 1) (2 ^ (r - 2))).card := by
    have h1 : blocks.card ≤ (queriedRedVerts π (stoneTrace D π P ρ).2).card := Finset.card_image_le
    have h2 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
    have h3 : (Finset.Ico (blockOfVertex r v + 1) (2 ^ (r - 2))).card =
        2 ^ (r - 2) - (blockOfVertex r v + 1) := Nat.card_Ico _ _
    have hB := two_pow_sub_two_eq hr10
    omega
  obtain ⟨j, hj_int, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt
  simp only [Finset.mem_Ico] at hj_int
  have hlt_j : j < blockOfVertex r v := clean_block_lt_of_firstJumpTrace_none D.start [] hnone
    hj_int.2 (fun u hu heq => hj_not (Finset.mem_image.2 ⟨u, hu, heq⟩))
    (fun u hu => by simp at hu) v hv hon
  omega

private theorem isOnPath_shiftBlock_eq_of_mem_rv {P : XorPath r} {jStar : ℕ} {δ : GridCol r}
    {wTarget : XorDagVertex r} {rvBefore : Finset (XorDagVertex r)}
    (hjcb : jStar ∈ cleanBlocksAbove P rvBefore wTarget)
    (hjgt : ∀ u ∈ rvBefore, isOnPath P u = true → jStar < blockOfVertex r u)
    (hq : ∀ u ∈ rvBefore, blockOfVertex r u < jStar → isOnPath (shiftBlock P jStar δ) u = false)
    {u : XorDagVertex r} (hu : u ∈ rvBefore) :
    isOnPath (shiftBlock P jStar δ) u = isOnPath P u := by
  have hne_j : blockOfVertex r u ≠ jStar := by
    simp only [cleanBlocksAbove, Finset.mem_filter] at hjcb
    exact hjcb.2.2.2 u hu
  rcases lt_trichotomy (blockOfVertex r u) jStar with hlt | heqj | hgt
  · cases hpv : isOnPath P u
    · exact hq u hu hlt
    · have := hjgt u hu hpv
      omega
  · exact absurd heqj hne_j
  · exact isOnPath_shiftBlock_gt hgt

private theorem nthRedStep_of_branch_cont {D : StoneDAG r} {π : StoneEmb r}
    {σ σ' : StoneV r → Bool} {tStep : ℕ} {i : Fin D.size} {acc : TraceLog r}
    {var : StoneV r} {zero one : Fin i.val}
    {res : Option (Finset (XorDagVertex r) × XorDagVertex r)}
    (hsf : stopPred D π i acc = false) (hst : D.step i = .branch var zero one)
    (hval_eq : σ' var = σ var)
    (hne_t : ∀ v, redVertOfVar π var = some v → (queriedRedVerts π acc).card ≠ tStep)
    (hnext : nthRedStep D π σ' tStep (branchNext (D := D) (σ var) zero one) (var :: acc) = res) :
    nthRedStep D π σ' tStep i acc = res := by
  rw [nthRedStep]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst, hval_eq]
  cases hsv : redVertOfVar π var with
  | none => exact hnext
  | some v => simp only [hne_t v hsv, ↓reduceIte, hnext]

private theorem not_mem_queriedRedVerts_of_readOnce {D : StoneDAG r} (hro : D.IsReadOnce)
    {π : StoneEmb r} {i : Fin D.size} {acc : TraceLog r} {var : StoneV r} {zero one : Fin i.val}
    {v : XorDagVertex r} (hpre : PrefixPath D D.start i acc.reverse)
    (hst : D.step i = .branch var zero one) (hv_eq : redVertOfVar π var = some v) :
    v ∉ queriedRedVerts π acc := by
  have hvar := (redVertOfVar_eq_some_iff π).1 hv_eq
  subst hvar
  simp only [mem_queriedRedVerts_iff]
  intro hmem
  obtain ⟨svars, hsvars⟩ := D.exists_path_from ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
  exact (List.nodup_append.1 (hro _ (hpre.append_path (.branch_zero hst hsvars)))).2.2
    (.inr (π v)) (List.mem_reverse.2 hmem) (.inr (π v)) List.mem_cons_self rfl

private def FirstJumpProp (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (w : JumpWitness r) (i : Fin D.size) (acc : TraceLog r) : Prop :=
  w.tStep < 2 * 2 ^ (r - 7) ∧ w.rvBefore.card = w.tStep ∧ isOnPath P w.wTarget = true ∧
  w.jStar ∈ cleanBlocksAbove P w.rvBefore w.wTarget ∧
  (∀ j ∈ cleanBlocksAbove P w.rvBefore w.wTarget, j ≤ w.jStar) ∧
  queriedRedVerts π acc ⊆ w.rvBefore ∧
  (∀ u ∈ w.rvBefore, isOnPath P u = true → w.jStar < blockOfVertex r u) ∧
  ∀ δ : GridCol r,
    (∀ u ∈ w.rvBefore, blockOfVertex r u < w.jStar →
      isOnPath (shiftBlock P w.jStar δ) u = false) →
    isOnPath (shiftBlock P w.jStar δ) w.wTarget = false →
    nthRedStep D π (stoneAssign π (shiftBlock P w.jStar δ) ρ) w.tStep i acc =
      some (w.rvBefore, w.wTarget)

private theorem firstJumpProp_of_cont {D : StoneDAG r} {π : StoneEmb r} {P : XorPath r}
    {ρ : StoneColor r} {w : JumpWitness r} {i : Fin D.size} {acc : TraceLog r}
    {var : StoneV r} {zero one : Fin i.val} (hsf : stopPred D π i acc = false)
    (hst : D.step i = .branch var zero one)
    (hnext : FirstJumpProp D π P ρ w
      (branchNext (D := D) (stoneAssign π P ρ var) zero one) (var :: acc))
    (hvar_ok : ∀ δ : GridCol r,
      queriedRedVerts π (var :: acc) ⊆ w.rvBefore → w.rvBefore.card = w.tStep →
      w.jStar ∈ cleanBlocksAbove P w.rvBefore w.wTarget →
      (∀ u ∈ w.rvBefore, isOnPath P u = true → w.jStar < blockOfVertex r u) →
      (∀ u ∈ w.rvBefore, blockOfVertex r u < w.jStar →
        isOnPath (shiftBlock P w.jStar δ) u = false) →
      stoneAssign π (shiftBlock P w.jStar δ) ρ var = stoneAssign π P ρ var ∧
      ∀ v, redVertOfVar π var = some v → (queriedRedVerts π acc).card ≠ w.tStep) :
    FirstJumpProp D π P ρ w i acc := by
  obtain ⟨ht, hcard, hwon, hjcb, hjmax, hsub, hjgt, hnth⟩ := hnext
  refine ⟨ht, hcard, hwon, hjcb, hjmax,
    (queriedRedVerts_mono π (List.subset_cons_self _ _)).trans hsub, hjgt, fun δ hq hw => ?_⟩
  obtain ⟨hval_eq, hne_t⟩ := hvar_ok δ hsub hcard hjcb hjgt hq
  exact nthRedStep_of_branch_cont hsf hst hval_eq hne_t (hnth δ hq hw)

private theorem firstJumpTrace_props_aux {D : StoneDAG r} (hro : D.IsReadOnce)
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r} {w : JumpWitness r} (i : Fin D.size)
    (acc : TraceLog r) (hrv : (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7))
    (hpre : PrefixPath D D.start i acc.reverse) (hjmp : firstJumpTrace D π P ρ i acc = some w) :
    FirstJumpProp D π P ρ w i acc := by
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    rw [firstJumpTrace] at hjmp
    cases hstop : stopPred D π i acc
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hjmp
      have hrv_lt : (queriedRedVerts π acc).card < 2 * 2 ^ (r - 7) := by
        simp only [stopPred, decide_eq_false_iff_not, not_or] at hstop
        omega
      cases hst : D.step i with
      | leaf _ => simp only [hst, reduceCtorEq] at hjmp
      | branch var zero one =>
        simp only [hst] at hjmp
        let nxt := branchNext (D := D) (stoneAssign π P ρ var) zero one
        have hpre' : PrefixPath D D.start nxt (var :: acc).reverse := by
          rw [List.reverse_cons]
          exact hpre.snoc_branch _ hst
        have hrv' : (queriedRedVerts π (var :: acc)).card ≤ 2 * 2 ^ (r - 7) :=
          (card_queriedRedVerts_cons_le π var acc).trans (by omega)
        cases hsv : redVertOfVar π var with
        | none =>
          simp only [hsv] at hjmp
          exact firstJumpProp_of_cont hstop hst
            (ih nxt (branchNext_lt _ zero one) _ hrv' hpre' hjmp) fun δ _ _ _ _ _ =>
              ⟨stoneAssign_eq_of_redVertOfVar_none π _ P ρ hsv,
                fun _ h => by cases h.symm.trans hsv⟩
        | some v =>
          simp only [hsv] at hjmp
          by_cases hcb : isOnPath P v = true ∧
              (cleanBlocksAbove P (queriedRedVerts π acc) v).Nonempty
          · simp only [hcb, and_self, ↓reduceDIte, Option.some.injEq] at hjmp
            subst hjmp
            have hjmem := Finset.max'_mem _ hcb.2
            exact ⟨hrv_lt, rfl, hcb.1, hjmem, fun j hj => Finset.le_max' _ j hj, subset_rfl,
              fun u hu huon => lt_of_lt_of_le (Finset.mem_filter.1 hjmem).2.2.1
                (Finset.min'_le _ _ (Finset.mem_insert_of_mem
                  (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, huon⟩, rfl⟩))),
              fun _ _ _ => (nthRedStep.eq_def ..).trans
                (by simp only [hstop, Bool.false_eq_true, ↓reduceIte, hst, hsv, eq_self])⟩
          · simp only [hcb, ↓reduceDIte] at hjmp
            refine firstJumpProp_of_cont hstop hst
              (ih nxt (branchNext_lt _ zero one) _ hrv' hpre' hjmp)
              fun δ hsub hcard hjcb hjgt hq => ⟨?_, fun _ _ => ?_⟩
            · rw [(redVertOfVar_eq_some_iff π).1 hsv, stoneAssign_inr_image, stoneAssign_inr_image,
                isOnPath_shiftBlock_eq_of_mem_rv hjcb hjgt hq
                  (hsub (by simp [queriedRedVerts_insert, hsv]))]
            · have hv_notin := not_mem_queriedRedVerts_of_readOnce hro hpre hst hsv
              have hins : insert v (queriedRedVerts π acc) ⊆ w.rvBefore := by
                simpa only [queriedRedVerts_insert, hsv] using hsub
              finset_card
    · simp only [hstop, ↓reduceIte, reduceCtorEq] at hjmp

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

private theorem jumpFiber_card_ge (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) {P : XorPath r} {w : JumpWitness r}
    (hjmp : firstJumpTrace D π P ρ D.start [] = some w) :
    126 * 2 ^ (r - 7) ≤ (jumpFiber D π ρ P).card := by
  classical
  have hr : 0 < r := by omega
  obtain ⟨ht, hcard, -, hjcb, -, -⟩ :=
    firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp
  have hjB : w.jStar < 2 ^ (r - 2) := Finset.mem_range.1 (Finset.mem_filter.1 hjcb).1
  have hw_lt : blockOfVertex r w.wTarget < w.jStar := (Finset.mem_filter.1 hjcb).2.1
  rw [show (jumpFiber D π ρ P).card = (jumpGoodShifts D π ρ P).card by
    simp only [jumpFiber, hjmp]
    exact Finset.card_image_of_injective _ (shiftBlock_inj hr P hjB)]
  let hit : XorDagVertex r → Finset (GridCol r) := fun u =>
    Finset.univ.filter fun δ => isOnPath (shiftBlock P w.jStar δ) u = true
  let badShifts :=
    ((w.rvBefore.filter fun u => blockOfVertex r u < w.jStar).biUnion hit) ∪ hit w.wTarget
  have hgood_cover : Finset.univ ⊆ jumpGoodShifts D π ρ P ∪ badShifts := fun δ _ => by
    by_cases hg : δ ∈ jumpGoodShifts D π ρ P
    · exact Finset.mem_union_left _ hg
    · refine Finset.mem_union_right _ ?_
      simp only [jumpGoodShifts, hjmp, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Bool.not_eq_false] at hg
      by_cases hu : ∀ u ∈ w.rvBefore, blockOfVertex r u < w.jStar →
          isOnPath (shiftBlock P w.jStar δ) u = false
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg hu⟩)
      · push Not at hu
        obtain ⟨u, hu_mem, hu_lt, hu_on⟩ := hu
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨hu_mem, hu_lt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hu_on⟩⟩)
  have hhit_le : ∀ u, blockOfVertex r u < w.jStar → (hit u).card ≤ 1 := fun u hu =>
    Finset.card_le_one.2 fun δ₁ h1 δ₂ h2 =>
      isOnPath_grid_lt_inj hr hjB hu (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hbad_card : badShifts.card ≤ w.rvBefore.card + 1 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (hhit_le _ hw_lt))
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_card_nsmul _ _ 1 fun u hu => hhit_le u (Finset.mem_filter.1 hu).2).trans
      (by simpa using Finset.card_filter_le _ _)
  have hcard_u : (Finset.univ : Finset (GridCol r)).card = 128 * 2 ^ (r - 7) := by
    rw [Finset.card_univ, Fintype.card_fin, two_pow_r_eq hr10]
  finset_card

open scoped Classical in
private theorem jumpFiber_pairwiseDisjoint (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) (tStep : ℕ) :
    ((Finset.univ.filter fun P : XorPath r =>
        (firstJumpTrace D π P ρ D.start []).map JumpWitness.tStep = some tStep :
        Set (XorPath r))).PairwiseDisjoint (jumpFiber D π ρ) := by
  have hr : 0 < r := by omega
  intro P₁ hP₁ P₂ hP₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro Q hQ₁ hQ₂
  apply hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
  obtain ⟨w₁, hjmp₁, ht₁⟩ := Option.map_eq_some_iff.1 hP₁
  obtain ⟨w₂, hjmp₂, ht₂⟩ := Option.map_eq_some_iff.1 hP₂
  simp only [jumpFiber, hjmp₁, hjmp₂, jumpGoodShifts, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hQ₁ hQ₂
  obtain ⟨δ₁, ⟨hδ₁_rv, hδ₁_w⟩, rfl⟩ := hQ₁
  obtain ⟨δ₂, ⟨hδ₂_rv, hδ₂_w⟩, hQeq⟩ := hQ₂
  obtain ⟨_, _, hw₁_on, hjcb₁, hjmax₁, _, hjgt₁, hnth₁⟩ :=
    firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp₁
  obtain ⟨_, _, hw₂_on, hjcb₂, hjmax₂, _, hjgt₂, hnth₂⟩ :=
    firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp₂
  have h2 := hnth₂ δ₂ hδ₂_rv hδ₂_w
  rw [ht₂.trans ht₁.symm, hQeq, hnth₁ δ₁ hδ₁_rv hδ₁_w] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨hrv_eq, hw_eq⟩ := h2
  have hcb_eq : cleanBlocksAbove P₁ w₁.rvBefore w₁.wTarget =
      cleanBlocksAbove P₂ w₂.rvBefore w₂.wTarget := by
    rw [← hrv_eq, ← hw_eq]
    have hfilt : w₁.rvBefore.filter (fun u => isOnPath P₁ u) =
        w₁.rvBefore.filter (fun u => isOnPath P₂ u) := by
      ext u
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hu
      rw [← isOnPath_shiftBlock_eq_of_mem_rv hjcb₁ hjgt₁ hδ₁_rv hu, ← hQeq,
        isOnPath_shiftBlock_eq_of_mem_rv hjcb₂ hjgt₂ hδ₂_rv (hrv_eq ▸ hu)]
    simp only [cleanBlocksAbove, hfilt]
  have hj_eq : w₁.jStar = w₂.jStar :=
    le_antisymm (hjmax₂ w₁.jStar (hcb_eq ▸ hjcb₁)) (hjmax₁ w₂.jStar (hcb_eq.symm ▸ hjcb₂))
  have hjB : w₁.jStar < 2 ^ (r - 2) := Finset.mem_range.1 (Finset.mem_filter.1 hjcb₁).1
  have hw_lt : blockOfVertex r w₁.wTarget < w₁.jStar := (Finset.mem_filter.1 hjcb₁).2.1
  have hP₁_eq : P₁ = shiftBlock (shiftBlock P₁ w₁.jStar δ₁) w₁.jStar δ₁ :=
    (shiftBlock_idem P₁ w₁.jStar δ₁).symm
  have hP₂_eq : P₂ = shiftBlock (shiftBlock P₁ w₁.jStar δ₁) w₁.jStar δ₂ := by
    rw [← hQeq, hj_eq]
    exact (shiftBlock_idem P₂ w₂.jStar δ₂).symm
  have hδ_eq : δ₁ = δ₂ :=
    isOnPath_grid_lt_inj hr hjB hw_lt (hP₁_eq ▸ hw₁_on) (hP₂_eq ▸ hw_eq ▸ hw₂_on)
  rw [hP₁_eq, hP₂_eq, hδ_eq]

open scoped Classical in
/-- For fixed `(π, ρ)`, at most a `1/63` fraction of all `XorPath r` trigger a first jump. -/
theorem jumpHit_card_le (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (π : StoneEmb r) (ρ : StoneColor r) :
    (Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D π P ρ D.start []).isSome).card * 63 ≤ Fintype.card (XorPath r) := by
  let T := 2 * 2 ^ (r - 7)
  let A := Finset.univ.filter fun P : XorPath r => (firstJumpTrace D π P ρ D.start []).isSome
  let slice : ℕ → Finset (XorPath r) := fun tStep =>
    Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D π P ρ D.start []).map JumpWitness.tStep = some tStep
  have hA_sub : A ⊆ (Finset.range T).biUnion slice := fun P hP => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hP
    obtain ⟨w, hjmp⟩ := hP
    obtain ⟨ht, -⟩ := firstJumpTrace_props_aux hro D.start [] (by simp) (.refl _) hjmp
    exact Finset.mem_biUnion.2 ⟨w.tStep, Finset.mem_range.2 ht, by
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, hjmp, Option.map_some]⟩
  have hslice_bound : ∀ tStep ∈ Finset.range T,
      (slice tStep).card * (126 * 2 ^ (r - 7)) ≤ Fintype.card (XorPath r) := fun tStep _ => by
    have hcard_each : ∀ P ∈ slice tStep, 126 * 2 ^ (r - 7) ≤ (jumpFiber D π ρ P).card := fun P hP =>
      let ⟨_, hjmp, _⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hP).2
      jumpFiber_card_ge hr10 hro π ρ hjmp
    have hbi := Finset.card_biUnion (jumpFiber_pairwiseDisjoint hr10 hro π ρ tStep)
    exact (Finset.card_nsmul_le_sum _ _ _ hcard_each).trans
      (hbi.symm.trans_le (Finset.card_le_univ _))
  have hmul : A.card * 63 * (2 * 2 ^ (r - 7)) ≤ Fintype.card (XorPath r) * (2 * 2 ^ (r - 7)) := by
    rw [show A.card * 63 * (2 * 2 ^ (r - 7)) = A.card * (126 * 2 ^ (r - 7)) by ring]
    refine (Nat.mul_le_mul_right _
      ((Finset.card_le_card hA_sub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_card_nsmul _ _ _ hslice_bound).trans_eq
      (by simp [T, mul_comm])
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

end StoneTraces

end Cslib.Logic.PL.Regular.Internal
