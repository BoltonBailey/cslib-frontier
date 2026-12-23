/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts

/-!
# Descriptor endpoints from stored data

`Desc.encodedEndpoint` computes the endpoint of the term of a descriptor on natural-number
representatives, from the stored task, environment and cursor. An exact descriptor follows an
outgoing base port. A recursive descriptor asks a lookup for the positions of the ports of its
child rows: a product checks the midpoint between its two lookups, and a copy enters through its
source symbol and completes through its target symbol. Every kind uses the same source and
terminal tests.

## Main definitions

* `PortSystem.PositionReadAgrees`: a lookup reads the positions of the ports of a port system at
  budgets below the caller's budget by at least the slack.
* `Desc.lineEndpoint`: the endpoint of the line of a descriptor, before the terminal test.
* `Desc.encodedEndpoint`: the endpoint of the term of a descriptor.

## Main results

* `Desc.encodedEndpoint_lt`: the stored endpoints are below `P` when the base ports and the
  lookups are.
* `Desc.encodedEndpoint_eq_pos`: the stored endpoint is the endpoint `Desc.pos` of the term,
  including rejection, when the base ports and the lookup agree with the port system.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability NormalizedMoments

/-- The vertex of the next stage with the parent `v` and the symbol `j`, on natural numbers, if it
is below `P`. -/
@[expose] def childNat (m P v : ℕ) (j : Fin (m + 1)) : Option ℕ :=
  if v * (m + 1) + j.val < P then some (v * (m + 1) + j.val) else none

/-- Appending a symbol on natural numbers agrees with the field operation, including the
out-of-range case. -/
theorem child_map_val {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    (j : Fin (HP.m + 1)) (y : ZMod P) :
    (HierarchyBase.child HP j y).map ZMod.val = childNat HP.m P y.val j := by
  unfold HierarchyBase.child childNat
  split_ifs with h
  · simp only [Option.map_some, ZMod.val_natCast_of_lt h]
  · rfl

/-- A natural-number lookup reads the positions of the ports of the rows of a port system, at
budgets below the caller's budget `M` by at least the slack `d`. -/
abbrev PortSystem.PositionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP}
    (Q : PortSystem P B N) (M d : ℕ) (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    clock + d ≤ M →
      lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
        (Q.pos task clock env z port).map ZMod.val

namespace Desc

variable {m : ℕ}

/-- The endpoint of the line of a descriptor at the cursor `x`, before the terminal test, given
the visit data of the descriptor. An exact line follows the outgoing base port `port`. The other
lines ask `lookup` for the ports of their child rows at the visit's budget and environment. -/
@[expose] def lineEndpoint (D : Desc m) (port : ℕ → ℕ → Option ℕ)
    (τ : RowTaskData m) (rounds N d P : ℕ) (lookup : RowCallData m → ℕ → Option ℕ)
    (visit : DescVisitData) (x : ℕ) : Option ℕ :=
  let k := D.exponent τ.frame.a d
  let call (task : RowTaskData m) (q : ℕ) : RowCallData m :=
    ⟨task, visit.tableBudget, visit.environment, q⟩
  match D.kind with
  | .exact =>
    if D.right % N = 0 ∧ visit.tableBudget ≠ 0 then
      (port x (D.left % N)).filter (τ.frame.exactTarget P m k visit.environment)
    else none
  | .product =>
    (τ.resolveLeft rounds).bind fun left =>
      ((lookup (call left (D.left % N)) x).filter
        ((call left (D.left % N)).acceptsMidpoint P)).bind
        (lookup (call (τ.right k) (D.right % N)))
  | .copy i j =>
    if D.right % N = 0 ∧ x % (m + 1) = i.val then
      (lookup (call (τ.copy P k i j) (D.left % N)) (x / (m + 1))).bind fun u => childNat m P u j
    else none
  | kind =>
    (kind.firstRowTask τ rounds P k).bind fun task =>
      if D.right % N = 0 then lookup (call task (D.left % N)) x else none

/-- The endpoint of the term of a descriptor at the cursor `x`: the descriptor and its source pass
the tests of the visit prelude, and the endpoint of its line passes the terminal test in the
original environment. -/
@[expose] noncomputable def encodedEndpoint (D : Desc m) (port : ℕ → ℕ → Option ℕ)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) : Option ℕ :=
  (D.visitPrelude p τ M d P σ x).bind fun visit =>
    (D.lineEndpoint port τ rounds N d P lookup visit x).filter
      (τ.frame.terminalFits P m visit.terminalExponent visit.word σ)

/-- The encoded endpoints are below `P` when the base ports and the lookups are. -/
theorem encodedEndpoint_lt {D : Desc m} {port : ℕ → ℕ → Option ℕ} {p : EstimatorParams}
    {τ : RowTaskData m} {rounds N M d P : ℕ} [NeZero N] {σ : EnvData 3}
    {lookup : RowCallData m → ℕ → Option ℕ} {x y : ℕ}
    (hport : ∀ q y, q < N → port x q = some y → y < P)
    (hlook : ∀ r x y, lookup r x = some y → y < P)
    (h : D.encodedEndpoint port p τ rounds N M d P σ lookup x = some y) : y < P := by
  obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
  unfold Desc.lineEndpoint at h
  split at h
  · split_ifs at h
    exact hport _ _ (Nat.mod_lt _ (NeZero.pos N)) (Option.filter_eq_some_iff.mp h).1
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact hlook _ _ _ h
  · split_ifs at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    unfold childNat at h
    split_ifs at h with hlt
    cases h
    exact hlt
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    exact hlook _ _ _ h

section Agreement

/-- Filtering the values of an optional field element by a test on natural numbers is filtering
by the predicate that the test decides. -/
private theorem map_val_filter {P : ℕ} (o : Option (ZMod P)) (f : ℕ → Bool) (q : ZMod P → Prop)
    [DecidablePred q] (h : ∀ y, f y.val = true ↔ q y) :
    (o.map ZMod.val).filter f = (o.filter fun y => decide (q y)).map ZMod.val := by
  cases o with
  | none => rfl
  | some y =>
    by_cases hy : q y
    · simp only [Option.map_some, Option.filter_some, (h y).mpr hy, decide_eq_true_eq, hy,
        ↓reduceIte]
    · simp only [Option.map_some, Option.filter_some, Bool.eq_false_iff.mpr (hy ∘ (h y).mp),
        decide_eq_true_eq, hy, Bool.false_eq_true, ↓reduceIte, Option.map_none]

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {N : ℕ} [NeZero N]
  (Q : PortSystem P B N) {port : ℕ → ℕ → Option ℕ}
  (hbase : ∀ x q, (Q.base x q).map ZMod.val = port x.val q.val)
  (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
  {lookup : RowCallData HP.m → ℕ → Option ℕ}

include hbase in
/-- At a visit at budget `c` and environment `σ`, the endpoint of the line of a descriptor is the
endpoint of its term there, when the lookup reads the positions of the port system at `c` and
`σ`. -/
theorem lineEndpoint_eq_termPt (b c d : ℕ) (w : List (Letter 3)) (σ : Environment P 3)
    (hchild : ∀ (task : RowTask P HP) (q : Fin N) (z : ZMod P),
      lookup ⟨.ofTask task, c, ofEnv σ, q.val⟩ z.val = (Q.pos task c σ z q).map ZMod.val)
    (x : ZMod P) :
    D.lineEndpoint port (.ofTask τ) HP.k N d P lookup ⟨b, c, w, ofEnv σ⟩ x.val =
      (Q.termPt τ (D.line τ.frame.a d) c σ x (D.ports N)).map ZMod.val := by
  classical
  have hleft : (D.ports N).1.val = D.left % N := rfl
  have hright : (D.ports N).2.val = D.right % N := rfl
  have hsingle (task : RowTask P HP) :
      (if (D.ports N).2 = 0 then lookup ⟨.ofTask task, c, ofEnv σ, (D.ports N).1⟩ x.val else none) =
        (PortSystem.single (Q.pos task c σ x) (D.ports N)).map ZMod.val := by
    by_cases hz : (D.ports N).2 = 0 <;> simp [PortSystem.single, hz, hchild]
  have hscale : (RowTaskData.ofTask τ).frame.a = τ.frame.a := rfl
  have hfirst (κ : DescKind (Fin (HP.m + 1))) :=
    DescKind.firstRowTask_ofTask κ τ (D.exponent τ.frame.a d) (P := P)
  cases hk : D.kind <;>
    simp only [lineEndpoint, hk, hscale, hfirst, Desc.line, DescKind.line, PortSystem.termPt,
      PortSystem.linePt, ← RowTaskData.ofTask_resolveLeft, ← RowTaskData.ofTask_copy,
      Option.map_some, Option.bind_some, ← hleft, ← hright, Fin.val_eq_zero_iff]
  case prep => by_cases hprep : τ.masked <;> simp [hprep, hsingle]
  case direct | neg => exact hsingle _
  case exact =>
    by_cases hz : (D.ports N).2 = 0 <;> by_cases hc0 : c = 0 <;>
      simp only [hz, hc0, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_self,
        and_true, ↓reduceIte, PortSystem.single, Option.filter_none, Option.map_none]
    rw [← hbase]
    exact map_val_filter _ _ _ (RowFrameData.exactTarget_ofFrame (HP := HP) τ.frame
      (D.exponent τ.frame.a d) σ)
  case product =>
    cases hl : τ.leftKind with
    | none => rfl
    | some κ =>
      rw [Option.map_some, Option.map_some, Option.bind_some, hchild, map_val_filter _ _ _
        fun z => RowCallData.acceptsMidpoint_of_left τ κ σ z c _, Option.map_bind, Option.bind_map]
      congr 1
      funext z
      simpa only [Function.comp_apply, ← RowTaskData.ofTask_right] using
        hchild (τ.right (D.exponent τ.frame.a d)) (D.ports N).2 z
  case copy i j =>
    have hx : x.val % (HP.m + 1) = i.val ↔ HierarchyBase.symbol HP x = i :=
      ⟨fun h => Fin.ext h, congrArg Fin.val⟩
    have hu := hchild (τ.copy (D.exponent τ.frame.a d) i j) (D.ports N).1
      (HierarchyBase.parent HP x)
    rw [parent_val] at hu
    by_cases hz : (D.ports N).2 = 0 <;> by_cases hs : HierarchyBase.symbol HP x = i <;>
      simp [hz, hs, hx, hu, PortSystem.single, Option.map_bind, Option.bind_map, child_map_val]

include hbase in
/-- **The stored endpoint of a descriptor** is the endpoint of its term, including rejection,
when the base ports and the lookup agree with the port system. -/
theorem encodedEndpoint_eq_pos {M d : ℕ} (hlookup : Q.PositionReadAgrees M d lookup)
    (σ : Environment P 3) (x : ZMod P) :
    D.encodedEndpoint port p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  classical
  rw [encodedEndpoint, D.visitPrelude_ofTask, Desc.pos]
  split_ifs with h
  · rw [Option.bind_some, D.lineEndpoint_eq_termPt Q hbase τ _ _ d _ _
      (fun task q z => hlookup task _ _ q z h.1.budget_add_slack_le)]
    exact map_val_filter _ _ _ (RowFrameData.terminalFits_ofFrame (HP := HP) τ.frame
      (D.kind.mask τ.frame) (wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word) σ)
  · rfl

end Agreement

end Desc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
