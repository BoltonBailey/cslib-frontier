/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BudgetTuples
public import CslibFrontier.Computability.PolyTime.BudgetTuples
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.FlatMapRange

/-!
# The cursor over the children of an active call

An active call of the Boolean tensor contraction recursion of [OpenAI2026ETH] (§D.4.5–§D.4.7,
pp. 62–64) evaluates, for each node `t` of positive multiplicity, each interpolation point `k`,
each exponent tuple `β` of weight below the node's precision and each group `g < r`, one child
network. This file walks these indices with a cursor: the state is `(t, k, β, g)`, and
`cursorNext` advances the group, then the exponents (`Cslib.BudgetTuples.budgetNext`), then the
point, then the node, resetting the inner indices to their first values. The nodes are numbered
`0, …, T - 1`; node `t` has the weights `ws t` and the budget `ps t`.

`cursorList` lists the indices in this order, nested from the node outwards. Under positive counts,
weights and budgets, the walk from `cursorStart` follows it: the list starts at `cursorStart`
(`head?_cursorList`), each entry is followed by its successor (`isChain_cursorList`) and the last
one has none (`cursorNext_getLast?`). `cursorList_walk` states this by index, in the form a loop
over counted children consumes. One step reads only the current node's weights and budget and the
next node's number of modes (`cursorNext_eq_cursorStep`), and it is polynomial-time
(`computableInPolyTime_cursorStep`), so the children are enumerated with polynomial delay.

**Accumulating.** `absorbAt` folds a child's value into the accumulator of the call: it multiplies
it into the product over the groups, adds the product to the sum over the exponent tuples after the
last group, and stores the sum after the last tuple. Along `cursorList` this stores, for each node
and point in order, the sum over the tuples of the products over the groups (`runAcc_cursorList`),
seen through any map to a commutative semiring that respects the operations, such as the value of
a coefficient list. With the weights listed along the modes, that sum is the sum over the mode
budget of the right side of (D.16) (`sumAt_eq_sum_filter`).

## Main definitions

* `Cslib.Circuits.Frontier.ChildCursor.cursorList`: the indices `(t, k, β, g)` in order.
* `Cslib.Circuits.Frontier.ChildCursor.cursorStart`,
  `Cslib.Circuits.Frontier.ChildCursor.cursorNext`: the cursor.
* `Cslib.Circuits.Frontier.ChildCursor.cursorStep`,
  `Cslib.Circuits.Frontier.ChildCursor.StepInput`,
  `Cslib.Circuits.Frontier.ChildCursor.encStepInput`: one step from the data of the nodes, its
  input record, and its input encoding.
* `Cslib.Circuits.Frontier.ChildCursor.Acc`, `Cslib.Circuits.Frontier.ChildCursor.encAcc`,
  `Cslib.Circuits.Frontier.ChildCursor.absorbAt`, `Cslib.Circuits.Frontier.ChildCursor.runAcc`,
  `Cslib.Circuits.Frontier.ChildCursor.sumAt`: the accumulator of a call, its encoding, and the
  stored values.

## Main results

* `Cslib.Circuits.Frontier.ChildCursor.head?_cursorList`,
  `Cslib.Circuits.Frontier.ChildCursor.isChain_cursorList`,
  `Cslib.Circuits.Frontier.ChildCursor.cursorNext_getLast?`,
  `Cslib.Circuits.Frontier.ChildCursor.cursorList_walk`: the cursor walks the list.
* `Cslib.Circuits.Frontier.ChildCursor.isChain_flatMap`: a chain of nonempty chained blocks.
* `Cslib.Circuits.Frontier.ChildCursor.computableInPolyTime_cursorStep`: polynomial delay.
* `Cslib.Circuits.Frontier.ChildCursor.runAcc_cursorList`,
  `Cslib.Circuits.Frontier.ChildCursor.sumAt_eq_sum_filter`: the stored values are the sums over
  the mode budget.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.5–§D.4.7, pp. 62–64.
-/

public section

namespace Cslib.Circuits.Frontier.ChildCursor

open Cslib.BudgetTuples

/-! ### Chains of blocks -/

/-- **A chain of nonempty blocks.** The concatenation of nonempty chains is a chain when the last
entry of each block is related to the first entry of the next. -/
theorem isChain_flatMap {α β : Type*} {R : β → β → Prop} (f : α → List β) (l : List α)
    (hne : ∀ a ∈ l, f a ≠ []) (hblock : ∀ a ∈ l, List.IsChain R (f a))
    (hjoin : List.IsChain (fun a a' => ∀ x ∈ (f a).getLast?, ∀ y ∈ (f a').head?, R x y) l) :
    List.IsChain R (l.flatMap f) := by
  match l with
  | [] => exact .nil
  | [a] => simpa using hblock a List.mem_cons_self
  | a :: b :: l =>
    rw [List.flatMap_cons, List.isChain_append]
    exact ⟨hblock a List.mem_cons_self, isChain_flatMap f (b :: l)
        (fun _ h => hne _ (List.mem_cons_of_mem _ h))
        (fun _ h => hblock _ (List.mem_cons_of_mem _ h)) hjoin.tail,
      fun x hx y hy => (List.isChain_cons_cons.mp hjoin).1 x hx y
        (by rwa [List.flatMap_cons, List.head?_append_of_ne_nil _ (hne b (by simp))] at hy)⟩

/-- The last entry of a concatenation of blocks whose last block is nonempty. -/
theorem getLast?_flatMap_concat {α β : Type*} (f : α → List β) (l : List α) (a : α)
    (ha : f a ≠ []) : ((l ++ [a]).flatMap f).getLast? = (f a).getLast? := by
  simp [List.getLast?_append_of_ne_nil _ ha]

/-! ### The cursor -/

/-- A state of the cursor: the node, the point, the exponents and the group. -/
structure State where
  /-- The node index of a cursor state. -/
  node : ℕ
  /-- The interpolation point index of a cursor state. -/
  point : ℕ
  /-- The exponent tuple of a cursor state. -/
  exps : List ℕ
  /-- The group index of a cursor state. -/
  group : ℕ
  deriving @[expose] DecidableEq, Inhabited

variable (ws : ℕ → List ℕ) (ps : ℕ → ℕ) (T n r : ℕ)

/-- The children of one exponent tuple: one per group. -/
@[expose] def groupBlock (t k : ℕ) (β : List ℕ) : List State :=
  (List.range r).map fun g => ⟨t, k, β, g⟩

/-- The children of one point: the exponent tuples of weight below `ps t`, in lexicographic
order. -/
@[expose] def pointBlock (t k : ℕ) : List State :=
  (budgetTuples (ws t) (ps t)).flatMap (groupBlock r t k)

/-- The children of one node: its `n` points. -/
@[expose] def nodeBlock (t : ℕ) : List State :=
  (List.range n).flatMap (pointBlock ws ps r t)

/-- **The children of an active call**, as indices `⟨t, k, β, g⟩`: nested from the node outwards,
for the nodes `t < T`, the points `k < n`, the exponent tuples of weight below `ps t` and the
groups `g < r`. -/
@[expose] def cursorList : List State :=
  (List.range T).flatMap (nodeBlock ws ps n r)

/-- The first index. -/
@[expose] def cursorStart : State := ⟨0, 0, List.replicate (ws 0).length 0, 0⟩

/-- **The successor of an index**: the next group, else the next exponent tuple, else the next
point, else the next node, with the inner indices reset to their first values. -/
@[expose] def cursorNext (s : State) : Option State :=
  if s.group + 1 < r then some ⟨s.node, s.point, s.exps, s.group + 1⟩
  else
    match budgetNext (ws s.node) (ps s.node) s.exps with
    | some β => some ⟨s.node, s.point, β, 0⟩
    | none =>
      if s.point + 1 < n then some ⟨s.node, s.point + 1, List.replicate (ws s.node).length 0, 0⟩
      else if s.node + 1 < T then some ⟨s.node + 1, 0, List.replicate (ws (s.node + 1)).length 0, 0⟩
      else none

variable {ws ps T n r}

section Walk

variable (hr : 0 < r) (hn : 0 < n) (hps : ∀ t, 0 < ps t) (hws : ∀ t, ∀ w ∈ ws t, 0 < w)
include hr

theorem head?_groupBlock (t k : ℕ) (β : List ℕ) :
    (groupBlock r t k β).head? = some ⟨t, k, β, 0⟩ := by
  cases r <;> simp_all [groupBlock, List.range_succ_eq_map]

theorem getLast?_groupBlock (t k : ℕ) (β : List ℕ) :
    (groupBlock r t k β).getLast? = some ⟨t, k, β, r - 1⟩ := by
  cases r <;> simp_all [groupBlock, List.range_succ, List.getLast?_map]

theorem groupBlock_ne_nil (t k : ℕ) (β : List ℕ) : groupBlock r t k β ≠ [] := by
  simp [groupBlock, hr.ne']

include hps hws

theorem head?_pointBlock (t k : ℕ) :
    (pointBlock ws ps r t k).head? = some ⟨t, k, List.replicate (ws t).length 0, 0⟩ := by
  rw [pointBlock, List.eq_cons_of_mem_head? (head?_budgetTuples (hws t) (hps t)),
    List.flatMap_cons, List.head?_append_of_ne_nil _ (groupBlock_ne_nil hr t k _),
    head?_groupBlock hr]

theorem getLast?_pointBlock (t k : ℕ) : ∃ β, (pointBlock ws ps r t k).getLast? =
    some ⟨t, k, β, r - 1⟩ ∧ budgetNext (ws t) (ps t) β = none := by
  obtain ⟨ys, β, hys⟩ :=
    (List.eq_nil_or_concat (budgetTuples (ws t) (ps t))).resolve_left fun h => by
      have := head?_budgetTuples (hws t) (hps t)
      simp [h] at this
  exact ⟨β, by simp [pointBlock, hys, List.getLast?_append_of_ne_nil _ (groupBlock_ne_nil hr t k β),
    getLast?_groupBlock hr], budgetNext_getLast? (hws t) β (by simp [hys])⟩

theorem pointBlock_ne_nil (t k : ℕ) : pointBlock ws ps r t k ≠ [] := fun h => by
  simpa [h] using head?_pointBlock hr hps hws t k

omit hps in
/-- Within one point, the cursor walks the exponent tuples and the groups. -/
theorem isChain_pointBlock (t k : ℕ) :
    List.IsChain (fun x y => cursorNext ws ps T n r x = some y) (pointBlock ws ps r t k) := by
  refine isChain_flatMap _ _ (fun _ _ => groupBlock_ne_nil hr t k _) (fun _ _ => ?_)
    ((isChain_budgetTuples (hws t) (ps t)).imp fun β β' hβ x hx y hy =>
      by grind [Option.mem_def, getLast?_groupBlock hr, head?_groupBlock hr, cursorNext])
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [groupBlock, List.isChain_map]
  exact (List.isChain_range_succ _ r).mpr fun g hg => by simp [cursorNext, hg]

include hn

theorem head?_nodeBlock (t : ℕ) :
    (nodeBlock ws ps n r t).head? = some ⟨t, 0, List.replicate (ws t).length 0, 0⟩ :=
  (List.head?_flatMap_range hn (pointBlock_ne_nil hr hps hws t 0)).trans
    (head?_pointBlock hr hps hws t 0)

theorem nodeBlock_ne_nil (t : ℕ) : nodeBlock ws ps n r t ≠ [] := fun h => by
  simpa [h] using head?_nodeBlock hr hn hps hws t

theorem getLast?_nodeBlock (t : ℕ) : ∃ β, (nodeBlock ws ps n r t).getLast? =
    some ⟨t, n - 1, β, r - 1⟩ ∧ budgetNext (ws t) (ps t) β = none :=
  let ⟨β, hβ, hnone⟩ := getLast?_pointBlock hr hps hws t (n - 1)
  ⟨β, by rw [nodeBlock, List.getLast?_flatMap_range hn (pointBlock_ne_nil hr hps hws t _), hβ],
    hnone⟩

omit hn in
/-- Within one node, the cursor walks the points, the exponent tuples and the groups. -/
theorem isChain_nodeBlock (t : ℕ) :
    List.IsChain (fun x y => cursorNext ws ps T n r x = some y) (nodeBlock ws ps n r t) :=
  isChain_flatMap _ _ (fun _ _ => pointBlock_ne_nil hr hps hws t _)
    (fun _ _ => isChain_pointBlock hr hws t _) (match n with
    | 0 => .nil
    | n + 1 => (List.isChain_range_succ _ n).mpr fun k hk x hx y hy =>
      let ⟨β, hβ, hnone⟩ := getLast?_pointBlock hr hps hws t k
      by grind [Option.mem_def, head?_pointBlock hr hps hws, cursorNext])

/-- **The walk starts at `cursorStart`.** -/
theorem head?_cursorList (hT : 0 < T) : (cursorList ws ps T n r).head? = some (cursorStart ws) :=
  (List.head?_flatMap_range hT (nodeBlock_ne_nil hr hn hps hws 0)).trans
    (head?_nodeBlock hr hn hps hws 0)

/-- **Each index is followed by its successor.** -/
theorem isChain_cursorList :
    List.IsChain (fun x y => cursorNext ws ps T n r x = some y) (cursorList ws ps T n r) :=
  isChain_flatMap _ _ (fun _ _ => nodeBlock_ne_nil hr hn hps hws _)
    (fun _ _ => isChain_nodeBlock hr hps hws _) (match T with
    | 0 => .nil
    | T + 1 => (List.isChain_range_succ _ T).mpr fun t ht x hx y hy =>
      let ⟨β, hβ, hnone⟩ := getLast?_nodeBlock hr hn hps hws t
      by grind [Option.mem_def, head?_nodeBlock hr hn hps hws, cursorNext])

/-- **The last index has no successor.** -/
theorem cursorNext_getLast? :
    ∀ x ∈ (cursorList ws ps T n r).getLast?, cursorNext ws ps T n r x = none := by
  intro x hx
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [cursorList] at hx
  obtain ⟨β, hβ, hnone⟩ := getLast?_nodeBlock hr hn hps hws (T - 1)
  have hlast := List.getLast?_flatMap_range hT (nodeBlock_ne_nil hr hn hps hws _)
  grind [Option.mem_def, cursorList, cursorNext]

/-- **The indexed walk**, in the form a counted loop consumes: the first child is `cursorStart`,
child `c + 1` is the successor of child `c`, and the last child has no successor. -/
theorem cursorList_walk (hT : 0 < T) :
    ∃ h : 0 < (cursorList ws ps T n r).length,
      (cursorList ws ps T n r)[0] = cursorStart ws ∧
      (∀ c (hc : c + 1 < (cursorList ws ps T n r).length),
        cursorNext ws ps T n r (cursorList ws ps T n r)[c] =
          some (cursorList ws ps T n r)[c + 1]) ∧
      cursorNext ws ps T n r ((cursorList ws ps T n r)[(cursorList ws ps T n r).length - 1]) =
        none := by
  have hhead := head?_cursorList hr hn hps hws (T := T) hT
  have hpos : 0 < (cursorList ws ps T n r).length :=
    List.length_pos_of_ne_nil fun h => by simp [h] at hhead
  refine ⟨hpos,
    Option.some.inj (by rwa [← List.getElem?_eq_getElem hpos, ← List.head?_eq_getElem?]),
    (isChain_cursorList hr hn hps hws).getElem,
    cursorNext_getLast? hr hn hps hws _ (by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl)⟩

end Walk

/-! ### Polynomial time -/

/-- One step of the cursor, from the counts `(T, n, r)`, the current node's weights and budget, and
the next node's number of modes: `cursorNext` with the data of the nodes read off. -/
@[expose] def cursorStep (T n r : ℕ) (wt : List ℕ) (pt nextLen : ℕ) (s : State) : Option State :=
  if s.group + 1 < r then some ⟨s.node, s.point, s.exps, s.group + 1⟩
  else
    (budgetNext wt pt s.exps).elim
      (if s.point + 1 < n then some ⟨s.node, s.point + 1, List.replicate wt.length 0, 0⟩
        else if s.node + 1 < T then some ⟨s.node + 1, 0, List.replicate nextLen 0, 0⟩ else none)
      fun β => some ⟨s.node, s.point, β, 0⟩

/-- The cursor is its step at the current node. -/
theorem cursorNext_eq_cursorStep (ws : ℕ → List ℕ) (ps : ℕ → ℕ) (T n r : ℕ) (s : State) :
    cursorNext ws ps T n r s = cursorStep T n r (ws s.node) (ps s.node)
      (ws (s.node + 1)).length s := by
  unfold cursorNext cursorStep
  split_ifs <;> cases budgetNext (ws s.node) (ps s.node) s.exps <;> rfl

open Turing.MultiTapeTM

/-- The counts `(T, n, r)` read by `cursorStep`: the number of nodes, interpolation points, and
groups. -/
structure StepCounts where
  /-- The number `T` of nodes of positive multiplicity. -/
  numNodes : ℕ
  /-- The number `n` of interpolation points per node. -/
  numPoints : ℕ
  /-- The number `r` of groups per exponent tuple. -/
  numGroups : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- The per-node data read by `cursorStep`: the current node's weights and budget, and the next
node's number of modes. -/
structure StepNode where
  /-- The mode weights of the current node. -/
  weights : List ℕ
  /-- The weight budget (precision) of the current node. -/
  budget : ℕ
  /-- The number of modes of the next node. -/
  nextLen : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- The counts and node data supplied to `cursorStep`, grouped as `(counts, nodeData)` to preserve
the framed prefix of `encStepInput`. -/
structure StepParams where
  /-- The global counts `(T, n, r)` of nodes, points, and groups. -/
  counts : StepCounts
  /-- The current node's weights and budget and the next node's mode count. -/
  nodeData : StepNode
  deriving @[expose] DecidableEq, Inhabited

/-- The inputs of `cursorStep`: the counts and node data (`params`) paired with the current cursor
`state`. -/
structure StepInput where
  /-- The counts and node data read by `cursorStep`. -/
  params : StepParams
  /-- The current cursor state. -/
  state : State
  deriving @[expose] DecidableEq, Inhabited

/-- Encoding of `ChildCursor.State`, encoding `(node, point, exps, group)` in field order as
`encProd encUnary (encProd encUnary (encProd (encList encNat) encUnary))` (`node`, `point`, and
`group` in unary; `exps` in binary). -/
enc_structure encState : State where
  node : encUnary, point : encUnary, exps : (encList encNat), group : encUnary

/-- Encoding of `ChildCursor.StepCounts`, encoding `(numNodes, numPoints, numGroups)` in unary in
field order (`encProd encUnary (encProd encUnary encUnary)`). -/
enc_structure encStepCounts : StepCounts where
  numNodes : encUnary, numPoints : encUnary, numGroups : encUnary

/-- Encoding of `ChildCursor.StepNode`, encoding `(weights, budget, nextLen)` in field order as
`encProd (encList encNat) (encProd encNat encUnary)` (`weights` and `budget` in binary; `nextLen`
in unary). -/
enc_structure encStepNode : StepNode where
  weights : (encList encNat), budget : encNat, nextLen : encUnary

/-- Encoding of `ChildCursor.StepParams`, encoding `(counts, nodeData)` in field order as
`encProd encStepCounts encStepNode`. -/
enc_structure encStepParams : StepParams where
  counts : encStepCounts, nodeData : encStepNode

/-- Encoding of `ChildCursor.StepInput`, encoding `(params, state)` in field order as
`encProd encStepParams encState`: the counts in unary, the weights and budget in binary, the next
mode count in unary, and the cursor state. -/
enc_structure encStepInput : StepInput where
  params : encStepParams, state : encState

/-- **The cursor step is polynomial-time**: the children are enumerated with polynomial delay. -/
theorem computableInPolyTime_cursorStep :
    ComputableInPolyTime (fun x : StepInput =>
      cursorStep x.params.counts.numNodes x.params.counts.numPoints x.params.counts.numGroups
        x.params.nodeData.weights x.params.nodeData.budget x.params.nodeData.nextLen x.state)
      encStepInput (encSilentOption encState) := by
  have := computableInPolyTime_budgetNext.comp
    (g := fun x : StepInput => (x.params.nodeData.weights, x.params.nodeData.budget, x.state.exps))
    (by unfold encBudgetInput; fun_prop)
  unfold cursorStep
  fun_prop

/-! ### Accumulating the values of the children -/

/-- The accumulator of a call: the product over the groups so far, the sum over the exponent tuples
so far, and the stored values, one per node and point. -/
structure Acc (S : Type*) where
  /-- The product over the groups accumulated so far. -/
  prod : S
  /-- The sum over the exponent tuples accumulated so far. -/
  sum : S
  /-- The stored sums, one per completed node and point. -/
  stored : List S
  deriving @[expose] DecidableEq, Inhabited

section AccEnc

variable {S : Type}

/-- Encoding of `ChildCursor.Acc`, encoding `(prod, sum, stored)` in field order as
`encProd encS (encProd encS (encList encS))`. -/
enc_structure encAcc (encS : S ↪ List Bool) : Acc S where
  prod : encS, sum : encS, stored : (encList encS)

end AccEnc

section Accumulate

variable (ws ps r)
variable {S R : Type*} [CommSemiring R] (mul add : S → S → S) (one zero : S) (φ : S → R)
  (hmul : ∀ x y, φ (mul x y) = φ x * φ y) (hadd : ∀ x y, φ (add x y) = φ x + φ y)
  (hone : φ one = 1)

/-- **Absorb the value `y` of the child at `s`**: multiply it into the product over the groups;
after the last group, add the product to the sum over the exponent tuples; after the last tuple,
store the sum. -/
@[expose] def absorbAt (s : State) (acc : Acc S) (y : S) : Acc S :=
  if s.group + 1 < r then ⟨mul acc.prod y, acc.sum, acc.stored⟩
  else if (budgetNext (ws s.node) (ps s.node) s.exps).isNone then
    ⟨one, zero, acc.stored ++ [add acc.sum (mul acc.prod y)]⟩
  else ⟨one, add acc.sum (mul acc.prod y), acc.stored⟩

/-- The accumulator after the children `l` with the values `val`. -/
@[expose] def runAcc (val : State → S) (l : List State) (acc : Acc S) : Acc S :=
  l.foldl (fun acc s => absorbAt ws ps r mul add one zero s acc (val s)) acc

omit [CommSemiring R] in
/-- Absorbing two lists of children absorbs one, then the other. -/
theorem runAcc_append (val : State → S) (l₁ l₂ : List State) (acc : Acc S) :
    runAcc ws ps r mul add one zero val (l₁ ++ l₂) acc =
      runAcc ws ps r mul add one zero val l₂ (runAcc ws ps r mul add one zero val l₁ acc) := by
  simp only [runAcc, List.foldl_append]

include hmul in
/-- Before the last group, the product over the groups accumulates. -/
private theorem runAcc_groups (val : State → S) (t k : ℕ) (β : List ℕ) (j : ℕ) (hj : j + 1 ≤ r)
    (acc : Acc S) :
    ∃ p, φ p = φ acc.prod * ((List.range j).map fun g => φ (val ⟨t, k, β, g⟩)).prod ∧
      runAcc ws ps r mul add one zero val ((List.range j).map fun g => ⟨t, k, β, g⟩) acc =
        ⟨p, acc.sum, acc.stored⟩ := by
  induction j with
  | zero => exact ⟨acc.prod, by simp, rfl⟩
  | succ j ih =>
    obtain ⟨p, hp, hrun⟩ := ih (by omega)
    exact ⟨mul p (val ⟨t, k, β, j⟩), by simp [hmul, hp, List.range_succ, mul_assoc], by
      rw [List.range_succ, List.map_append, runAcc_append, hrun]
      simp [runAcc, absorbAt, show j + 1 < r by omega]⟩

include hmul hadd in
/-- After the last group of a tuple, the product joins the sum, and after the last tuple the sum is
stored. -/
private theorem runAcc_groupBlock (hr : 0 < r) (val : State → S) (t k : ℕ) (β : List ℕ)
    (acc : Acc S) :
    ∃ q, φ q = φ acc.sum + φ acc.prod * ((List.range r).map fun g => φ (val ⟨t, k, β, g⟩)).prod ∧
      runAcc ws ps r mul add one zero val (groupBlock r t k β) acc =
        if (budgetNext (ws t) (ps t) β).isNone then ⟨one, zero, acc.stored ++ [q]⟩
        else ⟨one, q, acc.stored⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨p, hp, hrun⟩ :=
    runAcc_groups ws ps (r + 1) mul add one zero φ hmul val t k β r le_rfl acc
  exact ⟨add acc.sum (mul p (val ⟨t, k, β, r⟩)),
    by simp [hadd, hmul, hp, List.range_succ, mul_assoc], by
      rw [groupBlock, List.range_succ, List.map_append, runAcc_append, hrun]
      simp [runAcc, absorbAt]⟩

include hmul hadd hone in
/-- Over a list of tuples whose last one alone has no successor, the sum over the tuples is
stored. -/
private theorem runAcc_tuples (hr : 0 < r) (val : State → S) (t k : ℕ) (B : List (List ℕ))
    (hB : B ≠ []) (hchain : List.IsChain (fun β β' => budgetNext (ws t) (ps t) β = some β') B)
    (hlast : ∀ β ∈ B.getLast?, budgetNext (ws t) (ps t) β = none) (sm : S) (V : List S) :
    ∃ q, φ q = φ sm + (B.map fun β => ((List.range r).map fun g => φ (val ⟨t, k, β, g⟩)).prod).sum ∧
      runAcc ws ps r mul add one zero val (B.flatMap (groupBlock r t k)) ⟨one, sm, V⟩ =
        ⟨one, zero, V ++ [q]⟩ := by
  match B with
  | [] => exact absurd rfl hB
  | [β] =>
    obtain ⟨q₁, hq₁, hrun₁⟩ := runAcc_groupBlock ws ps r mul add one zero φ hmul hadd hr val t k β
      ⟨one, sm, V⟩
    exact ⟨q₁, by simpa [hone] using hq₁, by simpa [runAcc, hlast β (by simp)] using hrun₁⟩
  | β :: β' :: B =>
    obtain ⟨q₁, hq₁, hrun₁⟩ := runAcc_groupBlock ws ps r mul add one zero φ hmul hadd hr val t k β
      ⟨one, sm, V⟩
    obtain ⟨q, hq, hrun⟩ := runAcc_tuples hr val t k (β' :: B) (List.cons_ne_nil _ _) hchain.tail
      (fun γ hγ => hlast γ (by simpa using hγ)) q₁ V
    exact ⟨q, by simp [hq, hq₁, hone, add_assoc], by
      simpa [List.flatMap_cons, runAcc_append, hrun₁, (List.isChain_cons_cons.mp hchain).1]
        using hrun⟩

/-- The values stored for a node and point: the sum over the exponent tuples of the products over
the groups. -/
@[expose] def sumAt (val : State → S) (t k : ℕ) : R :=
  ((budgetTuples (ws t) (ps t)).map fun β =>
    ((List.range r).map fun g => φ (val ⟨t, k, β, g⟩)).prod).sum

omit [CommSemiring R] in
/-- Absorbing a concatenation of blocks whose accumulators each reset and append stored values. -/
private theorem runAcc_flatMap {α : Type*} (val : State → S) (f : α → List State) (g : α → List R)
    (l : List α) (hblock : ∀ a ∈ l, ∀ V, ∃ qs : List S, qs.map φ = g a ∧
      runAcc ws ps r mul add one zero val (f a) ⟨one, zero, V⟩ = ⟨one, zero, V ++ qs⟩)
    (V : List S) :
    ∃ qs : List S, qs.map φ = l.flatMap g ∧
      runAcc ws ps r mul add one zero val (l.flatMap f) ⟨one, zero, V⟩ = ⟨one, zero, V ++ qs⟩ := by
  induction l generalizing V with
  | nil => exact ⟨[], rfl, by simp [runAcc]⟩
  | cons a l ih =>
    obtain ⟨qs₁, h₁, hr₁⟩ := hblock a List.mem_cons_self V
    obtain ⟨qs₂, h₂, hr₂⟩ := ih (fun b hb => hblock b (List.mem_cons_of_mem _ hb)) (V ++ qs₁)
    exact ⟨qs₁ ++ qs₂, by simp [h₁, h₂], by simp [runAcc_append, hr₁, hr₂]⟩

include hmul hadd hone in
/-- **The values stored by a call**: absorbing the values of the children along `cursorList`
stores, for each node and point in order, the sum over the exponent tuples of the products over
the groups (`sumAt`), as seen through `φ`. -/
theorem runAcc_cursorList (hzero : φ zero = 0) (hr : 0 < r) (hps : ∀ t, 0 < ps t)
    (hws : ∀ t, ∀ w ∈ ws t, 0 < w) (val : State → S) :
    ∃ qs : List S, qs.map φ =
        (List.range T).flatMap (fun t => (List.range n).map (sumAt ws ps r φ val t)) ∧
      runAcc ws ps r mul add one zero val (cursorList ws ps T n r) ⟨one, zero, []⟩ =
        ⟨one, zero, qs⟩ := by
  refine runAcc_flatMap ws ps r mul add one zero φ val (nodeBlock ws ps n r)
    (fun t => (List.range n).map (sumAt ws ps r φ val t)) (List.range T) (fun t _ V => ?_) []
  have hB : budgetTuples (ws t) (ps t) ≠ [] := fun h => by
    have := head?_budgetTuples (hws t) (hps t); simp [h] at this
  obtain ⟨qs, hqs, hrun⟩ := runAcc_flatMap ws ps r mul add one zero φ val (pointBlock ws ps r t)
    (fun k => [sumAt ws ps r φ val t k]) (List.range n) (fun k _ V' =>
      let ⟨q, hq, hrun⟩ := runAcc_tuples ws ps r mul add one zero φ hmul hadd hone hr val t k
        _ hB (isChain_budgetTuples (hws t) (ps t)) (budgetNext_getLast? (hws t)) zero V'
      ⟨[q], by simpa [sumAt, hzero] using hq, hrun⟩) V
  exact ⟨qs, hqs.trans (by
    rw [← List.flatMap_singleton' (l := (List.range n).map _), List.flatMap_map]), hrun⟩

/-- **The stored sum is the sum over the mode budget.** If the weights of node `t` list the
weights `w` of the modes along a duplicate-free list `ms` of all of them, and the product over the
groups of the children of each tuple `l` is `F (ofList ms l)`, then the value stored for `t` and `k`
is the sum of `F` over the tuples of weight below `ps t`, which is
`Cslib.Circuits.Frontier.modeBudget w (ps t)`. -/
theorem sumAt_eq_sum_filter {M : Type*} [Fintype M] [DecidableEq M] {ms : List M}
    (hms : ms.Nodup) (hcover : ∀ Z, Z ∈ ms) {w : M → ℕ} (hw : ∀ Z, 0 < w Z) (val : State → S)
    (t k : ℕ) (hwt : ws t = ms.map w) (F : (M → ℕ) → R)
    (hF : ∀ l ∈ budgetTuples (ws t) (ps t),
      ((List.range r).map fun g => φ (val ⟨t, k, l, g⟩)).prod = F (ofList ms l)) :
    sumAt ws ps r φ val t k = ∑ β ∈ ({β ∈ Fintype.piFinset fun _ => Finset.range (ps t) |
      ∑ Z, w Z * β Z < ps t} : Finset (M → ℕ)), F β := by
  rw [sum_filter_weight_lt_eq hms hcover hw (ps t) F, sumAt, ← hwt]
  exact congrArg List.sum (List.map_congr_left hF)

end Accumulate

end Cslib.Circuits.Frontier.ChildCursor
