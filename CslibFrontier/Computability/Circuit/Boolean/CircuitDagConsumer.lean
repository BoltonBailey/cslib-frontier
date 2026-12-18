/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagDescent
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Reading the consumers of a `Dag` node by descent

The consumers of a circuit are its gate arguments, gate by gate and argument by argument, followed
by its designated outputs, in the order in which `PairSweep.orderedConsumers` lists them for a
`Circuit`. Consumer `k` of node `i` is therefore argument slot `k` of its gate list (`argSlots`)
while `k` is below the node's argument count, and output `k - A` past it, where `A` is that count.
`Dag.argAt D i k` finds argument slot `k` by descent with the cached argument counts of the
children, as `Dag.gateAt` does with gate counts; `Dag.consumerAt` adds the outputs, and
`Dag.consumerWire` reads the wire a consumer receives.

## Main definitions

* `dagCat`, `dagSlotShift`, `dagSlotCat`: lookup in concatenated tables and slot lookup in a
  combined gate list.
* `dagBalArity`, `dagBalArg`: argument count and slot lookup of an interval of balanced members.
* `Dag.argDesc`, `Dag.argAt`: argument slot `k` of node `i`, as `(gate, operand)`.
* `Dag.consumerAt`: consumer `k` of node `i`, as `.inl (gate, operand)` or `.inr output`.
* `Dag.consumerCount`: the number of consumers of node `i`.
* `Dag.consumerWire`: the wire read by consumer `k` of node `i`.

## Main results

* `dagBalArity_eq`: prefix sums give the argument count of each nonempty interval.
* `Dag.argDesc_eq`, `Dag.argAt_eq`, `Dag.consumerAt_eq_slots`, `Dag.consumerWire_eq_slots`:
  in a well-formed `Dag`, the descent reads the code.
* `Dag.consumerCount_eq`: node `i` has one consumer per argument and output of its code.
-/

public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- Index a pair of concatenated tables using only the length of the first. -/
@[expose] def dagCat {β : Type*} (len : ℕ) (f₁ f₂ : ℕ → Option β) (i : ℕ) : Option β :=
  if i < len then f₁ i else f₂ (i - len)

/-- Rebase a gate argument in a code placed after `s` gates. -/
@[expose] def dagSlotShift (s : ℕ) : ℕ × ℕ → ℕ × ℕ := Prod.map (· + s) _root_.id

/-- Shared-input append adds the argument counts of its two blocks. -/
private theorem dagArity_appendCode (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) :
    dagArity (appendCode n c d).1 = dagArity c.1 + dagArity d.1 := by
  simp only [dagArity, ← length_argSlots, argSlots_appendCode, List.length_append,
    List.length_map]

/-- Slot lookup in a gate list `l₁ ++ l₂` (with `l₂` renamed), from lookups in `l₁`, which has
`A` arguments and `s` gates, and in `l₂`. -/
@[expose] def dagSlotCat (A s : ℕ) (slotL slotR : ℕ → Option (ℕ × ℕ)) : ℕ → Option (ℕ × ℕ) :=
  dagCat A slotL fun i => (slotR i).map (dagSlotShift s)

private theorem dagSlotCat_of {A s : ℕ} {slotL slotR : ℕ → Option (ℕ × ℕ)}
    (l₁ l₂ : List (Op × List ℕ)) (hA : A = dagArity l₁) (hs : s = l₁.length)
    (hL : ∀ i, slotL i = (argSlots l₁)[i]?) (hR : ∀ i, slotR i = (argSlots l₂)[i]?) (i : ℕ) :
    dagSlotCat A s slotL slotR i =
      (argSlots l₁ ++ (argSlots l₂).map (dagSlotShift l₁.length))[i]? := by
  subst hA hs
  rw [List.getElem?_append, length_argSlots]
  simp only [dagSlotCat, dagCat, dagArity, hL, hR, List.getElem?_map]

/-! ### Intervals of balanced nodes -/

section Balanced

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- Argument count of an interval of members, including `len - 1` join nodes. -/
@[expose] def dagBalArity (aop : ℕ) (fam : F) (lo len : ℕ) : ℕ :=
  memberAritySum fam (lo + len) - memberAritySum fam lo + (len - 1) * aop

/-- Argument slot `i` of the balanced code of members `[lo, lo + len)`, by halving the interval.
The slots of `op`, with `sop` gates and `aop` arguments, are read by `opArg`. -/
@[expose] def dagBalArg (fam : F) (sop aop : ℕ) (opArg : ℕ → Option (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, lo, len, i =>
    if len ≤ 1 then (argSlots (DagCodeFamily.member fam lo).1)[i]?
    else dagSlotCat
      (dagBalArity aop fam lo (len / 2) + dagBalArity aop fam (lo + len / 2) (len - len / 2))
      (dagBalSize sop fam lo (len / 2) + dagBalSize sop fam (lo + len / 2) (len - len / 2))
      (dagSlotCat (dagBalArity aop fam lo (len / 2)) (dagBalSize sop fam lo (len / 2))
        (dagBalArg fam sop aop opArg fuel lo (len / 2))
        (dagBalArg fam sop aop opArg fuel (lo + len / 2) (len - len / 2)))
      opArg i

variable (n : ℕ) (fam : F) (opc unit : List (Op × List ℕ) × List ℕ)

/-- Prefix sums and the operator count give the argument count on each nonempty interval. -/
theorem dagBalArity_eq {lo len : ℕ} (h : 0 < len) :
    dagBalArity (dagArity opc.1) fam lo len =
      dagArity (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).1 := by
  rw [dagBalArity, DagCodeFamilySums.memberAritySum_eq, DagCodeFamilySums.memberAritySum_eq]
  simp only [dagPrefix, List.range_add, List.map_append, List.sum_append, Nat.add_sub_cancel_left,
    dagBalancedRange, dagArity, ← length_argSlots]
  rw [length_argSlots_balancedCode _ _ _ (by simp; omega), List.range'_eq_map_range]
  simp only [List.map_map, List.length_map, List.length_range, Function.comp_def]

/-- Interval slot descent reads the interval's code. -/
private theorem dagBalArg_eq {opArg : ℕ → Option (ℕ × ℕ)}
    (hop : ∀ i, opArg i = (argSlots opc.1)[i]?) :
    ∀ fuel lo len, 0 < len → 2 * len ≤ 2 ^ fuel → ∀ i,
      dagBalArg fam opc.1.length (dagArity opc.1) opArg fuel lo len i =
        (argSlots (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).1)[i]?
  | 0, _, _, h₁, h₂, _ => absurd h₂ (by rw [pow_zero]; omega)
  | fuel + 1, lo, len, h₁, h₂, i => by
    rw [dagBalArg]
    split_ifs with h
    · obtain rfl : len = 1 := by omega
      rw [dagBalancedRange_one]
    · have hl : 0 < len / 2 := by omega
      have hr : 0 < len - len / 2 := by omega
      rw [dagBalancedRange_split _ _ _ _ (by omega), argSlots_compCode]
      refine dagSlotCat_of _ _ ?_ ?_ (fun i => ?_) hop i
      · rw [dagArity_appendCode, dagBalArity_eq n fam opc unit hl,
          dagBalArity_eq n fam opc unit hr]
      · rw [length_appendCode, dagBalSize_eq n fam opc unit hl, dagBalSize_eq n fam opc unit hr]
      · rw [argSlots_appendCode]
        exact dagSlotCat_of _ _ (dagBalArity_eq n fam opc unit hl)
          (dagBalSize_eq n fam opc unit hl)
          (dagBalArg_eq hop fuel lo (len / 2) hl (two_mul_halves_le_two_pow (by omega) h₂).1)
          (dagBalArg_eq hop fuel (lo + len / 2) (len - len / 2) hr
            (two_mul_halves_le_two_pow (by omega) h₂).2) i

end Balanced

/-- Select a slot from disjoint copies by the quotient and remainder of its slot index. -/
private theorem getElem?_argSlots_replicateCode (n k : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (i : ℕ) : (argSlots (replicateCode n k code).1)[i]? =
      if 0 < (argSlots code.1).length ∧ i / (argSlots code.1).length < k then
        ((argSlots code.1)[i % (argSlots code.1).length]?).map
          (dagSlotShift (i / (argSlots code.1).length * code.1.length))
      else none := by
  rw [argSlots_replicateCode]
  exact ForMathlib.List.getElem?_flatMap_range_map (argSlots code.1)
    (fun t => dagSlotShift (t * code.1.length)) k i

/-- Each step of the propagation circuit contributes four argument slots. -/
private theorem getElem?_argSlots_dagPropagateGates (count processed k : ℕ) :
    (argSlots (dagPropagateGates count processed))[k]? =
      if k < 4 * processed then
        let j := k / 4
        let r := k % 4
        some (2 * j + 1 + r / 2, r % 2)
      else none := by
  induction processed with
  | zero => simp [dagPropagateGates, argSlots]
  | succ m ih =>
    rw [dagPropagateGates, argSlots_append, List.getElem?_append, length_argSlots,
      ← dagArity, dagArity_dagPropagateGates, length_dagPropagateGates, ih]
    split_ifs with hlt hlt'
    · simp
    · omega
    · rcases (by omega : k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3) with
        rfl | rfl | rfl | rfl <;> simp [argSlots] <;> omega
    · exact List.getElem?_eq_none (by simp [argSlots]; omega)

/-! ### Descent -/

namespace Dag

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F]

/-- Argument slot `k` of node `i`, as `(gate, operand)`, by descent with fuel `fuel` and per-node
counts `K`. -/
@[expose] def argDesc (D : Dag W S F) (K : DagCache) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, i, k =>
    match D.nodes[i]? with
    | none => none
    | some (.leaf _ cd) => (argSlots cd.1)[k]?
    | some (.gen _ fam t) => (argSlots (DagCodeFamily.member fam t).1)[k]?
    | some (.comp _ d c) =>
      dagSlotCat (K.arity c) (K.size c) (D.argDesc K fuel c) (D.argDesc K fuel d) k
    | some (.append _ c d) =>
      dagSlotCat (K.arity c) (K.size c) (D.argDesc K fuel c) (D.argDesc K fuel d) k
    | some (.replicate _ m c) =>
      if 0 < K.arity c ∧ k / K.arity c < m then
        (D.argDesc K fuel c (k % K.arity c)).map (dagSlotShift (k / K.arity c * K.size c))
      else none
    | some (.parallel _ _ a b) =>
      dagSlotCat (K.arity a) (K.size a) (D.argDesc K fuel a) (D.argDesc K fuel b) k
    | some (.wire ..) => none
    | some (.subst ..) => none
    | some (.pi _ m fam) => DagCodeFamily.argAt fam m k
    | some (.balanced _ op unit m fam) =>
      if m = 0 then D.argDesc K fuel unit k
      else dagBalArg fam (K.size op) (K.arity op) (D.argDesc K fuel op) (dagBalFuel m) 0 m k
    | some (.propagate count) =>
      if k < 4 * count then
        let j := k / 4
        let r := k % 4
        some (2 * j + 1 + r / 2, r % 2)
      else none

/-- Argument slot `k` of node `i`: argument `a` of gate `g` as the pair `(g, a)`, counting gate
by gate and argument by argument. -/
def argAt (D : Dag W S F) (i k : ℕ) : Option (ℕ × ℕ) :=
  D.argDesc D.cache D.nodes.length i k

/-- Consumer `k` of node `i`: `.inl (g, a)` for argument `a` of gate `g`, the arguments counted
gate by gate, then `.inr o` for output `o`. -/
@[expose] def consumerAt (D : Dag W S F) (i k : ℕ) : Option ((ℕ × ℕ) ⊕ ℕ) :=
  dagCat (D.cache.arity i) (fun j => (D.argAt i j).map Sum.inl)
    (fun o => if o < D.cache.outputCount i then some (.inr o) else none) k

/-- The number of consumers of node `i`: its gate arguments and outputs. -/
def consumerCount (D : Dag W S F) (i : ℕ) : ℕ :=
  D.cache.arity i + D.cache.outputCount i

/-- The wire read by consumer `k` of node `i`, in node `i`'s numbering. -/
def consumerWire (D : Dag W S F) (i k : ℕ) : Option ℕ :=
  (D.consumerAt i k).bind fun
    | .inl (g, a) => (D.gateAt i g).bind fun x => x.2[a]?
    | .inr o => D.outAt i o

/-! ### Correctness -/

section Correct

variable {D : Dag W S F}

omit [DagWireMap W] [DagSubstMap S] in
private theorem argDesc_of_getElem?_eq_none (K : DagCache) {i : ℕ} (h : D.nodes[i]? = none)
    (fuel k : ℕ) : D.argDesc K fuel i k = none := by
  cases fuel <;> simp [argDesc, h]

variable (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
include hD hK

/-- Slot descent with enough fuel reads the code. -/
theorem argDesc_eq : ∀ fuel i, i < fuel → ∀ k,
    D.argDesc K fuel i k = (argSlots (D.code i).1)[k]? := by
  refine desc_eq_of_step (read := fun c k => (argSlots c.1)[k]?) hD
    (fun _ i hx k => argDesc_of_getElem?_eq_none K hx _ k) fun fuel i x hx _ ih k => ?_
  cases x with
  | leaf => simp only [argDesc, hx, DagNode.eval]
  | gen => simp only [argDesc, hx, DagNode.eval]
  | comp n d c =>
    simp only [argDesc, hx, DagNode.eval, argSlots_compCode]
    exact dagSlotCat_of _ _ ((hK c).2.2.trans (length_argSlots _)) (hK c).1
      (ih c (by simp [DagNode.children])) (ih d (by simp [DagNode.children])) k
  | append n c d =>
    simp only [argDesc, hx, DagNode.eval, argSlots_appendCode]
    exact dagSlotCat_of _ _ ((hK c).2.2.trans (length_argSlots _)) (hK c).1
      (ih c (by simp [DagNode.children])) (ih d (by simp [DagNode.children])) k
  | replicate n m c =>
    have hc := ih c (by simp [DagNode.children])
    simp only [argDesc, hx, DagNode.eval, getElem?_argSlots_replicateCode, (hK c).1,
      (hK c).2.2, hc]
  | parallel n p a b =>
    simp only [argDesc, hx, DagNode.eval, parallelCode_eq_shift, argSlots_appendCode,
      shiftCode, List.length_map]
    rw [argSlots_map _ _ (fun _ _ => List.length_map _),
      argSlots_map _ _ (fun _ _ => List.length_map _)]
    exact dagSlotCat_of _ _ ((hK a).2.2.trans (length_argSlots _)) (hK a).1
      (ih a (by simp [DagNode.children])) (ih b (by simp [DagNode.children])) k
  | wire n m f => simp [argDesc, hx, DagNode.eval, argSlots]
  | subst n m ρ => simp [argDesc, hx, DagNode.eval, argSlots]
  | pi n m fam =>
    simp only [argDesc, hx, DagNode.eval]
    exact DagCodeFamily.argAt_eq fam n m k
  | balanced n op unit m fam =>
    simp only [argDesc, hx, DagNode.eval]
    split_ifs with hm
    · subst hm
      rw [ih unit (by simp [DagNode.children])]
      simp [balancedCode_eq_balancedFold]
    · rw [(hK op).1, (hK op).2.2, length_argSlots, List.range_eq_range']
      exact dagBalArg_eq n fam _ _ (ih op (by simp [DagNode.children])) (dagBalFuel m) 0 m
        (by omega) (two_mul_le_two_pow_dagBalFuel m) k
  | propagate count =>
    simp only [argDesc, hx, DagNode.eval, dagPropagateCode, getElem?_argSlots_dagPropagateGates]

end Correct

variable {D : Dag W S F}

/-- In a well-formed `Dag`, `argAt` reads argument slot `k` of node `i`'s code. -/
theorem argAt_eq (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.argAt i k = (argSlots (D.code i).1)[k]? := by
  by_cases hi : i < D.nodes.length
  · exact argDesc_eq hD (D.cache_valid) _ i hi k
  · have h : D.nodes[i]? = none := List.getElem?_eq_none (by omega)
    rw [argAt, argDesc_of_getElem?_eq_none _ h, D.code_of_getElem?_eq_none h]
    rfl

/-- In a well-formed `Dag`, the consumers of node `i` are its argument slots and then its
outputs. -/
theorem consumerAt_eq_slots (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.consumerAt i k = ((argSlots (D.code i).1).map Sum.inl ++
      (List.range (D.code i).2.length).map Sum.inr)[k]? := by
  rw [List.getElem?_append, consumerAt, List.length_map, ← (D.cache_valid i).2.2]
  simp only [getElem?_map_range]
  simp only [dagCat, argAt_eq hD, List.getElem?_map, (D.cache_valid i).2.1]

/-- Node `i` has one consumer per argument and output of its code. -/
theorem consumerCount_eq (D : Dag W S F) (i : ℕ) :
    D.consumerCount i = dagArity (D.code i).1 + (D.code i).2.length := by
  rw [consumerCount, (D.cache_valid i).2.2, (D.cache_valid i).2.1, length_argSlots]
  rfl

/-- In a well-formed `Dag`, the wire read by consumer `k` of node `i`: argument `a` of gate `g`,
or output `o`, of the code. -/
theorem consumerWire_eq_slots (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.consumerWire i k = (D.consumerAt i k).bind fun
      | .inl (g, a) => ((D.code i).1[g]?).bind fun x => x.2[a]?
      | .inr o => (D.code i).2[o]? := by
  rw [consumerWire]
  congr 1
  funext c
  rcases c with ⟨g, a⟩ | o
  · simp only [gateAt_eq hD]
  · simp only [outAt_eq hD]

end Dag

end Cslib.Circuits.Boolean
