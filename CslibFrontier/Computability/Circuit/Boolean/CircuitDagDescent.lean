/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BalancedLookup
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagFamilyDescent
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Reading gates and outputs of a `Dag` node by descent

`Dag.gateAt D i g` is gate `g` of node `i`'s code, with its argument wires in node `i`'s own
numbering (inputs `0, …, n - 1`, then gate `j` as wire `n + j`, as in `Circuit.code`), and
`Dag.outAt D i o` is the wire of output `o`. Neither builds the code. Each looks up the child
holding the entry, recursively, and renames the wires it returns on the way back up:

* `comp`, `append`, `parallel`: the part is chosen by comparing with the first part's gate or
  output count;
* `replicate`: copy `g / s` and position `g % s`, for `s` gates per copy;
* `pi`: the member is located by bisection on prefix sums (`DagCodeFamily.lookup`);
* `balanced`: the member interval is halved until one member is left (`dagBalGate`,
  `dagBalOut`), with interval counts from the prefix sums.

A gate of the later part of a composition reads the earlier part's outputs, so `gateAt` calls
`outAt` on that part. Both recursions are on a natural-number fuel, the node count, which bounds
the depth because children precede parents. The interval recursions of balanced nodes have their
own fuel, `dagBalFuel k = ⌊log₂ k⌋ + 2` for `k` members, and bisection takes `⌊log₂ k⌋ + 1`
steps. The per-node counts are read from `Dag.cache`. `Dag.desc_eq_of_step` carries out the
induction on the node fuel once for every descent of this shape.

## Main definitions

* `Dag.outDesc`, `Dag.gateDesc`: descent with explicit fuel and cache.
* `Dag.outAt`, `Dag.gateAt`: descent with the node count as fuel and `Dag.cache`.

## Main results

* `Dag.desc_eq_of_step`: a descent with enough fuel reads the code if each of its steps does.
* `Dag.outAt_eq`, `Dag.gateAt_eq`: in a well-formed `Dag`, the descent reads the code.
-/

public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- Entries of a mapped range. -/
theorem getElem?_map_range {β : Type*} (m : ℕ) (f : ℕ → β) (o : ℕ) :
    ((List.range m).map f)[o]? = if o < m then some (f o) else none := by
  split_ifs with h <;> simp [h]

/-- Look up a gate of the propagation circuit directly by its index. -/
theorem getElem?_dagPropagateGates (count processed g : ℕ) :
    (dagPropagateGates count processed)[g]? =
      if g = 0 then some (.const false, [])
      else if g < 1 + 2 * processed then
        let j := (g - 1) / 2
        if (g - 1) % 2 = 0 then some (.and, [count + j, 2 * count + 2 * j])
        else some (.or, [j, 2 * count + 2 * j + 1])
      else none := by
  induction processed with
  | zero =>
    cases g <;> simp [dagPropagateGates]
  | succ m ih =>
    rw [dagPropagateGates, List.getElem?_append, length_dagPropagateGates]
    by_cases hlt : g < 1 + 2 * m
    · rw [ite_eq_left hlt, ih]
      by_cases h0 : g = 0
      · simp [h0]
      · simp [h0, hlt, show g < 1 + 2 * (m + 1) by omega]
    · rw [ite_eq_right hlt]
      by_cases hlt' : g < 1 + 2 * (m + 1)
      · have hg : g = 1 + 2 * m ∨ g = 1 + 2 * m + 1 := by omega
        rcases hg with rfl | rfl
        · simp [hlt']
        · simp only [hlt', ↓reduceIte, show 1 + 2 * m + 1 ≠ 0 by omega,
            show 1 + 2 * m + 1 - (1 + 2 * m) = 1 by omega,
            show (1 + 2 * m + 1 - 1) % 2 = 1 by omega,
            show (1 + 2 * m + 1 - 1) / 2 = m by omega, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Nat.one_ne_zero]
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp [show g ≠ 0 by omega, hlt']

/-- Rename the wires in a gate, keeping its operation unchanged. -/
@[expose] def dagRelabel (f : ℕ → ℕ) : Op × List ℕ → Op × List ℕ :=
  Prod.map _root_.id (List.map f)

/-! ### Parallel composition -/

/-- The renaming of the first part's wires in `parallelCode n p`. -/
@[expose] def dagParLeft (n p w : ℕ) : ℕ :=
  if w < n then w else n + p + (w - n)

/-- The renaming of the second part's wires in `parallelCode n p`. -/
@[expose] def dagParRight (n p w : ℕ) : ℕ :=
  if w < p then n + w else n + p + (w - p)

/-- The parallel code appends the two parts with their wires renamed. -/
theorem dagParallelCode_eq (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    parallelCode n p a b = appendCode (n + p)
      (a.1.map (dagRelabel (dagParLeft n p)), a.2.map (dagParLeft n p))
      (b.1.map (dagRelabel (dagParRight n p)), b.2.map (dagParRight n p)) := by
  have hl : compCodeWire (n + p) (([], List.range n) : List (Op × List ℕ) × List ℕ) =
      dagParLeft n p := by
    funext w
    by_cases hw : w < n <;> simp [compCodeWire, dagParLeft, hw, List.getD_eq_getElem?_getD]
  have hr : compCodeWire (n + p)
      (([], (List.range p).map (n + ·)) : List (Op × List ℕ) × List ℕ) = dagParRight n p := by
    funext w
    by_cases hw : w < p <;> simp [compCodeWire, dagParRight, hw, List.getD_eq_getElem?_getD]
  simp only [parallelCode, Circuit.compCode, List.nil_append, hl, hr]
  rfl

/-! ### Descent -/

namespace Dag

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F]

/-- Output `o` of node `i`, by descent with fuel `fuel` and per-node counts `K`. -/
@[expose] def outDesc (D : Dag W S F) (K : DagCache) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, i, o =>
    match D.nodes[i]? with
    | none => none
    | some (.leaf _ cd) => cd.2[o]?
    | some (.gen _ fam t) => (DagCodeFamily.member fam t).2[o]?
    | some (.comp n d c) =>
      (D.outDesc K fuel d o).map
        (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c))
    | some (.append n c d) =>
      dagAppendOut n (K.size c) (K.outputCount c) (D.outDesc K fuel c) (D.outDesc K fuel d) o
    | some (.replicate n k c) =>
      if 0 < K.outputCount c ∧ o / K.outputCount c < k then
        (D.outDesc K fuel c (o % K.outputCount c)).map
          (replicateWire n (K.size c) k (o / K.outputCount c))
      else none
    | some (.parallel n p a b) =>
      dagAppendOut (n + p) (K.size a) (K.outputCount a)
        (fun w => (D.outDesc K fuel a w).map (dagParLeft n p))
        (fun w => (D.outDesc K fuel b w).map (dagParRight n p)) o
    | some (.wire _ m f) => if o < m then some (DagWireMap.wire f o) else none
    | some (.subst n m ρ) =>
      if o < m then some (dagSubstWire n (DagSubstMap.subst ρ o)) else none
    | some (.pi n k fam) => DagCodeFamily.outAt fam n k o
    | some (.balanced n op unit k fam) =>
      if k = 0 then D.outDesc K fuel unit o
      else dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K fuel op) (dagBalFuel k) 0 k o
    | some (.propagate count) =>
      if o < count then some (2 * count + 2 * (o + 1)) else none

/-- Gate `g` of node `i`, by descent with fuel `fuel` and per-node counts `K`. -/
@[expose] def gateDesc (D : Dag W S F) (K : DagCache) : ℕ → ℕ → ℕ → Option (Op × List ℕ)
  | 0, _, _ => none
  | fuel + 1, i, g =>
    match D.nodes[i]? with
    | none => none
    | some (.leaf _ cd) => cd.1[g]?
    | some (.gen _ fam t) => (DagCodeFamily.member fam t).1[g]?
    | some (.comp n d c) =>
      dagCompGate (K.size c) (D.gateDesc K fuel c) (D.gateDesc K fuel d)
        (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c)) g
    | some (.append n c d) =>
      dagAppendGate n (K.size c) (D.gateDesc K fuel c) (D.gateDesc K fuel d) g
    | some (.replicate n k c) =>
      if 0 < K.size c ∧ g / K.size c < k then
        (D.gateDesc K fuel c (g % K.size c)).map
          (dagRelabel (replicateWire n (K.size c) k (g / K.size c)))
      else none
    | some (.parallel n p a b) =>
      dagAppendGate (n + p) (K.size a)
        (fun g => (D.gateDesc K fuel a g).map (dagRelabel (dagParLeft n p)))
        (fun g => (D.gateDesc K fuel b g).map (dagRelabel (dagParRight n p))) g
    | some (.wire ..) => none
    | some (.subst ..) => ([(.const false, []), (.const true, [])] : List (Op × List ℕ))[g]?
    | some (.pi n k fam) => DagCodeFamily.gateAt fam n k g
    | some (.balanced n op unit k fam) =>
      if k = 0 then D.gateDesc K fuel unit g
      else dagBalGate n fam (K.size op) (K.outputCount op) (D.gateDesc K fuel op)
        (D.outDesc K fuel op) (dagBalFuel k) 0 k g
    | some (.propagate count) =>
      if g = 0 then some (.const false, [])
      else if g < 1 + 2 * count then
        let j := (g - 1) / 2
        if (g - 1) % 2 = 0 then some (.and, [count + j, 2 * count + 2 * j])
        else some (.or, [j, 2 * count + 2 * j + 1])
      else none

/-- Output `o` of node `i`: its wire in node `i`'s numbering. -/
@[expose] def outAt (D : Dag W S F) (i o : ℕ) : Option ℕ :=
  D.outDesc D.cache D.nodes.length i o

/-- Gate `g` of node `i`: its operation and argument wires in node `i`'s numbering. -/
@[expose] def gateAt (D : Dag W S F) (i g : ℕ) : Option (Op × List ℕ) :=
  D.gateDesc D.cache D.nodes.length i g

/-! ### Correctness -/

section Correct

variable {D : Dag W S F}

theorem outDesc_of_getElem?_eq_none (K : DagCache) {i : ℕ} (h : D.nodes[i]? = none)
    (fuel o : ℕ) : D.outDesc K fuel i o = none := by
  cases fuel <;> simp [outDesc, h]

theorem gateDesc_of_getElem?_eq_none (K : DagCache) {i : ℕ} (h : D.nodes[i]? = none)
    (fuel g : ℕ) : D.gateDesc K fuel i g = none := by
  cases fuel <;> simp [gateDesc, h]

omit [DagCodeFamilySums F] in
/-- A descent `desc` with fuel reads `read` of the code of every node below the fuel if it reads
`read` of the empty code at missing nodes, and reads `read` of a node's code whenever it reads the
codes of the node's children with one less fuel. -/
theorem desc_eq_of_step {β : Type*} {desc : ℕ → ℕ → ℕ → β}
    {read : List (Op × List ℕ) × List ℕ → ℕ → β} (hD : D.ChildrenEarlier)
    (hnone : ∀ fuel i, D.nodes[i]? = none → ∀ k, desc (fuel + 1) i k = read ([], []) k)
    (hstep : ∀ fuel i x, D.nodes[i]? = some x → (∀ j ∈ x.children, j < fuel) →
      (∀ j ∈ x.children, ∀ k, desc fuel j k = read (D.code j) k) →
      ∀ k, desc (fuel + 1) i k = read (x.eval D.code) k) :
    ∀ fuel i, i < fuel → ∀ k, desc fuel i k = read (D.code i) k
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | fuel + 1, i, hi, k => by
    rcases hx : D.nodes[i]? with _ | x
    · rw [D.code_of_getElem?_eq_none hx]
      exact hnone fuel i hx k
    · have hlt : ∀ j ∈ x.children, j < fuel := fun j hj => by
        have := hD.lt hx hj
        omega
      rw [hD.code_eq hx]
      exact hstep fuel i x hx hlt
        (fun j hj => desc_eq_of_step hD hnone hstep fuel j (hlt j hj)) k

variable (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
include hD hK

/-- Output descent with enough fuel reads the code. -/
theorem outDesc_eq : ∀ fuel i, i < fuel → ∀ o, D.outDesc K fuel i o = (D.code i).2[o]? := by
  refine desc_eq_of_step (read := fun c o => c.2[o]?) hD
    (fun _ i hx o => outDesc_of_getElem?_eq_none K hx _ o) fun fuel i x hx _ ih o => ?_
  cases x with
  | leaf => simp only [outDesc, hx, DagNode.eval]
  | gen => simp only [outDesc, hx, DagNode.eval]
  | comp n d c =>
    have hd := ih d (by simp [DagNode.children])
    have hc := ih c (by simp [DagNode.children])
    simp only [outDesc, hx, DagNode.eval, hd, getElem?_compCode_snd, (hK c).1, (hK c).2.1]
    congr 1
    funext w
    exact (compCodeWire_eq_of_lookup n (D.code c) _ (fun j _ => hc j) w).symm
  | append n c d =>
    have hd := ih d (by simp [DagNode.children])
    have hc := ih c (by simp [DagNode.children])
    simp only [outDesc, hx, DagNode.eval, dagAppendOut, (hK c).1, (hK c).2.1, hc, hd,
      getElem?_appendCode_snd]
  | replicate n k c =>
    have hc := ih c (by simp [DagNode.children])
    simp only [outDesc, hx, DagNode.eval, getElem?_replicateCode_snd, (hK c).1, (hK c).2.1, hc]
  | parallel n p a b =>
    have ha := ih a (by simp [DagNode.children])
    have hb := ih b (by simp [DagNode.children])
    simp only [outDesc, hx, DagNode.eval, dagParallelCode_eq, dagAppendOut, (hK a).1,
      (hK a).2.1, ha, hb, getElem?_appendCode_snd, List.length_map, List.getElem?_map]
  | wire n m f => simp only [outDesc, hx, DagNode.eval, getElem?_map_range]
  | subst n m ρ => simp only [outDesc, hx, DagNode.eval, getElem?_map_range]
  | pi n k fam => simp only [outDesc, hx, DagNode.eval, DagCodeFamily.outAt_eq]
  | balanced n op unit k fam =>
    simp only [outDesc, hx, DagNode.eval]
    split_ifs with hk
    · subst hk
      rw [ih unit (by simp [DagNode.children])]
      simp [balancedCode_eq_balancedFold]
    · rw [(hK op).1, (hK op).2.1, List.range_eq_range']
      exact dagBalOut_eq n fam _ _ (ih op (by simp [DagNode.children]))
        (dagBalFuel k) 0 k (by omega) (two_mul_le_two_pow_dagBalFuel k) o
  | propagate count =>
    simp only [outDesc, hx, DagNode.eval, dagPropagateCode, getElem?_map_range]

/-- Gate descent with enough fuel reads the code. -/
theorem gateDesc_eq : ∀ fuel i, i < fuel → ∀ g, D.gateDesc K fuel i g = (D.code i).1[g]? := by
  refine desc_eq_of_step (read := fun c g => c.1[g]?) hD
    (fun _ i hx g => gateDesc_of_getElem?_eq_none K hx _ g) fun fuel i x hx hlt ih g => ?_
  have iho : ∀ j ∈ x.children, ∀ o, D.outDesc K fuel j o = (D.code j).2[o]? :=
    fun j hj => outDesc_eq hD hK fuel j (hlt j hj)
  cases x with
  | leaf => simp only [gateDesc, hx, DagNode.eval]
  | gen => simp only [gateDesc, hx, DagNode.eval]
  | comp n d c =>
    have hd := ih d (by simp [DagNode.children])
    have hc := ih c (by simp [DagNode.children])
    have hco := iho c (by simp [DagNode.children])
    have hw : dagCompWire n (D.code c).1.length (K.outputCount c) (D.outDesc K fuel c) =
        compCodeWire n (D.code c) := by
      rw [(hK c).2.1]
      funext w
      exact (compCodeWire_eq_of_lookup n (D.code c) _ (fun j _ => hco j) w).symm
    simp only [gateDesc, hx, DagNode.eval, hw, dagCompGate, (hK c).1, hc, hd, getElem?_compCode_fst]
  | append n c d =>
    have hd := ih d (by simp [DagNode.children])
    have hc := ih c (by simp [DagNode.children])
    simp only [gateDesc, hx, DagNode.eval, dagAppendGate, (hK c).1, hc, hd, getElem?_appendCode_fst]
  | replicate n k c =>
    have hc := ih c (by simp [DagNode.children])
    simp only [gateDesc, hx, DagNode.eval, getElem?_replicateCode_fst, (hK c).1, hc, dagRelabel]
  | parallel n p a b =>
    have ha := ih a (by simp [DagNode.children])
    have hb := ih b (by simp [DagNode.children])
    simp only [gateDesc, hx, DagNode.eval, dagParallelCode_eq, dagAppendGate, (hK a).1,
      ha, hb, getElem?_appendCode_fst, List.length_map, List.getElem?_map]
  | wire n m f => simp [gateDesc, hx, DagNode.eval]
  | subst n m ρ => simp only [gateDesc, hx, DagNode.eval]
  | pi n k fam => simp only [gateDesc, hx, DagNode.eval, DagCodeFamily.gateAt_eq]
  | balanced n op unit k fam =>
    simp only [gateDesc, hx, DagNode.eval]
    split_ifs with hk
    · subst hk
      rw [ih unit (by simp [DagNode.children])]
      simp [balancedCode_eq_balancedFold]
    · rw [(hK op).1, (hK op).2.1, List.range_eq_range']
      exact dagBalGate_eq n fam _ _ (ih op (by simp [DagNode.children]))
        (iho op (by simp [DagNode.children])) (dagBalFuel k) 0 k (by omega)
        (two_mul_le_two_pow_dagBalFuel k) g
  | propagate count =>
    simp only [gateDesc, hx, DagNode.eval, dagPropagateCode, getElem?_dagPropagateGates]

end Correct

/-- In a well-formed `Dag`, `outAt` reads output `o` of node `i`'s code. -/
theorem outAt_eq {D : Dag W S F} (hD : D.ChildrenEarlier) (i o : ℕ) :
    D.outAt i o = (D.code i).2[o]? := by
  by_cases hi : i < D.nodes.length
  · exact outDesc_eq hD D.cache_valid _ i hi o
  · have h : D.nodes[i]? = none := List.getElem?_eq_none (by omega)
    rw [outAt, outDesc_of_getElem?_eq_none _ h, D.code_of_getElem?_eq_none h]
    rfl

/-- In a well-formed `Dag`, `gateAt` reads gate `g` of node `i`'s code, with its argument wires
in node `i`'s numbering. -/
theorem gateAt_eq {D : Dag W S F} (hD : D.ChildrenEarlier) (i g : ℕ) :
    D.gateAt i g = (D.code i).1[g]? := by
  by_cases hi : i < D.nodes.length
  · exact gateDesc_eq hD D.cache_valid _ i hi g
  · have h : D.nodes[i]? = none := List.getElem?_eq_none (by omega)
    rw [gateAt, gateDesc_of_getElem?_eq_none _ h, D.code_of_getElem?_eq_none h]
    rfl

end Dag

end Cslib.Circuits.Boolean
