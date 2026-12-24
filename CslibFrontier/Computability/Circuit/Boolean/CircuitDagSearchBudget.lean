/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch

/-!
# Step budgets of the previous argument slot search on a `Dag`

`Dag.argPrevDesc` searches the argument slots of node `i` of a `Dag` for the last one before a
cutoff that reads a wire `w`. Every call spends one unit of a step budget, and the search answers
`unknown` when the budget or the fuel runs out. `Dag.argPrevDesc_sound` shows that its other
answers are correct on a `Dag` whose children precede their parents and whose wires are bounded,
with a valid cache. This file bounds the budget that the search needs, so that with that budget it
never answers `unknown`.

`Dag.ArgPrevOk D K budget i cost` says that the search at node `i`, started with at least `cost`
budget and fuel `fuel` with `i < fuel ≤ D.nodes.length`, answers `hit` or `miss` for every wire
and cutoff and spends at most `cost`. `Dag.InputArgPrevOk` says the same for the input wires of
node `i`. The lemmas below derive such bounds at a node from bounds at its children:

* a leaf, wiring, propagation layer or appended family costs one step;
* two codes side by side and copies of a code cost one step more than the dearer child, and two
  appended codes cost one step more than both children together;
* at a composition, a wire of the earlier code is searched in the later code once for every output
  of the earlier code that carries it. `Dag.OutPreBound` bounds the number of such outputs. When
  the earlier code is a substitution, the predicate search handles its two constant gates instead;
* at a balanced node whose members and operator have one output each, the cost grows with the
  halving depth `dagBalFuel m` and, for an input wire, with the number of members below `m` that
  may read it (`dagBalArgPrev_budget_gate`, `dagBalArgPrev_budget_input`).

## Main definitions

* `Dag.OutPreBound`: with fuel in `(i, D.nodes.length]`, `Dag.outPreimagesDesc` lists at most `B`
  outputs of node `i` for every wire.
* `Dag.ArgPrevOk`, `Dag.InputArgPrevOk`: the search at node `i`, started with at least `cost`
  budget and fuel in `(i, D.nodes.length]`, never answers `unknown` and spends at most `cost`, for
  every wire or for the input wires of node `i`.

## Main results

* `Dag.argPrevOk_append`, `Dag.argPrevOk_parallel`, `Dag.inputArgPrevOk_parallel`,
  `Dag.argPrevOk_replicate`: the cost at two codes appended or side by side, and at copies of a
  code.
* `Dag.argPrevOk_comp_outPre`: at a composition whose earlier code lists at most `Bc` outputs for
  every wire, the cost of the later code's input wires is paid once for every such output.
* `Dag.inputArgPrevOk_comp_allGates`: at a composition whose earlier code outputs only gate wires
  and lists its outputs for every input wire, an input wire costs one step more than at the
  earlier code.
* `Dag.argPrevOk_comp_subst`: the cost at a composition whose earlier code is a substitution with
  non-degenerate wire maps, when the predicate search answers for its two constant gates.
* `Dag.argPrevOk_append_wireComp_disj`: an append of two compositions after wirings costs three
  steps more than the dearer child when no input wire is output by both wirings.
* `Dag.argPrevOk_balanced_one`: the cost at a balanced node of `m ≥ 1` members whose members and
  operator have one output each.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.Dag

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-! ### Budget predicates -/

/-- `Dag.outPreimagesDesc` on node `i` answers `some os` with `os.length ≤ B` for every wire, with
any fuel `fuel` such that `i < fuel ≤ D.nodes.length`. -/
def OutPreBound (D : Dag WireExpr SubstExpr F) (K : DagCache) (i B : ℕ) : Prop :=
  ∀ fuel w, i < fuel → fuel ≤ D.nodes.length →
    ∃ os, D.outPreimagesDesc K D.allGates fuel i w = some os ∧ os.length ≤ B

/-- `Dag.argPrevDesc` on node `i`, with output fuel `D.nodes.length` and fallback budget `budget`,
never answers `unknown` and spends at most `cost` of its step budget `rem`, for every wire `w` and
cutoff `k`, when `i < fuel ≤ D.nodes.length` and `cost ≤ rem`. -/
def ArgPrevOk (D : Dag WireExpr SubstExpr F) (K : DagCache) (budget i cost : ℕ) : Prop :=
  ∀ fuel rem w k, i < fuel → fuel ≤ D.nodes.length → cost ≤ rem →
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2

/-- `Dag.ArgPrevOk` for the input wires `w < D.inputs i` of node `i` only. -/
def InputArgPrevOk (D : Dag WireExpr SubstExpr F) (K : DagCache) (budget i cost : ℕ) : Prop :=
  ∀ fuel rem w k, i < fuel → fuel ≤ D.nodes.length → w < D.inputs i → cost ≤ rem →
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2

variable {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-- A bound on the number of output preimages can be raised. -/
theorem OutPreBound.mono {i B₁ B₂ : ℕ} (h : D.OutPreBound K i B₁) (hle : B₁ ≤ B₂) :
    D.OutPreBound K i B₂ := fun fuel w hf hfn =>
  (h fuel w hf hfn).imp fun _ h => ⟨h.1, h.2.trans hle⟩

/-- A cost bound can be raised. -/
theorem ArgPrevOk.mono {budget i c₁ c₂ : ℕ} (h : D.ArgPrevOk K budget i c₁) (hle : c₁ ≤ c₂) :
    D.ArgPrevOk K budget i c₂ := fun fuel rem w k hf hfn hrem =>
  (h fuel rem w k hf hfn (le_trans hle hrem)).imp_right fun _ => by omega

/-- A cost bound for every wire holds for the input wires. -/
theorem ArgPrevOk.toInput {budget i c : ℕ} (h : D.ArgPrevOk K budget i c) :
    D.InputArgPrevOk K budget i c := fun fuel rem w k hf hfn _ hrem => h fuel rem w k hf hfn hrem

/-- A cost bound for the input wires can be raised. -/
theorem InputArgPrevOk.mono {budget i c₁ c₂ : ℕ} (h : D.InputArgPrevOk K budget i c₁)
    (hle : c₁ ≤ c₂) : D.InputArgPrevOk K budget i c₂ := fun fuel rem w k hf hfn hw hrem =>
  (h fuel rem w k hf hfn hw (le_trans hle hrem)).imp_right fun _ => by omega

/-! ### Nodes without recursion -/

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem child_lt (hD : D.ChildrenEarlier) {i j f : ℕ} {x : DagNode WireExpr SubstExpr F}
    (hx : D.nodes[i]? = some x) (hf : i ≤ f) (hj : j ∈ x.children := by simp [DagNode.children]) :
    j < f :=
  (hD.lt hx hj).trans_le hf

-- Every cost bound below is positive, so a zero cutoff finishes with a miss before the search
-- examines the node.
private theorem argPrevDesc_of_pos {budget i cost fuel rem w k : ℕ} (hcost : 1 ≤ cost)
    (hf : i < fuel) (hfn : fuel ≤ D.nodes.length) (hr : cost ≤ rem)
    (step : ∀ fl r, i ≤ fl → fl + 1 ≤ D.nodes.length → fl ≤ D.nodes.length →
      cost ≤ r + 1 → k ≠ 0 →
      let res := D.argPrevDesc K D.allGates D.nodes.length budget (fl + 1) (r + 1) i w k
      res.1 ≠ .unknown ∧ r + 1 - cost ≤ res.2) :
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2 := by
  obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  by_cases hk : k = 0
  · simp only [argPrevDesc, hk, ↓reduceIte]
    exact ⟨by simp, by omega⟩
  · exact step fl r (Nat.le_of_lt_succ hf) hfn (by omega) hr hk

private theorem argPrevOk_one {budget i : ℕ}
    (step : ∀ fl r w k, k ≠ 0 →
      let res := D.argPrevDesc K D.allGates D.nodes.length budget (fl + 1) (r + 1) i w k
      res.1 ≠ .unknown ∧ r ≤ res.2) : D.ArgPrevOk K budget i 1 :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => step fl r w k hk

/-- A leaf costs one step. -/
theorem argPrevOk_leaf {budget i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) : D.ArgPrevOk K budget i 1 :=
  argPrevOk_one fun _ _ _ _ hk => by simp [argPrevDesc, hk, hx]

/-- A wiring costs one step. -/
theorem argPrevOk_wire {budget i n m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m f)) : D.ArgPrevOk K budget i 1 :=
  argPrevOk_one fun _ _ _ _ hk => by simp [argPrevDesc, hk, hx]

private theorem argPrevOk_subst {budget i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) : D.ArgPrevOk K budget i 1 :=
  argPrevOk_one fun _ _ _ _ hk => by simp [argPrevDesc, hk, hx]

/-- A propagation layer costs one step. -/
theorem argPrevOk_propagate {budget i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) : D.ArgPrevOk K budget i 1 :=
  argPrevOk_one fun _ _ _ _ hk => by simp [argPrevDesc, hk, hx]

/-- An appended code family costs one step. -/
theorem argPrevOk_pi {budget i n m : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.pi n m fam)) : D.ArgPrevOk K budget i 1 :=
  argPrevOk_one fun _ _ _ _ hk => by simp [argPrevDesc, hk, hx]

/-! ### Appended, parallel and replicated nodes -/

-- On a fixed wire a child may need much less than its bound for every wire.
private def ArgPrevAt (D : Dag WireExpr SubstExpr F) (K : DagCache) (budget i w cost : ℕ) :
    Prop :=
  ∀ fuel rem k, i < fuel → fuel ≤ D.nodes.length → cost ≤ rem →
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2

-- Only an input wire can need both children. The search pays for the right child first, then
-- for the left child on a miss, within the budget given for that wire.
private theorem argPrevOk_append_of_cost (hD : D.ChildrenEarlier) {budget i n c d Cc Cd C : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.ArgPrevOk K budget c Cc) (hd : D.ArgPrevOk K budget d Cd)
    (hsolo : 1 + max Cc Cd ≤ C)
    (hpair : ∀ w < n, ∃ left right, 1 + left + right ≤ C ∧
      ArgPrevAt D K budget c w left ∧ ArgPrevAt D K budget d w right) :
    D.ArgPrevOk K budget i C :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      have hclt : c < fl := child_lt hD hx hf
      have hdlt : d < fl := child_lt hD hx hf
      simp only [argPrevDesc, hk0, ↓reduceIte, hx]
      split_ifs
      · exact (hc fl r w (min k (K.arity c)) hclt hfn' (by omega)).imp_right fun _ => by omega
      · exact ⟨by simp, by omega⟩
      · exact (hd fl r (w - K.size c) (k - K.arity c) hdlt hfn' (by omega)).imp
          (PrevResult.shift_ne_unknown _) fun _ => by omega
      · exact (hc fl r w k hclt hfn' (by omega)).imp_right fun _ => by omega
      · obtain ⟨left, right, hsum, hleft, hright⟩ := hpair w (by omega)
        refine PrevResult.budget_fallback (r := r - right) (target := r + 1 - C)
          (hright fl r (k - K.arity c) hdlt hfn' (by omega)) (by omega) fun rem1 hrem1 => ?_
        exact (hleft fl rem1 (K.arity c) hclt hfn' (by omega)).imp_right fun _ => by omega

/-- Two appended codes cost one step more than both children together. -/
theorem argPrevOk_append (hD : D.ChildrenEarlier) {budget i n c d Cc Cd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.ArgPrevOk K budget c Cc) (hd : D.ArgPrevOk K budget d Cd) :
    D.ArgPrevOk K budget i (1 + Cc + Cd) :=
  argPrevOk_append_of_cost hD hx hc hd (by omega) fun w _ =>
    ⟨Cc, Cd, le_rfl, fun f r k => hc f r w k, fun f r k => hd f r w k⟩

/-- Two codes side by side cost one step more than the dearer child. -/
theorem argPrevOk_parallel (hD : D.ChildrenEarlier) {budget i n p a b Ca Cb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : D.ArgPrevOk K budget a Ca) (hb : D.ArgPrevOk K budget b Cb) :
    D.ArgPrevOk K budget i (1 + max Ca Cb) :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      have halt : a < fl := child_lt hD hx hf
      have hblt : b < fl := child_lt hD hx hf
      simp only [argPrevDesc, dagParallelPrev, hk0, ↓reduceIte, hx]
      split_ifs <;> first
        | exact ⟨by simp, by omega⟩
        | exact (ha fl r _ _ halt hfn' (by omega)).imp_right fun _ => by omega
        | exact (hb fl r _ _ hblt hfn' (by omega)).imp (PrevResult.shift_ne_unknown _)
            fun _ => by omega

/-- The input wires of two codes side by side cost one step more than the input wires of the
dearer child, when the children read the `n` and `p` inputs of the node. -/
theorem inputArgPrevOk_parallel (hD : D.ChildrenEarlier) {budget i n p a b Ca Cb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (haIn : D.inputs a = n) (hbIn : D.inputs b = p)
    (ha : D.InputArgPrevOk K budget a Ca) (hb : D.InputArgPrevOk K budget b Cb) :
    D.InputArgPrevOk K budget i (1 + max Ca Cb) :=
  fun _ _ w k hi hlen hw hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
      have halt : a < fl := child_lt hD hx hf
      have hblt : b < fl := child_lt hD hx hf
      simp only [argPrevDesc, dagParallelPrev, hk0, ↓reduceIte, hx]
      split_ifs <;> first
        | exact ⟨by simp, by omega⟩
        | exact (ha fl r _ _ halt hfn' (by omega) (by omega)).imp_right fun _ => by omega
        | exact (hb fl r _ _ hblt hfn' (by omega) (by omega)).imp (PrevResult.shift_ne_unknown _)
            fun _ => by omega

/-- Copies of a code cost one step more than the code. -/
theorem argPrevOk_replicate (hD : D.ChildrenEarlier) {budget i n m c Cc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n m c)) (hc : D.ArgPrevOk K budget c Cc) :
    D.ArgPrevOk K budget i (1 + Cc) :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      have hclt : c < fl := child_lt hD hx hf
      simp only [argPrevDesc, dagReplicatePrev, hk0, ↓reduceIte, hx]
      split_ifs <;> first
        | exact ⟨by simp, by omega⟩
        | exact (hc fl r _ _ hclt hfn' (by omega)).imp (PrevResult.shift_ne_unknown _)
            fun _ => by omega

/-! ### Compositions -/

-- A composed search either lists the outputs of `c` that carry the wire and searches `d` for each
-- of them, or hands `d` to the predicate search. Both retry `c` on a miss.
private theorem argPrevOk_comp_of_candidates (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n d c Bc Cc Cd CdIn : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hc : D.ArgPrevOk K budget c Cc) (hd : D.ArgPrevOk K budget d Cd)
    (hdIn : D.InputArgPrevOk K budget d CdIn)
    (hcandidates : ∀ f w, i ≤ f → f + 1 ≤ D.nodes.length → w < n + K.size c →
      (∃ os, D.outPreimagesDesc K D.allGates f c w = some os ∧ os.length ≤ Bc) ∨
      (D.outPreimagesDesc K D.allGates f c w = none ∧
        ∀ k, let sup := D.outSupportDesc K f c w
             D.argPrevPredDesc K D.allGates D.nodes.length f budget d [.out c none] w
               sup.1 sup.2 k ≠ .unknown)) :
    D.ArgPrevOk K budget i (1 + max Cd (Bc * CdIn + Cc)) :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hclt : c < fl := child_lt hD hx hf
      have hdlt : d < fl := child_lt hD hx hf
      have hdInputs : D.inputs d = (D.code c).2.length := (hB.comp i n d c hx).2
      have hRetry (r' : ℕ) (hr' : Cc ≤ r') (ht : r + 1 - (1 + max Cd (Bc * CdIn + Cc)) ≤ r' - Cc) :
          let res := D.argPrevDesc K D.allGates D.nodes.length budget fl r' c w (K.arity c)
          res.1 ≠ .unknown ∧ r + 1 - (1 + max Cd (Bc * CdIn + Cc)) ≤ res.2 :=
        (hc fl r' w (K.arity c) hclt hfn' hr').imp_right fun _ => by omega
      simp only [argPrevDesc, dagCompPrev, hk0, ↓reduceIte, hx]
      split_ifs
      · exact ⟨by simp, by omega⟩
      · exact (hd fl r (K.outputCount c + (w - (n + K.size c))) (k - K.arity c) hdlt hfn'
          (by omega)).imp (PrevResult.shift_ne_unknown _) fun _ => by omega
      · exact (hc fl r w k hclt hfn' (by omega)).imp_right fun _ => by omega
      rcases hcandidates fl w hf hfn (by omega) with ⟨os, hos, hlen⟩ | ⟨hnone, hpred⟩
      · rw [hos]
        cases os with
        | nil => exact hRetry r (by omega) (by omega)
        | cons o os =>
          dsimp only
          have hspec := outPreimagesDesc_spec hD hB hK fl c hclt w _ hos
          have hmul := Nat.mul_le_mul_right CdIn hlen
          have hL := PrevResult.budget_maxList (C := CdIn)
            (f := fun r' y => D.argPrevDesc K D.allGates D.nodes.length budget fl r' d y
              (k - K.arity c)) (o :: os) r
            (fun r' y hy => hdIn fl r' y _ hdlt hfn'
              (by rw [hdInputs]; exact ((hspec y).1 hy).1)) (by omega)
          exact PrevResult.budget_fallback (r := r - (o :: os).length * CdIn)
            (target := r + 1 - (1 + max Cd (Bc * CdIn + Cc))) hL (by omega)
            fun rem1 hrem1 => hRetry rem1 (by omega) (by omega)
      · rw [hnone]
        dsimp only
        cases hpr : D.argPrevPredDesc K D.allGates D.nodes.length fl budget d [.out c none] w
            (D.outSupportDesc K fl c w).1 (D.outSupportDesc K fl c w).2 (k - K.arity c) with
        | hit _ => dsimp only; exact ⟨by simp, by omega⟩
        | unknown => exact absurd hpr (hpred _)
        | miss => exact hRetry r (by omega) (by omega)

/-- **Composition through listed outputs.** If `Dag.outPreimagesDesc` lists at most `Bc` outputs
of the earlier code `c` for every wire, a composition costs one step more than the dearer of the
later code `d` and of `Bc` searches of the input wires of `d` followed by a search of `c`. -/
theorem argPrevOk_comp_outPre (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget i n d c Bc Cc Cd CdIn : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hPre : D.OutPreBound K c Bc)
    (hc : D.ArgPrevOk K budget c Cc) (hd : D.ArgPrevOk K budget d Cd)
    (hdIn : D.InputArgPrevOk K budget d CdIn) :
    D.ArgPrevOk K budget i (1 + max Cd (Bc * CdIn + Cc)) :=
  argPrevOk_comp_of_candidates hD hB hK hx hc hd hdIn fun f w hi hf _ =>
    Or.inl (hPre f w (child_lt hD hx hi) (by omega))

/-- **Composition after gates only.** If the table `Dag.allGates` marks the earlier code `c`, so
that every output of `c` is a gate wire, and `Dag.outPreimagesDesc` answers at `c` for every input
wire, then an input wire of the composition is never read by the later code, so it costs one step
more than at `c`. -/
theorem inputArgPrevOk_comp_allGates (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n d c CcIn : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAGc : D.allGates.getD c false = true)
    (hPreC : ∀ fuel w, c < fuel → fuel ≤ D.nodes.length → w < n →
      ∃ os, D.outPreimagesDesc K D.allGates fuel c w = some os)
    (hcIn : D.InputArgPrevOk K budget c CcIn) :
    D.InputArgPrevOk K budget i (1 + CcIn) :=
  fun _ _ w k hi hlen hw hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
      have hcn : D.inputs c = n := (hB.comp i n d c hx).1
      have hclt : c < fl := child_lt hD hx hf
      simp only [argPrevDesc, dagCompPrev, hk0, ↓reduceIte, hx,
        ite_eq_right (show ¬ n + K.size c ≤ w by omega)]
      by_cases hk : k ≤ K.arity c
      · rw [ite_eq_left hk]
        exact (hcIn fl r w k hclt hfn' (hcn ▸ hw) (by omega)).imp_right fun _ => by omega
      rw [ite_eq_right hk]
      obtain ⟨os, hos⟩ := hPreC fl w hclt hfn' hw
      have hnil : os = [] := List.eq_nil_iff_forall_not_mem.mpr fun o ho =>
        (hcn ▸ hw).not_ge (allGates_spec hD hB.toGateOutputArities c hAGc w
          (List.mem_of_getElem? ((outPreimagesDesc_spec hD hB hK fl c hclt w os hos o).1 ho).2))
      rw [hos, hnil]
      dsimp only
      exact (hcIn fl r w (K.arity c) hclt hfn' (hcn ▸ hw) (by omega)).imp_right fun _ => by omega

/-- **Composition after a substitution.** Let the earlier code `c` be a substitution `ρ` with
non-degenerate wire maps (so each input wire is carried by at most `ρ.fanout` outputs of `c`), and
let the predicate search in the later code `d` never answer `unknown` for the two constant gates of
`c`. Then the composition costs one step more than the dearer of `d` and of `ρ.fanout` searches of
the input wires of `d` followed by one step at `c`. -/
theorem argPrevOk_comp_subst (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget i n m d c Cd CdIn : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hxc : D.nodes[c]? = some (.subst n m ρ)) (hnd : ρ.Nondeg)
    (hd : D.ArgPrevOk K budget d Cd) (hdIn : D.InputArgPrevOk K budget d CdIn)
    (hPred : ∀ fuel w k, i ≤ fuel → fuel + 1 ≤ D.nodes.length → n ≤ w → w < n + 2 →
      let sup := D.outSupportDesc K fuel c w
      D.argPrevPredDesc K D.allGates D.nodes.length fuel budget d [.out c none] w
        sup.1 sup.2 k ≠ .unknown) :
    D.ArgPrevOk K budget i (1 + max Cd (ρ.fanout * CdIn + 1)) :=
  argPrevOk_comp_of_candidates hD hB hK hx (argPrevOk_subst hxc) hd hdIn fun f w hi hf hw => by
    have hc : c < f := child_lt hD hx hi
    obtain _ | f := f
    · omega
    by_cases hwn : w < n
    · exact Or.inl ⟨ρ.preimages w m, by simp [outPreimagesDesc, hxc, hwn],
        SubstExpr.length_preimages_le hnd w m⟩
    have hsc : K.size c = 2 := by rw [(hK c).1, hD.code_eq hxc]; simp [DagNode.eval]
    exact Or.inr ⟨by simp [outPreimagesDesc, hxc, hwn, show w < n + 2 by omega],
      fun k => hPred (f + 1) w k hi hf (by omega) (by omega)⟩

-- A composition after a wiring that outputs input wire `w` nowhere reads `w` only in the wiring,
-- which has no argument slots.
private theorem argPrevDesc_comp_wire_miss (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {budget i n d c m w : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.comp n d c)) (hcx : D.nodes[c]? = some (.wire n m f))
    (hwn : w < n) (hpre : f.preimages w m = []) :
    ArgPrevAt D K budget i w 2 := by
  have hSc : K.size c = 0 := by rw [(hK c).1, hD.code_eq hcx]; simp [DagNode.eval]
  have hAc : K.arity c = 0 := by rw [hK.arity_eq, hD.code_eq hcx]; simp [DagNode.eval, argWires]
  intro fuel rem k hi hlen hcost
  refine argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ _ hr hk0 => ?_
  obtain ⟨fl, rfl⟩ : ∃ fl', fl = fl' + 1 := ⟨fl - 1, by have := child_lt (j := c) hD hx hf; omega⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp [argPrevDesc, dagCompPrev, hk0, hx, hSc, Nat.not_le_of_gt hwn, hAc, outPreimagesDesc, hcx,
    hpre]

/-- **Two appended wirings that split the input wires.** Let the children of an append be
compositions after wirings `fL` and `fR` on the same `n` inputs. If every input wire is output
nowhere by `fL` or nowhere by `fR`, the append costs three steps more than the dearer child. -/
theorem argPrevOk_append_wireComp_disj (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {budget i n lc rc l rt sl sr mL mR Clc Crc : ℕ} {fL fR : WireExpr}
    (hx : D.nodes[i]? = some (.append n lc rc))
    (hlcx : D.nodes[lc]? = some (.comp n l sl)) (hrcx : D.nodes[rc]? = some (.comp n rt sr))
    (hslx : D.nodes[sl]? = some (.wire n mL fL)) (hsrx : D.nodes[sr]? = some (.wire n mR fR))
    (hlc : D.ArgPrevOk K budget lc Clc) (hrc : D.ArgPrevOk K budget rc Crc)
    (hdisj : ∀ w < n, fL.preimages w mL = [] ∨ fR.preimages w mR = []) :
    D.ArgPrevOk K budget i (3 + max Clc Crc) :=
  argPrevOk_append_of_cost hD hx hlc hrc (by omega) fun w hw => by
    rcases hdisj w hw with hL | hR
    · exact ⟨2, Crc, by omega, argPrevDesc_comp_wire_miss hD hK hlcx hslx hw hL,
        fun f r k => hrc f r w k⟩
    · exact ⟨Clc, 2, by omega, fun f r k => hlc f r w k,
        argPrevDesc_comp_wire_miss hD hK hrcx hsrx hw hR⟩

/-! ### Balanced nodes -/

/-- **Balanced node.** At a balanced node of `m ≥ 1` members, each with one output, joined by an
operator `op` with one output, the search costs at most
`1 + max 1 (3 * B) * (dagBalFuel m + 1) * (2 * Cop + 2)`, where `Cop` bounds the cost at `op` and
`B` bounds the number of members below `m` that `DagCodeFamilyPrev.inputMembers` lists for an
input wire. -/
theorem argPrevOk_balanced_one (hD : D.ChildrenEarlier) {budget i n op unit m B Cop : ℕ}
    {fam : F} (hx : D.nodes[i]? = some (.balanced n op unit m fam))
    (hm : 1 ≤ m) (hopOut : K.outputCount op = 1)
    (hfam : ∀ t < m, (DagCodeFamily.member fam t).2.length = 1)
    (hInB : ∀ w < n, ((DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)).length ≤ B)
    (hop : D.ArgPrevOk K budget op Cop) :
    D.ArgPrevOk K budget i (1 + max 1 (3 * B) * (dagBalFuel m + 1) * (2 * Cop + 2)) :=
  fun _ _ w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf _ hfn' hrem hk0 => by
      have hoplt : op < fl := child_lt hD hx hf
      simp only [argPrevDesc, hk0, ↓reduceIte, hx, ite_eq_right (show m ≠ 0 by omega), hopOut]
      have hopB (r' u lim) (hr' : Cop ≤ r') := hop fl r' u lim hoplt hfn' hr'
      have hscale {x : ℕ} (h : x ≤ 2 * max 1 (3 * B)) :
          x * ((dagBalFuel m + 1) * (Cop + 1)) ≤
            max 1 (3 * B) * (dagBalFuel m + 1) * (2 * Cop + 2) :=
        (Nat.mul_le_mul_right _ h).trans_eq (by ring)
      have hU : 1 ≤ (dagBalFuel m + 1) * (Cop + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      by_cases hwn : w < n
      · simp only [hwn, ↓reduceIte]
        set ts := (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)
        have hcnt : ts.countP (fun t => decide (0 ≤ t ∧ t < 0 + m)) ≤ B :=
          List.countP_le_length.trans (hInB w hwn)
        have hsc := hscale (x := 3 * ts.countP (fun t => decide (0 ≤ t ∧ t < 0 + m)) + 1)
          (by omega)
        have e : (3 * ts.countP (fun t => decide (0 ≤ t ∧ t < 0 + m)) + 1) *
            ((dagBalFuel m + 1) * (Cop + 1)) =
            3 * ts.countP (fun t => decide (0 ≤ t ∧ t < 0 + m)) * (dagBalFuel m + 1) * (Cop + 1) +
              (dagBalFuel m + 1) * (Cop + 1) := by ring
        refine (dagBalArgPrev_budget_input hopB hfam (dagBalFuel m) r 0 m w k hwn hm (by omega)
          (two_mul_le_two_pow_dagBalFuel m) ?_).imp_right (le_trans ?_) <;> omega
      · simp only [hwn, ↓reduceIte]
        have hsc := hscale (x := 1) (by omega)
        refine (dagBalArgPrev_budget_gate hopB hfam (dagBalFuel m) r 0 m w k (by omega) hm
          (by omega) (two_mul_le_two_pow_dagBalFuel m) ?_).imp_right (le_trans ?_) <;> omega

end Cslib.Circuits.Boolean.Dag
