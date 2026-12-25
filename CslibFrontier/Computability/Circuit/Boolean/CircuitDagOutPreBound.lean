/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSearchBudget
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Output preimage bounds at the nodes of a `Dag`

At a composition, the previous argument slot search `Dag.argPrevDesc` looks up a wire of the
earlier code once for every output of that code which carries it. `Dag.OutPreBound D K i B` says
that `Dag.outPreimagesDesc` lists at most `B` such outputs of node `i` for every wire, and the
cost bound `Dag.argPrevOk_comp_outPre` takes it as a hypothesis. This file derives such bounds at
a node from its kind and from bounds at its children.

* A leaf lists every output carrying the wire, so its bound is its output count, or one when its
  outputs are distinct. A wiring with non-degenerate wire map `f` has bound `f.fanout`, or one
  when `f` is injective on its outputs. A propagation layer has bound one.
* Two appended codes add their bounds. They take the larger one when no input wire is output by
  both, for example when the two children are compositions after wirings that split the input
  wires. Codes side by side take the larger bound, and copies keep the bound of the copied code.
* At a composition each of the at most `Bc` outputs of the earlier code that carry a wire is
  looked up in the later code, so the bound is `max Bd (Bc * Bd)`. When `Dag.allGates` marks the
  later code, no input wire is looked up there, and the bound is that of the later code.
* An appended family has bound one when its members have one output each and
  `DagCodeFamilyGates.outputsAllGates` certifies that their outputs avoid the input block. A
  balanced node of at least one member is bounded by its own output count.

The lookup itself can fail only at a substitution node, which answers `none` for its two shared
constant wires, or when the fuel runs out. `Dag.noSubst` tabulates, in one pass like
`Dag.allGates`, the nodes from which no substitution node can be reached. It is a cheap sufficient
test, not a necessary one: it also rejects a node whose substitution is never visited. At a node it
marks, the lookup succeeds whenever its fuel exceeds the node. Under the validity conditions of
`Dag.outPreimagesDesc_spec`, it answers `some []` there for a wire past the node's inputs and
gates.

## Main definitions

* `DagNode.noSubstStep`, `Dag.noSubst`: the table of nodes without a substitution below them.

## Main results

* `Dag.outPreBound_shiftE`: a wiring by a translation, such as the identity, has bound one.
* `Dag.outPreBound_append`: two appended codes have the sum of the bounds of the children.
* `Dag.outPreBound_append_disj`: two appended codes have the larger bound of the children when
  no input wire is output by both.
* `Dag.outPreBound_append_wireComp_disj`: an append of two compositions after wirings has the
  larger bound of the children when no input wire is output by both wirings.
* `Dag.outPreBound_parallel`, `Dag.outPreBound_replicate`: codes side by side have the larger
  bound of the children, and copies of a code have the bound of the code.
* `Dag.outPreBound_comp`: a composition has bound `max Bd (Bc * Bd)` when its earlier code has
  bound `Bc` and its later code bound `Bd`.
* `Dag.outPreBound_comp_mul`, `Dag.argPrevOk_comp_mul`: when `1 ≤ Bc`, a composition has bound
  `Bc * Bd` and search cost `1 + Bc * Cd + Cc`.
* `Dag.outPreBound_comp_allGates`: a composition has the bound of its later code when
  `Dag.allGates` marks the later code.
* `Dag.outPreBound_pi_allGates_one`: an appended family has bound one when every member has one
  output and `DagCodeFamilyGates.outputsAllGates` accepts the family.
* `Dag.outPreBound_balanced`: a balanced node of at least one member is bounded by its output
  count.
* `Dag.outPreimagesDesc_isSome_of_noSubst`: at a node marked in `Dag.noSubst`, with fuel above the
  node, the lookup succeeds for every wire and every table `AG`. No order condition on the `Dag`
  is needed.
* `Dag.outPreimagesDesc_eq_some_nil_of_noSubst`: on a `Dag` whose children precede their parents
  and whose wires are bounded, with a valid cache and the `Dag.allGates` table, the lookup at such a
  node `i < fuel` answers `some []` for every wire `w ≥ D.inputs i + K.size i`.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open Circuit

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]
  {D : Dag WireExpr SubstExpr F} {K : DagCache}

-- With zero fuel there is nothing to bound, so a bound needs only the successor fuels.
private theorem outPreBound_of_succ {i B : ℕ}
    (h : ∀ f w, i ≤ f → f + 1 ≤ D.nodes.length →
      ∃ os, D.outPreimagesDesc K D.allGates (f + 1) i w = some os ∧ os.length ≤ B) :
    D.OutPreBound K i B
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, w, hf, hfn => h f w (Nat.le_of_lt_succ hf) hfn

/-! ### Nodes without children -/

/-- A leaf lists at most its output count of outputs for every wire. -/
theorem outPreBound_leaf {i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) : D.OutPreBound K i cd.2.length :=
  outPreBound_of_succ fun _ w _ _ => ⟨(List.range cd.2.length).filter fun o => cd.2[o]? == some w,
    by simp [outPreimagesDesc, hx], (List.length_filter_le _ _).trans (by simp)⟩

/-- A leaf with distinct outputs lists at most one output for every wire. -/
theorem outPreBound_leaf_nodup {i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hnd : cd.2.Nodup) : D.OutPreBound K i 1 := by
  refine outPreBound_of_succ fun _ w _ _ => ⟨(List.range cd.2.length).filter fun o =>
    cd.2[o]? == some w, by simp [outPreimagesDesc, hx], ?_⟩
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_le_one]
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
  exact fun a ha b hb => (hnd.getElem?_inj ha.1).1 (ha.2.trans hb.2.symm)

/-- A wiring with a non-degenerate wire map `f` lists at most `f.fanout` outputs for every
wire. -/
theorem outPreBound_wire {i n m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m f)) (hnd : f.Nondeg) : D.OutPreBound K i f.fanout :=
  outPreBound_of_succ fun _ w _ _ =>
    ⟨f.preimages w m, by simp [outPreimagesDesc, hx], f.length_preimages_le hnd w m⟩

/-- A wiring whose wire map is injective on its `m` outputs lists at most one output for every
wire. -/
theorem outPreBound_wire_inj {i n m : ℕ} {f : WireExpr} (hx : D.nodes[i]? = some (.wire n m f))
    (hinj : ∀ a < m, ∀ b < m, f.eval a = f.eval b → a = b) : D.OutPreBound K i 1 :=
  outPreBound_of_succ fun _ w _ _ =>
    ⟨f.preimages w m, by simp [outPreimagesDesc, hx], WireExpr.length_preimages_le_one hinj w⟩

/-- A wiring by a translation `WireExpr.shiftE s`, such as the identity `WireExpr.idE`, lists at
most one output for every wire. -/
theorem outPreBound_shiftE {i n m s : ℕ} (hx : D.nodes[i]? = some (.wire n m (.shiftE s))) :
    D.OutPreBound K i 1 :=
  outPreBound_wire_inj hx fun _ _ _ _ h => by simpa using h

/-- A propagation layer lists at most one output for every wire. -/
theorem outPreBound_propagate {i count : ℕ} (hx : D.nodes[i]? = some (.propagate count)) :
    D.OutPreBound K i 1 :=
  outPreBound_of_succ fun _ w _ _ => by
    unfold outPreimagesDesc; rw [hx]; dsimp only
    split_ifs <;> exact ⟨_, rfl, by simp⟩

/-! ### Appended, parallel and replicated nodes -/

-- An input wire may be output by both children. Every other wire is output by one child only,
-- so the larger bound of the children suffices for it.
private theorem outPreBound_append_of (hD : D.ChildrenEarlier) {i n c d Bc Bd B : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.OutPreBound K c Bc) (hd : D.OutPreBound K d Bd) (hsolo : max Bc Bd ≤ B)
    (hpair : ∀ f w osL osR, c < f → d < f → w < n →
      D.outPreimagesDesc K D.allGates f c w = some osL →
      D.outPreimagesDesc K D.allGates f d w = some osR →
      osL.length ≤ Bc → osR.length ≤ Bd → osL.length + osR.length ≤ B) :
    D.OutPreBound K i B := outPreBound_of_succ fun f w hf hfn => by
  have hclt : c < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  have hdlt : d < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  obtain ⟨osL, hL, hlL⟩ := hc f w hclt (by omega)
  unfold outPreimagesDesc; rw [hx]; dsimp only; rw [hL]
  by_cases hw : w < n
  · obtain ⟨osR, hR, hlR⟩ := hd f w hdlt (by omega)
    rw [ite_eq_left (by omega : w < n + K.size c), ite_eq_left hw, hR]
    exact ⟨_, rfl, by simpa using hpair f w osL osR hclt hdlt hw hL hR hlL hlR⟩
  rw [ite_eq_right hw]
  split_ifs
  · exact ⟨_, rfl, by simp; omega⟩
  · obtain ⟨osR, hR, hlR⟩ := hd f (w - K.size c) hdlt (by omega)
    rw [hR]; exact ⟨_, rfl, by simp; omega⟩

/-- Two appended codes list at most the sum of their bounds for every wire. -/
theorem outPreBound_append (hD : D.ChildrenEarlier) {i n c d Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.OutPreBound K c Bc) (hd : D.OutPreBound K d Bd) :
    D.OutPreBound K i (Bc + Bd) :=
  outPreBound_append_of hD hx hc hd (by omega) fun _ _ _ _ _ _ _ _ _ hl hr => by omega

/-- **Disjoint append.** If every input wire is output by at most one of two appended codes, the
append lists at most the larger of their bounds for every wire. -/
theorem outPreBound_append_disj (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {i n c d Bc Bd : ℕ} (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.OutPreBound K c Bc) (hd : D.OutPreBound K d Bd)
    (hdisj : ∀ w < n, (∀ o : ℕ, (D.code c).2[o]? ≠ some w) ∨
      (∀ o : ℕ, (D.code d).2[o]? ≠ some w)) :
    D.OutPreBound K i (max Bc Bd) :=
  outPreBound_append_of hD hx hc hd le_rfl fun f w osL osR hcf hdf hw hL hR hlL hlR => by
    have empty {j : ℕ} {os : List ℕ} (hj : j < f)
        (he : D.outPreimagesDesc K D.allGates f j w = some os)
        (hmiss : ∀ o : ℕ, (D.code j).2[o]? ≠ some w) : os = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun o ho =>
        hmiss o ((outPreimagesDesc_spec hD hB hK f j hj w os he o).1 ho).2
    rcases hdisj w hw with hLnone | hRnone
    · rw [empty hcf hL hLnone]; simp; omega
    · rw [empty hdf hR hRnone]; simp; omega

/-- Two codes side by side list at most the larger of their bounds for every wire. -/
theorem outPreBound_parallel (hD : D.ChildrenEarlier) {i n p a b Ba Bb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : D.OutPreBound K a Ba) (hb : D.OutPreBound K b Bb) :
    D.OutPreBound K i (max Ba Bb) := outPreBound_of_succ fun f w hf hfn => by
  have halt : a < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  have hblt : b < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  unfold outPreimagesDesc; rw [hx]; dsimp only
  split_ifs <;> first
    | (obtain ⟨os, h, hl⟩ := ha f _ halt (by omega); exact ⟨os, h, hl.trans (le_max_left _ _)⟩)
    | (obtain ⟨os, h, hl⟩ := hb f _ hblt (by omega); rw [h]; exact ⟨_, rfl, by simp; omega⟩)

/-- Copies of a code list at most the bound of the code for every wire. -/
theorem outPreBound_replicate (hD : D.ChildrenEarlier) {i n k c Bc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c)) (hc : D.OutPreBound K c Bc) :
    D.OutPreBound K i Bc := outPreBound_of_succ fun f w hf hfn => by
  have hclt : c < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  unfold outPreimagesDesc; rw [hx]; dsimp only
  split_ifs <;> first
    | exact ⟨[], rfl, Nat.zero_le _⟩
    | (obtain ⟨os, h, hl⟩ := hc f _ hclt (by omega); rw [h]; exact ⟨_, rfl, by simpa using hl⟩)

/-! ### Compositions -/

private theorem outPreimagesCollect_bound {f : ℕ → Option (List ℕ)} {B : ℕ}
    (hf : ∀ o, ∃ xs, f o = some xs ∧ xs.length ≤ B) :
    ∀ os : List ℕ, ∃ ys, outPreimagesCollect f os = some ys ∧ ys.length ≤ os.length * B
  | [] => ⟨[], rfl, by simp⟩
  | o :: rest => by
    obtain ⟨xs, hxs, hxl⟩ := hf o
    obtain ⟨ys, hys, hyl⟩ := outPreimagesCollect_bound hf rest
    refine ⟨xs ++ ys, by simp [outPreimagesCollect, hxs, hys], ?_⟩
    simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Composition.** If the earlier code `c` lists at most `Bc` outputs and the later code `d` at
most `Bd` outputs for every wire, the composition lists at most `max Bd (Bc * Bd)`. -/
theorem outPreBound_comp (hD : D.ChildrenEarlier) {i n d c Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hc : D.OutPreBound K c Bc) (hd : D.OutPreBound K d Bd) :
    D.OutPreBound K i (max Bd (Bc * Bd)) := outPreBound_of_succ fun f w hf hfn => by
  have hdlt : d < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  have hclt : c < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  unfold outPreimagesDesc; rw [hx]; dsimp only
  split_ifs
  · obtain ⟨os, h, hl⟩ := hd f (K.outputCount c + (w - (n + K.size c))) hdlt (by omega)
    exact ⟨os, h, hl.trans (le_max_left _ _)⟩
  · exact ⟨[], rfl, Nat.zero_le _⟩
  · obtain ⟨os, hos, hlC⟩ := hc f w hclt (by omega)
    rw [hos]; dsimp only
    obtain ⟨ys, hys, hlY⟩ := outPreimagesCollect_bound (fun o => hd f o hdlt (by omega)) os
    rw [hys]; simp only [Option.map_some]
    exact ⟨ys.dedup, rfl, (List.dedup_sublist _).length_le.trans
      (hlY.trans ((Nat.mul_le_mul_right Bd hlC).trans (le_max_right _ _)))⟩

/-- At a composition whose earlier code has a positive bound `Bc`, the bound is `Bc * Bd`. -/
theorem outPreBound_comp_mul (hD : D.ChildrenEarlier) {i n d c Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hBc : 1 ≤ Bc)
    (hc : D.OutPreBound K c Bc) (hd : D.OutPreBound K d Bd) : D.OutPreBound K i (Bc * Bd) :=
  (outPreBound_comp hD hx hc hd).mono (max_le (Nat.le_mul_of_pos_left _ hBc) le_rfl)

/-- At a composition whose earlier code `c` has a positive bound `Bc`, the search costs at most
`1 + Bc * Cd + Cc`, where `Cc` and `Cd` are the costs at `c` and at the later code `d`. -/
theorem argPrevOk_comp_mul (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget i n d c Bc Cc Cd : ℕ} (hx : D.nodes[i]? = some (.comp n d c)) (hBc : 1 ≤ Bc)
    (hPre : D.OutPreBound K c Bc) (hc : D.ArgPrevOk K budget c Cc)
    (hd : D.ArgPrevOk K budget d Cd) : D.ArgPrevOk K budget i (1 + Bc * Cd + Cc) :=
  (argPrevOk_comp_outPre hD hB hK hx hPre hc hd hd.toInput).mono <| by
    have : Cd ≤ Bc * Cd := Nat.le_mul_of_pos_left _ hBc
    omega

/-- **Composition into gates.** If `Dag.allGates` marks the later code `d`, the composition lists
at most the bound of `d` for every wire, whatever the earlier code. -/
theorem outPreBound_comp_allGates (hD : D.ChildrenEarlier) {i n d c Bd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAG : D.allGates.getD d false = true)
    (hd : D.OutPreBound K d Bd) : D.OutPreBound K i Bd := outPreBound_of_succ fun f w hf hfn => by
  have hdlt : d < f := (hD.lt hx (by simp [DagNode.children])).trans_le hf
  unfold outPreimagesDesc; rw [hx]; dsimp only
  split_ifs
  · exact hd f (K.outputCount c + (w - (n + K.size c))) hdlt (by omega)
  · exact ⟨[], rfl, Nat.zero_le _⟩

omit [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
/-- A composition after a wiring `f` that sends none of its `m` outputs to the input wire
`w < n` has no output carrying `w`. -/
theorem code_comp_wire_ne (hD : D.ChildrenEarlier) {i n d c m w : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.comp n d c)) (hcx : D.nodes[c]? = some (.wire n m f))
    (hwn : w < n) (hpre : f.preimages w m = []) (o : ℕ) : (D.code i).2[o]? ≠ some w := by
  intro ho
  rw [hD.code_eq hx] at ho
  simp only [DagNode.eval, getElem?_compCode_snd, Option.map_eq_some_iff] at ho
  obtain ⟨v, hv, hcw⟩ := ho
  have hcm : (D.code c).2.length = m := by rw [hD.code_eq hcx]; simp [DagNode.eval]
  have hc1 : (D.code c).1.length = 0 := by rw [hD.code_eq hcx]; simp [DagNode.eval]
  unfold compCodeWire at hcw
  split_ifs at hcw with hvm
  · rw [List.getD_eq_getElem?_getD, hD.code_eq hcx] at hcw
    simp only [DagNode.eval, getElem?_map_range, show v < m by omega, ↓reduceIte,
      WireExpr.wire_eq_eval, Option.getD_some] at hcw
    have hmem : v ∈ f.preimages w m := WireExpr.mem_preimages.2 ⟨by omega, hcw⟩
    rw [hpre] at hmem; cases hmem
  · omega

/-- **Two appended wirings that split the input wires.** Let the children of an append be
compositions after wirings `fL` and `fR` on the same `n` inputs. If every input wire is output
nowhere by `fL` or nowhere by `fR`, the append lists at most the larger bound of its children. -/
theorem outPreBound_append_wireComp_disj (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {i n lc rc l rt sl sr mL mR Bl Br : ℕ} {fL fR : WireExpr}
    (hx : D.nodes[i]? = some (.append n lc rc))
    (hlcx : D.nodes[lc]? = some (.comp n l sl)) (hrcx : D.nodes[rc]? = some (.comp n rt sr))
    (hslx : D.nodes[sl]? = some (.wire n mL fL)) (hsrx : D.nodes[sr]? = some (.wire n mR fR))
    (hlc : D.OutPreBound K lc Bl) (hrc : D.OutPreBound K rc Br)
    (hdisj : ∀ w < n, fL.preimages w mL = [] ∨ fR.preimages w mR = []) :
    D.OutPreBound K i (max Bl Br) :=
  outPreBound_append_disj hD hB hK hx hlc hrc fun w hw =>
    (hdisj w hw).imp (code_comp_wire_ne hD hlcx hslx hw) (code_comp_wire_ne hD hrcx hsrx hw)

/-! ### Families -/

/-- An appended family of `k` members with one output each, whose outputs avoid the input block
as `DagCodeFamilyGates.outputsAllGates` certifies, lists at most one output for every wire. -/
theorem outPreBound_pi_allGates_one {i n k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (hAG : DagCodeFamilyGates.outputsAllGates fam n k = true)
    (hout : ∀ t < k, (DagCodeFamily.member fam t).2.length = 1) :
    D.OutPreBound K i 1 := outPreBound_of_succ fun f w _ _ => by
  unfold outPreimagesDesc; rw [hx]; dsimp only
  split_ifs with h1 h2
  · obtain ⟨ht, -, -⟩ := Algorithms.Lean.locateBlock_spec h2
      (by simp [DagCodeFamilySums.memberSizeSum_eq, dagPrefix])
    exact ⟨_, rfl, by
      simpa only [List.length_map] using
        (List.length_filter_le _ _).trans (by rw [List.length_range, hout _ ht])⟩
  · exact ⟨[], rfl, Nat.zero_le _⟩
  · refine ⟨_, rfl, (List.dedup_sublist _).length_le.trans ?_⟩
    have hnil : ((DagCodeFamilyPrev.inputMembers fam n k w).filter (· < k)).flatMap (fun t =>
        ((List.range (DagCodeFamily.member fam t).2.length).filter
          fun r => (DagCodeFamily.member fam t).2[r]? == some w).map
            (memberOutputSum fam t + ·)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro t ht
      have htk : t < k := of_decide_eq_true (List.mem_filter.1 ht).2
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro r _; simp only [beq_iff_eq]; intro heq
      have hge := DagCodeFamilyGates.outputsAllGates_spec fam n k hAG t htk w
        (List.mem_of_getElem? heq)
      omega
    rw [hnil]; simp

/-- A balanced node of at least one member lists at most its output count of outputs for every
wire. -/
theorem outPreBound_balanced {i n op unit k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hk : 1 ≤ k) :
    D.OutPreBound K i (K.outputCount i) := outPreBound_of_succ fun f w _ _ => by
  unfold outPreimagesDesc; rw [hx]; dsimp only; rw [ite_eq_right (by omega)]
  exact ⟨_, rfl, (List.length_filter_le _ _).trans (by simp)⟩

end Cslib.Circuits.Boolean.Dag

/-! ### Nodes without substitutions below them -/

namespace Cslib.Circuits.Boolean

namespace DagNode

variable {W S F : Type*}

/-- One step of `Dag.noSubst`: `false` at a substitution node, `true` at the other nodes without
children, and the conjunction of the entries `get j` of the children `j` otherwise. -/
@[expose] def noSubstStep (x : DagNode W S F) (get : ℕ → Bool) : Bool :=
  match x with
  | .subst .. => false
  | .leaf .. | .gen .. | .wire .. | .propagate .. | .pi .. => true
  | .replicate _ _ c => get c
  | .append _ a b | .parallel _ _ a b | .comp _ a b | .balanced _ a b _ _ => get a && get b

private theorem noSubstStep_congr (x : DagNode W S F) {g g' : ℕ → Bool}
    (h : ∀ j ∈ x.children, g j = g' j) : x.noSubstStep g = x.noSubstStep g' := by
  cases x <;> simp_all [noSubstStep, children]

end DagNode

namespace Dag

/-- Per-node Boolean table: `true` at node `i` when no substitution node can be reached from it.
Missing nodes, and references to nodes that are not earlier, count as `false`. -/
@[expose] def noSubst {W S F : Type*} (D : Dag W S F) : List Bool :=
  D.table DagNode.noSubstStep false

/-- At a present node the entry of `Dag.noSubst` is the step on the children's entries. -/
theorem ChildrenEarlier.noSubst_eq {W S F : Type*} {D : Dag W S F} (hD : D.ChildrenEarlier)
    {i : ℕ} {x : DagNode W S F} (hx : D.nodes[i]? = some x) :
    D.noSubst.getD i false = x.noSubstStep (fun j => D.noSubst.getD j false) := by
  simp only [noSubst, getD_table]
  exact D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ => x.noSubstStep_congr

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]
  {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-- `Dag.outPreimagesDesc` succeeds at a node marked in `Dag.noSubst` for every wire, every table
`AG` and every fuel above the node. The table marks a node only when its children are earlier
nodes that it marks too, so no order condition on the `Dag` is needed. -/
theorem outPreimagesDesc_isSome_of_noSubst {AG : List Bool} :
    ∀ fuel i, i < fuel → D.noSubst.getD i false = true →
      ∀ w, (D.outPreimagesDesc K AG fuel i w).isSome
  | 0, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, hns, w => by
    rcases hx : D.nodes[i]? with _ | x
    · simp [outPreimagesDesc, hx]
    rw [noSubst, getD_table, D.fold_eq_of_getElem? _ _ hx] at hns
    -- An entry read by the step is `true` only at an earlier node marked in the table.
    have ih (j : ℕ) (hj : (if j < i then D.fold DagNode.noSubstStep false j else false) = true)
        (w' : ℕ) : (D.outPreimagesDesc K AG fuel j w').isSome := by
      split_ifs at hj with hlt
      exact outPreimagesDesc_isSome_of_noSubst fuel j (by omega) ((D.getD_table _ _ j).trans hj) w'
    rw [outPreimagesDesc, hx]
    cases x with simp only [DagNode.noSubstStep, Bool.and_eq_true] at hns
    | subst => simp at hns
    | leaf | gen | wire => rfl
    | propagate | pi =>
      dsimp only
      split_ifs <;> rfl
    | balanced _ op unit k fam =>
      dsimp only
      split_ifs
      · exact ih unit hns.2 w
      · rfl
    | replicate n k c =>
      have hc := ih c hns
      dsimp only
      split_ifs <;> simp only [Option.isSome_some, Option.isSome_map, hc]
    | parallel n p a b =>
      have ha := ih a hns.1
      have hb := ih b hns.2
      dsimp only
      split_ifs <;> simp only [Option.isSome_map, ha, hb]
    | append n c d =>
      obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp (ih c hns.1 w)
      have hd := ih d hns.2
      obtain ⟨_, hw⟩ := Option.isSome_iff_exists.mp (hd w)
      obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp (hd (w - K.size c))
      dsimp only
      rw [hc, hw, hs]
      split_ifs <;> rfl
    | comp n d c =>
      have hd := ih d hns.1
      dsimp only
      split_ifs
      · exact hd _
      · rfl
      · obtain ⟨os, hc⟩ := Option.isSome_iff_exists.mp (ih c hns.2 w)
        simp only [hc, Option.isSome_map]
        clear hc
        induction os with
        | nil => rfl
        | cons o rest ihr =>
          obtain ⟨_, ho⟩ := Option.isSome_iff_exists.mp (hd o)
          obtain ⟨_, hr⟩ := Option.isSome_iff_exists.mp ihr
          simp only [outPreimagesCollect, ho, hr, Option.isSome_some]

/-- In a `Dag` whose children precede their parents and whose wires are bounded, with a valid cache
and the `Dag.allGates` table, the lookup at a node `i < fuel` marked in `Dag.noSubst` answers
`some []` for every wire `w ≥ D.inputs i + K.size i`. -/
theorem outPreimagesDesc_eq_some_nil_of_noSubst (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {fuel i w : ℕ} (hi : i < fuel) (hns : D.noSubst.getD i false = true)
    (hw : D.inputs i + K.size i ≤ w) :
    D.outPreimagesDesc K D.allGates fuel i w = some [] := by
  obtain ⟨os, hres⟩ :=
    Option.isSome_iff_exists.mp (outPreimagesDesc_isSome_of_noSubst fuel i hi hns w)
  refine hres.trans (congrArg some (List.eq_nil_iff_forall_not_mem.mpr fun o ho => ?_))
  have hspec := (outPreimagesDesc_spec hD hB hK fuel i hi w os hres o).1 ho
  have hlt := (hB.code i).2 w (List.mem_of_getElem? hspec.2)
  rw [← (hK i).1] at hlt
  exact hw.not_gt hlt

end Dag

end Cslib.Circuits.Boolean
