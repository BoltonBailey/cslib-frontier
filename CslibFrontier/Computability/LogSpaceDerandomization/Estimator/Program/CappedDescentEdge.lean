/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentEdge
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStepNeed

/-!
# The edge procedure of the capped descent

The edge procedure of the descent tour (`PositionDescent.descent_edgeHyp`) has hypotheses on the
layout of the global registers, on the widths of the registers and on the procedures it calls.
For the descent of the final positions with its starts below `K` (`capDescent`) this file
discharges the following of them:

* the layout (`CtxRb`): the global registers have a fixed length, hold the cursor in one
  register, the packed node in another, a context in a third, fixed values in the kept registers
  (such as the stack of a visit), and `0` in every other register (`capZ`), so that the cursor
  and the state are unique. The procedures are the same for the tours
  of all rows, so the context names the root row of the tour: the tour of a lower row, which a
  line of the descent runs as its move, writes its own context there;
* the widths: the digits of the local registers of the step and predecessor procedures at a legal
  node are linear in the budget of the root row (`PositionDescent.szPre_le`), since the bounds of
  the rows, the group codes and the records are paid by the slacks (`PositionDescent.Budgeted`),
  and the slacks of `capDescent` by the budgets;
* the ports of the legal nodes are below the radix `B` of the packing;
* the step and predecessor procedures have different numbers, since their bodies differ.

It assumes the rest: the row procedures (`PositionDescent.RowHyp`, `PositionDescent.PreRowHyp`)
and their budget, the primitives, the bodies at their numbers, a radix with `7 ≤ B` and `K ≤ B`
(for example `max 7 K`), and widths `W` and `G` above the bounds `szBound` and of the layout.

## Main definitions

* `capZ`, `CtxRb`: the scratch registers and the layout of the global registers.
* `PositionDescent.szBound`: the bound on the digits of the local registers.

## Main results

* `PositionDescent.szPre_le`: the digits of a legal node by the budget of the root row.
* `capDescent_need`: the budget of the step and predecessor procedures of the capped descent by
  the budget of the root row, with the factor of `capDescent_budgeted`.
* `capDescent_edgeHyp`: the edge procedure of the capped descent meets `EdgeHyp`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ} {budget : ρ → ℕ}
  {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- A bound on the binary digits of the local registers of the step and predecessor procedures,
linear in the budget `M` of the root row. -/
noncomputable def szBound (α M ports tokens B : ℕ) : ℕ :=
  40 * (α * (M + 1)) + 81 * (M + 1) + 40 * Nat.size ports + 16 * Nat.size tokens +
    31 * Nat.size B + 300

private theorem le_two_pow_of_size {n m : ℕ} (h : ∀ o < n, Nat.size o ≤ m) : n ≤ 2 ^ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have := Nat.size_le.mp (h (n - 1) (by omega))
    omega

section Bounds

variable (hBud : D.Budgeted budget slack α)
  (hrep : ∀ c ℓ, ∃ ℓ', ℓ' < D.groups c ∧ D.ordinals c ℓ = D.ordinals c ℓ' ∧
    D.terms c ℓ = D.terms c ℓ')
  (hsl : ∀ c ℓ, slack c ℓ ≤ budget c + 1)

include hBud hrep hsl in
/-- The bounds of a row of budget at most `M` are at most `2 ^ (α (M + 1))`. -/
private theorem row_vals_le {c : ρ} {M : ℕ} (hc : budget c ≤ M) (ℓ : ℕ) :
    D.ordinals c ℓ ≤ 2 ^ (α * (M + 1)) ∧ D.terms c ℓ ≤ 2 ^ (α * (M + 1)) ∧
      D.groups c ≤ 2 ^ (α * (M + 1)) := by
  obtain ⟨ℓ', hℓ', ho, ht⟩ := hrep c ℓ
  have hs : α * slack c ℓ' ≤ α * (M + 1) := Nat.mul_le_mul_left α ((hsl c ℓ').trans (by omega))
  refine ⟨ho ▸ le_two_pow_of_size fun o hlt => ?_, ht ▸ le_two_pow_of_size fun e hlt => ?_, ?_⟩
  · have := hBud.walk_le hℓ' hlt
    omega
  · have := hBud.term_le hℓ' hlt
    omega
  · refine le_two_pow_of_size fun l hl => ?_
    have := hBud.pop_le (n := 1) hl (by omega)
    have := Nat.mul_le_mul_left α ((hsl c l).trans (show budget c + 1 ≤ M + 1 by omega))
    omega

include hBud hrep hsl in
/-- The bounds of a group of a row are at most `6 * 2 ^ (α (M + 1))` for the budget `M` of the
root row. -/
private theorem bndAt_le (rs : List Record) (ℓ : ℕ) :
    D.bndAt root rs ℓ ≤ 6 * 2 ^ (α * (budget root + 1)) := by
  unfold bndAt
  rcases hc : D.row root rs with _ | c
  · simp
  · have hM := row_budget_le hBud hc
    have h0 := row_vals_le hBud hrep hsl hM ℓ
    have h1 := row_vals_le hBud hrep hsl hM (ℓ - 1)
    have h2 := row_vals_le hBud hrep hsl hM (ℓ + 1)
    simp only [Option.elim, rowBnd]
    omega

include hBud hrep hsl in
/-- The port bound of the child row of a line is at most `2 ^ (α (M + 1))` for the budget `M` of
the root row. -/
private theorem childBnd_le (rs : List Record) (ℓ e : ℕ) :
    D.childBnd root rs ℓ e ≤ 2 ^ (α * (budget root + 1)) := by
  unfold childBnd
  rcases hl : D.lineAt root rs ℓ e with _ | l
  · simp
  rcases hq : l.child with _ | ⟨c', q⟩
  · simp [hq]
  obtain ⟨c, hc, hl'⟩ := lineAt_eq_some.mp hl
  have h1 := row_budget_le hBud hc
  have h2 := hBud.child_le hl' hq
  simpa [hq] using (row_vals_le hBud hrep hsl (c := c') (M := budget root) (by omega) 0).1

include hBud hrep hsl in
/-- **The bounds of a node** are below `2 ^ (size tokens + size ports + α (M + 1) + 4)` for the
budget `M` of the root row. -/
private theorem bnd_lt (k : Node) : D.bnd root k <
    2 ^ (Nat.size D.tokens + Nat.size D.ports + α * (budget root + 1) + 4) := by
  have hrowB := bndAt_le hBud hrep hsl (root := root)
  have hchild := childBnd_le hBud hrep hsl (root := root)
  obtain ⟨a, ha⟩ : ∃ a, a = α * (budget root + 1) := ⟨_, rfl⟩
  rw [← ha] at hrowB hchild ⊢
  have hb : D.bnd root k ≤ D.tokens + D.ports + 7 * 2 ^ a := by
    cases k with
    | start i =>
      simp only [bnd]
      omega
    | walk rs ℓ o =>
      have := hrowB rs ℓ
      simp only [bnd]
      omega
    | chosen rs ℓ e =>
      have := hrowB rs ℓ
      have := hchild rs ℓ e
      simp only [bnd]
      omega
    | arrived rs r =>
      have := hrowB rs r.code
      simp only [bnd]
      omega
    | done rs =>
      cases rs with
      | nil =>
        simp only [bnd]
        omega
      | cons r rs =>
        have := hrowB rs r.code
        simp only [bnd]
        omega
    | pop rs ℓ n =>
      have := hrowB rs ℓ
      simp only [bnd]
      omega
  have hT {m : ℕ} (hm : m ≤ Nat.size D.tokens + Nat.size D.ports + a) :
      2 ^ m ≤ 2 ^ (Nat.size D.tokens + Nat.size D.ports + a) :=
    Nat.pow_le_pow_right two_pos hm
  have h1 := (Nat.lt_size_self D.tokens).trans_le (hT (by omega))
  have h2 := (Nat.lt_size_self D.ports).trans_le (hT (by omega))
  have h3 := hT (m := a) (by omega)
  rw [pow_add]
  omega

/-- The numbers that the step and predecessor procedures pass have at most the digits of the
node. -/
private theorem callBits_preBits_le (k : Node) : k.callBits ≤ k.bits ∧ k.preBits ≤ k.bits := by
  cases k with
  | walk rs ℓ o =>
    cases rs with
    | nil => cases ℓ <;> simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
    | cons r rs =>
      cases ℓ with
      | zero =>
        simp only [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records,
          List.map_cons, List.sum_cons, Nat.size_zero]
        omega
      | succ => simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
  | done rs =>
    cases rs <;> simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]
  | _ => simp [Node.callBits, Node.preBits, Node.bits, Node.own, Node.records]

include hBud hrep hsl in
/-- **The digits of the local registers at a legal node** are linear in the budget of the root
row. -/
theorem szPre_le {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : D.NodeLegal root k) :
    D.szPre root B k ≤ szBound α (budget root) D.ports D.tokens B := by
  obtain ⟨c, hc⟩ := row_records hk
  have hbits := bits_le hBud hk hc
  set ℓ := k.code
  have hlen := length_add_budget_le (budget := budget) (fun hs => hs.1) (fun hs hc' hl hq =>
    (Nat.lt_add_of_pos_right (hBud.slack_pos (hs.2 _ hc').1)).trans_le (hBud.child_le hl hq))
    (stack_records hk) hc
  have hMc : budget c ≤ budget root := by omega
  have ⟨hcb, hpb⟩ := callBits_preBits_le k
  have h1 := len_pk_le (D := D) (root := root) hB k
  have h2 := len_enc_nums_le k
  have h3 := Nat.size_le.mpr (bnd_lt hBud hrep hsl (root := root) k)
  have h4 : α * slack c ℓ ≤ α * (budget c + 1) := Nat.mul_le_mul_left α (hsl c ℓ)
  have h5 : α * (budget root - budget c) + α * (budget c + 1) = α * (budget root + 1) := by
    rw [← mul_add, show budget root - budget c + (budget c + 1) = budget root + 1 by omega]
  simp only [szPre, szBound]
  omega

end Bounds

end PositionDescent

/-- The scratch registers of the layout of the descent: every register but the cursor `cur`, the
node `node`, the context `ctx` and the kept registers `X`. -/
def capZ (cur node ctx : ℕ) (X : ℕ → Prop) (j : ℕ) : Prop := j ≠ cur ∧ j ≠ node ∧ j ≠ ctx ∧ ¬ X j

/-- The layout of the global registers of the descent: the fixed length `Lg`, the cursor `x` in
register `cur`, the value `v` in the context register `ctx`, and `0` in every other register but
the node register and the kept registers `X`, which hold the values `f`. The context tells the
procedures, which are the same for every tour, the root row of the tour; a procedure that runs the
tour of another row writes its context there first. The kept registers hold data that the
procedures of the tour pass on unchanged, such as the stack of a visit. -/
def CtxRb (Lg cur node ctx v : ℕ) (X : ℕ → Prop) (f : ℕ → ℕ) (g : List ℕ) (x : ℕ) : Prop :=
  LayoutRb Lg cur (capZ cur node ctx X) g x ∧ g.getD ctx 0 = v ∧ ∀ j, X j → g.getD j 0 = f j

section Layout

variable {κ : Type} {Lg cur node : ℕ} {X : ℕ → Prop} {f : ℕ → ℕ}

/-- The global registers of the layout hold the cursor, the node, the context, the kept values and
zeros, so their width is bounded by their number and the digits of these. -/
theorem capLayout_width {pk : κ → ℕ} {g : List ℕ} {z : ℕ × κ} {t ctx v : ℕ}
    (h : EdgeR (CtxRb Lg cur node ctx v X f) node pk g z) (hx : z.1 < 2 ^ t)
    (hk : pk z.2 < 2 ^ t) (hv : v < 2 ^ t) (hf : ∀ j, X j → f j < 2 ^ t) :
    width g ≤ Lg * (2 * t + 1) := by
  refine Small.width_le ⟨by rw [h.1.1.1], fun u hu => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  have hg : g[j] = g.getD j 0 := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hg]
  by_cases hc : j = cur
  · rw [hc, h.1.1.2.1]
    exact hx
  by_cases hn : j = node
  · rw [hn, h.2]
    exact hk
  by_cases hr : j = ctx
  · rw [hr, h.1.2.1]
    exact hv
  by_cases hX : X j
  · rw [h.1.2.2 j hX]
    exact hf j hX
  · rw [h.1.1.2.2 j ⟨hc, hn, hr, hX⟩]
    exact Nat.two_pow_pos t

/-- Storing in the node register keeps the layout. -/
theorem CtxRb.write_node {ctx v : ℕ} {g : List ℕ} {x u : ℕ}
    (h : CtxRb Lg cur node ctx v X f g x) (hn : node < Lg) (hc : node ≠ cur) (hr : node ≠ ctx)
    (hX : ¬ X node) : CtxRb Lg cur node ctx v X f (write g node u) x :=
  ⟨h.1.write_node hn hc fun hz => hz.2.1 rfl, by rw [getD_write_ne (Ne.symm hr), h.2.1],
    fun j hj => by rw [getD_write_ne fun e : j = node => hX (e ▸ hj), h.2.2 j hj]⟩

/-- **Writing a kept register** keeps the layout, with the new value of that register. -/
theorem CtxRb.write_kept {ctx v j u : ℕ} {g : List ℕ} {x : ℕ}
    (h : CtxRb Lg cur node ctx v X f g x) (hj : X j) (hjL : j < Lg) (hc : j ≠ cur)
    (hr : j ≠ ctx) : CtxRb Lg cur node ctx v X (Function.update f j u) (write g j u) x := by
  refine ⟨⟨by rw [length_write_of_lt (h.1.1 ▸ hjL), h.1.1], by rw [getD_write_ne (Ne.symm hc),
    h.1.2.1], fun i hi => ?_⟩, by rw [getD_write_ne (Ne.symm hr), h.2.1], fun i hi => ?_⟩
  · rw [getD_write_ne fun e : i = j => hi.2.2.2 (e ▸ hj), h.1.2.2 i hi]
  · by_cases e : i = j
    · subst e
      rw [getD_write_self, Function.update_self]
    · rw [getD_write_ne e, Function.update_of_ne e, h.2.2 i hi]

end Layout

section Capped

open Matrix Cslib.RowCompression NormalizedMoments
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

set_option hygiene false in
/-- The descent of the final positions with its starts below `K`, with the parameters of the
section. -/
local notation "𝒟" => capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K

/-- The bounds of a group of a row are those of a group of the row: the capacities and the
numbers of terms depend only on the group, and the codes beyond the last group name the first. -/
private theorem capDescent_rep (r : DescentRow P) (ℓ : ℕ) :
    ∃ ℓ', ℓ' < (𝒟).groups r ∧ (𝒟).ordinals r ℓ = (𝒟).ordinals r ℓ' ∧
      (𝒟).terms r ℓ = (𝒟).terms r ℓ' := by
  have hg : 0 < groups r.budget := Nat.succ_pos _
  have he : r.group ℓ = r.group (min ℓ (groups r.budget - 1)) := by
    simp only [DescentRow.group]
    omega
  refine ⟨min ℓ (groups r.budget - 1), by change _ < groups r.budget; omega, ?_, ?_⟩
  · change r.cap (r.group ℓ) = r.cap (r.group _)
    rw [he]
  · change descCount _ _ _ (dyadicSlack _ (r.group ℓ)) = descCount _ _ _ (dyadicSlack _ (r.group _))
    rw [he]

/-- **The digits of the local registers of the step and predecessor procedures of the capped
descent** at a legal node are linear in the budget of the root row. -/
private theorem capDescent_szPre_le {root : DescentRow P} {B : ℕ} (hB : 7 ≤ B)
    {k : PositionDescent.Node} (hk : (𝒟).NodeLegal root k) :
    (𝒟).szPre root B k ≤ szBound (descentDigits p.walk N tokens) root.budget K tokens B :=
  szPre_le capDescent_budgeted capDescent_rep (fun _ _ => dyadicSlack_groups_le _ _) hB hk

/-- **The budget of the step and predecessor procedures of the capped descent**: with the factor
`descentDigits p.walk N tokens` of `capDescent_budgeted` and the dyadic slacks of the rows, a
multiple `A` of the budget of the root row plus a constant. -/
theorem capDescent_need (root : DescentRow P)
    {nRow : List PositionDescent.Record → ℕ → ℕ} {β A cR : ℕ}
    (hnRow : ∀ {rs r ℓ}, (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits
      K).row root rs = some r →
      ℓ ≤ (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).groups r →
      nRow rs ℓ + β * r.slack ℓ ≤ A * r.budget + cR)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β) {Lb : ℕ → Prop} :
    let D := capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K
    let nS := A * root.budget + cR + 64 * descentDigits p.walk N tokens +
      32 * Nat.size D.ports + 32 * Nat.size D.tokens + 273
    (∀ {z}, D.Legal root Lb z →
      16 * (2 * D.sCall z.2 + 1) + 1 + PositionDescent.stepNeed nRow nRow z.2 ≤ nS) ∧
      ∀ {z i}, D.Legal root Lb z → i < PositionDescent.nc z.2 →
        16 * (2 * D.sPre z.2 + 1) + 1 + PositionDescent.preNeed nRow nRow z.2 i ≤ nS :=
  PositionDescent.descent_need capDescent_budgeted (fun r => (DescentRow.slack_zero r).le)
    DescentRow.slack_le_succ DescentRow.slack_succ_le hnRow hβ

variable {S : Spec} {Q : WithCalls} {w : List Bool} {W G : ℕ} {a : PreIdx} {Lg cur ctx v E u : ℕ}
  {X : ℕ → Prop} {f : ℕ → ℕ}
  {nRow nRoute : List PositionDescent.Record → ℕ → ℕ} {B nS : ℕ}
  {Ls Lp Lc : ℕ × PositionDescent.Node → Prop}

/-- **The edge procedure of the capped descent** meets
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` for the tour of the descent from the root row, with
cursors below `P`, starts at the ports below `K` (radix `B ≥ K`, `B ≥ 7`, e.g. `max 7 K`),
and the global registers in the layout that holds the cursor in register `cur`, the packed
node in register `a.node`, the context `v` in register `ctx`, the kept registers `X` with the
values `f` below `2 ^ u` (`hf`), and `0` elsewhere. It asks the step
at the legal states `Ls` and the predecessor step at the legal states `Lp`, whose procedures fit
the budget `nS` (`hn`, `hnP`), and holds at the states `Lc` in both. For the whole tour all three
are the legal states and `capDescent_need` gives a multiple of the budget of the root row. A
visit needs the step at all the states that it passes, but the predecessor step only after a
step, so its regions differ and may have a smaller budget. It remains to give the row
procedures (`hrow`, `hpr`), the primitives, and the bodies of the step, predecessor and edge
procedures at their numbers; the widths `W` and `G` are linear in the budget of the root row, the
digits of the context and the bits `u` of the kept registers. -/
theorem capDescent_edgeHyp (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P)
    (hLs : ∀ {z}, Ls z → (𝒟).Legal root (· < P) z) (hLp : ∀ {z}, Lp z → (𝒟).Legal root (· < P) z)
    (hcs : ∀ {z}, Lc z → Ls z) (hcp : ∀ {z}, Lc z → Lp z)
    (hrow : ∀ {z}, Ls z → (𝒟).RowHyp root S Q w W G (· < P) (CtxRb Lg cur a.node ctx v X f)
      a.toDescentIdx B nRow nRoute z.2)
    (hpr : ∀ {z}, Lp z →
      (𝒟).PreRowHyp root S Q w W G (· < P) (CtxRb Lg cur a.node ctx v X f) a B nRow nRoute z.2)
    (hn : ∀ {z : ℕ × PositionDescent.Node}, Ls z →
      16 * (2 * (𝒟 : PositionDescent (DescentRow P) ℕ).sCall z.2 + 1) + 1 +
        PositionDescent.stepNeed nRow nRoute z.2 ≤ nS)
    (hnP : ∀ {z : ℕ × PositionDescent.Node} {i : ℕ}, Lp z → i < PositionDescent.nc z.2 →
      16 * (2 * (𝒟 : PositionDescent (DescentRow P) ℕ).sPre z.2 + 1) + 1 +
        PositionDescent.preNeed nRow nRoute z.2 i ≤ nS)
    (hnth : PrimComputes Q a.nth Nums.nth) (hdrop : PrimComputes Q a.drop Nums.drop)
    (hcons : PrimComputes Q a.cons Nums.cons) (hpair : PrimComputes Q a.pair Nat.pair)
    (hunpair : PrimComputes Q a.unpair fun n s => if s = 0 then n.unpair.1 else n.unpair.2)
    (hB : 7 ≤ B) (hKB : K ≤ B)
    (hbs : Q.body a.step = stepBody a.toDescentIdx B) (hbp : Q.body a.pre = preBody a B K)
    (hb : Q.body E = edgeBody a.toEdgeIdx B (.mul (.const (2 * B * B)) (.reg 1))
      ((𝒟).pk root B (.done [])))
    (hnode : a.node < Lg) (hcn : a.node ≠ cur) (hrn : a.node ≠ ctx) (hXn : ¬ X a.node)
    (hf : ∀ j, X j → f j < 2 ^ u)
    (hW : 16 * (2 * szBound (descentDigits p.walk N tokens) root.budget K tokens B + 1) ≤ W)
    (hG : Lg * (2 * (Nat.size P + Nat.size v +
      szBound (descentDigits p.walk N tokens) root.budget K tokens B + u) + 1) ≤ G) :
    let Rb := CtxRb Lg cur a.node ctx v X f
    let n := width [B + K + 8, B + K + 8] + 1 + nS
    EdgeHyp (edgeSpec ((𝒟).tour root) Ls Lp (· < P)
      (EdgeR Rb a.node ((𝒟).pk root B)) (EdgeRb Rb a.node) .start (.done []) port K n) Q w W G
      ((𝒟).tour root) Lc (· < P) (EdgeR Rb a.node ((𝒟).pk root B))
      (EdgeRb Rb a.node) .start (.done []) port K E n := by
  intro Rb n
  set S0 := szBound (descentDigits p.walk N tokens) root.budget K tokens B
  have hsz : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z →
      (𝒟).szPre root B z.2 ≤ S0 :=
    fun hz => capDescent_szPre_le hB hz.2
  have hpk : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z →
      (𝒟).pk root B z.2 < 2 ^ S0 := fun {z} hz =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num)
      ((show Nat.size ((𝒟).pk root B z.2) ≤ (𝒟).szPre root B z.2 by
        simp only [szPre]; omega).trans (hsz hz)))
  have hP : ∀ {x : ℕ}, x < P → x < 2 ^ (Nat.size P + Nat.size v + S0 + u) := fun hx =>
    lt_of_lt_of_le (hx.trans (Nat.lt_size_self P)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv : v < 2 ^ (Nat.size P + Nat.size v + S0 + u) :=
    lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hf' : ∀ j, X j → f j < 2 ^ (Nat.size P + Nat.size v + S0 + u) := fun j hj =>
    lt_of_lt_of_le (hf j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hRbw : ∀ {g x u}, Rb g x → Rb (write g a.node u) x := fun h =>
    h.write_node hnode hcn hrn hXn
  have hfit : ∀ {g z}, EdgeR Rb a.node ((𝒟).pk root B) g z → (𝒟).Legal root (· < P) z →
      width g ≤ G := fun h hz =>
    (capLayout_width h (hP hz.1) ((hpk hz).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))) hv hf').trans hG
  have hfitb : ∀ {g x}, EdgeRb Rb a.node g x → x < P → width g ≤ G := fun {g x} h hx =>
    (capLayout_width (pk := fun _ : Unit => 0) (z := (x, ())) h (hP hx)
      (Nat.two_pow_pos _) hv hf').trans hG
  have hu : ∀ {g x x'}, Rb g x → Rb g x' → x = x' := fun h h' => h.1.unique h'.1
  have hport : ∀ {z : ℕ × PositionDescent.Node}, (𝒟).Legal root (· < P) z → port z.2 < B := by
    rintro ⟨x, k⟩ hz
    cases k with
    | start i => exact lt_of_lt_of_le hz.2 hKB
    | _ =>
      simp only [port]
      omega
  exact descent_edgeHyp hLs hLp (capDescent_valid hbaseV hlowV hN hadm root) hrow hpr hB hnth
    hdrop hcons hpair hunpair hRbw hfit hfitb (fun hz => le_trans (by have := hsz hz; omega) hW) hn
    hnP hu hbs hbp hcs hcp (capDescent_hyp hbaseV hlowV hN hadm root) hport hb

end Capped

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
