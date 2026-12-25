/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentPre

/-!
# The budget of a visit of the descent tour

A visit from a candidate of the group `ℓ` of the row of the records `rs` passes only the nodes
below that group (`PositionDescent.Below`): the later walks of the row, its chosen terms, leaves
and pops from the group `ℓ` on, and the nodes of the rows opened there. So the step and the
predecessor procedures there call only the route at the groups after `ℓ`, the other row
procedures from the group `ℓ` on, and the row procedures of the rows opened there. Their needs
bound the budget of the edge procedure of the visit, as `PositionDescent.step_need_le` and
`PositionDescent.pre_need_le` bound it for the whole tour. The predecessor step at an entry node of
the visit (`PositionDescent.Entry`) would run the inverse route of the group `ℓ` itself; a visit
never asks for it there (`PositionDescent.not_entry_of_below_step`), so its budget is not
bounded there.

## Main definitions

* `PositionDescent.nodeNeed`: the budget of the edge procedure at a node, for the step or for the
  predecessor step.

## Main results

* `PositionDescent.below_nodeNeed`: the budget of the edge procedure at a legal node below a
  group, away from its entry nodes for the predecessor step, by the needs of the row procedures
  that the visit reaches.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The records below a record opened at a group `≥ ℓ` on top of `rs`: `rs` itself, from that
group on, or again records below such a record. -/
private theorem ext_cons_inv {rs rs' : List Record} {ℓ : ℕ} {r : Record}
    (h : Ext rs ℓ (r :: rs')) : rs' = rs ∧ ℓ ≤ r.code ∨ Ext rs ℓ rs' := by
  obtain ⟨e, r', he, hr⟩ := h
  cases e with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact .inl ⟨rfl, hr⟩
  | cons r₀ e =>
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact .inr ⟨e, r', rfl, hr⟩

/-- The row of the records below the top record of a legal list, with the bounds of that record
there. -/
private theorem stack_cons {r : Record} {rs : List Record} (hs : D.Stack root (r :: rs))
    (hrow : (D.row root (r :: rs)).isSome) : ∃ c, D.row root rs = some c ∧ D.RecordOk c r := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hrow
  obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
  obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
  exact ⟨c, hc, hs.2 c hc⟩

variable (D) in
/-- The budget of the edge procedure at a node on the first argument `j`, beyond its own frame:
the predecessor procedure at one of its indices if `j = 1`, else the step procedure there, each with
its local registers. -/
@[expose] def nodeNeed (nRow nRoute : List Record → ℕ → ℕ) (k : Node) (j : ℕ) : ℕ :=
  if j = 1 then
    (Finset.range (nc k)).sup fun i => 16 * (2 * D.sPre k + 1) + 1 + preNeed nRow nRoute k i
  else 16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow nRoute k

theorem step_le_nodeNeed (nRow nRoute : List Record → ℕ → ℕ) (k : Node) {j : ℕ} (hj : j ≠ 1) :
    16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow nRoute k ≤ D.nodeNeed nRow nRoute k j := by
  simp [nodeNeed, hj]

theorem pre_le_nodeNeed (nRow nRoute : List Record → ℕ → ℕ) {k : Node} {i : ℕ} (hi : i < nc k) :
    16 * (2 * D.sPre k + 1) + 1 + preNeed nRow nRoute k i ≤ D.nodeNeed nRow nRoute k 1 :=
  Finset.le_sup (f := fun i => 16 * (2 * D.sPre k + 1) + 1 + preNeed nRow nRoute k i)
    (Finset.mem_range.mpr hi)

section Below

variable {nRow nRoute : List Record → ℕ → ℕ} {rs : List Record} {ℓ β X : ℕ}
  (hRow : ∀ {rs' c ℓ'}, D.row root rs' = some c → ℓ' ≤ D.groups c →
    rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs' → nRow rs' ℓ' + β * slack c ℓ' ≤ X)
  (hRoute : ∀ {rs' c ℓ'}, D.row root rs' = some c → ℓ' < D.groups c →
    rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs' → nRoute rs' ℓ' + β * slack c ℓ' ≤ X)

include hRow hRoute in
/-- **The need of the step procedure below a group**: at a legal node below the group `ℓ` of the
row of `rs`, the step calls the route at a later group of that row (`hRoute`), another row
procedure from the group `ℓ` on (`hRow`), or a row procedure of a row opened there; if each of
these, plus `β ≥ 32 α` times the slack of its group, needs at most `X`, the step needs at most
`X` plus a constant. -/
private theorem below_step_need (hBud : D.Budgeted budget slack α) (hβ : 32 * α ≤ β) {k : Node}
    (hk : D.NodeLegal root k) (hb : Below rs ℓ k) :
    16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow nRoute k ≤ X + 32 * Nat.size D.tokens + 145 := by
  obtain ⟨c, ℓ', hbits, hX⟩ : ∃ c ℓ', k.callBits ≤ α * slack c ℓ' ∧
      stepNeed nRow nRoute k + β * slack c ℓ' ≤ X := by
    cases k with
    | start => exact hb.elim
    | walk rs' ℓ' o =>
      obtain ⟨-, c, hc, hℓ', ho⟩ := hk
      exact ⟨c, ℓ', hBud.walk_le hℓ' ho, hRoute hc hℓ' hb⟩
    | chosen rs' ℓ' e =>
      obtain ⟨-, c, hc, hℓ', he⟩ := hk
      exact ⟨c, ℓ', hBud.term_le hℓ' he, hRow hc hℓ'.le hb⟩
    | arrived rs' r =>
      obtain ⟨-, c, hc, hr⟩ := hk
      exact ⟨c, r.code, hBud.record_le hr, hRow hc hr.1.le hb⟩
    | pop rs' ℓ' n =>
      obtain ⟨-, c, hc, hℓ', -, hn⟩ := hk
      have := hRow hc hℓ'.le hb
      exact ⟨c, ℓ', hBud.pop_le hℓ' hn, by simp only [stepNeed]; omega⟩
    | done rs' =>
      cases rs' with
      | nil =>
        obtain ⟨e, r, he, -⟩ := hb
        simp at he
      | cons r rs' =>
        obtain ⟨c, hc, hr⟩ := stack_cons hk.1 hk.2
        exact ⟨c, r.code, hBud.record_le hr, hRow hc hr.1.le (ext_cons_inv hb)⟩
  have hS : 32 * α * slack c ℓ' ≤ β * slack c ℓ' := Nat.mul_le_mul_right _ hβ
  have e : 32 * α * slack c ℓ' = 32 * (α * slack c ℓ') := by ring
  simp only [sCall]
  omega

include hRow hRoute in
/-- The row and group of the row procedure that the predecessor procedure calls at a legal walk
node below the group `ℓ` of the row of `rs` other than an entry node, with the digits that it
passes. -/
private theorem below_pre_walk (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ) {rs' : List Record} {ℓ' o i : ℕ}
    (hk : D.NodeLegal root (.walk rs' ℓ' o)) (hb : Below rs ℓ (.walk rs' ℓ' o))
    (he : ¬ Entry rs ℓ (.walk rs' ℓ' o)) :
    ∃ c ℓ₀, (Node.walk rs' ℓ' o).preBits ≤ 2 * (α * slack c ℓ₀) + α ∧
      preNeed nRow nRoute (.walk rs' ℓ' o) i + β * slack c ℓ₀ ≤ X := by
  obtain ⟨hs, c, hc, hℓ', ho⟩ := hk
  have h3 := hBud.walk_le hℓ' ho
  cases ℓ' with
  | zero =>
    obtain hb | hb := hb
    · omega
    cases rs' with
    | nil =>
      obtain ⟨e, r, he, -⟩ := hb
      simp at he
    | cons r rs' =>
      obtain ⟨c₀, hc₀, hr⟩ := stack_cons hs (by simp [hc])
      have h2 := hBud.record_le hr
      have h5 : α * slack c 0 ≤ α := by simpa using Nat.mul_le_mul_left α (hs0 c)
      refine ⟨c₀, r.code, ?_, hRow hc₀ hr.1.le (ext_cons_inv hb)⟩
      simp only [Node.preBits, Nat.size_zero, zero_add] at h3 ⊢
      omega
  | succ ℓ' =>
    have h4 : α * slack c (ℓ' + 1) ≤ 2 * (α * slack c ℓ') := by
      have := Nat.mul_le_mul_left α (hs2 c ℓ')
      linarith
    have hp : (Node.walk rs' (ℓ' + 1) o).preBits = Nat.size (ℓ' + 1) + Nat.size o := by
      cases rs' <;> rfl
    have hn : preNeed nRow nRoute (.walk rs' (ℓ' + 1) o) i = nRoute rs' ℓ' := by cases rs' <;> rfl
    refine ⟨c, ℓ', by omega, hn ▸ hRoute hc (by omega) (hb.imp_left fun h => ⟨h.1, ?_⟩)⟩
    have hne : ℓ' ≠ ℓ := fun h' => he ⟨h.1, h'⟩
    omega

include hRow hRoute in
/-- **The need of the predecessor procedure below a group**: as for the step
(`PositionDescent.below_step_need`), from the needs of the row procedures from the group `ℓ` of
the row of `rs` on and of the rows opened there, plus `β ≥ 128 α` times the slack of their
group, away from the entry nodes of the group. -/
private theorem below_pre_need (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    (hβ : 128 * α ≤ β) {k : Node} {i : ℕ} (hk : D.NodeLegal root k) (hb : Below rs ℓ k)
    (hen : ¬ Entry rs ℓ k) :
    16 * (2 * D.sPre k + 1) + 1 + preNeed nRow nRoute k i ≤
      X + 64 * α + 32 * Nat.size D.tokens + 273 := by
  obtain ⟨c, ℓ', hbits, hX⟩ : ∃ c ℓ', k.preBits ≤ 2 * (α * slack c ℓ') + α ∧
      preNeed nRow nRoute k i + β * slack c ℓ' ≤ X := by
    cases k with
    | start => exact hb.elim
    | walk rs' ℓ' o => exact below_pre_walk hRow hRoute hBud hs0 hs2 hk hb hen
    | chosen rs' ℓ' e =>
      obtain ⟨-, c, hc, hℓ', he⟩ := hk
      have := hBud.term_le hℓ' he
      refine ⟨c, ℓ', by simp only [Node.preBits, Node.own]; omega,
        hRoute hc hℓ' (hb.imp_left fun h => ⟨h.1, ?_⟩)⟩
      have hne : ℓ' ≠ ℓ := fun h' => hen ⟨h.1, h'⟩
      omega
    | arrived rs' r =>
      obtain ⟨-, c, hc, hr⟩ := hk
      have := hBud.record_le hr
      exact ⟨c, r.code, by simp only [Node.preBits, Node.own]; omega, hRow hc hr.1.le hb⟩
    | done rs' =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk.2
      exact ⟨c, 0, by simp [Node.preBits], hRow hc (Nat.zero_le _) (.inr hb)⟩
    | pop rs' ℓ' n =>
      obtain ⟨-, c, hc, hℓ', -, hn⟩ := hk
      have h3 := hBud.pop_le hℓ' hn
      have hp : (Node.pop rs' ℓ' n).preBits = Nat.size ℓ' + Nat.size n := rfl
      by_cases h2 : i = 2
      · have h4 : α * slack c ℓ' ≤ α * slack c (ℓ' + 1) := Nat.mul_le_mul_left α (hs1 c ℓ')
        refine ⟨c, ℓ' + 1, by omega, ?_⟩
        simpa [preNeed, h2] using hRow hc hℓ' (hb.imp_left fun h => ⟨h.1, by omega⟩)
      · exact ⟨c, ℓ', by omega, by simpa [preNeed, h2] using hRow hc hℓ'.le hb⟩
  have hS : 128 * α * slack c ℓ' ≤ β * slack c ℓ' := Nat.mul_le_mul_right _ hβ
  have e : 128 * α * slack c ℓ' = 64 * (2 * (α * slack c ℓ')) := by ring
  simp only [sPre]
  omega

include hRow hRoute in
/-- **The need of the edge procedure below a group**: at a legal node below the group `ℓ` of the
row of `rs`, the step, and away from the entry nodes the predecessor procedure at each index, need
at most `X` plus a constant, if the row procedures that a visit from that group reaches need at
most `X` less `β ≥ 128 α` times the slack of their group. -/
theorem below_nodeNeed (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    (hβ : 128 * α ≤ β) {k : Node} {j : ℕ} (hk : D.NodeLegal root k) (hb : Below rs ℓ k)
    (he : j = 1 → ¬ Entry rs ℓ k) :
    D.nodeNeed nRow nRoute k j ≤ X + 64 * α + 32 * Nat.size D.tokens + 273 := by
  unfold nodeNeed
  split_ifs with hj
  · exact Finset.sup_le fun i _ => below_pre_need hRow hRoute hBud hs0 hs1 hs2 hβ hk hb (he hj)
  · have hs := below_step_need hRow hRoute hBud (by omega) hk hb
    omega

end Below

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
