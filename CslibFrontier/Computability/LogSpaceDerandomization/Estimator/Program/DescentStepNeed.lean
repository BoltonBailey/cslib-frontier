/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep

/-!
# The need of the step of the descent tour

The step procedure of the descent tour (`PositionDescent.stepBody`) keeps no record in the frame
of a row call: the records stay in the node register, and the frame holds only the numbers that
name the group and line of the call, a tag and a token (`PositionDescent.sCall`). With the budgets
of the rows (`PositionDescent.Budgeted`), those numbers have at most `α` times the slack of the
group in digits. So suppose that the row procedure at a row `c` and a group `ℓ < D.groups c` needs
at most `A * budget c + cR - β * slack c ℓ` with `β ≥ 32 α`, and that the start test, at the root
row and group `0`, needs at most `A * budget root + cR`. Then the step at every legal node needs at
most `A * budget root + cR + 32 * Nat.size D.ports + 32 * Nat.size D.tokens + 145`: the frame of
the call is `16 * (2 * PositionDescent.sCall k + 1) + 1`, where `sCall` counts the digits of the
passed numbers, of the tokens, and `4` more (`PositionDescent.step_need_le`).

The calls nest: a row procedure may call the step again, at the same budget but a larger group
(the route of a group visits the next group through the tour), or at a lower budget (a child row).
`PositionDescent.need_le_of_calls` shows that such a nest of frames, each linear in the slack of
its group, has need at most `α·M − β·2^ℓ`, with no additive constant: the slacks of the
same-budget chain double, so they telescope, and a lower call has paid the slack of its group out
of the budget.

The packing of a node bounds the width of the step (`PositionDescent.len_pk_le`,
`PositionDescent.len_enc_nums_le`), but not its budget.

## Main results

* `PositionDescent.len_pk_le`, `PositionDescent.len_enc_nums_le`: the digits of a packed node.
* `PositionDescent.row_budget_le`: the budget of a row is at most that of the root.
* `PositionDescent.step_need_le`: the need of the step, by the budget of the root.
* `PositionDescent.need_le_of_calls`: the need of nested calls with frames linear in the slack.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The digits of the packing of a node: those of its encoded numbers, and three digits of `B`. -/
theorem len_pk_le {B : ℕ} (hB : 7 ≤ B) (k : Node) :
    Nat.size (D.pk root B k) ≤ Nat.size (Nums.enc k.nums) + 3 * Nat.size B + 1 := by
  refine Nat.size_le.mpr (lt_of_lt_of_le (pk_lt hB k) ?_)
  have hE := Nat.lt_size_self (Nums.enc k.nums)
  have hBl := Nat.lt_size_self B
  have h1 : B * B * B ≤ (2 ^ Nat.size B) ^ 3 := by
    rw [pow_three, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hBl.le hBl.le) hBl.le
  calc 2 * B * B * B * (Nums.enc k.nums + 1)
      = 2 * (B * B * B) * (Nums.enc k.nums + 1) := by ring
    _ ≤ 2 * (2 ^ Nat.size B) ^ 3 * 2 ^ Nat.size (Nums.enc k.nums) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) (Nat.succ_le_of_lt hE)
    _ = 2 ^ (Nat.size (Nums.enc k.nums) + 3 * Nat.size B + 1) := by ring

private theorem sum_len_recNums (rs : List Record) :
    ((recNums rs).map Nat.size).sum = (rs.map Record.bits).sum := by
  induction rs with
  | nil => simp [recNums]
  | cons r rs ih =>
    simp only [recNums, List.map_cons, List.sum_cons, Record.bits] at ih ⊢
    omega

/-- The digits of the numbers of a node: its binary digits and those of its tag. -/
theorem len_enc_nums_le (k : Node) :
    Nat.size (Nums.enc k.nums) ≤ 2 * k.bits + 6 * k.records.length + 12 := by
  refine (Nums.size_enc_le _).trans ?_
  have tag : ∀ t ≤ 5, Nat.size t ≤ 3 := fun t ht => Nat.size_le.mpr (by omega)
  cases k with
  | start i => simp [Node.nums, Node.bits, Node.own, Node.records]
  | walk rs ℓ o | chosen rs ℓ o | pop rs ℓ o =>
    have h1 := sum_len_recNums rs
    have h2 := length_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own] at tag ⊢
    linarith [tag 1 (by omega), tag 2 (by omega), tag 5 le_rfl]
  | arrived rs r =>
    have h1 := sum_len_recNums rs
    have h2 := length_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Record.bits] at tag ⊢
    have := Nat.size_le.mpr (show 3 < 2 ^ 2 by norm_num)
    omega
  | done rs =>
    have h1 := sum_len_recNums rs
    have h2 := length_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own] at tag ⊢
    have := tag 4
    omega

/-- The budget of a row is at most that of the root. -/
theorem row_budget_le (hBud : D.Budgeted budget slack α) {rs : List Record} :
    ∀ {c}, D.row root rs = some c → budget c ≤ budget root := by
  induction rs with
  | nil =>
    intro c hc
    cases hc
    rfl
  | cons r rs ih =>
    intro c hc
    obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    exact (Nat.le_of_add_right_le (hBud.child_le hl' hq)).trans (ih hc')

/-- The row and the group of the row procedure that the step calls at a legal node (or of the
row of its records), with the digits of the numbers that the step passes to it: at most `α` times
the slack of that group. At a start, and at the end of the empty list, the step calls at most the
root row at group `0`, and passes at most the digits of the ports. -/
private theorem call_data (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ}
    {k : Node} (hk : D.NodeLegal root k) :
    (∃ rs c ℓ, D.row root rs = some c ∧ ℓ < D.groups c ∧ stepNeed nRow nRow k ≤ nRow rs ℓ ∧
      k.callBits ≤ α * slack c ℓ ∧ budget c ≤ budget root) ∨
    (stepNeed nRow nRow k ≤ nRow [] 0 ∧ k.callBits ≤ Nat.size D.ports) := by
  cases k with
  | start i => exact Or.inr ⟨le_rfl, Nat.size_le_size (le_of_lt hk)⟩
  | walk rs ℓ o =>
    obtain ⟨-, c, hc, hℓ, ho⟩ := hk
    exact Or.inl ⟨rs, c, ℓ, hc, hℓ, le_rfl, hBud.walk_le hℓ ho, row_budget_le hBud hc⟩
  | chosen rs ℓ e =>
    obtain ⟨-, c, hc, hℓ, he⟩ := hk
    exact Or.inl ⟨rs, c, ℓ, hc, hℓ, le_rfl, hBud.term_le hℓ he, row_budget_le hBud hc⟩
  | arrived rs r =>
    obtain ⟨-, c, hc, hr⟩ := hk
    exact Or.inl ⟨rs, c, r.code, hc, hr.1, le_rfl, hBud.record_le hr, row_budget_le hBud hc⟩
  | pop rs ℓ n =>
    obtain ⟨-, c, hc, hℓ, -, hn⟩ := hk
    exact Or.inl ⟨rs, c, ℓ, hc, hℓ, Nat.zero_le _, hBud.pop_le hℓ hn, row_budget_le hBud hc⟩
  | done rs =>
    cases rs with
    | nil => exact Or.inr ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons r rs =>
      obtain ⟨hs, hrow'⟩ := hk
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hrow'
      obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
      obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
      exact Or.inl ⟨rs, c, r.code, hc, (hs.2 c hc).1, le_rfl, hBud.record_le (hs.2 c hc),
        row_budget_le hBud hc⟩

/-- **The need of the step procedure**: if the row procedure at a row `c` and a group `ℓ` of `c`
needs at most `A` times the budget of `c` plus `cR`, less `β ≥ 32 α` times the slack of `ℓ`, and
the root row at group `0` needs at most `A` times the budget of the root plus `cR`, then the step
at every legal node needs at most `A * budget root + cR + 32 * Nat.size D.ports +
32 * Nat.size D.tokens + 145`. The frame of a call is linear in the digits of the numbers that the
step passes, which the slack of the group pays; no record enters it. -/
theorem step_need_le (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ}
    {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c → ℓ < D.groups c →
      nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hnStart : nRow [] 0 ≤ A * budget root + cR)
    (hβ : 32 * α ≤ β) {k : Node} (hk : D.NodeLegal root k) :
    16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow nRow k ≤
      A * budget root + cR + 32 * Nat.size D.ports + 32 * Nat.size D.tokens + 145 := by
  simp only [sCall]
  rcases call_data (nRow := nRow) hBud hk with ⟨rs, c, ℓ, hc, hℓ, hst, hbits, hMc⟩ | ⟨hst, hbits⟩
  · have hrow := hnRow hc hℓ
    have hS : 32 * α * slack c ℓ ≤ β * slack c ℓ := Nat.mul_le_mul_right _ hβ
    have hA : A * budget c ≤ A * budget root := Nat.mul_le_mul_left A hMc
    have e : 32 * α * slack c ℓ = 32 * (α * slack c ℓ) := by ring
    omega
  · omega

/-- **The need of nested calls.** Let `need M ℓ` be the need of a procedure at budget `M` and a
group with slack `2 ^ ℓ ≤ M`. Suppose that it holds a frame of at most `a·2^ℓ' + b` across a call
at the same budget and a larger group `ℓ' > ℓ` (`Same`: the route of a group, which visits the
next group through the tour and steps there), and a frame of at most `a·2^ℓ + b` across a call at
a budget `M' ≤ M − 2^ℓ` (`Low`: a child row, whose budget pays the slack of the group). Then
`need M ℓ + β·2^ℓ ≤ α·M`, if `β ≥ 2a + b` and `α ≥ β + a + b`: the slacks of the
same-budget chain double, so its frames telescope, and the budget pays the lower calls. -/
theorem need_le_of_calls {α β a b : ℕ} (need : ℕ → ℕ → ℕ) (Same : ℕ → ℕ → ℕ → Prop)
    (Low : ℕ → ℕ → ℕ → ℕ → Prop)
    (hsame : ∀ {M ℓ ℓ'}, Same M ℓ ℓ' → ℓ < ℓ' ∧ 2 ^ ℓ' ≤ M)
    (hlow : ∀ {M ℓ M' ℓ'}, Low M ℓ M' ℓ' → M' + 2 ^ ℓ ≤ M ∧ 2 ^ ℓ' ≤ M')
    (hneed : ∀ {M ℓ X}, 2 ^ ℓ ≤ M → b ≤ X →
      (∀ ℓ', Same M ℓ ℓ' → a * 2 ^ ℓ' + b + need M ℓ' ≤ X) →
      (∀ M' ℓ', Low M ℓ M' ℓ' → a * 2 ^ ℓ + b + need M' ℓ' ≤ X) → need M ℓ ≤ X)
    (hβ : 2 * a + b ≤ β) (hα : β + a + b ≤ α) :
    ∀ M ℓ, 2 ^ ℓ ≤ M → need M ℓ + β * 2 ^ ℓ ≤ α * M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro ℓ
  induction h : M - ℓ using Nat.strong_induction_on generalizing ℓ with
  | _ k ihk =>
  intro hℓ
  have hp : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hbM : b + β * 2 ^ ℓ ≤ α * M := by
    nlinarith [Nat.mul_le_mul_left b (hp.trans hℓ), Nat.mul_le_mul_left β hℓ,
      Nat.mul_le_mul_right M hα]
  have key := hneed (X := α * M - β * 2 ^ ℓ) hℓ (by omega)
    (fun ℓ' hs => by
      obtain ⟨hlt, hq⟩ := hsame hs
      have hlt' : ℓ' < M := lt_of_lt_of_le Nat.lt_two_pow_self hq
      have ih := ihk (M - ℓ') (by omega) ℓ' rfl hq
      have h2 : 2 * 2 ^ ℓ ≤ 2 ^ ℓ' := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hlt
      have : a * 2 ^ ℓ' + b + β * 2 ^ ℓ ≤ β * 2 ^ ℓ' := by nlinarith
      omega)
    (fun M' ℓ' hl => by
      obtain ⟨hM', hq⟩ := hlow hl
      have ih := ihM M' (by omega) ℓ' hq
      have : a * 2 ^ ℓ + b + α * M' + β * 2 ^ ℓ ≤ α * M := by nlinarith
      omega)
  omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
