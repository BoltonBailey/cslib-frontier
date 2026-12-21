/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Multi-way node split, merge, and rebalance lemmas

Tree-independent list-splitting, child-membership, conditional-rebalance, and monadic-congruence
lemmas shared across multi-way search trees such as `Cslib.DataStructure.BTree` and
`Cslib.DataStructure.BPlusTree`.

## Main results

* `forall_mem_merge`: child-predicate preservation across merged sibling branch lists.
* `flatMap_of_split`: entry-list preservation across split-or-keep node/leaf splits at index `t`.
* `exists_drop_cons`, `exists_good_split`: existence and width bounds for overflowing splits.
* `cons_good_bounds`, `cons_erase_bounds`: length-bound shifts when prepending a branch.
* `good_rebalance_ite`, `good_rebalanceLast_ite`: child-goodness and width bounds across
  conditional sibling merges.
* `bind_option_congr`: monadic `Option`-match congruence for `IsMonadHom` transfer proofs.
-/

public section

namespace Cslib.DataStructure.MultiWay

/-- Every child in the merged branch list `lr ++ e :: rr` satisfies `P` when every child of
`(lf, lr)` and `(child e, rr)` satisfies `P`. -/
theorem forall_mem_merge {τ γ : Type*} {P : τ → Prop} {child : γ → τ}
    {lf : τ} {lr rr : List γ} {e : γ}
    (hl : ∀ x ∈ lf :: lr.map child, P x) (hr : ∀ x ∈ child e :: rr.map child, P x) :
    P lf ∧ ∀ b ∈ lr ++ e :: rr, P (child b) := by
  simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append] at hl hr ⊢
  exact ⟨hl.1, hl.2, hr.1, hr.2⟩

/-- Any split-or-keep result `r` that keeps `pre ++ xs.flatMap f` when `xs.length ≤ k` or
`xs.drop t = []` and splits `xs` at `t` into `(xs.take t, m, right)` otherwise preserves
`pre ++ xs.flatMap f`. -/
theorem flatMap_of_split {γ δ R : Type*} (k t : ℕ) {pre : List δ} {xs : List γ}
    {f : γ → List δ} {toL : R → List δ} {r : R}
    (hkeep : xs.length ≤ k ∨ xs.drop t = [] → toL r = pre ++ xs.flatMap f)
    (hsplit : ¬ xs.length ≤ k → ∀ m right, xs.drop t = m :: right →
      toL r = pre ++ (xs.take t).flatMap f ++ (f m ++ right.flatMap f)) :
    toL r = pre ++ xs.flatMap f := by
  by_cases hle : xs.length ≤ k
  · exact hkeep (Or.inl hle)
  · cases heq : xs.drop t with
    | nil => exact hkeep (Or.inr heq)
    | cons m right =>
      rw [hsplit hle m right heq, List.append_assoc, ← List.flatMap_cons, ← List.flatMap_append,
        ← heq, List.take_append_drop]

/-- An overflowing list (`2 * t - 1 < xs.length`) splits at index `t` into a prefix of length
`t` and a nonempty suffix `m :: right` with `right.length + t + 1 = xs.length`, whose elements
all come from `xs`. -/
theorem exists_drop_cons {γ : Type*} {t : ℕ} {xs : List γ} (hlo : 2 * t - 1 < xs.length) :
    ∃ m right, xs.drop t = m :: right ∧ m ∈ xs ∧ (∀ e ∈ right, e ∈ xs) ∧
      (xs.take t).length = t ∧ right.length + t + 1 = xs.length := by
  cases heq : xs.drop t with
  | nil => exact absurd (List.drop_eq_nil_iff.mp heq) (by omega)
  | cons m right =>
    have hlen : xs.length - t = right.length + 1 := by simpa using congrArg List.length heq
    exact ⟨m, right, rfl, List.mem_of_mem_drop (heq ▸ List.mem_cons_self),
      fun e he => List.mem_of_mem_drop (heq ▸ List.mem_cons_of_mem _ he),
      List.length_take_of_le (by omega), by omega⟩

/-- Splitting an overflowing branch list (`2 * t - 1 < rest.length ≤ 2 * t - 1 + t + 1`) over
`P`-children produces a split element `m` and suffix `right` with `rest.drop t = m :: right`
whose left node `(first, rest.take t)` and right node `(child m, right)` both satisfy `Q`. -/
theorem exists_good_split {τ γ : Type*} {t : ℕ} {P : τ → Prop} {Q : τ → List γ → Prop}
    {child : γ → τ} {first : τ} {rest : List γ}
    (hf : P first) (hr : ∀ e ∈ rest, P (child e))
    (hlo : 2 * t - 1 < rest.length) (hhi : rest.length ≤ 2 * t - 1 + t + 1)
    (hnode : ∀ f rs, P f → (∀ e ∈ rs, P (child e)) → t - 1 ≤ rs.length → rs.length ≤ 2 * t - 1 →
      Q f rs) :
    ∃ m right, rest.drop t = m :: right ∧ Q first (rest.take t) ∧ Q (child m) right := by
  obtain ⟨m, right, heq, hmem, hright, htl, hrl⟩ := exists_drop_cons hlo
  exact ⟨m, right, heq,
    hnode _ _ hf (fun e he => hr e (List.mem_of_mem_take he)) (by omega) (by omega),
    hnode _ _ (hr m hmem) (fun e he => hr e (hright e he)) (by omega) (by omega)⟩

/-- Prepending a good branch shifts both length bounds by one while keeping every branch good. -/
theorem cons_good_bounds {τ γ : Type*} {G : τ → Prop} {child : γ → τ}
    {e₀ : γ} {rs : List γ} {lo hi : ℕ}
    (he₀ : G (child e₀))
    (h : (∀ e ∈ rs, G (child e)) ∧ lo ≤ rs.length ∧ rs.length ≤ hi) :
    (∀ e ∈ e₀ :: rs, G (child e)) ∧ lo + 1 ≤ (e₀ :: rs).length ∧ (e₀ :: rs).length ≤ hi + 1 :=
  ⟨List.forall_mem_cons.2 ⟨he₀, h.1⟩, Nat.succ_le_succ h.2.1, Nat.succ_le_succ h.2.2⟩

/-- Congruence for `bind` over an `Option` result, splitting `none` and `some` directly. -/
theorem bind_option_congr {α β : Type} {m : Type → Type*} [Monad m] {mo : m (Option α)}
    {f g : Option α → m β} (hnone : f none = g none) (hsome : ∀ a, f (some a) = g (some a)) :
    (mo >>= f) = (mo >>= g) :=
  congrArg (mo >>= ·) (funext fun o => match o with | none => hnone | some a => hsome a)

/-- A conditional rebalance `if u then merged else (a, b :: rest)` preserves child goodness and
the length bounds `rest.length ≤ snd.length ≤ rest.length + 1`. -/
theorem good_rebalance_ite {τ γ : Type*} {G : τ → Prop} {child : γ → τ}
    {u : Bool} {merged : τ × List γ} {a : τ} {b : γ} {rest : List γ}
    (hm : u = true → G merged.1 ∧ (∀ e ∈ merged.2, G (child e)) ∧
      rest.length ≤ merged.2.length ∧ merged.2.length ≤ rest.length + 1)
    (hn : u = false → G a ∧ G (child b)) (hr : ∀ e ∈ rest, G (child e)) :
    G (if u then merged else (a, b :: rest)).1 ∧
      (∀ e ∈ (if u then merged else (a, b :: rest)).2, G (child e)) ∧
      rest.length ≤ (if u then merged else (a, b :: rest)).2.length ∧
      (if u then merged else (a, b :: rest)).2.length ≤ rest.length + 1 := by
  cases u with
  | true => exact hm rfl
  | false =>
    obtain ⟨ha, hb⟩ := hn rfl
    exact ⟨ha, List.forall_mem_cons.2 ⟨hb, hr⟩, Nat.le_succ _, le_rfl⟩

/-- Specialization of `good_rebalance_ite` to a last child (`rest = []`). -/
theorem good_rebalanceLast_ite {τ γ : Type*} {G : τ → Prop} {child : γ → τ}
    {u : Bool} {merged : τ × List γ} {a : τ} {b : γ}
    (hm : u = true → G merged.1 ∧ (∀ e ∈ merged.2, G (child e)) ∧
      0 ≤ merged.2.length ∧ merged.2.length ≤ 1)
    (hn : u = false → G a ∧ G (child b)) :
    G (if u then merged else (a, [b])).1 ∧
      (∀ e ∈ (if u then merged else (a, [b])).2, G (child e)) ∧
      (if u then merged else (a, [b])).2.length ≤ 1 := by
  obtain ⟨h₁, h₂, -, h₃⟩ := good_rebalance_ite (rest := []) hm hn (by simp)
  exact ⟨h₁, h₂, h₃⟩

/-- Prepending a branch over a repaired child under a good preceding sibling `prev` preserves
child goodness and shifts erasure length bounds by one. -/
theorem cons_erase_bounds {τ γ : Type*} {G : τ → Prop} {child : γ → τ}
    {prev : τ} {e₀ : γ} {rs : List γ} {n : ℕ}
    (hp : G prev)
    (h : G (child e₀) ∧ (∀ e ∈ rs, G (child e)) ∧ rs.length ≤ n ∧ n ≤ rs.length + 1) :
    G prev ∧ (∀ e ∈ e₀ :: rs, G (child e)) ∧ (e₀ :: rs).length ≤ n + 1 ∧
      n + 1 ≤ (e₀ :: rs).length + 1 :=
  ⟨hp, List.forall_mem_cons.2 ⟨h.1, h.2.1⟩, Nat.succ_le_succ h.2.2.1, Nat.succ_le_succ h.2.2.2⟩

end Cslib.DataStructure.MultiWay
