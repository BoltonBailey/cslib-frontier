/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Data.Fintype.BigOperators

/-!
# Eliminating a block of variables in Resolution

A clause blocks an assignment on a set of variables if every literal is on that
set and is false there. Resolution can eliminate the other variables while
keeping previously derived lines.

## Main definitions

* `Clause.Blocks` records the falsified literals and their support.

## Main results

* `CNF.IsProof.block_pattern` uses a binary tree to block one local assignment.
* `CNF.IsProof.block_all` blocks every local assignment falsifying a given predicate.
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {X : Type*} [DecidableEq X] {φ : CNF X} {ls : List (Clause X)}

/-- All literals of `c` have their variables in `S` and are false under `σ`. -/
@[expose] def Clause.Blocks (c : Clause X) (S : Finset X) (σ : X → Bool) : Prop :=
  ∀ l ∈ c, l.1 ∈ S ∧ σ l.1 = !l.2

private theorem drop_pivot {S : Finset X} {σ : X → Bool} {v : X}
    {c : Clause X} {b : Bool} (h : Clause.Blocks c (insert v S) (Function.update σ v b))
    (l : Literal X) (hl : l ∈ c) (hne : l ≠ (v, !b)) : l.1 ∈ S ∧ σ l.1 = !l.2 := by
  obtain ⟨u, e⟩ := l
  obtain ⟨hm, he⟩ := h _ hl
  change u ∈ insert v S at hm
  change Function.update σ v b u = !e at he
  have hu : u ≠ v := by
    rintro rfl
    rw [Function.update_self] at he
    apply hne
    simp [he]
  rw [Function.update_of_ne hu] at he
  exact ⟨(mem_insert.mp hm).resolve_left hu, he⟩

/-- Branch on the remaining variables `T`, deriving a subclause of the pattern
excluding `σ` on `S`. When a pivot is absent we simply retain the stronger clause. -/
theorem CNF.IsProof.block_pattern (T S : Finset X) (σ : X → Bool)
    (hls : φ.IsProof ls) (hd : Disjoint T S)
    (h : ∀ τ : X → Bool, (∀ v ∈ S, τ v = σ v) →
      ∃ c, (c ∈ φ ∨ c ∈ ls) ∧ Clause.Blocks c (T ∪ S) τ) :
    ∃ ls', φ.IsProof ls' ∧ ls ⊆ ls' ∧ ls'.length + 1 ≤ ls.length + 2 ^ (T.card + 1) ∧
      ∃ c ∈ ls', Clause.Blocks c S σ := by
  induction T using Finset.induction_on generalizing S σ ls with
  | empty =>
    obtain ⟨c, hc, hb⟩ := h σ (fun _ _ => rfl)
    rw [empty_union] at hb
    rcases hc with hc | hc
    · exact ⟨c :: ls, hls.mem hc, fun _ h => List.mem_cons_of_mem _ h,
        by simp, c, List.mem_cons_self, hb⟩
    · exact ⟨ls, hls, fun _ h => h, by simp, c, hc, hb⟩
  | @insert v T hv ih =>
    obtain ⟨hvs, hds⟩ := disjoint_insert_left.mp hd
    have hdis : Disjoint T (insert v S) := disjoint_insert_right.mpr ⟨hv, hds⟩
    have aux (b : Bool) (L : List (Clause X)) (hl : ls ⊆ L) (hp : φ.IsProof L) :=
      ih (insert v S) (Function.update σ v b) hp hdis (by
        intro τ hτ
        obtain ⟨c, hc, hb⟩ := h τ fun x hx =>
          (hτ x (mem_insert_of_mem hx)).trans
            (Function.update_of_ne (show x ≠ v from fun e => hvs (e ▸ hx)) _ _)
        rw [insert_union, ← union_insert] at hb
        exact ⟨c, hc.imp_right (fun h => hl h), hb⟩)
    obtain ⟨L, hL, hsub, hlen, a, ha, h₀⟩ := aux false ls (fun _ h => h) hls
    obtain ⟨R, hR, hsub', hlen', b, hb, h₁⟩ := aux true L hsub hL
    rw [card_insert_of_notMem hv, pow_succ _ (T.card + 1)]
    have hsubR := List.Subset.trans hsub hsub'
    by_cases hpos : (v, true) ∈ a
    · by_cases hneg : (v, false) ∈ b
      · refine ⟨a.resolvent b v :: R, hR.resolvent v (hsub' ha) hb hpos hneg,
          fun _ h => List.mem_cons_of_mem _ (hsubR h), by rw [List.length_cons]; omega,
          _, List.mem_cons_self, ?_⟩
        intro l hl
        rcases Clause.mem_resolvent.mp hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
        · exact drop_pivot h₀ l hl hne
        · exact drop_pivot h₁ l hl hne
      · exact ⟨R, hR, hsubR, by omega, b, hb,
          fun l h => drop_pivot h₁ l h (fun he => hneg (he ▸ h))⟩
    · exact ⟨R, hR, hsubR, by omega, a, hsub' ha,
        fun l h => drop_pivot h₀ l h (fun he => hpos (he ▸ h))⟩

/-- Derive clauses on `S` covering all inputs where `g` is false. -/
theorem CNF.IsProof.block_all (T S : Finset X) (g : (X → Bool) → Bool)
    (hls : φ.IsProof ls)
    (hlocal : ∀ σ τ, (∀ v ∈ S, σ v = τ v) → g σ = g τ)
    (h : ∀ τ, g τ = false → ∃ c, (c ∈ φ ∨ c ∈ ls) ∧ Clause.Blocks c (T ∪ S) τ) :
    ∃ L, φ.IsProof L ∧ ls ⊆ L ∧ L.length ≤ ls.length + 2 ^ (S.card + (T.card + 1)) ∧
      ∀ τ, g τ = false → ∃ c ∈ L, Clause.Blocks c S τ := by
  let extend (x : S → Bool) (v : X) : Bool := if hv : v ∈ S then x ⟨v, hv⟩ else false
  have aux (U : Finset (S → Bool)) (hU : ∀ x ∈ U, g (extend x) = false) :
      ∃ L, φ.IsProof L ∧ ls ⊆ L ∧ L.length ≤ ls.length + U.card * 2 ^ (T.card + 1) ∧
        ∀ x ∈ U, ∃ c ∈ L, Clause.Blocks c S (extend x) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨ls, hls, fun _ h => h, by simp, by simp⟩
    | @insert x U hx ih =>
      obtain ⟨L, hL, hs, hl, hall⟩ := ih (fun y hy => hU y (mem_insert_of_mem hy))
      rw [card_insert_of_notMem hx, Nat.add_mul, one_mul]
      obtain ⟨M, hM, hs', hm, c, hc, hb⟩ :=
        hL.block_pattern (T \ S) S (extend x) sdiff_disjoint (by
          intro τ hτ
          obtain ⟨d, hd, hblock⟩ := h τ ((hlocal _ _ hτ).trans (hU x (mem_insert_self _ _)))
          rw [sdiff_union_self_eq_union]
          exact ⟨d, hd.imp_right (fun h => hs h), hblock⟩)
      have hcard : 2 ^ ((T \ S).card + 1) ≤ 2 ^ (T.card + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (card_le_card sdiff_subset))
      refine ⟨M, hM, List.Subset.trans hs hs', by omega, fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨c, hc, hb⟩
      · obtain ⟨d, hd, hd'⟩ := hall y hy
        exact ⟨d, hs' hd, hd'⟩
  let bad := univ.filter fun x => g (extend x) = false
  obtain ⟨L, hL, hs, hl, hall⟩ := aux bad (fun _ hx => (mem_filter.mp hx).2)
  have hcard : bad.card ≤ 2 ^ S.card := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
      card_le_card (subset_univ bad)
  rw [pow_add]
  refine ⟨L, hL, hs, hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _), ?_⟩
  intro τ hτ
  let x : S → Bool := fun v => τ v.val
  have hx (v) (hv : v ∈ S) : extend x v = τ v := by simp [extend, hv, x]
  obtain ⟨c, hc, hb⟩ := hall x (mem_filter.mpr ⟨mem_univ _, (hlocal _ _ hx).trans hτ⟩)
  refine ⟨c, hc, fun l h => ?_⟩
  obtain ⟨hm, he⟩ := hb l h
  exact ⟨hm, (hx _ hm).symm.trans he⟩

end Cslib.Logic.PL
