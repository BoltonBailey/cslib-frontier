/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# Modules of counter programs with calls

A module of a counter program with calls is a Lean function from the numbers it uses (of the
procedures it calls, of its own procedures, of its primitives and of the global registers it owns)
to the bodies of its own procedures. Its correctness theorem assumes the specifications of the
procedures it calls, at their numbers, and proves those of its own procedures in any program whose
bodies at its own numbers are the module's bodies. A program is assembled by listing the bodies
that the modules build; that each body sits at its number is checked by `rfl`.

This file gives what such proofs need beyond the rules of `Turing.CounterProgram.WithCalls.Triple`:
a call rule from a specification that holds at one procedure
(`Turing.CounterProgram.WithCalls.Spec.call_of_holdsAt`), so that a module proves its procedures
without a specification of the whole program; the frame rule for global registers
(`Turing.CounterProgram.WithCalls.Triple.frame`), from the global registers that the reached
procedures store (`Turing.CounterProgram.WithCalls.Stmt.stores`), so that modules own disjoint
global registers; and the transfer of runs to a program that agrees on the reached procedures and
primitives (`Turing.CounterProgram.WithCalls.Triple.of_agreeOn`).

## Main definitions

* `Turing.CounterProgram.WithCalls.Stmt.calls`, `Turing.CounterProgram.WithCalls.Stmt.prims`,
  `Turing.CounterProgram.WithCalls.Stmt.stores`: the procedures that a statement calls, the
  primitives it uses and the global registers it stores.
* `Turing.CounterProgram.WithCalls.AgreeOn`: a second program agrees with a first one on a set of
  procedures closed under calls.

## Main results

* `Turing.CounterProgram.WithCalls.Spec.call_of_holdsAt`: the call rule from the specification of
  the callee at its number.
* `Turing.CounterProgram.WithCalls.Triple.call_of_small`,
  `Turing.CounterProgram.WithCalls.Triple.call_seq_of_small`: the same from an exact start whose
  registers stay small.
* `Turing.CounterProgram.WithCalls.Triple.frame`: global registers that no reached procedure
  stores keep their values.
* `Turing.CounterProgram.WithCalls.Triple.of_agreeOn`,
  `Turing.CounterProgram.WithCalls.Spec.HoldsAt.of_agreeOn`: triples and specifications depend
  only on the procedures and primitives that they reach.
-/

public section

namespace Turing.CounterProgram.WithCalls

namespace Stmt

/-- The procedures that a statement calls. -/
@[expose] def calls : Stmt → List ℕ
  | call _ p _ => [p]
  | seq s t | ite _ _ s t => s.calls ++ t.calls
  | loop _ _ s => s.calls
  | _ => []

/-- The primitives that a statement uses. -/
@[expose] def prims : Stmt → List ℕ
  | prim _ k _ => [k]
  | seq s t | ite _ _ s t => s.prims ++ t.prims
  | loop _ _ s => s.prims
  | _ => []

/-- The global registers that a statement stores. -/
@[expose] def stores : Stmt → List ℕ
  | store j _ => [j]
  | seq s t | ite _ _ s t => s.stores ++ t.stores
  | loop _ _ s => s.stores
  | _ => []

end Stmt

variable {P P' : WithCalls} {w : List Bool} {W G n : ℕ} {s : Stmt}
  {pre post : List ℕ × List ℕ → Prop}

/-- **The call rule from the specification at the callee.** A call of procedure `p` runs if `p`
meets the specification `S` on the global registers and the arguments of the call, these satisfy
the precondition of `p`, the budget covers the registers of the caller and the budget of `p`, and
the postcondition of `p` gives that of the call. -/
theorem Spec.call_of_holdsAt {S : Spec} {i p : ℕ} {args : List Expr}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ S.HoldsAt P w W G p g (args.map (·.eval r)) ∧
      S.pre p g (args.map (·.eval r)) ∧ width r + 1 + S.need p g (args.map (·.eval r)) ≤ n ∧
      ∀ g' v, S.post p g (args.map (·.eval r)) g' v →
        Fits W G (g', write r i v) ∧ post (g', write r i v)) :
    P.Triple w W G n pre (.call i p args) post := fun ⟨g, r⟩ hx => by
  obtain ⟨hfit, hS, hpre, hn, hpost⟩ := h g r hx
  obtain ⟨⟨g', r'⟩, hr, hq⟩ := hS hpre _ rfl
  exact ⟨_, .call hfit hr (hpost g' _ hq).1 hn, (hpost g' _ hq).2⟩

/-- A call from an exact start with at most `c` local registers below `2 ^ s`: the budget covers
those registers and the budget of `p`, and the value of the call is again below `2 ^ s`. -/
theorem Triple.call_of_small {S : Spec} {c s i p : ℕ} {args : List Expr} {g r : List ℕ}
    {Q : List ℕ × List ℕ → Prop} (hW : c * (2 * s + 1) ≤ W)
    (hS : S.HoldsAt P w W G p g (args.map (·.eval r)))
    (hpre : S.pre p g (args.map (·.eval r))) (hg : width g ≤ G) (hr : Small c s r)
    (hn : c * (2 * s + 1) + 1 + S.need p g (args.map (·.eval r)) ≤ n) (hi : i < c)
    (k : ∀ g' v, S.post p g (args.map (·.eval r)) g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small c s (write r i v) → Q (g', write r i v))) :
    P.Triple w W G n (· = (g, r)) (.call i p args) Q :=
  Spec.call_of_holdsAt fun _ _ h => by
    cases h
    refine ⟨fits_of_small hW hg hr, hS, hpre, by have := hr.width_le; omega, fun g' v hp => ?_⟩
    obtain ⟨hg', hv, hq⟩ := k g' v hp
    exact ⟨fits_of_small hW hg' (hr.write hi hv), hq (hr.write hi hv)⟩

/-- `Turing.CounterProgram.WithCalls.Triple.call_of_small` for a call that meets its
specification (`Turing.CounterProgram.WithCalls.Spec.Call`) on the values `vals` of the
arguments, with the postcondition `Qc` of the call. -/
theorem Triple.call_of_small_of_call {S : Spec} {c s i p m : ℕ} {args : List Expr}
    {vals g r : List ℕ} {Q : List ℕ × List ℕ → Prop} {Qc : List ℕ → ℕ → Prop}
    (hW : c * (2 * s + 1) ≤ W) (hn : c * (2 * s + 1) + 1 + m ≤ n)
    (hargs : args.map (·.eval r) = vals) (hC : S.Call P w W G p g vals m Qc) (hg : width g ≤ G)
    (hr : Small c s r) (hi : i < c)
    (k : ∀ g' v, Qc g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small c s (write r i v) → Q (g', write r i v))) :
    P.Triple w W G n (· = (g, r)) (.call i p args) Q := by
  subst hargs
  obtain ⟨hS, hpre, hneed, hQ⟩ := hC
  exact call_of_small hW hS hpre hg hr (by omega) hi fun g' v hp => k g' v (hQ g' v hp)

/-- `Turing.CounterProgram.WithCalls.Triple.call_of_small`, followed by `st`. -/
theorem Triple.call_seq_of_small {S : Spec} {c s i p : ℕ} {args : List Expr} {g r : List ℕ}
    {st : Stmt} {Q : List ℕ × List ℕ → Prop} (hW : c * (2 * s + 1) ≤ W)
    (hS : S.HoldsAt P w W G p g (args.map (·.eval r)))
    (hpre : S.pre p g (args.map (·.eval r))) (hg : width g ≤ G) (hr : Small c s r)
    (hn : c * (2 * s + 1) + 1 + S.need p g (args.map (·.eval r)) ≤ n) (hi : i < c)
    (k : ∀ g' v, S.post p g (args.map (·.eval r)) g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small c s (write r i v) → P.Triple w W G n (· = (g', write r i v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (.call i p args) st) Q :=
  Triple.seq (mid := fun x => ∃ g' v, S.post p g (args.map (·.eval r)) g' v ∧
      Small c s x.2 ∧ x = (g', write r i v))
    (call_of_small hW hS hpre hg hr hn hi fun g' v hp =>
      ⟨(k g' v hp).1, (k g' v hp).2.1, fun hs => ⟨g', v, hp, hs, rfl⟩⟩)
    fun x ⟨g', v, hp, hs, h⟩ => by subst h; exact (k g' v hp).2.2 hs _ rfl

/-! ### The frame rule for global registers -/

/-- A global register that the statement and the procedures it reaches do not store keeps its
value. The procedures in `D` call only procedures in `D` and store only registers in `S`. -/
theorem Runs.getD_eq_of_stores {D S : ℕ → Prop}
    (hD : ∀ p, D p → (∀ q ∈ (P.body p).calls, D q) ∧ ∀ j ∈ (P.body p).stores, S j)
    {x x' : List ℕ × List ℕ} (h : P.Runs w W G s x n x') (hc : ∀ q ∈ s.calls, D q)
    (hs : ∀ j ∈ s.stores, S j) {j : ℕ} (hj : ¬ S j) : x'.1.getD j 0 = x.1.getD j 0 := by
  induction h with
  | @store j₀ _ _ _ _ _ _ =>
    simp only [Stmt.stores, List.mem_singleton, forall_eq] at hs
    exact (getD_write ..).trans (ite_eq_right fun h : j = j₀ => hj (h ▸ hs))
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.calls, Stmt.stores, List.mem_append] at hc hs
    rw [ih₂ (fun q hq => hc q (.inr hq)) (fun j hj => hs j (.inr hj)),
      ih₁ (fun q hq => hc q (.inl hq)) (fun j hj => hs j (.inl hj))]
  | ite_lt _ _ ih =>
    simp only [Stmt.calls, Stmt.stores, List.mem_append] at hc hs
    exact ih (fun q hq => hc q (.inl hq)) (fun j hj => hs j (.inl hj))
  | ite_ge _ _ ih =>
    simp only [Stmt.calls, Stmt.stores, List.mem_append] at hc hs
    exact ih (fun q hq => hc q (.inr hq)) (fun j hj => hs j (.inr hj))
  | loop_lt _ _ _ ih₁ ih₂ =>
    rw [ih₂ hc hs, ih₁ hc hs]
  | @call _ p _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (hD p (hc p (by simp [Stmt.calls]))).1 (hD p (hc p (by simp [Stmt.calls]))).2
  | _ => rfl

/-- **The frame rule.** A statement whose reached procedures and itself store only global
registers in `S` leaves the other global registers unchanged. -/
theorem Triple.frame {D S : ℕ → Prop}
    (hD : ∀ p, D p → (∀ q ∈ (P.body p).calls, D q) ∧ ∀ j ∈ (P.body p).stores, S j)
    (hc : ∀ q ∈ s.calls, D q) (hs : ∀ j ∈ s.stores, S j) {x : List ℕ × List ℕ}
    (h : P.Triple w W G n (· = x) s post) :
    P.Triple w W G n (· = x) s fun y => post y ∧ ∀ j, ¬ S j → y.1.getD j 0 = x.1.getD j 0 := by
  rintro _ rfl
  obtain ⟨y, hr, hq⟩ := h _ rfl
  exact ⟨y, hr, hq, fun j hj => hr.getD_eq_of_stores hD hc hs hj⟩

/-! ### Programs that agree on the reached procedures -/

/-- `P.AgreeOn P' D`: the procedures in `D` call only procedures in `D`, have the same bodies in
`P'` as in `P`, and use primitives that are the same in `P'` as in `P`. -/
@[expose] def AgreeOn (P P' : WithCalls) (D : ℕ → Prop) : Prop :=
  ∀ p, D p → P'.body p = P.body p ∧ (∀ q ∈ (P.body p).calls, D q) ∧
    ∀ k ∈ (P.body p).prims, P'.prim k = P.prim k

/-- A run reaches only procedures and primitives on which the programs agree, so it is a run of
the second program. -/
theorem Runs.of_agreeOn {D : ℕ → Prop} (hP : P.AgreeOn P' D) {x x' : List ℕ × List ℕ}
    (h : P.Runs w W G s x n x') (hc : ∀ q ∈ s.calls, D q)
    (hk : ∀ k ∈ s.prims, P'.prim k = P.prim k) : P'.Runs w W G s x n x' := by
  induction h with
  | skip h₁ => exact .skip h₁
  | assign h₁ h₂ => exact .assign h₁ h₂
  | read h₁ h₂ => exact .read h₁ h₂
  | load h₁ h₂ => exact .load h₁ h₂
  | store h₁ h₂ => exact .store h₁ h₂
  | @prim _ k _ _ _ _ h₁ h₂ =>
    have := hk k (by simp [Stmt.prims])
    rw [← this] at h₂ ⊢
    exact .prim h₁ h₂
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.calls, Stmt.prims, List.mem_append] at hc hk
    exact .seq (ih₁ (fun q hq => hc q (.inl hq)) fun k hk' => hk k (.inl hk'))
      (ih₂ (fun q hq => hc q (.inr hq)) fun k hk' => hk k (.inr hk'))
  | ite_lt h₁ _ ih =>
    simp only [Stmt.calls, Stmt.prims, List.mem_append] at hc hk
    exact .ite_lt h₁ (ih (fun q hq => hc q (.inl hq)) fun k hk' => hk k (.inl hk'))
  | ite_ge h₁ _ ih =>
    simp only [Stmt.calls, Stmt.prims, List.mem_append] at hc hk
    exact .ite_ge h₁ (ih (fun q hq => hc q (.inr hq)) fun k hk' => hk k (.inr hk'))
  | loop_ge h₁ h₂ => exact .loop_ge h₁ h₂
  | loop_lt h₁ _ _ ih₁ ih₂ => exact .loop_lt h₁ (ih₁ hc hk) (ih₂ hc hk)
  | @call _ p _ _ _ _ _ _ _ h₁ _ h₂ h₃ ih =>
    obtain ⟨hb, hc', hk'⟩ := hP p (hc p (by simp [Stmt.calls]))
    exact .call h₁ (hb ▸ ih hc' hk') h₂ h₃

/-- Triples transfer to a program that agrees on the reached procedures and primitives. -/
theorem Triple.of_agreeOn {D : ℕ → Prop} (hP : P.AgreeOn P' D) (hc : ∀ q ∈ s.calls, D q)
    (hk : ∀ k ∈ s.prims, P'.prim k = P.prim k) (h : P.Triple w W G n pre s post) :
    P'.Triple w W G n pre s post := fun x hx =>
  let ⟨x', hr, hq⟩ := h x hx
  ⟨x', hr.of_agreeOn hP hc hk, hq⟩

/-- Specifications transfer to a program that agrees on the reached procedures and primitives. -/
theorem Spec.HoldsAt.of_agreeOn {S : Spec} {D : ℕ → Prop} (hP : P.AgreeOn P' D) {p : ℕ}
    (hp : D p) {g args : List ℕ} (h : S.HoldsAt P w W G p g args) :
    S.HoldsAt P' w W G p g args := fun hpre => by
  obtain ⟨hb, hc, hk⟩ := hP p hp
  exact hb ▸ (h hpre).of_agreeOn hP hc hk

end Turing.CounterProgram.WithCalls
