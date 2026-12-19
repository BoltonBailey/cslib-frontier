/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import CslibFrontier.Logics.Propositional.SemanticDerivation

/-!
# Internal Communication-Swap and CNF Interpolation Bridge Helpers

Privately imported helpers shared across the `LinearEquationalCalculus/` submodules:
* `sumElim_comp_swap`, `ecomplexity_swap`, and `ecomplexity_memLeft_of_memRight_swap` (used by
  `MonotoneRight`, `Resolution`, and `BoundedWeight`);
* `cnf_exists_interpolant_of_circuit` (used by `Resolution` and `ResLin`).
-/

public section

open Cslib.Communication Cslib.Circuits Cslib.Logic.PL.SemanticDerivation

namespace Cslib.Logic.PL.LinearEquationalCalculus.Internal

/-- Swapping the two private variable blocks `Y` and `Z` inside `Sum.elim`. -/
theorem sumElim_comp_swap {X Y Z : Type*} (u : X → Bool) (q : Y → Bool) (r : Z → Bool) :
    Sum.elim u (Sum.elim r q) ∘ Sum.map id Sum.swap = Sum.elim u (Sum.elim q r) := by
  funext w
  rcases w with _ | (_ | _) <;> rfl

/-- Player-swapping monotonicity for relational communication complexity via `Protocol.swap`. -/
theorem ecomplexity_swap {α β γ : Type*} {R : α → β → γ → Prop} {R' : β → α → γ → Prop}
    {A : Set α} {B : Set β}
    (himp : ∀ a ∈ A, ∀ b ∈ B, ∀ o, R' b a o → R a b o) :
    Protocol.ecomplexity R A B ≤ Protocol.ecomplexity R' B A :=
  Protocol.le_ecomplexity_iff.2 fun p hp =>
    (Protocol.ecomplexity_le_depth (p := p.swap) fun a ha b hb =>
      himp a ha b hb _ (by simpa [Protocol.run_swap] using hp b hb a ha)).trans_eq (by simp)

/-- Reduce deciding `MemLeft D` on `(A, B)` to deciding `MemRight D'` on `(B, A)` under a
swap equivalence `hiff`. -/
theorem ecomplexity_memLeft_of_memRight_swap {n : ℕ} {Y Z : Type*} {t : ℕ∞}
    {D : Set (Fin n ⊕ (Y ⊕ Z) → Bool)} {D' : Set (Fin n ⊕ (Z ⊕ Y) → Bool)}
    {A : Set ((Fin n → Bool) × (Y → Bool))} {B : Set ((Fin n → Bool) × (Z → Bool))}
    (hiff : ∀ u q r, Sum.elim u (Sum.elim r q) ∈ D' ↔ Sum.elim u (Sum.elim q r) ∈ D)
    (h : Protocol.ecomplexity (Decides (MemRight D')) B A ≤ t) :
    Protocol.ecomplexity (Decides (MemLeft D)) A B ≤ t :=
  (ecomplexity_swap fun a _ b _ o ho => by
    simpa only [Decides, MemLeft, MemRight, hiff] using ho).trans h

private theorem cnf_mem_models {X W : Type*} {φ : CNF (X ⊕ W)} {u : X → Bool} {w : W → Bool}
    (h : φ.eval (Sum.elim u w) = true) :
    (u, w) ∈ Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}) := by
  rintro _ ⟨c, hc, rfl⟩
  exact (CNF.eval_eq_true_iff _ _).mp h c hc

/-- Turn a circuit separating `Models` of `φ` and `ψ` into a `CNF.IsInterpolant` witness. -/
theorem cnf_exists_interpolant_of_circuit {n M : ℕ} {Y Z : Type*} {σ : Signature}
    {I : Interpretation σ Bool} {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    (hex : ∃ C : Circuit σ n 1, C.size ≤ M ∧
      (∀ u q, (u, q) ∈ Models ((fun c => {τ | c.eval τ = true}) '' {c | c ∈ φ}) →
        C.eval I u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ((fun c => {τ | c.eval τ = true}) '' {c | c ∈ ψ}) →
        C.eval I v 0 = false) :
    ∃ C : Circuit σ n 1, C.size ≤ M ∧ φ.IsInterpolant ψ fun u => C.eval I u 0 :=
  let ⟨C, hsize, hU, hV⟩ := hex
  ⟨C, hsize, fun u q hq => hU u q (cnf_mem_models hq),
    fun v r hr => hV v r (cnf_mem_models hr)⟩

end Cslib.Logic.PL.LinearEquationalCalculus.Internal
