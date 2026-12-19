/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.StateGraph.Multiplicative
import Mathlib.Tactic.FinCases

/-!
# The intersection of two reachable states need not be reachable

Both `(xy)z` and `x(yz)` compute `xyz`. Their final states include different quadratic
intermediates. Any path ending in their intersection must stay there, so it can never
introduce a first non-affine product. Indeed, a product of affine functions has even parity
on the cube. In the intersection, even parity forces the coefficient of `xyz` to vanish,
and even parity on the face `z = 0` rules out the remaining term `xy`.

This is an original example.
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

namespace Cubic

local notation "X" => Fin 3 → Bool
local notation "F" => X → Bool
local notation "I" => interpretation.pointwise X
local notation "A" => insert (1 : F) (inputs 3)

private def coord (i : Fin 3) : F := fun p => p i
private def triple : F := coord 0 * coord 1 * coord 2

private def ev (p : X) : F →ₗ[Bool] Bool := LinearMap.proj (φ := fun _ => Bool) p

private def face (z : Bool) : F →ₗ[Bool] Bool :=
  ev ![false, false, z] + ev ![false, true, z] +
    ev ![true, false, z] + ev ![true, true, z]

private def total : F →ₗ[Bool] Bool := face false + face true

private theorem total_mul {f g : F} (hf : f ∈ Submodule.span Bool A)
    (hg : g ∈ Submodule.span Bool A) : total (f * g) = 0 := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
    · rfl
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => simp [add_mul, hx, hy]
  | add_right _ _ _ _ _ _ hx hy => simp [mul_add, hx, hy]
  | smul_left _ _ _ _ _ h | smul_right _ _ _ _ _ h => simp [h]

private theorem face_zero {f : F}
    (h : f ∈ Submodule.span Bool (insert triple (insert (coord 1 * coord 2) A))) :
    face false f = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ h
  rintro _ (rfl | rfl | rfl | ⟨i, rfl⟩)
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

private theorem affine {f : F}
    (hl : f ∈ Submodule.span Bool (insert triple (insert (coord 0 * coord 1) A)))
    (hr : f ∈ Submodule.span Bool (insert triple (insert (coord 1 * coord 2) A)))
    (ht : total f = 0) : f ∈ Submodule.span Bool A := by
  obtain ⟨a, y, hy, rfl⟩ := Submodule.mem_span_insert.mp hl
  obtain ⟨b, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hy
  have hz₁ := total_mul hz (g := 1) (Submodule.subset_span (Set.mem_insert _ _))
  have hz₂ := face_zero ((Submodule.span_mono ((Set.subset_insert _ _).trans
    (Set.subset_insert _ _))) hz)
  have h := face_zero hr
  rw [mul_one] at hz₁
  simp only [map_add, map_smul, hz₁, hz₂, show total triple = 1 from rfl,
    show total (coord 0 * coord 1) = 0 from rfl, show face false triple = 0 from rfl,
    show face false (coord 0 * coord 1) = 1 from rfl, smul_eq_mul, mul_zero, mul_one, add_zero,
    zero_add] at ht h
  simpa [h, ht] using hz

private def state (q : F) : Set F := Submodule.span Bool (insert triple (insert q A))

private theorem only_affine {T : Set F} {k : ℕ} (p : PaidPath I andCost (inputs 3) T k)
    (h : T ⊆ state (coord 0 * coord 1) ∩ state (coord 1 * coord 2)) :
    T ⊆ (Submodule.span Bool A : Set F) := by
  induction p with
  | refl => rw [freeClosure_eq_span]
  | @gate T k _ op args ha hw ih =>
    have hr := ((freeClosure I andCost).le_closure _).trans h
    have hf := hr (Set.mem_insert _ _)
    specialize ih ((Set.subset_insert _ _).trans hr)
    cases op with
    | one | xor => exact (Nat.lt_irrefl 0 hw).elim
    | and =>
      have hg := affine hf.1 hf.2 (total_mul (ih (ha 0)) (ih (ha 1)))
      rw [freeClosure_eq_span]
      exact Submodule.span_le.mpr (Set.insert_subset
        (Submodule.subset_span (Set.mem_insert _ _)) (Set.insert_subset hg ih))

private theorem addMul {T : Set F} {k : ℕ} (p : StatePath I andCost (inputs 3) T k)
    {f g : F} (hf : f ∈ T) (hg : g ∈ T) :
    StatePath I andCost (inputs 3) (insert (f * g) T) (k + 1) :=
  p.gate Op.and ![f, g] (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

private theorem reach {q : F}
    (p : StatePath I andCost (inputs 3) (insert triple (insert q (inputs 3))) 2) :
    PaidPath I andCost (inputs 3) (state q) 2 := by
  have hp := p.contract
  rw [freeClosure_eq_span, Set.insert_comm (1 : F) triple, Set.insert_comm (1 : F) q] at hp
  exact hp

/-- The two parenthesizations of the cubic conjunction give states whose meet is
the affine space. Their intersection contains the cubic and is unreachable at any cost. -/
theorem exists_unreachable_inter :
    ∃ L R : MultiplicativeState 3,
      PaidPath I andCost (inputs 3) L.carrier 2 ∧ PaidPath I andCost (inputs 3) R.carrier 2 ∧
      L ⊓ R = ⊥ ∧ (fun p : X => p 0 && p 1 && p 2) ∈ L.carrier ∩ R.carrier ∧
      ∀ k, ¬ PaidPath I andCost (inputs 3) (L.carrier ∩ R.carrier) k := by
  have h (i : Fin 3) : coord i ∈ inputs 3 := ⟨i, rfl⟩
  have ht (q : F) : triple ∈ state q := Submodule.subset_span (Set.mem_insert _ _)
  have hl : PaidPath I andCost (inputs 3) (state (coord 0 * coord 1)) 2 :=
    reach (addMul (addMul .refl (h 0) (h 1)) (Set.mem_insert _ _) (Or.inr (h 2)))
  have hr : PaidPath I andCost (inputs 3) (state (coord 1 * coord 2)) 2 := by
    apply reach
    rw [triple, mul_assoc]
    exact addMul (addMul .refl (h 1) (h 2)) (Or.inr (h 0)) (Set.mem_insert _ _)
  let L : MultiplicativeState 3 := ⟨_, 2, hl⟩
  let R : MultiplicativeState 3 := ⟨_, 2, hr⟩
  refine ⟨L, R, hl, hr, ?_, ⟨ht _, ht _⟩, ?_⟩
  · apply le_bot_iff.mp
    change (L ⊓ R).carrier ⊆ freeClosure I andCost (inputs 3)
    rw [freeClosure_eq_span]
    exact only_affine (L ⊓ R).reachable.choose_spec
      (Set.subset_inter (show L ⊓ R ≤ L from inf_le_left) (show L ⊓ R ≤ R from inf_le_right))
  · intro k p
    have ha := only_affine p Set.Subset.rfl (a := triple) ⟨ht _, ht _⟩
    have hh := total_mul ha (g := 1) (Submodule.subset_span (Set.mem_insert _ _))
    rw [mul_one] at hh
    exact (by decide : total triple ≠ 0) hh

end Cubic

end Cslib.Circuits.Boolean.Zhegalkin
