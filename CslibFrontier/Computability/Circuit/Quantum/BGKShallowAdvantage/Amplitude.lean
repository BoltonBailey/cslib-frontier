/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Internal
import CslibFrontier.Foundations.Data.BitString.Sign.Parity

/-!
# Exact amplitude evaluation and Pauli-frame cancellation for `bgkLayer1..4`

Internal proof engine (privately imported by `BGKShallowAdvantage.lean`) proving exact zero
amplitude on rejected outcomes for the depth-4 2-track circuit
`bgkLayer1 ++ bgkLayer2 ++ bgkLayer3 ++ bgkLayer4`.

## Main results

* `Cslib.Quantum.Internal.bgkCircuit4_run_eq_zero_of_not_accepts`: zero-amplitude theorem for
  every rejected outcome `bgkAccepts N i₁ i₂ r c z = false`.
-/

public section

namespace Cslib.Quantum.Internal

open Finset Cslib.BitString
open scoped Cslib.Quantum.Internal

/-! ### 1. Two-qubit Clifford entries, involutions, and Layer 1–3 graph state -/

private def rowEntryZ : Fin 3 → Bool → Bool → Bool → Bool → ℤ
  | 0, z₀, z₁, x₀, x₁ => if (z₀ && x₁) ^^ (z₁ && x₀) then -1 else 1
  | 1, z₀, z₁, x₀, x₁ => if z₀ = x₀ ∧ z₁ = x₁ then 1 else 0
  | 2, z₀, z₁, x₀, x₁ => if (z₁ && x₀) ^^ ((z₀ ^^ x₀) && x₁) then -1 else 1

private noncomputable def rowScale : Fin 3 → ℂ
  | 0 => (1 / 2 : ℂ) | 1 => 1 | 2 => (1 / 2 : ℂ)

private def colEntryZ : Fin 3 → Bool → Bool → Bool → Bool → ℤ
  | 0, z₀, z₁, x₀, x₁ => if z₁ = x₀ then (if z₀ && x₁ then -1 else 1) else 0
  | 1, z₀, z₁, x₀, x₁ => if z₁ = x₁ then (if z₀ && x₀ then -1 else 1) else 0
  | 2, z₀, z₁, x₀, x₁ => if z₁ = (x₀ ^^ x₁) then (if z₀ && x₀ then -1 else 1) else 0

private theorem mul_cnot_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (y x : Fin 2 → Bool) :
    (A * (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x =
      A y (Function.update x 1 (x 1 ^^ x 0)) := by
  have hcnot (u : Fin 2 → Bool) :
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) u x =
        if u = Function.update x 1 (x 1 ^^ x 0) then 1 else 0 :=
    Gate.ofPerm_apply _ u x
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
  · rw [hcnot, ite_eq_left rfl, mul_one]
  · intro u hu
    rw [hcnot, ite_eq_right hu, mul_zero]

private theorem mul_swap_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (y x : Fin 2 → Bool) :
    (A * (Gate.swap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x = A y ![x 1, x 0] := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![x 1, x 0]]
  · simp [Gate.swap_apply]
  · intro u hu
    simp only [Gate.swap_apply]
    rw [ite_eq_right hu, mul_zero]

private theorem swap_mul_apply (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (y x : Fin 2 → Bool) :
    ((Gate.swap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) * A) y x = A ![y 1, y 0] x := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![y 1, y 0]]
  · have hy : y = ![(![y 1, y 0] : Fin 2 → Bool) 1, (![y 1, y 0] : Fin 2 → Bool) 0] :=
      funext fun i => by fin_cases i <;> rfl
    rw [Gate.swap_apply, ite_eq_left hy, one_mul]
  · intro u hu
    have hne : y ≠ ![u 1, u 0] := fun h => hu (funext fun i => by fin_cases i <;> simp [h])
    simp only [Gate.swap_apply]
    rw [ite_eq_right hne, zero_mul]

private theorem rowGate_apply (r : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] =
      rowScale r * (rowEntryZ r z₀ z₁ x₀ x₁ : ℂ) := by
  fin_cases r
  · simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_mul, mul_swap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hadamardLeft_mul_hadamardRight, signVal,
      apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one,
      apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one]
  · have hiff : (![z₀, z₁] : Fin 2 → Bool) = ![x₀, x₁] ↔ z₀ = x₀ ∧ z₁ = x₁ :=
      ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩,
        fun ⟨h0, h1⟩ => funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1⟩
    simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_one, Matrix.one_apply, one_mul, hiff]
    split_ifs <;> norm_num
  · simp only [rowGate, rowScale, rowEntryZ, Submonoid.coe_mul]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (![x₀, z₀ ^^ x₀] : Fin 2 → Bool)]
    · rw [mul_cnot_apply, swap_mul_apply, hadamardLeftGate_apply, hadamardRightGate_apply]
      have hxor : ((z₀ ^^ x₀) ^^ x₀) = z₀ := by cases z₀ <;> cases x₀ <;> rfl
      simp only [Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_ne_one,
        ↓reduceIte, hxor]
      rw [mul_mul_mul_comm, inv_sqrt_two_mul_self, ← ofReal_signVal_xor]
      simp only [signVal, apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one]
      split_ifs <;> norm_num
    · intro u hu
      rw [mul_cnot_apply, swap_mul_apply, hadamardLeftGate_apply, hadamardRightGate_apply]
      simp only [Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_ne_one,
        ↓reduceIte]
      by_cases h0 : u 0 = x₀
      · by_cases h1 : z₀ = (u 1 ^^ u 0)
        · have hu1 : u 1 = (z₀ ^^ x₀) := by
            rw [h1, h0]
            cases u 1 <;> cases x₀ <;> rfl
          exact absurd (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => hu1) hu
        · simp [h1]
      · simp [h0]

private theorem colGate_apply (c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] =
      ((1 / √2 : ℝ) : ℂ) * (colEntryZ c z₀ z₁ x₀ x₁ : ℂ) := by
  fin_cases c
  · simp only [colGate, colEntryZ, Submonoid.coe_mul, swap_mul_apply,
      hadamardRightGate_apply, Matrix.cons_val_zero, Matrix.cons_val_one, signVal]
    cases z₀ <;> cases x₁ <;> split_ifs <;> simp_all
  · simp only [colGate, colEntryZ, hadamardLeftGate_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, signVal]
    cases z₀ <;> cases x₀ <;> split_ifs <;> simp_all
  · simp only [colGate, colEntryZ, Submonoid.coe_mul, mul_cnot_apply, hadamardLeftGate_apply,
      Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_ne_one,
      ↓reduceIte, Bool.xor_comm x₁ x₀, signVal]
    split_ifs <;> simp_all

private theorem lift_sign_involution {scale : ℂ} {bL bY bR : Bool} {e₁ e₂ : ℤ}
    (hZ : (if bL then (-1 : ℤ) else 1) * e₁ =
      (if bY then (-1 : ℤ) else 1) * (if bR then (-1 : ℤ) else 1) * e₂) :
    (signVal bL : ℂ) * (scale * (e₁ : ℂ)) =
      (if bY then (-1 : ℂ) else 1) * (signVal bR : ℂ) * (scale * (e₂ : ℂ)) := by
  simp only [signVal, apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one]
  have hC := congrArg (Int.cast : ℤ → ℂ) hZ
  simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hC
  linear_combination scale * hC

private theorem rowGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then -1 else 1
    (signVal ((m.z₀ && x₀) ^^ (m.z₁ && x₁)) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.x₀, x₁ ^^ m.x₁] =
    ySign * (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, z₀ ^^ z₁) c) : ℂ) *
      (rowGate r : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  dsimp only
  rw [rowGate_apply, rowGate_apply]
  exact lift_sign_involution <|
    (by decide : ∀ (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool),
      let m := bgkSymp r c
      (if (m.z₀ && x₀) ^^ (m.z₁ && x₁) then (-1 : ℤ) else 1) *
        rowEntryZ r z₀ z₁ (x₀ ^^ m.x₀) (x₁ ^^ m.x₁) =
      (if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℤ) else 1) *
        (if Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, z₀ ^^ z₁) c then (-1 : ℤ) else 1) *
        rowEntryZ r z₀ z₁ x₀ x₁) r c z₀ z₁ x₀ x₁

private theorem colGate_involution (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool) :
    let m := bgkSymp r c
    let ySign : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then -1 else 1
    (signVal ((m.z₀ && x₀) ^^ (m.z₁ && x₁)) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀ ^^ m.x₀, x₁ ^^ m.x₁] =
    ySign *
      (signVal (Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, (z₀ ^^ z₁) ^^ decide (c = 2)) r) : ℂ) *
      (colGate c : Matrix _ _ ℂ) ![z₀, z₁] ![x₀, x₁] := by
  dsimp only
  rw [colGate_apply, colGate_apply]
  exact lift_sign_involution <|
    (by decide : ∀ (r c : Fin 3) (z₀ z₁ x₀ x₁ : Bool),
      let m := bgkSymp r c
      (if (m.z₀ && x₀) ^^ (m.z₁ && x₁) then (-1 : ℤ) else 1) *
        colEntryZ c z₀ z₁ (x₀ ^^ m.x₀) (x₁ ^^ m.x₁) =
      (if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℤ) else 1) *
        (if Cslib.PCP.TwoProverGame.entry₃ (z₀, z₁, (z₀ ^^ z₁) ^^ decide (c = 2)) r
          then (-1 : ℤ) else 1) *
        colEntryZ c z₀ z₁ x₀ x₁) r c z₀ z₁ x₀ x₁

private noncomputable def bgkTrackEdgeSign (N : ℕ) (t : Fin 2)
    (x : Fin (bgkQubits N) → Bool) : ℂ :=
  ∏ j : Fin (N - 1),
    (signVal (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) &&
      x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
    (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) &&
      x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩)) : ℂ)

private noncomputable def bgkTrackHSign (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (z x : Fin (bgkQubits N) → Bool) : ℂ :=
  ∏ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
    (signVal (z (bgkTrackQubit N t w) && x (bgkTrackQubit N t w)) : ℂ)

private theorem eval_cz_gate {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (ψ : Qubits m)
    (x : Fin m → Bool) :
    ((⟨2, Gate.cz, wire2 q₀ q₁ h⟩ : PlacedGate m).eval ψ).ofLp x =
      (signVal (x q₀ && x q₁) : ℂ) * ψ.ofLp x := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    placed_wire2_matrix_apply, Gate.cz_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_single x]
  · cases x q₀ <;> cases x q₁ <;> simp [signVal]
  · intro u _ hu
    by_cases hout : ∀ j, j ≠ q₀ → j ≠ q₁ → x j = u j
    · by_cases hpair : (![x q₀, x q₁] : Fin 2 → Bool) = ![u q₀, u q₁]
      · exfalso
        exact hu (funext fun j =>
          if hj0 : j = q₀ then hj0 ▸ (congrFun hpair 0).symm
          else if hj1 : j = q₁ then hj1 ▸ (congrFun hpair 1).symm
          else (hout j hj0 hj1).symm)
      · simp [hpair]
    · simp [hout]
  · exact fun hx => absurd (mem_univ _) hx

private theorem eval_cz_track (N : ℕ) (t : Fin 2) (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    (hne : ∀ j, bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j))
    (ψ : Qubits (bgkQubits N)) (x : Fin (bgkQubits N) → Bool) :
    (Circuit.eval (bgkCZTrack (t := t) N w₀ w₁ hne) ψ).ofLp x =
      (∏ j : Fin (N - 1),
        (signVal (x (bgkTrackQubit N t (w₀ j)) && x (bgkTrackQubit N t (w₁ j))) : ℂ)) *
        ψ.ofLp x := by
  unfold bgkCZTrack
  change _ = ((List.finRange (N - 1)).map fun j =>
    (signVal (x (bgkTrackQubit N t (w₀ j)) && x (bgkTrackQubit N t (w₁ j))) : ℂ)).prod * ψ.ofLp x
  induction List.finRange (N - 1) generalizing ψ with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, Circuit.eval_cons, ih, eval_cz_gate, List.map_cons, List.prod_cons]
    ring

private theorem eval_layers123 (N : ℕ) (x : Fin (bgkQubits N) → Bool) :
    (Circuit.eval (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N) (ket (fun _ => false))).ofLp x =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) *
        (bgkTrackEdgeSign N 0 x * bgkTrackEdgeSign N 1 x) := by
  rw [Circuit.eval_append, Circuit.eval_append]
  simp only [bgkLayer3, bgkLayer2, bgkCZLayer, Circuit.eval_append, eval_cz_track]
  have hL1 : (Circuit.eval (bgkLayer1 N) (ket (fun _ => false))).ofLp x =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) := by
    rw [Circuit.eval_ket_apply, bgkLayer1,
      singleLayer_hadamard_list_matrix _ (List.nodup_finRange _)]
    simp [List.toFinset_finRange, signVal]
  rw [hL1, bgkTrackEdgeSign, bgkTrackEdgeSign, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-! ### 2. Permutation factorization of Layer 4 on valid inputs -/

private theorem matrix_mul_disjoint_support {m : ℕ} {S₁ S₂ : Finset (Fin m)}
    (hdisj : Disjoint S₁ S₂)
    {M₁ M₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    {F₁ F₂ : (Fin m → Bool) → (Fin m → Bool) → ℂ}
    (hM₁ : ∀ y x, M₁ y x = if ∀ q ∉ S₁, y q = x q then F₁ y x else 0)
    (hM₂ : ∀ y x, M₂ y x = if ∀ q ∉ S₂, y q = x q then F₂ y x else 0)
    (hF₁ : ∀ y₁ y₂ x₁ x₂, (∀ q ∈ S₁, y₁ q = y₂ q) → (∀ q ∈ S₁, x₁ q = x₂ q) →
      F₁ y₁ x₁ = F₁ y₂ x₂)
    (hF₂ : ∀ y₁ y₂ x₁ x₂, (∀ q ∈ S₂, y₁ q = y₂ q) → (∀ q ∈ S₂, x₁ q = x₂ q) →
      F₂ y₁ x₁ = F₂ y₂ x₂)
    (y x : Fin m → Bool) :
    (M₂ * M₁) y x = if ∀ q ∉ S₁ ∪ S₂, y q = x q then F₂ y x * F₁ y x else 0 := by
  classical
  rw [Matrix.mul_apply]
  let w₀ : Fin m → Bool := fun q => if q ∈ S₁ then y q else x q
  rw [Finset.sum_eq_single w₀]
  · rw [hM₂ y w₀, hM₁ w₀ x]
    have h1 : ∀ q ∉ S₁, w₀ q = x q := fun q hq => ite_eq_right hq
    have h2_iff : (∀ q ∉ S₂, y q = w₀ q) ↔ ∀ q ∉ S₁ ∪ S₂, y q = x q := by
      refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
      · have hq' := Finset.notMem_union.1 hq
        simpa [w₀, hq'.1] using h q hq'.2
      · by_cases hq1 : q ∈ S₁
        · simp [w₀, hq1]
        · simpa [w₀, hq1] using h q (Finset.notMem_union.2 ⟨hq1, hq⟩)
    rw [ite_eq_left h1, ite_mul, zero_mul, if_congr h2_iff ?_ rfl]
    refine congrArg₂ (· * ·)
      (hF₂ y y w₀ x (fun _ _ => rfl) fun q hq => by simp [w₀, Finset.disjoint_right.1 hdisj hq])
      (hF₁ w₀ y x x (fun q hq => by simp [w₀, hq]) fun _ _ => rfl)
  · intro w _ hne
    rw [hM₂ y w, hM₁ w x]
    split_ifs with h2 h1
    · exact absurd (funext fun q =>
        if hq1 : q ∈ S₁ then by simpa [w₀, hq1] using (h2 q (Finset.disjoint_left.1 hdisj hq1)).symm
        else by simpa [w₀, hq1] using h1 q hq1) hne
    all_goals simp
  · exact fun h => absurd (mem_univ _) h

private theorem nodup_of_disjointLayer {m : ℕ} {L : Circuit m} (hd : IsDisjointLayer L)
    (hpos : ∀ g ∈ L, 0 < g.arity) : L.Nodup :=
  hd.imp_of_mem fun {g₁ _} hg₁ _ h heq => by
    subst heq
    exact h ⟨0, hpos g₁ hg₁⟩ ⟨0, hpos g₁ hg₁⟩ rfl

private def bgkAgreeOutside (N : ℕ) (i₁ i₂ : Fin N) (z x : Fin (bgkQubits N) → Bool) : Prop :=
  ∀ (t : Fin 2) (w : Fin (2 * N - 1)), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
    x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w)

private def bgkInternalHWires (N : ℕ) (i₁ i₂ : Fin N) : List (Fin (bgkQubits N)) :=
  ((List.finRange (2 * N - 1)).filter fun w =>
      decide (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)).flatMap fun w =>
    [bgkTrackQubit N 0 w, bgkTrackQubit N 1 w]

private theorem mem_bgkInternalHWires_iff {N : ℕ} {i₁ i₂ : Fin N} {q : Fin (bgkQubits N)} :
    q ∈ bgkInternalHWires N i₁ i₂ ↔
      ∃ (t : Fin 2) (w : Fin (2 * N - 1)),
        q = bgkTrackQubit N t w ∧ 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val := by
  simp only [bgkInternalHWires, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, rfl | rfl⟩
    · exact ⟨0, w, rfl, hw⟩
    · exact ⟨1, w, rfl, hw⟩
  · rintro ⟨t, w, rfl, hw⟩
    exact ⟨w, hw, by fin_cases t <;> simp⟩

private theorem nodup_bgkInternalHWires (N : ℕ) (i₁ i₂ : Fin N) :
    (bgkInternalHWires N i₁ i₂).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun w _ => by simp, ?_⟩
  refine ((List.nodup_finRange (2 * N - 1)).filter _).imp fun {w₁ w₂} hne q hq1 hq2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1 hq2
  rcases hq1 with rfl | rfl <;> rcases hq2 with h | h <;> exact hne (bgkTrackQubit_eq_iff.1 h).2

private theorem prod_bgkInternalHWires_signVal (N : ℕ) (i₁ i₂ : Fin N)
    (z x : Fin (bgkQubits N) → Bool) :
    (∏ q ∈ (bgkInternalHWires N i₁ i₂).toFinset, (signVal (z q && x q) : ℂ)) =
      bgkTrackHSign N i₁ i₂ 0 z x * bgkTrackHSign N i₁ i₂ 1 z x := by
  let S : Finset (Fin (2 * N - 1)) :=
    Finset.univ.filter fun w => 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val
  have hset : (bgkInternalHWires N i₁ i₂).toFinset =
      S.image (bgkTrackQubit N 0) ∪ S.image (bgkTrackQubit N 1) := by
    ext q
    simp only [List.mem_toFinset, mem_bgkInternalHWires_iff, mem_union, mem_image, S, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ⟨t, w, rfl, hw⟩
      fin_cases t
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨0, w, rfl, hw⟩
      · exact ⟨1, w, rfl, hw⟩
  have hdisj : Disjoint (S.image (bgkTrackQubit N 0)) (S.image (bgkTrackQubit N 1)) :=
    Finset.disjoint_left.2 fun q h0 h1 => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 h0
      obtain ⟨_, _, heq⟩ := mem_image.1 h1
      exact absurd (bgkTrackQubit_eq_iff.1 heq).1 (by decide)
  rw [hset, Finset.prod_union hdisj,
    Finset.prod_image fun _ _ _ _ h => (bgkTrackQubit_eq_iff.1 h).2,
    Finset.prod_image fun _ _ _ _ h => (bgkTrackQubit_eq_iff.1 h).2]
  rfl

private theorem mem_bgkLayer4_valid_iff (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (r c : Fin 3)
    (g : PlacedGate (bgkQubits N)) :
    g ∈ bgkLayer4 N (bgkInputTag N i₁ i₂ r c) ↔
      g ∈ [⟨2, rowGate r, bgkEvenPairWires N i₁⟩, ⟨2, colGate c, bgkEvenPairWires N i₂⟩] ++
        (bgkInternalHWires N i₁ i₂).map fun q => ⟨1, Gate.hadamard, wire1 q⟩ := by
  simp only [bgkLayer4, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, mem_bgkInternalHWires_iff]
  have hodd (s : Fin N) (hlo : i₁ ≤ s) (hhi : s < i₂) (t : Fin 2) :
      ∃ q, (∃ (t' : Fin 2) (w : Fin (2 * N - 1)),
          q = bgkTrackQubit N t' w ∧ 2 * i₁.val < w.val ∧ w.val < 2 * i₂.val) ∧
        (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate (bgkQubits N)) =
          ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩ :=
    ⟨_, ⟨t, ⟨2 * s.val + 1, by omega⟩, rfl,
      show 2 * i₁.val < 2 * s.val + 1 by omega,
      show 2 * s.val + 1 < 2 * i₂.val by omega⟩, rfl⟩
  constructor
  · rintro ⟨s, hs⟩
    unfold bgkSiteLayer4 bgkInputTag at hs
    split_ifs at hs with hs1 hs2 hmid
    · subst hs1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_bgkOddHadamards_iff] at hs
      rcases hs with rfl | ⟨_, t, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (hodd s le_rfl hlt t)
    · subst hs2
      exact Or.inl (Or.inr (List.mem_singleton.1 hs))
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_bgkOddHadamards_iff] at hs
      rcases hs with (rfl | rfl) | ⟨_, t, rfl⟩
      · exact Or.inr ⟨_, ⟨0, bgkSitePos N s, rfl, by grind, by grind⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨1, bgkSitePos N s, rfl, by grind, by grind⟩, rfl⟩
      · exact Or.inr (hodd s hmid.1.le hmid.2 t)
    · simp at hs
  · rintro ((rfl | rfl) | ⟨_, ⟨t, w, rfl, hlo, hhi⟩, rfl⟩)
    · exact ⟨i₁, by simp [bgkSiteLayer4, bgkInputTag]⟩
    · exact ⟨i₂, by simp [bgkSiteLayer4, bgkInputTag, hlt.ne']⟩
    · let s : Fin N := ⟨w.val / 2, by omega⟩
      refine ⟨s, ?_⟩
      unfold bgkSiteLayer4 bgkInputTag
      by_cases hs1 : s = i₁
      · have hw : w = ⟨2 * s.val + 1, by omega⟩ := Fin.ext (by
          have hv := congrArg Fin.val hs1
          dsimp only [s] at hv ⊢
          omega)
        rw [ite_eq_left hs1, hw]
        exact List.mem_append_right _ (mem_bgkOddHadamards_iff.2 ⟨by omega, t, rfl⟩)
      · have hne1 : w.val / 2 ≠ i₁.val := fun h => hs1 (Fin.ext h)
        have hmid : i₁ < s ∧ s < i₂ :=
          ⟨Fin.lt_def.2 (show i₁.val < w.val / 2 by omega),
           Fin.lt_def.2 (show w.val / 2 < i₂.val by omega)⟩
        rw [ite_eq_right hs1, ite_eq_right hmid.2.ne, ite_eq_left hmid]
        by_cases hev : w.val % 2 = 0
        · rw [show w = bgkSitePos N s from Fin.ext (show w.val = 2 * (w.val / 2) by omega)]
          exact List.mem_append_left _ (by fin_cases t <;> simp)
        · rw [show w = ⟨2 * s.val + 1, by omega⟩ from
            Fin.ext (show w.val = 2 * (w.val / 2) + 1 by omega)]
          exact List.mem_append_right _ (mem_bgkOddHadamards_iff.2 ⟨by omega, t, rfl⟩)

private theorem bgkLayer4_valid_perm (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (r c : Fin 3) :
    (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Perm
      ([⟨2, rowGate r, bgkEvenPairWires N i₁⟩, ⟨2, colGate c, bgkEvenPairWires N i₂⟩] ++
        (bgkInternalHWires N i₁ i₂).map fun q => ⟨1, Gate.hadamard, wire1 q⟩) := by
  have hpos : ∀ g ∈ bgkLayer4 N (bgkInputTag N i₁ i₂ r c), 0 < g.arity := fun g hg => by
    have h := (mem_bgkLayer4_valid_iff N hlt r c g).1 hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
    rcases h with (rfl | rfl) | ⟨_, _, rfl⟩ <;> simp
  have hndL : (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)).Nodup :=
    nodup_of_disjointLayer (isDisjointLayer_layer4 N _) hpos
  have hndH : ((bgkInternalHWires N i₁ i₂).map fun q =>
      (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate (bgkQubits N))).Nodup :=
    (nodup_bgkInternalHWires N i₁ i₂).map fun q₁ q₂ h => by
      simpa using congrArg (fun g : PlacedGate (bgkQubits N) =>
        if h0 : 0 < g.arity then g.wires ⟨0, h0⟩ else q₁) h
  have hrc : (⟨2, rowGate r, bgkEvenPairWires N i₁⟩ : PlacedGate (bgkQubits N)) ≠
      ⟨2, colGate c, bgkEvenPairWires N i₂⟩ := fun h => by
    have h0 := congrArg (fun g : PlacedGate (bgkQubits N) =>
      if h0 : 0 < g.arity then g.wires ⟨0, h0⟩ else bgkTrackQubit N 0 (bgkSitePos N i₁)) h
    simp only [bgkEvenPairWires] at h0
    have hi := congrArg Fin.val (bgkTrackQubit_eq_iff.1 h0).2
    grind
  have hndR : (([⟨2, rowGate r, bgkEvenPairWires N i₁⟩, ⟨2, colGate c, bgkEvenPairWires N i₂⟩] ++
      (bgkInternalHWires N i₁ i₂).map fun q => ⟨1, Gate.hadamard, wire1 q⟩) :
        Circuit (bgkQubits N)).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_map,
      not_or, not_exists, not_and]
    refine ⟨⟨hrc, fun _ _ h => (by decide : (1 : ℕ) ≠ 2) (congrArg PlacedGate.arity h)⟩,
      ⟨fun _ _ h => (by decide : (1 : ℕ) ≠ 2) (congrArg PlacedGate.arity h), hndH⟩⟩
  exact (List.perm_ext_iff_of_nodup hndL hndR).2 (mem_bgkLayer4_valid_iff N hlt r c)

private theorem bgkValidSupp_iff (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (t : Fin 2) (w : Fin (2 * N - 1)) :
    bgkTrackQubit N t w ∈
      ({bgkTrackQubit N 0 (bgkSitePos N i₁), bgkTrackQubit N 1 (bgkSitePos N i₁)} ∪
        {bgkTrackQubit N 0 (bgkSitePos N i₂), bgkTrackQubit N 1 (bgkSitePos N i₂)} : Finset _) ∪
        (bgkInternalHWires N i₁ i₂).toFinset ↔
      2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val := by
  simp only [mem_union, mem_insert, mem_singleton, List.mem_toFinset, mem_bgkInternalHWires_iff,
    bgkTrackQubit_eq_iff]
  constructor
  · rintro (((⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ⟨_, _, ⟨_, rfl⟩, hlo, hhi⟩) <;>
      grind
  · intro ⟨hlo, hhi⟩
    by_cases he1 : w.val = 2 * i₁.val
    · have hw : w = bgkSitePos N i₁ := Fin.ext (by simp [he1])
      exact Or.inl (Or.inl (by fin_cases t <;> simp [hw]))
    · by_cases he2 : w.val = 2 * i₂.val
      · have hw : w = bgkSitePos N i₂ := Fin.ext (by simp [he2])
        exact Or.inl (Or.inr (by fin_cases t <;> simp [hw]))
      · exact Or.inr ⟨t, w, ⟨rfl, rfl⟩, by omega, by omega⟩

open scoped Classical in
private theorem bgkLayer4_valid_matrix (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) (z x : Fin (bgkQubits N) → Bool) :
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    (Circuit.matrix (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) : Matrix _ _ ℂ) z x =
      if bgkAgreeOutside N i₁ i₂ z x then
        (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalHWires N i₁ i₂).length) *
          ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
           (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
           (bgkTrackHSign N i₁ i₂ 0 z x * bgkTrackHSign N i₁ i₂ 1 z x))
      else 0 := by
  intro u₀ u₁ v₀ v₁
  rw [matrix_eq_of_perm_disjoint (bgkLayer4_valid_perm N hlt r c) (isDisjointLayer_layer4 N _)]
  let S₁ : Finset (Fin (bgkQubits N)) := {u₀, u₁}
  let S₂ : Finset (Fin (bgkQubits N)) := {v₀, v₁}
  let SH : Finset (Fin (bgkQubits N)) := (bgkInternalHWires N i₁ i₂).toFinset
  have hpair (s : Fin N) (U : Gate 2) (y' x' : Fin (bgkQubits N) → Bool) :
      (Circuit.matrix [⟨2, U, bgkEvenPairWires N s⟩] : Matrix _ _ ℂ) y' x' =
      if ∀ q ∉ ({bgkTrackQubit N 0 (bgkSitePos N s),
          bgkTrackQubit N 1 (bgkSitePos N s)} : Finset _), y' q = x' q then
        (U : Matrix _ _ ℂ)
          ![y' (bgkTrackQubit N 0 (bgkSitePos N s)), y' (bgkTrackQubit N 1 (bgkSitePos N s))]
          ![x' (bgkTrackQubit N 0 (bgkSitePos N s)), x' (bgkTrackQubit N 1 (bgkSitePos N s))]
      else 0 := by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, bgkEvenPairWires,
      placed_wire2_matrix_apply]
    exact if_congr ⟨fun h q hq => h q (by simp_all) (by simp_all),
      fun h q h0 h1 => h q (by simp [h0, h1])⟩ rfl rfl
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun q h1 h2 => by
    simp only [S₁, S₂, u₀, u₁, v₀, v₁, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
    · have hp := congrArg Fin.val (bgkTrackQubit_eq_iff.1 heq).2
      grind
  have hdisj12H : Disjoint (S₁ ∪ S₂) SH := Finset.disjoint_left.2 fun q h1 hH => by
    obtain ⟨t, w, rfl, hlo, hhi⟩ := mem_bgkInternalHWires_iff.1 (List.mem_toFinset.1 hH)
    simp only [S₁, S₂, u₀, u₁, v₀, v₁, mem_union, mem_insert, mem_singleton] at h1
    rcases h1 with (heq | heq) | (heq | heq) <;>
    · have hp := congrArg Fin.val (bgkTrackQubit_eq_iff.1 heq).2
      grind
  have hRC := matrix_mul_disjoint_support hdisj12 (hpair i₁ (rowGate r)) (hpair i₂ (colGate c))
    (fun _ _ _ _ hy hx => by rw [hy _ (by simp [S₁, u₀]), hy _ (by simp [S₁, u₁]),
      hx _ (by simp [S₁, u₀]), hx _ (by simp [S₁, u₁])])
    (fun _ _ _ _ hy hx => by rw [hy _ (by simp [S₂, v₀]), hy _ (by simp [S₂, v₁]),
      hx _ (by simp [S₂, v₀]), hx _ (by simp [S₂, v₁])])
  have hH (y' x' : Fin (bgkQubits N) → Bool) :=
    singleLayer_hadamard_list_matrix (bgkInternalHWires N i₁ i₂)
      (nodup_bgkInternalHWires N i₁ i₂) y' x'
  have hall := matrix_mul_disjoint_support hdisj12H hRC hH
    (fun _ _ _ _ hy hx => by rw [hy _ (by simp [S₂, v₀]), hy _ (by simp [S₂, v₁]),
      hx _ (by simp [S₂, v₀]), hx _ (by simp [S₂, v₁]), hy _ (by simp [S₁, u₀]),
      hy _ (by simp [S₁, u₁]), hx _ (by simp [S₁, u₀]), hx _ (by simp [S₁, u₁])])
    (fun _ _ _ _ hy hx => congrArg _ (Finset.prod_congr rfl fun q hq => by rw [hy q hq, hx q hq]))
    z x
  have hcond : (∀ q ∉ (S₁ ∪ S₂) ∪ SH, z q = x q) ↔ bgkAgreeOutside N i₁ i₂ z x :=
    ⟨fun h t w hw => (h (bgkTrackQubit N t w) (by rwa [bgkValidSupp_iff N hlt])).symm,
      fun h q hq => by
        obtain ⟨t, w, rfl⟩ := bgkTrackQubit_surj N (by omega) q
        exact (h t w (by rwa [← bgkValidSupp_iff N hlt])).symm⟩
  have heqC : (([⟨2, rowGate r, bgkEvenPairWires N i₁⟩, ⟨2, colGate c, bgkEvenPairWires N i₂⟩] ++
        (bgkInternalHWires N i₁ i₂).map fun q => ⟨1, Gate.hadamard, wire1 q⟩) :
          Circuit (bgkQubits N)) =
      ([⟨2, rowGate r, bgkEvenPairWires N i₁⟩] ++ [⟨2, colGate c, bgkEvenPairWires N i₂⟩]) ++
        (bgkInternalHWires N i₁ i₂).map fun q => ⟨1, Gate.hadamard, wire1 q⟩ := rfl
  rw [heqC, Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul,
    hall, prod_bgkInternalHWires_signVal]
  refine if_congr hcond ?_ rfl
  ring

/-! ### 3. Pauli-frame basis-flip involution and parity cancellations -/

private def trackFlipBit (u v : ℕ) (sx sz : Bool) (w : ℕ) : Bool :=
  if u ≤ w ∧ w ≤ v then (if w % 2 = 0 then sx else sz) else false

@[local simp]
private theorem trackFlipBit_even (a b k : ℕ) (sx sz : Bool) :
    trackFlipBit (2 * a) (2 * b) sx sz (2 * k) = if a ≤ k ∧ k ≤ b then sx else false := by
  unfold trackFlipBit
  have hiff : (2 * a ≤ 2 * k ∧ 2 * k ≤ 2 * b) ↔ (a ≤ k ∧ k ≤ b) := by omega
  by_cases h : a ≤ k ∧ k ≤ b
  · rw [ite_eq_left (hiff.2 h), ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

@[local simp]
private theorem trackFlipBit_odd (a b k : ℕ) (sx sz : Bool) :
    trackFlipBit (2 * a) (2 * b) sx sz (2 * k + 1) = if a ≤ k ∧ k < b then sz else false := by
  unfold trackFlipBit
  have hiff : (2 * a ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ 2 * b) ↔ (a ≤ k ∧ k < b) := by omega
  by_cases h : a ≤ k ∧ k < b
  · rw [ite_eq_left (hiff.2 h), ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

private theorem parityOn_filter_disj_or {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (f : α → Bool)
    (hd : ∀ x, P x → ¬ Q x) :
    Cslib.parityOn (Finset.univ.filter fun x => P x ∨ Q x) f =
      (Cslib.parityOn (Finset.univ.filter P) f ^^ Cslib.parityOn (Finset.univ.filter Q) f) := by
  classical
  have hu : (Finset.univ.filter fun x => P x ∨ Q x) =
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    ext x
    simp
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) :=
    Finset.disjoint_left.2 fun x hp hq => hd x (mem_filter.1 hp).2 (mem_filter.1 hq).2
  rw [hu, Cslib.parityOn_union hdisj]

private theorem parityOn_filter_dite {α : Type*} [Fintype α] (P : Prop) [Decidable P]
    (Q : α → Prop) [DecidablePred Q] (f : α → Bool) (a : P → α)
    (hiff : ∀ x, Q x ↔ ∃ h : P, x = a h) :
    Cslib.parityOn (Finset.univ.filter Q) f = if h : P then f (a h) else false := by
  by_cases h : P
  · have hs : Finset.univ.filter Q = {a h} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hiff]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩
    rw [hs, dite_eq_left h, Cslib.parityOn_singleton]
  · have hs : Finset.univ.filter Q = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun x hx =>
        let ⟨hp, _⟩ := (hiff x).1 (mem_filter.1 hx).2
        h hp
    rw [hs, dite_eq_right h, Cslib.parityOn_empty]

private theorem parityOn_telescope_even (g : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    Cslib.parityOn (Finset.Ico a b) (fun j => g (2 * j) ^^ g (2 * j + 2)) =
      (g (2 * a) ^^ g (2 * b)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Cslib.parityOn_eq_sum] at ih ⊢
      rw [Finset.sum_Ico_succ_top (by omega), ih (by omega),
        show 2 * k + 2 = 2 * (k + 1) by omega, Bool.add_eq_xor]
      cases g (2 * a) <;> cases g (2 * k) <;> cases g (2 * (k + 1)) <;> rfl

private def trackEdgeFlipMask (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2) (sx sz : Bool)
    (z x : Fin (bgkQubits N) → Bool) (j : Fin (N - 1)) : Bool :=
  if j.val + 1 = i₁.val then
    sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)
  else if j.val = i₂.val then
    sx && z (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)
  else if i₁.val ≤ j.val ∧ j.val < i₂.val then
    sz && (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) ^^
      x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩))
  else false

private theorem track_edge_block_flip (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool)
    (hext : ∀ w : Fin (2 * N - 1), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w))
    (j : Fin (N - 1)) :
    let flip (w : Fin (2 * N - 1)) : Bool :=
      x (bgkTrackQubit N t w) ^^ trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val
    (signVal (flip ⟨2 * j.val, by omega⟩ && flip ⟨2 * j.val + 1, by omega⟩) : ℂ) *
      (signVal (flip ⟨2 * j.val + 1, by omega⟩ && flip ⟨2 * j.val + 2, by omega⟩) : ℂ) =
    (signVal (trackEdgeFlipMask N i₁ i₂ t sx sz z x j) : ℂ) *
      ((signVal (x (bgkTrackQubit N t ⟨2 * j.val, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩)) : ℂ) *
        (signVal (x (bgkTrackQubit N t ⟨2 * j.val + 1, by omega⟩) &&
          x (bgkTrackQubit N t ⟨2 * j.val + 2, by omega⟩)) : ℂ)) := by
  intro flip
  have hfl2 : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz (2 * j.val + 2) =
      if i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val then sx else false := by
    simpa [Nat.mul_add] using trackFlipBit_even i₁.val i₂.val (j.val + 1) sx sz
  have hedge := (by decide : ∀ x0 x1 x2 sx0 sz1 sx2 : Bool,
    (sz1 && (sx0 ^^ sx2)) = false →
    (((x0 ^^ sx0) && (x1 ^^ sz1)) ^^ ((x1 ^^ sz1) && (x2 ^^ sx2))) =
      ((((sx0 ^^ sx2) && x1) ^^ (sz1 && (x0 ^^ x2))) ^^ ((x0 && x1) ^^ (x1 && x2))))
  simp only [flip, trackEdgeFlipMask, trackFlipBit_even, trackFlipBit_odd, hfl2]
  rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor]
  congr 2
  rw [hedge _ _ _ _ _ _ (by
    by_cases h1 : i₁.val ≤ j.val ∧ j.val < i₂.val
    · have ha : i₁.val ≤ j.val ∧ j.val ≤ i₂.val := by omega
      have hb : i₁.val ≤ j.val + 1 ∧ j.val + 1 ≤ i₂.val := by omega
      simp [h1, ha, hb]
    · simp [h1])]
  congr 1
  by_cases hA : j.val + 1 = i₁.val
  · rw [hext ⟨2 * j.val + 1, by omega⟩ (by
      dsimp only
      omega)]
    split_ifs <;> first | omega | simp
  · by_cases hB : j.val = i₂.val
    · rw [hext ⟨2 * j.val + 1, by omega⟩ (by
        dsimp only
        omega)]
      split_ifs <;> first | omega | simp
    · by_cases hM : i₁.val ≤ j.val ∧ j.val < i₂.val <;>
        (split_ifs <;> first | omega | simp)

private theorem parityOn_trackEdgeFlipMask_mid (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ.filter fun j : Fin (N - 1) => i₁.val ≤ j.val ∧ j.val < i₂.val)
      (trackEdgeFlipMask N i₁ i₂ t sx sz z x) =
    (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
      x (bgkTrackQubit N t (bgkSitePos N i₂)))) := by
  let g (w : ℕ) : Bool :=
    if hw : w < 2 * N - 1 then x (bgkTrackQubit N t ⟨w, hw⟩) else false
  have htel := parityOn_telescope_even g (show i₁.val ≤ i₂.val by omega)
  rw [Cslib.parityOn_eq_sum] at htel ⊢
  have hsum : (∑ j ∈ Finset.univ.filter fun j : Fin (N - 1) => i₁.val ≤ j.val ∧ j.val < i₂.val,
        trackEdgeFlipMask N i₁ i₂ t sx sz z x j) =
      sz * ∑ j ∈ Finset.Ico i₁.val i₂.val, (g (2 * j) ^^ g (2 * j + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun j => j.val)
      (fun j hj => mem_Ico.2 (mem_filter.1 hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, by
          have := mem_Ico.1 hj
          omega⟩,
        mem_filter.2 ⟨mem_univ _, mem_Ico.1 hj⟩, rfl⟩)
      (fun j hj => ?_)
    have h1 := (mem_filter.1 hj).2
    simp only [trackEdgeFlipMask, show j.val + 1 ≠ i₁.val by omega,
      show j.val ≠ i₂.val by omega, h1, ↓reduceIte, g, show 2 * j.val < 2 * N - 1 by omega,
      show 2 * j.val + 2 < 2 * N - 1 by omega, ↓reduceDIte]
    rfl
  rw [hsum, htel]
  change (sz && _) = _
  simp [g, show 2 * i₁.val < 2 * N - 1 by omega, show 2 * i₂.val < 2 * N - 1 by omega,
    bgkSitePos]

private theorem parityOn_trackEdgeFlipMask (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ : Finset (Fin (N - 1))) (trackEdgeFlipMask N i₁ i₂ t sx sz z x) =
    ((if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩)
      else false) ^^
     (if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
      else false) ^^
     (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
       x (bgkTrackQubit N t (bgkSitePos N i₂))))) := by
  let edgeF := trackEdgeFlipMask N i₁ i₂ t sx sz z x
  let P_act (j : Fin (N - 1)) : Prop :=
    j.val + 1 = i₁.val ∨ j.val = i₂.val ∨ (i₁.val ≤ j.val ∧ j.val < i₂.val)
  have hall : Cslib.parityOn (Finset.univ : Finset (Fin (N - 1))) edgeF =
      Cslib.parityOn (Finset.univ.filter P_act) edgeF := by
    rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, Finset.sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hp : P_act j
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]
      simp only [P_act, not_or] at hp
      simp only [edgeF, trackEdgeFlipMask, hp.1, hp.2.1, hp.2.2, ↓reduceIte]
      rfl
  rw [hall, parityOn_filter_disj_or _ _ edgeF (fun j h1 h2 => by omega),
    parityOn_filter_disj_or _ _ edgeF (fun j h1 h2 => by omega)]
  have hA : Cslib.parityOn (Finset.univ.filter fun j : Fin (N - 1) => j.val + 1 = i₁.val) edgeF =
      if h : 0 < i₁.val then sx && z (bgkTrackQubit N t ⟨2 * i₁.val - 1, by omega⟩) else false := by
    rw [parityOn_filter_dite (0 < i₁.val) _ edgeF (fun _ => ⟨i₁.val - 1, by omega⟩) fun j =>
      ⟨fun hj => ⟨by omega, by
          apply Fin.ext
          dsimp only
          omega⟩, fun ⟨_, hj⟩ => by
        have := congrArg Fin.val hj
        dsimp only at this
        omega⟩]
    split_ifs with h0
    · have hidx : (⟨2 * (i₁.val - 1) + 1, by omega⟩ : Fin (2 * N - 1)) =
          ⟨2 * i₁.val - 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      simp only [edgeF, trackEdgeFlipMask, show (i₁.val - 1) + 1 = i₁.val by omega,
        ↓reduceIte, hidx]
    · rfl
  have hB : Cslib.parityOn (Finset.univ.filter fun j : Fin (N - 1) => j.val = i₂.val) edgeF =
      if h : i₂.val + 1 < N then sx && z (bgkTrackQubit N t ⟨2 * i₂.val + 1, by omega⟩)
      else false := by
    rw [parityOn_filter_dite (i₂.val + 1 < N) _ edgeF (fun _ => ⟨i₂.val, by omega⟩) fun j =>
      ⟨fun hj => ⟨by omega, Fin.ext hj⟩, fun ⟨_, hj⟩ => congrArg Fin.val hj⟩]
    split_ifs with hltN
    · simp only [edgeF, trackEdgeFlipMask, show i₂.val + 1 ≠ i₁.val by omega, ↓reduceIte]
    · rfl
  rw [hA, hB, parityOn_trackEdgeFlipMask_mid N hlt t sx sz z x, Bool.xor_assoc]

private theorem parityOn_and_const {α : Type*} (s : Finset α) (c : Bool) (f : α → Bool) :
    Cslib.parityOn s (fun x => c && f x) = (c && Cslib.parityOn s f) := by
  simp only [Cslib.parityOn_eq_sum]
  change ∑ x ∈ s, c * f x = c * ∑ x ∈ s, f x
  rw [Finset.mul_sum]

private theorem parityOn_internal_hadamard_flip (N : ℕ) (i₁ i₂ : Fin N) (t : Fin 2)
    (sx sz : Bool) (z : Fin (bgkQubits N) → Bool) :
    Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val)
      (fun w => z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) =
    ((sx && Cslib.parityOn (Finset.univ.filter fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0)
      (fun w => z (bgkTrackQubit N t w))) ^^
     (sz && bgkFrameZ N i₁ i₂ t z)) := by
  have heq : (Finset.univ.filter fun w : Fin (2 * N - 1) =>
      2 * i₁.val < w.val ∧ w.val < 2 * i₂.val) =
      Finset.univ.filter fun w : Fin (2 * N - 1) =>
        (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 0) ∨
        (2 * i₁.val < w.val ∧ w.val < 2 * i₂.val ∧ w.val % 2 = 1) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [heq, parityOn_filter_disj_or _ _ _ (fun w h1 h2 => by omega), ← parityOn_and_const,
    bgkFrameZ, ← parityOn_and_const]
  refine congrArg₂ (· ^^ ·) (Cslib.parityOn_congr fun w hw => by
      simp only [(mem_filter.1 hw).2.2.2, ↓reduceIte, Bool.and_comm])
    (Cslib.parityOn_congr fun w hw => by
      have hodd : w.val % 2 ≠ 0 := by
        have := (mem_filter.1 hw).2.2.2
        omega
      simp only [hodd, ↓reduceIte, Bool.and_comm])

private theorem dite_and_left (P : Prop) [Decidable P] (s : Bool) (f : P → Bool) :
    (if h : P then s && f h else false) = (s && if h : P then f h else false) := by
  split_ifs <;> simp

private theorem track_edge_h_flip (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂) (t : Fin 2)
    (sx sz : Bool) (z x y : Fin (bgkQubits N) → Bool)
    (hext : ∀ w : Fin (2 * N - 1), ¬ (2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val) →
      x (bgkTrackQubit N t w) = z (bgkTrackQubit N t w))
    (hflip : ∀ w : Fin (2 * N - 1),
      y (bgkTrackQubit N t w) =
        (x (bgkTrackQubit N t w) ^^ trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val)) :
    bgkTrackEdgeSign N t y * bgkTrackHSign N i₁ i₂ t z y =
    (signVal ((sx && bgkFrameX N i₁ i₂ t z) ^^ (sz && bgkFrameZ N i₁ i₂ t z) ^^
        (sz && (x (bgkTrackQubit N t (bgkSitePos N i₁)) ^^
          x (bgkTrackQubit N t (bgkSitePos N i₂))))) : ℂ) *
      (bgkTrackEdgeSign N t x * bgkTrackHSign N i₁ i₂ t z x) := by
  unfold bgkTrackEdgeSign bgkTrackHSign
  simp_rw [hflip]
  have hh_diff : ∀ w ∈ Finset.univ.filter (fun w : Fin (2 * N - 1) =>
        2 * i₁.val < w.val ∧ w.val < 2 * i₂.val),
      (signVal (z (bgkTrackQubit N t w) &&
        (x (bgkTrackQubit N t w) ^^ trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val)) : ℂ) =
      (signVal (z (bgkTrackQubit N t w) && (if w.val % 2 = 0 then sx else sz)) : ℂ) *
        (signVal (z (bgkTrackQubit N t w) && x (bgkTrackQubit N t w)) : ℂ) := fun w hw => by
    have hbounds := (mem_filter.1 hw).2
    have hfl : trackFlipBit (2 * i₁.val) (2 * i₂.val) sx sz w.val =
        if w.val % 2 = 0 then sx else sz := by
      unfold trackFlipBit
      simp [show 2 * i₁.val ≤ w.val ∧ w.val ≤ 2 * i₂.val by omega]
    rw [hfl, ← ofReal_signVal_xor]
    congr 2
    cases z (bgkTrackQubit N t w) <;> cases x (bgkTrackQubit N t w) <;>
      cases (if w.val % 2 = 0 then sx else sz) <;> rfl
  rw [Finset.prod_congr rfl fun j _ => track_edge_block_flip N hlt t sx sz z x hext j,
    Finset.prod_congr rfl hh_diff]
  conv_lhs =>
    arg 1
    rw [Finset.prod_mul_distrib]
  conv_lhs =>
    arg 2
    rw [Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  congr 1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← signVal_parityOn, ← signVal_parityOn,
    ← ofReal_signVal_xor]
  congr 2
  rw [parityOn_trackEdgeFlipMask N hlt t sx sz z x,
    parityOn_internal_hadamard_flip N i₁ i₂ t sx sz z,
    bgkFrameX_eq_xor_boundary_even N hlt t z, dite_and_left, dite_and_left]
  exact (by decide : ∀ sx sz bL bR bE bZ bX : Bool,
    (sx && bL ^^ sx && bR ^^ sz && bX ^^ (sx && bE ^^ sz && bZ)) =
      (sx && (bL ^^ bR ^^ bE) ^^ sz && bZ ^^ sz && bX)) _ _ _ _ _ _ _

/-! ### 4. Involution cancellation and zero amplitude on rejected outcomes -/

private def bgkFlipMask (N : ℕ) (i₁ i₂ : Fin N) (m : BGKPauliFrame) (q : Fin (bgkQubits N)) :
    Bool :=
  if q.val < 2 * N - 1 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₀ m.z₀ q.val
  else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₁ m.z₁ (q.val - (2 * N - 1))

private theorem bgkFlipMask_track (N : ℕ) (i₁ i₂ : Fin N) (m : BGKPauliFrame)
    (t : Fin 2) (w : Fin (2 * N - 1)) :
    bgkFlipMask N i₁ i₂ m (bgkTrackQubit N t w) =
      if t = 0 then trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₀ m.z₀ w.val
      else trackFlipBit (2 * i₁.val) (2 * i₂.val) m.x₁ m.z₁ w.val := by
  fin_cases t
  · simp [bgkFlipMask, w.isLt]
  · have hnot : ¬ ((2 * N - 1) + w.val < 2 * N - 1) := by omega
    simp [bgkFlipMask, hnot]

private theorem bgk_frame_sign_neg (N : ℕ) (i₁ i₂ : Fin N) (r c : Fin 3)
    {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false) :
    let m := bgkSymp r c
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    (signVal ((m.x₀ && bgkFrameX N i₁ i₂ 0 z) ^^ (m.z₀ && bgkFrameZ N i₁ i₂ 0 z)) : ℂ) *
      (signVal ((m.x₁ && bgkFrameX N i₁ i₂ 1 z) ^^ (m.z₁ && bgkFrameZ N i₁ i₂ 1 z)) : ℂ) *
      (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
      (signVal (Cslib.PCP.TwoProverGame.entry₃
        (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ) = -1 := by
  have hne_s := of_decide_eq_false hrej
  dsimp only [bgkAliceBits, bgkBobBits, bgkSympInner, bgkPauliFrame] at hne_s
  dsimp only
  rw [← ofReal_signVal_xor, ← ofReal_signVal_xor, ← ofReal_signVal_xor,
    (by decide : ∀ ea eb s : Bool, (ea ^^ eb) ≠ s → (s ^^ ea ^^ eb) = true) _ _ _ hne_s]
  simp

private theorem bgk_term_involution_neg (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false)
    (x : Fin (bgkQubits N) → Bool) (hv : bgkAgreeOutside N i₁ i₂ z x) :
    let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
    let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
    let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
    let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
    let y : Fin (bgkQubits N) → Bool := fun q => x q ^^ bgkFlipMask N i₁ i₂ (bgkSymp r c) q
    (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![y u₀, y u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![y v₀, y v₁] *
      (bgkTrackHSign N i₁ i₂ 0 z y * bgkTrackHSign N i₁ i₂ 1 z y) *
      (bgkTrackEdgeSign N 0 y * bgkTrackEdgeSign N 1 y) =
    -((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
      (bgkTrackHSign N i₁ i₂ 0 z x * bgkTrackHSign N i₁ i₂ 1 z x) *
      (bgkTrackEdgeSign N 0 x * bgkTrackEdgeSign N 1 x)) := by
  intro u₀ u₁ v₀ v₁ y
  set m := bgkSymp r c
  have htr0 := track_edge_h_flip N hlt 0 m.x₀ m.z₀ z x y (hv 0)
    fun w => by simp [y, m, bgkFlipMask_track]
  have htr1 := track_edge_h_flip N hlt 1 m.x₁ m.z₁ z x y (hv 1)
    fun w => by simp [y, m, bgkFlipMask_track]
  have hle : i₁.val ≤ i₂.val := by omega
  have hy_u0 : y u₀ = (x u₀ ^^ m.x₀) := by simp [u₀, y, m, bgkFlipMask_track, hle]
  have hy_u1 : y u₁ = (x u₁ ^^ m.x₁) := by simp [u₁, y, m, bgkFlipMask_track, hle]
  have hy_v0 : y v₀ = (x v₀ ^^ m.x₀) := by simp [v₀, y, m, bgkFlipMask_track, hle]
  have hy_v1 : y v₁ = (x v₁ ^^ m.x₁) := by simp [v₁, y, m, bgkFlipMask_track, hle]
  have hsplit (a b c d : Bool) :
      (signVal (a ^^ (b && (c ^^ d))) : ℂ) =
      (signVal a : ℂ) * (signVal (b && c) : ℂ) * (signVal (b && d) : ℂ) := by
    rw [← ofReal_signVal_xor, ← ofReal_signVal_xor,
      show (a ^^ (b && (c ^^ d))) = (a ^^ (b && c) ^^ (b && d)) by
        cases a <;> cases b <;> cases c <;> cases d <;> rfl]
  rw [hsplit _ m.z₀ _ _] at htr0
  rw [hsplit _ m.z₁ _ _] at htr1
  have hA := rowGate_involution r c (z u₀) (z u₁) (x u₀) (x u₁)
  have hB := colGate_involution r c (z v₀) (z v₁) (x v₀) (x v₁)
  simp only [ofReal_signVal_xor] at hA hB
  set yPh : ℂ := if m.x₀ && m.z₀ && m.x₁ && m.z₁ then (-1 : ℂ) else 1
  have hySq : yPh * yPh = 1 := by
    dsimp only [yPh]
    split_ifs <;> norm_num
  have hsign_neg := bgk_frame_sign_neg N i₁ i₂ r c hrej
  set f0 : ℂ :=
    (signVal ((m.x₀ && bgkFrameX N i₁ i₂ 0 z) ^^ (m.z₀ && bgkFrameZ N i₁ i₂ 0 z)) : ℂ)
  set f1 : ℂ :=
    (signVal ((m.x₁ && bgkFrameX N i₁ i₂ 1 z) ^^ (m.z₁ && bgkFrameZ N i₁ i₂ 1 z)) : ℂ)
  rw [hy_u0, hy_u1, hy_v0, hy_v1]
  have hprod : (bgkTrackHSign N i₁ i₂ 0 z y * bgkTrackHSign N i₁ i₂ 1 z y) *
        (bgkTrackEdgeSign N 0 y * bgkTrackEdgeSign N 1 y) =
      (bgkTrackEdgeSign N 0 y * bgkTrackHSign N i₁ i₂ 0 z y) *
        (bgkTrackEdgeSign N 1 y * bgkTrackHSign N i₁ i₂ 1 z y) := by ring
  rw [mul_assoc, hprod, htr0, htr1]
  linear_combination
    (f0 * f1 * (bgkTrackEdgeSign N 0 x * bgkTrackHSign N i₁ i₂ 0 z x) *
        (bgkTrackEdgeSign N 1 x * bgkTrackHSign N i₁ i₂ 1 z x) *
        ((signVal (m.z₀ && x v₀) : ℂ) * (signVal (m.z₁ && x v₁) : ℂ) *
          (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀ ^^ m.x₀, x v₁ ^^ m.x₁])) * hA +
    (f0 * f1 * yPh * (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
        (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
        (bgkTrackEdgeSign N 0 x * bgkTrackHSign N i₁ i₂ 0 z x) *
        (bgkTrackEdgeSign N 1 x * bgkTrackHSign N i₁ i₂ 1 z x)) * hB +
    ((rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
        (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
        (bgkTrackHSign N i₁ i₂ 0 z x * bgkTrackHSign N i₁ i₂ 1 z x) *
        (bgkTrackEdgeSign N 0 x * bgkTrackEdgeSign N 1 x)) *
      (f0 * f1 * (signVal (Cslib.PCP.TwoProverGame.entry₃ (z u₀, z u₁, z u₀ ^^ z u₁) c) : ℂ) *
        (signVal (Cslib.PCP.TwoProverGame.entry₃
          (z v₀, z v₁, (z v₀ ^^ z v₁) ^^ decide (c = 2)) r) : ℂ) * hySq + hsign_neg)

/-- Every rejected outcome `z` (`bgkAccepts N i₁ i₂ r c z = false`) has exact amplitude `0`
under `bgkLayer1 ++ bgkLayer2 ++ bgkLayer3 ++ bgkLayer4`. -/
theorem bgkCircuit4_run_eq_zero_of_not_accepts (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) {z : Fin (bgkQubits N) → Bool} (hrej : bgkAccepts N i₁ i₂ r c z = false) :
    (Circuit.run (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N ++
        bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).ofLp z = 0 := by
  classical
  rw [Circuit.run, Circuit.eval_append, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let u₀ := bgkTrackQubit N 0 (bgkSitePos N i₁)
  let u₁ := bgkTrackQubit N 1 (bgkSitePos N i₁)
  let v₀ := bgkTrackQubit N 0 (bgkSitePos N i₂)
  let v₁ := bgkTrackQubit N 1 (bgkSitePos N i₂)
  let term (x : Fin (bgkQubits N) → Bool) : ℂ :=
    if bgkAgreeOutside N i₁ i₂ z x then
      (rowGate r : Matrix _ _ ℂ) ![z u₀, z u₁] ![x u₀, x u₁] *
      (colGate c : Matrix _ _ ℂ) ![z v₀, z v₁] ![x v₀, x v₁] *
      (bgkTrackHSign N i₁ i₂ 0 z x * bgkTrackHSign N i₁ i₂ 1 z x) *
      (bgkTrackEdgeSign N 0 x * bgkTrackEdgeSign N 1 x)
    else 0
  have hsum_eq : (∑ x : Fin (bgkQubits N) → Bool,
        (Circuit.matrix (bgkLayer4 N (bgkInputTag N i₁ i₂ r c)) : Matrix _ _ ℂ) z x *
          (Circuit.eval (bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N)
            (ket (fun _ => false))).ofLp x) =
      (((1 / √2 : ℝ) : ℂ) ^ (bgkInternalHWires N i₁ i₂).length) *
        (((1 / √2 : ℝ) : ℂ) ^ (bgkQubits N)) * ∑ x, term x := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [bgkLayer4_valid_matrix N hlt r c z x, eval_layers123]
    dsimp only [term]
    split_ifs <;> ring
  let φ : Equiv.Perm (Fin (bgkQubits N) → Bool) :=
    { toFun := fun x q => x q ^^ bgkFlipMask N i₁ i₂ (bgkSymp r c) q
      invFun := fun x q => x q ^^ bgkFlipMask N i₁ i₂ (bgkSymp r c) q
      left_inv := fun x => funext fun q => by simp
      right_inv := fun x => funext fun q => by simp }
  have hvalid_iff (x : Fin (bgkQubits N) → Bool) :
      bgkAgreeOutside N i₁ i₂ z (φ x) ↔ bgkAgreeOutside N i₁ i₂ z x :=
    forall₂_congr fun t w => forall_congr' fun hw => by
      have hm0 : bgkFlipMask N i₁ i₂ (bgkSymp r c) (bgkTrackQubit N t w) = false := by
        rw [bgkFlipMask_track]
        split_ifs <;> exact ite_eq_right hw
      simp [φ, hm0]
  have hterm_neg (x : Fin (bgkQubits N) → Bool) : term (φ x) = -(term x) := by
    by_cases hv : bgkAgreeOutside N i₁ i₂ z x
    · rw [show term (φ x) = _ from ite_eq_left ((hvalid_iff x).2 hv),
        show term x = _ from ite_eq_left hv]
      exact bgk_term_involution_neg N hlt r c hrej x hv
    · rw [show term (φ x) = 0 from ite_eq_right (fun h => hv ((hvalid_iff x).1 h)),
        show term x = 0 from ite_eq_right hv, neg_zero]
  have heq : ∑ x : Fin (bgkQubits N) → Bool, term x =
      -(∑ x : Fin (bgkQubits N) → Bool, term x) := by
    calc ∑ x, term x = ∑ x, term (φ x) := (Equiv.sum_comp φ term).symm
      _ = ∑ x, -(term x) := sum_congr rfl fun x _ => hterm_neg x
      _ = -(∑ x, term x) := Finset.sum_neg_distrib term
  have hsum_zero : ∑ x : Fin (bgkQubits N) → Bool, term x = 0 :=
    (mul_eq_zero.1 (show (2 : ℂ) * ∑ x, term x = 0 by linear_combination heq)).resolve_left
      (by norm_num)
  rw [hsum_eq, hsum_zero, mul_zero]

end Cslib.Quantum.Internal
