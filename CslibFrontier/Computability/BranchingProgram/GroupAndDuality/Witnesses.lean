/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Basic
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.CAGroups
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Group

/-!
# Tight `AND₄` witnesses, commutator-fiber obstructions, and `(2, 3, 3)` `AND₃` witnesses

This module collects the concrete tightness witnesses for Theorems W4a and W4b together with
Proposition W4c:

1. **Exact length-12 `AND₄` witnesses in `S₅` and `A₆`:** `s5And4Witness`,
   `exact_min_length_and4_s5`, and `exact_min_length_and4_a6` (reusing
   `Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg`).
2. **Exact length-14 read-2 `AND₄` witness in `A₅`:** `a5`, `c5`, `a5And4Witness`, and
   `exact_min_length_and4_read2_a5` matching Theorem W4b(3).
3. **Proposition W4c:**
   * `commFiber`, `commFiber_eq_leftCoset`, `commFiber_mul_disjoint`,
     `not_singleOutput_len6_and_or2`: every non-empty commutator fiber `S₁(a, v)` (`v ≠ 1`) is a
     non-identity left coset of `C_G(a)` and hence sum-free (`S₁ * S₁ ∩ S₁ = ∅`), blocking any
     single-output length-6 `(2, 2, 2)` commutator template for `x₀ && (y₁ || y₂)`.
   * `a5WeakAndOr2Len6`, `a5WeakAndOr2Len6_spec`: weak-decision positive control in `A₅`.
   * `s3And3Witness233`, `a5And3Witness233`: non-commutator `(2, 3, 3)` length-8 `AND₃` witnesses
     in `S₃` and `A₅`.
   * `not_computes_andFn_of_sign_neg_one`: odd-output impossibility for `ANDₙ` (`n ≥ 2`) in `S_w`.

## Main definitions

* `Cslib.BranchingPrograms.GroupAndDuality.s5And4Witness`: length-12 `AND₄` witness in `S₅`.
* `Cslib.BranchingPrograms.GroupAndDuality.a5And4Witness`: length-14 read-2 `AND₄` witness in `A₅`.
* `Cslib.BranchingPrograms.GroupAndDuality.commFiber`: commutator fiber `{g | ⁅a, g⁆ = v}`.
* `Cslib.BranchingPrograms.GroupAndDuality.len6CommTemplate`: length-6 `(2, 2, 2)` commutator
  template.
* `Cslib.BranchingPrograms.GroupAndDuality.a5WeakAndOr2Len6`: weak-decision positive control in
  `A₅`.
* `Cslib.BranchingPrograms.GroupAndDuality.s3And3Witness233`,
  `Cslib.BranchingPrograms.GroupAndDuality.a5And3Witness233`: length-8 `(2, 3, 3)` `AND₃`
  witnesses in `S₃` and `A₅`.

## Main results

* `Cslib.BranchingPrograms.GroupAndDuality.exact_min_length_and4_s5`,
  `Cslib.BranchingPrograms.GroupAndDuality.exact_min_length_and4_a6`:
  `L_{S₅}^{weak}(AND₄) = L_{A₆}^{weak}(AND₄) = 12`.
* `Cslib.BranchingPrograms.GroupAndDuality.exact_min_length_and4_read2_a5`: exact tightness `14`
  in `A₅` when some variable has read count `2`.
* `Cslib.BranchingPrograms.GroupAndDuality.commFiber_mul_disjoint`: universal sum-free
  commutator-fiber obstruction.
* `Cslib.BranchingPrograms.GroupAndDuality.not_singleOutput_len6_and_or2`: impossibility of a
  single-output length-6 `(2, 2, 2)` commutator gadget for `x₀ && (y₁ || y₂)`.
* `Cslib.BranchingPrograms.GroupAndDuality.not_computes_andFn_of_sign_neg_one`: odd-output
  impossibility for `ANDₙ` (`n ≥ 2`) in `S_w`.
-/

@[expose] public section

namespace Cslib.BranchingPrograms.GroupAndDuality

open Equiv Equiv.Perm Cslib.BranchingPrograms
open scoped commutatorElement

private theorem mem_alt_four {w : ℕ} {a b c d e f g h : Fin w}
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) (h4 : g ≠ h) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f * Equiv.swap g h ∈
      alternatingGroup (Fin w) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2,
    Equiv.Perm.sign_swap h3, Equiv.Perm.sign_swap h4]
  rfl

private theorem fin3_eq_vec {α : Type*} (x : Fin 3 → α) : x = ![x 0, x 1, x 2] :=
  funext fun i => by fin_cases i <;> rfl

/-! ### Concrete length-12 witnesses for `AND₄` in `S₅` and `A₆` -/

/-- Exact 3-cycle output `(0 4 2) = ![4, 1, 0, 3, 2]` of the length-12 `S₅` witness under
`(p * q) i = p (q i)`. -/
def s5And4Output : Perm (Fin 5) :=
  ⟨![4, 1, 0, 3, 2], ![2, 1, 4, 3, 0], by decide, by decide⟩

theorem s5And4Output_eq_cycle : s5And4Output = ([0, 4, 2] : List (Fin 5)).formPerm := by decide

theorem s5And4Output_ne_one : s5And4Output ≠ 1 := by decide

/-- Concrete length-12 `AND₄` permutation branching program in `S₅` via transpositions:
`u_L = (1 2)^{x₁} (0 1)^{x₀} (1 2)^{x₁}`, `u_R = (2 3)^{x₃} (3 4)^{x₂} (2 3)^{x₃}`,
`P = [u_L, u_R]`. -/
def s5And4Witness : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
  let t01 : Perm (Fin 5) := Equiv.swap 0 1
  let t12 : Perm (Fin 5) := Equiv.swap 1 2
  let t23 : Perm (Fin 5) := Equiv.swap 2 3
  let t34 : Perm (Fin 5) := Equiv.swap 3 4
  let uL : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 1 t12 1, Instruction.cond 0 t01 1, Instruction.cond 1 t12 1]
  let uR : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 3 t23 1, Instruction.cond 2 t34 1, Instruction.cond 3 t23 1]
  uL * uR * uL.inv * uR.inv

theorem length_s5And4Witness : s5And4Witness.toList.length = 12 := by
  simp [s5And4Witness]

theorem computes_s5And4Witness : s5And4Witness.Computes s5And4Output (andFn 4) := by
  intro x
  have hval : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

theorem weakDecides_s5And4Witness : WeakDecides s5And4Witness (andFn 4) :=
  computes_imp_weakDecides computes_s5And4Witness s5And4Output_ne_one

/-- Exact length `L_{S₅}^{weak}(AND₄) = 12` (lower bound + matched concrete witness). -/
theorem exact_min_length_and4_s5 :
    (∀ P : MonoidProgram (Fin 4) Bool (Perm (Fin 5)),
      WeakDecides P (andFn 4) → 12 ≤ P.toList.length) ∧
    (s5And4Witness.toList.length = 12 ∧
      s5And4Witness.Computes s5And4Output (andFn 4) ∧
      WeakDecides s5And4Witness (andFn 4)) :=
  ⟨fun _ h => twelve_le_length_of_weakDecides_and4 h,
    length_s5And4Witness, computes_s5And4Witness, weakDecides_s5And4Witness⟩

/-- Exact length `L_{A₆}^{weak}(AND₄) = 12`, reusing `BarringtonA6D8.a6And4UnitProg` whose every
non-identity branch letter lies in the single involution class `C_{2,2}`. -/
theorem exact_min_length_and4_a6 :
    (∀ P : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 6)),
      WeakDecides P (andFn 4) → 12 ≤ P.toList.length) ∧
    (Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg.toList.length = 12 ∧
      Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg.Computes
        Cslib.Circuits.Boolean.BarringtonA6D8.a6 (andFn 4) ∧
      WeakDecides Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg (andFn 4)) := by
  have hcomp := Cslib.Circuits.Boolean.BarringtonA6D8.computes_a6And4UnitProg
  have hne : Cslib.Circuits.Boolean.BarringtonA6D8.a6 ≠ 1 := by decide
  exact ⟨fun _ h => twelve_le_length_of_weakDecides_and4 h,
    Cslib.Circuits.Boolean.BarringtonA6D8.length_a6And4UnitProg,
    hcomp, computes_imp_weakDecides hcomp hne⟩

/-! ### Concrete length-14 `A₅` witness for `AND₄` matching Theorem W4b(3) -/

/-- Reference 5-cycle `a₅ = (0 1 2 3 4) = ![1, 2, 3, 4, 0]` in `A₅`. -/
def a5 : alternatingGroup (Fin 5) :=
  ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Companion 5-cycle `c₅ = ![2, 0, 4, 1, 3]` in `A₅`. -/
def c5 : alternatingGroup (Fin 5) :=
  ⟨⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩, by
    rw [show (⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 2 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete length-14 `AND₄` witness in `A₅` (`G_and3(G_and2(x₀, x₁), x₂, x₃)`), with read counts
`(4, 4, 2, 4)` (`min_i r_i = 2`), matching Theorem W4b(3) tightly. -/
def a5And4Witness : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
  let g0 : alternatingGroup (Fin 5) := c5 * a5 * c5⁻¹
  let qRetarg : alternatingGroup (Fin 5) :=
    ⟨⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩, by
      rw [show (⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 1 4 * Equiv.swap 1 3 by decide]
      exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
        (by decide)).mem_alternatingGroup⟩
  let u0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 a5 1)
  let u1 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 g0 1)
  let p0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    (u0 * u1 * u0.inv * u1.inv).map (MulAut.conj qRetarg).toMonoidHom
  let q : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 3 c5 1, Instruction.cond 2 a5 1, Instruction.cond 3 c5⁻¹ 1]
  (p0 * q * p0.inv * q.inv).map (MulAut.conj qRetarg).toMonoidHom

theorem length_a5And4Witness : a5And4Witness.toList.length = 14 := by
  simp [a5And4Witness]

theorem readCount_a5And4Witness_two : readCount a5And4Witness 2 = 2 := by
  simp [a5And4Witness]

theorem computes_a5And4Witness : a5And4Witness.Computes a5 (andFn 4) := by
  intro x
  unfold a5And4Witness
  extract_lets g0 qRetarg u0 u1 p0 q
  have hcomm : qRetarg * (a5 * g0 * a5⁻¹ * g0⁻¹) * qRetarg⁻¹ = a5 := Subtype.ext (by decide)
  have hand : andFn 4 x = (x 0 && x 1 && x 2 && x 3) := by
    rw [Bool.eq_iff_iff]
    simp only [andFn, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨fun h => ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i => ?_⟩
    fin_cases i <;> assumption
  have hp0 : p0.eval x = if (x 0 && x 1) then a5 else 1 := by
    simp only [p0, u0, u1, MonoidProgram.eval_map, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
      MonoidProgram.eval_of, Instruction.eval_cond, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    cases x 0 <;> cases x 1 <;>
      simp only [Bool.cond_true, Bool.cond_false, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, inv_one, mul_inv_cancel, hcomm]
  have hq : q.eval x = if x 2 then (if x 3 then g0 else a5) else 1 := by
    simp only [q, MonoidProgram.eval_eq_prod, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Instruction.eval_cond]
    cases x 2 <;> cases x 3 <;>
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one,
        mul_inv_cancel, g0, mul_assoc]
  rw [hand, MonoidProgram.eval_map, MonoidProgram.eval_mul, MonoidProgram.eval_mul,
    MonoidProgram.eval_mul, MonoidProgram.eval_inv, MonoidProgram.eval_inv,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hp0, hq]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      one_mul, mul_one, inv_one, mul_inv_cancel, hcomm, mul_inv_cancel_right]

theorem weakDecides_a5And4Witness : WeakDecides a5And4Witness (andFn 4) :=
  computes_imp_weakDecides computes_a5And4Witness (by decide)

/-- Exact tightness in `A₅`: among weak-decision `AND₄` programs reading some variable twice,
the minimum length is exactly `14`. -/
theorem exact_min_length_and4_read2_a5 :
    (∀ P : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)),
      WeakDecides P (andFn 4) → (∃ i : Fin 4, readCount P i = 2) → 14 ≤ P.toList.length) ∧
    (a5And4Witness.toList.length = 14 ∧
      readCount a5And4Witness 2 = 2 ∧
      a5And4Witness.Computes a5 (andFn 4) ∧
      WeakDecides a5And4Witness (andFn 4)) :=
  ⟨fun _ h h2 => fourteen_le_length_of_ti_and4_readCount_eq_two
      isTICentralizerGroup_alternating5 h h2,
    length_a5And4Witness, readCount_a5And4Witness_two,
    computes_a5And4Witness, weakDecides_a5And4Witness⟩

/-! ### Proposition W4c (Coset impossibility, weak control, `(2, 3, 3)` witnesses) -/

/-- Commutator fiber `S₁(a, v) = {g ∈ G | ⁅a, g⁆ = v}`. -/
def commFiber {G : Type*} [Group G] (a v : G) : Set G :=
  {g | ⁅a, g⁆ = v}

/-- Every non-empty commutator fiber `S₁(a, v)` (`v ≠ 1`) is a single non-identity left coset of
`C_G(a)`. -/
theorem commFiber_eq_leftCoset {G : Type*} [Group G] {a v g0 : G} (hv : v ≠ 1)
    (hg0 : g0 ∈ commFiber a v) :
    g0 ∉ Subgroup.centralizer ({a} : Set G) ∧
    ∀ g : G, g ∈ commFiber a v ↔ ∃ h ∈ Subgroup.centralizer ({a} : Set G), g = g0 * h := by
  have hg0' : a * g0 * a⁻¹ * g0⁻¹ = v := hg0
  constructor
  · intro hmem
    have hc : a * g0 = g0 * a := (Subgroup.mem_centralizer_singleton_iff.mp hmem).symm.eq
    apply hv
    rw [← hg0', hc]
    group
  · intro g
    constructor
    · intro hg
      refine ⟨g0⁻¹ * g, Subgroup.mem_centralizer_singleton_iff.mpr ?_, by group⟩
      have hconj : g * a⁻¹ * g⁻¹ = g0 * a⁻¹ * g0⁻¹ :=
        mul_left_cancel (a := a) (by
          calc a * (g * a⁻¹ * g⁻¹) = a * g * a⁻¹ * g⁻¹ := by group
            _ = a * g0 * a⁻¹ * g0⁻¹ := hg.trans hg0'.symm
            _ = a * (g0 * a⁻¹ * g0⁻¹) := by group)
      refine Commute.inv_right_iff.mp ?_
      change (g0⁻¹ * g) * a⁻¹ = a⁻¹ * (g0⁻¹ * g)
      calc (g0⁻¹ * g) * a⁻¹ = g0⁻¹ * (g * a⁻¹ * g⁻¹) * g := by group
        _ = g0⁻¹ * (g0 * a⁻¹ * g0⁻¹) * g := by rw [hconj]
        _ = a⁻¹ * (g0⁻¹ * g) := by group
    · rintro ⟨h, hh, rfl⟩
      have hc : h * a⁻¹ = a⁻¹ * h :=
        (Subgroup.mem_centralizer_singleton_iff.mp hh).inv_right.eq
      change a * (g0 * h) * a⁻¹ * (g0 * h)⁻¹ = v
      calc a * (g0 * h) * a⁻¹ * (g0 * h)⁻¹
          = a * g0 * (h * a⁻¹) * h⁻¹ * g0⁻¹ := by
              rw [mul_inv_rev]
              group
        _ = a * g0 * (a⁻¹ * h) * h⁻¹ * g0⁻¹ := by rw [hc]
        _ = a * g0 * a⁻¹ * g0⁻¹ := by group
        _ = v := hg0'

/-- **Proposition W4c(1) (Universal left-coset product obstruction `S₁ * S₁ ∩ S₁ = ∅`):**
for any group `G`, any `a ∈ G`, and any `v ≠ 1`, `commFiber a v` is sum-free under group
multiplication. -/
theorem commFiber_mul_disjoint {G : Type*} [Group G] {a v x y : G} (hv : v ≠ 1)
    (hx : x ∈ commFiber a v) (hy : y ∈ commFiber a v) : x * y ∉ commFiber a v := by
  intro hxy
  obtain ⟨hxnot, hcos⟩ := commFiber_eq_leftCoset hv hx
  obtain ⟨h2, hh2, rfl⟩ := (hcos y).mp hy
  obtain ⟨h3, hh3, heq⟩ := (hcos (x * (x * h2))).mp hxy
  have hx_eq : x = h3 * h2⁻¹ := by
    have hcancel : x * h2 = h3 := mul_left_cancel heq
    calc x = (x * h2) * h2⁻¹ := by group
      _ = h3 * h2⁻¹ := by rw [hcancel]
  exact hxnot (hx_eq ▸ mul_mem hh3 (inv_mem hh2))

/-- Length-6 `(2, 2, 2)` commutator template `[a^{x₀}, b₁^{y₁} b₂^{y₂}]`. -/
def len6CommTemplate {G : Type*} [Group G] (a b1 b2 : G) : MonoidProgram (Fin 3) Bool G :=
  let uL : MonoidProgram (Fin 3) Bool G := FreeMonoid.of (Instruction.cond 0 a 1)
  let uR : MonoidProgram (Fin 3) Bool G :=
    FreeMonoid.ofList [Instruction.cond 1 b1 1, Instruction.cond 2 b2 1]
  uL * uR * uL.inv * uR.inv

theorem length_len6CommTemplate {G : Type*} [Group G] (a b1 b2 : G) :
    (len6CommTemplate a b1 b2).toList.length = 6 := by
  simp [len6CommTemplate]

/-- **Proposition W4c(1) corollary:** no finite or infinite group supports a **single-output
(`v`-computing, `v ≠ 1`)** length-6 `(2, 2, 2)` commutator gadget `[a^{x₀}, b₁^{y₁} b₂^{y₂}]` for
`x₀ && (y₁ || y₂)`. -/
theorem not_singleOutput_len6_and_or2 {G : Type*} [Group G] {a b1 b2 v : G} (hv : v ≠ 1) :
    ¬(len6CommTemplate a b1 b2).Computes v (fun x => x 0 && (x 1 || x 2)) := by
  intro h
  have h110 : b1 ∈ commFiber a v := by
    simpa [len6CommTemplate, commFiber, commutatorElement_def] using h ![true, true, false]
  have h101 : b2 ∈ commFiber a v := by
    simpa [len6CommTemplate, commFiber, commutatorElement_def] using h ![true, false, true]
  have h111 : b1 * b2 ∈ commFiber a v := by
    simpa [len6CommTemplate, commFiber, commutatorElement_def, mul_inv_rev, mul_assoc] using
      h ![true, true, true]
  exact commFiber_mul_disjoint hv h110 h101 h111

/-- **Weak-decision positive control for Prop W4c(1):** in `A₅`, `[a₅^{x₀}, c₅^{y₁} c₅^{y₂}]` has
length `6`, read counts `(2, 2, 2)`, **weakly decides** `x₀ && (y₁ || y₂)`, and outputs distinct
non-identity elements on `![true, true, false]` and `![true, true, true]`. -/
def a5WeakAndOr2Len6 : MonoidProgram (Fin 3) Bool (alternatingGroup (Fin 5)) :=
  len6CommTemplate a5 c5 c5

theorem a5WeakAndOr2Len6_spec :
    a5WeakAndOr2Len6.toList.length = 6 ∧
    readCount a5WeakAndOr2Len6 0 = 2 ∧
    readCount a5WeakAndOr2Len6 1 = 2 ∧
    readCount a5WeakAndOr2Len6 2 = 2 ∧
    WeakDecides a5WeakAndOr2Len6 (fun x => x 0 && (x 1 || x 2)) ∧
    a5WeakAndOr2Len6.eval ![true, true, false] ≠ a5WeakAndOr2Len6.eval ![true, true, true] := by
  refine ⟨length_len6CommTemplate a5 c5 c5,
    by simp [a5WeakAndOr2Len6, len6CommTemplate],
    by simp [a5WeakAndOr2Len6, len6CommTemplate],
    by simp [a5WeakAndOr2Len6, len6CommTemplate], ?_, by decide⟩
  intro x
  rw [fin3_eq_vec x]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Output 3-cycle `![2, 0, 1]` of the `S₃` length-8 `AND₃` witness `s3And3Witness233`. -/
def s3And3Output233 : Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- **Proposition W4c(2a):** explicit non-commutator `(2, 3, 3)` length-8 `AND₃` witness in `S₃`
under schedule `(0, 2, 1, 2, 0, 1, 2, 1)`, outputting `s3And3Output233 = ![2, 0, 1]`. -/
def s3And3Witness233 : MonoidProgram (Fin 3) Bool (Perm (Fin 3)) :=
  let a : Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
  let c1 : Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
  let c2 : Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let d1 : Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  FreeMonoid.ofList [
    Instruction.cond 0 a 1,
    Instruction.cond 2 c1 1,
    Instruction.cond 1 a 1,
    Instruction.cond 2 c2 1,
    Instruction.cond 0 a⁻¹ 1,
    Instruction.cond 1 d1 1,
    Instruction.cond 2 a 1,
    Instruction.cond 1 c1 1
  ]

theorem s3And3Witness233_spec :
    s3And3Witness233.toList.length = 8 ∧
    readCount s3And3Witness233 0 = 2 ∧
    readCount s3And3Witness233 1 = 3 ∧
    readCount s3And3Witness233 2 = 3 ∧
    s3And3Output233 ≠ 1 ∧
    s3And3Witness233.Computes s3And3Output233 (andFn 3) := by
  refine ⟨by simp [s3And3Witness233],
    by simp [s3And3Witness233], by simp [s3And3Witness233], by simp [s3And3Witness233],
    by decide, ?_⟩
  intro x
  rw [fin3_eq_vec x]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- **Proposition W4c(2b):** output permutation `![4, 3, 1, 0, 2]` in `A₅` for the explicit
non-commutator `(2, 3, 3)` length-8 `AND₃` witness `a5And3Witness233`. -/
def a5And3Output233 : alternatingGroup (Fin 5) :=
  ⟨⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩, by
    rw [show (⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 4 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit non-commutator `(2, 3, 3)` length-8 `AND₃` witness in `A₅`. -/
def a5And3Witness233 : MonoidProgram (Fin 3) Bool (alternatingGroup (Fin 5)) :=
  let c1 : alternatingGroup (Fin 5) := c5
  let c2 : alternatingGroup (Fin 5) :=
    ⟨⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩, by
      rw [show (⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 0 1 * Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 3 by decide]
      exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩
  let d1 : alternatingGroup (Fin 5) :=
    ⟨⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩, by
      rw [show (⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 4 * Equiv.swap 0 1 by decide]
      exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩
  let e2 : alternatingGroup (Fin 5) := a5⁻¹
  let d2 : alternatingGroup (Fin 5) := c5⁻¹
  FreeMonoid.ofList [
    Instruction.cond 0 a5 1,
    Instruction.cond 2 c1 1,
    Instruction.cond 1 a5 1,
    Instruction.cond 2 c2 1,
    Instruction.cond 0 a5⁻¹ 1,
    Instruction.cond 1 d1 1,
    Instruction.cond 2 e2 1,
    Instruction.cond 1 d2 1
  ]

theorem a5And3Witness233_spec :
    a5And3Witness233.toList.length = 8 ∧
    readCount a5And3Witness233 0 = 2 ∧
    readCount a5And3Witness233 1 = 3 ∧
    readCount a5And3Witness233 2 = 3 ∧
    a5And3Output233 ≠ 1 ∧
    a5And3Witness233.Computes a5And3Output233 (andFn 3) := by
  refine ⟨by simp [a5And3Witness233],
    by simp [a5And3Witness233], by simp [a5And3Witness233], by simp [a5And3Witness233],
    by decide, ?_⟩
  intro x
  rw [fin3_eq_vec x]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- **Proposition W4c(4) (Odd-output impossibility in `S_w`):** for `n ≥ 2`, no permutation
branching program over `Perm (Fin w)` can `σ`-compute `ANDₙ` for an odd permutation `σ`
(`Perm.sign σ = -1`), because pushing along `Perm.sign` yields an abelian-group program whose
output is affine over `ℤˣ`. -/
theorem not_computes_andFn_of_sign_neg_one {w n : ℕ} (hn : 2 ≤ n)
    {σ : Perm (Fin w)} (hodd : Perm.sign σ = -1)
    {P : MonoidProgram (Fin n) Bool (Perm (Fin w))} :
    ¬P.Computes σ (andFn n) := by
  intro hP
  let Q : MonoidProgram (Fin n) Bool ℤˣ := P.map Perm.sign
  have hQ : Q.Computes (-1 : ℤˣ) (andFn n) := hodd ▸ hP.map Perm.sign
  let x11 : Fin n → Bool := fun _ => true
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01ne : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  let x01 : Fin n → Bool := Function.update x11 i0 false
  let x10 : Fin n → Bool := Function.update x11 i1 false
  let x00 : Fin n → Bool := Function.update x01 i1 false
  have hstep (I : Instruction (Fin n) Bool ℤˣ) :
      I.eval x11 * I.eval x00 = I.eval x01 * I.eval x10 := by
    unfold Instruction.eval
    dsimp only [x00, x01, x10]
    by_cases h0 : I.var = i0
    · rw [h0]
      update_simp [h01ne]
      exact mul_comm _ _
    · by_cases h1 : I.var = i1
      · rw [h1]
        update_simp [h01ne.symm]
      · update_simp [h0, h1]
  have hrel : Q.eval x11 * Q.eval x00 = Q.eval x01 * Q.eval x10 := by
    simp only [MonoidProgram.eval_eq_prod, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun I _ => hstep I
  have hfalse (y : Fin n → Bool) (i : Fin n) (hi : y i = false) : Q.eval y = 1 := by
    have hy : andFn n y = false := by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i, by simp [hi]⟩
    rw [hQ, hy]
    rfl
  have e11 : Q.eval x11 = -1 := by
    rw [hQ]
    simp [andFn, x11]
  rw [e11, hfalse x00 i1 (by simp [x00]), hfalse x01 i0 (by simp [x01]),
    hfalse x10 i1 (by simp [x10])] at hrel
  exact absurd hrel (by decide)

end Cslib.BranchingPrograms.GroupAndDuality
