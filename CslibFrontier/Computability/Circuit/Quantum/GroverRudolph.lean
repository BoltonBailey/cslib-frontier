/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coherent Grover–Rudolph quantum state preparation over dyadic gates

This module is a finite-parameter intermediate step toward `#1213` (`ROADMAP.md` line 45,
Regev's quantum worst-case to average-case lattice reduction after `[Regev2009]`), not a
registered cited result in `CslibFrontierResults/`. It implements generic coherent `d`-level
Grover–Rudolph binary-tree state preparation over the unbounded-precision dyadic gate set
`Cslib.Quantum.DyadicGateCode` (`CslibFrontier/Computability/Circuit/Quantum/DyadicCode.lean`),
composed from two layers:

1. **Controlled and register-controlled dyadic `R_y` rotations:**
   `Cslib.Quantum.ctrlRotYCodes` realizes `Λ(R_y(2π · num / 2^logDen))` in four exact dyadic gates
   (`R_y(θ/2) · CNOT · R_y(-θ/2) · CNOT`, using denominator exponent `logDen + 1`), and
   `Cslib.Quantum.regCtrlRotYCodes` chains `k` controlled rotations on a `k`-qubit LSB-first angle
   register (`4 * k` gates) to apply `R_y(2π · val / 2^logDen)` coherently for `k ≤ logDen + 1`
   (`eval_regCtrlRotYCodes_ket`).
2. **Generic coherent `d`-level Grover–Rudolph state preparation:**
   Given per-level clean-ancilla reversible XOR oracles (`Cslib.Quantum.groverRudolphCodes`),
   level `j` computes the `k`-bit branching angle into the angle register, applies
   `regCtrlRotYCodes` onto qubit `j`, and uncomputes the angle register cleanly back to `|0⟩`,
   producing the exact branching-tree superposition `branchingTreeAmp` (`run_groverRudolphCodes`)
   with a general `L²` tree-perturbation bound for sub-normalized trees
   (`norm_branchingTreeState_sub_le`).

**Scope.** Circuits are constructed over the unbounded-precision dyadic gate set `DyadicGateCode`,
not compiled or approximated into a finite universal gate set (such as `{H, NOT, CNOT, Toffoli}`
or `Clifford + T`). Concrete angle-oracle instantiations (such as discrete Gaussian state
preparation) live downstream of this module; `#1213` remains open.

## Main definitions

* `Cslib.Quantum.ctrlRotYCodes`, `Cslib.Quantum.regCtrlRotYCodes`: exact 4-gate controlled and
  `4 * k`-gate register-controlled dyadic `R_y` circuits over `DyadicGateCode`.
* `Cslib.Quantum.groverRudolphLevelCodes`, `Cslib.Quantum.groverRudolphCodes`,
  `Cslib.Quantum.branchingTreeAmp`: coherent `d`-level Grover–Rudolph binary-tree circuits and
  branching-tree amplitudes.

## Main results

* `Cslib.Quantum.wellFormed_ctrlRotYCodes`, `Cslib.Quantum.eval_ctrlRotYCodes_ket`,
  `Cslib.Quantum.computableInPolyTime_ctrlRotYCodes`: correctness and uniformity of controlled
  dyadic `R_y`.
* `Cslib.Quantum.wellFormed_regCtrlRotYCodes`, `Cslib.Quantum.eval_regCtrlRotYCodes_ket`,
  `Cslib.Quantum.computableInPolyTime_regCtrlRotYCodes`: correctness and uniformity of
  register-controlled dyadic `R_y`.
* `Cslib.Quantum.wellFormed_groverRudolphCodes`, `Cslib.Quantum.length_groverRudolphCodes`,
  `Cslib.Quantum.computableInPolyTime_groverRudolphCodes`,
  `Cslib.Quantum.eval_groverRudolphLevel_ket`, `Cslib.Quantum.run_groverRudolphCodes`,
  `Cslib.Quantum.norm_branchingTreeState_sub_le`: exact per-level and full coherent output states,
  gate count, uniformity, and `L²` perturbation bound for Grover–Rudolph trees.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset Turing.MultiTapeTM

/-! ### 1. Controlled and register-controlled dyadic `R_y` rotations -/

/-- Exact 4-gate controlled dyadic `R_y(2π · num / 2^logDen)` circuit over `DyadicGateCode` on
control qubit `c` and target qubit `t`, realized via
`R_y(θ/2) · CNOT(c, t) · R_y(-θ/2) · CNOT(c, t)` (applied first to last). -/
def ctrlRotYCodes (c t : ℕ) (num : ℤ) (logDen : ℕ) : List DyadicGateCode :=
  [.rotY t num (logDen + 1),
   .base ⟨false, ⟨false, t, [c]⟩⟩,
   .rotY t (-num) (logDen + 1),
   .base ⟨false, ⟨false, t, [c]⟩⟩]

/-- `ctrlRotYCodes` always emits exactly four dyadic gate codes. -/
@[simp] theorem length_ctrlRotYCodes (c t : ℕ) (num : ℤ) (logDen : ℕ) :
    (ctrlRotYCodes c t num logDen).length = 4 := by
  simp [ctrlRotYCodes]

/-- Every gate in `ctrlRotYCodes c t num logDen` is well formed on `W` qubits when `c, t < W`
are distinct. -/
theorem wellFormed_ctrlRotYCodes {W c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hc : c < W) (ht : t < W) (hne : c ≠ t) :
    ∀ g ∈ ctrlRotYCodes c t num logDen, g.WellFormed W := by
  intro g hg
  simp only [ctrlRotYCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ht
  · exact GateCode.wellFormed_cnot ht hc hne.symm
  · exact ht
  · exact GateCode.wellFormed_cnot ht hc hne.symm

/-- `ctrlRotYCodes` is computable in polynomial time in unary wires, binary numerator, and unary
precision exponent. -/
@[fun_prop]
theorem computableInPolyTime_ctrlRotYCodes {γ : Type} {enc : γ ↪ List Bool}
    {c t logDen : γ → ℕ} {num : γ → ℤ}
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hnum : ComputableInPolyTime num enc encIntBin)
    (hlog : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime (fun a => ctrlRotYCodes (c a) (t a) (num a) (logDen a))
      enc (encList encDyadicGateCode) := by
  have hneg : ComputableInPolyTime (fun a => -num a) enc encIntBin :=
    ComputableInPolyTime.intBin_neg.comp hnum
  polytime [ctrlRotYCodes]

private theorem eval_place_wire1_ket {W : ℕ} (t : Fin W) (U : Gate 1) (x : Fin W → Bool) :
    (PlacedGate.mk 1 U (wire1 t)).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x t) •
        ket (Function.update x t false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x t) •
        ket (Function.update x t true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hoff : ∀ j, (¬∃ i, wire1 t i = j) → y j = x j
  · have hy_eq : y = Function.update x t (y t) := by
      funext j
      by_cases hj : j = t
      · subst hj
        simp
      · rw [Function.update_of_ne hj]
        have hw (i : Fin 1) : wire1 t i = t := rfl
        exact hoff j fun ⟨i, hi⟩ => hj (hw i ▸ hi.symm)
    rw [ite_eq_left hoff, show y ∘ wire1 t = fun _ => y t from rfl,
      show x ∘ wire1 t = fun _ => x t from rfl]
    have hne (b : Bool) (hb : y t ≠ b) : y ≠ Function.update x t b := fun h =>
      hb (by simpa using congrFun h t)
    cases hyt : y t
    · rw [ite_eq_left (hy_eq.trans (by rw [hyt])), ite_eq_right (hne true (by simp [hyt]))]
      simp
    · rw [ite_eq_right (hne false (by simp [hyt])), ite_eq_left (hy_eq.trans (by rw [hyt]))]
      simp
  · rw [ite_eq_right hoff]
    have hne (b : Bool) : y ≠ Function.update x t b := fun h => hoff fun j hj => by
      have hjt : j ≠ t := fun hjt => hj ⟨0, hjt.symm⟩
      rw [h, Function.update_of_ne hjt]
    rw [ite_eq_right (hne false), ite_eq_right (hne true)]
    simp

private theorem eval_rotY_wire1_ket_false {W : ℕ} (t : Fin W) (θ : ℝ)
    {x : Fin W → Bool} (hxt : x t = false) :
    (PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t)).eval (ket x) =
      (Real.cos (θ / 2) : ℂ) • ket x +
        (Real.sin (θ / 2) : ℂ) • ket (Function.update x t true) := by
  rw [eval_place_wire1_ket]
  have hupd : Function.update x t false = x := by
    funext j
    by_cases hj : j = t
    · subst hj
      simp [hxt]
    · simp [hj]
  simp [Synthesis.rotY_apply, hxt, hupd]

private theorem eval_not_wire1_ket {W : ℕ} (t : Fin W) (x : Fin W → Bool) :
    (PlacedGate.mk 1 Gate.not (wire1 t)).eval (ket x) = ket (Function.update x t (!x t)) := by
  unfold Gate.not Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = t
  · subst hj
    rw [Function.update_self]
    exact splitEquiv_symm_apply_wire (wire1 j) _ _ 0
  · have hnot : ¬∃ i, wire1 t i = j := fun ⟨i, hi⟩ => by
      have hw : wire1 t i = t := rfl
      exact hj (hw ▸ hi).symm
    rw [Function.update_of_ne hj, splitEquiv_symm_apply_of_not _ _ _ j hnot]
    rfl

private theorem eval_place_wire1_comp {W : ℕ} (t : Fin W) (V U : Gate 1) (ψ : Qubits W) :
    (PlacedGate.mk 1 V (wire1 t)).eval ((PlacedGate.mk 1 U (wire1 t)).eval ψ) =
      (PlacedGate.mk 1 (V * U) (wire1 t)).eval ψ := by
  simp only [PlacedGate.eval, PlacedGate.matrix, ← unitaryEquiv_mul, ← map_mul]

/-- Exact ket action of a single CNOT `DyadicGateCode` on control `c` and target `t`. -/
private theorem eval_dyadic_cnot_ket {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t)
    (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W [.base ⟨false, ⟨false, t, [c]⟩⟩]) (ket x) =
      if x ⟨c, hc⟩ then ket (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) else ket x := by
  have hcls : GateCode.IsClassical W [⟨false, t, [c]⟩] :=
    GateCode.IsClassical.cons.mpr
      ⟨⟨rfl, GateCode.wellFormed_cnot ht hc hne.symm⟩, fun _ h => by simp at h⟩
  rw [show ([DyadicGateCode.base ⟨false, ⟨false, t, [c]⟩⟩] : List DyadicGateCode) =
      ([⟨false, t, [c]⟩] : List GateCode).map (fun g => DyadicGateCode.base ⟨false, g⟩) from rfl,
    Circuit.ofDyadicCodes_map_gateCode, Circuit.eval_ofCodes_ket hcls]
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep, ht,
    ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hc]
  cases x ⟨c, hc⟩
  · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      simp
    · simp [hj]
  · simp

/-- **Exact ket action of `ctrlRotYCodes`**: leaves `|x⟩` fixed when control qubit `c` is `false`,
and applies `R_y(2π · num / 2^logDen)` on target qubit `t` when `c` is `true`. -/
theorem eval_ctrlRotYCodes_ket {W c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hc : c < W) (ht : t < W) (hne : c ≠ t) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W (ctrlRotYCodes c t num logDen)) (ket x) =
      if x ⟨c, hc⟩ then
        (PlacedGate.mk 1 (Synthesis.rotY (dyadicAngle num logDen)) (wire1 ⟨t, ht⟩)).eval (ket x)
      else ket x := by
  set t' : Fin W := ⟨t, ht⟩
  set c' : Fin W := ⟨c, hc⟩
  set α : ℝ := dyadicAngle num (logDen + 1)
  have hct : c' ≠ t' := Fin.ne_of_val_ne hne
  have hwf1 : DyadicGateCode.WellFormed W (.rotY t num (logDen + 1)) := ht
  have hwf3 : DyadicGateCode.WellFormed W (.rotY t (-num) (logDen + 1)) := ht
  have hpg1 : DyadicGateCode.toPlacedGate W (.rotY t num (logDen + 1)) hwf1 =
      ⟨1, Synthesis.rotY α, wire1 t'⟩ := by
    simp [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, α, t']
  have hpg3 : DyadicGateCode.toPlacedGate W (.rotY t (-num) (logDen + 1)) hwf3 =
      ⟨1, Synthesis.rotY (-α), wire1 t'⟩ := by
    simp [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, α, t']
  have hstep (U : Gate 1) :
      Circuit.eval (Circuit.ofDyadicCodes W [.base ⟨false, ⟨false, t, [c]⟩⟩])
        ((PlacedGate.mk 1 U (wire1 t')).eval (ket x)) =
      if x c' then (PlacedGate.mk 1 (Gate.not * U) (wire1 t')).eval (ket x)
      else (PlacedGate.mk 1 U (wire1 t')).eval (ket x) := by
    rw [eval_place_wire1_ket, map_add, map_smul, map_smul, eval_dyadic_cnot_ket hc ht hne,
      eval_dyadic_cnot_ket hc ht hne, show (⟨c, hc⟩ : Fin W) = c' from rfl,
      show (⟨t, ht⟩ : Fin W) = t' from rfl, Function.update_of_ne hct, Function.update_of_ne hct]
    cases x c'
    · simp only [Bool.false_eq_true, ↓reduceIte, ← eval_place_wire1_ket]
    · simp only [↓reduceIte]
      rw [← eval_not_wire1_ket t', ← eval_not_wire1_ket t', ← map_smul, ← map_smul, ← map_add,
        ← eval_place_wire1_ket, eval_place_wire1_comp]
  have hdecomp : ctrlRotYCodes c t num logDen =
      [.rotY t num (logDen + 1)] ++ [.base ⟨false, ⟨false, t, [c]⟩⟩] ++
      [.rotY t (-num) (logDen + 1)] ++ [.base ⟨false, ⟨false, t, [c]⟩⟩] := rfl
  rw [hdecomp, Circuit.ofDyadicCodes_append, Circuit.ofDyadicCodes_append,
    Circuit.ofDyadicCodes_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.ofDyadicCodes_singleton hwf1, Circuit.eval_cons, Circuit.eval_nil, hpg1,
    Circuit.ofDyadicCodes_singleton hwf3, Circuit.eval_cons, Circuit.eval_nil, hpg3, hstep]
  cases hx : x c'
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_place_wire1_comp]
    rw [hstep, hx]
    simp only [Bool.false_eq_true, ↓reduceIte, Synthesis.rotY_eq_rotAxis, ← Synthesis.rotAxis_add,
      neg_add_cancel, Synthesis.rotAxis_zero, PlacedGate.eval, PlacedGate.matrix, map_one,
      unitaryEquiv_one]
  · simp only [↓reduceIte, eval_place_wire1_comp]
    rw [hstep, hx]
    have hmul : Gate.not * (Synthesis.rotY (-α) * (Gate.not * Synthesis.rotY α)) =
        Synthesis.rotY (dyadicAngle num logDen) := by
      rw [← mul_assoc, ← mul_assoc, Synthesis.not_mul_rotY_neg_mul_not, Synthesis.rotY_eq_rotAxis,
        ← Synthesis.rotAxis_add, ← Synthesis.rotY_eq_rotAxis]
      congr 1
      dsimp only [α, dyadicAngle]
      rw [pow_succ]
      ring
    simp only [↓reduceIte, hmul]

/-- Register-controlled dyadic `R_y` rotation on `k` consecutive LSB-first control qubits
`ctrlStart .. ctrlStart + k - 1` and target qubit `t`, applying
`R_y(2π · val / 2^logDen)` where `val` is the integer value of the control register
(for `k ≤ logDen + 1`). -/
def regCtrlRotYCodes (ctrlStart k t logDen : ℕ) : List DyadicGateCode :=
  (List.range k).flatMap fun r => ctrlRotYCodes (ctrlStart + r) t 1 (logDen - r)

/-- `regCtrlRotYCodes` emits exactly `4 * k` dyadic gate codes. -/
@[simp] theorem length_regCtrlRotYCodes (ctrlStart k t logDen : ℕ) :
    (regCtrlRotYCodes ctrlStart k t logDen).length = 4 * k := by
  simp only [regCtrlRotYCodes, List.length_flatMap, length_ctrlRotYCodes, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Every gate in `regCtrlRotYCodes ctrlStart k t logDen` is well formed on `W` qubits when the
control block fits below `W` and avoids target `t`. -/
theorem wellFormed_regCtrlRotYCodes {W ctrlStart k t logDen : ℕ}
    (hctrl : ctrlStart + k ≤ W) (ht : t < W) (hdisj : t < ctrlStart ∨ ctrlStart + k ≤ t) :
    ∀ g ∈ regCtrlRotYCodes ctrlStart k t logDen, g.WellFormed W := by
  intro g hg
  obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.mp hg
  have hr' := List.mem_range.mp hr
  exact wellFormed_ctrlRotYCodes (by omega) ht (by omega) g hmem

/-- `regCtrlRotYCodes` is computable in polynomial time from unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_regCtrlRotYCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrlStart k t logDen : γ → ℕ}
    (hctrl : ComputableInPolyTime ctrlStart enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hlog : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime (fun a => regCtrlRotYCodes (ctrlStart a) (k a) (t a) (logDen a))
      enc (encList encDyadicGateCode) := by
  polytime [regCtrlRotYCodes]

/-- **Exact ket action of `regCtrlRotYCodes`**: rotates target qubit `t` by
`R_y(2π · (BitString.equivFin k ctrl) / 2^logDen)` without modifying any control or spectator
qubit (for `k ≤ logDen + 1`). -/
theorem eval_regCtrlRotYCodes_ket {W ctrlStart k t logDen : ℕ}
    (hctrl : ctrlStart + k ≤ W) (ht : t < W) (hdisj : t < ctrlStart ∨ ctrlStart + k ≤ t)
    (hk : k ≤ logDen + 1) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W (regCtrlRotYCodes ctrlStart k t logDen)) (ket x) =
      (PlacedGate.mk 1
        (Synthesis.rotY (dyadicAngle
          ((BitString.equivFin k (fun r : Fin k => x ⟨ctrlStart + r.val, by omega⟩) : ℕ) : ℤ)
          logDen))
        (wire1 ⟨t, ht⟩)).eval (ket x) := by
  induction k with
  | zero =>
    simp [regCtrlRotYCodes, Circuit.ofDyadicCodes, dyadicAngle, Synthesis.rotY_eq_rotAxis,
      PlacedGate.eval, PlacedGate.matrix]
  | succ k ih =>
    set t' : Fin W := ⟨t, ht⟩
    have hc_lt : ctrlStart + k < W := by omega
    have hkt : ctrlStart + k ≠ t := by omega
    set c' : Fin W := ⟨ctrlStart + k, hc_lt⟩
    have hct : c' ≠ t' := Fin.ne_of_val_ne hkt
    have hstep (θ : ℝ) :
        Circuit.eval (Circuit.ofDyadicCodes W (ctrlRotYCodes (ctrlStart + k) t 1 (logDen - k)))
          ((PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t')).eval (ket x)) =
        (PlacedGate.mk 1
          (Synthesis.rotY (θ + if x c' then dyadicAngle 1 (logDen - k) else 0))
          (wire1 t')).eval (ket x) := by
      rw [eval_place_wire1_ket, map_add, map_smul, map_smul,
        eval_ctrlRotYCodes_ket hc_lt ht hkt, eval_ctrlRotYCodes_ket hc_lt ht hkt,
        show (⟨ctrlStart + k, hc_lt⟩ : Fin W) = c' from rfl,
        show (⟨t, ht⟩ : Fin W) = t' from rfl, Function.update_of_ne hct, Function.update_of_ne hct]
      cases x c'
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← eval_place_wire1_ket]
      · simp only [↓reduceIte]
        rw [← map_smul, ← map_smul, ← map_add, ← eval_place_wire1_ket, eval_place_wire1_comp]
        simp only [Synthesis.rotY_eq_rotAxis, ← Synthesis.rotAxis_add, add_comm]
    rw [regCtrlRotYCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← regCtrlRotYCodes, Circuit.ofDyadicCodes_append, Circuit.eval_append,
      ih (by omega) (by omega) (by omega), hstep]
    refine congrArg (fun θ => (PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t')).eval (ket x)) ?_
    rw [BitString.val_equivFin_succ,
      show Fin.init (fun r : Fin (k + 1) => x ⟨ctrlStart + r.val, by omega⟩) =
        fun r : Fin k => x ⟨ctrlStart + r.val, by omega⟩ from rfl]
    simp only [Fin.last, dyadicAngle, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Int.cast_one, mul_one, c']
    cases x ⟨ctrlStart + k, hc_lt⟩
    · simp
    · simp only [Bool.toNat_true, Nat.cast_one, one_mul, ↓reduceIte]
      rw [show (2 : ℝ) ^ logDen = (2 : ℝ) ^ (logDen - k) * (2 : ℝ) ^ k by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp
      push_cast
      ring

/-! ### 2. Coherent `d`-level Grover–Rudolph binary-tree state preparation -/

/-- One coherent Grover–Rudolph level `j` over `DyadicGateCode`:
compute the `k`-bit branching angle into `d .. d + k - 1` via `oracle`, rotate qubit `j` by
`regCtrlRotYCodes d k j logDen`, and uncompute the angle register with `oracle`. -/
def groverRudolphLevelCodes (d k logDen j : ℕ) (oracle : List GateCode) :
    List DyadicGateCode :=
  let emb := oracle.map fun g => DyadicGateCode.base ⟨false, g⟩
  emb ++ regCtrlRotYCodes d k j logDen ++ emb

/-- Exact gate count of one Grover–Rudolph level: `2 * oracle.length + 4 * k`. -/
@[simp] theorem length_groverRudolphLevelCodes (d k logDen j : ℕ) (oracle : List GateCode) :
    (groverRudolphLevelCodes d k logDen j oracle).length = 2 * oracle.length + 4 * k := by
  simp only [groverRudolphLevelCodes, List.length_append, List.length_map,
    length_regCtrlRotYCodes]
  omega

/-- `groverRudolphLevelCodes` is computable in polynomial time from unary parameters and a
classical oracle gate list. -/
@[fun_prop]
theorem computableInPolyTime_groverRudolphLevelCodes {γ : Type} {enc : γ ↪ List Bool}
    {d k logDen j : γ → ℕ} {oracle : γ → List GateCode}
    (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hlog : ComputableInPolyTime logDen enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (horacle : ComputableInPolyTime oracle enc (encList encGateCode)) :
    ComputableInPolyTime
      (fun a => groverRudolphLevelCodes (d a) (k a) (logDen a) (j a) (oracle a))
      enc (encList encDyadicGateCode) := by
  have hemb : ComputableInPolyTime
      (fun a => (oracle a).map fun g => DyadicGateCode.base ⟨false, g⟩)
      enc (encList encDyadicGateCode) :=
    (ComputableInPolyTime.map (by polytime : ComputableInPolyTime
      (fun g : GateCode => DyadicGateCode.base ⟨false, g⟩) encGateCode encDyadicGateCode)).comp
      horacle
  exact ((ComputableInPolyTime.listAppend encDyadicGateCode).comp
    (((ComputableInPolyTime.listAppend encDyadicGateCode).comp
      (hemb.prod (by polytime))).prod hemb))

/-- Coherent `d`-level Grover–Rudolph binary-tree state-preparation circuit over `DyadicGateCode`
given per-level classical reversible XOR angle oracles `oracles 0, …, oracles (d - 1)`. -/
def groverRudolphCodes (d k logDen : ℕ) (oracles : ℕ → List GateCode) :
    List DyadicGateCode :=
  (List.range d).flatMap fun j => groverRudolphLevelCodes d k logDen j (oracles j)

/-- Exact gate count of `groverRudolphCodes`. -/
theorem length_groverRudolphCodes (d k logDen : ℕ) (oracles : ℕ → List GateCode) :
    (groverRudolphCodes d k logDen oracles).length =
      ∑ j ∈ Finset.range d, (2 * (oracles j).length + 4 * k) := by
  rw [groverRudolphCodes, List.length_flatMap, List.sum_map_range_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => length_groverRudolphLevelCodes d k logDen j (oracles j)

/-- Every gate in `groverRudolphCodes d k logDen oracles` is well formed on `W` qubits whenever
`d + k ≤ W` and every gate in each level oracle `oracles j` (`j < d`) is well formed on `W`
qubits. -/
theorem wellFormed_groverRudolphCodes {W d k logDen : ℕ} {oracles : ℕ → List GateCode}
    (hW : d + k ≤ W) (horacles : ∀ j < d, ∀ g ∈ oracles j, g.WellFormed W) :
    ∀ g ∈ groverRudolphCodes d k logDen oracles, g.WellFormed W := by
  intro g hg
  obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp hg
  have hj' := List.mem_range.mp hj
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h1
      exact horacles j hj' gc hgc
    · exact wellFormed_regCtrlRotYCodes hW (by omega) (Or.inl hj') g h2
  · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h3
    exact horacles j hj' gc hgc

/-- `groverRudolphCodes` is computable in polynomial time from unary parameters and a
polynomial-time family of level oracles `(a, j) ↦ oracles a j`. -/
@[fun_prop]
theorem computableInPolyTime_groverRudolphCodes {γ : Type} {enc : γ ↪ List Bool}
    {d k logDen : γ → ℕ} {oracles : γ → ℕ → List GateCode}
    (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hlog : ComputableInPolyTime logDen enc encUnary)
    (horacles : ComputableInPolyTime (fun p : γ × ℕ => oracles p.1 p.2)
      (encProd enc encUnary) (encList encGateCode)) :
    ComputableInPolyTime
      (fun a => groverRudolphCodes (d a) (k a) (logDen a) (oracles a))
      enc (encList encDyadicGateCode) :=
  ComputableInPolyTime.flatMapWithInput (by polytime)
    (computableInPolyTime_groverRudolphLevelCodes
      (by polytime) (by polytime) (by polytime) (by polytime) horacles)

/-- Recursive binary-tree amplitudes defined by per-level `(left, right)` branching factors
`(c, s)`. -/
@[expose] noncomputable def branchingTreeAmp (c s : (j : ℕ) → BitString j → ℝ) :
    (n : ℕ) → BitString n → ℝ
  | 0, _ => 1
  | n + 1, u =>
    branchingTreeAmp c s n (Fin.init u) *
      if u (Fin.last n) then s n (Fin.init u) else c n (Fin.init u)

private theorem update_inputState_append_left {W d k : ℕ} (hW : d + k ≤ W)
    (x : BitString d) (y : BitString k) (j : Fin d) (b : Bool) :
    Function.update (inputState W (List.ofFn x ++ List.ofFn y)) ⟨j.val, by omega⟩ b =
      inputState W (List.ofFn (Function.update x j b) ++ List.ofFn y) := by
  refine funext_readBit fun p => ?_
  rw [readBit_update, readBit_inputState_append hW, readBit_inputState_append hW]
  by_cases hpj : p = j.val
  · subst hpj
    simp [j.isLt, Fin.eta]
  · rw [ite_eq_right hpj]
    split_ifs with h1 _
    · rw [Function.update_of_ne (Fin.ne_of_val_ne hpj)]
    · rfl
    · rfl

/-- **Exact ket action of one Grover–Rudolph level `groverRudolphLevelCodes`**: computes the
prefix-dependent `k`-bit angle into `d .. d + k - 1`, rotates qubit `j` (starting in `|0⟩`) by
`R_y(θ)` where `θ = dyadicAngle val logDen` (for `k ≤ logDen + 1`), and uncomputes the angle
register back to `|0⟩`. -/
theorem eval_groverRudolphLevel_ket {W d k logDen j : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen + 1) (hj : j < d)
    {oracle : List GateCode} {angleBits : BitString j → BitString k}
    (horacle : ∀ (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W oracle).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits (fun i : Fin j => x ⟨i.val, by omega⟩)))))
    {x : BitString d} (hxj : x ⟨j, hj⟩ = false) :
    let u : BitString j := fun i => x ⟨i.val, by omega⟩
    let φ : ℝ := dyadicAngle ((BitString.equivFin k (angleBits u) : ℕ) : ℤ) logDen / 2
    Circuit.eval (Circuit.ofDyadicCodes W (groverRudolphLevelCodes d k logDen j oracle))
      (ket (inputState W (List.ofFn x))) =
      (Real.cos φ : ℂ) • ket (inputState W (List.ofFn x)) +
        (Real.sin φ : ℂ) •
          ket (inputState W (List.ofFn (Function.update x ⟨j, hj⟩ true))) := by
  intro u φ
  let a : BitString k := angleBits u
  have hpref_upd :
      (fun i : Fin j => Function.update x ⟨j, hj⟩ true ⟨i.val, by omega⟩) = u := by
    funext i
    exact Function.update_of_ne
      (Fin.ne_of_val_ne (show (⟨i.val, by omega⟩ : Fin d).val ≠ (⟨j, hj⟩ : Fin d).val from
        Nat.ne_of_lt i.isLt)) true x
  have hang_bits :
      (fun r : Fin k => inputState W (List.ofFn x ++ List.ofFn a) ⟨d + r.val, by omega⟩) = a := by
    funext r
    rw [← readBit_fin (inputState W (List.ofFn x ++ List.ofFn a)), readBit_inputState_append hW]
    simp [show ¬ d + r.val < d by omega, show d + r.val < d + k by omega]
  have hbit_j : inputState W (List.ofFn x ++ List.ofFn a) ⟨j, by omega⟩ = false := by
    rw [← readBit_fin (inputState W (List.ofFn x ++ List.ofFn a)), readBit_inputState_append hW]
    simp [hj, hxj]
  have hz : List.ofFn (0 : BitString k) = List.replicate k false := List.ofFn_const k false
  rw [groverRudolphLevelCodes, Circuit.ofDyadicCodes_append, Circuit.ofDyadicCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.ofDyadicCodes_map_gateCode,
    ← inputState_append_replicate_false (n := k) (List.ofFn x), ← hz,
    horacle x 0, zero_add,
    eval_regCtrlRotYCodes_ket hW (by omega) (Or.inl hj) hk, hang_bits,
    eval_rotY_wire1_ket_false ⟨j, by omega⟩ _ hbit_j,
    update_inputState_append_left hW x a ⟨j, hj⟩ true, map_add, map_smul, map_smul,
    horacle x a, horacle (Function.update x ⟨j, hj⟩ true) a, hpref_upd, BitString.add_self,
    hz, inputState_append_replicate_false, inputState_append_replicate_false]

private theorem eval_groverRudolphPrefix {W d k logDen s : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen + 1) (hs : s ≤ d)
    {oracles : ℕ → List GateCode} {angleBits : (j : ℕ) → BitString j → BitString k}
    (horacles : ∀ j (hj : j < d) (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W (oracles j)).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩))))) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicAngle ((BitString.equivFin k (angleBits j u) : ℕ) : ℤ) logDen / 2
    Circuit.eval
        (Circuit.ofDyadicCodes W
          ((List.range s).flatMap fun j => groverRudolphLevelCodes d k logDen j (oracles j)))
        (ket (inputState W [])) =
      ∑ u : BitString s,
        (branchingTreeAmp (fun j v => Real.cos (φ j v)) (fun j v => Real.sin (φ j v)) s u : ℂ) •
          ket (inputState W (List.ofFn (BitString.zeroExtend (d' := d) u))) := by
  intro φ
  induction s with
  | zero =>
    have h0 (u : BitString 0) :
        inputState W (List.ofFn (BitString.zeroExtend (d' := d) u)) = inputState W [] := by
      rw [show BitString.zeroExtend (d' := d) u = fun _ => false from funext fun _ => rfl,
        List.ofFn_const, ← List.nil_append (List.replicate d false),
        inputState_append_replicate_false]
    simp [Circuit.ofDyadicCodes, branchingTreeAmp, h0]
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Circuit.ofDyadicCodes_append, Circuit.eval_append, ih (Nat.le_of_succ_le hs) horacles,
      map_sum]
    have hstep (u : BitString s) :
        Circuit.eval (Circuit.ofDyadicCodes W (groverRudolphLevelCodes d k logDen s (oracles s)))
          (ket (inputState W (List.ofFn (BitString.zeroExtend (d' := d) u)))) =
          (Real.cos (φ s u) : ℂ) •
            ket (inputState W (List.ofFn (BitString.zeroExtend (d' := d) (Fin.snoc u false)))) +
          (Real.sin (φ s u) : ℂ) •
            ket (inputState W (List.ofFn (BitString.zeroExtend (d' := d) (Fin.snoc u true)))) := by
      have hfalse : BitString.zeroExtend (d' := d) u ⟨s, hs⟩ = false := by
        simp [BitString.zeroExtend]
      have hpref : (fun i : Fin s => BitString.zeroExtend (d' := d) u ⟨i.val, by omega⟩) = u := by
        funext i
        simp [BitString.zeroExtend, i.isLt]
      have hsnoc0 : BitString.zeroExtend (d' := d) u =
          BitString.zeroExtend (d' := d) (Fin.snoc u false) := by
        funext i
        simp only [BitString.zeroExtend, Fin.snoc, cast_eq]
        split_ifs <;> first | rfl | omega
      have hsnoc1 : Function.update (BitString.zeroExtend (d' := d) u) ⟨s, hs⟩ true =
          BitString.zeroExtend (d' := d) (Fin.snoc u true) := by
        funext i
        simp only [Function.update_apply, BitString.zeroExtend, Fin.snoc, Fin.ext_iff, cast_eq]
        split_ifs <;> first | rfl | omega
      have hev := eval_groverRudolphLevel_ket hW hk hs (horacles s hs) hfalse
      rw [hpref] at hev
      rw [hev, ← hsnoc0, hsnoc1]
    simp_rw [map_smul, hstep, smul_add, smul_smul, Finset.sum_add_distrib]
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (s + 1) => Bool)) _ _ fun _ => rfl,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;>
      simp [branchingTreeAmp, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last,
        Complex.ofReal_mul]

/-- **Exact coherent output state of `groverRudolphCodes`**: started in `|0^W⟩`, the circuit
prepares the branching-tree superposition on wires `0 .. d - 1` with every angle qubit and ancilla
cleanly restored to `|0⟩` (for `k ≤ logDen + 1`). -/
theorem run_groverRudolphCodes {W d k logDen : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen + 1)
    {oracles : ℕ → List GateCode} {angleBits : (j : ℕ) → BitString j → BitString k}
    (horacles : ∀ j (hj : j < d) (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W (oracles j)).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩))))) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicAngle ((BitString.equivFin k (angleBits j u) : ℕ) : ℤ) logDen / 2
    Circuit.run (Circuit.ofDyadicCodes W (groverRudolphCodes d k logDen oracles))
        (inputState W []) =
      ∑ x : BitString d,
        (branchingTreeAmp (fun j v => Real.cos (φ j v)) (fun j v => Real.sin (φ j v)) d x : ℂ) •
          ket (inputState W (List.ofFn x)) := by
  simpa only [Circuit.run, groverRudolphCodes, BitString.zeroExtend_self] using
    eval_groverRudolphPrefix hW hk le_rfl horacles

/-- **General `L²` perturbation bound for coherent binary-tree state preparation**:
whenever `(c₁, s₁)` is sub-normalized at every branching level `0 < j < d`
(`c₁² + s₁² ≤ 1`), the Euclidean distance between the `d`-level branching-tree states for
`(c₁, s₁)` and `(c₂, s₂)` is at most the sum over levels `j < d` of the `b_j`-weighted RMS branch
error. -/
theorem norm_branchingTreeState_sub_le {W d : ℕ} (hd : d ≤ W)
    (c₁ s₁ c₂ s₂ : (j : ℕ) → BitString j → ℝ)
    (hunit : ∀ j, 0 < j → j < d → ∀ u : BitString j, c₁ j u ^ 2 + s₁ j u ^ 2 ≤ 1) :
    ‖(∑ x : BitString d,
        (branchingTreeAmp c₁ s₁ d x : ℂ) • ket (inputState W (List.ofFn x))) -
      (∑ x : BitString d,
        (branchingTreeAmp c₂ s₂ d x : ℂ) • ket (inputState W (List.ofFn x)))‖ ≤
      ∑ j ∈ Finset.range d,
        Real.sqrt (∑ u : BitString j,
          branchingTreeAmp c₂ s₂ j u ^ 2 *
            ((c₁ j u - c₂ j u) ^ 2 + (s₁ j u - s₂ j u) ^ 2)) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul, ← Complex.ofReal_sub]
  rw [norm_sum_smul_ket_of_injOn (S := Finset.univ) fun _ _ _ _ h =>
    List.ofFn_injective (inputState_inj (by simp) (by simp [hd]) h)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  induction d with
  | zero => simp [branchingTreeAmp]
  | succ n ih =>
    let A : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₁ s₁ (n + 1) v
    let M : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₂ s₂ n (Fin.init v) *
        if v (Fin.last n) then s₁ n (Fin.init v) else c₁ n (Fin.init v)
    let B : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₂ s₂ (n + 1) v
    have hnorm (X Y : EuclideanSpace ℝ (BitString (n + 1))) :
        ‖X - Y‖ = Real.sqrt (∑ v : BitString (n + 1), (X.ofLp v - Y.ofLp v) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun v _ => by simp [Real.norm_eq_abs])
    have hsnoc (f : BitString (n + 1) → ℝ) :
        ∑ v : BitString (n + 1), f v =
          ∑ u : BitString n, (f (Fin.snoc u true) + f (Fin.snoc u false)) := by
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)) _ _ fun _ => rfl,
        Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun u _ => Fintype.sum_bool _
    have hAM : ‖A - M‖ ≤ Real.sqrt (∑ u : BitString n,
        (branchingTreeAmp c₁ s₁ n u - branchingTreeAmp c₂ s₂ n u) ^ 2) := by
      rw [hnorm, hsnoc]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ => ?_)
      simp only [A, M, branchingTreeAmp, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
        Bool.false_eq_true]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [branchingTreeAmp]
      · rw [show (branchingTreeAmp c₁ s₁ n u * s₁ n u - branchingTreeAmp c₂ s₂ n u * s₁ n u) ^ 2 +
            (branchingTreeAmp c₁ s₁ n u * c₁ n u - branchingTreeAmp c₂ s₂ n u * c₁ n u) ^ 2 =
          (branchingTreeAmp c₁ s₁ n u - branchingTreeAmp c₂ s₂ n u) ^ 2 *
            (c₁ n u ^ 2 + s₁ n u ^ 2) from by ring]
        exact mul_le_of_le_one_right (sq_nonneg _) (hunit n hn (Nat.lt_succ_self n) u)
    have hMB : ‖M - B‖ = Real.sqrt (∑ u : BitString n,
        branchingTreeAmp c₂ s₂ n u ^ 2 * ((c₁ n u - c₂ n u) ^ 2 + (s₁ n u - s₂ n u) ^ 2)) := by
      rw [hnorm, hsnoc]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun u _ => ?_)
      simp only [M, B, branchingTreeAmp, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
        Bool.false_eq_true]
      ring
    rw [Finset.sum_range_succ, ← hnorm A B]
    exact (norm_sub_le_norm_sub_add_norm_sub A M B).trans
      (add_le_add (hAM.trans (ih (Nat.le_of_succ_le hd) fun j hj0 hj =>
        hunit j hj0 (Nat.lt_succ_of_lt hj))) hMB.le)

end Cslib.Quantum

end -- close `public section`

/-! ### 3. Concrete non-vacuous witnesses -/

namespace Cslib.Quantum

/-- Exact 2-qubit controlled `R_y(π)` witness: `ctrlRotYCodes 0 1 1 1` is well formed with 4 gates,
leaves `|0, 0⟩` fixed, and rotates `|1, 0⟩` to `|1, 1⟩` (since `cos(π/2) = 0, sin(π/2) = 1`). -/
private example :
    (∀ g ∈ ctrlRotYCodes 0 1 1 1, g.WellFormed 2) ∧
    (ctrlRotYCodes 0 1 1 1).length = 4 ∧
    Circuit.eval (Circuit.ofDyadicCodes 2 (ctrlRotYCodes 0 1 1 1)) (ket ![false, false]) =
      ket ![false, false] ∧
    Circuit.eval (Circuit.ofDyadicCodes 2 (ctrlRotYCodes 0 1 1 1)) (ket ![true, false]) =
      ket ![true, true] := by
  refine ⟨wellFormed_ctrlRotYCodes (by omega) (by omega) (by omega), length_ctrlRotYCodes ..,
    ?_, ?_⟩
  · rw [eval_ctrlRotYCodes_ket (W := 2) (by omega) (by omega) (by omega),
      show (![false, false] : Fin 2 → Bool) ⟨0, by omega⟩ = false from rfl]
    simp
  · rw [eval_ctrlRotYCodes_ket (W := 2) (by omega) (by omega) (by omega),
      show (![true, false] : Fin 2 → Bool) ⟨0, by omega⟩ = true from rfl,
      ite_eq_left rfl, eval_rotY_wire1_ket_false ⟨1, by omega⟩ _ rfl]
    have hang : dyadicAngle 1 1 / 2 = Real.pi / 2 := by
      simp only [dyadicAngle, Int.cast_one, mul_one, pow_one]
      ring
    have hupd : Function.update ![true, false] ⟨1, by omega⟩ true = ![true, true] := by
      funext i
      fin_cases i <;> rfl
    rw [hang, Real.cos_pi_div_two, Real.sin_pi_div_two, hupd]
    simp

/-- Exact 3-qubit register-controlled `R_y` witness (`k = 2, logDen = 2`): with LSB-first angle
register `[false, true]` (value `2`, angle `2π · 2 / 4 = π`) on wires `1, 2` and target wire `0`
initialized to `|0⟩`, `regCtrlRotYCodes 1 2 0 2` (8 gates) maps `|0, 0, 1⟩` to `|1, 0, 1⟩`. -/
private example :
    (∀ g ∈ regCtrlRotYCodes 1 2 0 2, g.WellFormed 3) ∧
    (regCtrlRotYCodes 1 2 0 2).length = 8 ∧
    Circuit.eval (Circuit.ofDyadicCodes 3 (regCtrlRotYCodes 1 2 0 2))
        (ket ![false, false, true]) =
      ket ![true, false, true] := by
  refine ⟨wellFormed_regCtrlRotYCodes (by omega) (by omega) (Or.inl (by omega)),
    length_regCtrlRotYCodes .., ?_⟩
  rw [eval_regCtrlRotYCodes_ket (by omega) (by omega) (Or.inl (by omega)) (by omega),
    eval_rotY_wire1_ket_false ⟨0, by omega⟩ _ rfl]
  have hval : (BitString.equivFin 2
      (fun r : Fin 2 => (![false, false, true] : Fin 3 → Bool) ⟨1 + r.val, by omega⟩) : ℕ) = 2 := by
    decide
  have hang : dyadicAngle ((2 : ℕ) : ℤ) 2 / 2 = Real.pi / 2 := by
    simp only [dyadicAngle]
    ring
  have hupd : Function.update ![false, false, true] ⟨0, by omega⟩ true = ![true, false, true] := by
    funext i
    fin_cases i <;> rfl
  rw [hval, hang, Real.cos_pi_div_two, Real.sin_pi_div_two, hupd]
  simp

/-- Sharp `k = logDen + 1` boundary witness (`k = 1, logDen = 0`): `regCtrlRotYCodes 1 1 0 0`
rotates wire `0` by `R_y(2π) = -I` when control wire `1` is `true`, mapping `|0, 1⟩` to
`-|0, 1⟩`. -/
private example :
    (∀ g ∈ regCtrlRotYCodes 1 1 0 0, g.WellFormed 2) ∧
    (regCtrlRotYCodes 1 1 0 0).length = 4 ∧
    Circuit.eval (Circuit.ofDyadicCodes 2 (regCtrlRotYCodes 1 1 0 0)) (ket ![false, true]) =
      (-1 : ℂ) • ket ![false, true] := by
  refine ⟨wellFormed_regCtrlRotYCodes (by omega) (by omega) (Or.inl (by omega)),
    length_regCtrlRotYCodes .., ?_⟩
  rw [eval_regCtrlRotYCodes_ket (by omega) (by omega) (Or.inl (by omega)) (by omega),
    eval_rotY_wire1_ket_false ⟨0, by omega⟩ _ rfl]
  have hval : (BitString.equivFin 1
      (fun r : Fin 1 => (![false, true] : Fin 2 → Bool) ⟨1 + r.val, by omega⟩) : ℕ) = 1 := by
    decide
  have hang : dyadicAngle ((1 : ℕ) : ℤ) 0 / 2 = Real.pi := by
    simp only [dyadicAngle]
    ring
  rw [hval, hang, Real.cos_pi, Real.sin_pi]
  simp

/-- End-to-end 1-level `groverRudolphCodes` witness (`d = 1, k = 2, logDen = 2`): a 1-gate NOT
oracle on wire `2` computes angle value `2` (`R_y(π)`), rotates state wire `0` from `|0⟩` to `|1⟩`,
and uncomputes the angle register cleanly back to `|0, 0⟩` in `10` gates. -/
private example :
    let oracles : ℕ → List GateCode := fun _ => [⟨false, 2, []⟩]
    (∀ g ∈ groverRudolphCodes 1 2 2 oracles, g.WellFormed 3) ∧
    (groverRudolphCodes 1 2 2 oracles).length = 10 ∧
    Circuit.run (Circuit.ofDyadicCodes 3 (groverRudolphCodes 1 2 2 oracles)) (inputState 3 []) =
      ket (inputState 3 [true]) := by
  intro oracles
  have hcls : ∀ j < 1, GateCode.IsClassical 3 (oracles j) := fun _ _ =>
    GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]⟩, fun _ h => by simp at h⟩
  refine ⟨wellFormed_groverRudolphCodes (by omega) fun j hj g hg => (hcls j hj g hg).2, ?_, ?_⟩
  · rw [length_groverRudolphCodes]
    simp [oracles]
  · let ang : (j : ℕ) → BitString j → BitString 2 := fun _ _ => ![false, true]
    have horacles : ∀ j (hj : j < 1) (x : BitString 1) (y : BitString 2),
        (Circuit.ofCodes 3 (oracles j)).eval
          (ket (inputState 3 (List.ofFn x ++ List.ofFn y))) =
        ket (inputState 3 (List.ofFn x ++
          List.ofFn (y + ang j (fun i : Fin j => x ⟨i.val, by omega⟩)))) := fun j hj x y => by
      rw [Circuit.eval_ofCodes_ket (hcls j hj)]
      congr 1
      funext p
      fin_cases p
      · simp [oracles, GateCode.classicalStep, inputState]
      · simp only [oracles, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.classicalStep, show 2 < 3 by omega, ↓reduceDIte, List.all_nil, inputState,
          List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero, Pi.add_apply, ang, Matrix.cons_val_zero]
        cases y 0 <;> rfl
      · suffices y 1 = !y 1 + true by
          simpa [oracles, GateCode.classicalStep, inputState, ang,
            Matrix.vecHead, Matrix.vecTail] using this
        cases y 1 <;> rfl
    rw [run_groverRudolphCodes (by omega) (by omega) horacles]
    have hval : (BitString.equivFin 2 (![false, true] : BitString 2) : ℕ) = 2 := by decide
    have hang : dyadicAngle ((2 : ℕ) : ℤ) 2 / 2 = Real.pi / 2 := by
      simp only [dyadicAngle]
      ring
    have hu (b : Bool) : (Equiv.funUnique (Fin 1) Bool).symm b 0 = b := rfl
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp only [branchingTreeAmp, ang, hval, hang, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_mul, Fin.last_zero, List.ofFn_succ, List.ofFn_zero, hu, ↓reduceIte, Bool.false_eq_true,
      Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, add_zero]

/-- Sharp `k = logDen + 1` end-to-end `groverRudolphCodes` witness (`d = 1, k = 1, logDen = 0`):
a 1-gate NOT oracle on wire `1` computes angle `1` (`R_y(2π) = -I`), flipping the phase of `|0⟩`
and uncomputing wire `1` back to `|0⟩` in `6` gates. -/
private example :
    let oracles : ℕ → List GateCode := fun _ => [⟨false, 1, []⟩]
    (∀ g ∈ groverRudolphCodes 1 1 0 oracles, g.WellFormed 2) ∧
    (groverRudolphCodes 1 1 0 oracles).length = 6 ∧
    Circuit.run (Circuit.ofDyadicCodes 2 (groverRudolphCodes 1 1 0 oracles)) (inputState 2 []) =
      (-1 : ℂ) • ket (inputState 2 [false]) := by
  intro oracles
  have hcls : ∀ j < 1, GateCode.IsClassical 2 (oracles j) := fun _ _ =>
    GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]⟩, fun _ h => by simp at h⟩
  refine ⟨wellFormed_groverRudolphCodes (by omega) fun j hj g hg => (hcls j hj g hg).2, ?_, ?_⟩
  · rw [length_groverRudolphCodes]
    simp [oracles]
  · let ang : (j : ℕ) → BitString j → BitString 1 := fun _ _ => ![true]
    have horacles : ∀ j (hj : j < 1) (x : BitString 1) (y : BitString 1),
        (Circuit.ofCodes 2 (oracles j)).eval
          (ket (inputState 2 (List.ofFn x ++ List.ofFn y))) =
        ket (inputState 2 (List.ofFn x ++
          List.ofFn (y + ang j (fun i : Fin j => x ⟨i.val, by omega⟩)))) := fun j hj x y => by
      rw [Circuit.eval_ofCodes_ket (hcls j hj)]
      congr 1
      funext p
      fin_cases p
      · simp [oracles, GateCode.classicalStep, inputState]
      · suffices y 0 = !y 0 + true by
          simpa [oracles, GateCode.classicalStep, inputState, ang,
            Matrix.vecHead, Matrix.vecTail] using this
        cases y 0 <;> rfl
    rw [run_groverRudolphCodes (by omega) le_rfl horacles]
    have hval : (BitString.equivFin 1 (![true] : BitString 1) : ℕ) = 1 := by decide
    have hang : dyadicAngle ((1 : ℕ) : ℤ) 0 / 2 = Real.pi := by
      simp only [dyadicAngle]
      ring
    have hu (b : Bool) : (Equiv.funUnique (Fin 1) Bool).symm b 0 = b := rfl
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp only [branchingTreeAmp, ang, hval, hang, Real.cos_pi, Real.sin_pi,
      one_mul, Fin.last_zero, List.ofFn_succ, List.ofFn_zero, hu, ↓reduceIte, Bool.false_eq_true,
      Complex.ofReal_zero, zero_smul, Complex.ofReal_neg, Complex.ofReal_one, zero_add]

/-- Concrete 1-level `norm_branchingTreeState_sub_le` perturbation witness: comparing `(1, 0)`
against `(0, 1)` on 1 qubit bounds `‖|0⟩ - |1⟩‖ ≤ √2`. -/
private example :
    let c₁ : (j : ℕ) → BitString j → ℝ := fun _ _ => 1
    let s₁ : (j : ℕ) → BitString j → ℝ := fun _ _ => 0
    let c₂ : (j : ℕ) → BitString j → ℝ := fun _ _ => 0
    let s₂ : (j : ℕ) → BitString j → ℝ := fun _ _ => 1
    ‖(∑ x : BitString 1,
        (branchingTreeAmp c₁ s₁ 1 x : ℂ) • ket (inputState 1 (List.ofFn x))) -
      (∑ x : BitString 1,
        (branchingTreeAmp c₂ s₂ 1 x : ℂ) • ket (inputState 1 (List.ofFn x)))‖ ≤ Real.sqrt 2 := by
  intro c₁ s₁ c₂ s₂
  have hle := norm_branchingTreeState_sub_le (W := 1) (d := 1) le_rfl c₁ s₁ c₂ s₂
    (fun _ h0 h1 _ => by omega)
  simpa [Finset.range_one, branchingTreeAmp, c₁, s₁, c₂, s₂, one_add_one_eq_two] using hle

end Cslib.Quantum
