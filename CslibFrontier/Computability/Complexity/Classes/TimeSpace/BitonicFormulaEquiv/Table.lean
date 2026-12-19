/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicCNF

/-!
# Finite transition lookup table `LinTable.ofNTM`

Constructs `LinTable.ofNTM` for any finite `MultiTapeNTM k Bool State` together with its
projection equations `ofNTM_k`, `ofNTM_numTr`, `ofNTM_c₁`, and `ofNTM_c₂`.

## Main definitions

* `Cslib.Complexity.TimeSpace.LinTable.ofNTM`: finite Boolean transition lookup table of a
  `MultiTapeNTM`.
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau

/-- Build the finite transition lookup table `LinTable` for a fixed `MultiTapeNTM`. -/
@[expose] def LinTable.ofNTM {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : LinTable :=
  let hN : 0 < N :=
    (e ⟨none, none, fun _ => none, ⟨0, fun _ => (none, 0), none, none⟩,
      ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩).pos
  let signCode : SignType → ℕ
    | .neg => 0
    | .zero => 1
    | .pos => 2
  let optBits : Option Bool → Bool × Bool
    | none => (false, false)
    | some false => (true, false)
    | some true => (true, true)
  let pack2 {A B : ℕ} (hB : 0 < B) (f : Fin A → Fin B → Bool) : List Bool :=
    List.ofFn fun idx : Fin (A * B) =>
      f ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm A B ▸ idx.isLt)⟩
        ⟨idx.val % B, Nat.mod_lt _ hB⟩
  let pack3 {A B C : ℕ} (hB : 0 < B) (hC : 0 < C)
      (f : Fin A → Fin B → Fin C → Bool) : List Bool :=
    List.ofFn fun idx : Fin (A * B * C) =>
      let q := idx.val / C
      let hq : q < A * B := Nat.div_lt_of_lt_mul (mul_comm (A * B) C ▸ idx.isLt)
      f ⟨q / B, Nat.div_lt_of_lt_mul (mul_comm A B ▸ hq)⟩
        ⟨q % B, Nat.mod_lt _ hB⟩
        ⟨idx.val % C, Nat.mod_lt _ hC⟩
  { k := k
    numTr := N
    initOk := List.ofFn fun a : Fin N => decide ((e.symm a).curState = some ntm.q₀)
    acceptOk := List.ofFn fun a : Fin N => decide ((e.symm a).curState = none)
    stepStateOk := pack2 hN fun a b => decide ((e.symm b).curState = (e.symm a).action.state)
    outStepOk := pack3 hN (by omega) fun v a v' =>
      decide (v' = outViewStep v (e.symm a).action.output)
    inDirOk := pack2 (by omega) fun a (d : Fin 3) =>
      decide (signCode (e.symm a).action.inputTape = d.val)
    wkDirOk := pack3 hN (by omega) fun j a (d : Fin 3) =>
      decide (signCode ((e.symm a).action.workTapes j).2 = d.val)
    wkRead0 := pack2 hN fun j a => (optBits ((e.symm a).workSyms j)).1
    wkRead1 := pack2 hN fun j a => (optBits ((e.symm a).workSyms j)).2
    wkWrite0 := pack2 hN fun j a => (optBits ((e.symm a).writtenSym j)).1
    wkWrite1 := pack2 hN fun j a => (optBits ((e.symm a).writtenSym j)).2
    c₁ := c₁
    c₂ := c₂
    inRead0 := List.ofFn fun a : Fin N => (optBits (e.symm a).inSym).1
    inRead1 := List.ofFn fun a : Fin N => (optBits (e.symm a).inSym).2 }

namespace LinTable

section

variable {k : ℕ} {State : Type*} [DecidableEq State]
  (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ) (e : ValidTrans ntm ≃ Fin N)

/-- Work-tape count of `LinTable.ofNTM`. -/
@[simp] theorem ofNTM_k : (ofNTM ntm c₁ c₂ N e).k = k := by rfl

/-- Transition count of `LinTable.ofNTM`. -/
@[simp] theorem ofNTM_numTr : (ofNTM ntm c₁ c₂ N e).numTr = N := by rfl

/-- Multiplicative linear-time constant of `LinTable.ofNTM`. -/
@[simp] theorem ofNTM_c₁ : (ofNTM ntm c₁ c₂ N e).c₁ = c₁ := by rfl

/-- Additive linear-time constant of `LinTable.ofNTM`. -/
@[simp] theorem ofNTM_c₂ : (ofNTM ntm c₁ c₂ N e).c₂ = c₂ := by rfl

end

end LinTable

end Cslib.Complexity.TimeSpace
