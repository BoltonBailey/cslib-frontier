/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.Algebra
public import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Modular.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division-free Berkowitz determinant circuit compiler and linear-space certificates

Compiles Berkowitz's Toeplitz product over `ZMod (2 ^ W)` into typed De Morgan circuits via
`Cslib.Circuits.Boolean.Modular`, `Circuit.appendFamily`, `Circuit.stepChain`, and
`Circuit.balanced`, with exact evaluation, size/depth bounds, and `Circuit.LinearSpaceCodeOn`
[Berkowitz1984].
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Circuit Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Modular `ZMod (2 ^ W)` decoders -/

private def decodeZModVec (m W : ℕ) (v : BitString (m * W)) : Fin m → ZMod (2 ^ W) :=
  fun c => ((BitString.equivFin W (BitString.block v c) : ℕ) : ZMod (2 ^ W))

private def decodeZModMat (m W : ℕ) (x : BitString (m * m * W)) :
    Matrix (Fin m) (Fin m) (ZMod (2 ^ W)) :=
  Matrix.of fun r c =>
    ((BitString.equivFin W (BitString.block x (finProdFinEquiv (r, c))) : ℕ) : ZMod (2 ^ W))

@[local simp] private theorem equivFin_zmod_false (W : ℕ) :
    ((BitString.equivFin W (fun _ => false) : ℕ) : ZMod (2 ^ W)) = 0 := by
  simp [BitString.val_equivFin_false]

private theorem block_zmod_ite {W : ℕ} {P : Prop} [Decidable P] (v : BitString W)
    {w : BitString W} (hw : ∀ l, w l = if P then v l else false) :
    ((BitString.equivFin W w : ℕ) : ZMod (2 ^ W)) =
      if P then ((BitString.equivFin W v : ℕ) : ZMod (2 ^ W)) else 0 := by
  rw [show w = fun l => if P then v l else false from funext hw]
  split_ifs <;> simp

private theorem decodeZModMat_eval_matMul {m W : ℕ} (a b : BitString (m * m * W)) :
    decodeZModMat m W ((Modular.matMul m W).eval interpretation (Fin.append a b)) =
      decodeZModMat m W a * decodeZModMat m W b :=
  Matrix.ext fun _ _ => by
    simp only [decodeZModMat, Matrix.of_apply, Matrix.mul_apply, Modular.val_block_eval_matMul,
      ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

private theorem decodeZModVec_eval_vecMatMul {m W : ℕ} (v : BitString (m * W))
    (M : BitString (m * m * W)) (c : Fin m) :
    decodeZModVec m W ((Modular.vecMatMul m W).eval interpretation (Fin.append v M)) c =
      ∑ k : Fin m, decodeZModVec m W v k * decodeZModMat m W M k c := by
  simp only [decodeZModVec, decodeZModMat, Matrix.of_apply, Modular.val_block_eval_vecMatMul,
    ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

private theorem zmod_eval_dotProduct {m W : ℕ} (a b : BitString (m * W)) :
    ((BitString.equivFin W ((Modular.dotProduct m W).eval interpretation (Fin.append a b)) : ℕ) :
        ZMod (2 ^ W)) =
      ∑ k : Fin m, decodeZModVec m W a k * decodeZModVec m W b k := by
  simp only [decodeZModVec, Modular.val_eval_dotProduct, ZMod.natCast_mod, Nat.cast_sum,
    Nat.cast_mul]

private theorem zmod_eval_negWord {W : ℕ} (a : BitString W) :
    ((BitString.equivFin W ((Modular.negWord W).eval interpretation a) : ℕ) : ZMod (2 ^ W)) =
      -((BitString.equivFin W a : ℕ) : ZMod (2 ^ W)) := by
  rw [Modular.val_eval_negWord, ZMod.natCast_mod,
    Nat.cast_sub (BitString.equivFin W a).isLt.le, ZMod.natCast_self, zero_sub]

private def idMatCircuit (m W inLen : ℕ) : Circuit signature inLen (m * m * W) :=
  (Circuit.wiring signature (Modular.idMatSel m W)).comp (zeroOne inLen)

private theorem decodeZModMat_idMat {m W : ℕ} (hW : 1 ≤ W) :
    decodeZModMat m W (![false, true] ∘ Modular.idMatSel m W) = 1 :=
  Matrix.ext fun _ _ => by
    simp only [decodeZModMat, Matrix.of_apply, Modular.val_block_idMat hW, Matrix.one_apply]
    split_ifs <;> simp

@[circuit_bound] private theorem depth_negWord_le_size (W : ℕ) :
    (Modular.negWord W).depth ≤ 2 * Nat.size W + 9 := by
  have h := Modular.depth_negWord_le W
  rw [Nat.clog_two_eq_size_pred (W + 1), Nat.add_sub_cancel] at h
  omega

/-! ### Typed Berkowitz circuit: binary exponentiation, Toeplitz matrices, balanced product -/

private abbrev berkBinPowStep (n W m s : ℕ) :
    Circuit signature (2 + (n * W + n * n * W)) (2 + (n * W + n * n * W)) :=
  Modular.binPowStep n W (n * W) (Modular.vecMatMul n W) m s

private theorem eval_stepChain_berkBinPowStep {n W m : ℕ} (hW : 1 ≤ W)
    (v₀ : BitString (n * W)) (P₀ : BitString (n * n * W)) :
    ∀ s, ∃ v P,
      (Circuit.stepChain (berkBinPowStep n W m) s).eval interpretation
          (Fin.append ![false, true] (Fin.append v₀ P₀)) =
        Fin.append ![false, true] (Fin.append v P) ∧
      (∀ c : Fin n, decodeZModVec n W v c =
        ∑ i : Fin n, decodeZModVec n W v₀ i * ((decodeZModMat n W P₀) ^ (m % 2 ^ s)) i c) ∧
      decodeZModMat n W P = (decodeZModMat n W P₀) ^ (2 ^ s) := fun s => by
  induction s with
  | zero => exact ⟨v₀, P₀, by simp, fun _ => by simp [Nat.mod_one, Matrix.one_apply], by simp⟩
  | succ s ih =>
    obtain ⟨v, P, heq, hv, hP⟩ := ih
    rw [eval_stepChain_succ, heq, Modular.eval_binPowStep]
    have hM : decodeZModMat n W
        (if m / 2 ^ s % 2 = 1 then P else ![false, true] ∘ Modular.idMatSel n W) =
        (decodeZModMat n W P₀) ^ ((m / 2 ^ s % 2) * 2 ^ s) := by
      have := Nat.mod_lt (m / 2 ^ s) two_pos
      by_cases h1 : m / 2 ^ s % 2 = 1
      · simp [h1, hP]
      · simp [show m / 2 ^ s % 2 = 0 by omega, decodeZModMat_idMat hW]
    refine ⟨_, _, rfl, fun c => ?_, by
      rw [decodeZModMat_eval_matMul, hP, ← pow_add, pow_succ, Nat.mul_two]⟩
    rw [decodeZModVec_eval_vecMatMul]
    simp_rw [hv, hM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ s), pow_add, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

private def berkBinPowInitSel (n W : ℕ) (k : Fin n) :
    Fin (2 + (n * W + n * n * W)) → Fin (2 + (n * n * W + n * W)) :=
  Fin.addCases (fun b => Fin.castAdd (n * n * W + n * W) b)
    (Fin.addCases
      (fun t =>
        let jl := finProdFinEquiv.symm t
        if k.val < jl.1.val then
          Fin.natAdd 2 (Fin.castAdd (n * W) (finProdFinEquiv (finProdFinEquiv (k, jl.1), jl.2)))
        else Fin.castAdd (n * n * W + n * W) (0 : Fin 2))
      (fun t =>
        let uv := finProdFinEquiv.symm (finProdFinEquiv.symm t).1
        if k.val < uv.1.val ∧ k.val < uv.2.val then Fin.natAdd 2 (Fin.castAdd (n * W) t)
        else Fin.castAdd (n * n * W + n * W) (0 : Fin 2)))

private def berkNegColSel (n W : ℕ) (k : Fin n) :
    Fin (n * W) → Fin (2 + (n * n * W + n * W)) := fun t =>
  if k.val < (finProdFinEquiv.symm t).1.val then Fin.natAdd 2 (Fin.natAdd (n * n * W) t)
  else Fin.castAdd (n * n * W + n * W) (0 : Fin 2)

private def berkCoeffCircuit (n W : ℕ) (k m : Fin n) :
    Circuit signature (2 + (n * n * W + n * W)) W :=
  (Modular.dotProduct n W).comp
    (((Circuit.wiring signature fun t : Fin (n * W) =>
          Fin.natAdd 2 (Fin.castAdd (n * n * W) t)).comp
        ((Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).comp
          (Circuit.wiring signature (berkBinPowInitSel n W k)))).append
      (Circuit.wiring signature (berkNegColSel n W k)))

private theorem size_berkCoeffCircuit (n W : ℕ) (k m : Fin n) :
    (berkCoeffCircuit n W k m).size =
      Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
        (Modular.dotProduct n W).size := by
  simp only [berkCoeffCircuit, size_comp, size_append, size_wiring, Nat.zero_add,
    size_stepChain _ (fun s _ => Modular.size_binPowStep ..), Nat.add_comm]

private theorem depth_berkCoeffCircuit_le (n W : ℕ) (k m : Fin n) :
    (berkCoeffCircuit n W k m).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) := by
  set D := 12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8
  have hchain : (Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).depth ≤
      Nat.size n * D :=
    depth_stepChain_le _ fun s _ =>
      Modular.depth_binPowStep_le _ m.val s (Modular.depth_vecMatMul_le n W)
        (Modular.depth_matMul_le n W) (by omega)
  have hdot : (Modular.dotProduct n W).depth ≤ D := Modular.depth_dotProduct_le n W
  have hbound : (berkCoeffCircuit n W k m).depth ≤ D + max (Nat.size n * D) 0 := by
    circuit_bound [berkCoeffCircuit]
  rw [Nat.succ_mul]
  omega

private theorem eval_berkCoeffCircuit {n W : ℕ} (hW : 1 ≤ W) (k m : Fin n)
    (x : BitString (n * n * W)) (negCol : BitString (n * W))
    (hnegCol : ∀ j : Fin n, decodeZModVec n W negCol j = -decodeZModMat n W x j k) :
    ((BitString.equivFin W ((berkCoeffCircuit n W k m).eval interpretation
        (Fin.append ![false, true] (Fin.append x negCol))) : ℕ) : ZMod (2 ^ W)) =
      berkowitzCoeff (decodeZModMat n W x) k (m.val + 2) := by
  set A := decodeZModMat n W x
  set prep : BitString (2 + (n * n * W + n * W)) := Fin.append ![false, true] (Fin.append x negCol)
  let v₀ : BitString (n * W) := fun t =>
    let jl := finProdFinEquiv.symm t
    if k.val < jl.1.val then x (finProdFinEquiv (finProdFinEquiv (k, jl.1), jl.2)) else false
  let P₀ : BitString (n * n * W) := fun t =>
    let uv := finProdFinEquiv.symm (finProdFinEquiv.symm t).1
    if k.val < uv.1.val ∧ k.val < uv.2.val then x t else false
  have hinit : prep ∘ berkBinPowInitSel n W k = Fin.append ![false, true] (Fin.append v₀ P₀) :=
    funext <| Fin.addCases (fun _ => by simp [berkBinPowInitSel, prep])
      (Fin.addCases
        (fun _ => by
          simp only [Function.comp_apply, berkBinPowInitSel, Fin.addCases_right, Fin.addCases_left,
            Fin.append_right, Fin.append_left, v₀, prep]
          split_ifs <;> simp [-Fin.natAdd_eq_addNat])
        (fun _ => by
          simp only [Function.comp_apply, berkBinPowInitSel, Fin.addCases_right, Fin.append_right,
            P₀, prep]
          split_ifs <;> simp [-Fin.natAdd_eq_addNat]))
  obtain ⟨v, P, hstep, hv, _⟩ := eval_stepChain_berkBinPowStep (m := m.val) hW v₀ P₀ (Nat.size n)
  have hmod : m.val % 2 ^ Nat.size n = m.val :=
    Nat.mod_eq_of_lt (m.isLt.trans (Nat.lt_size_self n))
  have hv₀ (i : Fin n) : decodeZModVec n W v₀ i = if k.val < i.val then A k i else 0 :=
    block_zmod_ite _ fun _ => by simp only [BitString.block_apply, v₀, Equiv.symm_apply_apply]
  have hP₀ : decodeZModMat n W P₀ = subMatPad A k := Matrix.ext fun u r => by
    rw [subMatPad_apply]
    exact block_zmod_ite _ fun _ => by simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply]
  have hnc (j : Fin n) :
      decodeZModVec n W (prep ∘ berkNegColSel n W k) j = if k.val < j.val then -A j k else 0 := by
    rw [← hnegCol j]
    exact block_zmod_ite _ fun _ => by
      simp only [BitString.block_apply, Function.comp_apply, berkNegColSel,
        Equiv.symm_apply_apply, prep]
      split_ifs <;> simp [-Fin.natAdd_eq_addNat]
  simp only [berkCoeffCircuit, Circuit.eval_comp, eval_append, eval_wiring, hinit, hstep]
  rw [show (Fin.append ![false, true] (Fin.append v P) ∘
        fun t : Fin (n * W) => Fin.natAdd 2 (Fin.castAdd (n * n * W) t)) = v from
      funext fun _ => by simp [-Fin.natAdd_eq_addNat],
    zmod_eval_dotProduct]
  simp_rw [hv, hmod, hv₀, hP₀, hnc]
  simpa only [Matrix.mul_apply, Matrix.of_apply] using subMatPad_pow_mul A k m.val

private def negColCircuit (n W : ℕ) (k : Fin n) : Circuit signature (n * n * W) (n * W) :=
  Circuit.appendFamily fun j : Fin n =>
    (Modular.negWord W).comp
      (Circuit.wiring signature fun l : Fin W => finProdFinEquiv (finProdFinEquiv (j, k), l))

private def berkPrep (n W : ℕ) (k : Fin n) :
    Circuit signature (n * n * W) (2 + (n * n * W + n * W)) :=
  (zeroOne _).append ((Circuit.id signature (n * n * W)).append (negColCircuit n W k))

private def berkToeplitzSel (n W : ℕ) (k : Fin n) :
    Fin ((n + 1) * (n + 1) * W) → Fin ((2 + (n * n * W + n * W)) + n * W) := fun idx =>
  let ijl := finProdFinEquiv.symm idx
  let ij := finProdFinEquiv.symm ijl.1
  let i := ij.1.val
  let j := ij.2.val
  let l := ijl.2
  if h : j ≤ i ∧ i ≤ n - k.val ∧ j < n - k.val then
    if i = j then
      Fin.castAdd (n * W) (Fin.castAdd (n * n * W + n * W) (if l.val = 0 then (1 : Fin 2) else 0))
    else if i - j = 1 then
      Fin.castAdd (n * W) (Fin.natAdd 2 (Fin.natAdd (n * n * W) (finProdFinEquiv (k, l))))
    else
      Fin.natAdd (2 + (n * n * W + n * W)) (finProdFinEquiv (⟨i - j - 2, by omega⟩, l))
  else Fin.castAdd (n * W) (Fin.castAdd (n * n * W + n * W) (0 : Fin 2))

private def berkMatCircuit (n W : ℕ) (k : Fin n) :
    Circuit signature (n * n * W) ((n + 1) * (n + 1) * W) :=
  ((Circuit.wiring signature (berkToeplitzSel n W k)).comp
    ((Circuit.id signature (2 + (n * n * W + n * W))).append
      (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m))).comp
    (berkPrep n W k)

private def berkMatSize (n W : ℕ) : ℕ :=
  2 + n * (Modular.negWord W).size +
    n * (Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
      (Modular.dotProduct n W).size)

private theorem size_berkMatCircuit (n W : ℕ) (k : Fin n) :
    (berkMatCircuit n W k).size = berkMatSize n W := by
  have hneg : (negColCircuit n W k).size = n * (Modular.negWord W).size :=
    size_appendFamily_uniform _ fun _ => by simp
  have hcoeff : (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m).size =
      n * (Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
        (Modular.dotProduct n W).size) :=
    size_appendFamily_uniform _ fun m => size_berkCoeffCircuit n W k m
  simp only [berkMatCircuit, berkPrep, berkMatSize, size_comp, size_append, size_wiring,
    Circuit.id, size_zeroOne, hneg, hcoeff]
  omega

private theorem depth_berkMatCircuit_le (n W : ℕ) (k : Fin n) :
    (berkMatCircuit n W k).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) +
        2 * Nat.size W + 10 := by
  have hneg : (negColCircuit n W k).depth ≤ 2 * Nat.size W + 9 :=
    depth_appendFamily_le _ fun _ => by circuit_bound
  have hcoeff : (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) :=
    depth_appendFamily_le _ fun m => depth_berkCoeffCircuit_le n W k m
  circuit_bound [berkMatCircuit, berkPrep, Circuit.id]

private theorem eval_berkMatCircuit {n W : ℕ} (hW : 1 ≤ W) (k : Fin n) (x : BitString (n * n * W)) :
    decodeZModMat (n + 1) W ((berkMatCircuit n W k).eval interpretation x) =
      berkowitzMatrix (decodeZModMat n W x) k := by
  set A := decodeZModMat n W x
  let negCol : BitString (n * W) := (negColCircuit n W k).eval interpretation x
  have hnegCol (j : Fin n) : decodeZModVec n W negCol j = -A j k := by
    simp only [decodeZModVec, negCol, negColCircuit, block_eval_appendFamily, Circuit.eval_comp,
      eval_wiring, zmod_eval_negWord, A, decodeZModMat, Matrix.of_apply]
    rfl
  let prep : BitString (2 + (n * n * W + n * W)) := Fin.append ![false, true] (Fin.append x negCol)
  let coeffs : BitString (n * W) :=
    (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m).eval interpretation prep
  have heval_mat : (berkMatCircuit n W k).eval interpretation x =
      Fin.append prep coeffs ∘ berkToeplitzSel n W k := by
    simp only [berkMatCircuit, berkPrep, Circuit.eval_comp, eval_wiring, eval_append, eval_zeroOne,
      Circuit.id, prep, negCol, coeffs]
    rfl
  refine Matrix.ext fun i j => ?_
  rw [heval_mat]
  simp only [decodeZModMat, berkowitzMatrix_apply, Matrix.of_apply]
  by_cases hcond : j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val
  · rw [ite_eq_left hcond]
    by_cases hij : i.val = j.val
    · rw [show BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
          (finProdFinEquiv (i, j)) = fun l : Fin W => decide (l.val = 0) from funext fun l => by
            simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
              Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_left hij, Fin.append_left, prep]
            by_cases hl : l.val = 0 <;> simp [hl],
        show i.val - j.val = 0 by omega, berkowitzCoeff_zero, equivFin_one_zmod hW]
    · by_cases h1 : i.val - j.val = 1
      · rw [show BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
            (finProdFinEquiv (i, j)) = BitString.block negCol k from funext fun _ => by
              simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
                Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_right hij, ite_eq_left h1,
                Fin.append_left, Fin.append_right, prep],
          h1, berkowitzCoeff_one]
        exact hnegCol k
      · have hlt : i.val - j.val - 2 < n := by omega
        rw [show BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
            (finProdFinEquiv (i, j)) =
            (berkCoeffCircuit n W k ⟨i.val - j.val - 2, hlt⟩).eval interpretation prep from
            funext fun l => by
              simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
                Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_right hij, ite_eq_right h1,
                Fin.append_right, coeffs]
              exact congrFun
                (block_eval_appendFamily interpretation _ prep ⟨i.val - j.val - 2, hlt⟩) l,
          eval_berkCoeffCircuit hW k ⟨i.val - j.val - 2, hlt⟩ x negCol hnegCol]
        exact congrArg (berkowitzCoeff A k) (by
          dsimp only
          omega)
  · rw [ite_eq_right hcond, show BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
        (finProdFinEquiv (i, j)) = fun _ : Fin W => false from funext fun _ => by
          simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
            Equiv.symm_apply_apply, dite_eq_right hcond, Fin.append_left, prep,
            Matrix.cons_val_zero],
      equivFin_zmod_false]

private def berkProdCircuit (n W : ℕ) : Circuit signature (n * n * W) ((n + 1) * (n + 1) * W) :=
  Circuit.balanced (Modular.matMul (n + 1) W)
    (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))

private def berkEntrySel (n W : ℕ) : Fin W → Fin ((n + 1) * (n + 1) * W) := fun l =>
  finProdFinEquiv (finProdFinEquiv (⟨n, Nat.lt_succ_self n⟩, (0 : Fin (n + 1))), l)

/-- Core Berkowitz determinant circuit taking an `n × n` matrix of `W`-bit unsigned words and
outputting the `W`-bit two's-complement word equal to `A.det` in `ZMod (2 ^ W)`. -/
def berkCore (n W : ℕ) : Circuit signature (n * n * W) W :=
  let entry := (Circuit.wiring signature (berkEntrySel n W)).comp (berkProdCircuit n W)
  if n % 2 = 1 then (Modular.negWord W).comp entry else entry

/-- Unconditional `ZMod (2 ^ W)` evaluation of `berkCore n W`: if each `(u, v)` block of `x`
encodes `A u v` modulo `2 ^ W`, then `berkCore n W` outputs `(-1) ^ n` times the `(n, 0)` entry
of `∏_{k = 0}^{n - 1} berkowitzMatrix A k`. -/
theorem eval_berkCore_eq_toeplitz {n W : ℕ} (hW : 1 ≤ W) (x : BitString (n * n * W))
    (A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)))
    (hx : ∀ u v : Fin n,
      ((BitString.equivFin W
          (BitString.block x (finProdFinEquiv (u, v))) : ℕ) : ZMod (2 ^ W)) = A u v) :
    ((BitString.equivFin W ((berkCore n W).eval interpretation x) : ℕ) : ZMod (2 ^ W)) =
      (-1 : ZMod (2 ^ W)) ^ n *
        ((List.ofFn (berkowitzMatrix A)).prod) ⟨n, Nat.lt_succ_self n⟩ 0 := by
  have hA : decodeZModMat n W x = A := Matrix.ext hx
  have hprod : decodeZModMat (n + 1) W ((berkProdCircuit n W).eval interpretation x) =
      (List.ofFn (berkowitzMatrix A)).prod := by
    rw [berkProdCircuit, Circuit.eval_balanced,
      List.balancedFold_induction (p := fun cs v =>
        decodeZModMat (n + 1) W v =
          (cs.map fun C => decodeZModMat (n + 1) W (C.eval interpretation x)).prod)
        (by simpa [idMatCircuit] using decodeZModMat_idMat (m := n + 1) hW)
        (fun _ => by simp)
        (fun _ _ _ _ _ _ hu hv => by
          rw [decodeZModMat_eval_matMul, hu, hv, List.map_append, List.prod_append]),
      List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn
      (funext fun k => (eval_berkMatCircuit hW k x).trans (hA ▸ rfl)))
  have hentry : ((BitString.equivFin W
      (((Circuit.wiring signature (berkEntrySel n W)).comp (berkProdCircuit n W)).eval
        interpretation x) : ℕ) : ZMod (2 ^ W)) =
      ((List.ofFn (berkowitzMatrix A)).prod) ⟨n, Nat.lt_succ_self n⟩ 0 := by
    rw [Circuit.eval_comp, eval_wiring]
    exact congrFun (congrFun hprod ⟨n, Nat.lt_succ_self n⟩) 0
  dsimp only [berkCore]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_right (by omega), hentry, pow_mul]
    simp
  · rw [ite_eq_left (by omega), Circuit.eval_comp, zmod_eval_negWord, hentry, pow_succ, pow_mul]
    simp

/-- Depth upper bound for `berkCore n W`. -/
@[circuit_bound] theorem depth_berkCore_le (n W : ℕ) :
    (berkCore n W).depth ≤
      (Nat.size n + Nat.clog 2 n + 1) *
        (12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8) + 4 * Nat.size W + 20 := by
  set D := 12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8
  have hprod : (berkProdCircuit n W).depth ≤
      (Nat.size n + Nat.clog 2 n + 1) * D + 2 * Nat.size W + 10 := by
    have h := depth_balanced_le (Modular.matMul (n + 1) W) (idMatCircuit (n + 1) W (n * n * W))
      (l := List.ofFn (berkMatCircuit n W)) (D := (Nat.size n + 1) * D + 2 * Nat.size W + 10)
      (fun C hC => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hC
        have := Nat.clog_mono_right 2 (Nat.mul_le_mul_right W (by omega : n ≤ n + 1))
        have := Nat.mul_le_mul_left (Nat.size n + 1)
          (show 12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8 ≤ D by
            dsimp only [D]
            omega)
        exact (depth_berkMatCircuit_le n W k).trans (by omega))
      (fun _ => by
        have : (idMatCircuit (n + 1) W (n * n * W)).depth ≤ 1 := by circuit_bound [idMatCircuit]
        omega)
    simp only [List.length_ofFn] at h
    have : (Modular.matMul (n + 1) W).depth * Nat.clog 2 n ≤ D * Nat.clog 2 n :=
      Nat.mul_le_mul_right (Nat.clog 2 n) (Modular.depth_matMul_le (n + 1) W)
    dsimp only [berkProdCircuit]
    nlinarith
  circuit_bound [berkCore]

/-- Polynomial gate-count upper bound for `berkCore n W`. -/
theorem size_berkCore_le {n W : ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W) :
    (berkCore n W).size ≤ 500 * (n + 1) ^ 6 * W ^ 2 := by
  have hdp := Modular.size_dotProduct_le hn hW
  have hdp1 := Modular.size_dotProduct_le (Nat.succ_pos n) hW
  have h1W : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW
  have hnw : (Modular.negWord W).size ≤ 90 * W ^ 2 := by
    have := Modular.size_subtract_le W
    rw [Modular.size_negWord]
    nlinarith
  have hbm : berkMatSize n W ≤ 320 * (n + 1) ^ 5 * W ^ 2 := by
    have hstep : 2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size ≤
        150 * n ^ 3 * W ^ 2 := by
      rw [Modular.size_vecMatMul, Modular.size_matMul]
      have := Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)
      have := Nat.one_le_pow 3 n hn
      nlinarith
    have := Nat.mul_le_mul_left n (Nat.mul_le_mul (Nat.size_le_self n) hstep)
    have := Nat.mul_le_mul_left n hdp
    have h5 (k : ℕ) (hk : k ≤ 5) : n ^ k ≤ (n + 1) ^ 5 :=
      (Nat.pow_le_pow_right hn hk).trans (Nat.pow_le_pow_left (Nat.le_succ n) 5)
    have := h5 0 (by decide)
    have := h5 1 (by decide)
    have := h5 2 (by decide)
    have := h5 5 le_rfl
    dsimp only [berkMatSize]
    nlinarith
  have hprod : (berkProdCircuit n W).size ≤ 400 * (n + 1) ^ 6 * W ^ 2 := by
    have hbal := size_balanced_le (Modular.matMul (n + 1) W)
      (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))
    have hid : (idMatCircuit (n + 1) W (n * n * W)).size = 2 := by simp [idMatCircuit]
    simp only [List.map_ofFn, Function.comp_def, size_berkMatCircuit, List.sum_ofFn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, List.length_ofFn,
      hid, Modular.size_matMul] at hbal
    have := Nat.mul_le_mul (Nat.le_succ n) hbm
    have := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 4 ≤ 6)
    have := Nat.one_le_pow 6 _ (Nat.succ_pos n)
    dsimp only [berkProdCircuit]
    nlinarith
  have : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos n)
  dsimp only [berkCore]
  split_ifs <;> simp only [size_comp, size_wiring] <;> nlinarith

/-! ### Shared `O((log L)²)` depth ceiling -/

/-- Quadratic-logarithmic depth ceiling shared by `berkowitzDetCircuit` and
`LogspaceUniformNC 2`. -/
theorem berkDepth_le_log_sq {L d W Kw : ℕ}
    (hd : d ≤ L + 1) (hW : W ≤ Kw * (L + 1) ^ 2 + Kw) :
    (Nat.size d + Nat.clog 2 d + 1) *
      (12 * Nat.clog 2 ((d + 1) * W) + 2 * Nat.size W + 8) +
      4 * Nat.size W + Nat.clog 2 W + 25 ≤
    1000 * (Nat.size (2 * Kw + 4) + 4) * (Nat.log 2 L + 1) ^ 2 := by
  set lg := Nat.log 2 L + 1
  set K := Nat.size (2 * Kw + 4) + 4
  have hL_lt : L + 1 ≤ 2 ^ lg := Nat.lt_pow_succ_log_self one_lt_two L
  have hsz_dim : Nat.size d ≤ lg + 2 := Nat.size_le.mpr <|
    (hd.trans hL_lt).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  have hsz_nW : Nat.size ((d + 1) * W) ≤ K + 3 * lg := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L)
    have h2' : 2 * (2 * Kw + 2) < 2 ^ K := by
      have := Nat.lt_size_self (2 * Kw + 4)
      rw [show K = Nat.size (2 * Kw + 4) + 4 from rfl, pow_add]
      nlinarith
    have hmul1 : (d + 1) * W ≤ 2 * (2 * Kw + 2) * (L + 1) ^ 3 := by
      have := Nat.mul_le_mul (show d + 1 ≤ 2 * (L + 1) by omega)
        (show W ≤ (2 * Kw + 2) * (L + 1) ^ 2 by nlinarith)
      linarith
    exact Nat.size_le.mpr <| hmul1.trans_lt <|
      (Nat.mul_lt_mul_of_lt_of_le' h2'
        ((Nat.pow_le_pow_left hL_lt 3).trans_eq (by rw [← pow_mul, mul_comm]))
        (Nat.pow_pos (Nat.succ_pos L))).trans_eq (pow_add ..).symm
  have hsz_W := (Nat.size_le_size (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hsz_nW
  have := Cslib.ForMathlib.Nat.clog_two_le_size d
  have := Cslib.ForMathlib.Nat.clog_two_le_size ((d + 1) * W)
  have := Cslib.ForMathlib.Nat.clog_two_le_size W
  have : 4 ≤ K := Nat.le_add_left 4 _
  have : K ≤ K * lg := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have : K * lg ≤ K * lg ^ 2 := Nat.mul_le_mul_left K (Nat.le_self_pow (by decide) lg)
  have : (Nat.size d + Nat.clog 2 d + 1) *
      (12 * Nat.clog 2 ((d + 1) * W) + 2 * Nat.size W + 8) ≤ 600 * K * lg ^ 2 :=
    (Nat.mul_le_mul (by omega) (by nlinarith) : _ ≤ (10 * lg) * (60 * K * lg)).trans_eq (by ring)
  nlinarith

/-! ### Linear-space code certificate for `berkCore` -/

private theorem lscWiring {α : Type} {enc : α ↪ List Bool} {P : α → Prop} {n m : α → ℕ}
    (f : (a : α) → P a → Fin (m a) → Fin (n a)) (g : α × ℕ → ℕ)
    (hfg : ∀ a h i, g (a, i.val) = (f a h i).val)
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length := by space)
    (hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length := by space)
    (hg : ComputableInSpaceWithOutput g (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length := by space) :
    LinearSpaceCodeOn P (fun a h => Circuit.wiring signature (f a h)) enc encOp :=
  LinearSpaceCodeOn.wiring (σ := signature) (enc := enc) (encOp := encOp) f hn hm g hg hfg

private theorem linearSpaceCode_berkCoeffCircuit :
    LinearSpaceCodeOn
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
      (fun r h => berkCoeffCircuit r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩ ⟨r.2, h.2⟩)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encOp := by
  let encKM := encProd (encProd (encProd encNat encNat) encNat) encNat
  have hchain := Modular.linearSpaceCodeOn_binPowChain (P := fun _ : (ℕ × ℕ) × ℕ => True)
    (enc := encProd (encProd encNat encNat) encNat)
    (m := fun q => q.1.1) (W := fun q => q.1.2) (L := fun q => q.1.1 * q.1.2)
    (exp := fun q => q.2) (steps := fun q => Nat.size q.1.1)
    (by space) (by space) (by space) (by space)
    (Modular.linearSpaceCode_vecMatMul.comp_param (fst _ _) (fun _ _ => trivial))
    (fun q _ => Modular.gateOutputs_vecMatMul q.1.1 q.1.2)
  have hinit := lscWiring (enc := encKM)
    (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
    (fun r h => berkBinPowInitSel r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩)
    (fun q =>
      if q.2 < 2 then q.2
      else if q.2 < 2 + q.1.1.1.1 * q.1.1.1.2 then
        let t := q.2 - 2
        if q.1.1.2 < t / q.1.1.1.2 then
          2 + (q.1.1.2 * q.1.1.1.1 + t / q.1.1.1.2) * q.1.1.1.2 + t % q.1.1.1.2
        else 0
      else
        let t := q.2 - 2 - q.1.1.1.1 * q.1.1.1.2
        if q.1.1.2 < t / q.1.1.1.2 / q.1.1.1.1 ∧ q.1.1.2 < t / q.1.1.1.2 % q.1.1.1.1 then
          2 + t
        else 0)
    (by
      rintro ⟨⟨⟨n, W⟩, k⟩, m⟩ _ i
      dsimp only at i ⊢
      refine Fin.addCases (fun b => by simp [berkBinPowInitSel, b.isLt])
        (Fin.addCases (fun a => ?_) (fun b => ?_)) i
      · simp only [berkBinPowInitSel, Fin.addCases_right, Fin.addCases_left, Fin.val_natAdd,
          Fin.val_castAdd, ite_eq_right (show ¬ 2 + a.val < 2 by omega),
          ite_eq_left (show 2 + a.val < 2 + n * W by omega), Nat.add_sub_cancel_left,
          finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
        split_ifs
        · simp only [Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val, Fin.coe_divNat,
            Fin.coe_modNat]
          ring
        · rfl
      · simp only [berkBinPowInitSel, Fin.addCases_right, Fin.val_natAdd,
          ite_eq_right (show ¬ 2 + (n * W + b.val) < 2 by omega),
          ite_eq_right (show ¬ 2 + (n * W + b.val) < 2 + n * W by omega),
          show 2 + (n * W + b.val) - 2 - n * W = b.val by omega,
          finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
        split_ifs <;> rfl)
  exact LinearSpaceCodeOn.comp arity_le_two
    (Modular.linearSpaceCode_dotProduct.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1)
      (by space) (fun _ _ => trivial))
    (LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.comp arity_le_two
        (lscWiring (enc := encKM) (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
          (fun r _ t => Fin.natAdd 2 (Fin.castAdd (r.1.1.1 * r.1.1.1 * r.1.1.2) t))
          (fun q => 2 + q.2) (fun _ _ _ => rfl))
        (LinearSpaceCodeOn.comp arity_le_two
          (hchain.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => (r.1.1, r.2))
            (by space) (fun _ _ => trivial)) hinit))
      (lscWiring (enc := encKM) (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
        (fun r h => berkNegColSel r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩)
        (fun q => if q.1.1.2 < q.2 / q.1.1.1.2 then 2 + q.1.1.1.1 * q.1.1.1.1 * q.1.1.1.2 + q.2
          else 0)
        fun _ _ _ => by
          simp only [berkNegColSel, finProdFinEquiv_symm_apply, Fin.coe_divNat]
          split_ifs
          · simp only [Fin.val_natAdd]
            omega
          · rfl))

private theorem linearSpaceCode_berkMatCircuit :
    LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => berkMatCircuit q.1.1 q.1.2 ⟨q.2, h.2⟩)
      (encProd (encProd encNat encNat) encNat) encOp := by
  have hneg_elem := LinearSpaceCodeOn.comp arity_le_two
    (Modular.linearSpaceCode_negWord.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.2)
      (by space) (fun _ _ => trivial))
    (lscWiring (enc := encProd (encProd (encProd encNat encNat) encNat) encNat)
      (P := fun r : ((ℕ × ℕ) × ℕ) × ℕ => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
      (fun r h l => finProdFinEquiv (finProdFinEquiv (⟨r.2, h.2⟩, ⟨r.1.2, h.1.2⟩), l))
      (fun q => (q.1.2 * q.1.1.1.1 + q.1.1.2) * q.1.1.1.2 + q.2)
      fun _ _ _ => by
        simp only [finProdFinEquiv_apply_val]
        ring)
  have hprep : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => berkPrep q.1.1 q.1.2 ⟨q.2, h.2⟩) (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.append arity_le_two (linearSpaceCodeOn_zeroOne (by space))
      (LinearSpaceCodeOn.append arity_le_two (LinearSpaceCodeOn.id (by space))
        (LinearSpaceCodeOn.appendFamily arity_le_two (by space) hneg_elem (fun _ _ _ _ => by simp)))
  have htoe := lscWiring (enc := encProd (encProd encNat encNat) encNat)
    (P := fun q => True ∧ q.2 < q.1.1) (fun q h => berkToeplitzSel q.1.1 q.1.2 ⟨q.2, h.2⟩)
    (fun r =>
      let ij := r.2 / r.1.1.2
      let i := ij / (r.1.1.1 + 1)
      let j := ij % (r.1.1.1 + 1)
      if j ≤ i ∧ i ≤ r.1.1.1 - r.1.2 ∧ j < r.1.1.1 - r.1.2 then
        if i = j then if r.2 % r.1.1.2 = 0 then 1 else 0
        else if i - j = 1 then 2 + r.1.1.1 * r.1.1.1 * r.1.1.2 + (r.1.2 * r.1.1.2 + r.2 % r.1.1.2)
        else 2 + r.1.1.1 * r.1.1.1 * r.1.1.2 + r.1.1.1 * r.1.1.2 +
          ((i - j - 2) * r.1.1.2 + r.2 % r.1.1.2)
      else 0)
    fun _ _ _ => by
      simp only [berkToeplitzSel, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
      split_ifs <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, Fin.coe_modNat] <;>
        first | rfl | ring
  exact LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.comp arity_le_two htoe
      (LinearSpaceCodeOn.append arity_le_two (LinearSpaceCodeOn.id (by space))
        (LinearSpaceCodeOn.appendFamily arity_le_two (by space) linearSpaceCode_berkCoeffCircuit
          (fun _ _ _ _ => by simp only [size_berkCoeffCircuit]))))
    hprep

/-- Linear-space code certificate for `berkCore`. -/
theorem linearSpaceCode_berkCore :
    LinearSpaceCode (fun p : ℕ × ℕ => berkCore p.1 p.2) (encProd encNat encNat) encOp := by
  have hprod : LinearSpaceCode (fun p : ℕ × ℕ => berkProdCircuit p.1 p.2)
      (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.balanced arity_le_two (fst _ _)
      (Modular.linearSpaceCode_matMul.comp_param (f := fun p : ℕ × ℕ => (p.1 + 1, p.2))
        (by space) (fun _ _ => trivial))
      (LinearSpaceCodeOn.comp arity_le_two
        (lscWiring (enc := encProd encNat encNat) (P := fun _ : ℕ × ℕ => True)
          (fun p _ => Modular.idMatSel (p.1 + 1) p.2)
          (fun q => if q.2 / q.1.2 / (q.1.1 + 1) = q.2 / q.1.2 % (q.1.1 + 1) ∧ q.2 % q.1.2 = 0
            then 1 else 0)
          fun _ _ _ => by
            simp only [Modular.idMatSel, Fin.ext_iff, finProdFinEquiv_symm_apply,
              Fin.coe_divNat, Fin.coe_modNat]
            split_ifs <;> rfl)
        (linearSpaceCodeOn_zeroOne (by space)))
      linearSpaceCode_berkMatCircuit
      (fun _ _ _ _ => by simp only [size_berkMatCircuit])
      (fun p _ => Modular.gateOutputs_matMul (p.1 + 1) p.2)
  have hentry := LinearSpaceCodeOn.comp arity_le_two
    (lscWiring (enc := encProd encNat encNat) (P := fun _ : ℕ × ℕ => True)
      (fun p _ => berkEntrySel p.1 p.2) (fun q => q.1.1 * (q.1.1 + 1) * q.1.2 + q.2)
      fun _ _ _ => by
        simp only [berkEntrySel, finProdFinEquiv_apply_val, Fin.val_zero]
        ring)
    hprod
  refine (LinearSpaceCodeOn.dite (P := fun _ : ℕ × ℕ => True)
    (by space : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => decide (p.1 % 2 = 1))
      (encProd encNat encNat) encBool fun p => (encProd encNat encNat p).length)
    (LinearSpaceCodeOn.comp arity_le_two
      (Modular.linearSpaceCode_negWord.comp_param (snd encNat encNat) (fun _ _ => trivial))
      (hentry.mono fun _ _ => trivial))
    (hentry.mono fun _ _ => trivial)).of_code_eq fun p _ => by
      dsimp only [berkCore]
      by_cases h : p.1 % 2 = 1 <;> simp [h]

end Cslib.Circuits.Boolean.Berkowitz
