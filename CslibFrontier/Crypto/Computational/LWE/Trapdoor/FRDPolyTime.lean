/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time FRD matrix evaluation and inversion over `ZMod (2 ^ w)`

This module implements deterministic polynomial-time binary-word evaluation and inversion for the
full-rank-difference (FRD) tag matrices `Cslib.Crypto.LWE.Trapdoor.frdMatrix` over `ZMod (2 ^ w)`,
using the shared row-major binary matrix operations `Cslib.Matrix.buildBinary`,
`Cslib.Matrix.addBinary`, and `Cslib.Matrix.mulBinary`.

Evaluating `frdMatrix` accumulates powers of the lifted companion matrix (`frdMatrixWord`) in `n`
fixed-length matrix multiplications. Inverting any distinct-tag difference `H = H_u - H_v`
(`frdInvWord`) avoids Gaussian elimination completely: it reduces `H` modulo `2`, computes Fermat's
inverse `A ^ (2 ^ n - 2)` in `n - 1` binary matrix squarings and multiplications, lifts back to
`ZMod (2 ^ w)`, and runs `w` quadratic Hensel-lifting steps `Y ↦ Y * (2 - H * Y)`. Because every
intermediate matrix has exact bit length `n * n * w`, both `frdMatrixWord` and `frdInvWord` admit
uniform `ComputableInPolyTime` certificates via `foldlWithInput_of_bounded_growth` and
`iterateWithInput_of_bounded_growth`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.frdMatrixWord`: executable FRD tag-matrix evaluation.
* `Cslib.Crypto.LWE.Trapdoor.frdInvWord`: executable Fermat + Hensel FRD matrix inversion over
  `ZMod (2 ^ w)`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.ofBinary_frdMatrixWord`: `frdMatrixWord` decodes to `frdMatrix`.
* `Cslib.Crypto.LWE.Trapdoor.ofBinary_frdInvWord_eq_inv`: `frdInvWord` computes the exact inverse
  `H⁻¹` for every distinct-tag FRD difference `H = H_u - H_v` (`f` irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_frdMatrixWord`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_frdInvWord`: uniform polynomial-time Turing
  machine certificates.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.BitString Turing.MultiTapeTM Polynomial
open scoped _root_.Matrix

private def matIdWord (n w : ℕ) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j => if i == j then 1 else 0

private def matMod2Word (n w : ℕ) (A : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n 1 fun i j => Cslib.Matrix.binaryEntry n w A i j

private def matLiftMod2Word (n w : ℕ) (A : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j => Cslib.Matrix.binaryEntry n 1 A i j

private theorem ofBinary_matIdWord (n w : ℕ) :
    Cslib.Matrix.ofBinary n n w (matIdWord n w) =
      (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) := by
  ext i j
  simp only [matIdWord, Cslib.Matrix.ofBinary_buildBinary, _root_.Matrix.of_apply,
    _root_.Matrix.one_apply, beq_iff_eq, ← Fin.ext_iff]
  split_ifs <;> simp

private theorem ofBinary_matMod2Word {n w : ℕ} (hw : 1 ≤ w) (A : List Bool) :
    Cslib.Matrix.ofBinary n n 1 (matMod2Word n w A) =
      (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (Cslib.Matrix.ofBinary n n w A) := by
  ext i j
  rw [matMod2Word, Cslib.Matrix.ofBinary_buildBinary]
  simp [Cslib.Matrix.ofBinary_apply]

private theorem ofBinary_matLiftMod2Word {n w : ℕ} (hw : 1 ≤ w) (A : List Bool) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (Cslib.Matrix.ofBinary n n w (matLiftMod2Word n w A)) =
      Cslib.Matrix.ofBinary n n 1 A := by
  ext i j
  simp [matLiftMod2Word, Cslib.Matrix.ofBinary_apply]

/-! ### Executable FRD tag-matrix evaluation -/

private def companionWord (n w : ℕ) (polyBits : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j =>
    if j + 1 == i then 1 else if j + 1 == n then (polyBits.getD i false).toNat else 0

private def frdStep (n w : ℕ) (C : List Bool) (st : List Bool × List Bool) (bit : Bool) :
    List Bool × List Bool :=
  (Cslib.Matrix.mulBinary n n n w st.1 C,
    if bit then Cslib.Matrix.addBinary n n w st.2 st.1 else st.2)

/-- Executable FRD matrix word evaluating `∑ i < n, tag[i] • C ^ i` modulo `2 ^ w`. -/
@[expose] def frdMatrixWord (n w : ℕ) (polyBits tag : List Bool) : List Bool :=
  let C := Cslib.Matrix.buildBinary n n w fun i j =>
    if j + 1 == i then 1 else if j + 1 == n then (polyBits.getD i false).toNat else 0
  let idW := Cslib.Matrix.buildBinary n n w fun i j => if i == j then 1 else 0
  let bits := (List.range n).map fun i => tag.getD i false
  (bits.foldl (fun st bit =>
    (Cslib.Matrix.mulBinary n n n w st.1 C,
      if bit then Cslib.Matrix.addBinary n n w st.2 st.1 else st.2))
    (idW, List.replicate (n * n * w) false)).2

private theorem ofBinary_frdStep_fold (n w : ℕ) (C : List Bool) (l : List Bool)
    (st : List Bool × List Bool) :
    Cslib.Matrix.ofBinary n n w (l.foldl (frdStep n w C) st).1 =
      Cslib.Matrix.ofBinary n n w st.1 * (Cslib.Matrix.ofBinary n n w C) ^ l.length ∧
    Cslib.Matrix.ofBinary n n w (l.foldl (frdStep n w C) st).2 =
      Cslib.Matrix.ofBinary n n w st.2 +
        ∑ i : Fin l.length,
          ((l[i.val].toNat : ZMod (2 ^ w)) •
            (Cslib.Matrix.ofBinary n n w st.1 * (Cslib.Matrix.ofBinary n n w C) ^ i.val)) := by
  induction l generalizing st with
  | nil => simp
  | cons b l ih =>
    cases b <;>
      simp [frdStep, ih, Fin.sum_univ_succ, pow_succ', _root_.Matrix.mul_assoc, add_assoc]

/-- Decoding `frdMatrixWord n w polyBits tag` equals `frdMatrix w f` on the decoded tag whenever
`f.natDegree = n` and `polyBits` stores the low `n` coefficients of `f`. -/
theorem ofBinary_frdMatrixWord {n w : ℕ} {f : (ZMod 2)[X]} (hn : f.natDegree = n)
    {polyBits : List Bool}
    (hpoly : ∀ i : Fin n, ((polyBits.getD i.val false).toNat : ZMod 2) = f.coeff i.val)
    (tag : List Bool) :
    Cslib.Matrix.ofBinary n n w (frdMatrixWord n w polyBits tag) =
      frdMatrix w f (fun i : Fin n => ((tag.getD i.val false).toNat : ZMod 2)) := by
  have hbool (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> rfl
  have hcomp : Cslib.Matrix.ofBinary n n w (companionWord n w polyBits) =
      _root_.Matrix.of fun r c : Fin n =>
        if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
        else if r.val = c.val + 1 then 1 else 0 := by
    ext i j
    simp only [companionWord, Cslib.Matrix.ofBinary_buildBinary, _root_.Matrix.of_apply,
      beq_iff_eq]
    split_ifs <;> first | omega | simp [← hpoly i, hbool]
  have hzero : Cslib.Matrix.ofBinary n n w (List.replicate (n * n * w) false) = 0 := by
    ext i j
    simp [Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry, listRow, List.drop_replicate,
      List.take_replicate, Nat.foldr_bit_replicate_false]
  set bits := (List.range n).map fun i => tag.getD i false
  rw [show frdMatrixWord n w polyBits tag = (bits.foldl (frdStep n w (companionWord n w polyBits))
      (matIdWord n w, List.replicate (n * n * w) false)).2 from rfl,
    (ofBinary_frdStep_fold n w _ _ _).2, hzero, zero_add, ofBinary_matIdWord, hcomp,
    frdMatrix_eq_sum_pow hn, ← Equiv.sum_comp (finCongr (by simp [bits] : n = bits.length))]
  simp [bits, hbool]

/-! ### Executable Fermat + Hensel FRD matrix inversion -/

private def powTwoSubTwoStep (n : ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  let sq' := Cslib.Matrix.mulBinary n n n 1 st.1 st.1
  (sq', Cslib.Matrix.mulBinary n n n 1 st.2 sq')

private theorem ofBinary_powTwoSubTwoStep_iterate (n : ℕ) (A : List Bool) (k : ℕ) :
    Cslib.Matrix.ofBinary n n 1 ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1)).1 =
      (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ k) ∧
    Cslib.Matrix.ofBinary n n 1 ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1)).2 =
      (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ (k + 1) - 2) := by
  induction k with
  | zero => simp [ofBinary_matIdWord]
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    simp only [Function.iterate_succ_apply', powTwoSubTwoStep, Cslib.Matrix.ofBinary_mulBinary,
      ih.1, ih.2, ← pow_add, pow_succ, mul_two, true_and]
    exact congrArg _ (by omega)

private def matHenselStepWord (n w : ℕ) (H Y : List Bool) : List Bool :=
  let HY := Cslib.Matrix.mulBinary n n n w H Y
  let D := Cslib.Matrix.buildBinary n n w fun i j =>
    (if i == j then 2 else 0) + (2 ^ w - Cslib.Matrix.binaryEntry n w HY i j)
  Cslib.Matrix.mulBinary n n n w Y D

private theorem ofBinary_matHenselStepWord (n w : ℕ) (H Y : List Bool) :
    Cslib.Matrix.ofBinary n n w (matHenselStepWord n w H Y) =
      henselStep (Cslib.Matrix.ofBinary n n w H) (Cslib.Matrix.ofBinary n n w Y) := by
  simp only [matHenselStepWord, henselStep, Cslib.Matrix.ofBinary_mulBinary,
    Cslib.Matrix.ofBinary_buildBinary]
  refine congrArg (_ * ·) (_root_.Matrix.ext fun i j => ?_)
  have hlt := Cslib.Matrix.binaryEntry_lt n w (Cslib.Matrix.mulBinary n n n w H Y) i.val j.val
  simp only [_root_.Matrix.of_apply, _root_.Matrix.sub_apply, ← Cslib.Matrix.ofBinary_mulBinary,
    Cslib.Matrix.ofBinary_apply, Nat.cast_add, Nat.cast_sub hlt.le, CharP.cast_eq_zero,
    sub_eq_add_neg, _root_.Matrix.ofNat_apply, beq_iff_eq, ← Fin.ext_iff]
  split_ifs <;> simp

/-- Executable FRD matrix inversion over `ZMod (2 ^ w)`: reduces `Hword` mod `2`, computes
`A ^ (2 ^ n - 2)` in `n - 1` binary matrix steps, lifts to `ZMod (2 ^ w)`, and runs `w` Hensel
lifting steps `Y ↦ Y * (2 - H * Y)`. -/
@[expose] def frdInvWord (n w : ℕ) (Hword : List Bool) : List Bool :=
  let Hmod2 := Cslib.Matrix.buildBinary n n 1 fun i j => Cslib.Matrix.binaryEntry n w Hword i j
  let idMod2 := Cslib.Matrix.buildBinary n n 1 fun i j => if i == j then 1 else 0
  let Ymod2 := ((fun st : List Bool × List Bool =>
    let sq := Cslib.Matrix.mulBinary n n n 1 st.1 st.1
    (sq, Cslib.Matrix.mulBinary n n n 1 st.2 sq))^[n - 1] (Hmod2, idMod2)).2
  let Y0 := Cslib.Matrix.buildBinary n n w fun i j => Cslib.Matrix.binaryEntry n 1 Ymod2 i j
  (fun Y =>
    let HY := Cslib.Matrix.mulBinary n n n w Hword Y
    let D := Cslib.Matrix.buildBinary n n w fun i j =>
      (if i == j then 2 else 0) + (2 ^ w - Cslib.Matrix.binaryEntry n w HY i j)
    Cslib.Matrix.mulBinary n n n w Y D)^[w] Y0

/-- `frdInvWord` computes the exact Mathlib matrix inverse `H⁻¹` on any distinct-tag FRD difference
`H = frdMatrix w f u - frdMatrix w f v` (`f` irreducible of degree `n`). -/
theorem ofBinary_frdInvWord_eq_inv {n w : ℕ} {f : (ZMod 2)[X]}
    (hirr : Irreducible f) (hn : f.natDegree = n) {u v : Fin n → ZMod 2} (huv : u ≠ v)
    {Hword : List Bool}
    (hH : Cslib.Matrix.ofBinary n n w Hword = frdMatrix w f u - frdMatrix w f v) :
    Cslib.Matrix.ofBinary n n w (frdInvWord n w Hword) = (Cslib.Matrix.ofBinary n n w Hword)⁻¹ := by
  refine (_root_.Matrix.inv_eq_right_inv ?_).symm
  rw [show frdInvWord n w Hword = (matHenselStepWord n w Hword)^[w] (matLiftMod2Word n w
      ((powTwoSubTwoStep n)^[n - 1] (matMod2Word n w Hword, matIdWord n 1)).2) from rfl,
    Function.Semiconj.iterate_right (ofBinary_matHenselStepWord n w Hword) w]
  refine mul_henselStep_iterate_eq_one _ _ fun hw => ?_
  have hnpos : 1 ≤ n := Nat.pos_of_ne_zero fun h => huv <| funext fun i => (h ▸ i).elim0
  rw [map_mul, ofBinary_matLiftMod2Word hw, (ofBinary_powTwoSubTwoStep_iterate n _ (n - 1)).2,
    ofBinary_matMod2Word hw, Nat.sub_add_cancel hnpos, hH]
  exact frdMatrix_sub_mul_pow_two_sub_two_mod2 hirr hn hw huv

/-! ### Polynomial-time Turing machine certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- `frdMatrixWord` is computable in polynomial time for unary `(n, w)` and bit-string
`(polyBits, tag)`. -/
@[fun_prop]
theorem computableInPolyTime_frdMatrixWord {n w : α → ℕ} {polyBits tag : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hpoly : ComputableInPolyTime polyBits input encBits)
    (htag : ComputableInPolyTime tag input encBits) :
    ComputableInPolyTime (fun a => frdMatrixWord (n a) (w a) (polyBits a) (tag a))
      input encBits := by
  unfold frdMatrixWord
  refine (ComputableInPolyTime.snd encBits encBits).comp <|
    ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encBool) (encL := encBits)
      (encB := encProd encBits encBits) (by polytime)
      ⟨by polytime, ComputableInPolyTime.prod
        (ComputableInPolyTime.matrixMulBinary (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop)
          (ComputableInPolyTime.matrixBuildBinary (by fun_prop) (by fun_prop) (by fun_prop)
            (by polytime)))
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)),
        inferInstance, inferInstance⟩
      (growth := fun a => 3 * (n a * n a * w a)) ⟨by growth_poly, fun a st b _ => ?_⟩
  cases b <;>
    enc_len [Cslib.Matrix.mulBinary, Cslib.Matrix.addBinary, Cslib.Matrix.length_buildBinary,
      Bool.false_eq_true, ↓reduceIte]

/-- `frdInvWord` is computable in polynomial time for unary `(n, w)` and bit-string `Hword`. -/
@[fun_prop]
theorem computableInPolyTime_frdInvWord {n w : α → ℕ} {Hword : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hH : ComputableInPolyTime Hword input encBits) :
    ComputableInPolyTime (fun a => frdInvWord (n a) (w a) (Hword a)) input encBits := by
  unfold frdInvWord
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth (encState := encBits) hw
    (ComputableInPolyTime.matrixBuildBinary hn hn hw
      (ComputableInPolyTime.matrixBinaryEntry (by fun_prop) (by fun_prop)
        ((ComputableInPolyTime.snd encBits encBits).comp <|
          ComputableInPolyTime.iterateWithInput_of_bounded_growth
            (encState := encProd encBits encBits) (by polytime) (by polytime) (by polytime)
            (growth := fun p => 3 * (n p.1.1 * n p.1.1))
            ⟨by growth_poly, fun p st => by
              enc_len [Cslib.Matrix.mulBinary, Cslib.Matrix.length_buildBinary, Nat.mul_one]⟩)
        (by fun_prop) (by fun_prop)))
    (by polytime) (growth := fun a => n a * n a * w a)
    ⟨by growth_poly, fun a st => by
      enc_len [Cslib.Matrix.mulBinary, Cslib.Matrix.length_buildBinary]⟩

end PolyTime

end Cslib.Crypto.LWE.Trapdoor
