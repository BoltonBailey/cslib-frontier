/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.RealArithmetic.CircuitEquation
public import CslibFrontier.Logics.RealArithmetic.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-time writers for shared real circuit guards

Each gate equation is supplied by its canonical term word. The guard writer
adds the conjunction and equality tokens and their framing, in circuit order.
It copies each supplied equation word once. Both sentence bridges reuse this
guard writer and copy the encoded matrix once.
-/

public section

namespace Cslib.Circuits.Program

open Cslib.Logic.RealArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def andPrefix : List Bool := frame (encFormulaToken (.inr (.inr (.inr (.inr (.inl ()))))))
private def orPrefix : List Bool := frame (encFormulaToken (.inr (.inr (.inr (.inr (.inr ()))))))
private def notPrefix : List Bool := frame (encFormulaToken (.inr (.inr (.inr (.inl ())))))

private def equalityWord (word : List Bool) : List Bool :=
  frame (encFormulaToken (.inr (.inl word)))

private theorem equalityWord_polyTime : ComputableInPolyTime equalityWord encBits encBits := by
  let tail := encSum encBits (encSum encUnit (encSum encUnit encUnit))
  exact (bitsFrame encFormulaToken).comp
    ((sumInr encUnit (encSum encBits tail)).comp (sumInl encBits tail))

private theorem encode_and {n : ℕ} (p q : Formula n) :
    encFormula n (.and p q) = andPrefix ++ (encFormula n p ++ encFormula n q) := by
  simp only [encFormula_apply, encFormula_tokens, encList_cons, encList_append,
    List.append_nil]
  rfl

private theorem encode_or {n : ℕ} (p q : Formula n) :
    encFormula n (.or p q) = orPrefix ++ (encFormula n p ++ encFormula n q) := by
  simp only [encFormula_apply, encFormula_tokens, encList_cons, encList_append,
    List.append_nil]
  rfl

private theorem encode_not {n : ℕ} (p : Formula n) :
    encFormula n (.not p) = notPrefix ++ encFormula n p := by
  simp only [encFormula_apply, encFormula_tokens, encList_cons, List.append_nil]
  rfl

private theorem encode_eqZero {n : ℕ} (t : Term n) :
    encFormula n (.eqZero t) = equalityWord (encTerm n t) := by
  simp only [encFormula_apply, encFormula_tokens, encList_cons, encList_nil, List.append_nil]
  rfl

private def gateGuardWord (words : List (List Bool)) : List Bool :=
  words.flatMap (fun word => andPrefix ++ equalityWord word) ++ encFormula 0 (.not .false)

private theorem encode_realGateGuard {n g : ℕ} (program : Program (arithSignature ℤ) n g) :
    encFormula (n + g) program.realGateGuard =
      gateGuardWord ((List.finRange g).map fun i =>
        encTerm (n + g) (program.realGateEquation i)) := by
  unfold realGateGuard
  induction List.finRange g with
  | nil => rfl
  | cons gate rest ih =>
    change encFormula (n + g) (.and (.eqZero (program.realGateEquation gate))
      (rest.foldr (fun i p => .and (.eqZero (program.realGateEquation i)) p) (.not .false))) = _
    rw [encode_and, encode_eqZero, ih]
    simp [gateGuardWord, List.append_assoc]

variable {α : Type} {input : α ↪ List Bool} {n g : α → ℕ}

/-- Write the gate guard in polynomial time given the framed list of shallow equation words. -/
theorem realGateGuard_word_polyTime (program : (a : α) → Program (arithSignature ℤ) (n a) (g a))
    (hgate : ComputableInPolyTime
      (fun a => (List.finRange (g a)).map fun i =>
        encTerm (n a + g a) ((program a).realGateEquation i))
      input (encList encBits)) :
    ComputableInPolyTime (fun a => encFormula (n a + g a) (program a).realGateGuard)
      input encBits := by
  have hclauses := flatMapToBitsWithInput (f := fun _ word => andPrefix ++ equalityWord word) hgate
    (bitsAppend (.const andPrefix) (equalityWord_polyTime.comp (snd input encBits)))
  exact (bitsAppend hclauses (.const (encFormula 0 (.not .false)))).of_enc_eq
    fun a => encode_realGateGuard (program a)

/-- Conjoining the gate guard with the output matrix has a polynomial-time writer. -/
theorem realExistentialMatrix_word_polyTime
    (program : (a : α) → Program (arithSignature ℤ) (n a) (g a))
    (matrix : (a : α) → Formula (n a + g a))
    (hguard : ComputableInPolyTime (fun a => encFormula (n a + g a) (program a).realGateGuard)
      input encBits)
    (hmatrix : ComputableInPolyTime (fun a => encFormula (n a + g a) (matrix a)) input encBits) :
    ComputableInPolyTime
      (fun a => encFormula (n a + g a) (.and (program a).realGateGuard (matrix a))) input encBits :=
  (bitsAppend (.const andPrefix) (bitsAppend hguard hmatrix)).of_enc_eq
    fun a => encode_and (program a).realGateGuard (matrix a)

/-- Guarding the universally quantified wires has a polynomial-time matrix writer. -/
theorem realUniversalMatrix_word_polyTime {r s : α → ℕ}
    (program : (a : α) → Program (arithSignature ℤ) (r a + s a) (g a))
    (matrix : (a : α) → Formula ((r a + s a) + g a))
    (hguard : ComputableInPolyTime
      (fun a => encFormula ((r a + s a) + g a) (program a).realGateGuard) input encBits)
    (hmatrix : ComputableInPolyTime (fun a => encFormula ((r a + s a) + g a) (matrix a))
      input encBits) :
    ComputableInPolyTime (fun a => encFormula (r a + (s a + g a))
      ((program a).realUniversalMatrix (matrix a))) input encBits := by
  refine (bitsAppend (.const orPrefix)
    (bitsAppend (bitsAppend (.const notPrefix) hguard) hmatrix)).of_enc_eq ?_
  intro a
  rw [realUniversalMatrix, encFormula_rename (Fin.cast (Nat.add_assoc (r a) (s a) (g a)))
    (fun _ => rfl), encode_or, encode_not]

end Cslib.Circuits.Program
