/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
import Mathlib.Data.Nat.Prime.Defs

/-! # Clients of polynomial-time linear algebra over `ZMod p` -/

set_option linter.privateModule false

open Turing.MultiTapeTM Cslib.Complexity.ZModLinAlg

/-! ### Encoding layout preservation -/

/-- `encPivotRow` preserves the exact bit layout of `encPair encUnary encZModVec`. -/
example (pr : PivotRow) :
    encPivotRow pr = encPair encUnary encZModVec (pr.index, pr.row) :=
  encPivotRow_apply pr

/-- `encPivotBasis` preserves the exact bit layout of `encList (encPair encUnary encZModVec)`. -/
example (B : PivotBasis) :
    encPivotBasis B =
      encList (encPair encUnary encZModVec) (B.map fun pr => (pr.index, pr.row)) := by
  induction B with
  | nil => rfl
  | cons pr B ih =>
    simp only [encPivotBasis, encList_cons, List.map_cons, encPivotRow_apply] at ih ⊢
    exact congrArg _ ih

/-! ### Checked two-coordinate client over `ZMod 5` -/

private abbrev basisZMod5 : PivotBasis :=
  [{ index := 0, row := [1, 1] }]

private theorem isPivotBasis_basisZMod5 : IsPivotBasis 5 2 basisZMod5 := by
  refine ⟨?_, List.pairwise_singleton _ _⟩
  intro pr hpr
  rw [List.mem_singleton] at hpr
  subst hpr
  decide

/-- `[2, 2]` reduces to `[0, 0]` modulo `5` against row `[1, 1]` at pivot `0`. -/
example : reduceVec 5 basisZMod5 [2, 2] = [0, 0] := rfl

/-- `inSpanBool` accepts `[2, 2]` in the span of `[1, 1]` over `ZMod 5`. -/
example : inSpanBool 5 basisZMod5 [2, 2] = true := rfl

/-- By `inSpanBool_eq_true_iff`, `[2, 2]` lies in `spanOfBasis 5 2 basisZMod5`. -/
example : toZModVec 5 2 [2, 2] ∈ spanOfBasis 5 2 basisZMod5 :=
  (inSpanBool_eq_true_iff (by decide : 0 < 5) isPivotBasis_basisZMod5 rfl).mp rfl

/-- Inserting `[2, 2]` leaves `basisZMod5` unchanged. -/
example : insertBasis 5 basisZMod5 [2, 2] = basisZMod5 := rfl

/-- `[2, 3]` reduces to `[0, 1]` modulo `5` against row `[1, 1]` at pivot `0`. -/
example : reduceVec 5 basisZMod5 [2, 3] = [0, 1] := rfl

/-- `inSpanBool` rejects `[2, 3]` over `ZMod 5`. -/
example : inSpanBool 5 basisZMod5 [2, 3] = false := rfl

/-- By `inSpanBool_eq_true_iff`, `[2, 3]` is outside `spanOfBasis 5 2 basisZMod5`. -/
example : toZModVec 5 2 [2, 3] ∉ spanOfBasis 5 2 basisZMod5 := by
  intro hmem
  have h := (inSpanBool_eq_true_iff (by decide : 0 < 5) isPivotBasis_basisZMod5 rfl).mpr hmem
  exact Bool.false_ne_true h

private lemma modInv_eq_of_mul_mod {a p b : ℕ} (hp : 0 < p) (hcop : Nat.Coprime a p)
    (hb : b < p) (hmul : a * b % p = 1 % p) : BinaryGcd.modInv a p = b := by
  have h1 : a * BinaryGcd.modInv a p ≡ a * b [MOD p] :=
    (BinaryGcd.mul_modInv_modEq_one hp hcop).trans hmul.symm
  have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt (BinaryGcd.modInv_lt hp), Nat.mod_eq_of_lt hb] at h2
  exact h2

/-- Inserting `[2, 3]` appends a new pivot row `[0, 1]` at pivot index `1`. -/
private theorem insertBasis_zmod5_2_3 :
    insertBasis 5 basisZMod5 [2, 3] =
      [{ index := 0, row := [1, 1] }, { index := 1, row := [0, 1] }] := by
  have hred : reduceVec 5 basisZMod5 [2, 3] = [0, 1] := rfl
  simp only [insertBasis, hred]
  change (basisZMod5 ++ [⟨1, scaleMod 5 (BinaryGcd.modInv 1 5) [0, 1]⟩] : PivotBasis) = _
  rw [modInv_eq_of_mul_mod (b := 1) (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- Inserting `[2, 4]` produces residual `[0, 2]` and normalizes by `2⁻¹ ≡ 3 (mod 5)` to `[0, 1]`
at pivot index `1`. -/
example : reduceVec 5 basisZMod5 [2, 4] = [0, 2] := rfl

example :
    insertBasis 5 basisZMod5 [2, 4] =
      [{ index := 0, row := [1, 1] }, { index := 1, row := [0, 1] }] := by
  have hred : reduceVec 5 basisZMod5 [2, 4] = [0, 2] := rfl
  simp only [insertBasis, hred]
  change (basisZMod5 ++ [⟨1, scaleMod 5 (BinaryGcd.modInv 2 5) [0, 2]⟩] : PivotBasis) = _
  rw [modInv_eq_of_mul_mod (b := 3) (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- The updated two-row basis over `ZMod 5` satisfies `IsPivotBasis 5 2` and `length ≤ 2`. -/
example : IsPivotBasis 5 2 (insertBasis 5 basisZMod5 [2, 3]) :=
  isPivotBasis_insertBasis Nat.prime_five isPivotBasis_basisZMod5 rfl

example : (insertBasis 5 basisZMod5 [2, 3]).length ≤ 2 :=
  (isPivotBasis_insertBasis Nat.prime_five isPivotBasis_basisZMod5 rfl).length_le

/-- Building the basis sequentially from `[]` with `vecListInsert` keeps `[1, 1]`, skips `[2, 2]`,
and adds pivot `1` from `[2, 3]`. -/
example :
    vecListInsert 5 [] [[1, 1], [2, 2], [2, 3]] =
      [{ index := 0, row := [1, 1] }, { index := 1, row := [0, 1] }] := by
  have h0 : insertBasis 5 [] [1, 1] = basisZMod5 := by
    have hred : reduceVec 5 [] [1, 1] = [1, 1] := rfl
    simp only [insertBasis, hred]
    change ([] ++ [⟨0, scaleMod 5 (BinaryGcd.modInv 1 5) [1, 1]⟩] : PivotBasis) = _
    rw [modInv_eq_of_mul_mod (b := 1) (by decide) (by decide) (by decide) (by decide)]
    rfl
  have h1 : insertBasis 5 basisZMod5 [2, 2] = basisZMod5 := rfl
  simp only [vecListInsert, List.foldl_cons, List.foldl_nil, h0, h1, insertBasis_zmod5_2_3]

example : IsPivotBasis 5 2 (vecListInsert 5 [] [[1, 1], [2, 2], [2, 3]]) :=
  isPivotBasis_vecListInsert Nat.prime_five ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩ (by decide)

/-! ### Boundary and invalid-basis witnesses -/

/-- An unreduced entry `≥ p` violates `IsPivotBasis`. -/
example : ¬ IsPivotBasis 5 2 [{ index := 0, row := [1, 5] }] := by
  rintro ⟨hmem, _⟩
  have hlt := (hmem _ (List.mem_singleton_self _)).2.2.1 5 (by decide)
  omega

/-- A second row that does not vanish at the earlier pivot `0` violates `IsPivotBasis`. -/
example : ¬ IsPivotBasis 5 2 [{ index := 0, row := [1, 1] }, { index := 1, row := [1, 1] }] := by
  rintro ⟨_, hpair⟩
  rw [List.pairwise_cons] at hpair
  have hzero := (hpair.1 _ (List.mem_singleton_self _)).2
  exact absurd hzero (by decide)

/-- Coordinatewise product and sum (dot product) over `ZMod 5`. -/
example : vecMulMod 5 [2, 3] [4, 2] = [3, 1] := rfl
example : vecSumMod 5 (vecMulMod 5 [2, 3] [4, 2]) = 4 := rfl

/-! ### Polynomial-time certificates from ordinary imports -/

example :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => reduceVec x.1.1 x.1.2 x.2)
      encPivotBasisVec encZModVec := by
  fun_prop

example :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => insertBasis x.1.1 x.1.2 x.2)
      encPivotBasisVec encPivotBasis := by
  fun_prop

example :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => inSpanBool x.1.1 x.1.2 x.2)
      encPivotBasisVec encBool := by
  fun_prop

example :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List (List ℕ) =>
        vecListInsert x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encPivotBasis) (encList encZModVec)) encPivotBasis := by
  fun_prop

example :
    ComputableInPolyTime (fun pr : PivotRow => (pr.index, pr.row))
      encPivotRow (encPair encUnary encZModVec) := by
  fun_prop
