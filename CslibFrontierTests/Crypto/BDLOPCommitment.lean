/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Crypto.Computational.Commitment.BDLOP
import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Concrete
import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

open Cslib Cslib.Crypto
open scoped _root_.Matrix Encryption

private def sampleA1Right : Matrix (Fin 1) (Fin (1 + 1)) (Fin 1 → ZMod 65537) :=
  fun _ j _ => if j.val = 0 then 40 else 1600

private def sampleA2Right : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 65537) :=
  fun _ _ _ => 7

private def sampleKey : BDLOPKey 1 65537 1 1 3 :=
  bdlopSystematicKey sampleA1Right sampleA2Right

private def vec3 (a b c : ℤ) : Fin 3 → Fin 1 → ℤ :=
  fun j _ => if j.val = 0 then a else if j.val = 1 then b else c

private def vec3Z (a b c : ℤ) : Fin 3 → Fin 1 → ZMod 65537 :=
  fun j i => (vec3 a b c j i : ZMod 65537)

private def poly1 (x : ZMod 65537) : Negacyclic (ZMod 65537) 1 :=
  Negacyclic.ofCoeffs fun _ => x

private theorem negacyclicMul_d1 {R : Type*} [Ring R] (a b : Fin 1 → R) (t : Fin 1) :
    negacyclicMul a b t = a 0 * b 0 := by
  fin_cases t
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, Fin.sum_univ_one, rotMatrix,
    Matrix.of_apply, Fin.val_zero, le_rfl, ↓reduceDIte, Nat.sub_self]
  rfl

private theorem moduleSISMap_vec3 {q : ℕ}
    (A : Matrix (Fin 1) (Fin 3) (Fin 1 → ZMod q)) (v : Fin 3 → Fin 1 → ZMod q) :
    moduleSISMap A v 0 0 =
      A 0 0 0 * v 0 0 + A 0 1 0 * v 1 0 + A 0 2 0 * v 2 0 := by
  simp only [moduleSISMap, Fin.sum_univ_three, Fin.isValue, Pi.add_apply, negacyclicMul_d1]

private theorem poly_coeffs0_mul {q : ℕ} (a b : Negacyclic (ZMod q) 1) :
    (a * b).coeffs 0 = a.coeffs 0 * b.coeffs 0 := by
  have ha : Negacyclic.ofCoeffs a.coeffs = a := rfl
  have hb : Negacyclic.ofCoeffs b.coeffs = b := rfl
  have hm : a * b = Negacyclic.ofCoeffs (negacyclicMul a.coeffs b.coeffs) := by
    conv_lhs => rw [← ha, ← hb]
    exact Negacyclic.ofCoeffs_negacyclicMul a.coeffs b.coeffs
  rw [hm, Negacyclic.coeffs_ofCoeffs]
  exact negacyclicMul_d1 a.coeffs b.coeffs 0

private theorem isUnit_cast_const {q : ℕ} (c : ℤ) (v : ZMod q)
    (hv : (c : ZMod q) * v = 1) :
    IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (fun _ : Fin 1 => c))) := by
  refine isUnit_iff_exists_inv.mpr ⟨Negacyclic.ofCoeffs fun _ : Fin 1 => v, ?_⟩
  have hcast : Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (fun _ : Fin 1 => c)) =
      Negacyclic.ofCoeffs (fun _ : Fin 1 => (c : ZMod q)) := by
    ext i; rfl
  rw [hcast, ← Negacyclic.ofCoeffs_negacyclicMul]
  ext i
  fin_cases i
  change negacyclicMul (fun _ => (c : ZMod q)) (fun _ => v) 0 =
    (1 : Negacyclic (ZMod q) 1).coeffs 0
  rw [negacyclicMul_d1, hv]
  simp [Negacyclic.coeffs_one]

private theorem sampleKey_A1_row (j : Fin 3) :
    sampleKey.A₁ 0 j 0 =
      if j.val = 0 then (1 : ZMod 65537) else if j.val = 1 then 40 else 1600 := by
  fin_cases j <;> decide

private theorem sampleKey_A2_row (j : Fin 3) :
    sampleKey.A₂ 0 j 0 =
      if j.val = 0 then (0 : ZMod 65537) else if j.val = 1 then 1 else 7 := by
  fin_cases j <;> decide

private theorem respond_abs_le_two (y r : Fin 3 → Fin 1 → ℤ) (c : Fin 1 → ℤ)
    (hy : ∀ j, |y j 0| ≤ 1) (hr : ∀ j, |r j 0| ≤ 1) (hc : |c 0| ≤ 1)
    (j : Fin 3) (i : Fin 1) :
    |bdlopOpeningRespond y r c j i| ≤ (2 : ℕ) := by
  fin_cases i
  change |y j 0 + negacyclicMul c (r j) 0| ≤ (2 : ℕ)
  rw [negacyclicMul_d1]
  have hmul : |c 0 * r j 0| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hr j)
  have hle : |y j 0 + c 0 * r j 0| ≤ 2 := by
    linarith [abs_add_le (y j 0) (c 0 * r j 0), hy j]
  exact_mod_cast hle

/-- Positive systematic-key collision witness for `bdlopCommit_isBDLOPRelaxedOpening` and
`bdlop_binding_of_moduleSIS` with distinct messages `1 ≠ 34` producing a nonzero Module-SIS
solution `z = ![0, 40, -1]`. -/
example :
    let m₁ : Fin 1 → Fin 1 → ZMod 65537 := fun _ _ => 1
    let m₂ : Fin 1 → Fin 1 → ZMod 65537 := fun _ _ => 34
    let com := bdlopCommit sampleKey (vec3Z 0 40 0) m₁
    com = bdlopCommit sampleKey (vec3Z 0 0 1) m₂ ∧
      ∃ op₁ op₂ : BDLOPRelaxedOpening 1 65537 1 1 3,
        IsBDLOPRelaxedOpening sampleKey com op₁ 1 40 ∧
        IsBDLOPRelaxedOpening sampleKey com op₂ 1 40 ∧
        op₁.m ≠ op₂.m ∧
        ModuleSIS.IsSolution sampleKey.A₁ (2 * 1 * 1 * 40)
          (fun j => negacyclicMul op₂.fBar (op₁.r j) -
            negacyclicMul op₁.fBar (op₂.r j)) := by
  intro m₁ m₂ com
  let r₁ := vec3 0 40 0
  let r₂ := vec3 0 0 1
  have hcom : com = bdlopCommit sampleKey (vec3Z 0 0 1) m₂ := by
    ext i t <;> fin_cases i <;> fin_cases t
    · change moduleSISMap sampleKey.A₁ (vec3Z 0 40 0) 0 0 =
        moduleSISMap sampleKey.A₁ (vec3Z 0 0 1) 0 0
      rw [moduleSISMap_vec3, moduleSISMap_vec3]
      simp only [sampleKey_A1_row, vec3Z, vec3, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      norm_num
    · change moduleSISMap sampleKey.A₂ (vec3Z 0 40 0) 0 0 + m₁ 0 0 =
        moduleSISMap sampleKey.A₂ (vec3Z 0 0 1) 0 0 + m₂ 0 0
      rw [moduleSISMap_vec3, moduleSISMap_vec3]
      simp only [sampleKey_A2_row, vec3Z, vec3, m₁, m₂, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      norm_num
  have hr₁ : ∀ j i, |r₁ j i| ≤ 40 := fun j i => by
    fin_cases j <;> fin_cases i <;> simp [r₁, vec3]
  have hr₂ : ∀ j i, |r₂ j i| ≤ 40 := fun j i => by
    fin_cases j <;> fin_cases i <;> simp [r₂, vec3]
  have ho₁ : IsBDLOPRelaxedOpening sampleKey com
      ⟨(1 : Negacyclic ℤ 1).coeffs, r₁, m₁⟩ 1 40 :=
    bdlopCommit_isBDLOPRelaxedOpening sampleKey r₁ m₁ le_rfl hr₁
  have ho₂ : IsBDLOPRelaxedOpening sampleKey com
      ⟨(1 : Negacyclic ℤ 1).coeffs, r₂, m₂⟩ 1 40 := by
    rw [hcom]
    exact bdlopCommit_isBDLOPRelaxedOpening sampleKey r₂ m₂ le_rfl hr₂
  have hm : m₁ ≠ m₂ := by
    intro h
    have hv : (1 : ZMod 65537) = 34 := congrFun (congrFun h 0) 0
    revert hv
    decide
  exact ⟨hcom, ⟨_, r₁, m₁⟩, ⟨_, r₂, m₂⟩, ho₁, ho₂, hm,
    bdlop_binding_of_moduleSIS sampleKey com ho₁ ho₂ hm⟩

/-- Positive non-vacuity witness for `bdlop_openingProof_complete` and
`bdlop_openingProof_specialSound` with nonzero mask `y = vec3 1 0 1` and distinct challenges
`0, 1`. -/
example :
    let r₁ := vec3 1 1 0
    let y₁ := vec3 1 0 1
    let m₁ : Fin 1 → Fin 1 → ZMod 65537 := fun _ _ => 3
    let com₁ := bdlopCommit sampleKey (vec3Z 1 1 0) m₁
    let w := bdlopCommit sampleKey (vec3Z 1 0 1) 0
    let c₁ : Fin 1 → ℤ := fun _ => 0
    let c₂ : Fin 1 → ℤ := fun _ => 1
    let z₁ := bdlopOpeningRespond y₁ r₁ c₁
    let z₂ := bdlopOpeningRespond y₁ r₁ c₂
    BDLOPOpeningVerify sampleKey com₁ m₁ 2 w c₁ z₁ ∧
      BDLOPOpeningVerify sampleKey com₁ m₁ 2 w c₂ z₂ ∧
      IsBDLOPRelaxedOpening sampleKey com₁ ⟨c₁ - c₂, z₁ - z₂, m₁⟩ 2 4 := by
  intro r₁ y₁ m₁ com₁ w c₁ c₂ z₁ z₂
  have hy : ∀ j, |y₁ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [y₁, vec3]
  have hr : ∀ j, |r₁ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [r₁, vec3]
  have hv₁ : BDLOPOpeningVerify sampleKey com₁ m₁ 2 w c₁ z₁ :=
    bdlop_openingProof_complete sampleKey r₁ y₁ m₁ c₁
      (respond_abs_le_two y₁ r₁ c₁ hy hr (by simp [c₁]))
  have hv₂ : BDLOPOpeningVerify sampleKey com₁ m₁ 2 w c₂ z₂ :=
    bdlop_openingProof_complete sampleKey r₁ y₁ m₁ c₂
      (respond_abs_le_two y₁ r₁ c₂ hy hr (by simp [c₂]))
  have hunit : IsUnit (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (c₁ - c₂))) := by
    change IsUnit (Negacyclic.castPoly (q := 65537)
      (Negacyclic.ofCoeffs (fun _ : Fin 1 => (-1 : ℤ))))
    exact isUnit_cast_const (-1) (-1) (by decide)
  exact ⟨hv₁, hv₂, bdlop_openingProof_specialSound (B_c := 1) sampleKey com₁ m₁ w
    (fun i => by fin_cases i; simp [c₁]) (fun i => by fin_cases i; simp [c₂]) hunit hv₁ hv₂⟩

/-- Positive non-vacuity witness for `bdlop_linProof_complete`, `bdlopLinVerify_bdlopLinSim`, and
`bdlop_linProof_relaxedSound` at `m₃ = 2 * 3 + 3 * 5 + 1 = 22` with nonzero masks. -/
example :
    let r₁ := vec3 1 1 0
    let r₂ := vec3 0 1 1
    let r₃ := vec3 1 0 1
    let y₁ := vec3 1 0 1
    let y₂ := vec3 1 (-1) 0
    let y₃ := vec3 0 1 1
    let com₁ := bdlopCommit sampleKey (vec3Z 1 1 0) (fun _ _ => 3)
    let com₂ := bdlopCommit sampleKey (vec3Z 0 1 1) (fun _ _ => 5)
    let com₃ := bdlopCommit sampleKey (vec3Z 1 0 1) (fun _ _ => 22)
    let msg := bdlopLinCommit sampleKey (poly1 2) (poly1 3) y₁ y₂ y₃
    let c₁ : Fin 1 → ℤ := fun _ => 0
    let c₂ : Fin 1 → ℤ := fun _ => 1
    let resp₁ := bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c₁
    let resp₂ := bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c₂
    BDLOPLinVerify sampleKey com₁ com₂ com₃ (poly1 2) (poly1 3) (poly1 1) 2 msg c₁ resp₁ ∧
      BDLOPLinVerify sampleKey com₁ com₂ com₃ (poly1 2) (poly1 3) (poly1 1) 2
        (bdlopLinSim sampleKey com₁ com₂ com₃ (poly1 2) (poly1 3) (poly1 1) c₁ resp₁)
        c₁ resp₁ ∧
      (∃ hunit : IsUnit (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (c₁ - c₂))),
        bdlopMsgPoly (extractRelaxedMsg sampleKey com₃ hunit (resp₁.z₃ - resp₂.z₃)) =
          poly1 2 * bdlopMsgPoly (extractRelaxedMsg sampleKey com₁ hunit (resp₁.z₁ - resp₂.z₁)) +
          poly1 3 * bdlopMsgPoly (extractRelaxedMsg sampleKey com₂ hunit (resp₁.z₂ - resp₂.z₂)) +
          poly1 1) := by
  intro r₁ r₂ r₃ y₁ y₂ y₃ com₁ com₂ com₃ msg c₁ c₂ resp₁ resp₂
  have hrel : poly1 22 = poly1 2 * poly1 3 + poly1 3 * poly1 5 + poly1 1 := by
    ext i
    fin_cases i
    change (22 : ZMod 65537) =
      (poly1 2 * poly1 3).coeffs 0 + (poly1 3 * poly1 5).coeffs 0 + 1
    rw [poly_coeffs0_mul, poly_coeffs0_mul]
    simp [poly1]
    norm_num
  have hy₁ : ∀ j, |y₁ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [y₁, vec3]
  have hy₂ : ∀ j, |y₂ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [y₂, vec3]
  have hy₃ : ∀ j, |y₃ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [y₃, vec3]
  have hr₁ : ∀ j, |r₁ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [r₁, vec3]
  have hr₂ : ∀ j, |r₂ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [r₂, vec3]
  have hr₃ : ∀ j, |r₃ j 0| ≤ 1 := fun j => by fin_cases j <;> simp [r₃, vec3]
  have hcomp₁ := bdlop_linProof_complete sampleKey r₁ r₂ r₃ y₁ y₂ y₃
    (poly1 3) (poly1 5) (poly1 22) (poly1 2) (poly1 3) (poly1 1) c₁ hrel
    (respond_abs_le_two y₁ r₁ c₁ hy₁ hr₁ (by simp [c₁]))
    (respond_abs_le_two y₂ r₂ c₁ hy₂ hr₂ (by simp [c₁]))
    (respond_abs_le_two y₃ r₃ c₁ hy₃ hr₃ (by simp [c₁]))
  have hcomp₂ := bdlop_linProof_complete sampleKey r₁ r₂ r₃ y₁ y₂ y₃
    (poly1 3) (poly1 5) (poly1 22) (poly1 2) (poly1 3) (poly1 1) c₂ hrel
    (respond_abs_le_two y₁ r₁ c₂ hy₁ hr₁ (by simp [c₂]))
    (respond_abs_le_two y₂ r₂ c₂ hy₂ hr₂ (by simp [c₂]))
    (respond_abs_le_two y₃ r₃ c₂ hy₃ hr₃ (by simp [c₂]))
  have hsim := bdlopLinVerify_bdlopLinSim sampleKey com₁ com₂ com₃
    (poly1 2) (poly1 3) (poly1 1) c₁ resp₁
    (respond_abs_le_two y₁ r₁ c₁ hy₁ hr₁ (by simp [c₁]))
    (respond_abs_le_two y₂ r₂ c₁ hy₂ hr₂ (by simp [c₁]))
    (respond_abs_le_two y₃ r₃ c₁ hy₃ hr₃ (by simp [c₁]))
  have hunit : IsUnit (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (c₁ - c₂))) := by
    change IsUnit (Negacyclic.castPoly (q := 65537)
      (Negacyclic.ofCoeffs (fun _ : Fin 1 => (-1 : ℤ))))
    exact isUnit_cast_const (-1) (-1) (by decide)
  have hsound := bdlop_linProof_relaxedSound (B_c := 1) sampleKey com₁ com₂ com₃
    (poly1 2) (poly1 3) (poly1 1) msg
    (fun i => by fin_cases i; simp [c₁]) (fun i => by fin_cases i; simp [c₂]) hunit hcomp₁ hcomp₂
  exact ⟨hcomp₁, hsim, hunit, hsound.relation⟩

private theorem vec3_abs_le_one {a b c : ℤ}
    (ha : |a| ≤ 1 := by decide) (hb : |b| ≤ 1 := by decide) (hc : |c| ≤ 1 := by decide) :
    ∀ j : Fin 3, |vec3 a b c j 0| ≤ 1 := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

private theorem moduleSISMap_sampleA1_vec3 (a b c : ℤ) :
    moduleSISMap sampleKey.A₁ (fun j i => (vec3 a b c j i : ZMod 65537)) 0 0 =
      ((a + 40 * b + 1600 * c : ℤ) : ZMod 65537) := by
  rw [moduleSISMap_vec3]
  simp only [sampleKey_A1_row, vec3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  push_cast
  ring

private theorem moduleSISMap_sampleA2_vec3 (a b c : ℤ) :
    moduleSISMap sampleKey.A₂ (fun j i => (vec3 a b c j i : ZMod 65537)) 0 0 =
      ((b + 7 * c : ℤ) : ZMod 65537) := by
  rw [moduleSISMap_vec3]
  simp only [sampleKey_A2_row, vec3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  push_cast
  ring

private theorem moduleSISMap_sampleA2_vec3Z (a b c : ℤ) :
    moduleSISMap sampleKey.A₂ (vec3Z a b c) 0 0 = ((b + 7 * c : ℤ) : ZMod 65537) :=
  moduleSISMap_sampleA2_vec3 a b c

private theorem isUnit_sub_const {q : ℕ} (c₁ c₂ : Fin 1 → ℤ) (v : ZMod q)
    (hv : ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) * v = 1) :
    IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))) := by
  have hfun : c₁ - c₂ = fun _ : Fin 1 => c₁ 0 - c₂ 0 := by
    funext i
    fin_cases i
    rfl
  rw [hfun]
  exact isUnit_cast_const (c₁ 0 - c₂ 0) v hv

private theorem mulWitness_nonzero :
    let y₁ := vec3 1 0 1
    let y₂ := vec3 1 (-1) 0
    let y₃ := vec3 0 1 1
    let y₀ := vec3 1 1 (-1)
    let r₀ := vec3 (-1) 1 1
    let msg := bdlopMulCommit sampleKey (poly1 3) (poly1 5) y₁ y₂ y₃ y₀ r₀
    msg.com₀.t₁ ≠ 0 ∧ msg.com₀.t₂ ≠ 0 ∧ msg.w₁ ≠ 0 ∧ msg.w₀ ≠ 0 ∧ msg.v ≠ 0 := by
  intro y₁ y₂ y₃ y₀ r₀ msg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz := congrFun (congrFun h 0) 0
    change moduleSISMap sampleKey.A₁ (fun j i => (r₀ j i : ZMod 65537)) 0 0 = 0 at hz
    rw [moduleSISMap_sampleA1_vec3] at hz
    revert hz
    decide
  · intro h
    have hz := congrFun (congrFun h 0) 0
    change moduleSISMap sampleKey.A₂ (fun j i => (r₀ j i : ZMod 65537)) 0 0 +
      (bdlopA₂Dot sampleKey y₃ - poly1 3 * bdlopA₂Dot sampleKey y₂ -
        poly1 5 * bdlopA₂Dot sampleKey y₁).coeffs 0 = 0 at hz
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply] at hz
    rw [poly_coeffs0_mul, poly_coeffs0_mul] at hz
    simp only [bdlopA₂Dot, Negacyclic.coeffs_ofCoeffs, poly1] at hz
    rw [moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3,
      moduleSISMap_sampleA2_vec3] at hz
    revert hz
    decide
  · intro h
    have hz := congrFun (congrFun h 0) 0
    change moduleSISMap sampleKey.A₁ (fun j i => (y₁ j i : ZMod 65537)) 0 0 = 0 at hz
    rw [moduleSISMap_sampleA1_vec3] at hz
    revert hz
    decide
  · intro h
    have hz := congrFun (congrFun h 0) 0
    change moduleSISMap sampleKey.A₁ (fun j i => (y₀ j i : ZMod 65537)) 0 0 = 0 at hz
    rw [moduleSISMap_sampleA1_vec3] at hz
    revert hz
    decide
  · intro h
    have hz := congrArg (fun p : Negacyclic (ZMod 65537) 1 => p.coeffs 0) h
    change (bdlopA₂Dot sampleKey y₁ * bdlopA₂Dot sampleKey y₂).coeffs 0 +
      (bdlopA₂Dot sampleKey y₀).coeffs 0 = 0 at hz
    rw [poly_coeffs0_mul] at hz
    simp only [bdlopA₂Dot, Negacyclic.coeffs_ofCoeffs] at hz
    rw [moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3] at hz
    revert hz
    decide

private theorem mulVerify_of_unit (r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ : Fin 3 → Fin 1 → ℤ)
    (c : Fin 1 → ℤ)
    (hy₁ : ∀ j, |y₁ j 0| ≤ 1) (hy₂ : ∀ j, |y₂ j 0| ≤ 1)
    (hy₃ : ∀ j, |y₃ j 0| ≤ 1) (hy₀ : ∀ j, |y₀ j 0| ≤ 1)
    (hr₁ : ∀ j, |r₁ j 0| ≤ 1) (hr₂ : ∀ j, |r₂ j 0| ≤ 1)
    (hr₃ : ∀ j, |r₃ j 0| ≤ 1) (hr₀ : ∀ j, |r₀ j 0| ≤ 1)
    (hc : |c 0| ≤ 1) :
    BDLOPMulVerify sampleKey
      (bdlopCommit sampleKey (fun j i => (r₁ j i : ZMod 65537)) (fun _ _ => 3))
      (bdlopCommit sampleKey (fun j i => (r₂ j i : ZMod 65537)) (fun _ _ => 5))
      (bdlopCommit sampleKey (fun j i => (r₃ j i : ZMod 65537)) (fun _ _ => 15))
      2 (bdlopMulCommit sampleKey (poly1 3) (poly1 5) y₁ y₂ y₃ y₀ r₀) c
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c) := by
  have hrel : poly1 15 = poly1 3 * poly1 5 := by
    ext i
    fin_cases i
    change (15 : ZMod 65537) = (poly1 3 * poly1 5).coeffs 0
    rw [poly_coeffs0_mul]
    simp only [poly1, Negacyclic.coeffs_ofCoeffs]
    norm_num
  exact bdlop_mulProof_complete sampleKey r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀
    (poly1 3) (poly1 5) (poly1 15) c hrel
    (respond_abs_le_two y₁ r₁ c hy₁ hr₁ hc) (respond_abs_le_two y₂ r₂ c hy₂ hr₂ hc)
    (respond_abs_le_two y₃ r₃ c hy₃ hr₃ hc) (respond_abs_le_two y₀ r₀ c hy₀ hr₀ hc)

/-- Positive non-vacuity witness for the masked auxiliary-commitment multiplicative check:
all masks `wᵢ`, `v`, and `com₀` are nonzero, `bdlopMulVerify_bdlopMulSim` holds, and
`bdlop_mulProof_relaxedSound` takes the **left** `m₃ = m₁ * m₂` branch (`3 * 5 = 15`) directly
because `bdlopMulExtractSIS` vanishes on honest transcripts
(`bdlopMulExtractSIS_bdlopMulRespond`). -/
example :
    let r₁ := vec3 1 1 0
    let r₂ := vec3 0 1 1
    let r₃ := vec3 1 0 1
    let r₀ := vec3 (-1) 1 1
    let y₁ := vec3 1 0 1
    let y₂ := vec3 1 (-1) 0
    let y₃ := vec3 0 1 1
    let y₀ := vec3 1 1 (-1)
    let com₁ := bdlopCommit sampleKey (vec3Z 1 1 0) (fun _ _ => 3)
    let com₂ := bdlopCommit sampleKey (vec3Z 0 1 1) (fun _ _ => 5)
    let com₃ := bdlopCommit sampleKey (vec3Z 1 0 1) (fun _ _ => 15)
    let msg := bdlopMulCommit sampleKey (poly1 3) (poly1 5) y₁ y₂ y₃ y₀ r₀
    let c₁ : Fin 1 → ℤ := fun _ => 0
    let c₂ : Fin 1 → ℤ := fun _ => 1
    let resp₁ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₁
    let resp₂ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₂
    msg.com₀.t₁ ≠ 0 ∧ msg.com₀.t₂ ≠ 0 ∧ msg.w₁ ≠ 0 ∧ msg.w₀ ≠ 0 ∧ msg.v ≠ 0 ∧
      BDLOPMulVerify sampleKey com₁ com₂ com₃ 2 msg c₁ resp₁ ∧
      BDLOPMulVerify sampleKey com₁ com₂ com₃ 2
        (bdlopMulSim sampleKey com₁ com₂ com₃ msg.com₀ c₁ resp₁) c₁ resp₁ ∧
      (∃ hu₁₂ : IsUnit (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (c₁ - c₂))),
        bdlopMsgPoly (extractRelaxedMsg sampleKey com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)) =
          bdlopMsgPoly (extractRelaxedMsg sampleKey com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)) *
          bdlopMsgPoly (extractRelaxedMsg sampleKey com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂))) := by
  intro r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ com₁ com₂ com₃ msg c₁ c₂ resp₁ resp₂
  let c₃ : Fin 1 → ℤ := fun _ => -1
  let resp₃ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₃
  have hy₁ : ∀ j, |y₁ j 0| ≤ 1 := vec3_abs_le_one
  have hy₂ : ∀ j, |y₂ j 0| ≤ 1 := vec3_abs_le_one
  have hy₃ : ∀ j, |y₃ j 0| ≤ 1 := vec3_abs_le_one
  have hy₀ : ∀ j, |y₀ j 0| ≤ 1 := vec3_abs_le_one
  have hr₁ : ∀ j, |r₁ j 0| ≤ 1 := vec3_abs_le_one
  have hr₂ : ∀ j, |r₂ j 0| ≤ 1 := vec3_abs_le_one
  have hr₃ : ∀ j, |r₃ j 0| ≤ 1 := vec3_abs_le_one
  have hr₀ : ∀ j, |r₀ j 0| ≤ 1 := vec3_abs_le_one
  have hv1 := mulVerify_of_unit r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ c₁
    hy₁ hy₂ hy₃ hy₀ hr₁ hr₂ hr₃ hr₀ (by decide)
  have hv2 := mulVerify_of_unit r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ c₂
    hy₁ hy₂ hy₃ hy₀ hr₁ hr₂ hr₃ hr₀ (by decide)
  have hv3 := mulVerify_of_unit r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ c₃
    hy₁ hy₂ hy₃ hy₀ hr₁ hr₂ hr₃ hr₀ (by decide)
  have hsim := bdlopMulVerify_bdlopMulSim sampleKey com₁ com₂ com₃ msg.com₀ c₁ resp₁
    (respond_abs_le_two y₁ r₁ c₁ hy₁ hr₁ (by decide))
    (respond_abs_le_two y₂ r₂ c₁ hy₂ hr₂ (by decide))
    (respond_abs_le_two y₃ r₃ c₁ hy₃ hr₃ (by decide))
    (respond_abs_le_two y₀ r₀ c₁ hy₀ hr₀ (by decide))
  have hu₁₂ := isUnit_sub_const (q := 65537) c₁ c₂ (-1) (by decide)
  have hu₁₃ := isUnit_sub_const (q := 65537) c₁ c₃ 1 (by decide)
  have hu₂₃ := isUnit_sub_const (q := 65537) c₂ c₃ 32769 (by decide)
  have hc1 : ∀ i, |c₁ i| ≤ 1 := fun i => by fin_cases i; decide
  have hc2 : ∀ i, |c₂ i| ≤ 1 := fun i => by fin_cases i; decide
  have hc3 : ∀ i, |c₃ i| ≤ 1 := fun i => by fin_cases i; decide
  have hsound := bdlop_mulProof_relaxedSound (B_c := 1) sampleKey com₁ com₂ com₃ msg
    hc1 hc2 hc3 hu₁₂ hu₁₃ hu₂₃ hv1 hv2 hv3
  have hleft := hsound.resolve_right
    (fun h => h.1 (bdlopMulExtractSIS_bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₁ c₂ c₃))
  obtain ⟨hct₁, hct₂, hw₁, hw₀, hv⟩ := mulWitness_nonzero
  exact ⟨hct₁, hct₂, hw₁, hw₀, hv, hv1, hsim, hu₁₂, hleft.relation⟩

private def compKey : BDLOPKey 1 257 1 1 3 :=
  bdlopSystematicKey
    (show Matrix (Fin 1) (Fin (1 + 1)) (Fin 1 → ZMod 257) from
      fun _ j _ => if j.val = 0 then 16 else 17)
    (show Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 257) from fun _ _ _ => 7)

private def poly257 (x : ZMod 257) : Negacyclic (ZMod 257) 1 :=
  Negacyclic.ofCoeffs fun _ => x

private theorem compKey_A1_row (j : Fin 3) :
    compKey.A₁ 0 j 0 =
      if j.val = 0 then (1 : ZMod 257) else if j.val = 1 then 16 else 17 := by
  fin_cases j <;> decide

private theorem compKey_A2_row (j : Fin 3) :
    compKey.A₂ 0 j 0 =
      if j.val = 0 then (0 : ZMod 257) else if j.val = 1 then 1 else 7 := by
  fin_cases j <;> decide

private theorem moduleSISMap_compA1_vec3 (a b c : ℤ) :
    moduleSISMap compKey.A₁ (fun j i => (vec3 a b c j i : ZMod 257)) 0 0 =
      ((a + 16 * b + 17 * c : ℤ) : ZMod 257) := by
  rw [moduleSISMap_vec3]
  simp only [compKey_A1_row, vec3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  push_cast
  ring

private theorem moduleSISMap_compA2_vec3 (a b c : ℤ) :
    moduleSISMap compKey.A₂ (fun j i => (vec3 a b c j i : ZMod 257)) 0 0 =
      ((b + 7 * c : ℤ) : ZMod 257) := by
  rw [moduleSISMap_vec3]
  simp only [compKey_A2_row, vec3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  push_cast
  ring

private theorem compKey_sis_short :
    ModuleSIS.IsSolution compKey.A₁ (8 * 1 * 1 * 2) (vec3 1 1 (-1)) := by
  refine ⟨?_, fun j i => by fin_cases j <;> fin_cases i <;> decide, ?_⟩
  · intro h
    have h0 : vec3 1 1 (-1) 0 0 = 0 := congrFun (congrFun h 0) 0
    revert h0
    decide
  · ext i t
    fin_cases i
    fin_cases t
    change moduleSISMap compKey.A₁ (fun j s => (vec3 1 1 (-1) j s : ZMod 257)) 0 0 = 0
    rw [moduleSISMap_compA1_vec3]
    decide

private theorem compKey_maskedEval_shift (r y u : Fin 3 → Fin 1 → ℤ)
    (m : Fin 1 → Fin 1 → ZMod 257) (c : Fin 1 → ℤ) :
    (bdlopMaskedEval compKey
      (bdlopCommit compKey (fun j i => (r j i : ZMod 257)) m) c
      (bdlopOpeningRespond y r c + u)).coeffs 0 =
      (c 0 : ZMod 257) * m 0 0 -
        moduleSISMap compKey.A₂ (fun j i => (y j i : ZMod 257)) 0 0 -
        moduleSISMap compKey.A₂ (fun j i => (u j i : ZMod 257)) 0 0 := by
  simp only [bdlopMaskedEval, bdlopMsgPoly, bdlopA₂Dot, bdlopCommit,
    Negacyclic.coeffs_sub, Pi.sub_apply]
  rw [poly_coeffs0_mul]
  have hc : (Negacyclic.castPoly (q := 257) (Negacyclic.ofCoeffs c)).coeffs 0 = (c 0 : ZMod 257) :=
    rfl
  rw [hc]
  simp only [Pi.add_apply]
  rw [moduleSISMap_vec3, moduleSISMap_vec3, moduleSISMap_vec3, moduleSISMap_vec3]
  simp only [bdlopOpeningRespond, Pi.add_apply, negacyclicMul_d1]
  push_cast
  ring

private theorem extractRelaxedMsg_honest_d1 {q : ℕ} (key : BDLOPKey 1 q 1 1 3)
    (r y : Fin 3 → Fin 1 → ℤ) (m : ZMod q) {c₁ c₂ : Fin 1 → ℤ}
    (hu : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂)))) :
    (bdlopMsgPoly (extractRelaxedMsg key
      (bdlopCommit key (fun j i => (r j i : ZMod q)) (fun _ _ => m)) hu
      (bdlopOpeningRespond y r c₁ - bdlopOpeningRespond y r c₂))).coeffs 0 = m := by
  let com := bdlopCommit key (fun j i => (r j i : ZMod q)) (fun _ _ => m)
  have hspec := congrFun (congrFun (extractRelaxedMsg_spec key com hu
    (bdlopOpeningRespond y r c₁ - bdlopOpeningRespond y r c₂)) 0) 0
  have ht2 : com.t₂ 0 0 = moduleSISMap key.A₂ (fun j i => (r j i : ZMod q)) 0 0 + m := rfl
  simp only [Pi.add_apply, negacyclicMul_d1, ht2] at hspec
  have hsub :
      (fun j i => ((bdlopOpeningRespond y r c₁ - bdlopOpeningRespond y r c₂) j i : ZMod q)) =
        BDLOP.polyScale (fun _ => ((c₁ 0 - c₂ 0 : ℤ) : ZMod q)) (fun j i => (r j i : ZMod q)) := by
    funext j i
    fin_cases i
    simp only [Pi.sub_apply, bdlopOpeningRespond, Pi.add_apply, negacyclicMul_d1, BDLOP.polyScale]
    push_cast
    ring
  rw [hsub, BDLOP.moduleSISMap_polyScale] at hspec
  simp only [BDLOP.polyScale, negacyclicMul_d1] at hspec
  have hcsub : ((c₁ - c₂) 0 : ZMod q) = ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) := rfl
  rw [hcsub] at hspec
  have hcancel : ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) *
      (extractRelaxedMsg key com hu
        (bdlopOpeningRespond y r c₁ - bdlopOpeningRespond y r c₂) 0 0 - m) = 0 := by
    linear_combination hspec
  have hunit0 : IsUnit ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) := by
    obtain ⟨u, hu'⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : Negacyclic (ZMod q) 1).coeffs 0, ?_⟩
    have hmul := congrArg (fun p : Negacyclic (ZMod q) 1 => p.coeffs 0) u.mul_inv
    rw [hu', poly_coeffs0_mul] at hmul
    change ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) * (↑u⁻¹ : Negacyclic (ZMod q) 1).coeffs 0 = _ at hmul
    simpa only [Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte] using hmul
  exact sub_eq_zero.mp (hunit0.mul_right_eq_zero.mp hcancel)

/-- Positive compressing-regime witness (`d = 1, q = 257, β = 16`, where `17^3 = 4913 > 257` and
`compKey_sis_short` proves `∃ z, ModuleSIS.IsSolution compKey.A₁ 16 z` holds unconditionally):
on honest transcripts `bdlopMulExtractSIS` vanishes, so `bdlop_mulProof_relaxedSound` still
extracts the left `m₃ = m₁ * m₂` branch. -/
example :
    let r₁ := vec3 1 1 0
    let r₂ := vec3 0 1 1
    let r₃ := vec3 1 0 1
    let r₀ := vec3 0 1 0
    let y₁ := vec3 1 0 1
    let y₂ := vec3 1 (-1) 0
    let y₃ := vec3 0 1 1
    let y₀ := vec3 0 0 1
    let com₁ := bdlopCommit compKey (fun j i => (r₁ j i : ZMod 257)) (fun _ _ => 3)
    let com₂ := bdlopCommit compKey (fun j i => (r₂ j i : ZMod 257)) (fun _ _ => 5)
    let com₃ := bdlopCommit compKey (fun j i => (r₃ j i : ZMod 257)) (fun _ _ => 15)
    let msg := bdlopMulCommit compKey (poly257 3) (poly257 5) y₁ y₂ y₃ y₀ r₀
    let c₁ : Fin 1 → ℤ := fun _ => 0
    let c₂ : Fin 1 → ℤ := fun _ => 1
    let c₃ : Fin 1 → ℤ := fun _ => -1
    let resp₁ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₁
    let resp₂ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₂
    let resp₃ := bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₃
    (∃ z, ModuleSIS.IsSolution compKey.A₁ (8 * 1 * 1 * 2) z) ∧
      BDLOPMulVerify compKey com₁ com₂ com₃ 2 msg c₁ resp₁ ∧
      bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃ = 0 ∧
      (∃ hu₁₂ : IsUnit (Negacyclic.castPoly (q := 257) (Negacyclic.ofCoeffs (c₁ - c₂))),
        BDLOPTripleRelaxedExtraction compKey com₁ com₂ com₃
          (bdlopExtractedOpening compKey com₁ hu₁₂ resp₁.z₁ resp₂.z₁)
          (bdlopExtractedOpening compKey com₂ hu₁₂ resp₁.z₂ resp₂.z₂)
          (bdlopExtractedOpening compKey com₃ hu₁₂ resp₁.z₃ resp₂.z₃)
          2 4 (fun m₁ m₂ m₃ => m₃ = m₁ * m₂)) := by
  intro r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ com₁ com₂ com₃ msg c₁ c₂ c₃ resp₁ resp₂ resp₃
  have hrel : poly257 15 = poly257 3 * poly257 5 := by
    ext i
    fin_cases i
    change (15 : ZMod 257) = (poly257 3 * poly257 5).coeffs 0
    rw [poly_coeffs0_mul]
    decide
  have mkV (c : Fin 1 → ℤ) (hc : |c 0| ≤ 1) :=
    bdlop_mulProof_complete compKey r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ (poly257 3) (poly257 5) (poly257 15) c
      hrel (respond_abs_le_two y₁ r₁ c vec3_abs_le_one vec3_abs_le_one hc)
      (respond_abs_le_two y₂ r₂ c vec3_abs_le_one vec3_abs_le_one hc)
      (respond_abs_le_two y₃ r₃ c vec3_abs_le_one vec3_abs_le_one hc)
      (respond_abs_le_two y₀ r₀ c vec3_abs_le_one vec3_abs_le_one hc)
  have hv1 := mkV c₁ (by decide)
  have hu₁₂ := isUnit_sub_const (q := 257) c₁ c₂ (-1) (by decide)
  have hu₁₃ := isUnit_sub_const (q := 257) c₁ c₃ 1 (by decide)
  have hu₂₃ := isUnit_sub_const (q := 257) c₂ c₃ 129 (by decide)
  have hzero := bdlopMulExtractSIS_bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₁ c₂ c₃
  have hsound := bdlop_mulProof_relaxedSound (B_c := 1) compKey com₁ com₂ com₃ msg
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    hu₁₂ hu₁₃ hu₂₃ hv1 (mkV c₂ (by decide)) (mkV c₃ (by decide))
  exact ⟨⟨_, compKey_sis_short⟩, hv1, hzero, hu₁₂, hsound.resolve_right (fun h => h.1 hzero)⟩

private def compCheatResp (c : Fin 1 → ℤ) (δ : Fin 3 → Fin 1 → ℤ) : BDLOPMulResponse 1 3 :=
  { bdlopMulRespond (vec3 1 0 1) (vec3 1 (-1) 0) (vec3 0 1 1) (vec3 0 0 1)
      (vec3 1 1 0) (vec3 0 1 1) (vec3 1 0 1) (vec3 0 1 0) c with
    z₀ := bdlopOpeningRespond (vec3 0 0 1) (vec3 0 1 0) c + δ }

private theorem compKey_mulVerify_cheat (δ : Fin 3 → Fin 1 → ℤ) (c : Fin 1 → ℤ)
    (hδA1 : moduleSISMap compKey.A₁ (fun j i => (δ j i : ZMod 257)) = 0)
    (hδbd : ∀ j i, |(bdlopOpeningRespond (vec3 0 0 1) (vec3 0 1 0) c + δ) j i| ≤ (2 : ℕ))
    (hbal : (c 0 : ZMod 257) * (c 0 : ZMod 257) * 6 +
      moduleSISMap compKey.A₂ (fun j i => (δ j i : ZMod 257)) 0 0 = 0)
    (hc : |c 0| ≤ 1 := by decide) :
    BDLOPMulVerify compKey
      (bdlopCommit compKey (fun j i => (vec3 1 1 0 j i : ZMod 257)) (fun _ _ => 3))
      (bdlopCommit compKey (fun j i => (vec3 0 1 1 j i : ZMod 257)) (fun _ _ => 5))
      (bdlopCommit compKey (fun j i => (vec3 1 0 1 j i : ZMod 257)) (fun _ _ => 9))
      2 (bdlopMulCommit compKey (poly257 3) (poly257 5)
        (vec3 1 0 1) (vec3 1 (-1) 0) (vec3 0 1 1) (vec3 0 0 1) (vec3 0 1 0)) c
      (compCheatResp c δ) := by
  have hrel : poly257 15 = poly257 3 * poly257 5 := by
    ext i
    fin_cases i
    change (15 : ZMod 257) = (poly257 3 * poly257 5).coeffs 0
    rw [poly_coeffs0_mul]
    decide
  have hv := bdlop_mulProof_complete compKey (vec3 1 1 0) (vec3 0 1 1) (vec3 1 0 1) (vec3 0 1 0)
    (vec3 1 0 1) (vec3 1 (-1) 0) (vec3 0 1 1) (vec3 0 0 1) (poly257 3) (poly257 5) (poly257 15) c
    hrel (respond_abs_le_two _ _ c vec3_abs_le_one vec3_abs_le_one hc)
    (respond_abs_le_two _ _ c vec3_abs_le_one vec3_abs_le_one hc)
    (respond_abs_le_two _ _ c vec3_abs_le_one vec3_abs_le_one hc)
    (respond_abs_le_two _ _ c vec3_abs_le_one vec3_abs_le_one hc)
  refine ⟨hv.opening₁, hv.opening₂, ⟨hv.opening₃.z_bound, hv.opening₃.binding_eq⟩, ⟨hδbd, ?_⟩, ?_⟩
  · have hsum : (fun j i =>
        (((bdlopOpeningRespond (vec3 0 0 1) (vec3 0 1 0) c + δ) j i : ℤ) : ZMod 257)) =
        (fun j i => (bdlopOpeningRespond (vec3 0 0 1) (vec3 0 1 0) c j i : ZMod 257)) +
          fun j i => (δ j i : ZMod 257) := by
      funext j i
      exact Int.cast_add _ _
    dsimp only [compCheatResp]
    rw [hsum, moduleSISMap_add, hδA1, add_zero]
    exact hv.opening₀.binding_eq
  · ext i
    fin_cases i
    change (bdlopMaskedEval compKey _ c _ * bdlopMaskedEval compKey _ c _).coeffs 0 -
      (Negacyclic.castPoly (q := 257) (Negacyclic.ofCoeffs c) *
        bdlopMaskedEval compKey _ c _).coeffs 0 -
      (bdlopMaskedEval compKey _ c _).coeffs 0 = _
    rw [poly_coeffs0_mul, poly_coeffs0_mul]
    have hA2_0 : moduleSISMap compKey.A₂ (fun _ _ => ((0 : ℤ) : ZMod 257)) 0 0 = 0 := by
      rw [moduleSISMap_vec3]
      simp only [Int.cast_zero, mul_zero, add_zero]
    have he1 := compKey_maskedEval_shift (vec3 1 1 0) (vec3 1 0 1) 0 (fun _ _ => 3) c
    have he2 := compKey_maskedEval_shift (vec3 0 1 1) (vec3 1 (-1) 0) 0 (fun _ _ => 5) c
    have he3 := compKey_maskedEval_shift (vec3 1 0 1) (vec3 0 1 1) 0 (fun _ _ => 9) c
    have he0 := compKey_maskedEval_shift (vec3 0 1 0) (vec3 0 0 1) δ
      (fun _ => (bdlopA₂Dot compKey (vec3 0 1 1) - poly257 3 * bdlopA₂Dot compKey (vec3 1 (-1) 0) -
        poly257 5 * bdlopA₂Dot compKey (vec3 1 0 1)).coeffs) c
    simp only [add_zero, Pi.zero_apply, hA2_0, sub_zero] at he1 he2 he3
    dsimp only [compCheatResp, bdlopMulRespond, bdlopMulCommit]
    change _ * _ - (c 0 : ZMod 257) * _ - _ =
      (bdlopA₂Dot compKey (vec3 1 0 1) * bdlopA₂Dot compKey (vec3 1 (-1) 0)).coeffs 0 +
        (bdlopA₂Dot compKey (vec3 0 0 1)).coeffs 0
    rw [he1, he2, he3, he0, poly_coeffs0_mul]
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, poly_coeffs0_mul, bdlopA₂Dot, poly257,
      Negacyclic.coeffs_ofCoeffs]
    linear_combination hbal

/-- Negative/inconsistent-opening witness on the compressing key `compKey`: a cheating prover
commits to the false product `m₃ = 9 ≠ 3 * 5 = 15 (mod 257)` and shifts `resp₂.z₀, resp₃.z₀` by
the kernel vector `u = vec3 1 1 (-1)` so all three `BDLOPMulVerify` transcripts accept, the left
extraction branch is provably false, and `bdlopMulExtractSIS` returns the genuine
`ModuleSIS.IsSolution` `vec3 (-2) (-2) 2`. -/
example :
    let com₁ := bdlopCommit compKey (fun j i => (vec3 1 1 0 j i : ZMod 257)) (fun _ _ => 3)
    let com₂ := bdlopCommit compKey (fun j i => (vec3 0 1 1 j i : ZMod 257)) (fun _ _ => 5)
    let com₃Bad := bdlopCommit compKey (fun j i => (vec3 1 0 1 j i : ZMod 257)) (fun _ _ => 9)
    let msg := bdlopMulCommit compKey (poly257 3) (poly257 5)
      (vec3 1 0 1) (vec3 1 (-1) 0) (vec3 0 1 1) (vec3 0 0 1) (vec3 0 1 0)
    let c₁ : Fin 1 → ℤ := fun _ => 0
    let c₂ : Fin 1 → ℤ := fun _ => 1
    let c₃ : Fin 1 → ℤ := fun _ => -1
    let resp₁ := compCheatResp c₁ 0
    let resp₂ := compCheatResp c₂ (vec3 1 1 (-1))
    let resp₃ := compCheatResp c₃ (vec3 1 1 (-1))
    BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₁ resp₁ ∧
      BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₂ resp₂ ∧
      BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₃ resp₃ ∧
      bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃ = vec3 (-2) (-2) 2 ∧
      ModuleSIS.IsSolution compKey.A₁ (8 * 1 * 1 * 2)
        (bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃) ∧
      (∀ hu₁₂ : IsUnit (Negacyclic.castPoly (q := 257) (Negacyclic.ofCoeffs (c₁ - c₂))),
        ¬ BDLOPTripleRelaxedExtraction compKey com₁ com₂ com₃Bad
          (bdlopExtractedOpening compKey com₁ hu₁₂ resp₁.z₁ resp₂.z₁)
          (bdlopExtractedOpening compKey com₂ hu₁₂ resp₁.z₂ resp₂.z₂)
          (bdlopExtractedOpening compKey com₃Bad hu₁₂ resp₁.z₃ resp₂.z₃)
          2 4 (fun m₁ m₂ m₃ => m₃ = m₁ * m₂)) := by
  intro com₁ com₂ com₃Bad msg c₁ c₂ c₃ resp₁ resp₂ resp₃
  have huA1 : moduleSISMap compKey.A₁ (fun j i => (vec3 1 1 (-1) j i : ZMod 257)) = 0 :=
    compKey_sis_short.2.2
  have huA2 : moduleSISMap compKey.A₂ (fun j i => (vec3 1 1 (-1) j i : ZMod 257)) 0 0 = -6 := by
    rw [moduleSISMap_compA2_vec3]
    decide
  have hv1 : BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₁ resp₁ :=
    compKey_mulVerify_cheat 0 c₁
      (by ext i t
          simp only [Pi.zero_apply, Int.cast_zero, moduleSISMap, Finset.sum_apply,
            negacyclicMul_d1, mul_zero, Finset.sum_const_zero])
      (fun j i => by fin_cases j <;> fin_cases i <;> decide)
      (by simp only [c₁, Int.cast_zero, zero_mul, Pi.zero_apply, moduleSISMap, Finset.sum_apply,
        negacyclicMul_d1, mul_zero, Finset.sum_const_zero, add_zero])
  have hv2 : BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₂ resp₂ :=
    compKey_mulVerify_cheat (vec3 1 1 (-1)) c₂ huA1
      (fun j i => by fin_cases j <;> fin_cases i <;> decide)
      (by rw [huA2]
          decide)
  have hv3 : BDLOPMulVerify compKey com₁ com₂ com₃Bad 2 msg c₃ resp₃ :=
    compKey_mulVerify_cheat (vec3 1 1 (-1)) c₃ huA1
      (fun j i => by fin_cases j <;> fin_cases i <;> decide)
      (by rw [huA2]
          decide)
  have hu₁₂ := isUnit_sub_const (q := 257) c₁ c₂ (-1) (by decide)
  have hu₁₃ := isUnit_sub_const (q := 257) c₁ c₃ 1 (by decide)
  have hu₂₃ := isUnit_sub_const (q := 257) c₂ c₃ 129 (by decide)
  have hnoLeft : ∀ hu : IsUnit (Negacyclic.castPoly (q := 257) (Negacyclic.ofCoeffs (c₁ - c₂))),
      ¬ BDLOPTripleRelaxedExtraction compKey com₁ com₂ com₃Bad
        (bdlopExtractedOpening compKey com₁ hu resp₁.z₁ resp₂.z₁)
        (bdlopExtractedOpening compKey com₂ hu resp₁.z₂ resp₂.z₂)
        (bdlopExtractedOpening compKey com₃Bad hu resp₁.z₃ resp₂.z₃)
        2 4 (fun m₁ m₂ m₃ => m₃ = m₁ * m₂) := by
    intro hu htr
    have hrel0 := congrArg (fun p : Negacyclic (ZMod 257) 1 => p.coeffs 0) htr.relation
    dsimp only [bdlopExtractedOpening, com₁, com₂, com₃Bad, resp₁, resp₂, compCheatResp,
      bdlopMulRespond] at hrel0
    rw [poly_coeffs0_mul, extractRelaxedMsg_honest_d1, extractRelaxedMsg_honest_d1,
      extractRelaxedMsg_honest_d1] at hrel0
    revert hrel0
    decide
  have hsound := bdlop_mulProof_relaxedSound (B_c := 1) compKey com₁ com₂ com₃Bad msg
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    hu₁₂ hu₁₃ hu₂₃ hv1 hv2 hv3
  have hex : bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃ = vec3 (-2) (-2) 2 := by
    funext j i
    fin_cases j <;> fin_cases i <;> decide
  exact ⟨hv1, hv2, hv3, hex, hsound.resolve_left (hnoLeft hu₁₂), hnoLeft⟩

/-- Positive witness for `bdlop_relaxedOpening_of_augmentedSolution`: embedding `r₁ = ![1, 1, 0]`
for `com₁` as `w = Fin.snoc r₁ 1` yields a `ModuleSIS.IsSolution` of
`bdlopAugmentedMatrix sampleKey.A₁ com₁.t₁`, from which a relaxed opening is extracted. -/
example :
    let r₁ := vec3 1 1 0
    let com₁ := bdlopCommit sampleKey (vec3Z 1 1 0) (fun _ _ => 3)
    let w : Fin (3 + 1) → Fin 1 → ℤ := Fin.snoc r₁ (fun _ => 1)
    ModuleSIS.IsSolution (bdlopAugmentedMatrix sampleKey.A₁ com₁.t₁) 1 w ∧
      ∃ hunit : IsUnit (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (w (Fin.last 3)))),
        IsBDLOPRelaxedOpening sampleKey com₁
          ⟨w (Fin.last 3), Fin.init w,
            extractRelaxedMsg sampleKey com₁ hunit (Fin.init w)⟩ 1 1 := by
  intro r₁ com₁ w
  have hsol : ModuleSIS.IsSolution (bdlopAugmentedMatrix sampleKey.A₁ com₁.t₁) 1 w := by
    refine ⟨?_, fun j i => ?_, ?_⟩
    · intro h
      have h3 : w (Fin.last 3) 0 = 0 := congrFun (congrFun h (Fin.last 3)) 0
      simp only [w, Fin.snoc_last] at h3
      revert h3; decide
    · fin_cases i
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [w, Fin.snoc_last]; decide
      · simp only [w, Fin.snoc_castSucc, r₁, vec3]
        fin_cases j' <;> decide
    · ext i t
      fin_cases i; fin_cases t
      have hsnoc : (fun j s => (w j s : ZMod 65537)) =
          Fin.snoc (vec3Z 1 1 0) (fun _ => 1) := by
        funext j s
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [w, Fin.snoc_last, Int.cast_one]
        · simp only [w, Fin.snoc_castSucc, vec3Z, r₁]
      rw [hsnoc, moduleSISMap_bdlopAugmentedMatrix]
      change moduleSISMap sampleKey.A₁ (vec3Z 1 1 0) 0 0 -
        negacyclicMul (fun _ => 1) (moduleSISMap sampleKey.A₁ (vec3Z 1 1 0) 0) 0 = 0
      rw [negacyclicMul_d1, one_mul, sub_self]
  have hunit : IsUnit (Negacyclic.castPoly (q := 65537)
      (Negacyclic.ofCoeffs (w (Fin.last 3)))) := by
    change IsUnit (Negacyclic.castPoly (q := 65537)
      (Negacyclic.ofCoeffs (fun _ : Fin 1 => (1 : ℤ))))
    exact isUnit_cast_const 1 1 (by decide)
  exact ⟨hsol, hunit, bdlop_relaxedOpening_of_augmentedSolution sampleKey com₁ hsol hunit⟩

/-- Evaluate `bdlopMaskedEval sampleKey cm` at unit challenge `c = 1`. -/
private theorem bdlopMaskedEval_c1_eq (cm : BDLOPCommitment 1 65537 1 1)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    (bdlopMaskedEval sampleKey cm (fun _ => 1)
      (bdlopOpeningRespond (vec3 a₁ b₁ c₁) (vec3 a₂ b₂ c₂) (fun _ => 1))).coeffs 0 =
      cm.t₂ 0 0 - ((b₁ + b₂ + 7 * (c₁ + c₂) : ℤ) : ZMod 65537) := by
  simp only [bdlopMaskedEval, bdlopMsgPoly, bdlopA₂Dot, bdlopOpeningRespond,
    Negacyclic.coeffs_sub, Pi.sub_apply, Pi.add_apply]
  have hcast : Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (fun _ : Fin 1 => (1 : ℤ))) =
      Negacyclic.ofCoeffs (fun _ => (1 : ZMod 65537)) := by
    ext i
    rfl
  rw [hcast, poly_coeffs0_mul]
  simp only [one_mul, negacyclicMul_d1]
  have hr' :
      (fun j i => ((vec3 a₁ b₁ c₁ j i + vec3 a₂ b₂ c₂ j 0 : ℤ) : ZMod 65537)) =
        fun j i => (vec3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) j i : ZMod 65537) := by
    funext j t
    fin_cases t
    fin_cases j
    · simp [vec3]
    · simp [vec3]
    · simp [vec3]
  rw [hr', moduleSISMap_sampleA2_vec3]

/-- Negative boundary witness: a zero relaxation factor `fBar = 0` cannot satisfy
`IsBDLOPRelaxedOpening`, and an invalid product commitment (`m₃' = 16 ≠ 3 * 5`) fails
`BDLOPMulVerify` at nonzero challenge `c = 1`. -/
example :
    let r₁ := vec3 1 1 0
    let r₂ := vec3 0 1 1
    let r₃ := vec3 1 0 1
    let r₀ := vec3 (-1) 1 1
    let y₁ := vec3 1 0 1
    let y₂ := vec3 1 (-1) 0
    let y₃ := vec3 0 1 1
    let y₀ := vec3 1 1 (-1)
    let com₁ := bdlopCommit sampleKey (vec3Z 1 1 0) (fun _ _ => 3)
    let com₂ := bdlopCommit sampleKey (vec3Z 0 1 1) (fun _ _ => 5)
    let com₃Bad := bdlopCommit sampleKey (vec3Z 1 0 1) (fun _ _ => 16)
    let msg := bdlopMulCommit sampleKey (poly1 3) (poly1 5) y₁ y₂ y₃ y₀ r₀
    let c : Fin 1 → ℤ := fun _ => 1
    ¬ IsBDLOPRelaxedOpening sampleKey com₁ ⟨0, 0, 0⟩ 1 1 ∧
      ¬ BDLOPMulVerify sampleKey com₁ com₂ com₃Bad 2 msg c
          (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c) := by
  intro r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ com₁ com₂ com₃Bad msg c
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨u, hu'⟩ := h.isUnit_fBar
    have h1 : (0 : Negacyclic (ZMod 65537) 1) * ↑u⁻¹ = 1 := by
      have h0 : Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs (0 : Fin 1 → ℤ)) = 0 := by
        ext i
        rfl
      rw [← h0, ← hu']
      exact u.mul_inv
    rw [zero_mul] at h1
    have h01 := congrArg (fun p : Negacyclic (ZMod 65537) 1 => p.coeffs 0) h1
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, Negacyclic.coeffs_one] at h01
    revert h01
    decide
  · intro hv
    have heq := congrArg (fun p : Negacyclic (ZMod 65537) 1 => p.coeffs 0) hv.relation_eq
    change (bdlopMaskedEval sampleKey com₁ c _ * bdlopMaskedEval sampleKey com₂ c _).coeffs 0 -
      (Negacyclic.castPoly (q := 65537) (Negacyclic.ofCoeffs c) *
        bdlopMaskedEval sampleKey com₃Bad c _).coeffs 0 -
      (bdlopMaskedEval sampleKey msg.com₀ c _).coeffs 0 = msg.v.coeffs 0 at heq
    dsimp only [bdlopMulRespond, c, r₁, r₂, r₃, r₀, y₁, y₂, y₃, y₀] at heq
    rw [poly_coeffs0_mul, poly_coeffs0_mul, bdlopMaskedEval_c1_eq, bdlopMaskedEval_c1_eq,
      bdlopMaskedEval_c1_eq, bdlopMaskedEval_c1_eq] at heq
    have hc1 : (Negacyclic.castPoly (q := 65537)
        (Negacyclic.ofCoeffs (fun _ : Fin 1 => (1 : ℤ)))).coeffs 0 = 1 := rfl
    rw [hc1, one_mul] at heq
    simp only [com₁, com₂, com₃Bad, msg, bdlopMulCommit, bdlopCommit, bdlopA₂Dot,
      Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.sub_apply, Pi.add_apply] at heq
    rw [poly_coeffs0_mul, poly_coeffs0_mul, poly_coeffs0_mul] at heq
    simp only [Negacyclic.coeffs_ofCoeffs, poly1] at heq
    rw [moduleSISMap_sampleA2_vec3Z, moduleSISMap_sampleA2_vec3Z, moduleSISMap_sampleA2_vec3Z,
      moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3,
      moduleSISMap_sampleA2_vec3, moduleSISMap_sampleA2_vec3] at heq
    revert heq
    decide

/-- External-`module` unfolding and non-vacuity witnesses for `BDLOPBindingAdversary.IsPPT`:
downstream modules can unfold `𝒜.IsPPT` definitionally and construct a concrete PPT adversary. -/
example :
    let zeroOp : BDLOPRelaxedOpening 1 65537 1 1 3 :=
      { fBar := 0, r := 0, m := 0 }
    let zeroOut : BDLOPBindingOutput 1 65537 1 1 3 :=
      { com := { t₁ := 0, t₂ := 0 }, opening₁ := zeroOp, opening₂ := zeroOp }
    let 𝒜 : BDLOPBindingAdversary (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 65537) := fun _ _ => pure zeroOut
    (𝒜.IsPPT ↔
      Cslib.Probability.IsPPTOn
        (BDLOPBindingInput.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 65537))
        Turing.MultiTapeTM.encBits fun x => encodeBDLOPBindingOutput <$> 𝒜 x.secParam x.key) ∧
      𝒜.IsPPT := by
  intro zeroOp zeroOut 𝒜
  refine ⟨Iff.rfl, ?_⟩
  change Cslib.Probability.IsPPTOn _ _ fun _ => pure (encodeBDLOPBindingOutput zeroOut)
  exact (Turing.MultiTapeTM.ComputableInPolyTime.const
    (encodeBDLOPBindingOutput zeroOut)).isPPTOn

/-! ### Growing Power-of-2 Cyclotomic Schedule and Shared Ternary Law -/

private def growingD (κ : ℕ) : ℕ := 2 ^ Nat.log 2 (κ + 4)

private def growingQ (κ : ℕ) : ℕ := 64 * (growingD κ) ^ 3 + 1

private instance (κ : ℕ) : NeZero (growingQ κ) := ⟨by dsimp only [growingQ]; omega⟩

private theorem growing_bounds (κ : ℕ) :
    4 ≤ growingD κ ∧ growingD κ ≤ κ + 4 ∧ 7 < growingQ κ := by
  have hlog : 2 ≤ Nat.log 2 (κ + 4) := Nat.le_log_of_pow_le one_lt_two (by omega)
  have h4 : 4 ≤ growingD κ :=
    (show (4 : ℕ) = 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) hlog)
  have hle : growingD κ ≤ κ + 4 := Nat.pow_log_le_self 2 (by omega)
  have hcube : growingD κ ≤ growingD κ ^ 3 := le_self_pow₀ (by omega) (by decide)
  exact ⟨h4, hle, by dsimp only [growingQ]; omega⟩

private theorem four_mul_add_four_lt_two_pow {κ : ℕ} (hκ : 7 ≤ κ) : 4 * (κ + 4) < 2 ^ κ := by
  induction κ, hκ using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private theorem growing_slack_lt_half {κ : ℕ} (hκ : 7 ≤ κ) :
    2 * (((1 * 1 * growingD κ : ℕ) : NNReal) / 2 ^ κ) < 1 / 2 := by
  have hd : growingD κ ≤ κ + 4 := (growing_bounds κ).2.1
  have hpow : 4 * (κ + 4) < 2 ^ κ := four_mul_add_four_lt_two_pow hκ
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have hcast : (4 * growingD κ : ℝ) < (2 : ℝ) ^ κ := by
    exact_mod_cast (by omega : 4 * growingD κ < 2 ^ κ)
  linarith

private theorem computableInPolyTime_growingD :
    Turing.MultiTapeTM.ComputableInPolyTime growingD
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.two_pow_unary
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        Turing.MultiTapeTM.ComputableInPolyTime.id'
        (Turing.MultiTapeTM.ComputableInPolyTime.const 4)))
    (Turing.MultiTapeTM.PolyBounded.of_forall_le 4 1 fun κ => by
      have h := (growing_bounds κ).2.1
      simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate, pow_one]
      change growingD κ ≤ 4 * (κ + 1)
      omega)

private theorem computableInPolyTime_growingQ :
    Turing.MultiTapeTM.ComputableInPolyTime growingQ
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
  have hdBin : Turing.MultiTapeTM.ComputableInPolyTime growingD
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_growingD
  unfold growingQ
  polytime

private theorem computableInPolyTime_zeroPolyVecResidues_growing :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => polyVecResidues (0 : Fin 1 → Fin (growingD κ) → ZMod (growingQ κ)))
      Turing.MultiTapeTM.encUnary encPolyVecResidues := by
  have heq : (fun κ => polyVecResidues (0 : Fin 1 → Fin (growingD κ) → ZMod (growingQ κ))) =
      fun κ => [List.replicate (growingD κ) 0] := by
    funext κ
    simp [polyVecResidues, polyResidues, List.ofFn_const]
  rw [heq]
  have _ := computableInPolyTime_growingD
  realize_ppt

/-- Uniform ternary vector law on `{-1, 0, 1}^{r × d}` reduced modulo `q`. -/
private noncomputable def ternaryVecLaw (r d q : ℕ) : PMF (Fin r → Fin d → ZMod q) :=
  (Probability.PMF.uniformOfFintype (Fin r → Fin d → Fin 3)).map fun v j i =>
    (((v j i : ℤ) - 1 : ℤ) : ZMod q)

private theorem ternaryVecLaw_mem_support {r d q : ℕ} {x : Fin r → Fin d → ZMod q}
    (hx : x ∈ (ternaryVecLaw r d q).support) :
    ∃ v : Fin r → Fin d → ℤ,
      (∀ j i, |v j i| ≤ (1 : ℕ)) ∧ (fun j i => (v j i : ZMod q)) = x := by
  rw [ternaryVecLaw, PMF.mem_support_map_iff] at hx
  obtain ⟨u, -, rfl⟩ := hx
  refine ⟨fun j i => (u j i : ℤ) - 1, fun j i => ?_, rfl⟩
  have hu := (u j i).isLt
  dsimp only
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem ternary_short_opening {d q : ℕ} (key : BDLOPKey d q 1 1 3)
    (m : Fin 1 → Fin d → ZMod q) {r₁ r₂ r₃ : Fin 1 → Fin d → ZMod q}
    (h₁ : r₁ ∈ (ternaryVecLaw 1 d q).support) (h₂ : r₂ ∈ (ternaryVecLaw 1 d q).support)
    (h₃ : r₃ ∈ (ternaryVecLaw 1 d q).support) :
    ∃ r : Fin 3 → Fin d → ℤ,
      IsBDLOPRelaxedOpening key (bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) m)
        ⟨(1 : Negacyclic ℤ d).coeffs, r, m⟩ 1 1 := by
  obtain ⟨v₁, hv₁, rfl⟩ := ternaryVecLaw_mem_support h₁
  obtain ⟨v₂, hv₂, rfl⟩ := ternaryVecLaw_mem_support h₂
  obtain ⟨v₃, hv₃, rfl⟩ := ternaryVecLaw_mem_support h₃
  let r : Fin 3 → Fin d → ℤ := Fin.append v₁ (Fin.append v₂ v₃)
  have hcast : (fun j i => (r j i : ZMod q)) =
      Fin.append (fun j i => (v₁ j i : ZMod q))
        (Fin.append (fun j i => (v₂ j i : ZMod q)) (fun j i => (v₃ j i : ZMod q))) := by
    funext j i
    fin_cases j <;> rfl
  have hbd : ∀ j i, |r j i| ≤ (1 : ℕ) := fun j i => by
    fin_cases j
    · exact hv₁ 0 i
    · exact hv₂ 0 i
    · exact hv₃ 0 i
  refine ⟨r, ?_⟩
  rw [← hcast]
  exact bdlopCommit_isBDLOPRelaxedOpening key r m le_rfl hbd

/-! ### Full-`ControlProfile`-Gated Finite-Control Binding and Hiding Witnesses -/

open Classical in
/-- Concrete `< 1` finite-control BDLOP binding instantiation on the growing compressing schedule
`(n_b = l = k_s = 1, d = growingD, q = growingQ, prec κ = κ, β_f = β_r = 1)` via
`bdlopBindingControlWithin_of_hermiteSIS`: gates `ε` on the full `ControlProfile` (`tapes`,
`states`, and pointwise `profile`) through `samplePrepareControlProfile` and `wrapControlProfile`,
referencing all eight hoisted overhead constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)`. -/
example :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ₀ : ℕ), 7 ≤ κ₀ → ∀ (B : Probability.ControlTime.ControlProfile),
        let B_sis := Probability.ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
          (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂ B)
        let ε : ℕ → Probability.ControlTime.ControlProfile → NNReal := fun κ B' =>
          if κ = κ₀ ∧ B'.tapes ≤ B_sis.tapes ∧ B'.states ≤ B_sis.states ∧
              ∀ m, B'.profile m ≤ B_sis.profile m then
            1 / 4
          else 1
        Game.SuccWithin
          (fun (S : (bdlopSISParams (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
              (fun _ => 1) (fun _ => 1) (fun _ => inferInstance)).HermiteSolver) κ =>
            ProbComp.eval (ModuleSIS.hermiteExperiment (2 * growingD κ * 1 * 1) (S κ)))
          (WithinHermiteModuleSISControl (bdlopSISParams (fun _ => 1) (fun _ => 1) (fun _ => 1)
            growingD growingQ (fun _ => 1) (fun _ => 1) (fun _ => inferInstance))) ε →
        ∀ (𝒜 : BDLOPBindingAdversary (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ),
          WithinBDLOPBindingControl (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
            κ₀ B 𝒜 →
          Game.succProbability (ProbComp.eval
            (bdlopBindingExperiment 1 1 (𝒜 κ₀))) < 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hred⟩ :=
    bdlopBindingControlWithin_of_hermiteSIS (fun _ => 1) (fun _ => 1) (fun _ => 1)
      growingD growingQ id (fun _ => inferInstance)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
      Turing.MultiTapeTM.ComputableInPolyTime.id'
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ₀ hκ₀ B => ?_⟩
  intro B_sis ε hSIS 𝒜 h𝒜
  have hle := hred (fun _ => 1) (fun _ => 1) hSIS κ₀ B 𝒜 h𝒜
  have hε : ε κ₀ B_sis = 1 / 4 := by
    simp only [ε, le_rfl, forall_const, and_self, ↓reduceIte]
  have hslack := growing_slack_lt_half hκ₀
  have hlt : (1 / 4 : NNReal) + ((1 * 1 * growingD κ₀ : ℕ) : NNReal) / 2 ^ κ₀ < 1 := by
    rw [← NNReal.coe_lt_coe] at hslack ⊢
    push_cast at hslack ⊢
    linarith
  refine hle.trans_lt ?_
  change ε κ₀ B_sis + ((1 * 1 * growingD κ₀ : ℕ) : NNReal) / 2 ^ κ₀ < 1
  rw [hε]
  exact hlt

open Classical in
/-- Concrete `< 1` finite-control BDLOP hiding instantiation on the growing cyclotomic schedule
`(n_b = l = k_s = 1, d = growingD, q = growingQ)` with short ternary randomness `ternaryVecLaw`
via `bdlopHidingControlWithin_uniform_of_moduleLWE`: gates `ε` on the full `ControlProfile`
(`tapes`, `states`, and pointwise `profile`) through `samplePrepareControlProfile`, referencing all
four hoisted overhead constants `(kGlue, sGlue, c, dGlue)`. -/
example :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ₀ : ℕ), 7 ≤ κ₀ → ∀ (B : Probability.ControlTime.ControlProfile),
        let B_lwe := Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B
        let rLaw := fun κ => ternaryVecLaw 1 (growingD κ) (growingQ κ)
        let ε : ℕ → Probability.ControlTime.ControlProfile → NNReal := fun κ B' =>
          if κ = κ₀ ∧ B'.tapes ≤ B_lwe.tapes ∧ B'.states ≤ B_lwe.states ∧
              ∀ m, B'.profile m ≤ B_lwe.profile m then
            1 / 4
          else 1
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1 + 1) (fun _ => 1) growingD growingQ) κ =>
            ModuleLWE.realGame (rLaw κ) (bdlopCombineError (rLaw κ) (rLaw κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1 + 1) (fun _ => 1) growingD growingQ) ε →
        ∀ (W : Distinguisher), WithinDistinguisherControl κ₀ B W →
          Game.advantage
            (distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
              growingD growingQ rLaw rLaw rLaw 0 κ₀) (W κ₀))
            (distinguishingGame (bdlopUniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
              growingD growingQ κ₀) (W κ₀)) < 1 := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hred⟩ :=
    bdlopHidingControlWithin_uniform_of_moduleLWE (fun _ => 1) (fun _ => 1) (fun _ => 1)
      growingD growingQ 0
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
      computableInPolyTime_zeroPolyVecResidues_growing
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ₀ hκ₀ B => ?_⟩
  intro B_lwe rLaw ε hlwe W hW
  have hle := hred rLaw rLaw rLaw hlwe κ₀ B W hW
  have hε : ε κ₀ B_lwe = 1 / 4 := by
    simp only [ε, le_rfl, forall_const, and_self, ↓reduceIte]
  have hslack := growing_slack_lt_half hκ₀
  have hlt : (1 / 4 : NNReal) + 2 * (((1 * 1 * growingD κ₀ : ℕ) : NNReal) / 2 ^ κ₀) < 1 := by
    rw [← NNReal.coe_lt_coe] at hslack ⊢
    push_cast at hslack ⊢
    linarith
  refine hle.trans_lt ?_
  change ε κ₀ B_lwe + 2 * (((1 * 1 * growingD κ₀ : ℕ) : NNReal) / 2 ^ κ₀) < 1
  rw [hε]
  exact hlt

/-- Positive growing-parameter joint short-randomness (`β_f = β_r = 1`, ternary `(r₁, r₂, r₃)`)
BDLOP binding + hiding regime witness on `(n_b = l = k_s = 1, d = growingD, q = growingQ,
prec κ = κ)`: verifies unbounded degree growth, odd modulus, compressing Hermite Module-SIS
(`2 * d κ < q κ < (4 * d κ + 1) ^ 3`), honest short-opening compatibility of ternary commitments,
and hoisted finite-control binding and hiding bounds staying eventually `< 1` along every fixed
polynomial `ControlProfile`. -/
example :
    (∀ M, ∃ κ, M ≤ growingD κ) ∧
    (∀ κ, 2 * growingD κ * 1 * 1 < growingQ κ ∧
      growingQ κ < (2 * (2 * growingD κ * 1 * 1) + 1) ^ 3 ∧ growingQ κ % 2 = 1) ∧
    (∀ (κ : ℕ) (key : BDLOPKey (growingD κ) (growingQ κ) 1 1 3)
        (m : Fin 1 → Fin (growingD κ) → ZMod (growingQ κ))
        {r₁ r₂ r₃ : Fin 1 → Fin (growingD κ) → ZMod (growingQ κ)},
        r₁ ∈ (ternaryVecLaw 1 (growingD κ) (growingQ κ)).support →
        r₂ ∈ (ternaryVecLaw 1 (growingD κ) (growingQ κ)).support →
        r₃ ∈ (ternaryVecLaw 1 (growingD κ) (growingQ κ)).support →
        ∃ r : Fin 3 → Fin (growingD κ) → ℤ,
          IsBDLOPRelaxedOpening key
            (bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) m)
            ⟨(1 : Negacyclic ℤ (growingD κ)).coeffs, r, m⟩ 1 1) ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ {ε_sis : ℕ → Probability.ControlTime.ControlProfile → NNReal},
        Game.SuccWithin
          (fun (S : (bdlopSISParams (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
              (fun _ => 1) (fun _ => 1) (fun _ => inferInstance)).HermiteSolver) κ =>
            ProbComp.eval (ModuleSIS.hermiteExperiment (2 * growingD κ * 1 * 1) (S κ)))
          (WithinHermiteModuleSISControl (bdlopSISParams (fun _ => 1) (fun _ => 1) (fun _ => 1)
            growingD growingQ (fun _ => 1) (fun _ => 1) (fun _ => inferInstance))) ε_sis →
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop, ε_sis κ prof < 1 / 2) →
        Game.SuccWithin
          (fun 𝒜 κ => ProbComp.eval (bdlopBindingExperiment 1 1 (𝒜 κ)))
          (WithinBDLOPBindingControl (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ)
          (fun κ B =>
            ε_sis κ (Probability.ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
              (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂ B)) +
              ((1 * 1 * growingD κ : ℕ) : NNReal) / 2 ^ κ) ∧
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop,
            ε_sis κ (Probability.ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
              (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂ prof)) +
              ((1 * 1 * growingD κ : ℕ) : NNReal) / 2 ^ κ < 1)) ∧
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal},
        let rLaw := fun κ => ternaryVecLaw 1 (growingD κ) (growingQ κ)
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1 + 1) (fun _ => 1) growingD growingQ) κ =>
            ModuleLWE.realGame (rLaw κ) (bdlopCombineError (rLaw κ) (rLaw κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1 + 1) (fun _ => 1) growingD growingQ) ε_lwe →
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop, ε_lwe κ prof < 1 / 2) →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1)
            (fun _ => 1) growingD growingQ rLaw rLaw rLaw 0 κ) (W κ))
          (fun W κ => distinguishingGame (bdlopUniformEnsemble (fun _ => 1) (fun _ => 1)
            (fun _ => 1) growingD growingQ κ) (W κ))
          WithinDistinguisherControl
          (fun κ B =>
            ε_lwe κ (Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
              2 * (((1 * 1 * growingD κ : ℕ) : NNReal) / 2 ^ κ)) ∧
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop,
            ε_lwe κ (Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue prof) +
              2 * (((1 * 1 * growingD κ : ℕ) : NNReal) / 2 ^ κ) < 1)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hbind⟩ :=
    bdlopBindingControlWithin_of_hermiteSIS (fun _ => 1) (fun _ => 1) (fun _ => 1)
      growingD growingQ id (fun _ => inferInstance)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
      Turing.MultiTapeTM.ComputableInPolyTime.id'
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hhide⟩ :=
    bdlopHidingControlWithin_uniform_of_moduleLWE (fun _ => 1) (fun _ => 1) (fun _ => 1)
      growingD growingQ 0
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
      computableInPolyTime_zeroPolyVecResidues_growing
  refine ⟨fun M => ⟨2 * M, ?_⟩, fun κ => ?_, fun κ key m _ _ _ h₁ h₂ h₃ =>
      ternary_short_opening key m h₁ h₂ h₃,
    ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun hSIS hlt =>
      ⟨hbind (fun _ => 1) (fun _ => 1) hSIS, fun prof hprof => ?_⟩⟩,
    ⟨kGlue, sGlue, c, dGlue, hc, hd, fun hlwe hlt =>
      ⟨hhide _ _ _ hlwe, fun prof hprof => ?_⟩⟩⟩
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * M + 4)
    rw [pow_succ, mul_comm (2 ^ _)] at h
    change M ≤ 2 ^ Nat.log 2 (2 * M + 4)
    omega
  · have hd4 := (growing_bounds κ).1
    have hcube : growingD κ ≤ growingD κ ^ 3 := le_self_pow₀ (by omega) (by decide)
    have hexp : (2 * (2 * growingD κ * 1 * 1) + 1) ^ 3 =
        64 * growingD κ ^ 3 + 48 * growingD κ ^ 2 + 12 * growingD κ + 1 := by ring
    dsimp only [growingQ]
    omega
  · filter_upwards [hlt (Probability.ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
        (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂ prof))
        (Probability.ControlTime.polynomiallyBounded_samplePrepareSteps
          (Probability.ControlTime.polynomiallyBounded_wrapSteps hprof)),
      Filter.eventually_ge_atTop 7] with κ hε hκ
    have hslack := growing_slack_lt_half hκ
    rw [← NNReal.coe_lt_coe] at hε hslack ⊢
    push_cast at hε hslack ⊢
    linarith
  · filter_upwards [hlt (Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue
        prof) (Probability.ControlTime.polynomiallyBounded_samplePrepareSteps hprof),
      Filter.eventually_ge_atTop 7] with κ hε hκ
    have hslack := growing_slack_lt_half hκ
    rw [← NNReal.coe_lt_coe] at hε hslack ⊢
    push_cast at hε hslack ⊢
    linarith

/-! ### Negative Witness Refuting Frozen `(m = 2, k_s = 1, d = 1, q = 65537)` Ternary Module-LWE -/

private def isSmallDiffMod65537 (x y : ℕ) : Bool :=
  decide ((x + 1) % 65537 = y % 65537) ||
    decide (x % 65537 = y % 65537) ||
    decide (x % 65537 = (y + 1) % 65537)

private def frozenRow0TernaryWord (w : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode w
  let a0 := ((Turing.MultiTapeTM.Decoder.nat.list.list.decode p.1).headD []).headD 0
  let b0 := p.2.headD 0
  isSmallDiffMod65537 (b0 + a0) 0 || isSmallDiffMod65537 b0 0 || isSmallDiffMod65537 b0 a0

private def frozenRow0Distinguisher :
    ModuleLWE.Distinguisher (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1) (fun _ => 65537) :=
  ModuleLWE.Distinguisher.ofWords fun _ w => pure (frozenRow0TernaryWord w)

private def frozenRow0Targets (a : ZMod 65537) : List (ZMod 65537) :=
  [-a - 1, -a, -a + 1, -1, 0, 1, a - 1, a, a + 1]

private theorem isPPT_frozenRow0Distinguisher : frozenRow0Distinguisher.IsPPT := by
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := Turing.MultiTapeTM.Decoder.nat.list.list.computableInPolyTime
  have hword : Turing.MultiTapeTM.ComputableInPolyTime frozenRow0TernaryWord
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by
    realize_ppt [frozenRow0TernaryWord, isSmallDiffMod65537]
  exact (hword.comp
    ((by polytime : Turing.MultiTapeTM.ComputableInPolyTime Prod.snd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words)
        fun _ => rfl))).isPPTOn

private theorem frozenRow0TernaryWord_encodeSample
    (A : Matrix (Fin (1 + 1)) (Fin 1) (Fin 1 → ZMod 65537))
    (b : Fin (1 + 1) → Fin 1 → ZMod 65537) :
    frozenRow0TernaryWord (ModuleLWE.encodeSample (A, b)) =
      decide (b 0 0 ∈ frozenRow0Targets (A 0 0 0)) := by
  have hb0 : (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2.headD 0 =
      (b 0 0).val := by
    rw [ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
    exact ModuleLWE.flattenPolyVec_headD_zero (by omega) zero_lt_one b
  have ha0 : ((Turing.MultiTapeTM.Decoder.nat.list.list.decode
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).1).headD []).headD 0 =
      (A 0 0 0).val := by
    rw [ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc, ModuleSIS.encodeMatrix,
      SIS.encodeMatrix, Turing.MultiTapeTM.Decoder.decode_enc]
    change (((List.ofFn fun i : Fin ((1 + 1) * 1) =>
      List.ofFn fun j : Fin (1 * 1) => (expandModuleMatrix A i j).val).headD []).headD 0) = _
    simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons]
    have hexp : expandModuleMatrix A 0 0 = A 0 0 0 := by
      have h0 : (0 : Fin ((1 + 1) * 1)) = finProdFinEquiv ((0 : Fin (1 + 1)), (0 : Fin 1)) := by
        decide
      have h0' : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := by decide
      rw [show expandModuleMatrix A 0 0 =
          expandModuleMatrix A (finProdFinEquiv ((0 : Fin (1 + 1)), (0 : Fin 1)))
            (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) from by rw [← h0, ← h0'],
        expandModuleMatrix_apply]
      simp only [rotMatrix, Matrix.of_apply, Fin.val_zero, le_rfl, ↓reduceDIte, Nat.sub_self]
      rfl
    exact congrArg ZMod.val hexp
  have hsmall (x y : ℕ) : isSmallDiffMod65537 x y = true ↔
      (x : ZMod 65537) + 1 = y ∨ (x : ZMod 65537) = y ∨ (x : ZMod 65537) = y + 1 := by
    simp only [isSmallDiffMod65537, Bool.or_eq_true, decide_eq_true_eq,
      ← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_one, or_assoc]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [frozenRow0TernaryWord, ha0, hb0, Bool.or_eq_true, hsmall, Nat.cast_add, Nat.cast_zero,
    zero_add, ZMod.natCast_zmod_val, frozenRow0Targets, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc]
  grind

private theorem frozenRow0_realGame_eq_one
    (r₁Law r₂Law r₃Law : PMF (Fin 1 → Fin 1 → ZMod 65537))
    (hr₁ : ∀ r ∈ r₁Law.support, r 0 0 = -1 ∨ r 0 0 = 0 ∨ r 0 0 = 1)
    (hr₃ : ∀ s ∈ r₃Law.support, s 0 0 = -1 ∨ s 0 0 = 0 ∨ s 0 0 = 1) (κ : ℕ) :
    Game.succProbability (ModuleLWE.realGame r₃Law (bdlopCombineError r₁Law r₂Law)
      (frozenRow0Distinguisher κ)) = 1 := by
  unfold ModuleLWE.realGame bdlopCombineError
  simp only [ModuleLWE.eval_realExperiment, frozenRow0Distinguisher,
    ModuleLWE.Distinguisher.ofWords, Probability.PMF.monad_bind_eq_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, ProbComp.eval_pure, frozenRow0TernaryWord_encodeSample]
  refine Game.succProbability_bind_eq_of_support _ fun s hs =>
    Game.succProbability_bind_eq_of_support _ fun r₁ hr₁s =>
      Game.succProbability_bind_eq_of_support _ fun r₂ _ =>
        Game.succProbability_bind_eq_of_support _ fun A _ =>
          Game.succProbability_eq_one_iff.mpr (congrArg PMF.pure (decide_eq_true_iff.mpr ?_))
  have hsam : ModuleLWE.sample A s (Fin.append r₁ r₂) 0 0 = A 0 0 0 * s 0 0 + r₁ 0 0 := by
    simp only [ModuleLWE.sample, Pi.add_apply, moduleSISMap, Fin.sum_univ_one, negacyclicMul_d1]
    rfl
  rw [hsam]
  rcases hr₃ s hs with hs' | hs' | hs' <;> rcases hr₁ r₁ hr₁s with he' | he' | he' <;>
    simp [frozenRow0Targets, hs', he', sub_eq_add_neg]

private theorem frozenRow0_randomGame_le (κ : ℕ) :
    Game.succProbability (ModuleLWE.randomGame (frozenRow0Distinguisher κ)) ≤
      (9 : NNReal) / 65537 := by
  have hbound : ModuleLWE.randomGame (frozenRow0Distinguisher κ) true ≤ (9 : ENNReal) / 65537 := by
    have hinner (A : Matrix (Fin (1 + 1)) (Fin 1) (Fin 1 → ZMod 65537)) :
        ((Probability.PMF.uniformOfFintype (Fin (1 + 1) → Fin 1 → ZMod 65537)).bind fun b =>
          PMF.pure (frozenRow0TernaryWord (ModuleLWE.encodeSample (A, b)))) true ≤
          (9 : ENNReal) / 65537 := by
      simp only [frozenRow0TernaryWord_encodeSample,
        Cslib.Probability.PMF.bind_pure_decide_apply_true]
      let e : (Fin (1 + 1) → Fin 1 → ZMod 65537) ≃ ZMod 65537 × ZMod 65537 :=
        { toFun := fun b => (b 0 0, b 1 0)
          invFun := fun p j _ => if j = 0 then p.1 else p.2
          left_inv := fun b => by funext j i; fin_cases j <;> fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      change (Probability.PMF.uniformOfFintype _).toOuterMeasure
        {b | (e b).1 ∈ frozenRow0Targets (A 0 0 0)} ≤ _
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e]
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
        (frozenRow0Targets (A 0 0 0))).trans_eq ?_
      simp [frozenRow0Targets, ZMod.card, div_eq_mul_inv]
    rw [ModuleLWE.randomGame_eq, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
      PMF.bind_apply]
    refine (tsum_le_tsum fun A => mul_le_mul_right (by
      simpa only [PMF.bind_map, Function.comp_def, frozenRow0Distinguisher,
        ModuleLWE.Distinguisher.ofWords, ProbComp.eval_pure] using hinner A) _).trans_eq ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  have hle := ENNReal.toNNReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num)) hbound
  simpa only [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat] using hle

private theorem frozenRow0_advantage_ge
    (r₁Law r₂Law r₃Law : PMF (Fin 1 → Fin 1 → ZMod 65537))
    (hr₁ : ∀ r ∈ r₁Law.support, r 0 0 = -1 ∨ r 0 0 = 0 ∨ r 0 0 = 1)
    (hr₃ : ∀ s ∈ r₃Law.support, s 0 0 = -1 ∨ s 0 0 = 0 ∨ s 0 0 = 1) (κ : ℕ) :
    (65528 : NNReal) / 65537 ≤
      Game.advantage
        (ModuleLWE.realGame r₃Law (bdlopCombineError r₁Law r₂Law) (frozenRow0Distinguisher κ))
        (ModuleLWE.randomGame (frozenRow0Distinguisher κ)) := by
  have hreal := frozenRow0_realGame_eq_one r₁Law r₂Law r₃Law hr₁ hr₃ κ
  have hrand : (Game.succProbability (ModuleLWE.randomGame (frozenRow0Distinguisher κ)) : ℝ) ≤
      9 / 65537 := by exact_mod_cast frozenRow0_randomGame_le κ
  have hlhs : (((65528 : NNReal) / 65537 : NNReal) : ℝ) = 65528 / 65537 := by norm_num
  rw [← NNReal.coe_le_coe, hlhs, Game.coe_advantage, hreal, NNReal.coe_one,
    abs_eq_self.mpr (by linarith)]
  linarith

/-- Negative witness on frozen `(m = 2, k_s = 1, d = 1, q = 65537)` with ternary randomness:
`frozenRow0Distinguisher` achieves constant advantage `≥ 65528 / 65537 > 1 / 2` at every `κ`,
simultaneously refuting `DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) (fun _ => 1)
(fun _ => 65537)` and every eventual `< 1 / 2` finite-control `WithinModuleLWEControl` premise
`ε` (including the concrete `1 / 4` cutoff for short-randomness BDLOP hiding). -/
example :
    (∀ (r₁Law r₂Law r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod 65537)),
      (∀ κ r, r ∈ (r₁Law κ).support → r 0 0 = -1 ∨ r 0 0 = 0 ∨ r 0 0 = 1) →
      (∀ κ s, s ∈ (r₃Law κ).support → s 0 0 = -1 ∨ s 0 0 = 0 ∨ s 0 0 = 1) →
      ¬ DecisionModuleLWEWith (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1) (fun _ => 65537)
          r₃Law (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) ∧
      ¬ ∃ ε : ℕ → Probability.ControlTime.ControlProfile → NNReal,
          Game.IndistinguishableWithin
            (fun (D : ModuleLWE.Distinguisher (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1)
              (fun _ => 65537)) κ =>
              ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
            (fun D κ => ModuleLWE.randomGame (D κ))
            (WithinModuleLWEControl (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1) (fun _ => 65537))
            ε ∧
          (∀ prof, PolynomiallyBounded prof.profile →
            ∀ᶠ κ in Filter.atTop, ε κ prof < 1 / 2)) ∧
    ¬ DecisionModuleLWEWith (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1) (fun _ => 65537)
        (fun _ => ternaryVecLaw 1 1 65537)
        (fun _ => bdlopCombineError (ternaryVecLaw 1 1 65537) (ternaryVecLaw 1 1 65537)) := by
  have hdis (r₁Law r₂Law r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod 65537))
      (hr₁ : ∀ κ r, r ∈ (r₁Law κ).support → r 0 0 = -1 ∨ r 0 0 = 0 ∨ r 0 0 = 1)
      (hr₃ : ∀ κ s, s ∈ (r₃Law κ).support → s 0 0 = -1 ∨ s 0 0 = 0 ∨ s 0 0 = 1) :
      ¬ DecisionModuleLWEWith (fun _ => 1 + 1) (fun _ => 1) (fun _ => 1) (fun _ => 65537)
          r₃Law (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) := fun hMLWE =>
    not_negligible_const (by norm_num : ((65528 : NNReal) / 65537) ≠ 0)
      (negligible_of_le (hMLWE frozenRow0Distinguisher isPPT_frozenRow0Distinguisher)
        fun κ => frozenRow0_advantage_ge (r₁Law κ) (r₂Law κ) (r₃Law κ) (hr₁ κ) (hr₃ κ) κ)
  have htern : ∀ (_ : ℕ) (r : Fin 1 → Fin 1 → ZMod 65537),
      r ∈ (ternaryVecLaw 1 1 65537).support → r 0 0 = -1 ∨ r 0 0 = 0 ∨ r 0 0 = 1 := by
    intro _ r hr
    obtain ⟨v, hv, rfl⟩ := ternaryVecLaw_mem_support hr
    have h0 := abs_le.mp (hv 0 0)
    have hcases : v 0 0 = -1 ∨ v 0 0 = 0 ∨ v 0 0 = 1 := by omega
    rcases hcases with h | h | h <;> simp [h]
  refine ⟨fun r₁Law r₂Law r₃Law hr₁ hr₃ => ⟨hdis r₁Law r₂Law r₃Law hr₁ hr₃, ?_⟩,
    hdis _ _ _ htern htern⟩
  rintro ⟨ε, hlwe, hlt⟩
  obtain ⟨prof, hpoly, hprof⟩ :=
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_frozenRow0Distinguisher
  obtain ⟨κ, hε⟩ := (hlt prof hpoly).exists
  have hbound := (frozenRow0_advantage_ge (r₁Law κ) (r₂Law κ) (r₃Law κ) (hr₁ κ) (hr₃ κ) κ).trans
    (hlwe κ prof frozenRow0Distinguisher (hprof κ))
  rw [← NNReal.coe_le_coe] at hbound
  rw [← NNReal.coe_lt_coe] at hε
  push_cast at hbound hε
  linarith

/-- Probability-`1` systematic-key BDLOP binding breaks: both `n_b = 1, β_r = q / 2 = 3`
(at `q = 7`) and degenerate `n_b = 0, β_r = 1`. -/
example :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment 1 3
      (bdlopSystematicKeyBindingAdversary (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 7) 0))) = 1 ∧
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment 1 1
      (bdlopSystematicKeyBindingAdversary (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 7) 0))) = 1 := by
  have h1 := succProbability_bdlopBindingExperiment_systematicBreak (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 7) (fun _ => 1) (fun _ => 3) 0
    Nat.zero_lt_one Nat.zero_lt_one (by omega) le_rfl (by omega) (fun _ => by omega)
  have h2 := succProbability_bdlopBindingExperiment_systematicBreak (fun _ => 0) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 7) (fun _ => 1) (fun _ => 1) 0
    Nat.zero_lt_one Nat.zero_lt_one (by omega) le_rfl le_rfl (fun h => absurd h (by omega))
  exact ⟨h1, h2⟩

/-- Degenerate-randomness hiding breaks (`1 - 1 / 65537` vs uniform and `1` message-pair break)
plus concrete `1 / 4` even-modulus unmasked-commitment hiding break (`k_s = 1, q = 4, r₂ = 0`). -/
example
    (r₁Law0 : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod 65537))
    (r₁Law : (κ : ℕ) → PMF (Fin 1 → Fin 2 → ZMod 4))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin 2 → ZMod 4)) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => 65537) r₁Law0 (fun _ => PMF.pure 0)
          (fun _ => PMF.pure 0) 0 0) (bdlopT2ZeroDistinguisher 0))
        (distinguishingGame (bdlopUniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => 65537) 0) (bdlopT2ZeroDistinguisher 0)) =
      1 - (65537 : NNReal)⁻¹ ∧
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 0)
          (fun _ => 1) (fun _ => 65537) r₁Law0 (fun _ => PMF.pure 0)
          (fun _ => PMF.pure 0) 0 0) (bdlopT2ZeroDistinguisher 0))
        (distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 0)
          (fun _ => 1) (fun _ => 65537) r₁Law0 (fun _ => PMF.pure 0)
          (fun _ => PMF.pure 0) (fun _ _ _ => 1) 0) (bdlopT2ZeroDistinguisher 0)) = 1 ∧
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 2) (fun _ => 4) r₁Law (fun _ => PMF.pure 0) r₃Law 0 0)
          (bdlopParityAtOneDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 2) 0))
        (distinguishingGame (bdlopUniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 2) (fun _ => 4) 0)
          (bdlopParityAtOneDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)) = 1 / 4 :=
  ⟨advantage_bdlopT2ZeroDistinguisher_eq (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 65537) r₁Law0 (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) 0 0
      Nat.zero_lt_one Nat.zero_lt_one rfl (Or.inr rfl) rfl,
    advantage_bdlopT2ZeroDistinguisher_pair_eq_one (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 65537) r₁Law0 (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) 0 (fun _ _ _ => 1) 0 Nat.zero_lt_one Nat.zero_lt_one rfl
      (Or.inl rfl) rfl (by have : Fact (1 < 65537) := ⟨by omega⟩; exact one_ne_zero),
    advantage_bdlopParityAtOneDistinguisher_eq_quarter (fun _ => 1) (fun _ => 1) (fun _ => 2)
      (fun _ => 4) r₁Law r₃Law 0 Nat.zero_lt_one (by omega) (by omega)⟩

/-- Parameterized input-reading, key-dependent two-stage BDLOP adaptive hiding adversary for
`n_b = l = 1` and arbitrary schedules `(k_s, d, q)`: `choose κ` decodes `key.A₂ 0 2 0` (entry
`(0, 0, 0)` of `A₂_right` in width `1 + (1 + k_s κ)` and degree `d κ`) from `encodeBDLOPKey key`,
outputs `m₀ = [[a]]`, `m₁ = [[(a + 1) % q κ]]`, and saves `encNat ((a + 1) % q κ)` in state;
`guess` decodes `com.t₂ 0 0` from `encodeBDLOPCom com` and tests equality with the saved target. -/
private def keyDependentAdaptiveAdversary (k_s d q : ℕ → ℕ) :
    Encryption.AdversaryOf (List (List ℕ)) where
  choose κ keyWord :=
    let keyPair := (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.bits
      Turing.MultiTapeTM.Decoder.bits).decode keyWord
    let a₂Entries := ModuleLWE.entryResidues 1 (1 + (1 + k_s κ)) (d κ)
      ((Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
        Turing.MultiTapeTM.Decoder.nat)).decode keyPair.2)
    let a := ((a₂Entries.getD 0 []).getD 2 []).getD 0 0
    let target := (a + 1) % q κ
    pure ⟨⟨[[a]], [[target]]⟩, Turing.MultiTapeTM.encNat target⟩
  guess _ state comWord :=
    let target := Turing.MultiTapeTM.Decoder.nat.decode state
    let comPair := (Turing.MultiTapeTM.Decoder.pair
      (Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
        Turing.MultiTapeTM.Decoder.nat))
      (Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
        Turing.MultiTapeTM.Decoder.nat))).decode comWord
    pure (((comPair.2.getD 0 []).getD 0 0) == target)

private theorem isPPT_keyDependentAdaptiveAdversary (k_s d q : ℕ → ℕ)
    (hks : Turing.MultiTapeTM.ComputableInPolyTime k_s
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hd : Turing.MultiTapeTM.ComputableInPolyTime d
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat) :
    (keyDependentAdaptiveAdversary k_s d q).IsPPT encPolyVecResidues := by
  have _ := (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.bits
    Turing.MultiTapeTM.Decoder.bits).computableInPolyTime
  have _ := (Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
    Turing.MultiTapeTM.Decoder.nat)).computableInPolyTime
  have _ := Turing.MultiTapeTM.Decoder.nat.computableInPolyTime
  have _ := (Turing.MultiTapeTM.Decoder.pair
    (Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
      Turing.MultiTapeTM.Decoder.nat))
    (Turing.MultiTapeTM.Decoder.list (Turing.MultiTapeTM.Decoder.list
      Turing.MultiTapeTM.Decoder.nat))).computableInPolyTime
  exact ⟨by realize_ppt [keyDependentAdaptiveAdversary],
    by realize_ppt [keyDependentAdaptiveAdversary]⟩

private theorem keyDependentAdaptiveAdversary_choose_encode (k_s d q : ℕ → ℕ) (κ : ℕ)
    (hk_s : 0 < k_s κ) (hd : 0 < d κ)
    (A₁_right : Matrix (Fin 1) (Fin (1 + k_s κ)) (Fin (d κ) → ZMod (q κ)))
    (A₂_right : Matrix (Fin 1) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ))) :
    (keyDependentAdaptiveAdversary k_s d q).choose κ
        (encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right)) =
      pure ⟨⟨[[(A₂_right 0 ⟨0, hk_s⟩ ⟨0, hd⟩).val]],
          [[((A₂_right 0 ⟨0, hk_s⟩ ⟨0, hd⟩).val + 1) % q κ]]⟩,
        Turing.MultiTapeTM.encNat (((A₂_right 0 ⟨0, hk_s⟩ ⟨0, hd⟩).val + 1) % q κ)⟩ := by
  simp only [keyDependentAdaptiveAdversary, encodeBDLOPKey, Turing.MultiTapeTM.Decoder.decode_enc,
    ModuleLWE.entryResidues_encodeMatrix, polyVecResidues, polyResidues,
    List.getD_ofFn_of_lt _ Nat.zero_lt_one, List.getD_ofFn_of_lt _ (by omega : 2 < 1 + (1 + k_s κ)),
    List.getD_ofFn_of_lt _ hd]
  have ha : (bdlopSystematicKey A₁_right A₂_right).A₂ ⟨0, Nat.zero_lt_one⟩ ⟨2, by omega⟩ ⟨0, hd⟩ =
      A₂_right 0 ⟨0, hk_s⟩ ⟨0, hd⟩ := by
    change Fin.append (0 : Fin 1 → Fin (d κ) → ZMod (q κ))
      (Fin.append (fun j : Fin 1 => if j = 0 then (1 : Negacyclic (ZMod (q κ)) (d κ)).coeffs else 0)
        (A₂_right 0)) ⟨2, by omega⟩ ⟨0, hd⟩ = _
    simp [Fin.append, Fin.addCases]
  exact congrArg (fun x : ZMod (q κ) =>
    (pure ⟨⟨[[x.val]], [[(x.val + 1) % q κ]]⟩,
      Turing.MultiTapeTM.encNat ((x.val + 1) % q κ)⟩ :
      ProbComp (Encryption.ChoiceOut (List (List ℕ))))) ha

private theorem moduleSISMap_systematicA2_zero_tail {k_s d q : ℕ}
    (A₁_right : Matrix (Fin 1) (Fin (1 + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin 1) (Fin k_s) (Fin d → ZMod q))
    (r₁ : Fin 1 → Fin d → ZMod q) :
    moduleSISMap (bdlopSystematicKey A₁_right A₂_right).A₂
      (Fin.append r₁ (Fin.append (0 : Fin 1 → Fin d → ZMod q) (0 : Fin k_s → Fin d → ZMod q))) =
      0 := by
  funext i t
  simp only [moduleSISMap, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.zero_apply, Finset.sum_apply]
  have h1 : ∀ j : Fin 1,
      (bdlopSystematicKey A₁_right A₂_right).A₂ i (Fin.castAdd (1 + k_s) j) = 0 :=
    fun j => by simp [bdlopSystematicKey, Fin.append_left]
  simp [h1]

/-- Positive non-vacuity and key-dependence witness for `bdlop_adaptive_hiding` on the growing
cyclotomic schedule `(n_b = l = k_s = 1, d = growingD, q = growingQ)` with short ternary
randomness `ternaryVecLaw`: `keyDependentAdaptiveAdversary` is PPT for both growing `d` and
growing secret rank `k_s κ = κ + 1`, produces distinct key-dependent challenge pairs at every `κ`,
round-trips through `bdlopMsgOfResidues`, admits short `β_r = 1` relaxed openings, and instantiates
`bdlop_adaptive_hiding` under `DecisionModuleLWEWith`. -/
example
    (hMLWE : DecisionModuleLWEWith (fun _ => 1 + 1) (fun _ => 1) growingD growingQ
      (fun κ => ternaryVecLaw 1 (growingD κ) (growingQ κ))
      (fun κ => bdlopCombineError (ternaryVecLaw 1 (growingD κ) (growingQ κ))
        (ternaryVecLaw 1 (growingD κ) (growingQ κ)))) :
    let adv := keyDependentAdaptiveAdversary (fun _ => 1) growingD growingQ
    let rLaw := fun κ => ternaryVecLaw 1 (growingD κ) (growingQ κ)
    adv.IsPPT encPolyVecResidues ∧
      (keyDependentAdaptiveAdversary (fun κ => κ + 1) growingD growingQ).IsPPT encPolyVecResidues ∧
      (∀ κ, adv.choose κ
          (encodeBDLOPKey (bdlopSystematicKey
            (0 : Matrix (Fin 1) (Fin (1 + 1)) (Fin (growingD κ) → ZMod (growingQ κ)))
            (show Matrix (Fin 1) (Fin 1) (Fin (growingD κ) → ZMod (growingQ κ)) from
              fun _ _ _ => 7))) ≠
        adv.choose κ
          (encodeBDLOPKey (bdlopSystematicKey
            (0 : Matrix (Fin 1) (Fin (1 + 1)) (Fin (growingD κ) → ZMod (growingQ κ)))
            (0 : Matrix (Fin 1) (Fin 1) (Fin (growingD κ) → ZMod (growingQ κ)))))) ∧
      (∀ κ, bdlopMsgOfResidues 1 (growingD κ) (growingQ κ)
          (polyVecResidues (fun (_ : Fin 1) (_ : Fin (growingD κ)) => (7 : ZMod (growingQ κ))))
          0 ⟨0, by have := (growing_bounds κ).1; omega⟩ = 7) ∧
      Negligible fun κ =>
        Game.advantage
          (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
            rLaw rLaw rLaw adv false κ)
          (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
            rLaw rLaw rLaw adv true κ) := by
  intro adv rLaw
  have hPPT : adv.IsPPT encPolyVecResidues :=
    isPPT_keyDependentAdaptiveAdversary (fun _ => 1) growingD growingQ
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
  have hPPTGrow : (keyDependentAdaptiveAdversary (fun κ => κ + 1) growingD growingQ).IsPPT
      encPolyVecResidues :=
    isPPT_keyDependentAdaptiveAdversary (fun κ => κ + 1) growingD growingQ
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        Turing.MultiTapeTM.ComputableInPolyTime.id'
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
      computableInPolyTime_growingD computableInPolyTime_growingQ
  refine ⟨hPPT, hPPTGrow, fun κ => ?_, fun κ => by simp [bdlopMsgOfResidues_polyVecResidues], ?_⟩
  · have hd : 0 < growingD κ := by have := (growing_bounds κ).1; omega
    have hq : 7 < growingQ κ := (growing_bounds κ).2.2
    rw [keyDependentAdaptiveAdversary_choose_encode (fun _ => 1) growingD growingQ κ
          Nat.zero_lt_one hd,
      keyDependentAdaptiveAdversary_choose_encode (fun _ => 1) growingD growingQ κ
          Nat.zero_lt_one hd]
    intro h
    injection h with hmem
    have hval := congrArg (fun c => ((c.msg₀.getD 0 []).getD 0 0)) hmem
    simp only [List.getD_cons_zero, Matrix.zero_apply, Pi.zero_apply, ZMod.val_zero] at hval
    change (7 : ZMod (growingQ κ)).val = 0 at hval
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt hq] at hval
    omega
  · exact bdlop_adaptive_hiding (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
      rLaw rLaw rLaw
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ hMLWE adv hPPT

/-- Negative boundary witness for `bdlopAdaptiveHidingGame` on the growing cyclotomic schedule:
when `r₂ = 0` and `r₃ = 0` (regardless of `r₁Law`), the key-dependent two-stage PPT adversary
`keyDependentAdaptiveAdversary (fun _ => 1) growingD growingQ` achieves advantage `1` at every `κ`,
refuting adaptive computational hiding. -/
example (r₁Law : (κ : ℕ) → PMF (Fin 1 → Fin (growingD κ) → ZMod (growingQ κ))) :
    let adv := keyDependentAdaptiveAdversary (fun _ => 1) growingD growingQ
    (∀ κ, Game.advantage
        (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
          r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) adv false κ)
        (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
          r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) adv true κ) = 1) ∧
    ¬ Game.Indistinguishable
        (fun A κ => bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD
          growingQ r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) A false κ)
        (fun A κ => bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD
          growingQ r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) A true κ)
        (Encryption.AdversaryOf.IsPPT encPolyVecResidues) := by
  intro adv
  have hPPT : adv.IsPPT encPolyVecResidues :=
    isPPT_keyDependentAdaptiveAdversary (fun _ => 1) growingD growingQ
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      computableInPolyTime_growingD computableInPolyTime_growingQ
  have heval (bit : Bool) (κ : ℕ) :
      bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
          r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) adv bit κ = PMF.pure bit := by
    have hd : 0 < growingD κ := by have := (growing_bounds κ).1; omega
    have hq1 : 1 < growingQ κ := by have := (growing_bounds κ).2.2; omega
    unfold bdlopAdaptiveHidingGame bdlopSystematicKeyLaw
    simp only [adv, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      keyDependentAdaptiveAdversary_choose_encode (fun _ => 1) growingD growingQ κ
        Nat.zero_lt_one hd, ProbComp.eval_pure, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun A₁_right =>
      (congrArg (PMF.bind _) (funext fun A₂_right =>
        (congrArg (PMF.bind _) (funext fun r₁ => ?_)).trans (PMF.bind_const _ _))).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
    simp only [keyDependentAdaptiveAdversary, encodeBDLOPCom,
      Turing.MultiTapeTM.Decoder.decode_enc, ProbComp.eval_pure, bdlopCommit,
      moduleSISMap_systematicA2_zero_tail, zero_add,
      List.getD_ofFn_of_lt _ Nat.zero_lt_one, List.getD_ofFn_of_lt _ hd]
    have hlt : (A₂_right 0 ⟨0, Nat.zero_lt_one⟩ ⟨0, hd⟩).val < growingQ κ := ZMod.val_lt _
    cases bit
    · simp only [MessagePair.select_false, bdlopMsgOfResidues, List.getD_cons_zero,
        ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hne : (A₂_right 0 ⟨0, Nat.zero_lt_one⟩ ⟨0, hd⟩).val ≠
          ((A₂_right 0 ⟨0, Nat.zero_lt_one⟩ ⟨0, hd⟩).val + 1) % growingQ κ := by
        intro heq
        have hmod := congrArg (Nat.cast : ℕ → ZMod (growingQ κ)) heq
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hmod
        have h01 : (0 : ZMod (growingQ κ)) = 1 := by linear_combination hmod
        have : Fact (1 < growingQ κ) := ⟨hq1⟩
        exact zero_ne_one h01
      rw [beq_eq_false_iff_ne.mpr hne]
    · simp only [MessagePair.select_true, bdlopMsgOfResidues, List.getD_cons_zero,
        ZMod.val_natCast, Nat.mod_mod, beq_self_eq_true]
  have hadv (κ : ℕ) :
      Game.advantage
          (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
            r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) adv false κ)
          (bdlopAdaptiveHidingGame (fun _ => 1) (fun _ => 1) (fun _ => 1) growingD growingQ
            r₁Law (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) adv true κ) = 1 := by
    rw [heval false κ, heval true κ]
    apply NNReal.eq
    rw [Game.coe_advantage]
    simp
  refine ⟨hadv, fun hind => ?_⟩
  have hneg := hind adv hPPT
  simp_rw [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg
