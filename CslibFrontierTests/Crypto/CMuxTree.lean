/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
meta import CslibFrontier.Crypto.Computational.RLWE.CMuxTree

/-!
# Concrete Witnesses for Binary CMux Tree and RGSW Monomial Folding

External-module multi-premise non-vacuity witness for
`CslibFrontier.Crypto.Computational.RLWE.CMuxTree` (without `import all`) at
`d = 4`, `t = 2`, `k = 2`, `b = 4`, `ℓ = 3`, `q = 2017` (`2017 ≤ 2 ^ (3 * 4) = 4096` and
`2 * 721 < 2017`):

1. **Depth-2 binary CMux tree** (`cmuxTree_correct_and_noise_le`): selects asymmetric LSB-first
   index `2 = 0 + 2 * 1`, certifying only leaf `ct₂` with nonzero input noise `B_in = 1` while
   leaving `ct₀`, `ct₁`, and `ct₃` uncertified, with total noise bounded by `1 + 2 * 360 = 721`.
2. **Monomial folding** (`rgswExternalProduct_monomialFold_correct`): recovers slot `rFold = 1`
   (`![30, 40]`) from a `2`-strided packed ciphertext with nonzero input noise `B_in = 1` and
   manifestly nonzero output noise bounded by `1 + 360 = 361`.
3. **Compiled `@[csimp]` materialization regressions**: `#guard` checks exercising depth-5
   (`32` leaves) and depth-6 (`64` leaves) `cmuxTree` selection across `List.ofFn`, `List.map`,
   and `decide`, exact noiseless and noisy phase recovery, and the `k = 0` boundary case.
-/

set_option linter.privateModule false

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped Matrix

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `t = 2`, `k = 2`, `b = 4`, `ℓ = 3`,
`q = 2017`: exercises depth-2 `cmuxTree_correct_and_noise_le` (asymmetric index `2`, certifying
only `ct₂` with nonzero `B_in = 1` and leaving unselected leaves arbitrary) and
`rgswExternalProduct_monomialFold_correct` (nonzero `B_in = 1`, nonzero output noise `≤ 361`). -/
example :
    let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e_in : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let selA₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![7, 13, 29, 41]
    let selA₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![11, 19, 31, 53]
    let monoA₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![3, 17, 23, 37]
    let monoA₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![5, 25, 43, 61]
    let C_zero : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 0 selA₀ selA₁ e₀ e₁
    let C_one : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
    let sel : Fin 2 → RGSWCiphertext 4 2017 3 := ![C_zero, C_one]
    let rFold : Fin 2 := ⟨1, by decide⟩
    let C_mono : RGSWCiphertext 4 2017 3 :=
      rgswEncrypt 4 s (negacyclicMonomial (2 * 4 - rFold.val * (4 / 2))) monoA₀ monoA₁ e₀ e₁
    let ct₀ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2], Negacyclic.ofCoeffs ![100, 200, 300, 400]⟩
    let ct₁ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![5, 2, 1, 7], Negacyclic.ofCoeffs ![500, 600, 700, 800]⟩
    let ct₂ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![8, 3, 6, 5],
       Negacyclic.ofCoeffs ![8, 3, 6, 5] * s +
         Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_in⟩
    let ct₃ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![9, 4, 2, 1], Negacyclic.ofCoeffs ![900, 1000, 1100, 1200]⟩
    let f_pack : Fin 2 → Fin 2 → ZMod 2017 := ![![10, 20], ![30, 40]]
    let packed : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![2, 5, 9, 3],
       Negacyclic.ofCoeffs ![2, 5, 9, 3] * s +
         (∑ r : Fin 2, ∑ w : Fin 2, f_pack r w • negacyclicMonomial (r.val * 2 + w.val)) +
         castPoly e_in⟩
    let e_fold :=
      negacyclicMonomial (R := ℤ) (d := 4) (2 * 4 - rFold.val * (4 / 2)) * e_in +
        rgswExtNoise 4 3 packed e₀ e₁
    -- 1. Depth-2 CMux tree selects `ct₂` (`![12, 24, 36, 48]`) with noise `≤ 1 + 2 * 360`.
    (∃ e_out : Negacyclic ℤ 4,
      (cmuxTree 4 3 2 sel ![ct₀, ct₁, ct₂, ct₃]).phase s =
        Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_out ∧
      ∀ i : Fin 4, |e_out.coeffs i| ≤ 721) ∧
    -- 2. Monomial folding recovers slot `rFold = 1` (`![30, 40]`) with nonzero noise `≤ 361`.
    ((∀ i : Fin 2,
      ((rgswExternalProduct 4 3 C_mono packed).phase s).coeffs ⟨i.val, by omega⟩ =
        f_pack rFold i + (castPoly (q := 2017) e_fold).coeffs ⟨i.val, by omega⟩) ∧
      (∀ i : Fin 4, |e_fold.coeffs i| ≤ 361) ∧ e_fold ≠ 0) := by
  intro s e_in e₀ e₁ selA₀ selA₁ monoA₀ monoA₁ C_zero C_one sel rFold C_mono
    ct₀ ct₁ ct₂ ct₃ f_pack packed e_fold
  have hein : ∀ i : Fin 4, |e_in.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he₀ : ∀ (j : Fin 3) (i : Fin 4), |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have he₁ : ∀ (j : Fin 3) (i : Fin 4), |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have hCzero : IsRGSW 4 s (if false then 1 else 0) C_zero e₀ e₁ := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using isRGSW_rgswEncrypt 4 s 0 selA₀ selA₁ e₀ e₁
  have hCone : IsRGSW 4 s (if true then 1 else 0) C_one e₀ e₁ := by
    simpa only [↓reduceIte] using isRGSW_rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
  have hCmono : IsRGSW 4 s (negacyclicMonomial (2 * 4 - rFold.val * (4 / 2)))
      C_mono e₀ e₁ :=
    isRGSW_rgswEncrypt 4 s _ monoA₀ monoA₁ e₀ e₁
  refine ⟨?_, ?_⟩
  · let rTree : Fin (2 ^ 2) := ⟨2, by decide⟩
    have hsel : ∀ lvl : Fin 2,
        IsRGSW 4 s (if rTree.val.testBit lvl.val then 1 else 0) (sel lvl) e₀ e₁ := fun lvl => by
      fin_cases lvl
      · simpa [rTree, sel] using hCzero
      · simpa [rTree, sel, show Nat.testBit 2 1 = true by decide] using hCone
    obtain ⟨e_tree, hph, hbd⟩ := cmuxTree_correct_and_noise_le (d := 4) (q := 2017) 4 3 1 2
      (by decide) s rTree sel (fun _ => e₀) (fun _ => e₁) hsel
      (fun _ => he₀) (fun _ => he₁) ![ct₀, ct₁, ct₂, ct₃]
    have hct₂ : ((![ct₀, ct₁, ct₂, ct₃] : Fin 4 → Ciphertext 4 2017) rTree).phase s =
        Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_in := by
      simp [rTree, ct₂, Ciphertext.phase, add_assoc]
    refine ⟨e_in + e_tree, ?_, fun i => ?_⟩
    · rw [hph, hct₂, map_add, add_assoc]
    · rw [Negacyclic.coeffs_add, Pi.add_apply]
      have hsum := (abs_add_le (e_in.coeffs i) (e_tree.coeffs i)).trans
        (add_le_add (hein i) (hbd i))
      exact hsum.trans (by decide)
  · have hpacked : packed.phase s =
        (∑ r : Fin 2, ∑ w : Fin 2,
          f_pack r w • negacyclicMonomial (r.val * (4 / 2) + w.val)) + castPoly e_in := by
      simp only [packed, Ciphertext.phase]
      ring
    obtain ⟨hph, hbd⟩ := rgswExternalProduct_monomialFold_correct (d := 4) (q := 2017) (t := 2)
      4 3 1 1 (by decide) s rFold C_mono e₀ e₁ hCmono he₀ he₁ packed f_pack e_in hpacked hein
    exact ⟨hph, fun i => (hbd i).trans (by decide), by decide⟩

/-! ### Compiled `@[csimp]` Materialization Regressions -/

-- Depth-5 `cmuxTree` (32 leaves, d = 2, ell = 2, q = 17, b = 2): single and multi-output.
set_option linter.hashCommand false in
#guard
  let mkPoly (d q seed : ℕ) : Negacyclic (ZMod q) d :=
    Negacyclic.ofCoeffs fun i => ((seed + 3 * i.val + 1) : ZMod q)
  let sel : Fin 5 → RGSWCiphertext 2 17 2 := fun lvl =>
    ⟨fun j => ⟨mkPoly 2 17 (lvl.val + j.val + 1), mkPoly 2 17 (lvl.val + j.val + 2)⟩,
     fun j => ⟨mkPoly 2 17 (lvl.val + j.val + 3), mkPoly 2 17 (lvl.val + j.val + 4)⟩⟩
  let cts : Fin (2 ^ 5) → Ciphertext 2 17 := fun j =>
    ⟨mkPoly 2 17 (j.val + 1), mkPoly 2 17 (j.val + 5)⟩
  let out := cmuxTree 2 2 5 sel cts
  let v1 := List.ofFn fun i : Fin 2 => (out.mask.coeffs i, out.body.coeffs i)
  let v2 := (List.finRange 2).map fun i => (out.mask.coeffs i, out.body.coeffs i)
  let ok := decide (∀ i : Fin 2, (out.mask.coeffs i).val < 17 ∧ (out.body.coeffs i).val < 17)
  (out.body.coeffs ⟨0, by decide⟩).val == 4 && v1 == v2 && ok

-- Depth-5 (32 leaves) exact phase selection for asymmetric index `rStar = 21` at `d = 4, q = 2017`,
-- depth-6 (64 leaves) noisy selection for `rStar = 42` at `b = 2, ℓ = 6` verifying the linear
-- noise bound `≤ 6 * 2 * 6 * 4 * 3 = 864` with nonzero noise, and the `k = 0` boundary case.
set_option linter.hashCommand false in
#guard
  let mkPoly (d q seed : ℕ) : Negacyclic (ZMod q) d :=
    Negacyclic.ofCoeffs fun i => ((seed + 3 * i.val + 1) : ZMod q)
  let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let mkSel (b ℓ k rStar : ℕ) (err : Fin ℓ → Negacyclic ℤ 4) :
      Fin k → RGSWCiphertext 4 2017 ℓ :=
    fun lvl =>
      let m : Negacyclic (ZMod 2017) 4 := if rStar.testBit lvl.val then 1 else 0
      rgswEncrypt b s m
        (fun j => mkPoly 4 2017 (lvl.val * 5 + j.val + 1))
        (fun j => mkPoly 4 2017 (lvl.val * 5 + j.val + 7)) err err
  let mkLeaves (k : ℕ) : Fin (2 ^ k) → Ciphertext 4 2017 := fun j =>
    let a := mkPoly 4 2017 (j.val + 3)
    let msg := Negacyclic.ofCoeffs fun i => ((j.val * 13 + i.val * 7 + 5) : ZMod 2017)
    ⟨a, a * s + msg⟩
  let out5 := cmuxTree 4 3 5 (mkSel 4 3 5 21 fun _ => 0) (mkLeaves 5)
  let ph5 := out5.phase s
  let exp5 := Negacyclic.ofCoeffs fun i : Fin 4 => ((21 * 13 + i.val * 7 + 5) : ZMod 2017)
  let nzErr : Fin 6 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, 0]
  let out6 := cmuxTree 2 6 6 (mkSel 2 6 6 42 nzErr) (mkLeaves 6)
  let ph6 := out6.phase s
  let exp6 := Negacyclic.ofCoeffs fun i : Fin 4 => ((42 * 13 + i.val * 7 + 5) : ZMod 2017)
  let err6 := ph6 - exp6
  let out0 := cmuxTree 4 3 0 (fun lvl => Fin.elim0 lvl) (mkLeaves 0)
  let ph0 := out0.phase s
  let exp0 := Negacyclic.ofCoeffs fun i : Fin 4 => ((i.val * 7 + 5) : ZMod 2017)
  let ok5 := decide (∀ i : Fin 4, ph5.coeffs i = exp5.coeffs i)
  let ok6Bound := decide (∀ i : Fin 4,
    min (err6.coeffs i).val (2017 - (err6.coeffs i).val) ≤ 864)
  let ok6Nonzero := decide (∃ i : Fin 4, err6.coeffs i ≠ 0)
  let ok6Multi := (List.ofFn fun i : Fin 4 => (ph6.coeffs i).val) ==
    ((List.finRange 4).map fun i => (ph6.coeffs i).val)
  let ok0 := decide (∀ i : Fin 4, ph0.coeffs i = exp0.coeffs i)
  ok5 && ok6Bound && ok6Nonzero && ok6Multi && ok0
