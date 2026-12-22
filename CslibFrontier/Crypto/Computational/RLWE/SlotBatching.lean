/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CRT
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Tactic.Ring

/-!
# BFV/BGV CRT SIMD Slot Batching and Galois Rotations

Connects `negacyclicCRTEquiv` (`CslibFrontier.Crypto.Computational.RLWE.CRT`) and the unit-group
decomposition `(ZMod (2 * 2 ^ m))ˣ ≃ ⟨5⟩ × ⟨-1⟩`
(`CslibFrontier.Crypto.Computational.RLWE.Automorphism`) to the plaintext ring
`Negacyclic (ZMod t) (2 ^ m)` of BFV ([FanVercauteren2012]) and BGV
([BrakerskiGentryVaikuntanathan2014]) for `1 ≤ m`, prime `t`, and a primitive `2 * 2 ^ m`-th root
`ζ : ZMod t` (existing whenever `2 * 2 ^ m ∣ t - 1` by `exists_negacyclic_root`):

1. Computable `2 × (2 ^ m / 2)` two-row hypercube slot layout (`slotIndex`, `slotIndexEquiv`,
   `batchEquiv`) after [GentryHaleviSmart2012] and [SmartVercauteren2014], giving a computable ring
   isomorphism `Negacyclic (ZMod t) (2 ^ m) ≃+* (Fin 2 → Fin (2 ^ m / 2) → ZMod t)`.
2. Exact Galois slot permutations: under `τ_{5 ^ r}`, slot `(row, col)` of the result equals slot
   `(row, (col + r) % (2 ^ m / 2))` of the input; under `τ_{2 * 2 ^ m - 1}`, slot `(row, col)` of
   the result equals slot `(row.rev, col)` of the input.
3. BFV and BGV homomorphic SIMD correctness for multiplication, row rotation, and row swap (in
   `Cslib.Crypto.RLWE.BFV` and `Cslib.Crypto.RLWE.BGV`).
4. Range-bounded slot-level recovery of exact signed `ℤ` (`2 * |eval| < t`) and unsigned `ℕ`
   (`eval < t`) multivariate polynomial evaluations, combining `MvPolynomial.map_aeval` with
   `Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt` and `ZMod.val_natCast_of_lt`.

## Scope

All results are deterministic algebraic and worst-case `ℓ_∞` noise-bound statements (no security
reductions, sampling laws, or native runtime certificates). The `2 × (2 ^ m / 2)` layout requires
`1 ≤ m` so two rows exist (at `m = 0`, `d = 1` has one slot and `negacyclicCRTEquiv` applies
directly). Only completely splitting prime plaintext moduli are covered; prime-power moduli and
partial splitting into degree-`> 1` factors are out of scope. Primary PDFs were not opened locally
for internal locators; citations below are background only, and no `register_result` entry is
claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotIndex`: maps `(row, col)` to the CRT slot with
  `2 * j + 1 ≡ 5 ^ col * (-1) ^ row (mod 2 * 2 ^ m)`.
* `Cslib.Crypto.RLWE.SlotBatching.slotIndexEquiv`: computable equivalence
  `Fin 2 × Fin (2 ^ m / 2) ≃ Fin (2 ^ m)` for `1 ≤ m`.
* `Cslib.Crypto.RLWE.SlotBatching.batchEquiv`: computable ring isomorphism
  `Negacyclic (ZMod t) (2 ^ m) ≃+* (Fin 2 → Fin (2 ^ m / 2) → ZMod t)`.
* `Cslib.Crypto.RLWE.SlotBatching.rotCol`: cyclic column index `(col + r) % (2 ^ m / 2)`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.two_mul_slotIndex_add_one_zmod`: odd-exponent characterization in
  `ZMod (2 * 2 ^ m)`.
* `Cslib.Crypto.RLWE.SlotBatching.slotPerm_five_pow`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPerm_swap`,
  `Cslib.Crypto.RLWE.SlotBatching.batchEquiv_galois_five_pow`,
  `Cslib.Crypto.RLWE.SlotBatching.batchEquiv_galois_swap`:
  exact slot actions of `τ_{5 ^ r}` and `τ_{2 * 2 ^ m - 1}`.
* `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_mul`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_automorphKeySwitch_five_pow`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_automorphKeySwitch_swap`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_mul`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_automorphKeySwitch_five_pow`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_automorphKeySwitch_swap`:
  BFV and BGV SIMD multiplication, row-rotation, and row-swap decryption correctness.
* `Cslib.Crypto.RLWE.SlotBatching.valMinAbs_batchEquiv_aeval`,
  `Cslib.Crypto.RLWE.SlotBatching.val_batchEquiv_aeval_nat`: exact `ℤ` and `ℕ` recovery from
  mod-`t` batched `MvPolynomial.aeval` under explicit range bounds.

## References

Background references (primary PDFs were not inspected locally for internal locators):

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014 (ePrint 2011/133).
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto.RLWE

/-! ### `2 × (2 ^ m / 2)` Slot Indexing and Ring Isomorphism -/

private theorem one_le_of_fin_half {m : ℕ} (col : Fin (2 ^ m / 2)) : 1 ≤ m := by
  have hlt := col.isLt
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  simp at hlt

/-- Computable CRT slot index `j : Fin (2 ^ m)` assigned to `(row, col)`, defined so that
`2 * j + 1 ≡ 5 ^ col * (-1) ^ row (mod 2 * 2 ^ m)`. -/
def slotIndex (m : ℕ) (row : Fin 2) (col : Fin (2 ^ m / 2)) : Fin (2 ^ m) :=
  slotPerm (2 ^ m) (5 ^ col.val * (2 * 2 ^ m - 1) ^ row.val) ⟨0, Nat.two_pow_pos m⟩

/-- Underlying natural-number value of `slotIndex m row col`. -/
theorem slotIndex_val (m : ℕ) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    (slotIndex m row col).val =
      ((5 ^ col.val * (2 * 2 ^ m - 1) ^ row.val) % (2 * 2 ^ m)) / 2 := by
  unfold slotIndex slotPerm
  simp

/-- Modulo `2 * 2 ^ m`, the odd CRT exponent of `slotIndex m row col` equals
`5 ^ col.val * (-1) ^ row.val`. -/
theorem two_mul_slotIndex_add_one_zmod (m : ℕ) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    ((2 * (slotIndex m row col).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) =
      (5 : ZMod (2 * 2 ^ m)) ^ col.val * (-1 : ZMod (2 * 2 ^ m)) ^ row.val := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  rw [slotIndex, two_mul_slotPerm_add_one _ _ (odd_five_pow_mul_neg_pow m col.val row.val),
    ZMod.natCast_mod]
  simp only [mul_zero, zero_add, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self_sub_one]

private theorem slotIndex_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (Function.uncurry (slotIndex m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    dsimp only [Function.uncurry] at h
    have hz : ((2 * (slotIndex m r₁ c₁).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) =
        ((2 * (slotIndex m r₂ c₂).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) := by rw [h]
    rw [two_mul_slotIndex_add_one_zmod, two_mul_slotIndex_add_one_zmod,
      ← coe_zmodTwoMulPowUnitsEquiv hm (c₁, r₁), ← coe_zmodTwoMulPowUnitsEquiv hm (c₂, r₂)] at hz
    have heq := (zmodTwoMulPowUnitsEquiv hm).injective (Units.ext hz)
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))

private def findSlotIndex (m : ℕ) (hm : 1 ≤ m) (j : Fin (2 ^ m)) : Fin 2 × Fin (2 ^ m / 2) :=
  (((List.finRange 2).flatMap fun r => (List.finRange (2 ^ m / 2)).map (r, ·)).find?
    fun p => decide (slotIndex m p.1 p.2 = j)).getD (0, ⟨0, halfDim_pos hm⟩)

private theorem slotIndex_findSlotIndex {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 ^ m)) :
    let p := findSlotIndex m hm j
    slotIndex m p.1 p.2 = j := by
  dsimp only [findSlotIndex]
  cases hfind : ((List.finRange 2).flatMap fun r =>
      (List.finRange (2 ^ m / 2)).map (r, ·)).find? fun p => decide (slotIndex m p.1 p.2 = j) with
  | some q =>
    simpa only [Option.getD_some, decide_eq_true_eq] using List.find?_some hfind
  | none =>
    obtain ⟨⟨r, c⟩, hrc⟩ := (slotIndex_bijective hm).2 j
    dsimp only [Function.uncurry] at hrc
    have hmem : (r, c) ∈ (List.finRange 2).flatMap fun r' =>
        (List.finRange (2 ^ m / 2)).map (r', ·) :=
      List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩
    exact absurd (decide_eq_true hrc) (List.find?_eq_none.mp hfind (r, c) hmem)

/-- Computable bijection `Fin 2 × Fin (2 ^ m / 2) ≃ Fin (2 ^ m)` induced by `slotIndex m`. The
inverse uses a finite search over `Fin 2 × Fin (2 ^ m / 2)` because `zmodTwoMulPowUnitsEquiv` is
`noncomputable`. -/
def slotIndexEquiv {m : ℕ} (hm : 1 ≤ m) : Fin 2 × Fin (2 ^ m / 2) ≃ Fin (2 ^ m) where
  toFun p := slotIndex m p.1 p.2
  invFun := findSlotIndex m hm
  left_inv p := (slotIndex_bijective hm).1 (slotIndex_findSlotIndex hm (slotIndex m p.1 p.2))
  right_inv := slotIndex_findSlotIndex hm

@[simp] theorem slotIndexEquiv_apply {m : ℕ} (hm : 1 ≤ m) (p : Fin 2 × Fin (2 ^ m / 2)) :
    slotIndexEquiv hm p = slotIndex m p.1 p.2 := by
  unfold slotIndexEquiv
  rfl

private def curryRingEquiv (α β R : Type*) [NonUnitalNonAssocSemiring R] :
    (α × β → R) ≃+* (α → β → R) where
  toEquiv := Equiv.curry α β R
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Computable SIMD CRT ring isomorphism mapping `Negacyclic (ZMod t) (2 ^ m)` to the
`2 × (2 ^ m / 2)` slot matrix ring over `ZMod t` for `1 ≤ m`, prime `t`, and primitive
`2 * 2 ^ m`-th root `ζ : ZMod t`. Derived from `negacyclicCRTEquiv` and `RingEquiv.piCongrLeft`
along `(slotIndexEquiv hm).symm`, then curried so callers index rows and columns directly via
`a row col` when stating row rotations and swaps. -/
def batchEquiv {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    Negacyclic (ZMod t) (2 ^ m) ≃+* (Fin 2 → Fin (2 ^ m / 2) → ZMod t) :=
  ((negacyclicCRTEquiv ζ hprim).trans
      (RingEquiv.piCongrLeft (fun _ => ZMod t) (slotIndexEquiv hm).symm)).trans
    (curryRingEquiv (Fin 2) (Fin (2 ^ m / 2)) (ZMod t))

@[simp] theorem batchEquiv_apply {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim a row col = negacyclicCRTEquiv ζ hprim a (slotIndex m row col) := by
  unfold batchEquiv curryRingEquiv
  simp only [RingEquiv.trans_apply, RingEquiv.piCongrLeft, RingEquiv.piCongrLeft'_symm,
    Equiv.symm_symm]
  rfl

@[simp] theorem batchEquiv_symm_apply {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (batchEquiv hm ζ hprim).symm u = negacyclicInvEval ζ (fun j =>
      let p := (slotIndexEquiv hm).symm j
      u p.1 p.2) := by
  unfold batchEquiv curryRingEquiv
  simp only [RingEquiv.symm_trans_apply, RingEquiv.piCongrLeft, RingEquiv.symm_symm,
    negacyclicCRTEquiv_symm_apply]
  rfl

/-! ### Galois Slot Rotations and Row Swap -/

/-- Cyclic column index `(col + r) % (2 ^ m / 2)` within a row of the slot matrix. -/
def rotCol {m : ℕ} (r : ℕ) (col : Fin (2 ^ m / 2)) : Fin (2 ^ m / 2) :=
  ⟨(col.val + r) % (2 ^ m / 2), Nat.mod_lt _ (Fin.pos col)⟩

/-- Underlying natural-number value of `rotCol r col`. -/
theorem rotCol_val {m : ℕ} (r : ℕ) (col : Fin (2 ^ m / 2)) :
    (rotCol r col).val = (col.val + r) % (2 ^ m / 2) := by
  unfold rotCol
  rfl

/-- Shifting by zero leaves every column index unchanged. -/
@[simp] theorem rotCol_zero {m : ℕ} (col : Fin (2 ^ m / 2)) : rotCol 0 col = col :=
  Fin.ext (by rw [rotCol_val, add_zero, Nat.mod_eq_of_lt col.isLt])

/-- Consecutive column index shifts compose additively. -/
theorem rotCol_add {m : ℕ} (r₁ r₂ : ℕ) (col : Fin (2 ^ m / 2)) :
    rotCol r₂ (rotCol r₁ col) = rotCol (r₁ + r₂) col :=
  Fin.ext (by simp only [rotCol_val, Nat.mod_add_mod, Nat.add_assoc])

/-- Multiplication by `5 ^ r` maps the CRT slot at `(row, col)` to the CRT slot at
`(row, rotCol r col)`, i.e. slot `col` of the result receives slot `(col + r) % (2 ^ m / 2)` of
the input. -/
theorem slotPerm_five_pow {m : ℕ} (r : ℕ) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    slotPerm (2 ^ m) (5 ^ r) (slotIndex m row col) = slotIndex m row (rotCol r col) := by
  apply fin_eq_of_two_mul_add_one_zmod
  rw [two_mul_slotPerm_add_one _ _ (Odd.pow odd_five), ZMod.natCast_mod, Nat.cast_mul,
    two_mul_slotIndex_add_one_zmod, two_mul_slotIndex_add_one_zmod, Nat.cast_pow, Nat.cast_ofNat,
    rotCol_val]
  have h5 : (5 : ZMod (2 * 2 ^ m)) ^ (col.val + r) =
      (5 : ZMod (2 * 2 ^ m)) ^ ((col.val + r) % (2 ^ m / 2)) := by
    conv_lhs => rw [← Nat.div_add_mod (col.val + r) (2 ^ m / 2), pow_add, pow_mul,
      zmod_five_pow_halfDim_eq_one (one_le_of_fin_half col), one_pow, one_mul]
  rw [← h5, pow_add]
  ring

/-- Multiplication by `2 * 2 ^ m - 1` maps the CRT slot at `(row, col)` to `(row.rev, col)`. -/
theorem slotPerm_swap {m : ℕ} (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    slotPerm (2 ^ m) (2 * 2 ^ m - 1) (slotIndex m row col) = slotIndex m row.rev col := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  apply fin_eq_of_two_mul_add_one_zmod
  rw [two_mul_slotPerm_add_one _ _ (odd_two_mul_two_pow_sub_one m), ZMod.natCast_mod, Nat.cast_mul,
    two_mul_slotIndex_add_one_zmod, two_mul_slotIndex_add_one_zmod, ZMod.natCast_self_sub_one]
  match row with
  | ⟨0, _⟩ => simp [Fin.rev]
  | ⟨1, _⟩ => simp [Fin.rev]

section BatchContext

variable {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
  (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))

/-- Under `τ_{5 ^ r}`, slot `(row, col)` of the result equals slot `(row, rotCol r col)`
(i.e. column `(col + r) % (2 ^ m / 2)`) of the input `a`. -/
theorem batchEquiv_galois_five_pow (r : ℕ) (a : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (galoisAutomorph (5 ^ r) (Odd.pow odd_five) a) row col =
      batchEquiv hm ζ hprim a row (rotCol r col) := by
  simp only [batchEquiv_apply, negacyclicCRTEquiv_galoisAutomorph, slotPerm_five_pow]

/-- Under `τ_{2 * 2 ^ m - 1}`, slot `(row, col)` of the result equals slot `(row.rev, col)` of
the input `a`. -/
theorem batchEquiv_galois_swap (a : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) a)
        row col =
      batchEquiv hm ζ hprim a row.rev col := by
  simp only [batchEquiv_apply, negacyclicCRTEquiv_galoisAutomorph, slotPerm_swap]

/-! ### Range-Bounded Integer Recovery from Mod-`t` Slots -/

private def slotProj (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    Negacyclic (ZMod t) (2 ^ m) →+* ZMod t :=
  (Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp (batchEquiv hm ζ hprim).toRingHom)

private theorem slotProj_aeval {R σ : Type*} [CommSemiring R]
    [Algebra R (Negacyclic (ZMod t) (2 ^ m))] (g : R →+* ZMod t) (p : MvPolynomial σ R)
    (z : σ → R) (a : σ → Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hfg : (slotProj hm ζ hprim row col).comp (algebraMap R _) = g)
    (ha : ∀ i, batchEquiv hm ζ hprim (a i) row col = g (z i)) :
    slotProj hm ζ hprim row col (MvPolynomial.aeval a p) = g (MvPolynomial.eval z p) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id, hfg]
  exact congrArg (fun f => MvPolynomial.eval₂ g f p) (funext ha)

/-- Exact signed-integer slot recovery: if each `a i` holds `(z i : ZMod t)` in slot `(row, col)`
and `2 * |MvPolynomial.eval z p| < t`, then `ZMod.valMinAbs` of `MvPolynomial.aeval a p` at
`(row, col)` equals `MvPolynomial.eval z p` over `ℤ`. -/
theorem valMinAbs_batchEquiv_aeval {σ : Type*} (p : MvPolynomial σ ℤ)
    (z : σ → ℤ) (a : σ → Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2))
    (ha : ∀ i, batchEquiv hm ζ hprim (a i) row col = (z i : ZMod t))
    (hrange : 2 * |MvPolynomial.eval z p| < (t : ℤ)) :
    (batchEquiv hm ζ hprim (MvPolynomial.aeval a p) row col).valMinAbs =
      MvPolynomial.eval z p := by
  change (slotProj hm ζ hprim row col (MvPolynomial.aeval a p)).valMinAbs = _
  rw [slotProj_aeval hm ζ hprim (Int.castRingHom (ZMod t)) p z a row col (Subsingleton.elim _ _) ha]
  exact Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt hrange

/-- Exact unsigned-integer slot recovery: if each `a i` holds `(z i : ZMod t)` in slot `(row, col)`
and `MvPolynomial.eval z p < t`, then `ZMod.val` of `MvPolynomial.aeval a p` at `(row, col)` equals
`MvPolynomial.eval z p` over `ℕ`. -/
theorem val_batchEquiv_aeval_nat {σ : Type*} (p : MvPolynomial σ ℕ)
    (z : σ → ℕ) (a : σ → Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2))
    (ha : ∀ i, batchEquiv hm ζ hprim (a i) row col = (z i : ZMod t))
    (hrange : MvPolynomial.eval z p < t) :
    (batchEquiv hm ζ hprim (MvPolynomial.aeval a p) row col).val = MvPolynomial.eval z p := by
  change (slotProj hm ζ hprim row col (MvPolynomial.aeval a p)).val = _
  rw [slotProj_aeval hm ζ hprim (Nat.castRingHom (ZMod t)) p z a row col (Subsingleton.elim _ _) ha]
  exact ZMod.val_natCast_of_lt hrange

end BatchContext

/-! ### Independent Boundary Witnesses -/

-- Concrete `m = 2, d = 4` and `m = 1, d = 2` layouts via `decide`.
private example :
    (slotIndex 2 0 ⟨0, by decide⟩).val = 0 ∧ (slotIndex 2 0 ⟨1, by decide⟩).val = 2 ∧
    (slotIndex 2 1 ⟨0, by decide⟩).val = 3 ∧ (slotIndex 2 1 ⟨1, by decide⟩).val = 1 ∧
    (slotIndex 1 0 ⟨0, by decide⟩).val = 0 ∧ (slotIndex 1 1 ⟨0, by decide⟩).val = 1 := by
  decide

-- Independent Galois evaluation check at `m = 2, t = 17, ζ = 2` on `p = 1 + 2 * X` (slot values
-- `5, 0, 14, 2` at CRT indices `0, 1, 2, 3`), evaluating `galoisAutomorph` and `negacyclicEval`
-- directly without rewriting by `batchEquiv_galois_*` or `galoisAutomorph_crt_permute`.
private example :
    let hζ : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by rfl
    let p : Negacyclic (ZMod 17) (2 ^ 2) :=
      Negacyclic.ofCoeffs fun i => if i.val = 0 then 1 else if i.val = 1 then 2 else 0
    negacyclicEval (2 : ZMod 17) hζ p ⟨0, by decide⟩ = 5 ∧
    negacyclicEval (2 : ZMod 17) hζ p ⟨2, by decide⟩ = 14 ∧
    negacyclicEval (2 : ZMod 17) hζ p ⟨3, by decide⟩ = 2 ∧
    negacyclicEval (2 : ZMod 17) hζ (galoisAutomorph 5 odd_five p) ⟨0, by decide⟩ = 14 ∧
    negacyclicEval (2 : ZMod 17) hζ (galoisAutomorph 7 (odd_two_mul_two_pow_sub_one 2) p)
      ⟨0, by decide⟩ = 2 := by
  decide

-- Wrap-around counterexample at `m = 2, t = 17, ζ = 2`: `5 * 5 = 25` exceeds `(-17/2, 17/2]` and
-- `[0, 17)`, wrapping to `8 ≠ 25` (the range bound cannot be dropped).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let a₅ := (batchEquiv (m := 2) (by decide) 2 hprim).symm (fun _ _ => (5 : ZMod 17))
    (batchEquiv (by decide) 2 hprim (a₅ * a₅) 0 ⟨0, by decide⟩).valMinAbs = 8 ∧
      (batchEquiv (by decide) 2 hprim (a₅ * a₅) 0 ⟨0, by decide⟩).val = 8 ∧ (8 : ℤ) ≠ 25 := by
  dsimp only
  rw [map_mul]
  simp only [Pi.mul_apply, RingEquiv.apply_symm_apply]
  exact ⟨rfl, rfl, by decide⟩

end Cslib.Crypto.RLWE.SlotBatching

/-! ### BFV and BGV Homomorphic Slotwise Correctness -/

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching

section

variable {m t q : ℕ} [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t)
  (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
  (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
  (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
include hq he

/-- BFV homomorphic multiplication evaluates pointwise multiplication across all SIMD slots. -/
theorem batchEquiv_decrypt_mul {B_s B₁ B₂ : ℕ} (s : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) ksk e_int)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (u₁ u₂ : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (hph₁ : ct₁.phase (castPoly s) =
      castPoly ((delta q t : ℤ) • plainLift ((batchEquiv hm ζ hprim).symm u₁) + v₁))
    (hph₂ : ct₂.phase (castPoly s) =
      castPoly ((delta q t : ℤ) • plainLift ((batchEquiv hm ζ hprim).symm u₂) + v₂))
    (hv₁ : ∀ i : Fin (2 ^ m), |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin (2 ^ m), |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * ((t : ℚ) * (tensorNoiseBound (2 ^ m) t q B_s B₁ B₂ +
        ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) +
        ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (q : ℚ)) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (mul t b ℓ ksk ct₁ ct₂)) = u₁ * u₂ := by
  rw [decrypt_mul b ℓ B_ksk B_s B₁ B₂ hq s hs ksk e_int hrlk he ct₁ ct₂ _ _ v₁ v₂
      hph₁ hph₂ hv₁ hv₂ hdec,
    map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- BFV automorphism key-switching with `τ_{5 ^ r}` produces in slot `(row, col)` the input's slot
`(row, rotCol r col)` (column `(col + r) % (2 ^ m / 2)`). -/
theorem batchEquiv_decrypt_automorphKeySwitch_five_pow {B_v : ℕ} (r : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (hautk : IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk e_int)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((delta q t : ℤ) • plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (decrypt t s (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct)) row col =
      u row (rotCol r col) := by
  rw [decrypt_automorphKeySwitch b ℓ B_ksk B_v hq (5 ^ r) (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) s ksk e_int hautk he ct _ v
      hph hv hdec,
    batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]

/-- BFV automorphism key-switching with `τ_{2 * 2 ^ m - 1}` produces in slot `(row, col)` the
input's slot `(row.rev, col)`. -/
theorem batchEquiv_decrypt_automorphKeySwitch_swap {B_v : ℕ}
    (s : Negacyclic (ZMod q) (2 ^ m))
    (hautk : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      ksk e_int)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((delta q t : ℤ) • plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t s (automorphKeySwitch b ℓ (2 * 2 ^ m - 1)
        (odd_two_mul_two_pow_sub_one m) ksk ct)) row col = u row.rev col := by
  rw [decrypt_automorphKeySwitch b ℓ B_ksk B_v hq (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
      ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) s ksk e_int hautk
      he ct _ v hph hv hdec,
    batchEquiv_galois_swap, RingEquiv.apply_symm_apply]

end

end Cslib.Crypto.RLWE.BFV

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching

section

variable {m t q : ℕ} [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t)
  (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
  (s : Negacyclic (ZMod q) (2 ^ m)) (ksk : KeySwitchKey (2 ^ m) q ℓ)
  (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m)) (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
include hq he

/-- BGV homomorphic multiplication evaluates pointwise multiplication across all SIMD slots. -/
theorem batchEquiv_decrypt_mul {B₁ B₂ : ℕ}
    (hrlk : IsKSK b s (s ^ 2) ksk fun j => (t : ℤ) • e_int j)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (u₁ u₂ : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = (batchEquiv hm ζ hprim).symm u₁)
    (hm₂ : castPoly (q := t) v₂ = (batchEquiv hm ζ hprim).symm u₂)
    (hv₁ : ∀ i : Fin (2 ^ m), |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin (2 ^ m), |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (2 ^ m * B₁ * B₂ + t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q) :
    batchEquiv hm ζ hprim (decrypt t s (mulRelin b ℓ ksk ct₁ ct₂)) = u₁ * u₂ := by
  rw [mul_correct b ℓ B_ksk B₁ B₂ hq s ksk e_int hrlk he ct₁ ct₂ v₁ v₂ _ _
      hph₁ hph₂ hm₁ hm₂ hv₁ hv₂ hdec,
    map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- BGV automorphism key-switching with `τ_{5 ^ r}` produces in slot `(row, col)` the input's slot
`(row, rotCol r col)` (column `(col + r) % (2 ^ m / 2)`). -/
theorem batchEquiv_decrypt_automorphKeySwitch_five_pow {B : ℕ} (r : ℕ)
    (haut : IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk
      fun j => (t : ℤ) • e_int j)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (B + t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (decrypt t s (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct)) row col =
      u row (rotCol r col) := by
  rw [automorphKeySwitch_correct b ℓ B_ksk B hq (5 ^ r) (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) s ksk e_int haut he ct v _
      hph hmu hv hdec,
    batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]

/-- BGV automorphism key-switching with `τ_{2 * 2 ^ m - 1}` produces in slot `(row, col)` the
input's slot `(row.rev, col)`. -/
theorem batchEquiv_decrypt_automorphKeySwitch_swap {B : ℕ}
    (haut : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) ksk
      fun j => (t : ℤ) • e_int j)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (B + t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t s (automorphKeySwitch b ℓ (2 * 2 ^ m - 1)
        (odd_two_mul_two_pow_sub_one m) ksk ct)) row col = u row.rev col := by
  rw [automorphKeySwitch_correct b ℓ B_ksk B hq (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
      ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) s ksk e_int haut
      he ct v _ hph hmu hv hdec,
    batchEquiv_galois_swap, RingEquiv.apply_symm_apply]

end

end Cslib.Crypto.RLWE.BGV
