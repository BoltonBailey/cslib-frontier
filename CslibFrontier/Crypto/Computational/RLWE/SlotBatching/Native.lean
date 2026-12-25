/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for BFV/BGV SIMD Slot Batching and Galois Rotations

Provides polynomial-time native `List ℕ` and `List ℕ × List ℕ` realizations of the `2 × (2 ^ m / 2)`
BFV/BGV CRT SIMD slot isomorphism `batchEquiv` and its Galois column-rotation (`τ_{5 ^ r}`) and
row-swap (`τ_{2 * 2 ^ m - 1}`) automorphisms, with exact semantic bridges to
`CslibFrontier.Crypto.Computational.RLWE.SlotBatching` and binary/list `ComputableInPolyTime`
certificates:

1. **Native slot indexing and decoding** (`slotIndexNat`, `slotMatrixResidues`,
   `slotDecodeResidues`): evaluates a degree-`< 2 ^ m` residue polynomial at the `2 × (2 ^ m / 2)`
   hypercube CRT indices via `crtEvalSlot` and `powMod`, proved equal to `batchEquiv`.
2. **Native slot encoding and round-trip identities** (`slotEncodeResidues`): maps a
   `2 × (2 ^ m / 2)` pair of residue rows into CRT evaluation order and interpolates via
   `negacyclicInvEvalResidues`, proved equal to `batchEquiv.symm` and mutually inverse to
   `slotDecodeResidues`.
3. **Native Galois column rotation and row swap** (`slotRotateColResidues`, `slotSwapRowsResidues`,
   `slotRotatePlainResidues`): applies `galoisAutomorphResidues` with `powMod (2 * d) 5 r` (for
   binary shift `r`) and `2 * d - 1` modulo any nonzero modulus `q`, proved equal to
   `galoisAutomorph (5 ^ r)` and `galoisAutomorph (2 * 2 ^ m - 1)`, together with exact SIMD
   commutation laws with `slotDecodeResidues`, `slotEncodeResidues`, `addResidues`, and
   `negacyclicMulResidues`.
4. **Polynomial-time Turing machine certificates**: `@[fun_prop]` `ComputableInPolyTime` witnesses
   for `slotDecodeResidues` and `slotEncodeResidues` with binary scalars (`encNat`) and residue
   lists (`encList encNat`), deriving polynomial degree from list length so no unary degree
   parameter is required on the top-level operations (the internal helper certificate for
   `slotIndexNat` is `private`).

## Scope

This module provides native residue-list representation arithmetic for the completely splitting
prime-modulus `2 × (2 ^ m / 2)` SIMD slot batching layer (`1 ≤ m`, `2 * 2 ^ m ∣ t - 1`) and
`ComputableInPolyTime` certificates for `slotDecodeResidues` and `slotEncodeResidues` (consumed
by `CslibFrontier/Crypto/Computational/RLWE/PublicKey/SlotBatching.lean`); it makes no new
hardness assumption or security claim. Galois rotation and row-swap equivalences hold for every
dimension `2 ^ m` (`m : ℕ`) and every nonzero modulus `q`, so they apply uniformly to both
plaintexts and ciphertexts. `ComputableInPolyTime` certificates for `slotRotateColResidues`,
`slotSwapRowsResidues`, and `slotRotatePlainResidues` are deferred until a homomorphic-rotation
or key-switching consumer is added. The five native round-trip and rotation/swap commutation
theorems whose statements do not reference `batchEquiv` likewise hold for every `m : ℕ` (yielding
empty `2 × 0` rows at `m = 0`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotIndexNat`: native natural-number CRT slot index for
  dimension `d`, row `row`, and column `col` via `powMod`.
* `Cslib.Crypto.RLWE.SlotBatching.slotMatrixResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.encSlotMatrixResidues`: canonical `2 × (2 ^ m / 2)` residue-row
  pair representing a slot matrix `Fin 2 → Fin (2 ^ m / 2) → ZMod t` and its binary encoding.
* `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues`: native residue-list SIMD slot decoding
  matching `batchEquiv`.
* `Cslib.Crypto.RLWE.SlotBatching.slotEncodeResidues`: native residue-list SIMD slot encoding
  matching `batchEquiv.symm`.
* `Cslib.Crypto.RLWE.SlotBatching.slotRotateColResidues`: native residue-list Galois column
  rotation `τ_{5 ^ r}` with binary shift `r`.
* `Cslib.Crypto.RLWE.SlotBatching.slotSwapRowsResidues`: native residue-list Galois row swap
  `τ_{2 * d - 1}`.
* `Cslib.Crypto.RLWE.SlotBatching.slotRotatePlainResidues`: cyclic left rotation of each row of a
  two-row slot residue matrix by `r`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotIndexNat_eq`: agreement of `slotIndexNat` with `slotIndex`.
* `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotEncodeResidues_eq`: exact equivalence with `batchEquiv` and
  `batchEquiv.symm`.
* `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_slotEncodeResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotEncodeResidues_slotDecodeResidues`: native encode/decode
  round-trip identities.
* `Cslib.Crypto.RLWE.SlotBatching.slotRotateColResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotSwapRowsResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotRotatePlainResidues_eq`: exact equivalence of native Galois
  rotations and plain row rotation with `galoisAutomorph` and `rotCol`.
* `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_addResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_negacyclicMulResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_slotRotateColResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotDecodeResidues_slotSwapRowsResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotRotateColResidues_slotEncodeResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotSwapRowsResidues_slotEncodeResidues`: native SIMD addition,
  multiplication, column-rotation, and row-swap commutation theorems.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotDecodeResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotEncodeResidues`: polynomial-time
  Turing machine certificates with binary scalars and residue lists.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465--482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### Native Slot Indexing and Two-Row Representation -/

/-- Native natural-number CRT slot index for dimension `d`, row `row ∈ {0, 1}`, and column `col`,
computed via `powMod (2 * d) 5 col` so the index stays below `d`. -/
@[expose] def slotIndexNat (d row col : ℕ) : ℕ :=
  if d = 0 then 0
  else ((powMod (2 * d) 5 col * (if row = 0 then 1 else 2 * d - 1)) % (2 * d)) / 2

/-- `slotIndexNat (2 ^ m)` agrees with `(slotIndex m row col).val`. -/
theorem slotIndexNat_eq (m : ℕ) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    slotIndexNat (2 ^ m) row.val col.val = (slotIndex m row col).val := by
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have h2d : 2 * 2 ^ m ≠ 0 := by positivity
  rw [slotIndexNat, ite_eq_right_iff.mpr (fun h => absurd h hd), slotIndex_val,
    powMod_of_ne_zero h2d]
  match row with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [Nat.mod_mul_mod]

/-- `slotIndexNat` is computable in polynomial time with unary dimension `d`, binary `row` and
`col`, and unary output bounded by `d`. -/
@[fun_prop]
private theorem computableInPolyTime_slotIndexNat {α : Type} {enc : α ↪ List Bool}
    {d row col : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hrow : ComputableInPolyTime row enc encNat)
    (hcol : ComputableInPolyTime col enc encNat) :
    ComputableInPolyTime (fun x => slotIndexNat (d x) (row x) (col x)) enc encUnary := by
  have _ : ComputableInPolyTime (fun x => powMod (2 * d x) 5 (col x)) enc encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) hcol
  have hbin : ComputableInPolyTime (fun x => slotIndexNat (d x) (row x) (col x)) enc encNat := by
    realize_ppt [slotIndexNat]
  refine (ComputableInPolyTime.binary_min_unary' hd hbin).of_enc_eq fun x =>
    congrArg encUnary (Nat.min_eq_right ?_).symm
  unfold slotIndexNat
  by_cases hd0 : d x = 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    have hlt := Nat.mod_lt (powMod (2 * d x) 5 (col x) * (if row x = 0 then 1 else 2 * d x - 1))
      (by omega : 0 < 2 * d x)
    omega

/-- Canonical `2 × (2 ^ m / 2)` residue-row pair representing a slot matrix
`u : Fin 2 → Fin (2 ^ m / 2) → ZMod t`. -/
@[expose] def slotMatrixResidues {m t : ℕ} (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    List ℕ × List ℕ :=
  (List.ofFn fun col => (u 0 col).val, List.ofFn fun col => (u 1 col).val)

/-- Binary encoding of a two-row slot residue matrix: the product of the two framed lists of
binary natural residues. -/
abbrev encSlotMatrixResidues : List ℕ × List ℕ ↪ List Bool :=
  encProd (encList encNat) (encList encNat)

/-! ### Native Slot Decoding and Encoding -/

/-- Native residue-list SIMD slot decoding of a polynomial `p` modulo `t` at root `ζ`, returning
the `2 × (p.length / 2)` slot residue rows matching `batchEquiv`. -/
@[expose] def slotDecodeResidues (t ζ : ℕ) (p : List ℕ) : List ℕ × List ℕ :=
  let d := p.length
  let half := d / 2
  ((List.range half).map fun col => crtEvalSlot d t ζ (slotIndexNat d 0 col) p % t,
   (List.range half).map fun col => crtEvalSlot d t ζ (slotIndexNat d 1 col) p % t)

private theorem crtEvalSlot_slotIndexNat {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    crtEvalSlot (2 ^ m) t ζ.val (slotIndexNat (2 ^ m) row.val col.val) (polyResidues a.coeffs) %
        t =
      (batchEquiv hm ζ hprim a row col).val := by
  rw [slotIndexNat_eq, batchEquiv_apply, ← natCast_crtEvalSlot ζ hprim a,
    ← ZMod.natCast_mod, ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos t))]

/-- `slotDecodeResidues` on `polyResidues a.coeffs` equals
`slotMatrixResidues (batchEquiv hm ζ hprim a)`. -/
theorem slotDecodeResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m)) :
    slotDecodeResidues t ζ.val (polyResidues a.coeffs) =
      slotMatrixResidues (batchEquiv hm ζ hprim a) := by
  dsimp only [slotDecodeResidues, slotMatrixResidues]
  have hlen : (polyResidues a.coeffs).length = 2 ^ m := by simp [polyResidues]
  rw [hlen]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun col => crtEvalSlot_slotIndexNat hm ζ hprim a 0 col
  · dsimp only
    rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun col => crtEvalSlot_slotIndexNat hm ζ hprim a 1 col

/-- `slotDecodeResidues` is computable in polynomial time with binary `t`, `ζ` and residue list
`p`. -/
@[fun_prop]
theorem computableInPolyTime_slotDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ : α → ℕ} {p : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => slotDecodeResidues (t x) (ζ x) (p x))
      enc encSlotMatrixResidues := by
  realize_ppt [slotDecodeResidues]

/-- Native residue-list SIMD slot encoding of a `2 × half` residue-row pair `slots` modulo prime
`t` at root `ζ`, matching `batchEquiv.symm` via `negacyclicInvEvalResidues`. -/
@[expose] def slotEncodeResidues (t ζ : ℕ) (slots : List ℕ × List ℕ) : List ℕ :=
  let half := slots.1.length
  if half = 0 then []
  else
    let d := 2 * half
    let crtVec := (List.range d).map fun j =>
      ((List.range half).map fun col =>
        (if slotIndexNat d 0 col = j then slots.1.getD col 0 % t else 0) +
        (if slotIndexNat d 1 col = j then slots.2.getD col 0 % t else 0)).sum % t
    negacyclicInvEvalResidues d t ζ crtVec

/-- `slotEncodeResidues` on `slotMatrixResidues u` equals
`polyResidues ((batchEquiv hm ζ hprim).symm u).coeffs`. -/
theorem slotEncodeResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotEncodeResidues t ζ.val (slotMatrixResidues u) =
      polyResidues ((batchEquiv hm ζ hprim).symm u).coeffs := by
  have ht2 : t ≠ 2 := by
    rintro rfl
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 : ζ ≠ 1 := hprim.ne_one (by omega)
    have h0 : ζ = 0 := by
      have hlt := ZMod.val_lt ζ
      have hne : ζ.val ≠ 1 := fun hv => h1 (by rw [← ZMod.natCast_zmod_val ζ, hv, Nat.cast_one])
      exact (ZMod.val_eq_zero ζ).mp (by omega)
    exact (zero_ne_one (α := ZMod 2))
      (by simpa [h0, zero_pow (show 2 * 2 ^ m ≠ 0 by omega)] using hprim.pow_eq_one)
  have hd : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hhalf : 2 ^ m / 2 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  dsimp only [slotEncodeResidues]
  rw [batchEquiv_symm_apply, ← negacyclicInvEvalResidues_eq ht2 ζ]
  have hlen : (slotMatrixResidues u).1.length = 2 ^ m / 2 := by simp [slotMatrixResidues]
  rw [hlen, ite_eq_right_iff.mpr (fun h => absurd h hhalf), hd]
  congr 1
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  set p := (slotIndexEquiv hm).symm j
  have hp : slotIndex m p.1 p.2 = j := by
    rw [← slotIndexEquiv_apply hm p]
    exact (slotIndexEquiv hm).apply_symm_apply j
  have huniq (row : Fin 2) (col : Fin (2 ^ m / 2)) :
      slotIndexNat (2 ^ m) row.val col.val = j.val ↔ row = p.1 ∧ col = p.2 := by
    rw [slotIndexNat_eq, ← Fin.ext_iff, ← hp]
    constructor
    · intro h
      have hpair : (row, col) = p := (slotIndexEquiv hm).injective (by
        rw [slotIndexEquiv_apply, slotIndexEquiv_apply]
        exact h)
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [List.map_range_eq_ofFn, List.sum_ofFn, Finset.sum_eq_single p.2]
  · simp only [slotMatrixResidues, List.getD_ofFn, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hp1_lt := p.1.isLt
    rcases (show p.1.val = 0 ∨ p.1.val = 1 by omega) with h0 | h1
    · have h0' : p.1 = 0 := Fin.ext h0
      have ht0 : slotIndexNat (2 ^ m) 0 p.2.val = j.val := (huniq 0 p.2).mpr ⟨h0'.symm, rfl⟩
      have hf1 : slotIndexNat (2 ^ m) 1 p.2.val ≠ j.val := fun h => by
        have h10 := ((huniq 1 p.2).mp h).1
        omega
      simp only [ht0, hf1, ↓reduceIte, add_zero, h0', Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · have h1' : p.1 = 1 := Fin.ext h1
      have hf0 : slotIndexNat (2 ^ m) 0 p.2.val ≠ j.val := fun h => by
        have h01 := ((huniq 0 p.2).mp h).1
        omega
      have ht1 : slotIndexNat (2 ^ m) 1 p.2.val = j.val := (huniq 1 p.2).mpr ⟨h1'.symm, rfl⟩
      simp only [hf0, ht1, ↓reduceIte, zero_add, h1', Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · intro col _ hne
    have hf0 : slotIndexNat (2 ^ m) 0 col.val ≠ j.val := fun h => hne ((huniq 0 col).mp h).2
    have hf1 : slotIndexNat (2 ^ m) 1 col.val ≠ j.val := fun h => hne ((huniq 1 col).mp h).2
    simp only [hf0, hf1, ↓reduceIte, add_zero]
  · intro h
    exact absurd (Finset.mem_univ p.2) h

/-- `slotEncodeResidues` is computable in polynomial time with binary `t`, `ζ` and slot residue
rows `slots`. -/
@[fun_prop]
theorem computableInPolyTime_slotEncodeResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ : α → ℕ} {slots : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hslots : ComputableInPolyTime slots enc encSlotMatrixResidues) :
    ComputableInPolyTime (fun x => slotEncodeResidues (t x) (ζ x) (slots x))
      enc (encList encNat) := by
  realize_ppt [slotEncodeResidues]

/-- Decoding a natively encoded slot matrix recovers the original slot residue rows. -/
theorem slotDecodeResidues_slotEncodeResidues {m t : ℕ} [Fact t.Prime] (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotDecodeResidues t ζ.val (slotEncodeResidues t ζ.val (slotMatrixResidues u)) =
      slotMatrixResidues u := by
  cases m with
  | zero => simp [slotMatrixResidues, slotEncodeResidues, slotDecodeResidues]
  | succ m =>
    rw [slotEncodeResidues_eq (Nat.succ_pos m) ζ hprim,
      slotDecodeResidues_eq (Nat.succ_pos m) ζ hprim, RingEquiv.apply_symm_apply]

/-- Encoding a natively decoded polynomial recovers `polyResidues a.coeffs`. -/
theorem slotEncodeResidues_slotDecodeResidues {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m)) :
    slotEncodeResidues t ζ.val (slotDecodeResidues t ζ.val (polyResidues a.coeffs)) =
      polyResidues a.coeffs := by
  rw [slotDecodeResidues_eq hm ζ hprim, slotEncodeResidues_eq hm ζ hprim,
    RingEquiv.symm_apply_apply]

/-! ### Native Galois Column Rotation, Row Swap, and Plain Slot Rotation -/

/-- Native residue-list Galois column rotation `τ_{5 ^ r}` modulo `q`, reducing `5 ^ r` modulo
`2 * p.length` via `powMod` so binary shift amounts `r` run in polynomial time. -/
@[expose] def slotRotateColResidues (q r : ℕ) (p : List ℕ) : List ℕ :=
  let d := p.length
  if d = 0 then []
  else galoisAutomorphResidues d q (powMod (2 * d) 5 r) p

/-- `slotRotateColResidues` matches `galoisAutomorph (5 ^ r)` for every dimension `2 ^ m` and
every nonzero modulus `q`. -/
theorem slotRotateColResidues_eq {m q : ℕ} [NeZero q] (r : ℕ)
    (p : Negacyclic (ZMod q) (2 ^ m)) :
    slotRotateColResidues q r (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph (5 ^ r) (Odd.pow odd_five) p).coeffs := by
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hk_eq : powMod (2 * 2 ^ m) 5 r = 5 ^ r % (2 * 2 ^ m) :=
    powMod_of_ne_zero (by positivity) 5 r
  have hk_odd : Odd (powMod (2 * 2 ^ m) 5 r) := by
    rw [hk_eq, Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    exact Nat.odd_iff.mp (Odd.pow odd_five)
  have hlen : (polyResidues p.coeffs).length = 2 ^ m := by simp [polyResidues]
  dsimp only [slotRotateColResidues]
  rw [hlen, ite_eq_right_iff.mpr (fun h => absurd h hd),
    galoisAutomorphResidues_polyResidues _ hk_odd,
    galoisAutomorph_congr hk_odd (Odd.pow odd_five) (by rw [hk_eq, Nat.mod_mod])]

/-- Native residue-list Galois row swap `τ_{2 * p.length - 1}` modulo `q`. -/
@[expose] def slotSwapRowsResidues (q : ℕ) (p : List ℕ) : List ℕ :=
  let d := p.length
  if d = 0 then []
  else galoisAutomorphResidues d q (2 * d - 1) p

/-- `slotSwapRowsResidues` matches `galoisAutomorph (2 * 2 ^ m - 1)` for every dimension `2 ^ m`
and every nonzero modulus `q`. -/
theorem slotSwapRowsResidues_eq {m q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) (2 ^ m)) :
    slotSwapRowsResidues q (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p).coeffs := by
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hlen : (polyResidues p.coeffs).length = 2 ^ m := by simp [polyResidues]
  dsimp only [slotSwapRowsResidues]
  rw [hlen, ite_eq_right_iff.mpr (fun h => absurd h hd), galoisAutomorphResidues_polyResidues]

/-- Cyclically left-rotates each row of a two-row slot residue matrix by `r` positions, matching
the plaintext column shift `rotCol r`. -/
@[expose] def slotRotatePlainResidues (r : ℕ) (slots : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let rotRow (row : List ℕ) : List ℕ :=
    let k := r % row.length
    row.drop k ++ row.take k
  (rotRow slots.1, rotRow slots.2)

private theorem rotRow_ofFn {n : ℕ} (r : ℕ) (f : Fin n → ℕ) :
    (List.ofFn f).drop (r % (List.ofFn f).length) ++
        (List.ofFn f).take (r % (List.ofFn f).length) =
      List.ofFn fun col : Fin n => f ⟨(col.val + r) % n, Nat.mod_lt _ (Fin.pos col)⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  rw [← List.rotate_eq_drop_append_take_mod, List.rotate_ofFn]
  refine congrArg List.ofFn <| funext fun col => congrArg f ?_
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod_mod]

/-- `slotRotatePlainResidues r` shifts every column of `slotMatrixResidues u` by `rotCol r`. -/
theorem slotRotatePlainResidues_eq {m t : ℕ} (r : ℕ)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotRotatePlainResidues r (slotMatrixResidues u) =
      slotMatrixResidues fun row col => u row (rotCol r col) := by
  dsimp only [slotRotatePlainResidues, slotMatrixResidues]
  have hcol (col : Fin (2 ^ m / 2)) :
      (⟨(col.val + r) % (2 ^ m / 2), Nat.mod_lt _ (Fin.pos col)⟩ : Fin (2 ^ m / 2)) =
        rotCol r col :=
    Fin.ext (rotCol_val r col).symm
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [rotRow_ofFn]
    exact congrArg List.ofFn <| funext fun col => congrArg (fun c => (u 0 c).val) (hcol col)
  · dsimp only
    rw [rotRow_ofFn]
    exact congrArg List.ofFn <| funext fun col => congrArg (fun c => (u 1 c).val) (hcol col)

/-! ### Native SIMD Addition, Multiplication, Rotation, and Swap Commutation -/

/-- Native residue addition decodes to slotwise addition under `slotDecodeResidues`. -/
theorem slotDecodeResidues_addResidues {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a b : Negacyclic (ZMod t) (2 ^ m)) :
    slotDecodeResidues t ζ.val (addResidues t (polyResidues a.coeffs) (polyResidues b.coeffs)) =
      slotMatrixResidues (batchEquiv hm ζ hprim a + batchEquiv hm ζ hprim b) := by
  rw [addResidues_polyResidues, ← Negacyclic.coeffs_add, slotDecodeResidues_eq hm ζ hprim, map_add]

/-- Native negacyclic residue multiplication decodes to slotwise multiplication under
`slotDecodeResidues`. -/
theorem slotDecodeResidues_negacyclicMulResidues {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a b : Negacyclic (ZMod t) (2 ^ m)) :
    slotDecodeResidues t ζ.val
        (negacyclicMulResidues (2 ^ m) t (polyResidues a.coeffs) (polyResidues b.coeffs)) =
      slotMatrixResidues (batchEquiv hm ζ hprim a * batchEquiv hm ζ hprim b) := by
  rw [show negacyclicMulResidues (2 ^ m) t (polyResidues a.coeffs) (polyResidues b.coeffs) =
      polyResidues (a * b).coeffs by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos t) a.coeffs b.coeffs,
    slotDecodeResidues_eq hm ζ hprim, map_mul]

/-- Native Galois column rotation `slotRotateColResidues` commutes with `slotDecodeResidues` into
plain cyclic row rotation `slotRotatePlainResidues`. -/
theorem slotDecodeResidues_slotRotateColResidues {m t : ℕ} [Fact t.Prime] (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (r : ℕ) (a : Negacyclic (ZMod t) (2 ^ m)) :
    slotDecodeResidues t ζ.val (slotRotateColResidues t r (polyResidues a.coeffs)) =
      slotRotatePlainResidues r (slotDecodeResidues t ζ.val (polyResidues a.coeffs)) := by
  cases m with
  | zero =>
    rw [slotRotateColResidues_eq]
    simp [slotDecodeResidues, slotRotatePlainResidues, polyResidues]
  | succ m =>
    rw [slotRotateColResidues_eq, slotDecodeResidues_eq (Nat.succ_pos m) ζ hprim,
      slotDecodeResidues_eq (Nat.succ_pos m) ζ hprim, slotRotatePlainResidues_eq]
    dsimp only [slotMatrixResidues]
    simp only [batchEquiv_galois_five_pow]

/-- Native Galois row swap `slotSwapRowsResidues` commutes with `slotDecodeResidues` into
`Prod.swap` of the two slot rows. -/
theorem slotDecodeResidues_slotSwapRowsResidues {m t : ℕ} [Fact t.Prime] (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m)) :
    slotDecodeResidues t ζ.val (slotSwapRowsResidues t (polyResidues a.coeffs)) =
      (slotDecodeResidues t ζ.val (polyResidues a.coeffs)).swap := by
  cases m with
  | zero =>
    rw [slotSwapRowsResidues_eq]
    simp [slotDecodeResidues, polyResidues]
  | succ m =>
    rw [slotSwapRowsResidues_eq, slotDecodeResidues_eq (Nat.succ_pos m) ζ hprim,
      slotDecodeResidues_eq (Nat.succ_pos m) ζ hprim]
    dsimp only [slotMatrixResidues, Prod.swap]
    simp only [batchEquiv_galois_swap]
    rfl

/-- Native Galois column rotation on a natively encoded slot matrix agrees with encoding the
plainly rotated slot rows. -/
theorem slotRotateColResidues_slotEncodeResidues {m t : ℕ} [Fact t.Prime] (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotRotateColResidues t r (slotEncodeResidues t ζ.val (slotMatrixResidues u)) =
      slotEncodeResidues t ζ.val (slotRotatePlainResidues r (slotMatrixResidues u)) := by
  cases m with
  | zero =>
    simp [slotMatrixResidues, slotEncodeResidues, slotRotateColResidues, slotRotatePlainResidues]
  | succ m =>
    rw [slotEncodeResidues_eq (Nat.succ_pos m) ζ hprim, slotRotateColResidues_eq,
      slotRotatePlainResidues_eq, slotEncodeResidues_eq (Nat.succ_pos m) ζ hprim]
    congr 2
    apply (batchEquiv (Nat.succ_pos m) ζ hprim).injective
    funext row col
    rw [batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- Native Galois row swap on a natively encoded slot matrix agrees with encoding the swapped
slot rows. -/
theorem slotSwapRowsResidues_slotEncodeResidues {m t : ℕ} [Fact t.Prime] (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotSwapRowsResidues t (slotEncodeResidues t ζ.val (slotMatrixResidues u)) =
      slotEncodeResidues t ζ.val (slotMatrixResidues u).swap := by
  cases m with
  | zero => simp [slotMatrixResidues, slotEncodeResidues, slotSwapRowsResidues]
  | succ m =>
    have hswap : (slotMatrixResidues u).swap = slotMatrixResidues fun row col => u row.rev col :=
      rfl
    rw [slotEncodeResidues_eq (Nat.succ_pos m) ζ hprim, slotSwapRowsResidues_eq, hswap,
      slotEncodeResidues_eq (Nat.succ_pos m) ζ hprim]
    congr 2
    apply (batchEquiv (Nat.succ_pos m) ζ hprim).injective
    funext row col
    rw [batchEquiv_galois_swap, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-! ### Closed Non-Degenerate Witnesses (`m = 2`, `d = 4`, `t = 17`, `ζ = 2`) -/

-- Concrete `m = 2, d = 4, t = 17, ζ = 2` witness on `p = 1 + 2*X + 3*X^2 + 4*X^3` (distinct
-- nonzero `2 × 2` slots `([15, 11], [16, 13])`): exercises slot indexing, native encode/decode
-- round-trip, nontrivial `r = 1` and reduced binary `r = 5` column rotations, and row swap.
private example :
    let p : List ℕ := [1, 2, 3, 4]
    let slots : List ℕ × List ℕ := ([15, 11], [16, 13])
    slotIndexNat 4 0 0 = 0 ∧ slotIndexNat 4 0 1 = 2 ∧
    slotIndexNat 4 1 0 = 3 ∧ slotIndexNat 4 1 1 = 1 ∧
    slotDecodeResidues 17 2 p = slots ∧
    slotEncodeResidues 17 2 slots = p ∧
    slotRotateColResidues 17 1 p = [1, 15, 3, 13] ∧
    slotRotateColResidues 17 5 p = [1, 15, 3, 13] ∧
    slotDecodeResidues 17 2 (slotRotateColResidues 17 1 p) = ([11, 15], [13, 16]) ∧
    slotSwapRowsResidues 17 p = [1, 13, 14, 15] ∧
    slotDecodeResidues 17 2 (slotSwapRowsResidues 17 p) = ([16, 13], [15, 11]) := by
  let a : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 3, 4]
  have ha : polyResidues a.coeffs = [1, 2, 3, 4] := by
    dsimp only [a]
    decide
  have hdec_alg :
      (List.ofFn fun col : Fin (2 ^ 2 / 2) =>
          (∑ x : Fin (2 ^ 2), a.coeffs x *
            ((2 : ZMod 17) ^ (2 * (slotIndex 2 0 col).val + 1)) ^ x.val).val,
       List.ofFn fun col : Fin (2 ^ 2 / 2) =>
          (∑ x : Fin (2 ^ 2), a.coeffs x *
            ((2 : ZMod 17) ^ (2 * (slotIndex 2 1 col).val + 1)) ^ x.val).val) =
        ([15, 11], [16, 13]) := by
    simp only [a, slotIndex_val]
    decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
  have hdec : slotDecodeResidues 17 2 [1, 2, 3, 4] = ([15, 11], [16, 13]) := by
    rw [← ha]
    change slotDecodeResidues 17 (2 : ZMod 17).val (polyResidues a.coeffs) = _
    rw [slotDecodeResidues_eq (m := 2) (by decide) (2 : ZMod 17) hprim a]
    simpa only [slotMatrixResidues, batchEquiv_apply, negacyclicCRTEquiv_apply] using hdec_alg
  have henc : slotEncodeResidues 17 2 ([15, 11], [16, 13]) = [1, 2, 3, 4] := by
    rw [← hdec, ← ha]
    exact slotEncodeResidues_slotDecodeResidues (m := 2) (by decide) (2 : ZMod 17) hprim a
  have hrot1 : slotRotateColResidues 17 1 [1, 2, 3, 4] = [1, 15, 3, 13] := by
    rw [← ha, slotRotateColResidues_eq (m := 2) 1 a]
    simp only [a, polyResidues, coeffs_galoisAutomorph_eq_sum]
    clear ‹Fact (Nat.Prime 17)› hprim
    decide
  have hrot5 : slotRotateColResidues 17 5 [1, 2, 3, 4] = [1, 15, 3, 13] := by
    rw [← ha, slotRotateColResidues_eq (m := 2) 5 a,
      galoisAutomorph_congr (Odd.pow odd_five) (Odd.pow odd_five) (k₂ := 5 ^ 1) (by decide),
      ← slotRotateColResidues_eq (m := 2) 1 a, ha, hrot1]
  have hrotDec : slotDecodeResidues 17 2 (slotRotateColResidues 17 1 [1, 2, 3, 4]) =
      ([11, 15], [13, 16]) := by
    rw [← ha]
    change slotDecodeResidues 17 (2 : ZMod 17).val
      (slotRotateColResidues 17 1 (polyResidues a.coeffs)) = _
    rw [slotDecodeResidues_slotRotateColResidues (m := 2) (2 : ZMod 17) hprim 1 a,
      ha, show (2 : ZMod 17).val = 2 from rfl, hdec]
    decide
  have hswap : slotSwapRowsResidues 17 [1, 2, 3, 4] = [1, 13, 14, 15] := by
    rw [← ha, slotSwapRowsResidues_eq (m := 2) a]
    simp only [a, polyResidues, coeffs_galoisAutomorph_eq_sum]
    clear ‹Fact (Nat.Prime 17)› hprim
    decide
  have hswapDec : slotDecodeResidues 17 2 (slotSwapRowsResidues 17 [1, 2, 3, 4]) =
      ([16, 13], [15, 11]) := by
    rw [← ha]
    change slotDecodeResidues 17 (2 : ZMod 17).val
      (slotSwapRowsResidues 17 (polyResidues a.coeffs)) = _
    rw [slotDecodeResidues_slotSwapRowsResidues (m := 2) (2 : ZMod 17) hprim a,
      ha, show (2 : ZMod 17).val = 2 from rfl, hdec]
    rfl
  exact ⟨by decide, by decide, by decide, by decide,
    hdec, henc, hrot1, hrot5, hrotDec, hswap, hswapDec⟩

-- Closed polynomial-time round-trip composition of decode and re-encode under purely binary/list
-- encodings.
private example :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List ℕ =>
        slotEncodeResidues x.1.1 x.1.2 (slotDecodeResidues x.1.1 x.1.2 x.2))
      (encProd (encProd encNat encNat) (encList encNat))
      (encList encNat) := by
  realize_ppt

end Cslib.Crypto.RLWE.SlotBatching
