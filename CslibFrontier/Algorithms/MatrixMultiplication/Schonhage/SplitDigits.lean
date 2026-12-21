/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DigitCodes
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
public import CslibFrontier.Foundations.Data.Nat.OfDigits
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Foundations.Data.Finset.OrderedFilter

/-!
# Splitting flat tensor digits into band indices and band values

Outer digits `0,1,2` contribute to a base-three offset. Inner digits `3,4,5,6`
contribute to a base-four offset and set the corresponding binary mask bit. All positions
are least significant first, in the encoder's existing numbering.

This module also defines the pure numeric band-array lookup `BandDigits.bandValue` and proves its
exact agreement with the mathematical `bandArrayL` and `bandArrayR` arrays under
`MaskTable.layout`, shared between Word-RAM and multi-tape TM realizations.

## Main definitions

* `BandDigits.parts`: the three indices computed by the digit-splitting recurrence.
* `BandDigits.sevenDigits`: exactly `L` base-seven digits, retaining leading zeros.
* `BandDigits.bandValue`: numeric specification of one guarded band-array entry.

## Main results

* `BandDigits.parts_bounds`: component bounds derived from the original depth.
* `BandDigits.parts_lists`: the compressed digit-list interpretation of all three indices.
* `BandDigits.bandValue_left`, `BandDigits.bandValue_right`: numeric band reads match
  the mathematical `bandArrayL`/`bandArrayR` arrays for `MaskTable.layout`.
* `BandDigits.selected_parts_bounds`: compressed offsets of a selected mask fit `N0` and `D`.
-/

@[expose] public section

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.BandDigits

open Cslib.ForMathlib.Nat (ofDigits_finFunctionFinEquiv)

/-- Binary level mask and the two compressed offsets. -/
structure Parts where
  /-- Inner-level mask. -/
  mask : ℕ
  /-- Base-three outer offset. -/
  outer : ℕ
  /-- Base-four inner offset. -/
  inner : ℕ
  deriving DecidableEq, Repr

/-- Remove one base-seven digit, recursively interpreting the remaining higher levels. -/
def parts : ℕ → ℕ → Parts
  | 0, _ => ⟨0, 0, 0⟩
  | L + 1, a =>
    let tail := parts L (a / 7)
    if a % 7 < 3 then ⟨2 * tail.mask, a % 7 + 3 * tail.outer, tail.inner⟩
    else ⟨1 + 2 * tail.mask, tail.outer, (a % 7 - 3) + 4 * tail.inner⟩

/-- Component fits depend only on the input depth, even for an unbounded argument. -/
theorem parts_bounds (L a : ℕ) :
    (parts L a).mask < 2 ^ L ∧ (parts L a).outer < 3 ^ L ∧ (parts L a).inner < 4 ^ L := by
  induction L generalizing a with
  | zero => simp [parts]
  | succ L ih =>
    obtain ⟨hm, ho, hi⟩ := ih (a / 7)
    have hd : a % 7 < 7 := Nat.mod_lt _ (by decide)
    rw [parts]
    split <;> simp only [pow_succ]
    all_goals exact ⟨by omega, by omega, by omega⟩

/-- A fixed number of digits, so that zero digits at the end are retained. -/
def sevenDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, a => a % 7 :: sevenDigits L (a / 7)

/-- These are exactly the digits in Mathlib's finite-function numbering. -/
theorem sevenDigits_eq_ofFn (L a : ℕ) :
    sevenDigits L a = List.ofFn (fun i : Fin L => a / 7 ^ i.val % 7) := by
  induction L generalizing a with
  | zero => simp [sevenDigits]
  | succ L ih =>
    rw [sevenDigits, ih, List.ofFn_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]

/-- The native indices are precisely the binary mask and the two compressed digit lists. -/
theorem parts_lists (L a : ℕ) :
    (parts L a).mask = Nat.ofDigits 2 ((sevenDigits L a).map fun d => if d < 3 then 0 else 1) ∧
      (parts L a).outer = Nat.ofDigits 3 ((sevenDigits L a).filter fun d => d < 3) ∧
      (parts L a).inner = Nat.ofDigits 4
        (((sevenDigits L a).filter fun d => ¬d < 3).map fun d => d - 3) := by
  induction L generalizing a with
  | zero => simp [parts, sevenDigits]
  | succ L ih =>
    obtain ⟨hm, ho, hi⟩ := ih (a / 7)
    by_cases hd : a % 7 < 3
    · simp [parts, sevenDigits, hd, Nat.ofDigits, hm, ho, hi]
    · have hg : 3 ≤ a % 7 := by omega
      simp [parts, sevenDigits, hd, hg, Nat.ofDigits, hm, ho, hi]

/-! ### Numeric band-array specification and agreement with `bandArrayL`/`bandArrayR` -/

/-- Numeric specification of one guarded band-array read. `matrix r k` denotes an original
matrix cell (or the transposed indexing of the right matrix). -/
def bandValue (L m N β : ℕ) (rightSide : Bool) (matrix : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  let p := parts L a
  let q := MaskTable.lookup L m p.mask
  if q = 0 then 0 else
    let b := if rightSide then (q - 1) % K0 L m else (q - 1) / K0 L m
    let r := (β * K0 L m + b) * N0 L m + p.outer
    if r < N then matrix r p.inner else 0

private theorem parts_mask_of_filter {L : ℕ} (a : Fin (7 ^ L)) (Q : Finset (Fin L))
    (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3) :
    (parts L a.val).mask = (MaskTable.maskCode Q).val := by
  rw [(parts_lists L a.val).1, sevenDigits_eq_ofFn]
  change _ = (finFunctionFinEquiv (fun ℓ => if ℓ ∈ Q then (1 : Fin 2) else 0)).val
  rw [← ofDigits_finFunctionFinEquiv, List.map_ofFn]
  refine congrArg (Nat.ofDigits 2) (congrArg List.ofFn (funext fun ℓ => ?_))
  change (if (finFunctionFinEquiv.symm a ℓ).val < 3 then 0 else 1) =
    (if ℓ ∈ Q then (1 : Fin 2) else 0).val
  by_cases h : (finFunctionFinEquiv.symm a ℓ).val < 3
  · rw [ite_eq_left h, ite_eq_right fun hm => (hQ ℓ).mp hm h]
    rfl
  · rw [ite_eq_right h, ite_eq_left ((hQ ℓ).mpr h)]
    rfl

private theorem filter_digits_of_fin {L n : ℕ} (u : Fin L → Fin 7) (Q : Finset (Fin L))
    (p : ℕ → Bool) (hQ : ∀ ℓ, ℓ ∈ Q ↔ p (u ℓ).val = true) (hn : Q.card = n) (f : Fin L → ℕ)
    (g : ℕ → ℕ) (hf : ∀ ℓ ∈ Q, g (u ℓ).val = f ℓ) :
    ((List.ofFn fun ℓ => (u ℓ).val).filter p).map g =
      List.ofFn (fun k => f (Q.orderEmbOfFin hn k)) := by
  rw [Finset.ofFn_orderEmbOfFin, Finset.sort_eq_filter_finRange, List.ofFn_eq_map,
    List.filter_map, List.map_map]
  have hp : (fun ℓ : Fin L => p (u ℓ).val) = (fun ℓ => decide (ℓ ∈ Q)) :=
    funext fun ℓ => by simp [hQ]
  simp only [Function.comp_def, hp]
  exact List.map_congr_left fun ℓ hℓ => hf ℓ (by simpa using hℓ)

private theorem parts_outer_of_filter {L m : ℕ} (a : Fin (7 ^ L)) (Q : Finset (Fin L))
    (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3) (hcard : Q.card = m)
    (outF : Fin (L - m) → Fin 3)
    (hout : ∀ k, (outF k).val =
      (finFunctionFinEquiv.symm a
        (Qᶜ.orderEmbOfFin (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ hcard) k)).val) :
    (parts L a.val).outer = (finFunctionFinEquiv outF).val := by
  have h1 := filter_digits_of_fin (finFunctionFinEquiv.symm a) Qᶜ (fun d => decide (d < 3))
    (fun ℓ => by simp [hQ ℓ]) (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ hcard)
    (fun ℓ => (finFunctionFinEquiv.symm a ℓ).val) id fun _ _ => rfl
  rw [(parts_lists L a.val).2.1, sevenDigits_eq_ofFn]
  have hlist : (List.ofFn fun i : Fin L => a.val / 7 ^ i.val % 7).filter
      (fun d => decide (d < 3)) = List.ofFn fun k => (outF k).val := by
    have hid := List.map_id ((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter
      fun d => decide (d < 3))
    change (List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter _ = _
    rw [← hid, h1]
    exact congrArg List.ofFn (funext fun k => (hout k).symm)
  rw [hlist, ofDigits_finFunctionFinEquiv]

private theorem parts_inner_of_filter {L m : ℕ} (a : Fin (7 ^ L)) (Q : Finset (Fin L))
    (hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3) (hcard : Q.card = m)
    (inF : Fin m → Fin 2 × Fin 2)
    (hin : ∀ k, (finProdFinEquiv (inF k)).val =
      (finFunctionFinEquiv.symm a (Q.orderEmbOfFin hcard k)).val - 3) :
    (parts L a.val).inner = (finFunctionFinEquiv fun k => finProdFinEquiv (inF k)).val := by
  have h2 := filter_digits_of_fin (finFunctionFinEquiv.symm a) Q (fun d => decide (¬d < 3))
    (fun ℓ => by simp [hQ ℓ]) hcard
    (fun ℓ => (finFunctionFinEquiv.symm a ℓ).val - 3) (· - 3) fun _ _ => rfl
  rw [(parts_lists L a.val).2.2, sevenDigits_eq_ofFn]
  have hlist : ((List.ofFn fun i : Fin L => a.val / 7 ^ i.val % 7).filter
      (fun d => decide (¬d < 3))).map (· - 3) =
      List.ofFn fun k => (finProdFinEquiv (inF k)).val := by
    change ((List.ofFn fun ℓ => (finFunctionFinEquiv.symm a ℓ).val).filter _).map _ = _
    rw [h2]
    exact congrArg List.ofFn (funext fun k => (hin k).symm)
  rw [hlist, ofDigits_finFunctionFinEquiv]

private theorem bandValue_eq_array {L m N : ℕ} {α : Type} (hm : m ≤ L) (rightSide : Bool)
    (mat : ℕ → ℕ → ℤ) (Mval : Fin N → Fin (D m) → ℤ)
    (hM : ∀ (i : Fin N) (k : Fin (D m)), mat i.val k.val = Mval i k) (β : ℕ) (a : Fin (7 ^ L))
    (ofFin : Fin 7 → α) (isInner : α → Prop)
    (outerIdx : α → Fin 3) (innerIdx : α → Fin 2 × Fin 2)
    (hisIn : ∀ d : Fin 7, isInner (ofFin d) ↔ ¬d.val < 3)
    (houtD : ∀ d : Fin 7, d.val < 3 → (outerIdx (ofFin d)).val = d.val)
    (hinD : ∀ d : Fin 7, ¬d.val < 3 → (finProdFinEquiv (innerIdx (ofFin d))).val = d.val - 3)
    (Q : Finset (Fin L)) (hQ' : ∀ ℓ, ℓ ∈ Q ↔ isInner (ofFin (finFunctionFinEquiv.symm a ℓ)))
    (outF : (hcard : Q.card = m) → Fin (L - m) → Fin 3)
    (inF : (hcard : Q.card = m) → Fin m → Fin 2 × Fin 2)
    (houtF : ∀ hcard k, outF hcard k = outerIdx (ofFin (finFunctionFinEquiv.symm a
      (Qᶜ.orderEmbOfFin (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ hcard) k))))
    (hinF : ∀ hcard k, inF hcard k = innerIdx (ofFin (finFunctionFinEquiv.symm a
      (Q.orderEmbOfFin hcard k))))
    (rhs : ℤ)
    (hzero : (∀ gh, (MaskTable.layout hm).table gh ≠ Q) → rhs = 0)
    (hnz : ∀ (gh : Fin (K0 L m) × Fin (K0 L m)) (hcard : Q.card = m),
      (MaskTable.layout hm).table gh = Q →
      rhs = if h : (β * K0 L m + (if rightSide then gh.2.val else gh.1.val)) * N0 L m +
          (finFunctionFinEquiv (outF hcard)).val < N
        then Mval ⟨_, h⟩ ((MaskTable.layout hm).innerIdx.symm (inF hcard))
        else 0) :
    bandValue L m N β rightSide mat a.val = rhs := by
  have hQ : ∀ ℓ, ℓ ∈ Q ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3 :=
    fun ℓ => (hQ' ℓ).trans (hisIn _)
  have hmask := parts_mask_of_filter a Q hQ
  by_cases hz : MaskTable.lookup L m (parts L a.val).mask = 0
  · rw [bandValue, ite_eq_left hz]
    refine (hzero fun gh heq => ?_).symm
    have h1 := congrArg (fun S => (MaskTable.maskCode S).val) heq
    change (MaskTable.maskCode (MaskTable.maskSet (MaskTable.selectedMask gh))).val = _ at h1
    rw [MaskTable.maskCode_maskSet, ← hmask] at h1
    have h2 := MaskTable.lookup_selectedMask gh
    rw [h1] at h2
    omega
  · obtain ⟨gh, hsel⟩ := MaskTable.exists_selectedMask_of_lookup hz
    have htab : (MaskTable.layout hm).table gh = Q := by
      change MaskTable.maskSet (MaskTable.selectedMask gh) = _
      rw [show MaskTable.selectedMask gh = MaskTable.maskCode Q from Fin.ext (hsel.trans hmask),
        MaskTable.maskSet_maskCode]
    have hcard : Q.card = m := htab ▸ (MaskTable.layout hm).table_card gh
    have hout := parts_outer_of_filter a Q hQ hcard (outF hcard) fun k => by
      rw [houtF]
      exact houtD _ (by simpa [hQ] using Finset.orderEmbOfFin_mem Qᶜ _ k)
    have hin : (parts L a.val).inner = ((MaskTable.layout hm).innerIdx.symm (inF hcard)).val :=
      parts_inner_of_filter a Q hQ hcard (inF hcard) fun k => by
        rw [hinF]
        exact hinD _ ((hQ _).mp (Finset.orderEmbOfFin_mem Q hcard k))
    have hg := hsel ▸ (MaskTable.lookup_blockPair gh).1
    have hh := hsel ▸ (MaskTable.lookup_blockPair gh).2
    rw [bandValue, ite_eq_right hz, hnz gh hcard htab]
    cases rightSide <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hg, hh, hout, hin] <;>
      split_ifs with hlt <;>
      first | exact hM ⟨_, hlt⟩ _ | rfl

/-- The numeric left-band specification is the unchanged mathematical `bandArrayL` for
the computed deterministic layout, including all unselected strings and padding. -/
theorem bandValue_left {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hX : ∀ i k, matrix i.val k.val = X i k) (β : ℕ) (a : Fin (7 ^ L)) :
    bandValue L m N β false matrix a.val =
      bandArrayL (MaskTable.layout hm) X β
        (fun ℓ => DigitCodes.leftAt (finFunctionFinEquiv.symm a ℓ)) := by
  set u : LeftStr L := fun ℓ => DigitCodes.leftAt (finFunctionFinEquiv.symm a ℓ)
  refine bandValue_eq_array hm false matrix X hX β a DigitCodes.leftAt LeftVar.IsInner
    LeftVar.outerIndex LeftVar.innerIndex (by decide) (by decide) (by decide) (innerSetL u)
    (fun _ => by simp [innerSetL, u]) (outerPartL u) (innerPartL u) (fun _ _ => rfl)
    (fun _ _ => rfl) _
    (fun hne => by
      simp [bandArrayL, arrayL, bandFamilyL_eq_zero (MaskTable.layout hm) X β hne])
    (fun gh hcard htab => by
      rw [bandArrayL, arrayL, dite_eq_left hcard,
        (htab ▸ bandFamilyL_table (MaskTable.layout hm) X β gh.1 gh.2 :
          bandFamilyL (MaskTable.layout hm) X β (innerSetL u) = _)]
      simp only [Bool.false_eq_true, ↓reduceIte, rowBlock, padRows, MaskTable.layout]
      rfl)

/-- The numeric right-band specification is the unchanged mathematical `bandArrayR`.
Its natural row parameter refers to a column of the original right matrix. -/
theorem bandValue_right {L m N : ℕ} (hm : m ≤ L)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hY : ∀ i k, matrix i.val k.val = Y k i) (β : ℕ) (a : Fin (7 ^ L)) :
    bandValue L m N β true matrix a.val =
      bandArrayR (MaskTable.layout hm) Y β
        (fun ℓ => DigitCodes.rightAt (finFunctionFinEquiv.symm a ℓ)) := by
  set v : RightStr L := fun ℓ => DigitCodes.rightAt (finFunctionFinEquiv.symm a ℓ)
  refine bandValue_eq_array hm true matrix (fun j k => Y k j) hY β a DigitCodes.rightAt
    RightVar.IsInner RightVar.outerIndex RightVar.innerIndex (by decide) (by decide) (by decide)
    (innerSetR v) (fun _ => by simp [innerSetR, v]) (outerPartR v) (innerPartR v)
    (fun _ _ => rfl) (fun _ _ => rfl) _
    (fun hne => by
      simp [bandArrayR, arrayR, bandFamilyR_eq_zero (MaskTable.layout hm) Y β hne])
    (fun gh hcard htab => by
      rw [bandArrayR, arrayR, dite_eq_left hcard,
        (htab ▸ bandFamilyR_table (MaskTable.layout hm) Y β gh.1 gh.2 :
          bandFamilyR (MaskTable.layout hm) Y β (innerSetR v) = _)]
      simp only [↓reduceIte, colBlock, padCols, MaskTable.layout]
      rfl)

/-- A selected mask ensures that its compressed offsets fit the actual matrix
dimensions, rather than merely the coarser depth-based bounds. -/
theorem selected_parts_bounds {L m : ℕ} (a : Fin (7 ^ L))
    (hz : MaskTable.lookup L m (parts L a.val).mask ≠ 0) :
    (parts L a.val).outer < N0 L m ∧ (parts L a.val).inner < D m := by
  obtain ⟨gh, hs⟩ := MaskTable.exists_selectedMask_of_lookup hz
  let u : LeftStr L := fun ℓ => DigitCodes.leftAt (finFunctionFinEquiv.symm a ℓ)
  have hQ : ∀ ℓ, ℓ ∈ innerSetL u ↔ ¬(finFunctionFinEquiv.symm a ℓ).val < 3 := by
    intro ℓ
    have h : ∀ d : Fin 7, (DigitCodes.leftAt d).IsInner ↔ ¬d.val < 3 := by decide
    simpa [innerSetL, u] using h (finFunctionFinEquiv.symm a ℓ)
  have hset : MaskTable.maskSet (MaskTable.selectedMask gh) = innerSetL u := by
    rw [Fin.ext (hs.trans (parts_mask_of_filter a (innerSetL u) hQ)), MaskTable.maskSet_maskCode]
  have hcard : (innerSetL u).card = m := hset ▸ MaskTable.card_selectedMask gh
  have houtD : ∀ d : Fin 7, d.val < 3 → (DigitCodes.leftAt d).outerIndex.val = d.val := by decide
  have hinD : ∀ d : Fin 7, ¬d.val < 3 →
      (finProdFinEquiv (DigitCodes.leftAt d).innerIndex).val = d.val - 3 := by decide
  have hout := parts_outer_of_filter a (innerSetL u) hQ hcard (outerPartL u hcard) fun k =>
    houtD _ (by simpa [hQ] using Finset.orderEmbOfFin_mem (innerSetL u)ᶜ _ k)
  have hin := parts_inner_of_filter a (innerSetL u) hQ hcard (innerPartL u hcard) fun k =>
    hinD _ ((hQ _).mp (Finset.orderEmbOfFin_mem (innerSetL u) hcard k))
  exact ⟨hout ▸ (finFunctionFinEquiv (outerPartL u hcard)).isLt,
    hin ▸ (finFunctionFinEquiv fun k => finProdFinEquiv (innerPartL u hcard k)).isLt⟩

end Cslib.Algorithms.MatrixMultiplication.Schonhage.BandDigits
