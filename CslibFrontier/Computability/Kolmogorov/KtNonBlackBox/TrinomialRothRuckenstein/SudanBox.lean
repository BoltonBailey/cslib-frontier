/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.FlatMapRange

/-!
# Inner Hadamard filtering and Sudan box setup over `Cslib.TrinomialField`

Word-level (`encNat` / `encBits` / `encUnary`) Hadamard inner product, inner agreement filtering,
and Sudan rectangular-box matrix setup matching `Cslib.Code.RothRuckenstein.rsHadamardInnerPoints`
over `Cslib.TrinomialField t`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.hadamardDotWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.hadamardAgreeWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardInnerPointsWord`: word-level Hadamard inner product
  and agreement filtering.
* `Cslib.Kolmogorov.KtNonBlackBox.sudanBoxRowsWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.bivOfBoxVecWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanBoxBivWord`: Sudan linear-system setup and box interpolant
  reconstruction on `encNat` words.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.hadamardDotWord_eq`,
  `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_hadamardDotWord`: correctness and
  polynomial-time computability of `hadamardDotWord`.
* `Cslib.Kolmogorov.KtNonBlackBox.hadamardAgreeWord_eq`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardInnerPointsWord_eq_flatMap`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardInnerPointsWord_lt`,
  `Cslib.Kolmogorov.KtNonBlackBox.length_rsHadamardInnerPointsWord_le`,
  `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardInnerPointsWord_equiv`: exact correspondence and
  bounds for word-level inner Hadamard filtering.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein Cslib.BitString Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem foldl_xor_bits_eq (k m : ℕ) (hm : m < 2 ^ k) :
    m.bits.foldl xor false = ∑ i : Fin k, m.testBit i.val := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    rcases eq_or_ne m 0 with rfl | hne
    · have hsum0 : (∑ i : Fin (k + 1), (0 : ℕ).testBit i.val) = (0 : Bool) := by
        refine Finset.sum_eq_zero fun _ _ => ?_
        rw [Nat.zero_testBit]
        rfl
      rw [hsum0]
      rfl
    · have hhalf : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hm
      have hbits : m.bits = m.bodd :: (m / 2).bits := by
        conv_lhs => rw [← Nat.bit_bodd_div2 m]
        refine Nat.bits_append_bit (m / 2) m.bodd fun h0 => ?_
        have hm1 := Nat.bit_bodd_div2 m
        rw [Nat.div2_val, h0] at hm1
        cases hb : m.bodd
        · simp only [hb, Nat.bit_val, Bool.toNat_false, mul_zero, add_zero] at hm1
          exact absurd hm1.symm hne
        · rfl
      rw [hbits, List.foldl_cons, Bool.false_xor, ← Bool.xor_false m.bodd,
        List.foldl_hom (xor m.bodd) (Bool.xor_assoc m.bodd), ih (m / 2) hhalf, Fin.sum_univ_succ]
      simp_rw [Fin.val_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ,
        Nat.mod_two_of_bodd]
      cases m.bodd <;> rfl

/-- Boolean inner product `y ⬝ᵥ β` in `GF(2)` over binary `encNat` words. -/
def hadamardDotWord (y β : ℕ) : Bool :=
  (y &&& β).bits.foldl xor false

theorem hadamardDotWord_eq {w y β : ℕ} (hy : y < 2 ^ w) (hβ : β < 2 ^ w) :
    hadamardDotWord y β =
      BitString.hadamardCode ((BitString.equivFin w).symm ⟨y, hy⟩)
        ((BitString.equivFin w).symm ⟨β, hβ⟩) := by
  dsimp only [hadamardDotWord]
  rw [foldl_xor_bits_eq w (y &&& β) (Nat.and_le_left.trans_lt hy), BitString.hadamardCode_apply,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply, Nat.testBit_and]
  rfl

theorem computableInPolyTime_hadamardDotWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardDotWord p.1 p.2)
      (encProd encNat encNat) encBool := by
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
      (encProd encNat encNat) encBits :=
    (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp binary_and
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encBool)
    (list := fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
    (step := fun acc bit => xor acc bit) hbits (const false) (of_finite _)
    (B := fun _ => 1) (.const 1) (fun _ _ _ => by simp [encBool_apply])
  exact hfold.of_enc_eq fun _ => rfl

/-- Agreement count of `table[α + β * Qsize]` with `hadamardDotWord y β` over `β < Qsize`. -/
def hadamardAgreeWord (Qsize α : ℕ) (table : List Bool) (y : ℕ) : ℕ :=
  (List.range Qsize).countP fun β =>
    table.getD (α + β * Qsize) false == hadamardDotWord y β

theorem hadamardAgreeWord_eq (t : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩))
    (α : TrinomialField t) (y : TrinomialField t) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    hadamardAgreeWord (2 ^ w) (TrinomialField.equivFin t α).val table
        (TrinomialField.equivFin t y).val =
      hadamardAgreeCount (g α) (TrinomialField.equivBits t y) := by
  intro w g
  have hα := (TrinomialField.equivFin t α).isLt
  have hy := (TrinomialField.equivFin t y).isLt
  have hiff (β : ℕ) (hβ : β < 2 ^ w) :
      (table.getD ((TrinomialField.equivFin t α).val + β * 2 ^ w) false =
        hadamardDotWord (TrinomialField.equivFin t y).val β) ↔
      g α ((BitString.equivFin w).symm ⟨β, hβ⟩) =
        BitString.hadamardCode (TrinomialField.equivBits t y)
          ((BitString.equivFin w).symm ⟨β, hβ⟩) := by
    rw [htable _ _ hα hβ, hadamardDotWord_eq hy hβ]
    simp only [g, w, TrinomialField.equivFin, Equiv.trans_apply, Fin.eta, Equiv.symm_apply_apply]
    rfl
  rw [hadamardAgreeWord, hadamardAgreeCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.pairwise_lt_range.nodup.filter _)]
  symm
  refine Finset.card_bij (fun b _ => (BitString.equivFin w b).val)
    (fun b hb => ?_)
    (fun _ _ _ _ h => (BitString.equivFin w).injective (Fin.ext h))
    (fun β hβ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [List.mem_toFinset]
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨(BitString.equivFin w b).isLt, (hiff _ (BitString.equivFin w b).isLt).mpr ?_⟩
    simpa only [Fin.eta, Equiv.symm_apply_apply] using hb
  · rw [List.mem_toFinset] at hβ
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hβ
    refine ⟨(BitString.equivFin w).symm ⟨β, hβ.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hiff β hβ.1).mp hβ.2

/-- Word-level Sudan candidate inner points `(α, y)` matching `rsHadamardInnerPoints`. -/
def rsHadamardInnerPointsWord (Qsize M : ℕ) (table : List Bool) : List (ℕ × ℕ) :=
  (List.range (Qsize * Qsize)).foldl (fun acc idx =>
    let α := idx / Qsize
    let y := idx % Qsize
    if (M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y then
      acc ++ [(α, y)]
    else acc) []

theorem rsHadamardInnerPointsWord_eq_flatMap (Qsize M : ℕ) (table : List Bool) :
    rsHadamardInnerPointsWord Qsize M table =
      (List.range Qsize).flatMap fun α =>
        ((List.range Qsize).filter fun y =>
          decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y)).map fun y =>
            (α, y) := by
  simpa [rsHadamardInnerPointsWord, decide_eq_true_eq] using
    Cslib.ForMathlib.List.foldl_range_mul_eq Qsize Qsize
      (fun α y => decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y))
      (fun α y => (α, y)) []

theorem rsHadamardInnerPointsWord_lt {Qsize M : ℕ} {table : List Bool}
    {p : ℕ × ℕ} (hp : p ∈ rsHadamardInnerPointsWord Qsize M table) :
    p.1 < Qsize ∧ p.2 < Qsize := by
  rw [rsHadamardInnerPointsWord_eq_flatMap] at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hp
  rcases hp with ⟨α, hα, y, ⟨hy, _⟩, rfl⟩
  exact ⟨hα, hy⟩

theorem length_rsHadamardInnerPointsWord_le (Qsize M : ℕ) (table : List Bool) :
    (rsHadamardInnerPointsWord Qsize M table).length ≤ Qsize * Qsize := by
  have heq : rsHadamardInnerPointsWord Qsize M table =
      ((List.range (Qsize * Qsize)).filter fun idx =>
        decide ((M + 1) * Qsize ≤
          2 * M * hadamardAgreeWord Qsize (idx / Qsize) table (idx % Qsize))).map fun idx =>
        (idx / Qsize, idx % Qsize) := by
    simpa [rsHadamardInnerPointsWord, decide_eq_true_eq] using
      Cslib.ForMathlib.List.foldl_snoc_ite (List.range (Qsize * Qsize))
        (fun idx => decide ((M + 1) * Qsize ≤
          2 * M * hadamardAgreeWord Qsize (idx / Qsize) table (idx % Qsize)))
        (fun idx => (idx / Qsize, idx % Qsize)) []
  rw [heq, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem rsHadamardInnerPointsWord_equiv (t M : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩)) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    rsHadamardInnerPointsWord (2 ^ w) M table =
      (rsHadamardInnerPoints (TrinomialField.equivBits t) (enumTrinomialField t) M g).map fun p =>
        ((TrinomialField.equivFin t p.1).val, (TrinomialField.equivFin t p.2).val) := by
  intro w g
  rw [rsHadamardInnerPointsWord_eq_flatMap]
  dsimp only [rsHadamardInnerPoints, enumTrinomialField, w]
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun α hαmem => ?_
  have hα : α < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hαmem
  rw [List.filter_map, List.map_map, List.map_map]
  have hfilt :
      (List.range (2 ^ (2 * 3 ^ t))).filter
          (fun y => decide ((M + 1) * 2 ^ (2 * 3 ^ t) ≤
            2 * M * hadamardAgreeWord (2 ^ (2 * 3 ^ t)) α table y)) =
        (List.range (2 ^ (2 * 3 ^ t))).filter
          ((fun y => decide ((M + 1) * 2 ^ (2 * 3 ^ t) ≤
            2 * M * hadamardAgreeCount
              (g (if h : α < 2 ^ (2 * 3 ^ t) then (TrinomialField.equivFin t).symm ⟨α, h⟩ else 0))
              (TrinomialField.equivBits t y))) ∘
            fun y => if h : y < 2 ^ (2 * 3 ^ t) then (TrinomialField.equivFin t).symm ⟨y, h⟩
              else 0) := by
    refine List.filter_congr fun y hymem => ?_
    have hy : y < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hymem
    have hagree := hadamardAgreeWord_eq t f table htable
      ((TrinomialField.equivFin t).symm ⟨α, hα⟩)
      ((TrinomialField.equivFin t).symm ⟨y, hy⟩)
    simp only [Equiv.apply_symm_apply] at hagree
    simp only [Function.comp_def, hα, hy, ↓reduceDIte, hagree]
    rfl
  rw [hfilt]
  refine List.map_congr_left fun y hymem => ?_
  have hy : y < 2 ^ (2 * 3 ^ t) := List.mem_range.mp (List.mem_filter.mp hymem).1
  simp only [Function.comp_def, hα, hy, ↓reduceDIte, Equiv.apply_symm_apply]

/-- Rows of the Sudan box interpolation matrix on word-encoded `(α, y)` candidate points. -/
def sudanBoxRowsWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  let cols := A_X * B_Y
  (rsHadamardInnerPointsWord Qsize M table).map fun p =>
    (List.range cols).map fun col =>
      trinomialMul r_tr (gfPowWord r_tr p.1 (col % A_X)) (gfPowWord r_tr p.2 (col / A_X))

/-- Reconstruct bivariate coefficient rows (`B_Y` rows of `A_X` words) from flattened vector. -/
def bivOfBoxVecWord (A_X B_Y : ℕ) (vec : List ℕ) : List (List ℕ) :=
  (List.range B_Y).map fun b =>
    (List.range A_X).map fun a => vec.getD (b * A_X + a) 0

/-- Bivariate Sudan box interpolant computed via `kernelVecWord`. -/
def sudanBoxBivWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  bivOfBoxVecWord A_X B_Y
    (kernelVecWord r_tr (A_X * B_Y) (sudanBoxRowsWord r_tr Qsize M table))

end Cslib.Kolmogorov.KtNonBlackBox
