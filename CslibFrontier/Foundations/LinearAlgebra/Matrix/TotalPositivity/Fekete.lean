/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.JacobiMinors
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fekete contiguous-minor and Gasca–Peña initial-minor criteria

Characterization of strict total positivity over arbitrary linearly ordered fields by contiguous
minors (Fekete, 1912) and by the exact `m * n` family of initial-contiguous minors (Gasca–Peña,
1992), together with `3 × 3` rational counterexamples demonstrating that neither reduction holds
for weak total nonnegativity.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.IsContiguousFinset`: order-convex finsets in `Fin m`.
* `Cslib.LinearAlgebra.TotalPositivity.IsInitialFinset`: downward-closed finsets in `Fin m`.
* `Cslib.LinearAlgebra.TotalPositivity.blockFinset`: contiguous block `{a, a + 1, …, a + k - 1}`
  in `Fin m`.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.card_initialContiguousPairs`: there are exactly `m * n`
  nonempty equal-size initial-contiguous index pairs for an `m × n` matrix.
* `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_contiguous`: Fekete's
  contiguous-minor criterion for strict total positivity over every linearly ordered field.
* `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_initialContiguous`: Gasca–Peña's
  `m * n` initial-contiguous-minor criterion for strict total positivity.
* `Cslib.LinearAlgebra.TotalPositivity.exists_contiguous_nonneg_not_isTotallyNonnegative`:
  `3 × 3` counterexamples over `ℚ` showing failure for weak total nonnegativity.

## Implementation notes

* Contiguous finsets are represented canonically via `blockFinset a k` so both Fekete's
  dispersion induction and Gasca–Peña's corner-shift induction work directly with shifted block
  submatrices (`orderedMinor_blockFinset`).
* `blockMinor_pos_of_initialContiguous` applies rectangular
  `Cslib.ForMathlib.Matrix.dodgson_condensation` from `JacobiMinors.lean`, and
  `fekete_three_term_det` borders a `(k + 2) × (k + 1)` matrix with a standard basis column and
  applies `desnanot_jacobi_det`.
* Row-gap elimination (`orderedMinor_pos_of_contiguous_col`) inducts first on minor order and
  then on the dispersion `max' + 1 - min' - card`, after which column gaps are eliminated by
  applying the same lemma to the transposed row-restricted submatrix.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* M. Fekete, *Rend. Circ. Mat. Palermo* (1912), contiguous-minor criterion for strict total
  positivity (exact locators not verified offline).
* M. Gasca & J. M. Peña, *Linear Algebra Appl.* (1992), initial-minor criterion for total
  positivity (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix

/-! ### 1. Contiguous and initial index finsets -/

section ContiguousBlocks

/-- A finset `I : Finset (Fin m)` is **contiguous** (order-convex) if `i, j ∈ I` and `i ≤ k ≤ j`
imply `k ∈ I`. -/
@[expose] def IsContiguousFinset {m : ℕ} (I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin m, i ≤ k → k ≤ j → k ∈ I

/-- A finset `I : Finset (Fin m)` is **initial** if it is downward-closed in `Fin m`. -/
@[expose] def IsInitialFinset {m : ℕ} (I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ i' : Fin m, i' ≤ i → i' ∈ I

instance instDecidableIsContiguousFinset {m : ℕ} (I : Finset (Fin m)) :
    Decidable (IsContiguousFinset I) :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin m, i ≤ k → k ≤ j → k ∈ I))

instance instDecidableIsInitialFinset {m : ℕ} (I : Finset (Fin m)) :
    Decidable (IsInitialFinset I) :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ i' : Fin m, i' ≤ i → i' ∈ I))

/-- Contiguous block `{i : Fin m | a ≤ i.val ∧ i.val < a + k}` of length `k` starting at `a`. -/
@[expose] def blockFinset {m : ℕ} (a k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < a + k

/-- Membership characterization for `blockFinset`. -/
theorem mem_blockFinset {m : ℕ} (a k : ℕ) (i : Fin m) :
    i ∈ blockFinset a k ↔ a ≤ i.val ∧ i.val < a + k := by
  simp [blockFinset]

/-- Cardinality of an in-bounds `blockFinset`. -/
theorem card_blockFinset {m : ℕ} (a k : ℕ) (h : a + k ≤ m) :
    (blockFinset a k : Finset (Fin m)).card = k := by
  have hbij : (blockFinset a k : Finset (Fin m)).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - a, by
        have hm := (mem_blockFinset a k i).mp hi
        omega⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (mem_blockFinset a k i₁).mp hi₁
      have h2 := (mem_blockFinset a k i₂).mp hi₂
      have hv := congrArg Fin.val heq
      ext
      dsimp only at hv
      omega
    · intro r _
      refine ⟨⟨a + r.val, by omega⟩, (mem_blockFinset a k _).mpr ?_, ?_⟩
      · exact ⟨Nat.le_add_right a r.val, Nat.add_lt_add_left r.isLt a⟩
      · ext
        simp
  simpa [Fintype.card_fin] using hbij

/-- An in-bounds `blockFinset a k` of positive length `1 ≤ k` is nonempty. -/
theorem blockFinset_nonempty {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k) :
    (blockFinset a k : Finset (Fin m)).Nonempty :=
  Finset.card_pos.mp (by rw [card_blockFinset a k h]; omega)

/-- Every `blockFinset` is contiguous. -/
private theorem isContiguousFinset_blockFinset {m : ℕ} (a k : ℕ) :
    IsContiguousFinset (blockFinset a k : Finset (Fin m)) := by
  intro i hi j hj x hix hxj
  have hi' := (mem_blockFinset a k i).mp hi
  have hj' := (mem_blockFinset a k j).mp hj
  exact (mem_blockFinset a k x).mpr ⟨le_trans hi'.left hix, lt_of_le_of_lt hxj hj'.right⟩

/-- A nonempty in-bounds `blockFinset a k` is initial iff `a = 0`. -/
theorem isInitialFinset_blockFinset_iff {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k) :
    IsInitialFinset (blockFinset a k : Finset (Fin m)) ↔ a = 0 := by
  constructor
  · intro hinit
    have ha_mem : (⟨a, by omega⟩ : Fin m) ∈ blockFinset a k :=
      (mem_blockFinset a k _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right hk⟩
    have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ blockFinset a k :=
      hinit ⟨a, by omega⟩ ha_mem ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le a))
    have h0' := (mem_blockFinset a k _).mp h0_mem
    dsimp only at h0'
    omega
  · intro ha i hi i' hi'
    subst ha
    have hi'' := (mem_blockFinset 0 k i).mp hi
    exact (mem_blockFinset 0 k i').mpr ⟨Nat.zero_le _, lt_of_le_of_lt hi' hi''.right⟩

/-- Every nonempty contiguous finset equals `blockFinset (I.min' hI).val I.card`. -/
theorem exists_blockFinset_of_isContiguous {m : ℕ} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hIc : IsContiguousFinset I) :
    (I.min' hI).val + I.card ≤ m ∧ I = blockFinset (I.min' hI).val I.card := by
  set lo := I.min' hI
  set hi := I.max' hI
  have hle : lo ≤ hi := Finset.min'_le I hi (Finset.max'_mem I hI)
  have hIeq : I = blockFinset lo.val (hi.val + 1 - lo.val) := by
    ext x
    rw [mem_blockFinset]
    constructor
    · intro hx
      have h1 : lo ≤ x := Finset.min'_le I x hx
      have h2 : x ≤ hi := Finset.le_max' I x hx
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact hIc lo (Finset.min'_mem I hI) hi (Finset.max'_mem I hI) x h1 (by omega)
  have hcard : I.card = hi.val + 1 - lo.val := by
    rw [hIeq, card_blockFinset _ _ (by omega)]
  have hbound : lo.val + I.card ≤ m := by
    have := hi.isLt
    omega
  refine ⟨hbound, ?_⟩
  rw [hcard]
  exact hIeq

private theorem blockFinset_max' {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k)
    (hne : (blockFinset a k : Finset (Fin m)).Nonempty) :
    (blockFinset a k : Finset (Fin m)).max' hne = ⟨a + k - 1, by omega⟩ := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    have hx' := (mem_blockFinset a k x).mp hx
    refine Fin.le_def.mpr ?_
    change x.val ≤ a + k - 1
    omega
  · refine Finset.le_max' _ _ ((mem_blockFinset a k _).mpr ?_)
    change a ≤ a + k - 1 ∧ a + k - 1 < a + k
    omega

/-- An ordered minor on contiguous blocks equals the determinant of the shifted submatrix. -/
theorem orderedMinor_blockFinset {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (a b k : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ n) :
    orderedMinor A (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) =
      (A.submatrix (fun r : Fin k => ⟨a + r.val, by omega⟩)
        (fun c : Fin k => ⟨b + c.val, by omega⟩)).det := by
  refine orderedMinor_eq_det_of_strictMono A (blockFinset a k) (blockFinset b k) _
    (card_blockFinset a k ha) ?_ ?_ ?_ ?_
  · intro r
    exact (mem_blockFinset a k _).mpr ⟨Nat.le_add_right a r.val, Nat.add_lt_add_left r.isLt a⟩
  · intro r₁ r₂ hlt
    exact Fin.mk_lt_mk.mpr (by omega)
  · intro c
    exact (mem_blockFinset b k _).mpr ⟨Nat.le_add_right b c.val, Nat.add_lt_add_left c.isLt b⟩
  · intro c₁ c₂ hlt
    exact Fin.mk_lt_mk.mpr (by omega)

private theorem exists_blockFinset_pair_of_isContiguous {m n : ℕ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hIJ : I.card = J.card)
    (hIne : I.Nonempty) (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J) :
    ∃ (a b : ℕ) (_ha : a + I.card ≤ m) (_hb : b + I.card ≤ n),
      1 ≤ I.card ∧ I = blockFinset a I.card ∧ J = blockFinset b I.card ∧
      (IsInitialFinset I → a = 0) ∧ (IsInitialFinset J → b = 0) := by
  have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
  rcases exists_blockFinset_of_isContiguous hIne hIc with ⟨ha, hIeq⟩
  rcases exists_blockFinset_of_isContiguous hJne hJc with ⟨hb, hJeq⟩
  have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
  have hb' : (J.min' hJne).val + I.card ≤ n := by omega
  have hJeq' : J = blockFinset (J.min' hJne).val I.card := hIJ ▸ hJeq
  exact ⟨(I.min' hIne).val, (J.min' hJne).val, ha, hb', hk1, hIeq, hJeq',
    fun hi => (isInitialFinset_blockFinset_iff _ _ ha hk1).mp (hIeq ▸ hi),
    fun hj => (isInitialFinset_blockFinset_iff _ _ hb' hk1).mp (hJeq' ▸ hj)⟩

/-- Express any nonempty contiguous ordered minor in canonical `blockFinset` coordinates. -/
theorem exists_orderedMinor_blockFinset_of_isContiguous {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hIne : I.Nonempty)
    (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J) :
    ∃ (a b : ℕ) (ha : a + I.card ≤ m) (hb : b + I.card ≤ n),
      1 ≤ I.card ∧ (IsInitialFinset I → a = 0) ∧ (IsInitialFinset J → b = 0) ∧
      orderedMinor M I J hIJ = orderedMinor M (blockFinset a I.card) (blockFinset b I.card)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
  rcases exists_blockFinset_pair_of_isContiguous hIJ hIne hIc hJc with
    ⟨a, b, ha, hb, hk, hIeq, hJeq, hiI, hiJ⟩
  exact ⟨a, b, ha, hb, hk, hiI, hiJ, orderedMinor_congr M hIeq hJeq hIJ _⟩

/-- Exact count of nonempty equal-size initial-contiguous minor pairs of an `m × n` matrix. -/
theorem card_initialContiguousPairs (m n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter fun p =>
      p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
      IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
      (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card = m * n := by
  -- Biject initial-contiguous pairs with their bottom-right corner `(I.max', J.max')`.
  have hbij :
      ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter fun p =>
        p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
        IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
        (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card =
      (Finset.univ : Finset (Fin m × Fin n)).card := by
    refine Finset.card_bij
      (fun p hp =>
        match (Finset.mem_filter.mp hp).right with
        | ⟨hcard, hneI, _, _, _⟩ =>
          (p.fst.max' hneI, p.snd.max' (Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hneI))))
      ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases (Finset.mem_filter.mp hp₁).right with ⟨hcard₁, hneI₁, hIc₁, hJc₁, hinitP₁⟩
      rcases (Finset.mem_filter.mp hp₂).right with ⟨hcard₂, hneI₂, hIc₂, hJc₂, hinitP₂⟩
      have hneJ₁ : p₁.snd.Nonempty := Finset.card_pos.mp (hcard₁ ▸ Finset.card_pos.mpr hneI₁)
      have hneJ₂ : p₂.snd.Nonempty := Finset.card_pos.mp (hcard₂ ▸ Finset.card_pos.mpr hneI₂)
      rcases exists_blockFinset_pair_of_isContiguous hcard₁ hneI₁ hIc₁ hJc₁ with
        ⟨a₁, b₁, ha₁, hb₁, hk₁, hI₁, hJ₁, hiI₁, hiJ₁⟩
      rcases exists_blockFinset_pair_of_isContiguous hcard₂ hneI₂ hIc₂ hJc₂ with
        ⟨a₂, b₂, ha₂, hb₂, hk₂, hI₂, hJ₂, hiI₂, hiJ₂⟩
      have hinit₁ : a₁ = 0 ∨ b₁ = 0 := hinitP₁.imp hiI₁ hiJ₁
      have hinit₂ : a₂ = 0 ∨ b₂ = 0 := hinitP₂.imp hiI₂ hiJ₂
      have hmax_of : ∀ {r a k : ℕ} {S : Finset (Fin r)} (hne : S.Nonempty)
          (ha : a + k ≤ r) (hk : 1 ≤ k) (hS : S = blockFinset a k),
          (S.max' hne).val = a + k - 1 := by
        intro r a k S hne ha hk hS
        have hm := blockFinset_max' a k ha hk (hS ▸ hne)
        have hm' : S.max' hne = ⟨a + k - 1, by omega⟩ := by simpa [← hS] using hm
        exact congrArg Fin.val hm'
      have hmaxI₁ := hmax_of hneI₁ ha₁ hk₁ hI₁
      have hmaxJ₁ := hmax_of hneJ₁ hb₁ hk₁ hJ₁
      have hmaxI₂ := hmax_of hneI₂ ha₂ hk₂ hI₂
      have hmaxJ₂ := hmax_of hneJ₂ hb₂ hk₂ hJ₂
      have hfst : (p₁.fst.max' hneI₁).val = (p₂.fst.max' hneI₂).val :=
        congrArg (fun q : Fin m × Fin n => q.fst.val) heq
      have hsnd : (p₁.snd.max' hneJ₁).val = (p₂.snd.max' hneJ₂).val :=
        congrArg (fun q : Fin m × Fin n => q.snd.val) heq
      have hcardEq : p₁.fst.card = p₂.fst.card := by omega
      have haEq : a₁ = a₂ := by omega
      have hbEq : b₁ = b₂ := by omega
      exact Prod.ext (by rw [hI₁, hI₂, haEq, hcardEq]) (by rw [hJ₁, hJ₂, hbEq, hcardEq])
    · intro q _
      set r := min q.fst.val q.snd.val
      have ha : (q.fst.val - r) + (r + 1) ≤ m := by
        have := q.fst.isLt
        omega
      have hb : (q.snd.val - r) + (r + 1) ≤ n := by
        have := q.snd.isLt
        omega
      let I : Finset (Fin m) := blockFinset (q.fst.val - r) (r + 1)
      let J : Finset (Fin n) := blockFinset (q.snd.val - r) (r + 1)
      have hneI : I.Nonempty := blockFinset_nonempty _ _ ha (by omega)
      have hneJ : J.Nonempty := blockFinset_nonempty _ _ hb (by omega)
      have hmem : (I, J) ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter
          fun p => p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
            IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
            (IsInitialFinset p.fst ∨ IsInitialFinset p.snd) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, hneI,
          isContiguousFinset_blockFinset _ _, isContiguousFinset_blockFinset _ _, ?_⟩
        · rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]
        · rcases le_total q.fst.val q.snd.val with hle | hle
          · left
            rw [isInitialFinset_blockFinset_iff _ _ ha (by omega)]
            omega
          · right
            rw [isInitialFinset_blockFinset_iff _ _ hb (by omega)]
            omega
      refine ⟨(I, J), hmem, ?_⟩
      ext
      · have hm : (I.max' hneI).val = (q.fst.val - r) + (r + 1) - 1 :=
          congrArg Fin.val (blockFinset_max' (q.fst.val - r) (r + 1) ha (by omega) hneI)
        change (I.max' hneI).val = q.fst.val
        omega
      · have hm : (J.max' hneJ).val = (q.snd.val - r) + (r + 1) - 1 :=
          congrArg Fin.val (blockFinset_max' (q.snd.val - r) (r + 1) hb (by omega) hneJ)
        change (J.max' hneJ).val = q.snd.val
        omega
  simpa [Fintype.card_prod, Fintype.card_fin] using hbij

end ContiguousBlocks

/-! ### 2. Fekete three-term identity and Gasca–Peña / Fekete positivity criteria -/

section FeketeCriteria

/-- Fekete's three-term Plücker/Sylvester identity for a `(k + 2) × (k + 1)` matrix, obtained by
bordering with the standard basis column `e_t` and applying `desnanot_jacobi_det`. -/
private theorem fekete_three_term_det {R : Type*} [CommRing R] {k : ℕ}
    (C : Matrix (Fin (k + 2)) (Fin (k + 1)) R) (t' : Fin k) :
    (C.submatrix t'.castSucc.succ.succAbove id).det *
        (C.submatrix (Fin.succ ∘ Fin.castSucc) Fin.succ).det =
      (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
        (C.submatrix Fin.castSucc id).det +
      (C.submatrix Fin.succ id).det *
        (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det := by
  let t : Fin (k + 2) := t'.castSucc.succ
  let dropBoth : Fin k → Fin (k + 2) := Fin.succ ∘ Fin.castSucc
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    Matrix.of fun i j => Fin.lastCases (if i = t then 1 else 0) (fun j' => C i j') j
  have hdj := desnanot_jacobi_det M
  have hM_last (i : Fin (k + 2)) : M i (Fin.last (k + 1)) = if i = t then 1 else 0 := by simp [M]
  have hM_cast (i : Fin (k + 2)) (j : Fin (k + 1)) : M i j.castSucc = C i j := by simp [M]
  -- Expand any matrix whose last column is the standard basis vector `e_r`.
  have hdet_last : ∀ {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r : Fin (m + 1)),
      (∀ i, N i (Fin.last m) = if i = r then 1 else 0) →
      N.det = (-1 : R) ^ (r.val + m) * (N.submatrix r.succAbove Fin.castSucc).det := by
    intro m N r hcol
    rw [Matrix.det_succ_column N (Fin.last m), Finset.sum_eq_single r]
    · simp only [Fin.val_last, hcol r, ↓reduceIte, mul_one]
      congr 2
      ext i j
      simp [Matrix.submatrix_apply, Fin.succAbove_last]
    · intro i _ hir
      simp [hcol i, hir]
    · simp
  have hM_det : M.det = (-1 : R) ^ (t.val + (k + 1)) * (C.submatrix t.succAbove id).det := by
    rw [hdet_last M t hM_last]
    congr 2
    ext i j
    simp [hM_cast]
  have hcol_succ (j : Fin k) : Fin.succ j.castSucc = (Fin.succ j).castSucc := Fin.ext (by fin_index)
  have hM_both : M.submatrix dropBoth dropBoth = C.submatrix dropBoth Fin.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, dropBoth, Function.comp_apply, hcol_succ, hM_cast]
  have hM_LL : M.submatrix Fin.castSucc Fin.castSucc = C.submatrix Fin.castSucc id := by
    ext i j
    simp [hM_cast]
  have hM_FL : M.submatrix Fin.succ Fin.castSucc = C.submatrix Fin.succ id := by
    ext i j
    simp [hM_cast]
  have hM_FF : (M.submatrix Fin.succ Fin.succ).det =
      (-1 : R) ^ (t'.val + k) *
        (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det := by
    rw [hdet_last (M.submatrix Fin.succ Fin.succ) t'.castSucc (fun i => by
      simp only [Matrix.submatrix_apply, Fin.succ_last, hM_last, t]
      by_cases hi : i = t'.castSucc <;> simp [hi])]
    simp only [Fin.val_castSucc]
    congr 2
    ext i j
    simp only [Matrix.submatrix_apply, hcol_succ, hM_cast, Function.comp_apply]
  have hM_LF : (M.submatrix Fin.castSucc Fin.succ).det =
      (-1 : R) ^ (t.val + k) *
        (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det := by
    have hcast : t'.succ.castSucc = t := Fin.ext (by simp [t])
    rw [hdet_last (M.submatrix Fin.castSucc Fin.succ) t'.succ (fun i => by
      simp only [Matrix.submatrix_apply, Fin.succ_last, hM_last]
      by_cases hi : i = t'.succ
      · simp [hi, hcast]
      · have hne : i.castSucc ≠ t := fun h => hi (Fin.castSucc_injective _ (h.trans hcast.symm))
        simp [hi, hne])]
    have hval : t'.succ.val = t.val := by simp [t]
    rw [hval]
    congr 2
    ext i j
    simp only [Matrix.submatrix_apply, hcol_succ, hM_cast, Function.comp_apply]
  -- Cancel the common sign factor `s = (-1) ^ (t'.val + k)`.
  set s : R := (-1 : R) ^ (t'.val + k)
  have hs1 : (-1 : R) ^ (t.val + (k + 1)) = s := by
    have hexp : t.val + (k + 1) = (t'.val + k) + 2 := by
      dsimp [t]
      fin_index
    rw [hexp, pow_add]
    simp [s]
  have hs2 : (-1 : R) ^ (t.val + k) = -s := by
    have hexp : t.val + k = (t'.val + k) + 1 := by
      dsimp [t]
      fin_index
    rw [hexp, pow_succ]
    ring
  have hs_sq : s * s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [hM_det, hM_both, hM_FF, hM_LL, hM_FL, hM_LF, hs1, hs2] at hdj
  have hmul := congrArg (fun x => s * x) hdj
  calc
    (C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det
        = (s * s) * ((C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det) := by
          rw [hs_sq, one_mul]
    _ = s * (s * (C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det) := by ring
    _ = s * (s * (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
            (C.submatrix Fin.castSucc id).det -
          (C.submatrix Fin.succ id).det *
            (-s * (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det)) := hmul
    _ = (s * s) * ((C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
            (C.submatrix Fin.castSucc id).det +
          (C.submatrix Fin.succ id).det *
            (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det) := by ring
    _ = _ := by rw [hs_sq, one_mul]

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem blockMinor_pos_of_initialContiguous {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hinit : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      (IsInitialFinset I ∨ IsInitialFinset J) → 0 < orderedMinor A I J hIJ) :
    ∀ s a b k (ha : a + k ≤ m) (hb : b + k ≤ n), a + b = s → 1 ≤ k →
      0 < orderedMinor A (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro a b k
    induction k with
    | zero =>
      intro _ _ _ hk
      omega
    | succ k' ihk =>
      intro ha hb hs _
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · refine hinit (blockFinset 0 (k' + 1)) (blockFinset b (k' + 1)) _
          (blockFinset_nonempty 0 (k' + 1) ha (by omega))
          (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _) ?_
        left
        exact (isInitialFinset_blockFinset_iff 0 (k' + 1) ha (by omega)).mpr rfl
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · refine hinit (blockFinset a (k' + 1)) (blockFinset 0 (k' + 1)) _
            (blockFinset_nonempty a (k' + 1) ha (by omega))
            (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _) ?_
          right
          exact (isInitialFinset_blockFinset_iff 0 (k' + 1) hb (by omega)).mpr rfl
        · -- Shift both block starts back by `1` and apply rectangular Dodgson condensation.
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hapos)
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hbpos)
          have ha_big : a' + (k' + 2) ≤ m := by omega
          have hb_big : b' + (k' + 2) ≤ n := by omega
          have hdj := Cslib.ForMathlib.Matrix.dodgson_condensation ha_big hb_big A
          rw [← orderedMinor_blockFinset A a' b' (k' + 2) ha_big hb_big,
            ← orderedMinor_blockFinset A a' b' (k' + 1) (by omega) (by omega),
            ← orderedMinor_blockFinset A (a' + 1) (b' + 1) (k' + 1) ha hb,
            ← orderedMinor_blockFinset A a' (b' + 1) (k' + 1) (by omega) hb,
            ← orderedMinor_blockFinset A (a' + 1) b' (k' + 1) ha (by omega)] at hdj
          have hinner_pos :
              0 < (A.submatrix (fun r : Fin k' => (⟨a' + 1 + r.val, by omega⟩ : Fin m))
                (fun c : Fin k' => (⟨b' + 1 + c.val, by omega⟩ : Fin n))).det := by
            cases k' with
            | zero =>
              rw [Matrix.det_isEmpty]
              exact zero_lt_one
            | succ k'' =>
              rw [← orderedMinor_blockFinset A (a' + 1) (b' + 1) (k'' + 1) (by omega) (by omega)]
              exact ihk (by omega) (by omega) hs (by omega)
          have hM_pos := ihs (a' + b') (by omega) a' b' (k' + 2) ha_big hb_big rfl (by omega)
          have hLL_pos := ihs (a' + b') (by omega) a' b' (k' + 1) (by omega) (by omega) rfl
            (by omega)
          have hFL_pos := ihs ((a' + 1) + b') (by omega) (a' + 1) b' (k' + 1) ha (by omega) rfl
            (by omega)
          have hLF_pos := ihs (a' + (b' + 1)) (by omega) a' (b' + 1) (k' + 1) (by omega) hb rfl
            (by omega)
          have hprod : 0 < orderedMinor A (blockFinset (a' + 1) (k' + 1))
                (blockFinset (b' + 1) (k' + 1))
                (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) *
              orderedMinor A (blockFinset a' (k' + 1)) (blockFinset b' (k' + 1))
                (by rw [card_blockFinset _ _ (by omega : a' + (k' + 1) ≤ m),
                  card_blockFinset _ _ (by omega : b' + (k' + 1) ≤ n)]) := by
            rw [mul_comm, eq_add_of_sub_eq hdj.symm]
            exact add_pos (mul_pos hM_pos hinner_pos) (mul_pos hLF_pos hFL_pos)
          exact pos_of_mul_pos_left hprod (le_of_lt hLL_pos)

/-- Every nonempty non-contiguous finset in `Fin m` omits an element strictly between its
minimum and maximum. -/
private theorem exists_gap_of_not_isContiguousFinset {m : ℕ} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hIc : ¬ IsContiguousFinset I) :
    ∃ x : Fin m, I.min' hI < x ∧ x < I.max' hI ∧ x ∉ I := by
  unfold IsContiguousFinset at hIc
  push Not at hIc
  rcases hIc with ⟨i, hi, j, hj, x, hix, hxj, hxnot⟩
  have hmin : I.min' hI ≤ i := Finset.min'_le I i hi
  have hmax : j ≤ I.max' hI := Finset.le_max' I j hj
  have hne1 : I.min' hI ≠ x := fun h => hxnot (h ▸ Finset.min'_mem I hI)
  have hne2 : x ≠ I.max' hI := fun h => hxnot (h ▸ Finset.max'_mem I hI)
  exact ⟨x, lt_of_le_of_ne (le_trans hmin hix) hne1,
    lt_of_le_of_ne (le_trans hxj hmax) hne2, hxnot⟩

/-- Erasing the minimum element of a contiguous finset preserves contiguity. -/
private theorem isContiguousFinset_erase_min' {n : ℕ} {J : Finset (Fin n)}
    (hJne : J.Nonempty) (hJc : IsContiguousFinset J) :
    IsContiguousFinset (J.erase (J.min' hJne)) := by
  intro a ha b hb y hay hyb
  have ha' := Finset.mem_erase.mp ha
  have hb' := Finset.mem_erase.mp hb
  refine Finset.mem_erase.mpr ⟨?_, hJc a ha'.right b hb'.right y hay hyb⟩
  have hlt : J.min' hJne < a := lt_of_le_of_ne (Finset.min'_le J a ha'.right) ha'.left.symm
  exact ne_of_gt (lt_of_lt_of_le hlt hay)

/-- Inserting an interior gap and dropping either endpoint strictly lowers dispersion. -/
private theorem dispersion_erase_endpoint_lt {m : ℕ} {I : Finset (Fin m)} {x : Fin m}
    (hI : I.Nonempty) (hminx : I.min' hI < x) (hxmax : x < I.max' hI) (hxnot : x ∉ I)
    (hmax_ne : ((insert x I).erase (I.max' hI)).Nonempty)
    (hmin_ne : ((insert x I).erase (I.min' hI)).Nonempty) :
    (((insert x I).erase (I.max' hI)).max' hmax_ne).val + 1 -
        (((insert x I).erase (I.max' hI)).min' hmax_ne).val -
        ((insert x I).erase (I.max' hI)).card <
      (I.max' hI).val + 1 - (I.min' hI).val - I.card ∧
    (((insert x I).erase (I.min' hI)).max' hmin_ne).val + 1 -
        (((insert x I).erase (I.min' hI)).min' hmin_ne).val -
        ((insert x I).erase (I.min' hI)).card <
      (I.max' hI).val + 1 - (I.min' hI).val - I.card := by
  set I' := insert x I
  have hbounds : ∀ y ∈ I', I.min' hI ≤ y ∧ y ≤ I.max' hI := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact ⟨le_of_lt hminx, le_of_lt hxmax⟩
    · exact ⟨Finset.min'_le I y hyI, Finset.le_max' I y hyI⟩
  have hstrict : I.card < (I.max' hI).val + 1 - (I.min' hI).val := by
    have hsub : I ⊂ blockFinset (I.min' hI).val ((I.max' hI).val + 1 - (I.min' hI).val) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, (mem_blockFinset _ _ x).mpr ⟨le_of_lt hminx, by omega⟩, hxnot⟩
      · intro y hy
        rw [mem_blockFinset]
        have h1 := Finset.min'_le I y hy
        have h2 := Finset.le_max' I y hy
        exact ⟨h1, by omega⟩
    have hclt := Finset.card_lt_card hsub
    rwa [card_blockFinset _ _ (by omega)] at hclt
  have hmax_mem : I.max' hI ∈ I := Finset.max'_mem I hI
  have hmin_mem : I.min' hI ∈ I := Finset.min'_mem I hI
  have hcard_nolast : ((insert x I).erase (I.max' hI)).card = I.card := by finset_card
  have hcard_nofirst : ((insert x I).erase (I.min' hI)).card = I.card := by finset_card
  constructor
  · have h1 := Finset.mem_erase.mp (Finset.max'_mem _ hmax_ne)
    have hmax_lt : (((insert x I).erase (I.max' hI)).max' hmax_ne).val < (I.max' hI).val :=
      Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h1.right).right h1.left)
    have hmin_ge : (I.min' hI).val ≤ (((insert x I).erase (I.max' hI)).min' hmax_ne).val :=
      (hbounds _ (Finset.mem_erase.mp (Finset.min'_mem _ hmax_ne)).right).left
    omega
  · have h1 := Finset.mem_erase.mp (Finset.min'_mem _ hmin_ne)
    have hmin_gt : (I.min' hI).val < (((insert x I).erase (I.min' hI)).min' hmin_ne).val :=
      Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h1.right).left h1.left.symm)
    have hmax_le : (((insert x I).erase (I.min' hI)).max' hmin_ne).val ≤ (I.max' hI).val :=
      (hbounds _ (Finset.mem_erase.mp (Finset.max'_mem _ hmin_ne)).right).right
    omega

private theorem orderedMinor_pos_of_contiguous_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hcontig : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      0 < orderedMinor A I J hIJ) :
    ∀ c (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = c → I.Nonempty → IsContiguousFinset J → 0 < orderedMinor A I J hIJ := by
  intro c
  induction c with
  | zero =>
    intro I _ _ hc hne _
    have := Finset.card_pos.mpr hne
    omega
  | succ c' ihc =>
    cases c' with
    | zero =>
      intro I J hIJ hc hne hJc
      refine hcontig I J hIJ hne ?_ hJc
      intro i hi j hj x hix hxj
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.mem_singleton] at hi hj ⊢
      subst hi
      subst hj
      exact le_antisymm hxj hix
    | succ k =>
      -- Inner strong induction on row dispersion `d = max' + 1 - min' - card`.
      have hdisp :
          ∀ d (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
            I.card = k + 2 → (hI : I.Nonempty) →
            (I.max' hI).val + 1 - (I.min' hI).val - I.card = d →
            IsContiguousFinset J → 0 < orderedMinor A I J hIJ := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro I J hIJ hcard hI hd hJc
          by_cases hIc : IsContiguousFinset I
          · exact hcontig I J hIJ hI hIc hJc
          · rcases exists_gap_of_not_isContiguousFinset hI hIc with ⟨x, hminx, hxmax, hxnot⟩
            let I' := insert x I
            have hI'card : I'.card = k + 3 := by
              rw [Finset.card_insert_of_notMem hxnot, hcard]
            have hI'ne : I'.Nonempty := Finset.insert_nonempty x I
            have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
            have hJcard : J.card = k + 2 := by omega
            let eI' : Fin (k + 3) ↪o Fin m := I'.orderEmbOfFin hI'card
            let eJ : Fin (k + 2) ↪o Fin n := J.orderEmbOfFin hJcard
            -- Locate the inserted gap `x` strictly in the interior of `I'`.
            obtain ⟨t, ht⟩ : ∃ t : Fin (k + 3), eI' t = x :=
              (Set.ext_iff.mp (Finset.range_orderEmbOfFin I' hI'card) x).mpr
                (Finset.mem_insert_self x I)
            have hbounds : ∀ y ∈ I', I.min' hI ≤ y ∧ y ≤ I.max' hI := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hyI
              · exact ⟨le_of_lt hminx, le_of_lt hxmax⟩
              · exact ⟨Finset.min'_le I y hyI, Finset.le_max' I y hyI⟩
            have hminI' : eI' 0 = I.min' hI := by
              have h0 : eI' 0 = I'.min' hI'ne := Finset.orderEmbOfFin_zero hI'card (by omega)
              rw [h0]
              exact le_antisymm
                (Finset.min'_le I' _ (Finset.mem_insert_of_mem (Finset.min'_mem I hI)))
                (Finset.le_min' I' hI'ne _ fun y hy => (hbounds y hy).left)
            have hmaxI' : eI' (Fin.last (k + 2)) = I.max' hI := by
              have hlast : eI' (Fin.last (k + 2)) = I'.max' hI'ne :=
                Finset.orderEmbOfFin_last hI'card (by omega)
              rw [hlast]
              exact le_antisymm
                (Finset.max'_le I' hI'ne _ fun y hy => (hbounds y hy).right)
                (Finset.le_max' I' _ (Finset.mem_insert_of_mem (Finset.max'_mem I hI)))
            have ht0 : 0 < t.val :=
              Fin.lt_def.mp (eI'.lt_iff_lt.mp (hminI'.symm ▸ ht.symm ▸ hminx))
            have htlast : t.val < k + 2 :=
              Fin.lt_def.mp (eI'.lt_iff_lt.mp (ht.symm ▸ hmaxI'.symm ▸ hxmax))
            let t' : Fin (k + 1) := ⟨t.val - 1, by omega⟩
            have ht_eq : t'.castSucc.succ = t := by
              ext
              dsimp [t']
              fin_index
            have ht_eq' : t'.succ.castSucc = t := by
              ext
              dsimp [t']
              fin_index
            -- Apply Fekete's three-term identity to `C = A.submatrix eI' eJ`.
            let C : Matrix (Fin (k + 3)) (Fin (k + 2)) K := A.submatrix eI' eJ
            have h3 := fekete_three_term_det C t'
            rw [ht_eq] at h3
            let J_R := J.erase (eJ 0)
            have hJR_card : J_R.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJcard 0), hJcard]
              rfl
            have hJR_contig : IsContiguousFinset J_R := by
              have he0 : eJ 0 = J.min' hJne := Finset.orderEmbOfFin_zero hJcard (by omega)
              simpa only [J_R, he0] using isContiguousFinset_erase_min' hJne hJc
            have hJR_mem : ∀ j : Fin (k + 1), eJ j.succ ∈ J_R := fun j =>
              Finset.mem_erase.mpr
                ⟨ne_of_gt (eJ.strictMono (Fin.succ_pos j)),
                  Finset.orderEmbOfFin_mem J hJcard j.succ⟩
            have hJR_mono : StrictMono (fun j : Fin (k + 1) => eJ j.succ) :=
              fun _ _ hlt => eJ.strictMono (Fin.succ_lt_succ_iff.mpr hlt)
            -- Identify each of the six determinants in `h3` as an ordered minor of `A`.
            have hdet_erase1 : ∀ {S : Finset (Fin m)} {u : Fin (k + 3)}
                {f : Fin (k + 2) → Fin (k + 3)} (hS : S = I'.erase (eI' u))
                (hSJ : S.card = J.card), StrictMono f → (∀ a, f a ≠ u) →
                (C.submatrix f id).det = orderedMinor A S J hSJ := fun hS hSJ hf hne => by
              symm
              exact orderedMinor_eq_det_of_strictMono A _ J hSJ (hSJ.trans hJcard)
                (fun a => hS ▸ Finset.mem_erase.mpr
                  ⟨eI'.injective.ne (hne a), Finset.orderEmbOfFin_mem I' hI'card _⟩)
                (eI'.strictMono.comp hf)
                (fun b => Finset.orderEmbOfFin_mem J hJcard b) eJ.strictMono
            have hdet_erase2 : ∀ {S : Finset (Fin m)} {u v : Fin (k + 3)}
                {f : Fin (k + 1) → Fin (k + 3)} (hS : S = (I'.erase (eI' u)).erase (eI' v))
                (hSJ : S.card = J_R.card), StrictMono f → (∀ a, f a ≠ u) → (∀ a, f a ≠ v) →
                (C.submatrix f Fin.succ).det = orderedMinor A S J_R hSJ :=
              fun hS hSJ hf hneu hnev => by
                symm
                exact orderedMinor_eq_det_of_strictMono A _ J_R hSJ (hSJ.trans hJR_card)
                  (fun a => hS ▸ Finset.mem_erase.mpr ⟨eI'.injective.ne (hnev a),
                    Finset.mem_erase.mpr
                      ⟨eI'.injective.ne (hneu a), Finset.orderEmbOfFin_mem I' hI'card _⟩⟩)
                  (eI'.strictMono.comp hf) hJR_mem hJR_mono
            have hI_eq : I = I'.erase (eI' t) := by
              rw [ht]
              exact (Finset.erase_insert hxnot).symm
            let I_both := (I'.erase (eI' 0)).erase (eI' (Fin.last (k + 2)))
            let I_no0 := I.erase (I.min' hI)
            let I_nolast := I'.erase (I.max' hI)
            let I_nofirst := I'.erase (I.min' hI)
            let I_nomax := I.erase (I.max' hI)
            have hIboth_card : I_both.card = k + 1 := by
              have h0_ne_last : eI' 0 ≠ eI' (Fin.last (k + 2)) :=
                eI'.injective.ne (Fin.ne_of_val_ne (by simp))
              have h0_mem : eI' 0 ∈ I' := Finset.orderEmbOfFin_mem I' hI'card 0
              have hlast_mem : eI' (Fin.last (k + 2)) ∈ I' :=
                Finset.orderEmbOfFin_mem I' hI'card (Fin.last (k + 2))
              dsimp only [I_both]
              finset_card
            have hIno0_card : I_no0.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.min'_mem I hI), hcard]
              rfl
            have hInolast_card : I_nolast.card = k + 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.max'_mem I hI)),
                hI'card]
              rfl
            have hInofirst_card : I_nofirst.card = k + 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.min'_mem I hI)),
                hI'card]
              rfl
            have hInomax_card : I_nomax.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.max'_mem I hI), hcard]
              rfl
            have hIboth_ne : I_both.Nonempty := Finset.card_pos.mp (by omega)
            have hIno0_ne : I_no0.Nonempty := Finset.card_pos.mp (by omega)
            have hInolast_ne : I_nolast.Nonempty := Finset.card_pos.mp (by omega)
            have hInofirst_ne : I_nofirst.Nonempty := Finset.card_pos.mp (by omega)
            have hInomax_ne : I_nomax.Nonempty := Finset.card_pos.mp (by omega)
            have hD1 : (C.submatrix t.succAbove id).det = orderedMinor A I J hIJ :=
              hdet_erase1 hI_eq hIJ (Fin.strictMono_succAbove t) (Fin.succAbove_ne t)
            have hD2 : (C.submatrix (Fin.succ ∘ Fin.castSucc) Fin.succ).det =
                orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) :=
              hdet_erase2 rfl _ (Fin.strictMono_succ.comp (Fin.strictMono_castSucc (n := k + 1)))
                (fun _ => Fin.succ_ne_zero _)
                (fun a => Fin.ne_of_val_ne (by
                  simp only [Function.comp_apply, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
                  omega))
            have hD3 : (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det =
                orderedMinor A I_no0 J_R (by rw [hIno0_card, hJR_card]) :=
              hdet_erase2 (by rw [← hI_eq, hminI']) _
                (Fin.strictMono_succ.comp (Fin.strictMono_succAbove t'.castSucc))
                (fun a h => Fin.succAbove_ne t'.castSucc a
                  (Fin.succ_injective _ (h.trans ht_eq.symm)))
                (fun _ => Fin.succ_ne_zero _)
            have hD4 : (C.submatrix Fin.castSucc id).det =
                orderedMinor A I_nolast J (by rw [hInolast_card, hJcard]) :=
              hdet_erase1 (by rw [hmaxI']) _ (Fin.strictMono_castSucc (n := k + 2))
                Fin.castSucc_ne_last
            have hD5 : (C.submatrix Fin.succ id).det =
                orderedMinor A I_nofirst J (by rw [hInofirst_card, hJcard]) :=
              hdet_erase1 (by rw [hminI']) _ Fin.strictMono_succ Fin.succ_ne_zero
            have hD6 : (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det =
                orderedMinor A I_nomax J_R (by rw [hInomax_card, hJR_card]) :=
              hdet_erase2 (by rw [← hI_eq, hmaxI']) _
                ((Fin.strictMono_castSucc (n := k + 2)).comp (Fin.strictMono_succAbove t'.succ))
                (fun a h => Fin.succAbove_ne t'.succ a
                  (Fin.castSucc_injective _ (h.trans ht_eq'.symm)))
                (fun _ => Fin.castSucc_ne_last _)
            -- Discharge positivity of the five auxiliary minors by outer and inner IH.
            have hpos2 : 0 < orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) :=
              ihc I_both J_R _ hIboth_card hIboth_ne hJR_contig
            have hpos3 : 0 < orderedMinor A I_no0 J_R (by rw [hIno0_card, hJR_card]) :=
              ihc I_no0 J_R _ hIno0_card hIno0_ne hJR_contig
            have hpos6 : 0 < orderedMinor A I_nomax J_R (by rw [hInomax_card, hJR_card]) :=
              ihc I_nomax J_R _ hInomax_card hInomax_ne hJR_contig
            rcases dispersion_erase_endpoint_lt hI hminx hxmax hxnot hInolast_ne hInofirst_ne with
              ⟨hdisp4, hdisp5⟩
            rw [hd] at hdisp4 hdisp5
            have hpos4 : 0 < orderedMinor A I_nolast J (by rw [hInolast_card, hJcard]) :=
              ihd _ hdisp4 I_nolast J _ hInolast_card hInolast_ne rfl hJc
            have hpos5 : 0 < orderedMinor A I_nofirst J (by rw [hInofirst_card, hJcard]) :=
              ihd _ hdisp5 I_nofirst J _ hInofirst_card hInofirst_ne rfl hJc
            rw [hD1, hD2, hD3, hD4, hD5, hD6] at h3
            have hprod : 0 < orderedMinor A I J hIJ *
                orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) := by
              rw [h3]
              exact add_pos (mul_pos hpos3 hpos4) (mul_pos hpos5 hpos6)
            exact pos_of_mul_pos_left hprod (le_of_lt hpos2)
      intro I J hIJ hcard hne hJc
      exact hdisp _ I J hIJ hcard hne rfl hJc

/-- **Fekete's contiguous-minor criterion:** a matrix over a linearly ordered field is totally
positive iff all nonempty contiguous square minors are strictly positive. -/
theorem isTotallyPositive_iff_contiguous {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 < orderedMinor A I J hIJ := by
  constructor
  · intro hA I J hIJ hne _ _
    exact hA I J hIJ hne
  · intro hcontig
    have hpass1 : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset J → 0 < orderedMinor A I J hIJ :=
      fun I J hIJ hne hJc =>
        orderedMinor_pos_of_contiguous_col A hcontig I.card I J hIJ rfl hne hJc
    intro I J hIJ hIne
    have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
    -- Apply row-gap elimination to the transpose restricted to rows `I`.
    let A_I : Matrix (Fin n) (Fin I.card) K := (A.submatrix (I.orderEmbOfFin rfl) id).transpose
    have hAI_contig : ∀ (J' : Finset (Fin n)) (S : Finset (Fin I.card)) (hJS : J'.card = S.card),
        J'.Nonempty → IsContiguousFinset J' → IsContiguousFinset S →
        0 < orderedMinor A_I J' S hJS := by
      intro J' S hJS hJ'ne hJ'c _
      let I' := S.map (I.orderEmbOfFin rfl).toEmbedding
      have hI'card : I'.card = S.card := Finset.card_map _
      have hI'J' : I'.card = J'.card := hI'card.trans hJS.symm
      have hI'ne : I'.Nonempty := Finset.card_pos.mp (by
        have := Finset.card_pos.mpr hJ'ne
        omega)
      have hEq : orderedMinor A_I J' S hJS = orderedMinor A I' J' hI'J' := by
        rw [orderedMinor_transpose]
        symm
        refine orderedMinor_eq_det_of_strictMono A I' J' hI'J' hI'card ?_ ?_
          (fun b => Finset.orderEmbOfFin_mem J' hJS _) (J'.orderEmbOfFin hJS).strictMono
        · intro a
          exact Finset.mem_map.mpr
            ⟨S.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem S rfl a, rfl⟩
        · exact fun _ _ hlt =>
            (I.orderEmbOfFin rfl).strictMono ((S.orderEmbOfFin rfl).strictMono hlt)
      rw [hEq]
      exact hpass1 I' J' hI'J' hI'ne hJ'c
    have hAI_pos := orderedMinor_pos_of_contiguous_col A_I hAI_contig J.card J Finset.univ
      (by simp [hIJ]) rfl hJne (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    have hEqFinal : orderedMinor A_I J Finset.univ (by simp [hIJ]) = orderedMinor A I J hIJ := by
      rw [orderedMinor_transpose,
        orderedMinor_eq_det_of_strictMono (A.submatrix (I.orderEmbOfFin rfl) id) Finset.univ J
          (by simp [hIJ]) (Fintype.card_fin I.card)
          (fun _ => Finset.mem_univ _) strictMono_id
          (fun b => Finset.orderEmbOfFin_mem J hIJ.symm b) (J.orderEmbOfFin hIJ.symm).strictMono]
      rfl
    rwa [hEqFinal] at hAI_pos

/-- **Gasca–Peña initial-minor criterion:** a matrix over a linearly ordered field is totally
positive iff all `m * n` nonempty initial-contiguous minors are strictly positive. -/
theorem isTotallyPositive_iff_initialContiguous {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        (IsInitialFinset I ∨ IsInitialFinset J) →
        0 < orderedMinor A I J hIJ := by
  constructor
  · intro hA I J hIJ hne _ _ _
    exact hA I J hIJ hne
  · intro hinit
    rw [isTotallyPositive_iff_contiguous]
    intro I J hIJ hIne hIc hJc
    rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
      ⟨a, b, ha, hb, hk, _, _, hEq⟩
    rw [hEq]
    exact blockMinor_pos_of_initialContiguous A hinit (a + b) a b I.card ha hb rfl hk

end OrderedField

end FeketeCriteria

/-! ### 3. Sharpness counterexamples for weak total nonnegativity -/

section WeakFailureWitness

/-- Sharpness for weak total nonnegativity: over `ℚ`, there exist `3 × 3` matrices where
nonnegativity of all initial-contiguous minors fails to imply nonnegativity of all contiguous
minors, and where nonnegativity of all contiguous minors fails to imply total nonnegativity. -/
theorem exists_contiguous_nonneg_not_isTotallyNonnegative :
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        (IsInitialFinset I ∨ IsInitialFinset J) → 0 ≤ orderedMinor A I J hIJ) ∧
      ∃ I J hIJ, IsContiguousFinset I ∧ IsContiguousFinset J ∧ orderedMinor A I J hIJ < 0) ∧
    (∃ B : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 ≤ orderedMinor B I J hIJ) ∧
      ¬ IsTotallyNonnegative B) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = 2 ∧ j = 2 then 0 else 1
  let B : Matrix (Fin 3) (Fin 3) ℚ := fun i j =>
    if i = 0 then (j.val : ℚ) else if i = 1 then 0 else 1
  have h3check : ∀ (M : Matrix (Fin 3) (Fin 3) ℚ) (P : ℕ → ℕ → Prop),
      (∀ a b : Fin 3, 0 ≤ M a b) →
      (∀ a b : Fin 2, P a.val b.val →
        0 ≤ M a.castSucc b.castSucc * M a.succ b.succ -
            M a.castSucc b.succ * M a.succ b.castSucc) →
      0 ≤ M.det →
      ∀ (a b k : ℕ) (ha : a + k ≤ 3) (hb : b + k ≤ 3), 1 ≤ k → P a b →
        0 ≤ orderedMinor M (blockFinset a k) (blockFinset b k)
          (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
    intro M P h1 h2 h3 a b k ha hb hk hP
    rw [orderedMinor_blockFinset M a b k ha hb]
    have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      exact h1 ⟨a, by omega⟩ ⟨b, by omega⟩
    · rw [Matrix.det_fin_two]
      exact h2 ⟨a, by omega⟩ ⟨b, by omega⟩ hP
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      have hsub : M.submatrix (fun r : Fin 3 => ⟨0 + r.val, by omega⟩)
          (fun c : Fin 3 => ⟨0 + c.val, by omega⟩) = M := by
        ext r c
        simp
      rw [hsub]
      exact h3
  constructor
  · -- Witness `A`: initial-contiguous minors are `≥ 0`, but the bottom-right `2 × 2` minor is `-1`.
    refine ⟨A, ?_, ?_⟩
    · intro I J hIJ hIne hIc hJc hinit
      rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
        ⟨a, b, ha, hb, hk, hiI, hiJ, hEq⟩
      rw [hEq]
      have hA1 : ∀ i j : Fin 3, 0 ≤ A i j := fun i j => by
        dsimp only [A]
        split_ifs <;> norm_num
      have hA2 : ∀ a b : Fin 2, (a.val = 0 ∨ b.val = 0) →
          0 ≤ A a.castSucc b.castSucc * A a.succ b.succ -
              A a.castSucc b.succ * A a.succ b.castSucc := fun a b h => by
        fin_cases a <;> fin_cases b <;> simp_all [A]
      have hA3 : 0 ≤ A.det := by
        rw [Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (funext fun j => by simp [A])]
      exact h3check A (fun a b => a = 0 ∨ b = 0) hA1 hA2 hA3 a b I.card ha hb hk (hinit.imp hiI hiJ)
    · refine ⟨blockFinset 1 2, blockFinset 1 2, rfl,
        isContiguousFinset_blockFinset _ _, isContiguousFinset_blockFinset _ _, ?_⟩
      rw [orderedMinor_blockFinset A 1 1 2 (by omega) (by omega), Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      simp [A, Fin.ext_iff]
  · -- Witness `B`: all contiguous minors are `≥ 0`, while the `{0, 2} × {1, 2}` minor is `-1`.
    refine ⟨B, ?_, ?_⟩
    · intro I J hIJ hIne hIc hJc
      rcases exists_orderedMinor_blockFinset_of_isContiguous B hIJ hIne hIc hJc with
        ⟨a, b, ha, hb, hk, _, _, hEq⟩
      rw [hEq]
      have hB1 : ∀ i j : Fin 3, 0 ≤ B i j := fun i j => by
        dsimp only [B]
        split_ifs <;> positivity
      have hB2 : ∀ a b : Fin 2, True →
          0 ≤ B a.castSucc b.castSucc * B a.succ b.succ -
              B a.castSucc b.succ * B a.succ b.castSucc := fun a b _ => by
        fin_cases a <;> simp [B]
      have hB3 : 0 ≤ B.det := by
        rw [Matrix.det_eq_zero_of_row_eq_zero 1 fun j => by simp [B]]
      exact h3check B (fun _ _ => True) hB1 hB2 hB3 a b I.card ha hb hk trivial
    · intro hB
      let I : Finset (Fin 3) := {0, 2}
      let J : Finset (Fin 3) := {1, 2}
      have hIJ : I.card = J.card := by decide
      have hnn := hB I J hIJ
      have hEq : orderedMinor B I J hIJ = (B.submatrix ![0, 2] ![1, 2]).det :=
        orderedMinor_eq_det_of_strictMono B I J hIJ (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [hEq, Matrix.det_fin_two] at hnn
      simp only [Matrix.submatrix_apply] at hnn
      simp [B] at hnn

end WeakFailureWitness

end Cslib.LinearAlgebra.TotalPositivity
