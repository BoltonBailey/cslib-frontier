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
  suffices (Finset.univ : Finset (Fin k)).card = (blockFinset a k : Finset (Fin m)).card by
    simpa using this.symm
  exact Finset.card_bij (fun (r : Fin k) _ => (⟨a + r.val, by omega⟩ : Fin m))
    (fun r _ => (mem_blockFinset a k _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩)
    (fun _ _ _ _ heq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
    fun i hi => ⟨⟨i.val - a, Nat.sub_lt_left_of_lt_add ((mem_blockFinset a k i).mp hi).1
      ((mem_blockFinset a k i).mp hi).2⟩, Finset.mem_univ _,
      Fin.ext (Nat.add_sub_cancel' ((mem_blockFinset a k i).mp hi).1)⟩

/-- An in-bounds `blockFinset a k` of positive length `1 ≤ k` is nonempty. -/
theorem blockFinset_nonempty {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k) :
    (blockFinset a k : Finset (Fin m)).Nonempty :=
  Finset.card_pos.mp ((card_blockFinset a k h).symm ▸ hk)

/-- Every `blockFinset` is contiguous. -/
private theorem isContiguousFinset_blockFinset {m : ℕ} (a k : ℕ) :
    IsContiguousFinset (blockFinset a k : Finset (Fin m)) := fun i hi j hj x hix hxj =>
  (mem_blockFinset a k x).mpr
    ⟨le_trans ((mem_blockFinset a k i).mp hi).1 hix,
      lt_of_le_of_lt hxj ((mem_blockFinset a k j).mp hj).2⟩

/-- A nonempty in-bounds `blockFinset a k` is initial iff `a = 0`. -/
theorem isInitialFinset_blockFinset_iff {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k) :
    IsInitialFinset (blockFinset a k : Finset (Fin m)) ↔ a = 0 := by
  refine ⟨fun hinit => ?_, fun ha i hi i' hi' => ?_⟩
  · have h0 := (mem_blockFinset a k ⟨0, by omega⟩).mp
      (hinit ⟨a, by omega⟩ ((mem_blockFinset a k _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right hk⟩)
        ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le a)))
    dsimp only at h0
    omega
  · subst ha
    exact (mem_blockFinset 0 k i').mpr
      ⟨Nat.zero_le _, lt_of_le_of_lt hi' ((mem_blockFinset 0 k i).mp hi).2⟩

/-- Every nonempty contiguous finset equals `blockFinset (I.min' hI).val I.card`. -/
theorem exists_blockFinset_of_isContiguous {m : ℕ} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hIc : IsContiguousFinset I) :
    (I.min' hI).val + I.card ≤ m ∧ I = blockFinset (I.min' hI).val I.card := by
  set lo := I.min' hI
  set hi := I.max' hI
  have hle : lo ≤ hi := Finset.min'_le I hi (Finset.max'_mem I hI)
  have hIeq : I = blockFinset lo.val (hi.val + 1 - lo.val) := Finset.ext fun x => by
    rw [mem_blockFinset]
    exact ⟨fun hx => ⟨Finset.min'_le I x hx, Nat.lt_of_le_of_lt (Finset.le_max' I x hx) (by omega)⟩,
      fun ⟨h1, h2⟩ => hIc lo (Finset.min'_mem I hI) hi (Finset.max'_mem I hI) x h1 (by omega)⟩
  have hcard : I.card = hi.val + 1 - lo.val := by
    rw [hIeq, card_blockFinset _ _ (by omega)]
  exact ⟨by
      have := hi.isLt
      omega,
    hcard ▸ hIeq⟩

private theorem blockFinset_max' {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k)
    (hne : (blockFinset a k : Finset (Fin m)).Nonempty) :
    (blockFinset a k : Finset (Fin m)).max' hne = ⟨a + k - 1, by omega⟩ := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => Fin.le_def.mpr ?_)
    (Finset.le_max' _ _ ((mem_blockFinset a k _).mpr
      ⟨Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hk),
        Nat.sub_lt (by omega) zero_lt_one⟩))
  have hx' := (mem_blockFinset a k x).mp hx
  change x.val ≤ a + k - 1
  omega

/-- An ordered minor on contiguous blocks equals the determinant of the shifted submatrix. -/
theorem orderedMinor_blockFinset {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (a b k : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ n) :
    orderedMinor A (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) =
      (A.submatrix (fun r : Fin k => ⟨a + r.val, by omega⟩)
        (fun c : Fin k => ⟨b + c.val, by omega⟩)).det :=
  orderedMinor_eq_det_of_strictMono A (blockFinset a k) (blockFinset b k) _
    (card_blockFinset a k ha)
    (fun r => (mem_blockFinset a k _).mpr ⟨Nat.le_add_right a r.val, Nat.add_lt_add_left r.isLt a⟩)
    (fun _ _ hlt => Fin.mk_lt_mk.mpr (by omega))
    (fun c => (mem_blockFinset b k _).mpr ⟨Nat.le_add_right b c.val, Nat.add_lt_add_left c.isLt b⟩)
    (fun _ _ hlt => Fin.mk_lt_mk.mpr (by omega))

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
  exact ⟨(I.min' hIne).val, (J.min' hJne).val, ha, hIJ ▸ hb, hk1, hIeq, hIJ ▸ hJeq,
    fun hi => (isInitialFinset_blockFinset_iff _ _ ha hk1).mp (hIeq ▸ hi),
    fun hj => (isInitialFinset_blockFinset_iff _ _ (hIJ ▸ hb) hk1).mp ((hIJ ▸ hJeq) ▸ hj)⟩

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
  -- Biject bottom-right corners `(i, j)` with initial-contiguous pairs ending at `(i, j)`.
  suffices (Finset.univ : Finset (Fin m × Fin n)).card =
      ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter fun p =>
        p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
        IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
        (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card by
    simpa [Fintype.card_prod] using this.symm
  refine Finset.card_bij
    (fun (q : Fin m × Fin n) _ =>
      (blockFinset (q.1.val - min q.1.val q.2.val) (min q.1.val q.2.val + 1),
       blockFinset (q.2.val - min q.1.val q.2.val) (min q.1.val q.2.val + 1))) ?_ ?_ ?_
  · intro q _
    have ha : q.1.val - min q.1.val q.2.val + (min q.1.val q.2.val + 1) ≤ m := by
      have := q.1.isLt
      omega
    have hb : q.2.val - min q.1.val q.2.val + (min q.1.val q.2.val + 1) ≤ n := by
      have := q.2.isLt
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (card_blockFinset _ _ ha).trans (card_blockFinset _ _ hb).symm,
      blockFinset_nonempty _ _ ha (by omega),
      isContiguousFinset_blockFinset _ _, isContiguousFinset_blockFinset _ _, ?_⟩
    rcases le_total q.1.val q.2.val with hle | hle
    · exact Or.inl ((isInitialFinset_blockFinset_iff _ _ ha (by omega)).mpr (by omega))
    · exact Or.inr ((isInitialFinset_blockFinset_iff _ _ hb (by omega)).mpr (by omega))
  · intro q₁ _ q₂ _ heq
    have hmax {r : ℕ} {a₁ a₂ k₁ k₂ : ℕ} (h1 : a₁ + k₁ ≤ r) (h2 : a₂ + k₂ ≤ r)
        (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
        (hs : (blockFinset a₁ k₁ : Finset (Fin r)) = blockFinset a₂ k₂) :
        a₁ + k₁ - 1 = a₂ + k₂ - 1 := by
      have hcongr {S₁ S₂ : Finset (Fin r)} (h : S₁ = S₂) (hn1 : S₁.Nonempty) (hn2 : S₂.Nonempty) :
          S₁.max' hn1 = S₂.max' hn2 := by
        subst h
        rfl
      exact congrArg Fin.val ((blockFinset_max' a₁ k₁ h1 hk1 _).symm.trans
        ((hcongr hs (blockFinset_nonempty _ _ h1 hk1) (blockFinset_nonempty _ _ h2 hk2)).trans
          (blockFinset_max' a₂ k₂ h2 hk2 _)))
    have hlt1 := q₁.1.isLt
    have hlt2 := q₂.1.isLt
    have hlt3 := q₁.2.isLt
    have hlt4 := q₂.2.isLt
    have h1 := hmax (by omega) (by omega) (by omega) (by omega) (congrArg Prod.fst heq)
    have h2 := hmax (by omega) (by omega) (by omega) (by omega) (congrArg Prod.snd heq)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hcard, hneI, hIc, hJc, hinit⟩
    rcases exists_blockFinset_pair_of_isContiguous hcard hneI hIc hJc with
      ⟨a, b, ha, hb, hk, hI, hJ, hiI, hiJ⟩
    have h0 : a = 0 ∨ b = 0 := hinit.imp hiI hiJ
    set k := p.1.card
    refine ⟨(⟨a + k - 1, by omega⟩, ⟨b + k - 1, by omega⟩), Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [hI]
      congr 1 <;> omega
    · dsimp only
      rw [hJ]
      congr 1 <;> omega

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
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    Matrix.of fun i j => Fin.lastCases (if i = t then 1 else 0) (fun j' => C i j') j
  have hdj := desnanot_jacobi_det M
  have hdet_last {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r : Fin (m + 1))
      (hcol : ∀ i, N i (Fin.last m) = if i = r then 1 else 0) :
      N.det = (-1 : R) ^ (r.val + m) * (N.submatrix r.succAbove Fin.castSucc).det := by
    rw [Matrix.det_succ_column N (Fin.last m),
      Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun i _ hi => by simp [hcol i, hi]]
    simp [hcol, Fin.succAbove_last]
  have hM_det : M.det = (-1 : R) ^ (t'.val + k) * (C.submatrix t.succAbove id).det := by
    rw [hdet_last M t (fun _ => by simp [M]), show t.val + (k + 1) = (t'.val + k) + 2 by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]
      omega, pow_add]
    simp [M, show M.submatrix t.succAbove Fin.castSucc = C.submatrix t.succAbove id from
      Matrix.ext fun _ _ => by simp [M]]
  have hM_FF : (M.submatrix Fin.succ Fin.succ).det =
      (-1 : R) ^ (t'.val + k) *
        (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det := by
    rw [hdet_last _ t'.castSucc fun i => by simp [M, t]]
    exact congrArg ((-1 : R) ^ (t'.val + k) * Matrix.det ·)
      (Matrix.ext fun _ _ => by simp [M, ← Fin.castSucc_succ])
  have hM_LF : (M.submatrix Fin.castSucc Fin.succ).det =
      -((-1 : R) ^ (t'.val + k)) *
        (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det := by
    rw [hdet_last _ t'.succ fun i => by
        simp [M, t, show i.castSucc = t'.castSucc.succ ↔ i = t'.succ from by
          rw [← Fin.castSucc_succ, Fin.castSucc_inj]],
      show t'.succ.val + k = (t'.val + k) + 1 by
        dsimp only [Fin.val_succ]
        omega, pow_succ]
    simpa [mul_neg, neg_mul] using congrArg (-((-1 : R) ^ (t'.val + k)) * Matrix.det ·)
      (Matrix.ext fun _ _ => by simp [M, ← Fin.castSucc_succ])
  rw [hM_det, hM_FF, hM_LF,
    show M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc) =
        C.submatrix (Fin.succ ∘ Fin.castSucc) Fin.succ from
      Matrix.ext fun _ _ => by simp [M, ← Fin.castSucc_succ],
    show M.submatrix Fin.castSucc Fin.castSucc = C.submatrix Fin.castSucc id from
      Matrix.ext fun _ _ => by simp [M],
    show M.submatrix Fin.succ Fin.castSucc = C.submatrix Fin.succ id from
      Matrix.ext fun _ _ => by simp [M]] at hdj
  rcases neg_one_pow_eq_or R (t'.val + k) with hs | hs <;> simp only [hs] at hdj
  · simp only [one_mul] at hdj
    rw [hdj]
    ring
  · simp only [neg_mul, one_mul, neg_neg] at hdj
    rw [← neg_neg (_ * _), hdj]
    ring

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
    | zero => exact fun _ _ _ hk => absurd hk (by omega)
    | succ k' ihk =>
      intro ha hb hs _
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · exact hinit _ _ _ (blockFinset_nonempty _ _ ha (by omega))
          (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _)
          (Or.inl ((isInitialFinset_blockFinset_iff _ _ ha (by omega)).mpr rfl))
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · exact hinit _ _ _ (blockFinset_nonempty _ _ ha (by omega))
            (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _)
            (Or.inr ((isInitialFinset_blockFinset_iff _ _ hb (by omega)).mpr rfl))
        · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
          have hdj := Cslib.ForMathlib.Matrix.dodgson_condensation
            (by omega : a' + (k' + 2) ≤ m) (by omega : b' + (k' + 2) ≤ n) A
          rw [← orderedMinor_blockFinset A a' b' (k' + 2) (by omega) (by omega),
            ← orderedMinor_blockFinset A a' b' (k' + 1) (by omega) (by omega),
            ← orderedMinor_blockFinset A (a' + 1) (b' + 1) (k' + 1) ha hb,
            ← orderedMinor_blockFinset A a' (b' + 1) (k' + 1) (by omega) hb,
            ← orderedMinor_blockFinset A (a' + 1) b' (k' + 1) ha (by omega)] at hdj
          have hinner :
              0 < (A.submatrix (fun r : Fin k' => (⟨a' + 1 + r.val, by omega⟩ : Fin m))
                (fun c : Fin k' => (⟨b' + 1 + c.val, by omega⟩ : Fin n))).det := by
            cases k' with
            | zero => simp
            | succ k'' =>
              rw [← orderedMinor_blockFinset A (a' + 1) (b' + 1) (k'' + 1) (by omega) (by omega)]
              exact ihk (by omega) (by omega) hs (by omega)
          have hM := ihs (a' + b') (by omega) a' b' (k' + 2) (by omega) (by omega) rfl (by omega)
          have hLL := ihs (a' + b') (by omega) a' b' (k' + 1) (by omega) (by omega) rfl (by omega)
          have hFL := ihs (a' + 1 + b') (by omega) (a' + 1) b' (k' + 1) ha (by omega) rfl (by omega)
          have hLF :=
            ihs (a' + (b' + 1)) (by omega) a' (b' + 1) (k' + 1) (by omega) hb rfl (by omega)
          refine pos_of_mul_pos_right ?_ hLL.le
          rw [eq_add_of_sub_eq hdj.symm]
          positivity

/-- Every nonempty non-contiguous finset in `Fin m` omits an element strictly between its
minimum and maximum. -/
private theorem exists_gap_of_not_isContiguousFinset {m : ℕ} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hIc : ¬ IsContiguousFinset I) :
    ∃ x : Fin m, I.min' hI < x ∧ x < I.max' hI ∧ x ∉ I := by
  unfold IsContiguousFinset at hIc
  push Not at hIc
  rcases hIc with ⟨i, hi, j, hj, x, hix, hxj, hxnot⟩
  exact ⟨x, lt_of_le_of_ne (le_trans (Finset.min'_le I i hi) hix) fun h =>
      hxnot (h ▸ Finset.min'_mem I hI),
    lt_of_le_of_ne (le_trans hxj (Finset.le_max' I j hj)) fun h =>
      hxnot (h ▸ Finset.max'_mem I hI), hxnot⟩

/-- Erasing the minimum element of a contiguous finset preserves contiguity. -/
private theorem isContiguousFinset_erase_min' {n : ℕ} {J : Finset (Fin n)}
    (hJne : J.Nonempty) (hJc : IsContiguousFinset J) :
    IsContiguousFinset (J.erase (J.min' hJne)) := by
  intro a ha b hb y hay hyb
  rcases Finset.mem_erase.mp ha with ⟨hane, haJ⟩
  exact Finset.mem_erase.mpr
    ⟨ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le J a haJ) hane.symm) hay),
      hJc a haJ b (Finset.mem_erase.mp hb).2 y hay hyb⟩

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
  have hbounds (y) (hy : y ∈ insert x I) : I.min' hI ≤ y ∧ y ≤ I.max' hI :=
    (Finset.mem_insert.mp hy).elim (fun h => h ▸ ⟨hminx.le, hxmax.le⟩)
      fun h => ⟨Finset.min'_le I y h, Finset.le_max' I y h⟩
  have hstrict : I.card < (I.max' hI).val + 1 - (I.min' hI).val := by
    rw [← card_blockFinset (m := m) (I.min' hI).val ((I.max' hI).val + 1 - (I.min' hI).val)
      (by omega)]
    exact Finset.card_lt_card <|
      (Finset.ssubset_iff_of_subset fun y hy => (mem_blockFinset _ _ y).mpr
      ⟨Finset.min'_le I y hy, Nat.lt_of_le_of_lt (Finset.le_max' I y hy) (by omega)⟩).mpr
      ⟨x, (mem_blockFinset _ _ x).mpr ⟨hminx.le, by omega⟩, hxnot⟩
  have hmax_mem : I.max' hI ∈ I := Finset.max'_mem I hI
  have hmin_mem : I.min' hI ∈ I := Finset.min'_mem I hI
  have hcard_nolast : ((insert x I).erase (I.max' hI)).card = I.card := by finset_card
  have hcard_nofirst : ((insert x I).erase (I.min' hI)).card = I.card := by finset_card
  have h1 := Finset.mem_erase.mp (Finset.max'_mem _ hmax_ne)
  have h2 := Finset.mem_erase.mp (Finset.min'_mem _ hmin_ne)
  have hmax_lt := Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h1.2).2 h1.1)
  have hmin_ge := (hbounds _ (Finset.mem_erase.mp (Finset.min'_mem _ hmax_ne)).2).1
  have hmin_gt := Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h2.2).1 h2.1.symm)
  have hmax_le := (hbounds _ (Finset.mem_erase.mp (Finset.max'_mem _ hmin_ne)).2).2
  exact ⟨by omega, by omega⟩

private theorem orderedMinor_pos_of_contiguous_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hcontig : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      0 < orderedMinor A I J hIJ) :
    ∀ c (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = c → I.Nonempty → IsContiguousFinset J → 0 < orderedMinor A I J hIJ := by
  intro c
  induction c with
  | zero => exact fun _ _ _ hc hne _ => absurd (Finset.card_pos.mpr hne) (by omega)
  | succ c' ihc =>
    cases c' with
    | zero =>
      intro I J hIJ hc hne hJc
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc
      exact hcontig _ J hIJ hne (fun _ hi _ hj _ h1 h2 =>
        Finset.mem_singleton.mpr (le_antisymm (Finset.mem_singleton.mp hj ▸ h2)
          (Finset.mem_singleton.mp hi ▸ h1))) hJc
    | succ k =>
      intro I J hIJ hcard hI hJc
      generalize hd : (I.max' hI).val + 1 - (I.min' hI).val - I.card = d
      induction d using Nat.strong_induction_on generalizing I J with
      | ind d ihd =>
        by_cases hIc : IsContiguousFinset I
        · exact hcontig I J hIJ hI hIc hJc
        · rcases exists_gap_of_not_isContiguousFinset hI hIc with ⟨x, hminx, hxmax, hxnot⟩
          let I' := insert x I
          have hI'card : I'.card = k + 3 := by rw [Finset.card_insert_of_notMem hxnot, hcard]
          have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
          have hJcard : J.card = k + 2 := by omega
          let eI' := I'.orderEmbOfFin hI'card
          let eJ := J.orderEmbOfFin hJcard
          obtain ⟨t, ht⟩ := (Set.ext_iff.mp (Finset.range_orderEmbOfFin I' hI'card) x).mpr
            (Finset.mem_insert_self x I)
          have hminI' : eI' 0 = I.min' hI := (Finset.orderEmbOfFin_zero hI'card (by omega)).trans <|
            (Finset.min'_insert x I hI).trans (min_eq_right hminx.le)
          have hmaxI' : eI' (Fin.last (k + 2)) = I.max' hI :=
            (Finset.orderEmbOfFin_last hI'card (by omega)).trans <|
              (Finset.max'_insert x I hI).trans (max_eq_right hxmax.le)
          have ht0 : 0 < t.val := Fin.lt_def.mp (eI'.lt_iff_lt.mp (hminI'.symm ▸ ht.symm ▸ hminx))
          let t' : Fin (k + 1) := ⟨t.val - 1, Nat.sub_lt_right_of_lt_add ht0
            (Fin.lt_def.mp (eI'.lt_iff_lt.mp (ht.symm ▸ hmaxI'.symm ▸ hxmax)))⟩
          let C := A.submatrix eI' eJ
          have h3 := fekete_three_term_det C t'
          rw [show t'.castSucc.succ = t from Fin.ext (Nat.sub_add_cancel ht0)] at h3
          let J_R := J.erase (eJ 0)
          have hJR_card : J_R.card = k + 1 :=
            (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJcard 0)).trans
              (congrArg Nat.pred hJcard)
          have hJR_contig : IsContiguousFinset J_R :=
            show IsContiguousFinset (J.erase (eJ 0)) from
              (Finset.orderEmbOfFin_zero hJcard (by omega) : eJ 0 = J.min' hJne).symm ▸
                isContiguousFinset_erase_min' hJne hJc
          have hpos_sub (f : Fin (k + 1) → Fin (k + 3)) (hf : StrictMono f) :
              0 < (C.submatrix f Fin.succ).det := by
            let S := Finset.univ.image (eI' ∘ f)
            have hScard : S.card = k + 1 := by
              simp [S, Finset.card_image_of_injective _ (eI'.strictMono.comp hf).injective]
            rw [show C.submatrix f Fin.succ = A.submatrix (eI' ∘ f) (fun j => eJ j.succ) from rfl,
              ← orderedMinor_eq_det_of_strictMono A S J_R (hScard.trans hJR_card.symm) hScard
                (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) (eI'.strictMono.comp hf)
                (fun j => Finset.mem_erase.mpr ⟨ne_of_gt (eJ.strictMono (Fin.succ_pos j)),
                  Finset.orderEmbOfFin_mem J hJcard j.succ⟩)
                (eJ.strictMono.comp Fin.strictMono_succ)]
            exact ihc S J_R _ hScard (Finset.card_pos.mp (by omega)) hJR_contig
          have hcard_erase (u : Fin (k + 3)) : (I'.erase (eI' u)).card = k + 2 :=
            (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I' hI'card u)).trans
              (congrArg Nat.pred hI'card)
          have hdet_drop (u : Fin (k + 3)) :
              (C.submatrix u.succAbove id).det =
                orderedMinor A (I'.erase (eI' u)) J ((hcard_erase u).trans hJcard.symm) :=
            (orderedMinor_eq_det_of_strictMono A _ J _ (hcard_erase u)
              (fun a => Finset.mem_erase.mpr ⟨eI'.injective.ne (Fin.succAbove_ne u a),
                Finset.orderEmbOfFin_mem I' hI'card _⟩)
              (eI'.strictMono.comp (Fin.strictMono_succAbove u))
              (fun b => Finset.orderEmbOfFin_mem J hJcard b) eJ.strictMono).symm
          have hne_end (u) : (I'.erase (eI' u)).Nonempty :=
            Finset.card_pos.mp ((hcard_erase u).symm ▸ Nat.succ_pos _)
          rcases dispersion_erase_endpoint_lt hI hminx hxmax hxnot
            (hmaxI' ▸ hne_end (Fin.last (k + 2))) (hminI' ▸ hne_end 0) with ⟨hdisp4, hdisp5⟩
          have hpos_end {u : Fin (k + 3)} {y : Fin m} (hu : eI' u = y) (hne : (I'.erase y).Nonempty)
              (hdisp : ((I'.erase y).max' hne).val + 1 - ((I'.erase y).min' hne).val -
                (I'.erase y).card < d) : 0 < (C.submatrix u.succAbove id).det := by
            subst hu
            exact (hdet_drop u).symm ▸ ihd _ hdisp _ J _ (hcard_erase u) hne hJc rfl
          rw [← (hdet_drop t).trans
            (orderedMinor_congr A (ht ▸ Finset.erase_insert hxnot) rfl _ hIJ)]
          refine pos_of_mul_pos_left ?_
            (hpos_sub _ (Fin.strictMono_succ.comp (Fin.strictMono_castSucc (n := k + 1)))).le
          rw [h3]
          exact add_pos
            (mul_pos (hpos_sub _ (Fin.strictMono_succ.comp (Fin.strictMono_succAbove t'.castSucc)))
              (by simpa [Fin.succAbove_last] using hpos_end hmaxI' _ (hd ▸ hdisp4)))
            (mul_pos (by simpa [Fin.succAbove_zero] using hpos_end hminI' _ (hd ▸ hdisp5))
              (hpos_sub _ ((Fin.strictMono_castSucc (n := k + 2)).comp
                (Fin.strictMono_succAbove t'.succ))))

/-- **Fekete's contiguous-minor criterion:** a matrix over a linearly ordered field is totally
positive iff all nonempty contiguous square minors are strictly positive. -/
theorem isTotallyPositive_iff_contiguous {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 < orderedMinor A I J hIJ := by
  refine ⟨fun hA I J hIJ hne _ _ => hA I J hIJ hne, fun hcontig I J hIJ hIne => ?_⟩
  have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
  let A_I : Matrix (Fin n) (Fin I.card) K := (A.submatrix (I.orderEmbOfFin rfl) id).transpose
  have hAI_pos := orderedMinor_pos_of_contiguous_col A_I (fun J' S hJS hJ'ne hJ'c _ => by
      let I' := S.map (I.orderEmbOfFin rfl).toEmbedding
      have hI'card : I'.card = S.card := Finset.card_map _
      have hEq : orderedMinor A_I J' S hJS = orderedMinor A I' J' (hI'card.trans hJS.symm) := by
        rw [orderedMinor_transpose]
        exact (orderedMinor_eq_det_of_strictMono A I' J' _ hI'card
          (fun a => Finset.mem_map.mpr
            ⟨S.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem S rfl a, rfl⟩)
          ((I.orderEmbOfFin rfl).strictMono.comp (S.orderEmbOfFin rfl).strictMono)
          (fun b => Finset.orderEmbOfFin_mem J' hJS _) (J'.orderEmbOfFin hJS).strictMono).symm
      rw [hEq]
      exact orderedMinor_pos_of_contiguous_col A hcontig I'.card I' J' _ rfl
        (Finset.card_pos.mp (hI'card.symm ▸ hJS ▸ Finset.card_pos.mpr hJ'ne)) hJ'c)
    J.card J Finset.univ (by simp [hIJ]) rfl hJne (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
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
  refine ⟨fun hA I J hIJ hne _ _ _ => hA I J hIJ hne, fun hinit =>
    (isTotallyPositive_iff_contiguous A).mpr fun I J hIJ hIne hIc hJc => ?_⟩
  rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
    ⟨a, b, ha, hb, hk, _, _, hEq⟩
  exact hEq ▸ blockMinor_pos_of_initialContiguous A hinit (a + b) a b I.card ha hb rfl hk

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
  have h3check (M : Matrix (Fin 3) (Fin 3) ℚ) (P : ℕ → ℕ → Prop)
      (h1 : ∀ a b : Fin 3, 0 ≤ M a b)
      (h2 : ∀ a b : Fin 2, P a.val b.val →
        0 ≤ M a.castSucc b.castSucc * M a.succ b.succ -
            M a.castSucc b.succ * M a.succ b.castSucc)
      (h3 : 0 ≤ M.det) {a b k : ℕ} (ha : a + k ≤ 3) (hb : b + k ≤ 3) (hk : 1 ≤ k) (hP : P a b) :
      0 ≤ orderedMinor M (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
    rw [orderedMinor_blockFinset M a b k ha hb]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      exact h1 ⟨a, by omega⟩ ⟨b, by omega⟩
    · rw [Matrix.det_fin_two]
      exact h2 ⟨a, by omega⟩ ⟨b, by omega⟩ hP
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rw [show M.submatrix (fun r : Fin 3 => ⟨0 + r.val, by omega⟩)
          (fun c : Fin 3 => ⟨0 + c.val, by omega⟩) = M from Matrix.ext fun _ _ => by simp]
      exact h3
  refine ⟨⟨A, fun I J hIJ hIne hIc hJc hinit => ?_,
      ⟨blockFinset 1 2, blockFinset 1 2, rfl, isContiguousFinset_blockFinset _ _,
        isContiguousFinset_blockFinset _ _, ?_⟩⟩,
    ⟨B, fun I J hIJ hIne hIc hJc => ?_, fun hB => ?_⟩⟩
  · rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
      ⟨a, b, ha, hb, hk, hiI, hiJ, hEq⟩
    exact hEq ▸ h3check A (fun a b => a = 0 ∨ b = 0)
      (fun i j => by
        dsimp only [A]
        split_ifs <;> norm_num)
      (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [A])
      (by rw [Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1)
        (funext fun _ => by simp [A])])
      ha hb hk (hinit.imp hiI hiJ)
  · rw [orderedMinor_blockFinset A 1 1 2 (by omega) (by omega), Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    simp [A, Fin.ext_iff]
  · rcases exists_orderedMinor_blockFinset_of_isContiguous B hIJ hIne hIc hJc with
      ⟨a, b, ha, hb, hk, _, _, hEq⟩
    exact hEq ▸ h3check B (fun _ _ => True)
      (fun i j => by
        dsimp only [B]
        split_ifs <;> positivity)
      (fun a _ _ => by fin_cases a <;> simp [B])
      (by rw [Matrix.det_eq_zero_of_row_eq_zero 1 fun _ => by simp [B]])
      ha hb hk trivial
  · have hnn := hB {0, 2} {1, 2} (by decide)
    rw [orderedMinor_eq_det_of_strictMono B {0, 2} {1, 2} (by decide) (by decide)
      (f := ![0, 2]) (by decide) (by decide) (g := ![1, 2]) (by decide) (by decide),
      Matrix.det_fin_two] at hnn
    simp only [Matrix.submatrix_apply] at hnn
    simp [B] at hnn

end WeakFailureWitness

end Cslib.LinearAlgebra.TotalPositivity
