/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Internal
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Rank Separation `LS ⊊ LS_+` on `PHP^{n+1}_n` and `Resolution ⊊ LS_+`

Round-`1` polynomial-size `LS_+` refutation of `PHP^m_n` (`m > n`), linear `LS` rank lower bound
`≥ n - 1` on `PHP^{n+1}_n` (`LS ⊊ LS_+`) [GrigorievHirschPasechnik2002], and superpolynomial
separation `Resolution ⊊ LS_+` via Haken's exponential lower bound [Haken1985].
-/

public section

open MvPolynomial Finset Cslib.Logic.PL.LS.Internal

namespace Cslib.Logic.PL

private theorem lsInRound_sum {k : LS.Variant} {V R ι : Type*} [CommRing R] [LinearOrder R]
    {Γ : Set (MvPolynomial V R)} (s : Finset ι) {r : ℕ} {f : ι → MvPolynomial V R}
    (hf : ∀ i ∈ s, LS.InRound k Γ r (f i)) : LS.InRound k Γ r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LS.InRound.mono_round (Nat.zero_le r) (.const (R := R) le_rfl)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem php_hole_identity {R : Type*} [CommRing R] {m n : ℕ} (j : Fin n) :
    (∑ p : Fin m × Fin m,
        if p.1 = p.2 then (0 : MvPolynomial (Fin m × Fin n) R)
        else X (p.1, j) * (1 - X (p.1, j) - X (p.2, j))) +
      (1 - ∑ i : Fin m, X (i, j)) ^ 2 +
      ∑ i : Fin m, C ((m : R) - 2) * (X (i, j) ^ 2 - X (i, j)) =
      1 - ∑ i : Fin m, X (i, j) := by
  rw [Fintype.sum_prod_type, ← Finset.mul_sum, map_sub, map_natCast, map_ofNat]
  exact SOS.Psatz.sum_hole_identity fun i => X (i, j)

private theorem php_combine_identity {R : Type*} [CommRing R] {m n : ℕ} (hnm : n < m) :
    (∑ i : Fin m, (∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R) - 1)) +
      (∑ j : Fin n, (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R))) +
      C ((m - n - 1 : ℕ) : R) = -1 := by
  have hC : ((m - n - 1 : ℕ) : MvPolynomial (Fin m × Fin n) R) = m - n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hnm.le, Nat.cast_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, map_natCast, hC]
  sum_ring

/-- **`LS_+` refutes `PHP^m_n` (`m > n`) in round `1`** [GrigorievHirschPasechnik2002]:
multiplying `X (i, j) * (1 - X (i, j) - X (i', j))` once from `cnfIneqs`, adding the
degree-`1` squares `(1 - ∑ᵢ Xᵢⱼ)²` and Boolean axioms `(m - 2)(Xᵢⱼ² - Xᵢⱼ)` derives `-1` in round
`1`. -/
theorem pigeonhole_inRound_lsPlus_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.InRound .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) 1 (-1) := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  have hhole (j : Fin n) : LS.InRound .lsPlus Γ 1 (1 - ∑ i : Fin m, X (i, j)) := by
    have hm2 : (0 : R) ≤ (m : R) - 2 := by
      have := j.pos
      exact sub_nonneg.2 (by exact_mod_cast (by omega : 2 ≤ m))
    have hpair := lsInRound_sum (k := .lsPlus) (Γ := Γ) (r := 1)
      (Finset.univ : Finset (Fin m × Fin m))
      (f := fun p => if p.1 = p.2 then 0 else X (p.1, j) * (1 - X (p.1, j) - X (p.2, j)))
      fun ⟨i, i'⟩ _ => by
        by_cases hii' : i = i'
        · simp only [hii', ↓reduceIte]
          simpa using (LS.InRound.const (R := R) le_rfl).lift
        · simp only [hii', ↓reduceIte]
          exact (LS.InRound.hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j)).mulX (i, j)
            (by total_degree)
    have hsq : LS.InRound .lsPlus Γ 1 ((1 - ∑ i : Fin m, X (i, j)) ^ 2) := by
      simpa using (LS.InRound.sq (k := .lsPlus) (Γ := Γ) rfl
        (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) zero_le_one
        (by total_degree)).lift
    have hbool := lsInRound_sum (k := .lsPlus) (Γ := Γ) (r := 1) (Finset.univ : Finset (Fin m))
      fun i _ => ((LS.InRound.boolPos (k := .lsPlus) (Γ := Γ) rfl (i, j)).smul hm2).lift
    rw [← php_hole_identity j]
    exact (hpair.add hsq).add hbool
  have hall := ((lsInRound_sum Finset.univ fun i _ =>
      (LS.InRound.hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i)).lift).add
    (lsInRound_sum Finset.univ fun j _ => hhole j)).add
    (LS.InRound.const (Nat.cast_nonneg (m - n - 1))).lift
  rwa [php_combine_identity hnm] at hall

private theorem lsDerivable_php_hole_single {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) (j : Fin n) :
    LS.DerivableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
        Set (MvPolynomial (Fin m × Fin n) R))
      (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) (3 * m ^ 2 + 3 * m + 5) := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  have hm2 : (0 : R) ≤ (m : R) - 2 := by
    have := j.pos
    exact sub_nonneg.2 (by exact_mod_cast (by omega : 2 ≤ m))
  have hA := derivableInSize_sum (k := .lsPlus) (Γ := Γ) (B := 2)
    (Finset.univ : Finset (Fin m × Fin m))
    (fun p => if p.1 = p.2 then 0 else X (p.1, j) * (1 - X (p.1, j) - X (p.2, j)))
    fun ⟨i, i'⟩ _ => by
      by_cases hii' : i = i'
      · simp only [hii', ↓reduceIte]
        exact derivableInSize_mono (by omega) derivableInSize_zero
      · simp only [hii', ↓reduceIte]
        exact derivableInSize_rule_unary (.mulX (i, j) (by total_degree))
          (derivableInSize_hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j))
  have hsq : LS.DerivableInSize .lsPlus Γ ((1 - ∑ i : Fin m, X (i, j)) ^ 2) 1 := by
    simpa using derivableInSize_rule_nil (k := .lsPlus) (Γ := Γ)
      (LS.Rule.sq rfl (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) zero_le_one
        (by total_degree))
  have hB := derivableInSize_sum (k := .lsPlus) (Γ := Γ) (B := 2) (Finset.univ : Finset (Fin m))
    (fun i => C ((m : R) - 2) * (X (i, j) ^ 2 - X (i, j))) fun i _ =>
      derivableInSize_rule_unary (.smul hm2 _) (derivableInSize_rule_nil (.boolPos rfl (i, j)))
  rw [← php_hole_identity j]
  refine derivableInSize_mono ?_ (derivableInSize_add (derivableInSize_add hA hsq) hB)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- **Polynomial-size `LS_+` refutation of `PHP^m_n` (`m > n`):** `LS_+` refutes `PHP^m_n` in at
most `6 * (n + 1) * (m + 1) ^ 2` lines. -/
theorem pigeonhole_lsPlus_refutableInSize {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.RefutableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) (6 * (n + 1) * (m + 1) ^ 2) := by
  let Γ : Set (MvPolynomial (Fin m × Fin n) R) := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)
  have h₁ := derivableInSize_sum (k := .lsPlus) (Γ := Γ) (B := 1) (Finset.univ : Finset (Fin m))
    (fun i => ∑ j : Fin n, X (i, j) - 1) fun i _ =>
      derivableInSize_hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i)
  have h₂ := derivableInSize_sum (k := .lsPlus) (Γ := Γ) (B := 3 * m ^ 2 + 3 * m + 5)
    (Finset.univ : Finset (Fin n)) (fun j => 1 - ∑ i : Fin m, X (i, j)) fun j _ =>
      lsDerivable_php_hole_single hnm j
  have hC : LS.DerivableInSize .lsPlus Γ (C ((m - n - 1 : ℕ) : R)) 1 :=
    derivableInSize_rule_nil (.const (Nat.cast_nonneg _))
  rw [LS.RefutableInSize, ← php_combine_identity (R := R) hnm]
  refine derivableInSize_mono ?_ (derivableInSize_add (derivableInSize_add h₁ h₂) hC)
  simp only [Finset.card_univ, Fintype.card_fin]
  nlinarith

private structure PartialMatching (n : ℕ) where
  hole : Fin (n + 1) → Option (Fin n)
  inj : ∀ {i₁ i₂ : Fin (n + 1)} {j : Fin n}, hole i₁ = some j → hole i₂ = some j → i₁ = i₂

namespace PartialMatching

private def matchedPigeons {n : ℕ} (M : PartialMatching n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => (M.hole i).isSome

private def matchedHoles {n : ℕ} (M : PartialMatching n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i, M.hole i = some j

private def freeHoles {n : ℕ} (M : PartialMatching n) : Finset (Fin n) :=
  Finset.univ \ M.matchedHoles

private def size {n : ℕ} (M : PartialMatching n) : ℕ := #M.matchedPigeons

private def IsFree {n : ℕ} (M : PartialMatching n) (u : Fin (n + 1) × Fin n) : Prop :=
  M.hole u.1 = none ∧ u.2 ∉ M.matchedHoles

private theorem card_matchedHoles_eq_size {n : ℕ} (M : PartialMatching n) :
    #M.matchedHoles = M.size := by
  classical
  refine (Finset.card_bij (fun i hi => Option.get _ (Finset.mem_filter.1 hi).2)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, (Option.some_get _).symm⟩⟩)
    (fun i₁ hi₁ i₂ hi₂ heq =>
      M.inj (heq ▸ (Option.some_get (Finset.mem_filter.1 hi₁).2).symm)
        (Option.some_get (Finset.mem_filter.1 hi₂).2).symm)
    (fun j hj => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hj).2
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp [hi]⟩,
        Option.some.inj (by simpa [Option.some_get] using hi)⟩)).symm

private theorem card_freeHoles {n : ℕ} (M : PartialMatching n) :
    #M.freeHoles = n - M.size := by
  rw [freeHoles, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, M.card_matchedHoles_eq_size]

private theorem mem_freeHoles_iff {n : ℕ} (M : PartialMatching n) (j : Fin n) :
    j ∈ M.freeHoles ↔ j ∉ M.matchedHoles := by
  simp [freeHoles]

private def extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (_hi : M.hole i = none) (hj : j ∉ M.matchedHoles) : PartialMatching n where
  hole i' := if i' = i then some j else M.hole i'
  inj := by
    intro i₁ i₂ j₀ h1 h2
    split_ifs at h1 h2 with hi1 hi2 hi2
    · exact hi1.trans hi2.symm
    · exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i₂, Option.some.inj h1 ▸ h2⟩⟩))
    · exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i₁, Option.some.inj h2 ▸ h1⟩⟩))
    · exact M.inj h1 h2

private def extendFree {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1))
    (hi : M.hole i = none) (j : M.freeHoles) : PartialMatching n :=
  M.extend i j.val hi ((M.mem_freeHoles_iff j.val).1 j.property)

private theorem size_extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hi hj).size = M.size + 1 := by
  have hpi : (M.extend i j hi hj).matchedPigeons = insert i M.matchedPigeons := by
    ext i'
    simp only [matchedPigeons, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hii : i' = i <;> simp [extend, hii, hi]
  rw [size, hpi, Finset.card_insert_of_notMem (by simp [matchedPigeons, hi]), size]

private theorem matchedHoles_extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hi hj).matchedHoles = insert j M.matchedHoles := by
  ext j₀
  simp only [matchedHoles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  simp only [extend]
  constructor
  · rintro ⟨i', hi'⟩
    split_ifs at hi' with hii
    · exact Or.inl (Option.some.inj hi'.symm)
    · exact Or.inr ⟨i', hi'⟩
  · rintro (rfl | ⟨i', hi'⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨i', by simp [show i' ≠ i from fun h => by simp [h, hi] at hi', hi']⟩

private theorem extend_matched_iff {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    (M.extend i j hi hj).hole v.1 = some v.2 ↔ v = (i, j) ∨ M.hole v.1 = some v.2 := by
  rcases eq_or_ne v.1 i with hvi | hvi
  · simp [extend, hvi, hi, Prod.ext_iff, eq_comm]
  · simp [extend, hvi, Prod.ext_iff]

private theorem extend_isFree_iff {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    (M.extend i j hi hj).IsFree v ↔ M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j := by
  simp only [IsFree, M.matchedHoles_extend i j hi hj, Finset.mem_insert, not_or]
  rcases eq_or_ne v.1 i with hvi | hvi
  · simp [extend, hvi]
  · simp only [extend, hvi, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    tauto

open scoped Classical in
private noncomputable def matchVal {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) : R :=
  if M.hole u.1 = some u.2 then 1
  else if M.IsFree u then 1 / ((n - M.size : ℕ) : R)
  else 0

open scoped Classical in
private noncomputable def matchPairVal {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) : R :=
  if u = v then matchVal M u
  else if M.hole u.1 = some u.2 then matchVal M v
  else if M.hole v.1 = some v.2 then matchVal M u
  else if M.IsFree u ∧ M.IsFree v ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 then
    1 / (((n - M.size : ℕ) : R) * ((n - M.size - 1 : ℕ) : R))
  else 0

open scoped Classical in
private theorem matchVal_extend {n : ℕ} {R : Type*} [Field R] (M : PartialMatching n)
    {i : Fin (n + 1)} {j : Fin n} (hi : M.hole i = none) (hj : j ∉ M.matchedHoles)
    (v : Fin (n + 1) × Fin n) :
    matchVal (R := R) (M.extend i j hi hj) v =
      if v = (i, j) ∨ M.hole v.1 = some v.2 then 1
      else if M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j then 1 / ((n - M.size - 1 : ℕ) : R)
      else 0 := by
  classical
  simp only [matchVal, M.extend_matched_iff hi hj, M.extend_isFree_iff hi hj,
    M.size_extend i j hi hj, show n - (M.size + 1) = n - M.size - 1 by omega]

private theorem matchPairVal_symm {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u v = matchPairVal (R := R) M v u := by
  classical
  by_cases huv : u = v
  · subst huv
    rfl
  · simp only [matchPairVal, huv, Ne.symm huv, ↓reduceIte]
    by_cases hu : M.hole u.1 = some u.2 <;> by_cases hv : M.hole v.1 = some v.2
    · simp only [hu, hv, ↓reduceIte, matchVal]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceIte,
        show (M.IsFree u ∧ M.IsFree v ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2) ↔
          (M.IsFree v ∧ M.IsFree u ∧ v.1 ≠ u.1 ∧ v.2 ≠ u.2) by tauto]

private theorem matchPairVal_diag {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u u = matchVal (R := R) M u := by
  simp [matchPairVal]

private theorem matchPairVal_of_not_isFree {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {u : Fin (n + 1) × Fin n} (hfree : ¬ M.IsFree u)
    (v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u v = matchVal M u * matchVal M v := by
  classical
  by_cases hm : M.hole u.1 = some u.2
  · by_cases huv : u = v
    · subst huv
      simp [matchPairVal, matchVal, hm]
    · simp [matchPairVal, matchVal, huv, hm]
  · have hm0 : matchVal (R := R) M u = 0 := by simp [matchVal, hm, hfree]
    rw [hm0, zero_mul]
    by_cases huv : u = v
    · subst huv
      rw [matchPairVal_diag, hm0]
    · simp only [matchPairVal, huv, hm, hfree, false_and, ↓reduceIte]
      split_ifs <;> simp [hm0]

private theorem matchVal_nonneg {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    0 ≤ matchVal (R := R) M u := by
  classical
  unfold matchVal
  split_ifs
  · exact zero_le_one
  · exact one_div_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

private theorem matchVal_le_one {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    (u : Fin (n + 1) × Fin n) : matchVal (R := R) M u ≤ 1 := by
  classical
  unfold matchVal
  split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n - M.size)) (Nat.cast_nonneg _)
  · exact zero_le_one

private theorem matchVal_pigeon_sum {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    (i : Fin (n + 1)) :
    ∑ j : Fin n, matchVal (R := R) M (i, j) = 1 := by
  classical
  cases hhi : M.hole i with
  | some j₀ =>
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [matchVal, IsFree, hhi, hj.symm])
      (fun h => absurd (mem_univ j₀) h)]
    simp [matchVal, hhi]
  | none =>
    have hfree (j : Fin n) : matchVal (R := R) M (i, j) =
        if j ∈ M.freeHoles then 1 / ((n - M.size : ℕ) : R) else 0 := by
      by_cases hj : j ∈ M.matchedHoles <;> simp [matchVal, IsFree, hhi, mem_freeHoles_iff, hj]
    simp_rw [hfree]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, M.card_freeHoles, nsmul_eq_mul,
      mul_one_div, div_self (Nat.cast_pos.2 (by omega : 0 < n - M.size)).ne']

private theorem matchVal_hole_pair_le_one {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hn : 2 ≤ n) (hM : M.size ≤ n - 2)
    {i i' : Fin (n + 1)} (hii' : i ≠ i') (j : Fin n) :
    matchVal (R := R) M (i, j) + matchVal M (i', j) ≤ 1 := by
  classical
  by_cases hj : j ∈ M.matchedHoles
  · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 hj).2
    have hzero (x : Fin (n + 1)) (hx : x ≠ i₀) : matchVal (R := R) M (x, j) = 0 := by
      simp [matchVal, IsFree, show M.hole x ≠ some j from fun h => hx (M.inj h hi₀), hj]
    by_cases hi : i = i₀
    · rw [hzero i' (fun h => hii' (hi.trans h.symm)), add_zero]
      exact matchVal_le_one M hn hM (i, j)
    · rw [hzero i hi, zero_add]
      exact matchVal_le_one M hn hM (i', j)
  · have hbound (x : Fin (n + 1)) : matchVal (R := R) M (x, j) ≤ 1 / 2 := by
      unfold matchVal
      split_ifs with h1 _
      · exact False.elim (hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, h1⟩⟩))
      · exact one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ n - M.size))
      · norm_num
    linarith [hbound i, hbound i']

private theorem matchPairVal_eq_mul_extend {n : ℕ} {R : Type*} [Field R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M (i, j) v =
      matchVal M (i, j) * matchVal (M.extend i j hi hj) v := by
  classical
  have huf : M.IsFree (i, j) := ⟨hi, hj⟩
  have hum : M.hole i ≠ some j := by simp [hi]
  have hmij : matchVal (R := R) M (i, j) = 1 / ((n - M.size : ℕ) : R) := by
    simp [matchVal, hum, huf]
  rw [matchPairVal, hmij, matchVal_extend]
  by_cases hv : v = (i, j)
  · subst hv
    simp
  · simp only [Ne.symm hv, hv, false_or, ↓reduceIte, hum]
    by_cases hvm : M.hole v.1 = some v.2
    · simp [hvm]
    · simp only [hvm, ↓reduceIte,
        show (M.IsFree (i, j) ∧ M.IsFree v ∧ i ≠ v.1 ∧ j ≠ v.2) ↔
          (M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j) from
          ⟨fun ⟨_, hf, h1, h2⟩ => ⟨hf, h1.symm, h2.symm⟩,
            fun ⟨hf, h1, h2⟩ => ⟨huf, hf, h1.symm, h2.symm⟩⟩]
      split_ifs
      · rw [div_mul_div_comm, one_mul]
      · rw [mul_zero]

private theorem sum_extendFree_matchVal {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 1 ≤ n - 2)
    {i : Fin (n + 1)} (hi : M.hole i = none) (v : Fin (n + 1) × Fin n) :
    ∑ j' ∈ M.freeHoles.attach, matchVal (R := R) (M.extendFree i hi j') v =
      ((n - M.size : ℕ) : R) * matchVal M v := by
  classical
  have hpos1 : ((n - M.size : ℕ) : R) ≠ 0 := (Nat.cast_pos.2 (by omega : 0 < n - M.size)).ne'
  have hpos2 : ((n - M.size - 1 : ℕ) : R) ≠ 0 :=
    (Nat.cast_pos.2 (by omega : 0 < n - M.size - 1)).ne'
  simp_rw [extendFree, matchVal_extend]
  rw [Finset.sum_attach (s := M.freeHoles) (f := fun j' : Fin n =>
    if v = (i, j') ∨ M.hole v.1 = some v.2 then (1 : R)
    else if M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j' then 1 / ((n - M.size - 1 : ℕ) : R) else 0)]
  by_cases hvm : M.hole v.1 = some v.2
  · simp [matchVal, hvm, M.card_freeHoles]
  · by_cases hvf : M.IsFree v
    · have hv2 : v.2 ∈ M.freeHoles := (M.mem_freeHoles_iff v.2).2 hvf.2
      rw [show matchVal (R := R) M v = 1 / ((n - M.size : ℕ) : R) by simp [matchVal, hvm, hvf],
        mul_one_div, div_self hpos1]
      rcases eq_or_ne v.1 i with hvi | hvi
      · rw [Finset.sum_eq_single v.2
          (fun j' _ hj' => by simp [Prod.ext_iff, hj'.symm, hi, hvi])
          (fun h => absurd hv2 h)]
        simp [Prod.ext_iff, hvi]
      · rw [← Finset.add_sum_erase _ _ hv2]
        have hcongr : ∑ j' ∈ M.freeHoles.erase v.2,
            (if v = (i, j') ∨ M.hole v.1 = some v.2 then (1 : R)
              else if M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j' then 1 / ((n - M.size - 1 : ℕ) : R)
              else 0) =
            ∑ _j' ∈ M.freeHoles.erase v.2, 1 / ((n - M.size - 1 : ℕ) : R) :=
          Finset.sum_congr rfl fun j' hj' => by
            simp [Prod.ext_iff, hvi, hvm, hvf, (Finset.ne_of_mem_erase hj').symm]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hv2, M.card_freeHoles, nsmul_eq_mul,
          mul_one_div, div_self hpos2]
        simp [Prod.ext_iff, hvi, hvm]
    · rw [show matchVal (R := R) M v = 0 by simp [matchVal, hvm, hvf], mul_zero]
      refine Finset.sum_eq_zero fun j' hj' => ?_
      have hne : v ≠ (i, j') := fun h => hvf (h ▸ ⟨hi, (M.mem_freeHoles_iff j').1 hj'⟩)
      simp [hne, hvm, hvf]

private theorem pigeonhole_ls_invariant_hyp {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) (M : PartialMatching n) (hM : M.size ≤ n - 2) :
    ∀ p ∈ (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)), 0 ≤ eval (matchVal (R := R) M) p := by
  rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
  refine ⟨fun c hc => ?_, fun v => by simpa using matchVal_nonneg M v,
    fun v => by simpa [sub_nonneg] using matchVal_le_one M hn hM v⟩
  rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · rw [SOS.Psatz.toPoly_toIneq_pigeonClause]
    simp [matchVal_pigeon_sum M hn hM i]
  · rw [SOS.Psatz.toPoly_toIneq_holeClause hii'.ne]
    simp only [map_sub, map_one, eval_X]
    linarith [matchVal_hole_pair_le_one (R := R) M hn hM hii'.ne j]

private theorem pigeonhole_ls_invariant_mulX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {u : Fin (n + 1) × Fin n} {q : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ M : PartialMatching n, M.size + r ≤ n - 2 → 0 ≤ eval (matchVal (R := R) M) q)
    {M : PartialMatching n} (hM : M.size + (r + 1) ≤ n - 2) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal_symm M) (X u * q) := by
  classical
  rcases u with ⟨i, j⟩
  by_cases hfree : M.IsFree (i, j)
  · rw [evalDegTwo_X_mul_eq_mul_eval (matchVal M) (matchVal (M.extend i j hfree.1 hfree.2))
      (matchPairVal_symm M) (i, j) rfl (matchPairVal_eq_mul_extend M hfree.1 hfree.2) hqdeg]
    exact mul_nonneg (matchVal_nonneg M (i, j))
      (ih (M.extend i j hfree.1 hfree.2) (by
        rw [M.size_extend]
        omega))
  · rw [evalDegTwo_X_mul_eq_mul_eval (matchVal M) (matchVal M) (matchPairVal_symm M) (i, j) rfl
      (matchPairVal_of_not_isFree M hfree) hqdeg]
    exact mul_nonneg (matchVal_nonneg M (i, j)) (ih M (by omega))

private theorem pigeonhole_ls_invariant_mulOneSubX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) {u : Fin (n + 1) × Fin n}
    {q : MvPolynomial (Fin (n + 1) × Fin n) R} (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ M : PartialMatching n, M.size + r ≤ n - 2 → 0 ≤ eval (matchVal (R := R) M) q)
    {M : PartialMatching n} (hM : M.size + (r + 1) ≤ n - 2) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal_symm M) ((1 - X u) * q) := by
  classical
  rcases u with ⟨i, j⟩
  by_cases hfree : M.IsFree (i, j)
  · let H : R := ((n - M.size : ℕ) : R)
    have hH_pos : (0 : R) < H := Nat.cast_pos.2 (by omega)
    let jSub : M.freeHoles := ⟨j, (M.mem_freeHoles_iff j).2 hfree.2⟩
    let S := M.freeHoles.attach.erase jSub
    have hHm : H * matchVal (R := R) M (i, j) = 1 := by
      simp [H, matchVal, show M.hole i ≠ some j by simp [hfree.1], hfree, hH_pos.ne']
    have hcardS : H * (1 - matchVal (R := R) M (i, j)) = ∑ _j' ∈ S, (1 : R) := by
      rw [mul_sub, mul_one, hHm, Finset.sum_const, nsmul_eq_mul, mul_one,
        show #S = n - M.size - 1 by
          rw [Finset.card_erase_of_mem (Finset.mem_attach _ _), Finset.card_attach,
            M.card_freeHoles],
        Nat.cast_sub (by omega : 1 ≤ n - M.size), Nat.cast_one]
    have hrow (v : Fin (n + 1) × Fin n) :
        H * (matchVal (R := R) M v - matchPairVal M (i, j) v) =
          ∑ j' ∈ S, (1 : R) * matchVal (R := R) (M.extendFree i hfree.1 j') v := by
      simp_rw [one_mul]
      rw [mul_sub, matchPairVal_eq_mul_extend M hfree.1 hfree.2, ← mul_assoc, hHm, one_mul,
        ← sum_extendFree_matchVal M (by omega) hfree.1 v,
        ← Finset.add_sum_erase _ _ (Finset.mem_attach _ jSub)]
      simp [S, extendFree, jSub]
    refine nonneg_of_mul_nonneg_right ?_ hH_pos
    rw [evalDegTwo_mul_one_sub_X_mul_eq_sum_eval S (fun _ => (1 : R)) (matchVal M)
      (fun j' => matchVal (M.extendFree i hfree.1 j')) (matchPairVal_symm M) (i, j)
      hcardS hrow hqdeg]
    refine Finset.sum_nonneg fun j' _ => ?_
    rw [one_mul]
    exact ih (M.extendFree i hfree.1 j') (by
      rw [extendFree, M.size_extend]
      omega)
  · rw [evalDegTwo_one_sub_X_mul_eq_mul_eval (matchVal M) (matchVal M) (matchPairVal_symm M) (i, j)
      rfl (fun v => by
        rw [matchPairVal_of_not_isFree M hfree]
        ring) hqdeg]
    exact mul_nonneg (sub_nonneg.2 (matchVal_le_one M hn (by omega) (i, j))) (ih M (by omega))

end PartialMatching

/-- **Lower bound (`LS` rank ≥ `n - 1` on `PHP^{n+1}_n`)** [GrigorievHirschPasechnik2002]: for
every `n ≥ 2` and every field `R` with a strict order (e.g. `ℝ`, `ℚ`), `LS` requires rank at least
`n - 1` to refute `PHP^{n+1}_n`, even though `LS_+` refutes it in round `1`
(`pigeonhole_inRound_lsPlus_one`). -/
theorem pigeonhole_ls_rank_ge {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} (hr : r < n - 1) :
    ¬ LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)) r (-1) := by
  let S := {M : PartialMatching n // M.size ≤ n - 2}
  let P : ℕ → S → Prop := fun k M => M.val.size + k ≤ n - 2
  let M₀ : PartialMatching n := ⟨fun _ => none, fun h => by cases h⟩
  have hM0 : M₀.size = 0 := by simp [PartialMatching.size, PartialMatching.matchedPigeons, M₀]
  refine not_inRound_neg_one_of_evalDegTwo
    (inRound_evalDegTwo_nonneg (k := .ls)
      (Γ := (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
        Set (MvPolynomial (Fin (n + 1) × Fin n) R)))
      P (fun M => PartialMatching.matchVal M.val) (fun M => PartialMatching.matchPairVal_symm M.val)
      (fun M v => PartialMatching.matchVal_nonneg M.val v)
      (fun M v => PartialMatching.matchVal_le_one M.val hn M.property v)
      (fun M => PartialMatching.matchPairVal_diag M.val)
      (cnfIneqs_totalDegree_le_one _) (fun h => Nat.le_of_succ_le h)
      (fun {M p} _ hp => PartialMatching.pigeonhole_ls_invariant_hyp hn M.val M.property p hp)
      (fun hk => by cases hk)
      (fun {_ M} _ {_} hq hM ih =>
        PartialMatching.pigeonhole_ls_invariant_mulX hq (fun M' hM' => ih ⟨M', by omega⟩ hM') hM)
      (fun {_ M} _ {_} hq hM ih =>
        PartialMatching.pigeonhole_ls_invariant_mulOneSubX hn hq
          (fun M' hM' => ih ⟨M', by omega⟩ hM') hM))
    (s := ⟨M₀, by omega⟩) (by
      dsimp only [P]
      omega)

/-- **Superpolynomial separation (`Resolution ⊊ LS_+`):** no polynomially bounded function
translates `LS_+` refutations into resolution refutations on `PHP^{n+1}_n`, since `LS_+` refutes
`PHP^{n+1}_n` in size `≤ 6 (n + 1) (n + 2) ^ 2` (`pigeonhole_lsPlus_refutableInSize`), whereas every
resolution refutation requires size at least `2 ^ (n / 24)`
(`CNF.two_pow_le_of_refutableInSize_pigeonhole`). -/
theorem not_exists_polynomiallyBounded_resolution_of_lsPlus :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n s, LS.RefutableInSize .lsPlus
        (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
          Set (MvPolynomial (Fin (n + 1) × Fin n) ℝ)) s →
        (CNF.pigeonhole (n + 1) n).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  let g : ℕ → ℕ := fun m => 6 * (24 * m + 1) * (24 * m + 2) ^ 2
  have hlt := (hf.comp (by fun_prop : Cslib.PolynomiallyBounded g)).eventually_lt_two_pow
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hlt
  have hls : LS.RefutableInSize .lsPlus
      (SOS.Psatz.cnfIneqs (CNF.pigeonhole (24 * m + 1) (24 * m)) :
        Set (MvPolynomial (Fin (24 * m + 1) × Fin (24 * m)) ℝ)) (g m) := by
    simpa [g] using pigeonhole_lsPlus_refutableInSize (R := ℝ) (m := 24 * m + 1) (n := 24 * m)
      (by omega)
  have hpow := CNF.two_pow_le_of_refutableInSize_pigeonhole (hsim (24 * m) (g m) hls)
  rw [Nat.mul_div_cancel_left _ (by omega)] at hpow
  have := hm m le_rfl
  omega

end Cslib.Logic.PL
