/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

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
    [IsOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.InRound .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) 1 (-1) := by
  rw [← php_combine_identity (R := R) hnm]
  refine ((lsInRound_sum _ fun i _ =>
      (LS.InRound.hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i)).lift).add
    (lsInRound_sum _ fun j _ => ?_)).add (LS.InRound.const (Nat.cast_nonneg _)).lift
  rw [← php_hole_identity j]
  refine ((lsInRound_sum _ fun ⟨i, i'⟩ _ => ?_).add ?_).add
    (lsInRound_sum _ fun i _ => ((LS.InRound.boolPos rfl (i, j)).smul <| sub_nonneg.2 <| by
      simpa using Nat.mono_cast (α := R) (Nat.succ_le_of_lt (lt_of_le_of_lt j.pos hnm))).lift)
  · simpa only [C_1, one_mul] using
      (LS.InRound.sq (k := .lsPlus) (Γ := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n)) rfl
        (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R))
        (zero_le_one (α := R)) (by total_degree)).lift
  · split_ifs with hii'
    · simpa using (LS.InRound.const (R := R) le_rfl).lift
    · exact (LS.InRound.hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j)).mulX (i, j) (by total_degree)

private theorem lsDerivable_php_hole_single {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {m n : ℕ} (hnm : n < m) (j : Fin n) :
    LS.DerivableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
        Set (MvPolynomial (Fin m × Fin n) R))
      (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R)) (3 * m ^ 2 + 3 * m + 5) := by
  rw [← php_hole_identity j]
  refine derivableInSize_mono ?_ (derivableInSize_add (derivableInSize_add (s₂ := 1)
    (derivableInSize_sum (B := 2) _ _ fun ⟨i, i'⟩ _ => ?_) ?_)
    (derivableInSize_sum (B := 2) _ _ fun i _ =>
      derivableInSize_rule_unary (.smul (sub_nonneg.2 <| by
        simpa using Nat.mono_cast (α := R) (Nat.succ_le_of_lt (lt_of_le_of_lt j.pos hnm))) _)
        (derivableInSize_rule_nil (.boolPos rfl (i, j)))))
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · split_ifs with hii'
    · exact derivableInSize_mono (by omega) derivableInSize_zero
    · exact derivableInSize_rule_unary (.mulX (i, j) (by total_degree))
        (derivableInSize_hyp (SOS.Psatz.holePoly_mem_cnfIneqs hii' j))
  · simpa only [C_1, one_mul] using derivableInSize_rule_nil (k := .lsPlus)
      (Γ := SOS.Psatz.cnfIneqs (CNF.pigeonhole m n))
      (LS.Rule.sq rfl (1 - ∑ i : Fin m, (X (i, j) : MvPolynomial (Fin m × Fin n) R))
        (zero_le_one (α := R)) (by total_degree))

/-- **Polynomial-size `LS_+` refutation of `PHP^m_n` (`m > n`):** `LS_+` refutes `PHP^m_n` in at
most `6 * (n + 1) * (m + 1) ^ 2` lines. -/
theorem pigeonhole_lsPlus_refutableInSize {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {m n : ℕ} (hnm : n < m) :
    LS.RefutableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole m n) :
      Set (MvPolynomial (Fin m × Fin n) R)) (6 * (n + 1) * (m + 1) ^ 2) := by
  rw [LS.RefutableInSize, ← php_combine_identity (R := R) hnm]
  refine derivableInSize_mono ?_ (derivableInSize_add (derivableInSize_add
    (derivableInSize_sum (B := 1) _ _ fun i _ =>
      derivableInSize_hyp (SOS.Psatz.pigeonPoly_mem_cnfIneqs i))
    (derivableInSize_sum (B := 3 * m ^ 2 + 3 * m + 5) _ _ fun j _ =>
      lsDerivable_php_hole_single hnm j))
    (derivableInSize_rule_nil (.const (Nat.cast_nonneg _))))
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
    (fun i hi => Finset.mem_filter.2 ⟨mem_univ _, i, (Option.some_get _).symm⟩)
    (fun _ hi₁ _ hi₂ heq =>
      M.inj (heq ▸ (Option.some_get (Finset.mem_filter.1 hi₁).2).symm)
        (Option.some_get (Finset.mem_filter.1 hi₂).2).symm)
    fun j hj => let ⟨i, hi⟩ := (Finset.mem_filter.1 hj).2
      ⟨i, Finset.mem_filter.2 ⟨mem_univ _, by simp [hi]⟩,
        Option.some.inj (by simpa using hi)⟩).symm

private theorem card_freeHoles {n : ℕ} (M : PartialMatching n) :
    #M.freeHoles = n - M.size := by
  rw [freeHoles, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, M.card_matchedHoles_eq_size]

private theorem mem_freeHoles_iff {n : ℕ} (M : PartialMatching n) (j : Fin n) :
    j ∈ M.freeHoles ↔ j ∉ M.matchedHoles := by
  simp [freeHoles]

private def extend {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1)) (j : Fin n)
    (hj : j ∉ M.matchedHoles) : PartialMatching n where
  hole i' := if i' = i then some j else M.hole i'
  inj := by
    intro i₁ i₂ j₀ h1 h2
    split_ifs at h1 h2 with hi1 hi2 hi2
    · exact hi1.trans hi2.symm
    · exact False.elim (hj (Finset.mem_filter.2 ⟨mem_univ _, i₂, Option.some.inj h1 ▸ h2⟩))
    · exact False.elim (hj (Finset.mem_filter.2 ⟨mem_univ _, i₁, Option.some.inj h2 ▸ h1⟩))
    · exact M.inj h1 h2

private def extendFree {n : ℕ} (M : PartialMatching n) (i : Fin (n + 1))
    (j : M.freeHoles) : PartialMatching n :=
  M.extend i j.val ((M.mem_freeHoles_iff j.val).1 j.property)

private theorem size_extend {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hj).size = M.size + 1 := by
  have hpi : (M.extend i j hj).matchedPigeons = insert i M.matchedPigeons := by
    ext i'
    simp only [matchedPigeons, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hii : i' = i <;> simp [extend, hii, hi]
  rw [size, hpi, Finset.card_insert_of_notMem (by simp [matchedPigeons, hi]), size]

private theorem matchedHoles_extend {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) :
    (M.extend i j hj).matchedHoles = insert j M.matchedHoles := by
  ext j₀
  simp only [matchedHoles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  simp only [extend]
  refine ⟨fun ⟨_, _⟩ => by grind, fun h =>
    h.elim (fun h => ⟨i, by simp [h]⟩) fun ⟨i', _⟩ => ⟨i', by grind⟩⟩

private theorem extend_matched_iff {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    (M.extend i j hj).hole v.1 = some v.2 ↔ v = (i, j) ∨ M.hole v.1 = some v.2 := by
  rcases eq_or_ne v.1 i with hvi | hvi
  · simp [extend, hvi, hi, Prod.ext_iff, eq_comm]
  · simp [extend, hvi, Prod.ext_iff]

private theorem extend_isFree_iff {n : ℕ} (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    (M.extend i j hj).IsFree v ↔ M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j := by
  simp only [IsFree, M.matchedHoles_extend hi hj, Finset.mem_insert, not_or]
  simp only [extend]
  grind

open scoped Classical in
private noncomputable def matchVal {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) : R :=
  if M.hole u.1 = some u.2 then 1
  else if M.IsFree u then 1 / ((n - M.size : ℕ) : R)
  else 0

open scoped Classical in
private noncomputable def matchPairVal {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) : R :=
  if u = v then matchVal M u
  else if M.hole u.1 = some u.2 then matchVal M v
  else if M.hole v.1 = some v.2 then matchVal M u
  else if M.IsFree u ∧ M.IsFree v ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 then
    1 / (((n - M.size : ℕ) : R) * ((n - M.size - 1 : ℕ) : R))
  else 0

open scoped Classical in
private theorem matchVal_extend {n : ℕ} {R : Type*} [Semifield R] (M : PartialMatching n)
    {i : Fin (n + 1)} {j : Fin n} (hi : M.hole i = none) (hj : j ∉ M.matchedHoles)
    (v : Fin (n + 1) × Fin n) :
    matchVal (R := R) (M.extend i j hj) v =
      if v = (i, j) ∨ M.hole v.1 = some v.2 then 1
      else if M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j then 1 / ((n - M.size - 1 : ℕ) : R)
      else 0 := by
  classical
  simp only [matchVal, M.extend_matched_iff hi hj, M.extend_isFree_iff hi hj,
    M.size_extend hi hj, Nat.sub_add_eq]

private theorem matchPairVal_symm {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) (u v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u v = matchPairVal (R := R) M v u := by
  classical
  grind [matchPairVal, matchVal]

private theorem matchPairVal_diag {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u u = matchVal (R := R) M u := by
  simp [matchPairVal]

private theorem matchPairVal_of_not_isFree {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) {u : Fin (n + 1) × Fin n} (hfree : ¬ M.IsFree u)
    (v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M u v = matchVal M u * matchVal M v := by
  classical
  by_cases hm : M.hole u.1 = some u.2
  · rcases eq_or_ne u v with rfl | huv <;> simp [matchPairVal, matchVal, *]
  · have hm0 : matchVal (R := R) M u = 0 := by simp [matchVal, hm, hfree]
    rw [hm0, zero_mul]
    rcases eq_or_ne u v with rfl | huv
    · rw [matchPairVal_diag, hm0]
    · simp only [matchPairVal, huv, hm, hfree, false_and, ↓reduceIte]
      split_ifs <;> simp [hm0]

private theorem matchVal_nonneg {n : ℕ} {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    0 ≤ matchVal (R := R) M u := by
  classical
  unfold matchVal
  split_ifs <;> positivity

private theorem matchVal_le_one {n : ℕ} {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (u : Fin (n + 1) × Fin n) :
    matchVal (R := R) M u ≤ 1 := by
  classical
  unfold matchVal
  split_ifs <;> try exact zero_le_one
  · exact le_rfl
  · exact (Nat.eq_zero_or_pos (n - M.size)).elim (fun h => by simp [h])
      fun h => div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

private theorem matchVal_pigeon_sum {n : ℕ} {R : Type*} [Semifield R] [CharZero R]
    (M : PartialMatching n) (hM : M.size < n) (i : Fin (n + 1)) :
    ∑ j : Fin n, matchVal (R := R) M (i, j) = 1 := by
  classical
  cases hhi : M.hole i with
  | some j₀ =>
    rw [Finset.sum_eq_single j₀ (fun _ _ hj => by simp [matchVal, IsFree, hhi, hj.symm])
      (fun h => absurd (mem_univ j₀) h)]
    simp [matchVal, hhi]
  | none =>
    have hfree (j : Fin n) : matchVal (R := R) M (i, j) =
        if j ∈ M.freeHoles then 1 / ((n - M.size : ℕ) : R) else 0 := by
      by_cases hj : j ∈ M.matchedHoles <;> simp [matchVal, IsFree, hhi, mem_freeHoles_iff, hj]
    simp [hfree, M.card_freeHoles,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := R).2 (by omega : n - M.size ≠ 0))]

private theorem matchVal_hole_pair_le_one {n : ℕ} {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 2 ≤ n)
    {i i' : Fin (n + 1)} (hii' : i ≠ i') (j : Fin n) :
    matchVal (R := R) M (i, j) + matchVal M (i', j) ≤ 1 := by
  classical
  by_cases hj : j ∈ M.matchedHoles
  · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 hj).2
    have hzero (x : Fin (n + 1)) (hx : x ≠ i₀) : matchVal (R := R) M (x, j) = 0 := by
      simp [matchVal, IsFree, show M.hole x ≠ some j from fun h => hx (M.inj h hi₀), hj]
    by_cases hi : i = i₀
    · simpa [hzero i' (hi ▸ hii'.symm)] using matchVal_le_one M (i, j)
    · simpa [hzero i hi] using matchVal_le_one M (i', j)
  · have hbound (x : Fin (n + 1)) : matchVal (R := R) M (x, j) ≤ 1 / 2 := by
      unfold matchVal
      split_ifs with h1 _
      · exact absurd (Finset.mem_filter.2 ⟨mem_univ _, x, h1⟩) hj
      · exact one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ n - M.size))
      · positivity
    exact (add_le_add (hbound i) (hbound i')).trans_eq (add_halves 1)

private theorem matchPairVal_eq_mul_extend {n : ℕ} {R : Type*} [Semifield R]
    (M : PartialMatching n) {i : Fin (n + 1)} {j : Fin n}
    (hi : M.hole i = none) (hj : j ∉ M.matchedHoles) (v : Fin (n + 1) × Fin n) :
    matchPairVal (R := R) M (i, j) v =
      matchVal M (i, j) * matchVal (M.extend i j hj) v := by
  classical
  rw [matchPairVal, show matchVal (R := R) M (i, j) = 1 / ((n - M.size : ℕ) : R) by
    simp [matchVal, IsFree, hi, hj], matchVal_extend M hi]
  by_cases hv : v = (i, j)
  · simp [hv]
  · by_cases hvm : M.hole v.1 = some v.2
    · simp [hv, Ne.symm hv, hi, hvm]
    · simp only [hv, Ne.symm hv, hi, reduceCtorEq, hvm, false_or, ↓reduceIte,
        show (M.IsFree (i, j) ∧ M.IsFree v ∧ i ≠ v.1 ∧ j ≠ v.2) ↔
          (M.IsFree v ∧ v.1 ≠ i ∧ v.2 ≠ j) by grind [IsFree]]
      split_ifs <;> simp [mul_comm]

private theorem sum_extendFree_matchVal {n : ℕ} {R : Type*} [Semifield R] [CharZero R]
    (M : PartialMatching n) (hM : M.size + 2 ≤ n)
    {i : Fin (n + 1)} (hi : M.hole i = none) (v : Fin (n + 1) × Fin n) :
    ∑ j' ∈ M.freeHoles.attach, matchVal (R := R) (M.extendFree i j') v =
      ((n - M.size : ℕ) : R) * matchVal M v := by
  classical
  simp only [extendFree, matchVal_extend M hi]
  by_cases hvm : M.hole v.1 = some v.2
  · simp [matchVal, hvm, M.card_freeHoles]
  · by_cases hvf : M.IsFree v
    · let vSub : M.freeHoles := ⟨v.2, (M.mem_freeHoles_iff v.2).2 hvf.2⟩
      rw [show matchVal (R := R) M v = 1 / ((n - M.size : ℕ) : R) by simp [matchVal, hvm, hvf],
        mul_one_div, div_self (Nat.cast_ne_zero (R := R).2 (by omega : n - M.size ≠ 0))]
      rcases eq_or_ne v.1 i with hvi | hvi
      · rw [Finset.sum_eq_single vSub
          (fun _ _ hj' => by simp [Prod.ext_iff, (Subtype.coe_ne_coe.2 hj').symm, hi, hvi, vSub])
          (fun h => absurd (Finset.mem_attach _ vSub) h)]
        simp [Prod.ext_iff, hvi, vSub]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ vSub),
          Finset.sum_congr (g := fun _ => 1 / ((n - M.size - 1 : ℕ) : R)) rfl fun j' hj' => by
            simp [Prod.ext_iff, hvi, hvm, hvf,
              (Subtype.coe_ne_coe.2 (Finset.ne_of_mem_erase hj')).symm, vSub]]
        simp [Prod.ext_iff, hvi, hvm, vSub, Finset.card_erase_of_mem (Finset.mem_attach _ _),
          M.card_freeHoles,
          mul_inv_cancel₀ (Nat.cast_ne_zero (R := R).2 (by omega : n - M.size - 1 ≠ 0))]
    · rw [show matchVal (R := R) M v = 0 by simp [matchVal, hvm, hvf], mul_zero]
      exact Finset.sum_eq_zero fun j' _ => by
        simp [show v ≠ (i, j'.val) from
            fun h => hvf (h ▸ ⟨hi, (M.mem_freeHoles_iff j'.val).1 j'.property⟩),
          hvm, hvf]

private theorem pigeonhole_ls_invariant_hyp {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : PartialMatching n) (hM : M.size + 2 ≤ n) :
    ∀ p ∈ (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)), 0 ≤ eval (matchVal (R := R) M) p := by
  rw [SOS.Psatz.forall_mem_cnfIneqs_iff]
  refine ⟨fun c hc => ?_, fun v => by simpa using matchVal_nonneg M v,
    fun v => by simpa [sub_nonneg] using matchVal_le_one M v⟩
  rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · simp [SOS.Psatz.toPoly_toIneq_pigeonClause, matchVal_pigeon_sum M (by omega) i]
  · simpa [SOS.Psatz.toPoly_toIneq_holeClause hii'.ne, sub_sub, sub_nonneg] using
      matchVal_hole_pair_le_one (R := R) M hM hii'.ne j

private theorem pigeonhole_ls_invariant_mulX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {u : Fin (n + 1) × Fin n} {q : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hqdeg : q.totalDegree ≤ 1)
    (ih : ∀ M : PartialMatching n, M.size + r ≤ n - 2 → 0 ≤ eval (matchVal (R := R) M) q)
    {M : PartialMatching n} (hM : M.size + (r + 1) ≤ n - 2) :
    0 ≤ evalDegTwo (matchVal (R := R) M) (matchPairVal_symm M) (X u * q) := by
  classical
  rcases u with ⟨i, j⟩
  by_cases hfree : M.IsFree (i, j)
  · rw [evalDegTwo_X_mul_eq_mul_eval _ _ (matchPairVal_symm M) (i, j) rfl
      (matchPairVal_eq_mul_extend M hfree.1 hfree.2) hqdeg]
    exact mul_nonneg (matchVal_nonneg M _)
      (ih _ (M.size_extend hfree.1 hfree.2 ▸ Nat.add_right_comm M.size 1 r ▸ hM))
  · rw [evalDegTwo_X_mul_eq_mul_eval _ _ (matchPairVal_symm M) (i, j) rfl
      (matchPairVal_of_not_isFree M hfree) hqdeg]
    exact mul_nonneg (matchVal_nonneg M _) (ih M (by omega))

private theorem pigeonhole_ls_invariant_mulOneSubX {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {u : Fin (n + 1) × Fin n}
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
      simp [H, matchVal, hfree.1, hfree, hH_pos.ne']
    have hcardS : H * (1 - matchVal (R := R) M (i, j)) = ∑ _j' ∈ S, (1 : R) := by
      simp [S, H, mul_sub, hHm, Finset.card_erase_of_mem (Finset.mem_attach _ _),
        M.card_freeHoles, Nat.cast_sub (by omega : 1 ≤ n - M.size)]
    have hrow (v) : H * (matchVal (R := R) M v - matchPairVal M (i, j) v) =
        ∑ j' ∈ S, (1 : R) * matchVal (M.extendFree i j') v := by
      rw [mul_sub, matchPairVal_eq_mul_extend M hfree.1 hfree.2, ← mul_assoc, hHm, one_mul,
        ← sum_extendFree_matchVal M (by omega) hfree.1 v,
        ← Finset.add_sum_erase _ _ (Finset.mem_attach _ jSub)]
      simp [S, extendFree, jSub]
    refine nonneg_of_mul_nonneg_right ?_ hH_pos
    rw [evalDegTwo_mul_one_sub_X_mul_eq_sum_eval S (fun _ => (1 : R)) (matchVal M)
      (fun j' => matchVal (M.extendFree i j')) (matchPairVal_symm M) (i, j) hcardS hrow hqdeg]
    exact Finset.sum_nonneg fun j' _ => by
      simpa only [one_mul] using ih (M.extendFree i j')
        (M.size_extend hfree.1 ((M.mem_freeHoles_iff j'.val).1 j'.property) ▸
          Nat.add_right_comm M.size 1 r ▸ hM)
  · rw [evalDegTwo_one_sub_X_mul_eq_mul_eval (matchVal M) (matchVal M) (matchPairVal_symm M) (i, j)
      rfl (fun v => by rw [matchPairVal_of_not_isFree M hfree, sub_mul, one_mul]) hqdeg]
    exact mul_nonneg (sub_nonneg.2 (matchVal_le_one M (i, j))) (ih M (by omega))

end PartialMatching

/-- **Lower bound (`LS` rank ≥ `n - 1` on `PHP^{n+1}_n`)** [GrigorievHirschPasechnik2002]: for
every `n ≥ 2` and every field `R` with a strict order (e.g. `ℝ`, `ℚ`), `LS` requires rank at least
`n - 1` to refute `PHP^{n+1}_n`, even though `LS_+` refutes it in round `1`
(`pigeonhole_inRound_lsPlus_one`). -/
theorem pigeonhole_ls_rank_ge {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} (hr : r < n - 1) :
    ¬ LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
      Set (MvPolynomial (Fin (n + 1) × Fin n) R)) r (-1) := by
  let M₀ : PartialMatching n := ⟨fun _ => none, fun h => by cases h⟩
  have hM0 : M₀.size = 0 := by simp [PartialMatching.size, PartialMatching.matchedPigeons, M₀]
  refine not_inRound_neg_one_of_evalDegTwo (P := fun k M => M.size + k ≤ n - 2)
    (inRound_evalDegTwo_nonneg (k := .ls)
      (Γ := (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
        Set (MvPolynomial (Fin (n + 1) × Fin n) R)))
      (fun k (M : PartialMatching n) => M.size + k ≤ n - 2)
      PartialMatching.matchVal PartialMatching.matchPairVal_symm
      PartialMatching.matchVal_nonneg PartialMatching.matchVal_le_one
      PartialMatching.matchPairVal_diag (cnfIneqs_totalDegree_le_one _) Nat.le_of_succ_le
      (fun {M _} h0 hp => PartialMatching.pigeonhole_ls_invariant_hyp M (by omega) _ hp)
      (fun hk => by cases hk)
      (fun {_ _} _ {_} hq hM ih => PartialMatching.pigeonhole_ls_invariant_mulX hq ih hM)
      (fun {_ _} _ {_} hq hM ih => PartialMatching.pigeonhole_ls_invariant_mulOneSubX hq ih hM))
    (s := M₀) (by omega)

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
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (hf.comp (by fun_prop : Cslib.PolynomiallyBounded g)).eventually_lt_two_pow
  have hpow := CNF.two_pow_le_of_refutableInSize_pigeonhole <| hsim (24 * m) (g m) <| by
    simpa [g] using pigeonhole_lsPlus_refutableInSize (R := ℝ) (m := 24 * m + 1) (n := 24 * m)
      (by omega)
  rw [Nat.mul_div_cancel_left _ (by omega)] at hpow
  exact (hm m le_rfl).not_ge hpow

end Cslib.Logic.PL
