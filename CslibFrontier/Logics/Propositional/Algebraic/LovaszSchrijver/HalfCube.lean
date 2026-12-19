/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Internal
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `LS` / `LS_+` Rank `n` on the Half-Cube Corner System and `boxLift ⊊ LS`

Establishes exact Lovász–Schrijver (`LS` and `LS_+`) rank `n` on the Chvátal–Cook–Hartmann
half-cube corner system `halfCubeCornerSysPolys n` [LovaszSchrijver1991],
[ChvatalCookHartmann1989], together with the total separation `boxLift ⊊ LS`.
-/

public section

open MvPolynomial Finset Cslib.Logic.PL.LS.Internal

namespace Cslib.Logic.PL

/-- The polynomial image `Ineq.toPoly '' CuttingPlanes.halfCubeCornerSys n` of the
Chvátal–Cook–Hartmann half-cube corner system on `n` variables over `R` [ChvatalCookHartmann1989]:
every Boolean corner `a ∈ {0, 1}^n` is cut away, while `x = (1/2, ..., 1/2)` satisfies every
inequality. -/
@[expose] noncomputable def halfCubeCornerSysPolys (n : ℕ) {R : Type*} [CommRing R] :
    Set (MvPolynomial (Fin n) R) :=
  Ineq.toPoly (R := R) '' (CuttingPlanes.halfCubeCornerSys n : Set (Ineq (Fin n)))

private theorem toPoly_cornerIneq {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → Bool) :
    (CuttingPlanes.cornerIneq a).toPoly (R := R) =
      2 * (∑ i : Fin n, (bif a i then 1 - X i else X i)) - 1 := by
  have heq : CuttingPlanes.cornerIneq a =
      (∑ i : Fin n, 2 • (if a i then Ineq.leOne i else Ineq.nonneg i)) + Ineq.contra := by
    ext i
    · simp only [CuttingPlanes.coeff_cornerIneq, Ineq.coeff_add, Ineq.coeff_contra, add_zero,
        Ineq.coeff_sum, sum_apply, Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hji => by cases a j <;> simp [hji.symm])
        (fun h => absurd (mem_univ i) h)]
      cases a i <;> simp
    · simp only [CuttingPlanes.bound_cornerIneq, Ineq.bound_add, Ineq.bound_contra,
        Ineq.bound_sum, Ineq.bound_nsmul, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
      have hterm : ∑ j : Fin n, (2 : ℤ) * (if a j then Ineq.leOne j else Ineq.nonneg j).bound =
          -(∑ j : Fin n, 2 * (a j).toInt) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by cases a j <;> simp [Bool.toInt]
      linarith
  rw [heq, Ineq.toPoly_add, Ineq.toPoly_contra, Ineq.toPoly_sum, Finset.mul_sum, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_nsmul, Ineq.toPoly_add]
  cases a i <;> simp <;> ring

private noncomputable def prefixCornerPoly {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) : MvPolynomial (Fin n) R :=
  2 * (∑ i : Fin n, if i.val < k then (bif a i then 1 - X i else X i) else 0) - 1

private theorem prefixCornerPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) : (prefixCornerPoly (R := R) a k).totalDegree ≤ 1 := by
  total_degree [prefixCornerPoly, (map_ofNat (C : R →+* MvPolynomial (Fin n) R) 2).symm]
  cases a _ <;> simp only [Bool.cond_true, Bool.cond_false] <;> total_degree

private theorem prefixCornerPoly_step_identity {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) {k : ℕ} (hk : k < n) :
    let u : Fin n := ⟨k, hk⟩
    (1 - X u) * prefixCornerPoly (R := R) (Function.update a u false) (k + 1) +
      X u * prefixCornerPoly (R := R) (Function.update a u true) (k + 1) +
      C (4 : R) * (X u ^ 2 - X u) = prefixCornerPoly a k := by
  intro u
  have hupd (b : Bool) :
      prefixCornerPoly (R := R) (Function.update a u b) (k + 1) =
        prefixCornerPoly a k + 2 * (bif b then 1 - X u else X u) := by
    have hcongr (i : Fin n) :
        (if i.val < k + 1 then (bif Function.update a u b i then 1 - X i else X i)
          else (0 : MvPolynomial (Fin n) R)) =
          (if i.val < k then (bif a i then 1 - X i else X i) else 0) +
            if i = u then (bif b then 1 - X u else X u) else 0 := by
      rcases eq_or_ne i u with rfl | hne
      · simp [u]
      · have hlt : (i.val < k + 1) ↔ (i.val < k) := by
          have : i.val ≠ k := fun h => hne (Fin.ext h)
          omega
        simp [hlt, hne]
    simp only [prefixCornerPoly, hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hupd false, hupd true, map_ofNat]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

private theorem prefixCornerPoly_inRound {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) :
    ∀ r ≤ n, ∀ a : Fin n → Bool,
      LS.InRound k (halfCubeCornerSysPolys (R := R) n) r (prefixCornerPoly a (n - r))
  | 0, _, a => by
    rw [Nat.sub_zero, show prefixCornerPoly (R := R) a n = (CuttingPlanes.cornerIneq a).toPoly by
      rw [toPoly_cornerIneq]
      simp [prefixCornerPoly]]
    exact LS.InRound.hyp
      ⟨CuttingPlanes.cornerIneq a, CuttingPlanes.mem_halfCubeCornerSys_iff.2 ⟨a, rfl⟩, rfl⟩
  | r + 1, hr, a => by
    have hlt : n - (r + 1) < n := by omega
    let u : Fin n := ⟨n - (r + 1), hlt⟩
    have hrew : n - r = n - (r + 1) + 1 := by omega
    have ht0 := (hrew ▸ prefixCornerPoly_inRound (R := R) hk r (by omega)
      (Function.update a u false)).mulOneSubX u (prefixCornerPoly_totalDegree_le _ _)
    have ht1 := (hrew ▸ prefixCornerPoly_inRound (R := R) hk r (by omega)
      (Function.update a u true)).mulX u (prefixCornerPoly_totalDegree_le _ _)
    have hb : LS.InRound k (halfCubeCornerSysPolys (R := R) n) (r + 1)
        (C (4 : R) * (X u ^ 2 - X u)) :=
      ((LS.InRound.boolPos (R := R) hk u).smul (by norm_num : (0 : R) ≤ 4)).mono_round
        (Nat.zero_le _)
    have hcomb := (ht0.add ht1).add hb
    rwa [prefixCornerPoly_step_identity a hlt] at hcomb

/-- **Upper bound (`LS` and `LS_+` rank ≤ `n`):** over every strictly ordered commutative ring `R`,
the half-cube corner system on `n` variables is refuted in round `n` for every variant `k` with
Boolean diagonal axioms (`LS`, `LS_+`). -/
theorem halfCubeCornerSysPolys_inRound {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) (n : ℕ) :
    LS.InRound k (halfCubeCornerSysPolys (R := R) n) n (-1) := by
  simpa [prefixCornerPoly] using prefixCornerPoly_inRound (R := R) hk n le_rfl (fun _ => false)

private theorem cornerIneq_toPoly_nonneg_of_exists_half {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) (a : Fin n → Bool) (y : Fin n → R)
    (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2) (hhalf : ∃ i₀ : Fin n, y i₀ = 1 / 2) :
    0 ≤ eval y ((CuttingPlanes.cornerIneq a).toPoly (R := R)) := by
  rw [toPoly_cornerIneq]
  obtain ⟨i₀, hi₀⟩ := hhalf
  have hterm_nn (i : Fin n) : 0 ≤ eval y (bif a i then 1 - X i else X i) := by
    rcases a i with _ | _ <;> rcases hy i with h | h | h
    all_goals simp [h]
    norm_num
  have hterm_i₀ : (1 / 2 : R) ≤ eval y (bif a i₀ then 1 - X i₀ else X i₀) := by
    rcases a i₀ with _ | _
    · simp [hi₀]
    · simp only [Bool.cond_true, map_sub, map_one, eval_X, hi₀]
      norm_num
  have hsum := hterm_i₀.trans (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
  simp only [map_sub, map_mul, map_ofNat, map_sum, map_one]
  linarith

private noncomputable def halfDiag {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (u v : Fin n) : R :=
  if u = v then y u else y u * y v

private theorem halfDiag_symm {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (u v : Fin n) :
    halfDiag y u v = halfDiag y v u := by
  rcases eq_or_ne u v with rfl | h
  · rfl
  · simp [halfDiag, h, Ne.symm h, mul_comm]

private theorem evalDegTwo_halfDiag_sq {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    {s : MvPolynomial (Fin n) R} (hs : s.totalDegree ≤ 1) :
    evalDegTwo y (halfDiag_symm y) (s ^ 2) = (eval y s) ^ 2 +
      ∑ v : Fin n, (s.coeff (Finsupp.single v 1)) ^ 2 * y v * (1 - y v) := by
  let c₀ := s.coeff 0
  let c : Fin n → R := fun v => s.coeff (Finsupp.single v 1)
  have hsq_exp : s ^ 2 = C (c₀ ^ 2) + ∑ v : Fin n, C (2 * c₀ * c v) * X v +
      ∑ u : Fin n, ∑ v : Fin n, C (c u * c v) * (X u * X v) := by
    conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hs]
    sum_ring [map_mul, map_pow, map_ofNat]
  have hdiag_term (u v : Fin n) :
      c u * c v * halfDiag y u v =
        c u * y u * (c v * y v) + if u = v then c u ^ 2 * y u * (1 - y u) else 0 := by
    by_cases h : u = v
    · subst h
      simp only [halfDiag, ↓reduceIte]
      ring
    · simp only [halfDiag, h, ↓reduceIte]
      ring
  have hdiag_split : ∑ u : Fin n, ∑ v : Fin n, c u * c v * halfDiag y u v =
      (∑ v : Fin n, c v * y v) ^ 2 + ∑ v : Fin n, c v ^ 2 * y v * (1 - y v) := by
    simp only [hdiag_term, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    sum_ring
  rw [MvPolynomial.eval_eq_affine_of_totalDegree_le_one hs y, add_sq, hsq_exp]
  simp only [map_add, map_sum, evalDegTwo_C, evalDegTwo_C_mul, evalDegTwo_X, evalDegTwo_X_mul_X]
  sum_ring [hdiag_split]

private structure HalfState (n : ℕ) (R : Type*) [Field R] where
  y : Fin n → R
  vals : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = 1 / 2

private def HalfState.updateBool {n : ℕ} {R : Type*} [Field R] (s : HalfState n R)
    (v : Fin n) {val : R} (hval : val = 0 ∨ val = 1) : HalfState n R where
  y := Function.update s.y v val
  vals i := by
    rcases eq_or_ne i v with rfl | hne
    · rcases hval with rfl | rfl <;> simp
    · simpa [hne] using s.vals i

private theorem HalfState.card_updateBool {n r : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq R] (s : HalfState n R)
    (hcard : r + 1 < #(Finset.univ.filter fun i => s.y i = 1 / 2))
    (v : Fin n) {val : R} (hval : val = 0 ∨ val = 1) :
    r < #(Finset.univ.filter fun i => (s.updateBool v hval).y i = 1 / 2) := by
  have hne : val ≠ (1 / 2 : R) := by rcases hval with rfl | rfl <;> norm_num
  change r < #(Finset.univ.filter fun i => Function.update s.y v val i = 1 / 2)
  rw [Finset.filter_apply_update_of_neg _ (fun _ x => x = 1 / 2) _ _ hne]
  have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun i => s.y i = 1 / 2) (a := v)
  omega

private theorem HalfState.mul_step_nonneg {n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq R] (s : HalfState n R)
    (hs : k + 1 < #(Finset.univ.filter fun i => s.y i = 1 / 2)) (v : Fin n)
    {q : MvPolynomial (Fin n) R}
    (ih : ∀ s' : HalfState n R, k < #(Finset.univ.filter fun i => s'.y i = 1 / 2) → 0 ≤ eval s'.y q)
    {val : R} (hval : val = 0 ∨ val = 1) {coeff : R} (hcoeff : 0 ≤ coeff)
    (hzero : s.y v ≠ val → s.y v ≠ 1 / 2 → coeff = 0) :
    0 ≤ coeff * eval (Function.update s.y v val) q := by
  by_cases h1 : s.y v = val
  · rw [show Function.update s.y v val = s.y by simp [h1]]
    exact mul_nonneg hcoeff (ih s (Nat.lt_of_succ_lt hs))
  · by_cases h2 : s.y v = 1 / 2
    · exact mul_nonneg hcoeff (ih (s.updateBool v hval) (s.card_updateBool hs v hval))
    · rw [hzero h1 h2, zero_mul]

private theorem halfDiag_row {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (v i : Fin n) :
    halfDiag y v i = y v * Function.update y v 1 i ∧
      y i - halfDiag y v i = (1 - y v) * Function.update y v 0 i := by
  rcases eq_or_ne i v with rfl | hne
  · simp [halfDiag]
  · refine ⟨by simp [halfDiag, Ne.symm hne, hne], ?_⟩
    simp only [halfDiag, Ne.symm hne, ↓reduceIte, Function.update_of_ne hne]
    ring

private theorem halfCubeCornerSysPolys_lsPlus_rank_gt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) {r : ℕ} (hr : r < n) :
    ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := R) n) r (-1) := by
  classical
  let P : ℕ → HalfState n R → Prop := fun k s =>
    k < #(Finset.univ.filter fun i => s.y i = 1 / 2)
  have h01 (s : HalfState n R) (i : Fin n) : 0 ≤ s.y i ∧ s.y i ≤ 1 := by
    rcases s.vals i with h | h | h <;> simp [h]
    norm_num
  refine not_inRound_neg_one_of_evalDegTwo
    (inRound_evalDegTwo_nonneg (k := .lsPlus) (Γ := halfCubeCornerSysPolys (R := R) n)
      P (fun s => s.y) (fun s => halfDiag_symm s.y)
      (fun s i => (h01 s i).1) (fun s i => (h01 s i).2) (fun s i => by simp [halfDiag])
      (fun _ ⟨I, _, h⟩ => h ▸ Ineq.totalDegree_toPoly_le I)
      (fun h => Nat.lt_of_succ_lt h)
      (fun {s p} hs hp => by
        obtain ⟨I, hI, rfl⟩ := hp
        obtain ⟨a, rfl⟩ := CuttingPlanes.mem_halfCubeCornerSys_iff.1 hI
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hs
        exact cornerIneq_toPoly_nonneg_of_exists_half n a s.y s.vals
          ⟨i₀, (Finset.mem_filter.1 hi₀).2⟩)
      (fun _ s q hq => by
        rw [evalDegTwo_halfDiag_sq s.y hq]
        exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun v _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (h01 s v).1) (sub_nonneg.2 (h01 s v).2)))
      (fun {_ s} v {_} hq hs ih => by
        rw [evalDegTwo_X_mul_eq_mul_eval s.y _ (halfDiag_symm s.y) v rfl
          (fun i => (halfDiag_row s.y v i).1) hq]
        exact s.mul_step_nonneg hs v ih (Or.inr rfl) (h01 s v).1 fun _ _ => by
          rcases s.vals v with h | h | h <;> simp_all)
      (fun {_ s} v {_} hq hs ih => by
        rw [evalDegTwo_one_sub_X_mul_eq_mul_eval s.y _ (halfDiag_symm s.y) v rfl
          (fun i => (halfDiag_row s.y v i).2) hq]
        exact s.mul_step_nonneg hs v ih (Or.inl rfl) (sub_nonneg.2 (h01 s v).2) fun _ _ => by
          rcases s.vals v with h | h | h <;> simp_all))
    (s := ⟨fun _ => 1 / 2, fun _ => Or.inr (Or.inr rfl)⟩) (by simpa [P] using hr)

/-- **Exact `LS` and `LS_+` rank `n` on the half-cube corner system** [LovaszSchrijver1991],
[ChvatalCookHartmann1989]: over every strictly ordered field `R` (e.g. `ℚ`, `ℝ`), every variant `k`
with Boolean diagonal axioms (`LS`, `LS_+`) refutes `halfCubeCornerSysPolys n` in round `n` and in
no round `r < n`. -/
theorem halfCubeCornerSysPolys_rank_exact_n {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) (n : ℕ) :
    LS.InRound k (halfCubeCornerSysPolys (R := R) n) n (-1) ∧
      ∀ r < n, ¬ LS.InRound k (halfCubeCornerSysPolys (R := R) n) r (-1) :=
  ⟨halfCubeCornerSysPolys_inRound hk n, fun _ hr h =>
    halfCubeCornerSysPolys_lsPlus_rank_gt n hr (h.mono_variant (LS.Variant.le_lsPlus _))⟩

/-- **Total separation `boxLift ⊊ LS`:** for every `n ≥ 1` and every strictly ordered field `R`,
`halfCubeCornerSysPolys n` is refutable in `LS` (rank `n`) yet has **no** `boxLift` refutation of
any size, because `x = (1/2, ..., 1/2)` lies in `[0, 1]^n` and satisfies every corner inequality.
(Note that genuine `LS_0` (`N_0`) in [LovaszSchrijver1991] includes `xᵥ² = xᵥ` and refutes this
system in rank `n`.) -/
theorem halfCubeCornerSysPolys_not_refutable_boxLift {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ s, LS.RefutableInSize .boxLift (halfCubeCornerSysPolys (R := R) n) s := by
  rintro ⟨_, ls, hls, hneg, -⟩
  let y : Fin n → R := fun _ => 1 / 2
  have hnn := hls.eval_nonneg_of_box (x := y) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun f hf => by
      obtain ⟨I, hI, rfl⟩ := hf
      obtain ⟨a, rfl⟩ := CuttingPlanes.mem_halfCubeCornerSys_iff.1 hI
      exact cornerIneq_toPoly_nonneg_of_exists_half n a y (fun _ => Or.inr (Or.inr rfl))
        ⟨⟨0, by omega⟩, rfl⟩)
    (-1) hneg
  linarith [zero_lt_one (α := R), show (0 : R) ≤ -1 by simpa using hnn]

end Cslib.Logic.PL
