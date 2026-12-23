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
      rw [Finset.sum_eq_single_of_mem i (mem_univ i)
        fun j _ hji => by cases a j <;> simp [hji.symm]]
      cases a i <;> simp
    · simp only [CuttingPlanes.bound_cornerIneq, Ineq.bound_add, Ineq.bound_contra,
        Ineq.bound_sum, Ineq.bound_nsmul, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum,
        sub_eq_add_neg, add_comm (1 : ℤ), ← Finset.sum_neg_distrib]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => by cases a j <;> simp [Bool.toInt])
  rw [heq, Ineq.toPoly_add, Ineq.toPoly_contra, Ineq.toPoly_sum, Finset.mul_sum, ← sub_eq_add_neg]
  exact congrArg (· - 1) (Finset.sum_congr rfl fun i _ => by
    cases a i <;> simp [two_nsmul, Ineq.toPoly_add, two_mul])

private noncomputable def prefixCornerPoly {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) (hk : k ≤ n) : MvPolynomial (Fin n) R :=
  2 * (∑ i : Fin k,
    (bif a (Fin.castLE hk i) then 1 - X (Fin.castLE hk i) else X (Fin.castLE hk i))) - 1

private theorem prefixCornerPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (prefixCornerPoly (R := R) a k hk).totalDegree ≤ 1 := by
  total_degree [prefixCornerPoly, (map_ofNat (C : R →+* MvPolynomial (Fin n) R) 2).symm]
  cases a _ <;> simp only [Bool.cond_true, Bool.cond_false] <;> total_degree

private theorem prefixCornerPoly_step_identity {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → Bool) {k : ℕ} (hk : k < n) :
    let u : Fin n := ⟨k, hk⟩
    (1 - X u) * prefixCornerPoly (R := R) (Function.update a u false) (k + 1) hk +
      X u * prefixCornerPoly (R := R) (Function.update a u true) (k + 1) hk +
      C (4 : R) * (X u ^ 2 - X u) = prefixCornerPoly a k hk.le := by
  intro u
  have hupd (b : Bool) : prefixCornerPoly (R := R) (Function.update a u b) (k + 1) hk =
      prefixCornerPoly a k hk.le + 2 * (bif b then 1 - X u else X u) := by
    simp only [prefixCornerPoly, Fin.sum_univ_castSucc, Fin.castLE_castSucc,
      show Fin.castLE hk (Fin.last k) = u from rfl, Function.update_self]
    rw [Finset.sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.ne_of_lt i.isLt)]]
    ring
  rw [hupd false, hupd true, map_ofNat]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

private theorem prefixCornerPoly_inRound {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {v : LS.Variant} (hv : v.hasBool = true) :
    ∀ {r k : ℕ} (hkr : k + r = n) (a : Fin n → Bool),
      LS.InRound v (halfCubeCornerSysPolys (R := R) n) r
        (prefixCornerPoly a k (by omega))
  | 0, k, hkr, a => by
    rw [add_zero] at hkr
    subst hkr
    simpa only [prefixCornerPoly, Fin.castLE_rfl, id_eq, toPoly_cornerIneq] using
      LS.InRound.hyp (Γ := halfCubeCornerSysPolys (R := R) k)
        ⟨CuttingPlanes.cornerIneq a, CuttingPlanes.mem_halfCubeCornerSys_iff.2 ⟨a, rfl⟩, rfl⟩
  | r + 1, k, hkr, a =>
    let u : Fin n := ⟨k, by omega⟩
    let step (b) := prefixCornerPoly_inRound (R := R) hv (r := r) (k := k + 1) (by omega)
      (Function.update a u b)
    prefixCornerPoly_step_identity (R := R) a u.isLt ▸
      (((step false).mulOneSubX u (prefixCornerPoly_totalDegree_le _ _ _)).add
        ((step true).mulX u (prefixCornerPoly_totalDegree_le _ _ _))).add
        (((LS.InRound.boolPos (R := R) hv u).smul (by norm_num : (0 : R) ≤ 4)).mono_round
          (Nat.zero_le _))

/-- **Upper bound (`LS` and `LS_+` rank ≤ `n`):** over every strictly ordered commutative ring `R`,
the half-cube corner system on `n` variables is refuted in round `n` for every variant `k` with
Boolean diagonal axioms (`LS`, `LS_+`). -/
theorem halfCubeCornerSysPolys_inRound {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : LS.Variant} (hk : k.hasBool = true) (n : ℕ) :
    LS.InRound k (halfCubeCornerSysPolys (R := R) n) n (-1) := by
  simpa [prefixCornerPoly] using
    prefixCornerPoly_inRound (R := R) hk (r := n) (k := 0) (zero_add n) (fun _ => false)

private theorem eval_nonneg_halfCubeCornerSysPolys {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {y : Fin n → R} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1)
    (hhalf : ∃ i₀ : Fin n, y i₀ = 1 / 2) {p : MvPolynomial (Fin n) R}
    (hp : p ∈ halfCubeCornerSysPolys (R := R) n) : 0 ≤ eval y p := by
  obtain ⟨_, hI, rfl⟩ := hp
  obtain ⟨a, rfl⟩ := CuttingPlanes.mem_halfCubeCornerSys_iff.1 hI
  obtain ⟨i₀, hi₀⟩ := hhalf
  have hsum : (1 / 2 : R) ≤ ∑ i : Fin n, eval y (bif a i then 1 - X i else X i) :=
    (by cases a i₀ <;>
        simp only [Bool.cond_true, Bool.cond_false, map_sub, map_one, eval_X, hi₀] <;>
        norm_num : (1 / 2 : R) ≤ _).trans
      (Finset.single_le_sum (fun i _ => by cases a i <;> simp [sub_nonneg, h0, h1]) (mem_univ i₀))
  simp only [toPoly_cornerIneq, map_sub, map_mul, map_ofNat, map_sum, map_one]
  linarith

private noncomputable def halfDiag {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (u v : Fin n) : R :=
  if u = v then y u else y u * y v

private theorem halfDiag_symm {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (u v : Fin n) :
    halfDiag y u v = halfDiag y v u := by
  by_cases h : u = v <;> simp_all [halfDiag, eq_comm, mul_comm]

private theorem evalDegTwo_halfDiag_sq {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    {s : MvPolynomial (Fin n) R} (hs : s.totalDegree ≤ 1) :
    evalDegTwo y (halfDiag_symm y) (s ^ 2) = (eval y s) ^ 2 +
      ∑ v : Fin n, (s.coeff (Finsupp.single v 1)) ^ 2 * y v * (1 - y v) := by
  have hd (u v : Fin n) : halfDiag y u v = y u * y v + if u = v then y u * (1 - y u) else 0 := by
    unfold halfDiag
    split_ifs with h <;> [rw [h]; skip] <;> ring
  rw [MvPolynomial.eval_eq_affine_of_totalDegree_le_one hs y]
  conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hs, pow_two]
  simp only [add_mul, mul_add, sum_mul, mul_sum, mul_assoc, mul_left_comm (X _) (C _),
    mul_comm (X _) (C _), map_add, map_sum, evalDegTwo_C, evalDegTwo_C_mul, evalDegTwo_X,
    evalDegTwo_X_mul_X, hd, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  sum_ring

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

private theorem HalfState.mul_step_nonneg {n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq R] (s : HalfState n R) (b : Bool)
    (hs : k + 1 < #(univ.filter fun i => s.y i = 1 / 2)) (v : Fin n)
    {q : MvPolynomial (Fin n) R}
    (ih : ∀ s' : HalfState n R, k < #(univ.filter fun i => s'.y i = 1 / 2) → 0 ≤ eval s'.y q) :
    0 ≤ (if b then s.y v else 1 - s.y v) *
      eval (Function.update s.y v (if b then 1 else 0)) q := by
  rcases s.vals v with h | h | h
  · cases b <;>
      simp [h, show Function.update s.y v 0 = s.y by simp [h], ih s (Nat.lt_of_succ_lt hs)]
  · cases b <;>
      simp [h, show Function.update s.y v 1 = s.y by simp [h], ih s (Nat.lt_of_succ_lt hs)]
  · refine mul_nonneg (by cases b <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> norm_num)
      (ih (s.updateBool v (by cases b <;> simp)) ?_)
    rw [show (s.updateBool v _).y = Function.update s.y v _ from rfl,
      Finset.filter_apply_update_of_neg _ (fun _ x => x = 1 / 2) _ _ (by cases b <;> norm_num)]
    have := Finset.card_sub_one_le_card_erase (s := univ.filter fun i => s.y i = 1 / 2) (a := v)
    omega

private theorem halfDiag_row {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (v i : Fin n) :
    halfDiag y v i = y v * Function.update y v 1 i ∧
      y i - halfDiag y v i = (1 - y v) * Function.update y v 0 i := by
  rcases eq_or_ne i v with rfl | h
  · simp [halfDiag]
  · simp only [halfDiag, Ne.symm h, ↓reduceIte, Function.update_of_ne h, true_and]
    ring

private theorem halfCubeCornerSysPolys_lsPlus_rank_gt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) {r : ℕ} (hr : r < n) :
    ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := R) n) r (-1) := by
  classical
  let P : ℕ → HalfState n R → Prop := fun k s => k < #(univ.filter fun i => s.y i = 1 / 2)
  have h01 (s : HalfState n R) (i : Fin n) : 0 ≤ s.y i ∧ s.y i ≤ 1 := by
    rcases s.vals i with h | h | h <;> rw [h] <;> norm_num
  refine not_inRound_neg_one_of_evalDegTwo (P := P)
    (inRound_evalDegTwo_nonneg (k := .lsPlus) (Γ := halfCubeCornerSysPolys (R := R) n)
      P (·.y) (fun s => halfDiag_symm s.y) (fun s i => (h01 s i).1) (fun s i => (h01 s i).2)
      (fun _ _ => by simp [halfDiag]) (fun _ ⟨I, _, h⟩ => h ▸ Ineq.totalDegree_toPoly_le I)
      Nat.lt_of_succ_lt
      (fun {s _} hs hp => let ⟨i₀, hi₀⟩ := card_pos.1 hs
        eval_nonneg_halfCubeCornerSysPolys (fun i => (h01 s i).1) (fun i => (h01 s i).2)
          ⟨i₀, (mem_filter.1 hi₀).2⟩ hp)
      (fun _ s _ hq => evalDegTwo_halfDiag_sq s.y hq ▸ add_nonneg (sq_nonneg _)
        (sum_nonneg fun v _ => mul_nonneg (mul_nonneg (sq_nonneg _) (h01 s v).1)
          (sub_nonneg.2 (h01 s v).2)))
      (fun {_ s} v {_} hq hs ih => evalDegTwo_X_mul_eq_mul_eval s.y _ (halfDiag_symm s.y) v rfl
        (fun i => (halfDiag_row s.y v i).1) hq ▸ s.mul_step_nonneg true hs v ih)
      (fun {_ s} v {_} hq hs ih => evalDegTwo_one_sub_X_mul_eq_mul_eval s.y _
        (halfDiag_symm s.y) v rfl (fun i => (halfDiag_row s.y v i).2) hq ▸
        s.mul_step_nonneg false hs v ih))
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
    ¬ ∃ s, LS.RefutableInSize .boxLift (halfCubeCornerSysPolys (R := R) n) s :=
  fun ⟨_, _, hls, hneg, _⟩ => not_le.mpr (neg_lt_zero.mpr (zero_lt_one (α := R))) <| by
    simpa using hls.eval_nonneg_of_box (x := fun _ => (1 / 2 : R)) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => eval_nonneg_halfCubeCornerSysPolys (fun _ => by norm_num)
        (fun _ => by norm_num) ⟨⟨0, hn⟩, rfl⟩) (-1) hneg

end Cslib.Logic.PL
