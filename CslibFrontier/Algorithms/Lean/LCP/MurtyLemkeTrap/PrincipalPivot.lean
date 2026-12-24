/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap.Basic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Sparse

/-!
# Principal pivoting runners and Kostreva block-pivoting `n`-step contrast

Single-coordinate and simultaneous all-switches block principal pivoting runners for unit
upper-triangular matrices, together with their soundness theorems and Kostreva's (1978) exact
`n`-step termination on `murtyLCP α n`.

## Main definitions

* `Cslib.Algorithms.Lean.LCP.PrincipalOutcome`, `Cslib.Algorithms.Lean.LCP.upperPrincipalRun`,
  `Cslib.Algorithms.Lean.LCP.bardRule`, `Cslib.Algorithms.Lean.LCP.mostNegativeRule`,
  `Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun`.

## Main results

* `Cslib.Algorithms.Lean.LCP.upperPrincipalRun_sound`,
  `Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun_sound`,
  `Cslib.Algorithms.Lean.LCP.kostrevaBlockRun_exact`.

## References

* [K. G. Murty, *Computational complexity of complementary pivot methods*][Murty1978]
* [M. M. Kostreva, *Block pivot methods for solving the complementarity problem*][Kostreva1978]
-/

public section

namespace Cslib.Algorithms.Lean.LCP

open Finset Matrix Cslib.Algorithms.Lean.Simplex
open Cslib.ForMathlib.Nat (sum_injective_lt_two_pow)

/-! ### 1. Principal Pivoting Runners and Soundness -/

/-- Outcome of a fueled principal pivoting run on a complementary basis. -/
inductive PrincipalOutcome (n : ℕ) where
  /-- The algorithm reached a feasible complementary basis (all basic values nonnegative). -/
  | solved (basis : Fin n → Bool)
  /-- The pivoting rule returned `none` at an infeasible complementary basis. -/
  | stuck (basis : Fin n → Bool)
  /-- Fuel was exhausted before reaching a feasible complementary basis. -/
  | outOfFuel (basis : Fin n → Bool)
  deriving DecidableEq

/-- Single-coordinate principal pivoting runner for a unit upper-triangular matrix `M` with fuel
`f`: evaluates basic values via materialized backward substitution (`upperBasicValOfVec`), stops
with `.solved B` when all basic values are nonnegative, returns `.stuck B` if `rule` returns `none`
at an infeasible basis, and otherwise flips the coordinate chosen by `rule` in a materialized
`Vector Bool n`. -/
@[expose] def upperPrincipalRun {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (rule : (Fin n → K) → Option (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) : ℕ → PrincipalOutcome n
  | 0 =>
    have x : Vector K n := upperBasicValOfVec M q (Vector.ofFn B)
    if ∀ i : Fin n, 0 ≤ x[i] then .solved B else .outOfFuel B
  | f + 1 =>
    have bCur : Vector Bool n := Vector.ofFn B
    have x : Vector K n := upperBasicValOfVec M q bCur
    if ∀ i : Fin n, 0 ≤ x[i] then .solved B
    else match rule (fun i => x[i]) with
      | none => .stuck B
      | some j =>
        have bVec : Vector Bool n := bCur.set j.val (!bCur[j]) j.isLt
        upperPrincipalRun rule M q (fun i => bVec[i]) f

/-- Base step of `upperPrincipalRun` at fuel `0`. -/
theorem upperPrincipalRun_zero {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (rule : (Fin n → K) → Option (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) :
    upperPrincipalRun rule M q B 0 =
      if ∀ i : Fin n, 0 ≤ upperBasicVal M q B i then .solved B else .outOfFuel B :=
  rfl

/-- One-step unfolding of `upperPrincipalRun` in terms of `upperBasicVal` and `Function.update`. -/
theorem upperPrincipalRun_succ {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (rule : (Fin n → K) → Option (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) (f : ℕ) :
    upperPrincipalRun rule M q B (f + 1) =
      let x := upperBasicVal M q B
      if ∀ i : Fin n, 0 ≤ x i then .solved B
      else match rule x with
        | none => .stuck B
        | some j => upperPrincipalRun rule M q (Function.update B j (!B j)) f := by
  rw [upperPrincipalRun]
  dsimp only [upperBasicVal]
  split_ifs
  · rfl
  · cases rule (fun i => (upperBasicValOfVec M q (Vector.ofFn B))[i]) with
    | none => rfl
    | some j =>
      dsimp only
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Function.update_of_ne hij, show j.val ≠ i.val from fun h => hij (Fin.ext h.symm)]

private theorem upperRun_sound_of_step {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B' : Fin n → Bool} {run : (Fin n → Bool) → ℕ → PrincipalOutcome n}
    (hzero : ∀ B, run B 0 =
      if ∀ i : Fin n, 0 ≤ upperBasicVal M q B i then .solved B else .outOfFuel B)
    (hsucc : ∀ B f, run B (f + 1) = .solved B' →
      ((∀ i : Fin n, 0 ≤ upperBasicVal M q B i) ∧ B = B') ∨ ∃ B₁, run B₁ f = .solved B')
    {B : Fin n → Bool} {f : ℕ} (hrun : run B f = .solved B') :
    ∃ s : LCPSolution ⟨M, q⟩,
      s.w = compW B' (upperBasicVal M q B') ∧ s.z = compZ B' (upperBasicVal M q B') := by
  refine ⟨upperBasicSolution hdiag hupper q B' ?_, rfl, rfl⟩
  induction f generalizing B with
  | zero =>
    rw [hzero] at hrun
    split_ifs at hrun with hfeas
    cases hrun
    exact hfeas
  | succ f ih =>
    rcases hsucc B f hrun with ⟨hfeas, rfl⟩ | ⟨B₁, h₁⟩
    · exact hfeas
    · exact ih h₁

/-- **Soundness of `upperPrincipalRun`:** if `upperPrincipalRun` terminates with `.solved B'` on a
unit upper-triangular matrix `M`, then `(compW B' x, compZ B' x)` at `x = upperBasicVal M q B'` is
a valid `LCPSolution ⟨M, q⟩`. -/
theorem upperPrincipalRun_sound {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {rule : (Fin n → K) → Option (Fin n)} {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperPrincipalRun rule M q B f = .solved B') :
    ∃ s : LCPSolution ⟨M, q⟩,
      s.w = compW B' (upperBasicVal M q B') ∧ s.z = compZ B' (upperBasicVal M q B') :=
  upperRun_sound_of_step hdiag hupper (fun _ => rfl) (fun B f h => by
    rw [upperPrincipalRun_succ] at h
    dsimp only at h
    split_ifs at h with hfeas
    · cases h
      exact Or.inl ⟨hfeas, rfl⟩
    · cases hsel : rule (upperBasicVal M q B) <;> rw [hsel] at h
      · cases h
      · exact Or.inr ⟨_, h⟩) hrun

/-- Murty's Bard-type smallest-index pivoting rule: selects the smallest coordinate `i` with
`x i < 0`. -/
@[expose] def bardRule {n : ℕ} {K : Type*} [LinearOrder K] [Zero K] (x : Fin n → K) :
    Option (Fin n) :=
  Simplex.minOpt (Finset.univ.filter fun i : Fin n => x i < 0)

/-- Steepest-violation (most-negative) pivoting rule: selects the smallest coordinate `i`
minimizing `x i` among all violated coordinates `x i < 0`. -/
@[expose] def mostNegativeRule {n : ℕ} {K : Type*} [LinearOrder K] [Zero K] (x : Fin n → K) :
    Option (Fin n) :=
  let negs := Finset.univ.filter fun i : Fin n => x i < 0
  Simplex.minOpt (negs.filter fun i => ∀ k ∈ negs, x i ≤ x k)

/-! ### 2. Kostreva Simultaneous Block Principal Pivoting (`n` Steps) -/

/-- Kostreva's simultaneous all-switches block principal pivoting runner for a unit upper-triangular
matrix `M` (Kostreva, 1978): evaluates basic values via materialized backward substitution
(`upperBasicValOfVec`) and flips every coordinate `i` with `upperBasicVal M q B i < 0`
simultaneously into a materialized `Vector Bool n` in a single block step. -/
@[expose] def upperKostrevaBlockRun {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) : ℕ → PrincipalOutcome n
  | 0 =>
    have x : Vector K n := upperBasicValOfVec M q (Vector.ofFn B)
    if ∀ i : Fin n, 0 ≤ x[i] then .solved B else .outOfFuel B
  | f + 1 =>
    have bCur : Vector Bool n := Vector.ofFn B
    have x : Vector K n := upperBasicValOfVec M q bCur
    if ∀ i : Fin n, 0 ≤ x[i] then .solved B
    else
      have bVec : Vector Bool n :=
        Vector.ofFn fun i => if x[i] < 0 then !bCur[i] else bCur[i]
      upperKostrevaBlockRun M q (fun i => bVec[i]) f

private theorem upperKostrevaBlockRun_zero {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) :
    upperKostrevaBlockRun M q B 0 =
      if ∀ i : Fin n, 0 ≤ upperBasicVal M q B i then .solved B else .outOfFuel B :=
  rfl

private theorem upperKostrevaBlockRun_succ {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) (f : ℕ) :
    upperKostrevaBlockRun M q B (f + 1) =
      let x := upperBasicVal M q B
      if ∀ i : Fin n, 0 ≤ x i then .solved B
      else upperKostrevaBlockRun M q (fun i => if x i < 0 then !B i else B i) f := by
  rw [upperKostrevaBlockRun]
  dsimp only [upperBasicVal]
  split_ifs
  · rfl
  · congr 1
    funext i
    simp

/-- **Soundness of `upperKostrevaBlockRun`:** if `upperKostrevaBlockRun` terminates with
`.solved B'` on a unit upper-triangular matrix `M`, then `(compW B' x, compZ B' x)` at
`x = upperBasicVal M q B'` is a valid `LCPSolution ⟨M, q⟩`. -/
theorem upperKostrevaBlockRun_sound {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperKostrevaBlockRun M q B f = .solved B') :
    ∃ s : LCPSolution ⟨M, q⟩,
      s.w = compW B' (upperBasicVal M q B') ∧ s.z = compZ B' (upperBasicVal M q B') :=
  upperRun_sound_of_step hdiag hupper (fun _ => rfl) (fun B f h => by
    rw [upperKostrevaBlockRun_succ] at h
    dsimp only at h
    split_ifs at h with hfeas
    · cases h
      exact Or.inl ⟨hfeas, rfl⟩
    · exact Or.inr ⟨_, h⟩) hrun

section KostrevaPrivate

private abbrev invGrayStep (g acc : ℕ) : ℕ := g ^^^ (acc >>> 1)

private def invGray (n g : ℕ) : ℕ := (invGrayStep g)^[n] 0

private theorem invGray_lt_two_pow {n g : ℕ} (hg : g < 2 ^ n) : ∀ k, (invGrayStep g)^[k] 0 < 2 ^ n
  | 0 => Nat.two_pow_pos n
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Nat.xor_lt_two_pow hg (lt_of_le_of_lt (Nat.shiftRight_le _ 1) (invGray_lt_two_pow hg k))

private theorem invGray_step_stable {n g : ℕ} (hg : g < 2 ^ n) :
    ∀ k i, n ≤ i + k →
      ((invGrayStep g)^[k + 1] 0).testBit i = ((invGrayStep g)^[k] 0).testBit i
  | 0, i, hi => by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, invGrayStep,
      Nat.zero_shiftRight, Nat.xor_zero, Nat.zero_testBit]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hg (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  | k + 1, i, hi => by
    rw [Function.iterate_succ_apply' (n := k + 1), invGrayStep, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 i, invGray_step_stable hg k (i + 1) (by omega),
      Function.iterate_succ_apply' (n := k), invGrayStep, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.add_comm 1 i]

private theorem grayCode_invGray {n g : ℕ} (hg : g < 2 ^ n) :
    invGray n g ^^^ (invGray n g >>> 1) = g := by
  have hfix : g ^^^ (invGray n g >>> 1) = invGray n g := Nat.eq_of_testBit_eq fun i => by
    simpa only [invGray, Function.iterate_succ_apply'] using
      invGray_step_stable hg n i (Nat.le_add_left n i)
  exact (congrArg (· ^^^ _) hfix.symm).trans (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

private def kostrevaNext (n N : ℕ) : ℕ :=
  invGray n (∑ i ∈ Finset.univ.filter fun i : Fin n => !N.testBit (i.val + 1), 2 ^ i.val)

private theorem sum_pow_filter_lt {n : ℕ} (P : Fin n → Bool) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => P i = true), 2 ^ i.val) < 2 ^ n := by
  simpa only [Bool.toNat_true, one_mul] using
    sum_injective_lt_two_pow (Finset.univ.filter fun i : Fin n => P i = true) Fin.val
      Fin.val_injective.injOn (fun _ => true) (fun i _ => i.isLt)

private theorem kostrevaNext_lt (n N : ℕ) : kostrevaNext n N < 2 ^ n :=
  invGray_lt_two_pow (sum_pow_filter_lt _) n

private theorem flipped_kostrevaNext {n N : ℕ} (i : Fin n) :
    Simplex.KleeMinty.flipped (kostrevaNext n N) i.val = !N.testBit (i.val + 1) := by
  have hbit : (kostrevaNext n N ^^^ (kostrevaNext n N >>> 1)).testBit i.val =
      Simplex.KleeMinty.flipped (kostrevaNext n N) i.val := by
    simp [Simplex.KleeMinty.flipped, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 i.val]
  rw [← hbit, kostrevaNext, grayCode_invGray (sum_pow_filter_lt _),
    ← Finset.sum_image (f := fun j => 2 ^ j) (g := Fin.val) Fin.val_injective.injOn]
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.ForMathlib.Nat.testBit_sum_two_pow]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hval⟩ => by rwa [show i = j from Fin.ext hval.symm], fun h => ⟨i, h, rfl⟩⟩

private theorem grayBasis_kostrevaNext {n N : ℕ} :
    grayBasis n (kostrevaNext n N) =
      fun i => if N.testBit i.val = false then !grayBasis n N i else grayBasis n N i := by
  funext i
  rw [grayBasis, flipped_kostrevaNext]
  simp only [grayBasis, Simplex.KleeMinty.flipped]
  cases N.testBit i.val <;> cases N.testBit (i.val + 1) <;> rfl

private theorem kostrevaNext_invariant {n k N : ℕ} (hN : N < 2 ^ n) (hk : k < n)
    (htop : ∀ i, n - k ≤ i → i < n → N.testBit i = true)
    (hnext : N.testBit (n - 1 - k) = false) :
    (∀ i, n - (k + 1) ≤ i → i < n → (kostrevaNext n N).testBit i = true) ∧
      (k + 1 < n → (kostrevaNext n N).testBit (n - 1 - (k + 1)) = false) := by
  have htop' : ∀ d ≤ k, (kostrevaNext n N).testBit (n - 1 - d) = true := by
    intro d hd
    induction d with
    | zero =>
      have hf := flipped_kostrevaNext (n := n) (N := N) ⟨n - 1 - 0, by omega⟩
      simpa only [Simplex.KleeMinty.flipped, show n - 1 - 0 + 1 = n by omega,
        Nat.testBit_lt_two_pow (kostrevaNext_lt n N), Nat.testBit_lt_two_pow hN,
        Bool.xor_false, Bool.not_false] using hf
    | succ d ih =>
      have hf := flipped_kostrevaNext (n := n) (N := N) ⟨n - 1 - (d + 1), by omega⟩
      simpa only [Simplex.KleeMinty.flipped, show n - 1 - (d + 1) + 1 = n - 1 - d by omega,
        ih (by omega), htop (n - 1 - d) (by omega) (by omega), Bool.xor_true, Bool.not_true,
        Bool.not_eq_false'] using hf
  refine ⟨fun i hi1 hi2 => by
    simpa only [show n - 1 - (n - 1 - i) = i by omega] using htop' (n - 1 - i) (by omega),
    fun hk1 => ?_⟩
  have hf := flipped_kostrevaNext (n := n) (N := N) ⟨n - 1 - (k + 1), by omega⟩
  simpa only [Simplex.KleeMinty.flipped, show n - 1 - (k + 1) + 1 = n - 1 - k by omega,
    htop' k le_rfl, hnext, Bool.xor_true, Bool.not_false, Bool.not_eq_true'] using hf

private theorem kostrevaBlockRun_gray_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα : 0 < α) {n : ℕ}
    (rem k N : ℕ) (hk : k ≤ n) (hN : N < 2 ^ n)
    (htop : ∀ i, n - k ≤ i → i < n → N.testBit i = true)
    (hnext : k < n → N.testBit (n - 1 - k) = false) :
    (k + rem < n → ∃ M < 2 ^ n - 1,
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) rem =
        .outOfFuel (grayBasis n M)) ∧
    (n ≤ k + rem →
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) rem =
        .solved (grayBasis n (2 ^ n - 1))) := by
  by_cases hkn : k = n
  · have hall : ∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (grayBasis n N) i := fun i => not_lt.mp fun hlt =>
      Bool.false_ne_true (((murtyBasicVal_gray_neg_iff hα hN i).mp hlt).symm.trans
        (htop i.val (by omega) i.isLt))
    obtain rfl := (murtyBasicVal_nonneg_iff_top hα hN).mp hall
    exact ⟨fun h => by omega, fun _ => by
      cases rem with
      | zero => simp [upperKostrevaBlockRun_zero, hall]
      | succ rem => simp [upperKostrevaBlockRun_succ, hall]⟩
  · have hklt : k < n := by omega
    have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (grayBasis n N) i := fun h => not_lt.mpr (h ⟨n - 1 - k, by omega⟩)
      ((murtyBasicVal_gray_neg_iff hα hN ⟨n - 1 - k, by omega⟩).mpr (hnext hklt))
    have hNne : N ≠ 2 ^ n - 1 := (murtyBasicVal_nonneg_iff_top hα hN).not.mp hnot
    cases rem with
    | zero =>
      exact ⟨fun _ => ⟨N, by omega, by simp [upperKostrevaBlockRun_zero, hnot]⟩, fun h => by omega⟩
    | succ rem =>
      have hstep : (fun i : Fin n =>
          if upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i < 0
          then !grayBasis n N i else grayBasis n N i) = grayBasis n (kostrevaNext n N) := by
        rw [grayBasis_kostrevaNext]
        exact funext fun i => by simp only [murtyBasicVal_gray_neg_iff hα hN i]
      obtain ⟨htop', hnext'⟩ := kostrevaNext_invariant hN hklt htop (hnext hklt)
      have hrec := kostrevaBlockRun_gray_spec hα rem (k + 1) (kostrevaNext n N) (by omega)
        (kostrevaNext_lt n N) htop' hnext'
      simp only [upperKostrevaBlockRun_succ, hnot, ↓reduceIte, hstep]
      exact ⟨fun hlt => hrec.1 (by omega), fun hge => hrec.2 (by omega)⟩

end KostrevaPrivate

/-- **Kostreva block principal pivoting contrast:** on `murtyLCP α n` (`α > 0`), simultaneous
all-switches block pivoting started from the all-slack basis terminates at `grayBasis n (2 ^ n - 1)`
in **exact** `n` steps (exhausting fuel iff `f < n`). -/
theorem kostrevaBlockRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) (n f : ℕ) :
    (f < n → ∃ N < 2 ^ n - 1,
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
        .outOfFuel (grayBasis n N)) ∧
    (n ≤ f →
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
        .solved (grayBasis n (2 ^ n - 1))) := by
  rw [← grayBasis_zero n]
  simpa only [zero_add] using
    kostrevaBlockRun_gray_spec hα f 0 0 (Nat.zero_le n) (Nat.two_pow_pos n)
      (fun _ hi1 hi2 => by omega) (fun _ => Nat.zero_testBit _)

end Cslib.Algorithms.Lean.LCP
