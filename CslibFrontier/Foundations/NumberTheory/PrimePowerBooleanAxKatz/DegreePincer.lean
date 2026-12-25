/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.TwoPowWalsh
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp `MOD_{p^e}` Boolean Polynomial Degree Pincer

This module applies the signed Boolean Ax–Katz and unsigned `ZMod (2 ^ e)` zero-count divisibility
theorems to deduce sharp degree lower and upper bounds for Boolean functions weakly represented by
polynomials over prime-power rings `ZMod (p ^ e)`, strictly without `Real` or analytic imports.

Here a polynomial `P : MvPolynomial (Fin n) (ZMod (p ^ e))` **weakly represents** a Boolean
function `f : (Fin n → Bool) → Bool` in the two-sided disjoint-image sense of Barrington, Beigel,
and Rudich (1994) and Tsai (1996) when
`∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y`, i.e., `evalOnBool P` maps
`f⁻¹(false)` and `f⁻¹(true)` to disjoint subsets of `ZMod (p ^ e)`. This strictly generalizes the
one-sided zero-set representation `∀ x, evalOnBool P x = 0 ↔ f x = false` used in Green (2000),
where `f⁻¹(false)` is required to map exclusively to `0`.

* General graded valuation degree laws for two-sided weak representations
  (`le_mul_totalDegree_of_bool_zero_iff` and its unsigned `ZMod (2 ^ e)` companion
  `le_mul_totalDegree_of_bool_zero_iff_two_pow`).
* Unit-exact `OR_n` degree characterization over `ZMod (p ^ e)`
  (`exists_weak_bool_or_prime_pow_iff`; for `OR_n`, two-sided weak representation reduces to
  vanishing exclusively at `falseⁿ` by subtracting `C (evalOnBool P (fun _ => false))`).
* Explicit weak-representation degree lower bounds over `ZMod (p ^ e)` for threshold `THR_k`
  (`le_mul_totalDegree_of_threshold`), general majority `MAJ_{2m+1}`
  (`le_mul_totalDegree_of_majority`), zero-log-loss linear majority bounds at odd prime powers
  `n = p ^ a` (`prime_pow_le_mul_totalDegree_of_majority_odd_prime`) and `n = 2 ^ a + 1`
  (`two_pow_add_one_le_mul_totalDegree_of_majority`), parity over odd prime powers
  (`le_mul_totalDegree_of_parity_odd_prime`), and `MOD_3` over `ZMod (2 ^ e)`
  (`le_mul_totalDegree_of_mod_three_two_pow`).

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff_two_pow`
* `Cslib.NumberTheory.BooleanAxKatz.exists_weak_bool_or_prime_pow_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_threshold`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_le_mul_totalDegree_of_majority_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_add_one_le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_parity_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_mod_three_two_pow`

## Implementation notes

Each concrete degree bound evaluates either the signed false-set sum `Δ` or the unsigned false-set
cardinality and bounds its `p`-adic valuation via Kummer's theorem (`multiplicity_choose`) or
periodic residue tables (`mod3Choose_mod_four`).

## References

* S.-C. Tsai, *Lower bounds on representing Boolean functions as polynomials in `ℤ_m`*, *SIAM J.
  Discrete Math.* **9**(1) (1996), 55–62 (DOI `10.1137/S0895480193251763`).
* F. Green, *A complex-number Fourier technique for lower bounds on the `MOD_m`-degree*, *Comput.
  Complexity* **9** (2000), 16–38.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Graded valuation degree laws -/

private theorem evalOnBool_eq_const_of_totalDegree_eq_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (h0 : P.totalDegree = 0) (x y : Fin n → Bool) :
    evalOnBool P x = evalOnBool P y := by
  have hP : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hP]
  simp [evalOnBool]

private theorem sum_sign_boolCubeWeight_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin n → Bool, (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) = 0 := by
  have h := sum_sign_boolMonom_eq_zero_of_ne_univ (R := ℤ) (n := n) (T := ∅) (by
    intro h0
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h0 ▸ mem_univ _
    exact notMem_empty _ hmem)
  simpa only [boolMonom_empty, Nat.cast_one, mul_one] using h

private theorem le_mul_of_ceil_div_le {A B v : ℕ} (hB : 1 ≤ B) (h : (A + B - 1) / B ≤ v) :
    A ≤ v * B := by
  by_contra hgt
  push Not at hgt
  have hge : (v + 1) * B ≤ A + B - 1 := by
    have : (v + 1) * B = v * B + B := by ring
    omega
  have hdiv : v + 1 ≤ (A + B - 1) / B := (Nat.le_div_iff_mul_le hB).mpr hge
  omega

private theorem mem_image_evalOnBool_false_iff {R : Type*} [CommSemiring R] [DecidableEq R]
    {n : ℕ} {f : (Fin n → Bool) → Bool} {P : MvPolynomial (Fin n) R}
    (hrep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y)
    (x : Fin n → Bool) :
    evalOnBool P x ∈ (univ.filter fun y : Fin n → Bool => f y = false).image (evalOnBool P) ↔
      f x = false := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
    by_contra hfx
    exact hrep y x (by rw [(mem_filter.mp hy).2]; exact Ne.symm hfx) hyx
  · intro hfx
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, hfx⟩)

private theorem weakRep_decide_of_sep {R : Type*} [CommSemiring R] {n : ℕ}
    (q : (Fin n → Bool) → Prop) [DecidablePred q] (P : MvPolynomial (Fin n) R)
    (hsep : ∀ x y : Fin n → Bool, ¬ q x → q y → evalOnBool P x ≠ evalOnBool P y) :
    ∀ x y : Fin n → Bool, decide (q x) ≠ decide (q y) → evalOnBool P x ≠ evalOnBool P y := by
  intro x y hne
  by_cases hx : q x <;> by_cases hy : q y
  · exact absurd (by simp [hx, hy]) hne
  · exact (hsep y x hy hx).symm
  · exact hsep x y hx hy
  · exact absurd (by simp [hx, hy]) hne

/-- **Graded `p`-adic valuation degree lower bound over `ZMod (p ^ e)`:** for any Boolean function
`f : (Fin n → Bool) → Bool` whose alternating false-set sum `Δ` is nonzero, every polynomial `P`
over `ZMod (p ^ e)` (`1 ≤ e`) weakly representing `f` in the two-sided disjoint-image sense
(`∀ x y, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y`, strictly generalizing Green 2000's
one-sided zero-set notion `evalOnBool P x = 0 ↔ f x = false`) obeys
`n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p Δ.natAbs) * P.totalDegree`. -/
theorem le_mul_totalDegree_of_bool_zero_iff {p e n : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e)
    (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y)
    (hΔ : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0)) ≠ 0) :
    n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) *
      padicValNat p (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)).natAbs) * P.totalDegree := by
  let Δ := ∑ x : Fin n → Bool,
    (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0)
  change n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p Δ.natAbs) * P.totalDegree
  by_cases hn0 : n = 0
  · subst hn0
    exact Nat.zero_le _
  · have hd1 : 1 ≤ P.totalDegree := by
      by_contra h0
      have hconst : ∀ x : Fin n → Bool, f x = f (fun _ => false) := fun x => by
        by_contra hne
        exact hrep x (fun _ => false) hne
          (evalOnBool_eq_const_of_totalDegree_eq_zero P (by omega) x (fun _ => false))
      apply hΔ
      by_cases hf0 : f (fun _ => false) = false
      · have h1 : ∀ x : Fin n → Bool,
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0) =
            if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1 := fun x => by
          rw [ite_eq_left ((hconst x).trans hf0), mul_one]
        rw [sum_congr rfl fun x _ => h1 x]
        exact sum_sign_boolCubeWeight_eq_zero (by omega)
      · refine sum_eq_zero fun x _ => ?_
        rw [ite_eq_right (fun hx => hf0 ((hconst x).symm.trans hx)), mul_zero]
    let d := P.totalDegree
    let φ := (p - 1) * p ^ (e - 1)
    have hφ_pos : 1 ≤ φ :=
      Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos (e - 1))
    have hM_pos : 1 ≤ p ^ (e - 1) * d := Nat.mul_pos (pow_pos hp.out.pos (e - 1)) hd1
    let S : Finset (ZMod (p ^ e)) :=
      (univ.filter fun x : Fin n → Bool => f x = false).image (evalOnBool P)
    have hdvd_a : ∀ a ∈ S,
        (p : ℤ) ^ ((n - (p ^ e - 1) * d + (p - 1) * (p ^ (e - 1) * d) - 1) /
          ((p - 1) * (p ^ (e - 1) * d))) ∣
          signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P - C a) := fun a _ => by
      have h := prime_pow_dvd_signedBoolZeroSum (p := p) (n := n) (r := 1)
        (M := p ^ (e - 1) * d) hM_pos (fun _ => e) (fun _ => d) (fun _ => he)
        (fun _ => P - C a) (fun _ => totalDegree_sub_C_le P a) (fun _ => le_rfl)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
        using h
    have hev : ∀ (a : ZMod (p ^ e)) (x : Fin n → Bool),
        evalOnBool (P - C a) x = 0 ↔ evalOnBool P x = a := fun a x => by
      simp [evalOnBool, sub_eq_zero]
    have hsum_eq : ∑ a ∈ S, signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P - C a) =
        Δ := by
      simp only [signedBoolZeroSum, Δ, forall_const, hev]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, sum_ite_eq]
      exact congrArg _ (if_congr (mem_image_evalOnBool_false_iff hrep x) rfl rfl)
    have hmain := hsum_eq ▸ Finset.dvd_sum hdvd_a
    have hdvd_nat : p ^ ((n - (p ^ e - 1) * d + φ * d - 1) / (φ * d)) ∣ Δ.natAbs := by
      have hmul_assoc : (p - 1) * (p ^ (e - 1) * d) = φ * d := by simp only [φ]; ring
      rw [hmul_assoc] at hmain
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hmain
    have hle_val : (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d) ≤ padicValNat p Δ.natAbs := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Int.natAbs_ne_zero.mpr hΔ)).mp hdvd_nat
    have hfinal : n ≤ (p ^ e - 1) * d + padicValNat p Δ.natAbs * (φ * d) :=
      Nat.sub_le_iff_le_add'.mp (le_mul_of_ceil_div_le (Nat.mul_pos hφ_pos hd1) hle_val)
    calc n ≤ (p ^ e - 1) * d + padicValNat p Δ.natAbs * (φ * d) := hfinal
      _ = (p ^ e - 1 + φ * padicValNat p Δ.natAbs) * d := by ring

/-- **Unsigned `2`-adic valuation degree lower bound over `ZMod (2 ^ e)`:** for any nonconstant
Boolean function `f`, every `P : MvPolynomial (Fin n) (ZMod (2 ^ e))` (`1 ≤ e`) weakly representing
`f` in the two-sided disjoint-image sense (`∀ x y, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y`,
strictly generalizing the one-sided zero-set notion `evalOnBool P x = 0 ↔ f x = false`) obeys
`n ≤ (2 ^ e - 1 + 2 ^ (e - 1) * padicValNat 2 #{x | f x = false}) * P.totalDegree`. -/
theorem le_mul_totalDegree_of_bool_zero_iff_two_pow {e n : ℕ} (he : 1 ≤ e)
    (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) (ZMod (2 ^ e)))
    (hrep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y)
    (hfalse : ∃ x : Fin n → Bool, f x = false) (htrue : ∃ x : Fin n → Bool, f x = true) :
    n ≤ (2 ^ e - 1 + 2 ^ (e - 1) *
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card) * P.totalDegree := by
  obtain ⟨x0, hx0⟩ := hfalse
  obtain ⟨x1, hx1⟩ := htrue
  have hd1 : 1 ≤ P.totalDegree := by
    by_contra h0
    exact hrep x0 x1 (by simp [hx0, hx1])
      (evalOnBool_eq_const_of_totalDegree_eq_zero P (by omega) x0 x1)
  let d := P.totalDegree
  have hM_pos : 1 ≤ 2 ^ (e - 1) * d := Nat.mul_pos (pow_pos (by norm_num) (e - 1)) hd1
  let S : Finset (ZMod (2 ^ e)) :=
    (univ.filter fun x : Fin n → Bool => f x = false).image (evalOnBool P)
  have hdvd_a : ∀ a ∈ S,
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = a).card := fun a _ => by
    have h := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := 2 ^ (e - 1) * d)
      hM_pos (fun _ => e) (fun _ => d) (fun _ => he) (fun _ => P - C a)
      (fun _ => totalDegree_sub_C_le P a) (fun _ => le_rfl)
    have hev : ∀ x : Fin n → Bool, evalOnBool (P - C a) x = 0 ↔ evalOnBool P x = a := fun x => by
      simp [evalOnBool, sub_eq_zero]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
      forall_const, hev] using h
  have hsum_eq : ∑ a ∈ S, (univ.filter fun x : Fin n → Bool => evalOnBool P x = a).card =
      (univ.filter fun x : Fin n → Bool => f x = false).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq]
    exact if_congr (mem_image_evalOnBool_false_iff hrep x) rfl rfl
  have hmain := hsum_eq ▸ Finset.dvd_sum hdvd_a
  have hcard_ne : (univ.filter fun x : Fin n → Bool => f x = false).card ≠ 0 :=
    card_ne_zero.mpr ⟨x0, mem_filter.mpr ⟨mem_univ x0, hx0⟩⟩
  have hle_val : (n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) ≤
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hcard_ne).mp hmain
  have hsub_le := le_mul_of_ceil_div_le hM_pos hle_val
  have hfinal : n ≤ (2 ^ e - 1) * d +
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card * (2 ^ (e - 1) * d) := by
    omega
  calc n ≤ (2 ^ e - 1) * d +
        padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card * (2 ^ (e - 1) * d) :=
      hfinal
    _ = (2 ^ e - 1 + 2 ^ (e - 1) *
        padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card) * d := by ring

/-! ### Weak `OR`, threshold, majority, parity, and `MOD_3` degree bounds -/

/-- **Unit-exact weak `OR_n` degree characterization over `ZMod (p ^ e)`:** a polynomial of total
degree at most `d` over `ZMod (p ^ e)` (`1 ≤ e`) vanishes exclusively at `falseⁿ` iff
`n ≤ (p ^ e - 1) * d`. -/
theorem exists_weak_bool_or_prime_pow_iff {p e n d : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) :
    (∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
      P.totalDegree ≤ d ∧ ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ ∀ v : Fin n, x v = false) ↔
      n ≤ (p ^ e - 1) * d := by
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  constructor
  · -- Lower bound: `Δ = 1` has `padicValNat p 1 = 0`
    rintro ⟨P, hPdeg, hrep⟩
    let f : (Fin n → Bool) → Bool := fun x => decide (∃ v : Fin n, x v = true)
    have hf_zero : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x
      rw [hrep x]
      simp only [f, decide_eq_false_iff_not, not_exists]
      exact ⟨fun h v => by simp [h v], fun h v => by cases hxv : x v <;> simp_all⟩
    have hf_rep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y :=
      fun x y hne heq => hne (by
        have hiff : f x = false ↔ f y = false := by rw [← hf_zero x, ← hf_zero y, heq]
        cases hfx : f x <;> cases hfy : f y <;> simp_all)
    have hΔ : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) = 1 := by
      rw [sum_eq_single (fun _ => false)]
      · simp [boolCubeWeight, f]
      · intro x _ hne
        have hfx : f x ≠ false := fun hf0 => hne (funext fun v =>
          (hrep x).mp ((hf_zero x).mpr hf0) v)
        rw [ite_eq_right hfx, mul_zero]
      · intro hnot
        exact absurd (mem_univ _) hnot
    have hΔ_ne : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) ≠ 0 := by
      rw [hΔ]
      norm_num
    have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep hΔ_ne
    simp only [hΔ, Int.natAbs_one, Nat.padicValNat_def, multiplicity_one_right, mul_zero,
      add_zero] at hlb
    exact hlb.trans (Nat.mul_le_mul_left _ hPdeg)
  · -- Upper bound: sum of `p ^ e - 1` disjoint block-`OR` polynomials of degree `≤ d`
    intro hle
    by_cases hd0 : d = 0
    · subst hd0
      have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, by simp, fun x => ?_⟩
      simp [evalOnBool]
    · have hd1 : 1 ≤ d := by omega
      let m := p ^ e - 1
      let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
      have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t =>
        Fin.card_filter_div_eq_le (by omega) t.val
      let P : MvPolynomial (Fin n) (ZMod (p ^ e)) := ∑ t : Fin m, (1 - ∏ v ∈ B t, (1 - X v))
      have hPdeg : P.totalDegree ≤ d :=
        totalDegree_finsetSum_le fun t _ =>
          (totalDegree_block_or_le (R := ZMod (p ^ e)) (B t)).trans (hBcard t)
      refine ⟨P, hPdeg, fun x => ?_⟩
      let K := (univ.filter fun t : Fin m => ∃ v ∈ B t, x v = true).card
      have hK_lt : K < p ^ e := by
        have hKm : K ≤ m := by
          simpa only [K, card_univ, Fintype.card_fin] using
            card_filter_le (univ : Finset (Fin m)) (fun t => ∃ v ∈ B t, x v = true)
        have hpe_pos : 1 ≤ p ^ e := pow_pos hp.out.pos e
        omega
      have hPev : evalOnBool P x = (K : ZMod (p ^ e)) := by
        simp only [P, evalOnBool, map_sum, K, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [eval_block_or (R := ZMod (p ^ e)) (B t) x]
        split_ifs <;> simp
      rw [hPev, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd v
        have hK0 : K = 0 := by
          by_contra hne
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (not_le.mpr hK_lt)
        have hemp : univ.filter (fun t : Fin m => ∃ v ∈ B t, x v = true) = ∅ :=
          card_eq_zero.mp hK0
        have hv_lt : v.val / d < m := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hle' : n ≤ m * d := hle
          have hcomm : m * d = d * m := mul_comm m d
          omega
        have hnot : ¬ ∃ w ∈ B ⟨v.val / d, hv_lt⟩, x w = true := by
          intro hex
          have hmem : (⟨v.val / d, hv_lt⟩ : Fin m) ∈
              univ.filter (fun t : Fin m => ∃ w ∈ B t, x w = true) :=
            mem_filter.mpr ⟨mem_univ _, hex⟩
          rw [hemp] at hmem
          exact notMem_empty _ hmem
        push Not at hnot
        have hxv := hnot v (mem_filter.mpr ⟨mem_univ v, rfl⟩)
        cases h' : x v <;> simp_all
      · intro hall
        have hK0 : K = 0 := by
          simp only [K, card_eq_zero, filter_eq_empty_iff]
          intro t _
          push Not
          intro v _
          simp [hall v]
        rw [hK0]
        exact dvd_zero _

/-- **Threshold `THR_k` weak degree bound over `ZMod (p ^ e)`** (`1 ≤ k ≤ n`): every `P` weakly
representing `THR_k` in the two-sided disjoint-image sense (`boolCubeWeight x < k →
k ≤ boolCubeWeight y → evalOnBool P x ≠ evalOnBool P y`) satisfies
`n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p ((n - 1).choose (k - 1))) * P.totalDegree`.
-/
theorem le_mul_totalDegree_of_threshold {p e n k : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x y : Fin n → Bool, boolCubeWeight x < k → k ≤ boolCubeWeight y →
      evalOnBool P x ≠ evalOnBool P y) :
    n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p ((n - 1).choose (k - 1))) *
      P.totalDegree := by
  let f : (Fin n → Bool) → Bool := fun x => decide (k ≤ boolCubeWeight x)
  have hf_rep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y :=
    weakRep_decide_of_sep (fun x => k ≤ boolCubeWeight x) P fun x y hx hy =>
      hrep x y (by omega) hy
  have hΔ : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0)) =
      (if (k - 1) % 2 = 0 then (1 : ℤ) else -1) * ((n - 1).choose (k - 1) : ℤ) := by
    have hfib := sum_fiberwise_of_maps_to
      (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (boolCubeWeight_le x)))
      (fun x => (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0))
    rw [← hfib]
    have hbyw : ∀ w ∈ range (n + 1),
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
          (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
            (if f x = false then 1 else 0) =
        if w < k then (if w % 2 = 0 then (1 : ℤ) else -1) * (n.choose w : ℤ) else 0 := by
      intro w _
      by_cases hwk : w < k
      · rw [ite_eq_left hwk]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
              (if f x = false then 1 else 0) =
            if w % 2 = 0 then (1 : ℤ) else -1 := by
          intro x hx
          have hwx := (mem_filter.mp hx).right
          have hfx : f x = false := by simp [f, hwx, hwk]
          rw [hwx, ite_eq_left hfx, mul_one]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, card_filter_boolCubeWeight_eq, mul_comm]
      · rw [ite_eq_right hwk]
        refine sum_eq_zero fun x hx => ?_
        have hwx := (mem_filter.mp hx).right
        have hfx : f x ≠ false := by
          simp only [f, hwx, ne_eq, decide_eq_false_iff_not, not_not]
          omega
        rw [ite_eq_right hfx, mul_zero]
    rw [sum_congr rfl hbyw, ← sum_filter]
    have hfilt : (range (n + 1)).filter (fun w => w < k) = range k := by
      ext w
      simp only [mem_filter, mem_range]
      omega
    rw [hfilt]
    rw [sum_congr rfl (fun w _ => by rw [← neg_one_pow_eq_ite w]), ← neg_one_pow_eq_ite (k - 1)]
    simpa only [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (hk1.trans hkn)] using
      (Int.alternating_sum_range_choose_eq_choose (n := n - 1) (m := k - 1))
  have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hΔ_ne : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0)) ≠ 0 := by
    rw [hΔ]
    apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact Nat.cast_ne_zero.mpr (by omega)
  have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep hΔ_ne
  have habs : ((if (k - 1) % 2 = 0 then (1 : ℤ) else -1) *
      ((n - 1).choose (k - 1) : ℤ)).natAbs = (n - 1).choose (k - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    split_ifs <;> simp
  simpa only [hΔ, habs] using hlb

/-- **Majority `MAJ_{2m+1}` weak degree bound over `ZMod (p ^ e)`** (after Tsai 1996, Green 2000):
for every prime `p`, `1 ≤ e`, and `1 ≤ m`, every `P` weakly representing `MAJ_{2m+1}` in the
two-sided disjoint-image sense (`boolCubeWeight x ≤ m → m < boolCubeWeight y →
evalOnBool P x ≠ evalOnBool P y`) satisfies
`2 * m + 1 ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * Nat.log p (2 * m)) * P.totalDegree`. -/
theorem le_mul_totalDegree_of_majority {p e m : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 1 ≤ m)
    (P : MvPolynomial (Fin (2 * m + 1)) (ZMod (p ^ e)))
    (hrep : ∀ x y : Fin (2 * m + 1) → Bool, boolCubeWeight x ≤ m → m < boolCubeWeight y →
      evalOnBool P x ≠ evalOnBool P y) :
    2 * m + 1 ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * Nat.log p (2 * m)) * P.totalDegree := by
  have hthr := le_mul_totalDegree_of_threshold (p := p) (e := e) (n := 2 * m + 1) (k := m + 1)
    he (by omega) (by omega) P fun x y hx hy => hrep x y (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval_le : padicValNat p ((2 * m).choose m) ≤ Nat.log p (2 * m) := by
    rw [Nat.padicValNat_def,
      multiplicity_choose (p := p) (b := Nat.log p (2 * m) + 1) (by omega) (Nat.lt_succ_self _)]
    calc #{i ∈ Ico 1 (Nat.log p (2 * m) + 1) | p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i}
        ≤ (Ico 1 (Nat.log p (2 * m) + 1)).card := card_filter_le _ _
      _ = Nat.log p (2 * m) := by rw [Nat.card_Ico, Nat.add_sub_cancel]
  exact hthr.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hval_le) _))

/-- **Zero-log-loss linear majority bound at odd prime-power lengths `n = p ^ a`:** for every odd
prime `p` and `1 ≤ e`, every `P` weakly representing majority on `p ^ a` bits over `ZMod (p ^ e)` in
the two-sided disjoint-image sense (`2 * boolCubeWeight x < p ^ a → p ^ a ≤ 2 * boolCubeWeight y →
evalOnBool P x ≠ evalOnBool P y`) satisfies `p ^ a ≤ (p ^ e - 1) * P.totalDegree`. -/
theorem prime_pow_le_mul_totalDegree_of_majority_odd_prime {p e a : ℕ} [hpP : Fact p.Prime]
    (hp : p ≠ 2) (he : 1 ≤ e) (P : MvPolynomial (Fin (p ^ a)) (ZMod (p ^ e)))
    (hrep : ∀ x y : Fin (p ^ a) → Bool, 2 * boolCubeWeight x < p ^ a →
      p ^ a ≤ 2 * boolCubeWeight y → evalOnBool P x ≠ evalOnBool P y) :
    p ^ a ≤ (p ^ e - 1) * P.totalDegree := by
  have hpow_odd : ∀ k : ℕ, p ^ k % 2 = 1 := fun k =>
    Nat.odd_iff.mp (hpP.out.odd_of_ne_two hp).pow
  have hpa_odd := hpow_odd a
  have hpa_pos : 1 ≤ p ^ a := pow_pos hpP.out.pos a
  let m := (p ^ a - 1) / 2
  have hthr := le_mul_totalDegree_of_threshold (p := p) (e := e) (n := p ^ a) (k := m + 1)
    he (by omega) (by omega) P fun x y hx hy => hrep x y (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval0 : padicValNat p ((p ^ a - 1).choose m) = 0 := by
    rw [Nat.padicValNat_def]
    by_cases ha0 : a = 0
    · simp [ha0, m]
    · have hlog' : Nat.log p (p ^ a - 1) < a + 1 := by
        have hne0 : p ^ a - 1 ≠ 0 := by
          have := one_lt_pow₀ hpP.out.one_lt ha0
          omega
        rw [Nat.log_lt_iff_lt_pow hpP.out.one_lt hne0]
        have h1 : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hpP.out.one_lt (Nat.lt_succ_self a)
        omega
      have hm2 : 2 * m = p ^ a - 1 := by omega
      rw [multiplicity_choose (p := p) (b := a + 1) (by omega) hlog', card_eq_zero,
        filter_eq_empty_iff]
      intro i hi
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).left
      have hia : i ≤ a := Nat.lt_succ_iff.mp (mem_Ico.mp hi).right
      have hpi_odd := hpow_odd i
      have hpai_odd := hpow_odd (a - i)
      have hsplit : p ^ a - 1 = (p ^ (a - i) - 1) * p ^ i + (p ^ i - 1) := by
        have hmul : p ^ (a - i) * p ^ i = p ^ a := by rw [← pow_add, Nat.sub_add_cancel hia]
        have h1 : 1 ≤ p ^ (a - i) := pow_pos hpP.out.pos _
        have h2 : 1 ≤ p ^ i := pow_pos hpP.out.pos _
        have hsub : (p ^ (a - i) - 1) * p ^ i + p ^ i = p ^ (a - i) * p ^ i := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1)]
        omega
      have hm_eq : m = ((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2 := by
        have h2a : 2 * ((p ^ (a - i) - 1) / 2) = p ^ (a - i) - 1 := by omega
        have h2b : 2 * ((p ^ i - 1) / 2) = p ^ i - 1 := by omega
        have hmul2 : 2 * (((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2) = p ^ a - 1 := by
          calc 2 * (((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2)
              = (2 * ((p ^ (a - i) - 1) / 2)) * p ^ i + 2 * ((p ^ i - 1) / 2) := by ring
            _ = (p ^ (a - i) - 1) * p ^ i + (p ^ i - 1) := by rw [h2a, h2b]
            _ = p ^ a - 1 := hsplit.symm
        omega
      have hmod : m % p ^ i = (p ^ i - 1) / 2 := by
        have hpi_pos : 0 < p ^ i := pow_pos hpP.out.pos i
        rw [hm_eq, mul_comm _ (p ^ i), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hsub_m : p ^ a - 1 - m = m := by omega
      rw [hsub_m, hmod]
      have := pow_pos hpP.out.pos i
      omega
  simpa only [m, hval0, mul_zero, add_zero] using hthr

/-- **Zero-log-loss linear majority bound at `n = 2 ^ a + 1` over `ZMod (2 ^ e)`:** for every
`1 ≤ e` and `1 ≤ a`, every `P` weakly representing majority on `2 ^ a + 1` bits over `ZMod (2 ^ e)`
in the two-sided disjoint-image sense (`boolCubeWeight x ≤ 2 ^ (a - 1) →
2 ^ (a - 1) < boolCubeWeight y → evalOnBool P x ≠ evalOnBool P y`) satisfies
`2 ^ a + 1 ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree`. -/
theorem two_pow_add_one_le_mul_totalDegree_of_majority {e a : ℕ} (he : 1 ≤ e) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin (2 ^ a + 1)) (ZMod (2 ^ e)))
    (hrep : ∀ x y : Fin (2 ^ a + 1) → Bool, boolCubeWeight x ≤ 2 ^ (a - 1) →
      2 ^ (a - 1) < boolCubeWeight y → evalOnBool P x ≠ evalOnBool P y) :
    2 ^ a + 1 ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := mul_pow_sub_one (by omega) 2
  have hthr := le_mul_totalDegree_of_threshold (p := 2) (e := e) (n := 2 ^ a + 1)
    (k := 2 ^ (a - 1) + 1) he (by omega) (by omega) P fun x y hx hy =>
      hrep x y (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval1 : padicValNat 2 ((2 ^ a).choose (2 ^ (a - 1))) = 1 := by
    rw [Nat.padicValNat_def]
    have hlog : Nat.log 2 (2 ^ a) < a + 1 := by
      rw [Nat.log_pow (by norm_num)]
      exact Nat.lt_succ_self a
    rw [multiplicity_choose (p := 2) (b := a + 1) (by omega) hlog]
    have hfilt : (Ico 1 (a + 1)).filter
        (fun i => 2 ^ i ≤ 2 ^ (a - 1) % 2 ^ i + (2 ^ a - 2 ^ (a - 1)) % 2 ^ i) = {a} := by
      ext i
      simp only [mem_filter, mem_Ico, mem_singleton]
      have hsub : 2 ^ a - 2 ^ (a - 1) = 2 ^ (a - 1) := by omega
      rw [hsub]
      constructor
      · rintro ⟨⟨hi1, hia⟩, hcarry⟩
        by_contra hne
        have hdvd : 2 ^ i ∣ 2 ^ (a - 1) := pow_dvd_pow 2 (by omega)
        rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero] at hcarry
        have := pow_pos (by norm_num : 0 < 2) i
        omega
      · intro hi
        rw [hi]
        refine ⟨⟨ha, Nat.lt_succ_self a⟩, ?_⟩
        have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt hlt]
        omega
    rw [hfilt, card_singleton]
  have hcoef : 2 ^ e - 1 + (2 - 1) * 2 ^ (e - 1) * 1 = 3 * 2 ^ (e - 1) - 1 := by
    have h2e : 2 * 2 ^ (e - 1) = 2 ^ e := mul_pow_sub_one (by omega) 2
    have := pow_pos (by norm_num : 0 < 2) (e - 1)
    omega
  simpa only [hval1, hcoef] using hthr

/-- **Parity weak degree bound over odd prime powers `ZMod (p ^ e)`** (`p ≠ 2`): every `P` weakly
representing parity in the two-sided disjoint-image sense (`Even (boolCubeWeight x) →
Odd (boolCubeWeight y) → evalOnBool P x ≠ evalOnBool P y`) satisfies
`n ≤ (p ^ e - 1) * P.totalDegree` for every `n : ℕ`. -/
theorem le_mul_totalDegree_of_parity_odd_prime {p e n : ℕ} [hpP : Fact p.Prime]
    (hp : p ≠ 2) (he : 1 ≤ e) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x y : Fin n → Bool, Even (boolCubeWeight x) → Odd (boolCubeWeight y) →
      evalOnBool P x ≠ evalOnBool P y) :
    n ≤ (p ^ e - 1) * P.totalDegree := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    let f : (Fin n → Bool) → Bool := fun x => decide (boolCubeWeight x % 2 = 1)
    have hf_rep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y :=
      weakRep_decide_of_sep (fun x => boolCubeWeight x % 2 = 1) P fun x y hx hy =>
        hrep x y (Nat.even_iff.mpr (by omega)) (Nat.odd_iff.mpr hy)
    have heven_card : (univ.filter fun x : Fin n → Bool => boolCubeWeight x % 2 = 0).card =
        2 ^ (n - 1) := by
      let v₀ : Fin n := ⟨0, hn1⟩
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x v₀ (!x v₀)
      have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
        ext v
        by_cases hv : v = v₀ <;> simp [flip, hv]
      have hbij : (univ.filter fun x : Fin n → Bool => boolCubeWeight x % 2 = 0).card =
          (univ.filter fun x : Fin n → Bool => ¬ boolCubeWeight x % 2 = 0).card := by
        refine card_nbij' flip flip ?_ ?_ (fun x _ => hflip_inv x) (fun x _ => hflip_inv x)
        · intro x hx
          rw [mem_coe, mem_filter] at hx ⊢
          exact ⟨mem_univ _, fun h => ((boolCubeWeight_flip_mod_two_iff v₀ x).mp h) hx.right⟩
        · intro x hx
          rw [mem_coe, mem_filter] at hx ⊢
          exact ⟨mem_univ _, (boolCubeWeight_flip_mod_two_iff v₀ x).mpr hx.right⟩
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
        (p := fun x => boolCubeWeight x % 2 = 0)
      rw [← hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
      omega
    have hΔ : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) = (2 ^ (n - 1) : ℤ) := by
      have h1 : ∀ x : Fin n → Bool,
          (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0) =
            if boolCubeWeight x % 2 = 0 then 1 else 0 := fun x => by
        have hiff : f x = false ↔ boolCubeWeight x % 2 = 0 := by
          simp only [f, decide_eq_false_iff_not]
          omega
        rw [if_congr hiff rfl rfl]
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ => h1 x, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        heven_card, Nat.cast_pow, Nat.cast_ofNat]
    have hΔ_ne : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) ≠ 0 := by
      rw [hΔ]
      positivity
    have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep hΔ_ne
    have hndvd : ¬ p ∣ 2 ^ (n - 1) := by
      intro hdvd
      exact hp ((Nat.prime_dvd_prime_iff_eq hpP.out Nat.prime_two).mp (hpP.out.dvd_of_dvd_pow hdvd))
    have hval0 : padicValNat p ((2 ^ (n - 1) : ℤ)).natAbs = 0 := by
      have habs2 : (2 : ℤ).natAbs = 2 := rfl
      rw [Int.natAbs_pow, habs2, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
      exact Or.inr (Or.inr hndvd)
    simpa only [hΔ, hval0, mul_zero, add_zero] using hlb

/-! ### `MOD_3` degree bound over `ZMod (2 ^ e)` -/

private def mod3Choose (n r : ℕ) : ℕ :=
  ∑ w ∈ (range (n + 1)).filter (fun w => w % 3 = r), n.choose w

private theorem mod3Choose_succ_step (n r : ℕ) (hr : r < 3) :
    mod3Choose (n + 1) r = mod3Choose n r + mod3Choose n ((r + 2) % 3) := by
  have hsum : mod3Choose (n + 1) r =
      ∑ w ∈ range (n + 2), if w % 3 = r then (n + 1).choose w else 0 := by
    simp [mod3Choose, sum_filter]
  rw [hsum, sum_range_succ']
  have h0 : (if 0 % 3 = r then (n + 1).choose 0 else 0) = if 0 = r then 1 else 0 := by simp
  have hrest : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then (n + 1).choose (k + 1) else 0) =
      (∑ k ∈ range (n + 1), if (k + 1) % 3 = r then n.choose k else 0) +
      ∑ k ∈ range (n + 1), if (k + 1) % 3 = r then n.choose (k + 1) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ]
    split_ifs <;> ring
  rw [h0, hrest]
  have hprev : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose k else 0) =
      mod3Choose n ((r + 2) % 3) := by
    simp only [mod3Choose, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    have hiff : (k + 1) % 3 = r ↔ k % 3 = (r + 2) % 3 := by omega
    exact if_congr hiff rfl rfl
  have hsame : (if 0 = r then 1 else 0) +
      ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose (k + 1) else 0) =
      mod3Choose n r := by
    have h1 : mod3Choose n r = ∑ w ∈ range (n + 1), if w % 3 = r then n.choose w else 0 := by
      simp [mod3Choose, sum_filter]
    have hlast : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose (k + 1) else 0) =
        ∑ k ∈ range n, if (k + 1) % 3 = r then n.choose (k + 1) else 0 := by
      rw [sum_range_succ, Nat.choose_succ_self, ite_self, add_zero]
    rw [h1, hlast, sum_range_succ']
    simp [add_comm]
  omega

private def mod3ChooseMod4Table : ℕ → ℕ × ℕ × ℕ
  | 0 => (2, 1, 1)
  | 1 => (3, 3, 2)
  | 2 => (1, 2, 1)
  | 3 => (2, 3, 3)
  | 4 => (1, 1, 2)
  | _ => (3, 2, 3)

private theorem mod3Choose_mod_four (n : ℕ) (hn : 2 ≤ n) :
    (mod3Choose n 0 % 4, mod3Choose n 1 % 4, mod3Choose n 2 % 4) =
      mod3ChooseMod4Table (n % 6) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h0 := mod3Choose_succ_step k 0 (by omega)
    have h1 := mod3Choose_succ_step k 1 (by omega)
    have h2 := mod3Choose_succ_step k 2 (by omega)
    norm_num at h0 h1 h2
    have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
      omega
    rw [Nat.add_mod, h0, h1, h2]
    rcases hmod with hr | hr | hr | hr | hr | hr <;>
      rw [hr] at ih ⊢ <;>
      simp only [mod3ChooseMod4Table, Prod.mk.injEq] at ih ⊢ <;>
      omega

/-- **`MOD_3` weak degree bound over `ZMod (2 ^ e)`:** every `P` weakly representing `MOD_3` in the
two-sided disjoint-image sense (`3 ∣ boolCubeWeight x → ¬ 3 ∣ boolCubeWeight y →
evalOnBool P x ≠ evalOnBool P y`) satisfies `n ≤ (2 ^ e - 1) * P.totalDegree` when `¬ 3 ∣ n` and
`n ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree` when `3 ∣ n`. -/
theorem le_mul_totalDegree_of_mod_three_two_pow {e n : ℕ} (he : 1 ≤ e)
    (P : MvPolynomial (Fin n) (ZMod (2 ^ e)))
    (hrep : ∀ x y : Fin n → Bool, 3 ∣ boolCubeWeight x → ¬ 3 ∣ boolCubeWeight y →
      evalOnBool P x ≠ evalOnBool P y) :
    n ≤ (if 3 ∣ n then 3 * 2 ^ (e - 1) - 1 else 2 ^ e - 1) * P.totalDegree := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    let f : (Fin n → Bool) → Bool := fun x => decide (¬ 3 ∣ boolCubeWeight x)
    have hf_rep : ∀ x y : Fin n → Bool, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y :=
      weakRep_decide_of_sep (fun x => ¬ 3 ∣ boolCubeWeight x) P fun x y hx hy =>
        hrep x y (not_not.mp hx) hy
    have hfalse : ∃ x : Fin n → Bool, f x = false :=
      ⟨fun _ => false, by simp [f, boolCubeWeight]⟩
    have htrue : ∃ x : Fin n → Bool, f x = true := by
      refine ⟨fun v => decide (v = ⟨0, hn1⟩), ?_⟩
      have hw : boolCubeWeight (fun v : Fin n => decide (v = ⟨0, hn1⟩)) = 1 := by
        simp only [boolCubeWeight, decide_eq_true_eq, filter_eq', mem_univ, ↓reduceIte,
          card_singleton]
      simp [f, hw]
    have hlb := le_mul_totalDegree_of_bool_zero_iff_two_pow he f P hf_rep hfalse htrue
    have hcard : (univ.filter fun x : Fin n → Bool => f x = false).card = mod3Choose n 0 := by
      have hfib := sum_fiberwise_of_maps_to
        (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
        (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (boolCubeWeight_le x)))
        (fun x => if f x = false then 1 else 0)
      rw [card_filter, ← hfib]
      have hbyw : ∀ w ∈ range (n + 1),
          ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
            (if f x = false then 1 else 0) =
          if w % 3 = 0 then n.choose w else 0 := by
        intro w _
        by_cases hw3 : w % 3 = 0
        · rw [ite_eq_left hw3]
          have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
              (if f x = false then 1 else 0) = 1 := by
            intro x hx
            have hwx := (mem_filter.mp hx).right
            rw [ite_eq_left (by simp [f, hwx, Nat.dvd_iff_mod_eq_zero, hw3])]
          rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, card_filter_boolCubeWeight_eq]
        · rw [ite_eq_right hw3]
          refine sum_eq_zero fun x hx => ?_
          have hwx := (mem_filter.mp hx).right
          rw [ite_eq_right (by simp [f, hwx, Nat.dvd_iff_mod_eq_zero, hw3])]
      rw [sum_congr rfl hbyw, ← sum_filter]
      rfl
    rw [hcard] at hlb
    by_cases h3n : 3 ∣ n
    · rw [ite_eq_left h3n]
      have hn2 : 2 ≤ n := by
        rcases h3n with ⟨k, rfl⟩
        have : 1 ≤ k := by omega
        omega
      have hmod4 : mod3Choose n 0 % 4 = 2 := by
        have hinv := congr_arg Prod.fst (mod3Choose_mod_four n hn2)
        have hrem : n % 6 = 0 ∨ n % 6 = 3 := by omega
        rcases hrem with hr | hr <;> simpa only [hr, mod3ChooseMod4Table] using hinv
      have hval1 : padicValNat 2 (mod3Choose n 0) = 1 := by
        have hndvd4 : ¬ 2 ^ (1 + 1) ∣ mod3Choose n 0 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_of_dvd_of_not_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hndvd4
      have hcoef : 2 ^ e - 1 + 2 ^ (e - 1) * 1 = 3 * 2 ^ (e - 1) - 1 := by
        have h2e : 2 * 2 ^ (e - 1) = 2 ^ e := mul_pow_sub_one (by omega) 2
        have := pow_pos (by norm_num : 0 < 2) (e - 1)
        omega
      simpa only [hval1, hcoef] using hlb
    · rw [ite_eq_right h3n]
      have hmod2 : mod3Choose n 0 % 2 = 1 := by
        by_cases hn1' : n = 1
        · subst hn1'
          decide
        · have hinv := congr_arg Prod.fst (mod3Choose_mod_four n (by omega))
          have hrem : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
          rcases hrem with hr | hr | hr | hr <;>
            simp only [hr, mod3ChooseMod4Table] at hinv <;>
            omega
      have hval0 : padicValNat 2 (mod3Choose n 0) = 0 := by
        have hndvd2 : ¬ 2 ∣ mod3Choose n 0 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
        exact Or.inr (Or.inr hndvd2)
      simpa only [hval0, mul_zero, add_zero] using hlb

end Cslib.NumberTheory.BooleanAxKatz
