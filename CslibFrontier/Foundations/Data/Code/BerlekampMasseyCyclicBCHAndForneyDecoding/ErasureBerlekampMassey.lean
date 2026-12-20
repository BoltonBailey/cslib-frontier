/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
import Mathlib.Tactic.Ring

/-!
# Berlekamp–Massey starting from an erasure locator

Initialize both polynomials with `Γ`, start the length at the erasure count `s`, and
process the original syndrome coefficients starting at index `s`. After every prefix
this agrees with ordinary synthesis on the coefficients of `Γ * S` starting at index
`s`, with both connection polynomials multiplied by `Γ`. The comparison polynomial
also incorporates the shift and normalization from the previous nonzero discrepancy.

This is the recurrence of [Blahut2003], Section 7.5, pp. 204–205, with `Γ` the erasure locator
and checks indexed from `0`. The length update is the one stated in the text on p. 205 (the
errors-only rule with `r` and `L` replaced by `r - ρ` and `L - ρ`, that is `L ← r - L + ρ` in
Blahut's indexing). Figure 7.10 prints `L ← r - L - ρ`, which differs.

## References

* [R. E. Blahut, *Algebraic Codes for Data Transmission*][Blahut2003], Section 7.5, pp. 201–205.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial Finset

variable {F : Type*} [Field F]

/-- State of the erasure-initialized recurrence before the next syndrome. -/
structure ErasureBMState (F : Type*) [Field F] where
  /-- Register length, including the erasures. -/
  len : ℕ
  /-- Current locator. -/
  locator : F[X]
  /-- Normalized comparison polynomial, before shifting by one. -/
  aux : F[X]

namespace ErasureBMState

/-- Extend an ordinary state by the erasure factor and absorb the saved discrepancy
and all but one power of `X` into the comparison polynomial. -/
@[expose] noncomputable def ofState (Γ : F[X]) (s : ℕ) (st : BMState F) : ErasureBMState F :=
  ⟨s + st.cur.len, Γ * st.cur.connectionPoly,
    Γ * (C st.prevDisc⁻¹ * (X ^ (st.shift - 1) * st.prev.connectionPoly))⟩

variable [DecidableEq F]

/-- Process check `r` of the original syndrome polynomial. In characteristic two
subtraction in the locator update is addition. -/
@[expose] noncomputable def step (s : ℕ) (S : F[X]) (r : ℕ) (st : ErasureBMState F) :
    ErasureBMState F :=
  let d := (st.locator * S).coeff r
  let shifted := X * st.aux
  let next := st.locator - C d * shifted
  if d ≠ 0 ∧ 2 * st.len ≤ r + s then
    ⟨r + 1 + s - st.len, next, C d⁻¹ * st.locator⟩
  else ⟨st.len, next, shifted⟩

/-- Process `m` checks at indices `s, …, s + m - 1` with initial locator `Γ`. -/
@[expose] noncomputable def run (Γ : F[X]) (s : ℕ) (S : F[X]) : ℕ → ErasureBMState F
  | 0 => ⟨s, Γ, Γ⟩
  | m + 1 => step s S (s + m) (run Γ s S m)

omit [DecidableEq F] in
private theorem discrepancy (Γ S : F[X]) (s m : ℕ) (R : LFSRConfig F) (h : R.len ≤ m) :
    (Γ * R.connectionPoly * S).coeff (s + m) =
      lfsrDiscrepancy R (fun j => (Γ * S).coeff (s + j)) m := by
  rw [mul_comm Γ, mul_assoc, poly_coeff_mul_eq_sum_range,
    lfsrDiscrepancy_eq_sum_of_le R _ _ (s + m) (by omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [LFSRConfig.coeff_connectionPoly]
  by_cases hj : j ≤ m
  · rw [Nat.add_sub_assoc hj]
  rw [R.conn_eq_zero_of_gt j (by omega), zero_mul, zero_mul]

omit [DecidableEq F] in
private theorem shift_aux (Γ : F[X]) (s : ℕ) (st : BMState F) :
    X * (ofState Γ s st).aux =
      Γ * (C st.prevDisc⁻¹ * (X ^ st.shift * st.prev.connectionPoly)) := by
  have h : X ^ st.shift = (X : F[X]) * X ^ (st.shift - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel st.shift_pos]
  rw [h, ofState]
  dsimp only
  ring

/-- A step on the raw syndromes commutes with lifting the ordinary state. -/
private theorem step_ofState (Γ S : F[X]) (s m : ℕ) (st : BMState F)
    (hlen : st.cur.len ≤ m) (hbal : st.cur.len + st.prev.len + st.shift = m + 1) :
    step s S (s + m) (ofState Γ s st) =
      ofState Γ s (bmStep st (fun j => (Γ * S).coeff (s + j)) m) := by
  let seq := fun j => (Γ * S).coeff (s + j)
  have hd : ((ofState Γ s st).locator * S).coeff (s + m) =
      lfsrDiscrepancy st.cur seq m := discrepancy Γ S s m st.cur hlen
  change _ = ofState Γ s (bmStep st seq m)
  unfold step
  rw [hd, shift_aux]
  dsimp only
  unfold bmStep
  extract_lets d newLen scale coeffs newConn nextCfg
  have hnext : nextCfg.connectionPoly = st.cur.connectionPoly -
      C scale * (X ^ st.shift * st.prev.connectionPoly) := by
    ext j
    rw [LFSRConfig.coeff_connectionPoly, coeff_sub, LFSRConfig.coeff_connectionPoly,
      coeff_C_mul, coeff_X_pow_mul', LFSRConfig.coeff_connectionPoly]
    change newConn j = _
    simp only [newConn, coeffs, Array.size_ofFn, Array.getElem_ofFn]
    by_cases hj : j < newLen + 1
    · rw [dite_eq_left hj]
      split <;> simp
    rw [dite_eq_right hj, st.cur.conn_eq_zero_of_gt j (by unfold newLen at hj; omega),
      ite_eq_left (by unfold newLen at hj; omega),
      st.prev.conn_eq_zero_of_gt (j - st.shift) (by unfold newLen at hj; omega)]
    simp
  by_cases hz : d = 0
  · rw [ite_eq_left hz]
    unfold d at hz
    simp [ofState, hz]
  rw [ite_eq_right hz]
  by_cases hj : 2 * st.cur.len ≤ m
  · rw [ite_eq_left hj]
    have h : 2 * (ofState Γ s st).len ≤ s + m + s := by simp only [ofState]; omega
    rw [ite_eq_left ⟨hz, h⟩]
    simp only [ofState, hnext, scale, map_mul, Nat.sub_self, pow_zero, one_mul]
    congr 1
    · change _ = s + newLen
      unfold newLen
      omega
    · ring
    · ring
  rw [ite_eq_right hj]
  have h : ¬2 * (ofState Γ s st).len ≤ s + m + s := by simp only [ofState]; omega
  rw [ite_eq_right (fun hp => h hp.2)]
  simp only [ofState, hnext, scale, map_mul, Nat.add_sub_cancel]
  congr 1
  · change _ = s + newLen
    unfold newLen
    omega
  · ring

/-- For any seed and every prefix length, the raw-syndrome recurrence is exactly
ordinary Berlekamp–Massey on the shifted product, lifted by the seed. -/
theorem run_eq (Γ : F[X]) (s : ℕ) (S : F[X]) (m : ℕ) :
    run Γ s S m =
      ofState Γ s (berlekampMasseyRun (fun j => (Γ * S).coeff (s + j)) m) := by
  induction m with
  | zero =>
    simp [run, berlekampMasseyRun, ofState, bmInitState, LFSRConfig.connectionPoly]
  | succ m ih =>
    rw [run, ih, berlekampMasseyRun, step_ofState]
    · exact (berlekampMasseyLFSR_generates_and_minimal _ m).1
    · exact berlekampMasseyRun_length_balance _ m

end ErasureBMState
end Cslib.Code.BerlekampMasseyBCHForney
