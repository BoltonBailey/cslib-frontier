/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.BerlekampMasseyQueries
public import CslibFrontier.Algorithms.Lean.Query.Arith.EuclidKeyEquation
public import CslibFrontier.Algorithms.Lean.Query.Arith.Forney
public import CslibFrontier.Algorithms.Lean.Query.Arith.GRSSyndrome
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomon
import CslibFrontier.Foundations.Algebra.Polynomial.Degree

/-!
# Field queries for generalized Reed–Solomon decoding

## Main definitions

* `Cslib.Query.grsDecodeEuclid` returns the error word for the canonical parity-check
  matrix with locators `loc`, column multipliers `v` and `r = d - 1` rows. It computes
  all syndrome coefficients, runs Euclid and uses the degree of the unnormalized
  locator to choose the length of the Forney pass.

* `Cslib.Query.grsDecodeBM` uses the polynomial-pair Berlekamp–Massey algorithm
  with the same syndrome and Forney passes.

## Main results

* `Cslib.Query.grsDecodeEuclid_spec` and `Cslib.Query.grsDecodeBM_spec` prove recovery
  through half the redundancy.
  The original explicit bound counts additions, subtractions, multiplications and
  inversions at unit cost under the honest field oracle. The three terms count
  syndrome computation, key equation solution and Forney recovery. Copying coefficients,
  zero tests, indexing and control flow are free. No machine running time is asserted.

## References

* [Roth2006], §6.6, Figure 6.2 and field-operation bounds on pp. 195–196,
  Figure 6.5 on p. 200 and §6.7.5, p. 204.
-/

public section

namespace Cslib.Query

open Cslib.ForMathlib.Fin (zeroPadNat)
open Cslib.ForMathlib.Polynomial (findGreatest_coeff_ne_zero)
open FieldQuery Polynomial PolynomialEuclid Code Code.BerlekampMasseyBCHForney

variable {F : Type} {n r : ℕ}

/-- Recover the error word from `w` using all `r` parity checks. The syndrome vector
is padded with zeros beyond position `r`. The degree scan uses only equality with zero,
and neither the error count nor the codeword is supplied. -/
def grsDecodeEuclid [Zero F] [One F] [DecidableEq F] (loc : Fin n → F) (r : ℕ)
    (v w : Fin n → F) : FreeM (FieldQuery F) (Fin n → F) := do
  let s ← grsSyndrome loc r v w
  let p ← euclidKeyEquation r (zeroPadNat s)
  let L := Nat.findGreatest (fun i => p.companion i ≠ 0) r
  forney L loc v p.companion p.remainder

/-- For distinct nonzero locators and nonzero weights, [Roth2006], Figure 6.2
recovers every error word of weight at most `⌊r / 2⌋`. At weight zero only syndrome
computation makes queries. The explicit count uses the actual error weight. -/
theorem grsDecodeEuclid_spec [Field F] [DecidableEq F] {loc v c e : Fin n → F}
    (hn : ∀ i, loc i ≠ 0)
    (hi : Function.Injective loc) (hv : ∀ i, v i ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r)) (he : 2 * cyclicWordWeight e ≤ r) :
    let prog := grsDecodeEuclid loc r v (c + e)
    let t := cyclicWordWeight e
    prog.eval honest = e ∧
      prog.countQueries honest ≤ n * r * 2 + (2 * t * (4 * (r + 1) + 2) + n * (12 * t)) := by
  let S := bchSyndromePrefix loc 0 r ((c + e) * v)
  let out := row (X ^ r) S (stopIndex (X ^ r) S ((r + 1) / 2) + 1)
  have hS : S.degree < ↑r := bchSyndromePrefix_degree_lt _ _ _ _
  have hab : S.degree < (X ^ r : F[X]).degree := by rwa [degree_X_pow]
  obtain ⟨hp, hd, hg, hcop⟩ := grs_key_equation hn hi hv hc e
  have ht' : cyclicWordWeight e ≤ (X ^ r : F[X]).natDegree / 2 := by
    rw [natDegree_X_pow]
    omega
  obtain ⟨a, ha, ht, hr⟩ := approximation_at_half hab hcop hp.2
    (hd.le.trans ht') (hg.trans_le (Nat.cast_le.mpr (by omega)))
  rw [natDegree_X_pow] at ht hr
  rw [ht, natDegree_C_mul ha] at hd
  rw [hr, degree_C_mul ha] at hg
  have hscan := findGreatest_coeff_ne_zero (p := out.t) (r := r) (hd.le.trans (by omega))
  obtain ⟨heval, hcost⟩ := euclidKeyEquation_spec hS
  rw [hd, ← FreeM.countQueries_eq_cost_one] at hcost
  simp only [grsDecodeEuclid, FreeM.eval_bind, FreeM.countQueries_bind,
    zeroPadNat_eval_grsSyndrome, countQueries_grsSyndrome]
  rw [heval, hscan, hd]
  constructor
  · rw [eval_forney loc v hd.le hg]
    change grsForneyErrors loc v ⟨out.t, out.r⟩ = e
    rw [← grsForneyErrors_scale _ _ _ ha, ← ht, ← hr]
    exact grsForneyErrors_eq hn hi hv e
  · exact Nat.add_le_add_left (Nat.add_le_add hcost (countQueries_forney_le _ _ _ _ _ _)) _

/-- Recover errors by synthesizing a minimal recurrence, then applying Forney's
formula at the roots of its connection polynomial. -/
def grsDecodeBM [Zero F] [One F] [DecidableEq F] (loc : Fin n → F) (r : ℕ)
    (v w : Fin n → F) : FreeM (FieldQuery F) (Fin n → F) := do
  let s ← grsSyndrome loc r v w
  let p ← RecurrencePair.synthesizeQuery (zeroPadNat s) r
  let L := Nat.findGreatest (fun i => p.σ i ≠ 0) r
  forney L loc v p.σ p.ω

/-- Correctness and original field-query bound with Figure 6.5 in the key-equation
step. Synthesis and Forney recovery cost zero queries on the zero syndrome. -/
theorem grsDecodeBM_spec [Field F] [DecidableEq F] {loc v c e : Fin n → F}
    (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc) (hv : ∀ i, v i ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r)) (he : 2 * cyclicWordWeight e ≤ r) :
    let prog := grsDecodeBM loc r v (c + e)
    let t := cyclicWordWeight e
    prog.eval honest = e ∧
      prog.countQueries honest ≤ n * r * 2 + (17 * r * t + n * (12 * t)) := by
  obtain ⟨_, hd, hg, _⟩ := grs_key_equation hn hi hv hc e
  obtain ⟨_, hs, ho⟩ := grs_keySolvers hn hi hv hc he
  have hcost := RecurrencePair.count_synthesizeQuery_le
    (bchSyndromePrefix loc 0 r ((c + e) * v)) r
  have hscan := findGreatest_coeff_ne_zero (p := (grsErrorPair loc v e).σ) (r := r)
    (hd.le.trans (by omega))
  rw [hs, ho] at hcost
  simp only [grsDecodeBM, FreeM.eval_bind, FreeM.countQueries_bind, zeroPadNat_eval_grsSyndrome,
    countQueries_grsSyndrome, RecurrencePair.eval_synthesizeQuery, hs, hscan, hd]
  constructor
  · rw [eval_forney loc v hd.le hg]
    exact grsForneyErrors_eq hn hi hv e
  · exact Nat.add_le_add_left (Nat.add_le_add hcost (countQueries_forney_le _ _ _ _ _ _)) _

end Cslib.Query

open Cslib.Code Cslib.Code.BerlekampMasseyBCHForney

-- Three checks over F₅. The weighted codeword is the vector of evaluation
-- points, even though the column weights are not a power of the points.
open Cslib.Query Cslib.Query.FieldQuery in
private example :
    let inst : Fact (Nat.Prime 5) := ⟨by decide⟩
    let loc : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
    let v : Fin 4 → ZMod 5 := ![2, 3, 2, 4]
    let c : Fin 4 → ZMod 5 := ![3, 4, 4, 1]
    let e : Fin 4 → ZMod 5 := ![0, 2, 0, 0]
    (grsDecodeBM loc 3 v c).eval honest = 0 ∧
    (grsDecodeEuclid loc 3 v (c + e)).eval honest = e ∧
    (grsDecodeBM loc 3 v (c + e)).eval honest = e := by
  intro inst loc v c e
  have hn : ∀ i, loc i ≠ 0 := by decide +revert
  have hi : Function.Injective loc := by
    change ∀ i j, loc i = loc j → i = j
    decide +revert
  have hv : ∀ i, v i ≠ 0 := by decide +revert
  have hc : c ∈ parityCheckCode (grsParityCheck loc v 3) := by
    apply mem_parityCheckCode_grsParityCheck.mpr
    intro j hj
    interval_cases j <;> decide +revert
  have he : 2 * cyclicWordWeight e ≤ 3 := by decide +revert
  have hz : 2 * cyclicWordWeight (0 : Fin 4 → ZMod 5) ≤ 3 := by simp [cyclicWordWeight]
  exact ⟨by simpa using (grsDecodeBM_spec hn hi hv hc hz).1,
    (grsDecodeEuclid_spec hn hi hv hc he).1, (grsDecodeBM_spec hn hi hv hc he).1⟩
