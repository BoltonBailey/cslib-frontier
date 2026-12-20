/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.Isolation
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Data.Nat.Size

/-!
# Coefficient Bit-Size and Dyadic Endpoint Bounds for Real-Root Isolation

This module bounds the Cauchy root bound, cleared-denominator coefficient norm, Mignotte bisection
depth, and output rational interval endpoints in terms of input length `cs.length` and an input
coefficient bit-length bound `B`.

## Main definitions

* `Cslib.RealRoot.HasCoeffBitBound`: predicate asserting `Int.natAbs q.num ≤ 2 ^ B` and
  `q.den ≤ 2 ^ B` for every `q ∈ cs`.
* `Cslib.RealRoot.coeffBitBound`: computable bit-length bound satisfying
  `HasCoeffBitBound (coeffBitBound cs) cs`.
* `Cslib.RealRoot.DyadicBounded`: predicate asserting `q = (z : ℚ) / 2 ^ e` with
  `Int.natAbs z ≤ b * 2 ^ e`.

## Main results

* `Cslib.RealRoot.cauchyBoundNat_le_of_bitBound`,
  `Cslib.RealRoot.lcmDens_le_of_bitBound`,
  `Cslib.RealRoot.natAbs_le_of_mem_clearDenomsList`,
  `Cslib.RealRoot.sqNormList_clearDenoms_le_of_bitBound`: explicit bounds on preprocessing
  quantities from `HasCoeffBitBound B cs`.
* `Cslib.RealRoot.mignotteBisectionDepth_le_of_bitBound`: unconditional polynomial bound
  `mignotteBisectionDepth cs ≤ (cs.length + 2) ^ 2 * (B + 2)`.
* `Cslib.RealRoot.DyadicBounded.den_le`, `Cslib.RealRoot.DyadicBounded.natAbs_num_le`,
  `Cslib.RealRoot.refineLeftRoot_dyadicBounded`, and `Cslib.RealRoot.isolateRoots_dyadicBounded`:
  dyadic numerator and denominator bounds on all endpoints produced by Sturm bisection.

## References

`HasCoeffBitBound`, `DyadicBounded`, and `mignotteBisectionDepth_le_of_bitBound` are this
library's own construction on top of the root-separation ingredients below.

* [BasuPollackRoy2006], Theorem 2.50, p. 52 (Sturm counting ingredient; §10.2 Algorithm 10.4 on
  pp. 373–374 is related work)
* [Mahler1964], pp. 257–262 (discriminant/Mahler-measure separation ingredient; equation locator
  unverified)
* [Mignotte1982], Theorem 3 (pp. 260–261) and Theorem 5 with integral corollary (p. 262; Landau
  norm comparison and root-separation ingredients)
-/

public section

namespace Cslib.RealRoot

open Polynomial

/-- Every rational entry `q ∈ cs` has numerator and denominator bounded by `2 ^ B`. -/
@[expose] def HasCoeffBitBound (B : ℕ) (cs : List ℚ) : Prop :=
  ∀ q ∈ cs, Int.natAbs q.num ≤ 2 ^ B ∧ q.den ≤ 2 ^ B

/-- Computable bit-length bound on all numerators and denominators in `cs`. -/
@[expose] def coeffBitBound (cs : List ℚ) : ℕ :=
  cs.foldl (fun acc q => max acc (max (Int.natAbs q.num).size q.den.size)) 0

/-- Every coefficient list `cs` satisfies `HasCoeffBitBound (coeffBitBound cs) cs`. -/
theorem hasCoeffBitBound_coeffBitBound (cs : List ℚ) :
    HasCoeffBitBound (coeffBitBound cs) cs := fun q hq => by
  have hmax : max q.num.natAbs.size q.den.size ≤ coeffBitBound cs := by
    simpa only [coeffBitBound, List.foldl_map] using
      List.mem_le_foldl_max (a := 0)
        (List.mem_map_of_mem (f := fun r : ℚ => max r.num.natAbs.size r.den.size) hq)
  constructor <;> exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right zero_lt_two (by omega))

/-- `HasCoeffBitBound B` is preserved by `CoeffList.trim`. -/
theorem HasCoeffBitBound.trim {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    HasCoeffBitBound B (CoeffList.trim cs) :=
  fun q hq => hB q ((CoeffList.trim_sublist cs).subset hq)

private theorem maxAbsList_le_two_pow {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    maxAbsList cs ≤ (2 : ℚ) ^ B := by
  induction cs with
  | nil => positivity
  | cons q qs ih =>
    refine max_le ?_ (ih fun r hr => hB r (List.mem_cons_of_mem q hr))
    rw [← Rat.num_div_den q, abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact (div_le_self (by positivity) (by exact_mod_cast q.den_pos)).trans
      (by exact_mod_cast (hB q List.mem_cons_self).1)

/-- Upper bound `cauchyBoundNat cs ≤ 2 ^ (2 * B) + 2` under `HasCoeffBitBound B cs`. -/
theorem cauchyBoundNat_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    cauchyBoundNat cs ≤ 2 ^ (2 * B) + 2 := by
  let t := CoeffList.trim cs
  dsimp only [cauchyBoundNat]
  split_ifs with hlen
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · obtain ⟨l, lc, hlc0, hteq⟩ := (CoeffList.isTrimmed_trim cs).exists_append_singleton
      (fun hnil => by simp [hnil] at hlen)
    rw [show Option.getD t.getLast? 1 = lc by simp [t, hteq]]
    have hdiv : maxAbsList t.dropLast / |lc| ≤ (2 : ℚ) ^ (2 * B) := by
      rw [div_le_iff₀ (abs_pos.mpr hlc0), ← Rat.num_div_den lc, abs_div, Nat.abs_cast,
        ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr lc.den_pos), two_mul, pow_add]
      exact (mul_le_mul (maxAbsList_le_two_pow fun q hq => hB.trim q (List.dropLast_subset t hq))
        (by exact_mod_cast (hB.trim lc (by simp [hteq])).2) (by positivity) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hlc0)))
    let b := maxAbsList t.dropLast / |lc| + 1
    have hmul : (b.num.natAbs : ℚ) ≤ (b.den * (2 ^ (2 * B) + 1) : ℕ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr
        (add_nonneg (div_nonneg (maxAbsList_nonneg _) (abs_nonneg _)) zero_le_one)),
        Nat.cast_mul, ← div_le_iff₀' (Nat.cast_pos.mpr b.den_pos), Rat.num_div_den]
      push_cast
      linarith
    exact Nat.add_le_add_right (Nat.div_le_of_le_mul (by exact_mod_cast hmul)) 1

/-- Logarithmic bound `Nat.clog 4 (cauchyBoundNat cs) ≤ B + 1` under `HasCoeffBitBound B cs`. -/
theorem clog4_cauchyBoundNat_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    Nat.clog 4 (cauchyBoundNat cs) ≤ B + 1 :=
  Nat.clog_le_of_le_pow <| by
    have hcb : cauchyBoundNat cs ≤ 4 ^ B + 2 := pow_mul 2 2 B ▸ cauchyBoundNat_le_of_bitBound hB
    have : 1 ≤ 4 ^ B := Nat.one_le_pow B 4 (by decide)
    simp only [pow_succ]; omega

/-- `lcmDens cs ≤ 2 ^ (cs.length * B)` under `HasCoeffBitBound B cs`. -/
theorem lcmDens_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    lcmDens cs ≤ 2 ^ (cs.length * B) := by
  induction cs with
  | nil => simp [lcmDens]
  | cons q qs ih =>
    rw [lcmDens, List.length_cons, Nat.add_one_mul, add_comm, pow_add]
    exact (Nat.lcm_le_mul q.den_pos (one_le_lcmDens qs)).trans
      (Nat.mul_le_mul (hB q List.mem_cons_self).2 (ih fun r hr => hB r (List.mem_cons_of_mem q hr)))

/-- Every cleared-denominator integer coefficient of `cs` has absolute value at most
`2 ^ ((cs.length + 1) * B)` under `HasCoeffBitBound B cs`. -/
theorem natAbs_le_of_mem_clearDenomsList {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs)
    {z : ℤ} (hz : z ∈ (clearDenomsList cs).2) : Int.natAbs z ≤ 2 ^ ((cs.length + 1) * B) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_one_mul, add_comm, pow_add]
  exact Nat.mul_le_mul (hB q hq).1 ((Nat.div_le_self _ _).trans (lcmDens_le_of_bitBound hB))

/-- Upper bound on cleared-denominator `sqNormList` under `HasCoeffBitBound B cs`. -/
theorem sqNormList_clearDenoms_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    sqNormList (Prod.snd (clearDenomsList (CoeffList.trim cs))) ≤
      cs.length * 4 ^ ((cs.length + 1) * B) := by
  rw [sqNormList, ← List.foldl_map, ← List.sum_eq_foldl]
  refine (List.sum_le_length_nsmul _ (4 ^ ((cs.length + 1) * B))
    (List.forall_mem_map.2 fun a ha => ?_)).trans ?_
  · rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_right_comm]
    exact Nat.pow_le_pow_left ((natAbs_le_of_mem_clearDenomsList hB.trim ha).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right B
        (Nat.succ_le_succ (CoeffList.length_trim_le cs))))) 2
  · simpa only [clearDenomsList, List.length_map, Nat.nsmul_eq_mul] using
      Nat.mul_le_mul_right _ (CoeffList.length_trim_le cs)

/-- Logarithmic bound on `sqNormList (clearDenomsList (CoeffList.trim cs)).2`
under `HasCoeffBitBound B cs`. -/
theorem clog4_sqNormList_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    Nat.clog 4 (sqNormList (Prod.snd (clearDenomsList (CoeffList.trim cs)))) ≤
      cs.length + (cs.length + 1) * B :=
  Nat.clog_le_of_le_pow <| (sqNormList_clearDenoms_le_of_bitBound hB).trans <| by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1 < 4)).le

/-- Unconditional polynomial upper bound on `mignotteBisectionDepth cs` in terms of `cs.length`
and an input coefficient bit-length bound `B`. -/
theorem mignotteBisectionDepth_le_of_bitBound {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs) :
    mignotteBisectionDepth cs ≤ (cs.length + 2) ^ 2 * (B + 2) := by
  by_cases hd : 2 ≤ (ofCoeffList cs).natDegree
  · have hdn : (ofCoeffList cs).natDegree ≤ cs.length :=
      (natDegree_ofCoeffList_le cs).trans (Nat.sub_le _ _)
    nlinarith [mignotteBisectionDepth_le cs hd, clog4_cauchyBoundNat_le_of_bitBound hB,
      clog4_sqNormList_le_of_bitBound hB, Nat.sub_le (ofCoeffList cs).natDegree 1,
      Nat.clog_le_of_le_pow (hdn.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)]
  · simp [mignotteBisectionDepth_eq_zero_of_natDegree_le_one (cs := cs) (by omega)]

/-- Predicate asserting that `q : ℚ` is a dyadic rational `z / 2 ^ e` with `|z| ≤ b * 2 ^ e`. -/
def DyadicBounded (b e : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ e ∧ Int.natAbs z ≤ b * 2 ^ e

/-- Any natural number `(b : ℚ)` satisfies `DyadicBounded b 0`. -/
theorem DyadicBounded.of_nat (b : ℕ) : DyadicBounded b 0 (b : ℚ) :=
  ⟨b, by simp, by simp⟩

/-- `-(b : ℚ)` satisfies `DyadicBounded b 0`. -/
theorem DyadicBounded.of_neg_nat (b : ℕ) : DyadicBounded b 0 (-(b : ℚ)) :=
  ⟨-b, by simp, by simp⟩

/-- Monotonicity of `DyadicBounded` in the exponent `e ≤ e'`. -/
theorem DyadicBounded.mono {b e e' : ℕ} {q : ℚ} (hq : DyadicBounded b e q) (he : e ≤ e') :
    DyadicBounded b e' q := by
  obtain ⟨z, rfl, hz⟩ := hq
  refine ⟨z * (2 : ℤ) ^ (e' - e), (div_eq_div_iff (by positivity) (by positivity)).2 <| by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← pow_add,
      Nat.sub_add_cancel he], ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
  exact (Nat.mul_le_mul_right _ hz).trans_eq (by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le he])

/-- Midpoint rule: if `u` and `v` satisfy `DyadicBounded b e`, then `(u + v) / 2` satisfies
`DyadicBounded b (e + 1)`. -/
theorem DyadicBounded.mid {b e : ℕ} {u v : ℚ}
    (hu : DyadicBounded b e u) (hv : DyadicBounded b e v) :
    DyadicBounded b (e + 1) ((u + v) / 2) := by
  rcases hu, hv with ⟨⟨zu, rfl, hzu⟩, ⟨zv, rfl, hzv⟩⟩
  refine ⟨zu + zv, by simp only [← add_div, div_div, pow_succ, Int.cast_add],
    (Int.natAbs_add_le zu zv).trans ?_⟩
  rw [pow_succ, ← mul_assoc, mul_two]
  exact Nat.add_le_add hzu hzv

/-- Denominator bound `q.den ≤ 2 ^ e` for any `DyadicBounded b e q`. -/
theorem DyadicBounded.den_le {b e : ℕ} {q : ℚ} (hq : DyadicBounded b e q) :
    q.den ≤ 2 ^ e := by
  obtain ⟨z, rfl, _⟩ := hq
  refine Nat.le_of_dvd (Nat.pow_pos zero_lt_two) (Int.ofNat_dvd.mp ?_)
  simpa [Rat.divInt_eq_div] using Rat.den_dvd z ((2 : ℤ) ^ e)

/-- Numerator magnitude bound `Int.natAbs q.num ≤ b * 2 ^ e` for any `DyadicBounded b e q`. -/
theorem DyadicBounded.natAbs_num_le {b e : ℕ} {q : ℚ} (hq : DyadicBounded b e q) :
    Int.natAbs q.num ≤ b * 2 ^ e := by
  obtain ⟨z, rfl, hz⟩ := hq
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) (Int.natAbs_dvd_natAbs.mpr ?_)).trans hz
    simpa [Rat.divInt_eq_div] using Rat.num_dvd z (b := (2 : ℤ) ^ e) (by positivity)

/-- Dyadic bound for `refineLeftLoop`: starting from `DyadicBounded b e` endpoints, `fuel` steps
produce endpoints satisfying `DyadicBounded b (e + fuel)`. -/
theorem refineLeftLoop_dyadicBounded (t : List ℚ) (seq : List (List ℚ)) :
    ∀ (fuel b e : ℕ) (u v : ℚ) (vu : ℕ),
      DyadicBounded b e u → DyadicBounded b e v →
      let I := refineLeftLoop t seq fuel u v vu
      DyadicBounded b (e + fuel) I.lower ∧ DyadicBounded b (e + fuel) I.upper
  | 0, _, _, _, _, _, hu, hv => ⟨hu, hv⟩
  | fuel + 1, b, e, u, v, vu, hu, hv => by
    dsimp only [refineLeftLoop]
    split_ifs
    · exact ⟨(hu.mid hv).mono (by omega), hv.mono (by omega)⟩
    · exact ⟨(hu.mid hv).mono (by omega), (hu.mid hv).mono (by omega)⟩
    · simpa only [Nat.add_right_comm e 1 fuel, Nat.add_assoc] using
        refineLeftLoop_dyadicBounded t seq fuel b (e + 1) u _ vu (hu.mono (by omega)) (hu.mid hv)

/-- Dyadic bound for `refineLeftRoot`: starting from `DyadicBounded b e` endpoints, `fuel` steps
produce endpoints satisfying `DyadicBounded b (e + fuel)`. -/
theorem refineLeftRoot_dyadicBounded (t : List ℚ) (seq : List (List ℚ))
    (fuel b e : ℕ) (u v : ℚ) (vu : ℕ)
    (hu : DyadicBounded b e u) (hv : DyadicBounded b e v) :
    let I := refineLeftRoot t seq fuel u v vu
    DyadicBounded b (e + fuel) I.lower ∧ DyadicBounded b (e + fuel) I.upper := by
  dsimp only [refineLeftRoot]
  split_ifs
  · exact ⟨hv.mono (by omega), hv.mono (by omega)⟩
  · exact ⟨hu.mono (by omega), hv.mono (by omega)⟩
  · exact refineLeftLoop_dyadicBounded t seq fuel b e u v vu hu hv

/-- Dyadic bound for `isolateIoc`: starting from `DyadicBounded b e` endpoints, every returned
interval has endpoints satisfying `DyadicBounded b (e + fuel + depthBound)`. -/
theorem isolateIoc_dyadicBounded (t : List ℚ) (seq : List (List ℚ)) (depthBound : ℕ) :
    ∀ (fuel b e : ℕ) (u v : ℚ) (vu vv : ℕ),
      DyadicBounded b e u → DyadicBounded b e v →
      ∀ I ∈ isolateIoc t seq depthBound fuel u v vu vv,
        DyadicBounded b (e + fuel + depthBound) I.lower ∧
          DyadicBounded b (e + fuel + depthBound) I.upper
  | fuel, b, e, u, v, vu, vv, hu, hv => by
    rw [isolateIoc.eq_def]
    dsimp only
    split_ifs
    · simp
    · simpa only [List.mem_singleton, forall_eq] using
        (refineLeftRoot_dyadicBounded t seq depthBound b e u v vu hu hv).imp
          (·.mono (by omega)) (·.mono (by omega))
    · cases fuel with
      | zero => simp
      | succ fuel' =>
        rw [← Nat.add_assoc e fuel' 1, Nat.add_right_comm e fuel' 1]
        exact List.forall_mem_append.2
          ⟨isolateIoc_dyadicBounded _ _ _ fuel' b (e + 1) u _ vu _
              (hu.mono (by omega)) (hu.mid hv),
            isolateIoc_dyadicBounded _ _ _ fuel' b (e + 1) _ v _ vv
              (hu.mid hv) (hv.mono (by omega))⟩

/-- Unconditional dyadic endpoint bound: every interval in `isolateRoots cs` has endpoints of the
form `z / 2 ^ (2 * mignotteBisectionDepth cs)` with
`Int.natAbs z ≤ cauchyBoundNat cs * 2 ^ (2 * mignotteBisectionDepth cs)`. -/
theorem isolateRoots_dyadicBounded (cs : List ℚ) :
    ∀ I ∈ isolateRoots cs,
      DyadicBounded (cauchyBoundNat cs) (2 * mignotteBisectionDepth cs) I.lower ∧
        DyadicBounded (cauchyBoundNat cs) (2 * mignotteBisectionDepth cs) I.upper := by
  dsimp only [isolateRoots]
  split_ifs
  · simp
  · simpa only [zero_add, two_mul] using
      isolateIoc_dyadicBounded _ _ _ _ (cauchyBoundNat cs) 0 _ _ _ _ (.of_neg_nat _) (.of_nat _)

end Cslib.RealRoot
