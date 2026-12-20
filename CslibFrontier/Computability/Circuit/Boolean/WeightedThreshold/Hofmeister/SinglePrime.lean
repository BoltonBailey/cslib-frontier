/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Ring

/-!
# Single-prime symmetric-truncation Hofmeister bundle and `O(d)` precision schedule

Formalizes the arithmetic core of the single-prime DAG-shared Hofmeister weight-reduction
compiler (`THR^d → MAJ^{d+1}`):

* **Symmetric dyadic truncation & single-prime atomic bundle (`hofAtomicBundle`):**
  For a `k`-input integer-weight threshold gate `op` with bit-width bound `B`, every integer
  coefficient is truncated symmetrically (`hofTrunc2`), paired across consecutive scales into
  mixed-radix coefficients `hofMixedCoeff`, and checked modulo each prime `p` in an explicit
  Chebyshev-bounded prime pool `hofPrimePool k t` using `2 * (k + 1)` wrap-safe shifted small-weight
  threshold gates (`hofBlockGates`). The raw hit count satisfies the sandwich bound
  `offset + t * op(x) ≤ sum ≤ offset + t * op(x) + hofCollisionBound k B`
  (`hitCount_hofAtomicBundle_bounds`).
* **Adversarial signed-perturbation invariance (`signed_perturbation_threshold_iff`):**
  For any integer linear form with bounded `ℓ₁`-weight `W` on perturbed coordinates whose values
  lie in `[t * y_i, t * y_i + E]`, taking `t ≥ 2 * W * E + 1` and shifting the scaled threshold
  down by `W * E` recovers the exact sign-independent integer threshold predicate.
* **Linear-degree `O(d)` precision schedule (`hofLayerPrecision`, `hofDagSizeBound`,
  `hofDagWireBound`):**
  Iterating the perturbation precision top-down over `d` layers gives
  `O((n + s + K + B + 2)^{O(d)})` gate-count and wire-count upper bounds
  (`hofDagSizeBound_le_linear_deg`, `hofDagWireBound_le_linear_deg`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.hofAtomicBundle`: executable single-prime
  symmetric-truncation bundle for an `IntThreshold.Op`.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofLayerPrecision`: top-down layer precision schedule.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofDagSizeBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.hofDagWireBound`: explicit `O(d)`-degree gate-count
  and wire-count upper bounds for the depth-`d` DAG compiler.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.hitCount_hofAtomicBundle_bounds`: exact lower bound
  and prime-collision upper bound on the active gate count of `hofAtomicBundle`.
* `Cslib.Circuits.Boolean.WeightedThreshold.signed_perturbation_threshold_iff`: sign-independent
  adversarial perturbation invariance for integer linear thresholds.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofDagSizeBound_le_linear_deg`,
  `Cslib.Circuits.Boolean.WeightedThreshold.hofDagWireBound_le_linear_deg`: `O(d)`-degree
  polynomial upper bounds on `hofDagSizeBound` and `hofDagWireBound`.

## References

* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), 1992, pp. 277–300][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-! ### 1. Symmetric truncation, prime pool, and atomic bundle definitions -/

/-- Symmetric dyadic truncation `sgn(z) * (z.natAbs / 2 ^ j)`, satisfying
`|hofTrunc2 z j - 2 * hofTrunc2 z (j + 1)| ≤ 1` and `hofTrunc2 z J = 0` whenever
`z.natAbs < 2 ^ J`. -/
@[expose] def hofTrunc2 (z : ℤ) (j : ℕ) : ℤ :=
  if 0 ≤ z then ((z.natAbs / 2 ^ j : ℕ) : ℤ) else -((z.natAbs / 2 ^ j : ℕ) : ℤ)

/-- Number of dyadic shifts `J(k, B) = B + ⌊log₂(3 k + 6)⌋ + 1`. -/
@[expose] def hofShiftCount (k B : ℕ) : ℕ :=
  B + Nat.log 2 (3 * k + 6) + 1

/-- Bit-length bound `L(k, B)` on nonzero packed differences `|M_j(x) - ((2 k + 3) v + d)|`. -/
@[expose] def hofLogBound (k B : ℕ) : ℕ :=
  hofShiftCount k B + Nat.log 2 ((k + 3) ^ 2) + 1

/-- Minimum prime floor `(2 k + 5) * (k + 1)` ensuring all targets lie strictly inside `(0, p)`. -/
@[expose] def hofPrimeFloor (k : ℕ) : ℕ :=
  (2 * k + 5) * (k + 1)

/-- False-positive prime collision bound across all `J * (k + 1) * (k + 2)` candidate triples. -/
@[expose] def hofCollisionBound (k B : ℕ) : ℕ :=
  hofShiftCount k B * ((k + 1) * (k + 2)) *
    (hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1)))

/-- Explicit polynomial upper bound on `hofCollisionBound k B` for all `k ≤ K`. -/
@[expose] def hofCollisionCap (K B : ℕ) : ℕ :=
  (B + 3 * K + 7) * ((K + 1) * (K + 2)) * (B + 5 * K + 14)

/-- Executable deterministic prime pool of `t` distinct primes strictly above `hofPrimeFloor k`
and at most `Nat.chebyshevPrimeBound (hofPrimeFloor k + t)`. -/
@[expose] def hofPrimePool (k t : ℕ) : List ℕ :=
  ((List.range (Nat.chebyshevPrimeBound (hofPrimeFloor k + t) + 1)).filter fun p =>
    decide (hofPrimeFloor k < p) && decide p.Prime).take t

/-- `hofPrimePool k t` has no duplicates. -/
private theorem nodup_hofPrimePool (k t : ℕ) : (hofPrimePool k t).Nodup :=
  (List.nodup_range.filter _).take

/-- `hofPrimePool k t` has exact length `t`. -/
theorem length_hofPrimePool (k t : ℕ) : (hofPrimePool k t).length = t := by
  set F := hofPrimeFloor k
  set U := Nat.chebyshevPrimeBound (F + t)
  rw [hofPrimePool, List.length_take]
  refine Nat.min_eq_left ?_
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    show ((List.range (U + 1)).filter fun p => decide (F < p) && decide p.Prime).toFinset =
        Nat.primesLE U \ Nat.primesLE F by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]; grind,
    Finset.card_sdiff_of_subset fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans
        ((Nat.le_add_right F (t + 1)).trans (Nat.le_mul_of_pos_right _ (by omega)) : F ≤ U),
       (Nat.mem_primesLE.mp hp).2⟩]
  have : F + t ≤ #(Nat.primesLE U) := Nat.le_card_primesLE_mul_log (F + t)
  have : #(Nat.primesLE F) ≤ F := Nat.card_primesLE_le F
  omega

/-- Every `p ∈ hofPrimePool k t` is a prime in
`(hofPrimeFloor k, Nat.chebyshevPrimeBound (hofPrimeFloor k + t)]`. -/
theorem mem_hofPrimePool_spec {k t p : ℕ} (hp : p ∈ hofPrimePool k t) :
    p.Prime ∧ hofPrimeFloor k < p ∧ p ≤ Nat.chebyshevPrimeBound (hofPrimeFloor k + t) := by
  have hmem := List.mem_of_mem_take hp
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.2.2, hmem.2.1, by omega⟩

/-- `hofCollisionBound k B ≤ hofCollisionCap K B` whenever `k ≤ K`. -/
theorem hofCollisionBound_le_cap {k K B : ℕ} (hk : k ≤ K) :
    hofCollisionBound k B ≤ hofCollisionCap K B := by
  have hlog1 : Nat.log 2 (3 * k + 6) ≤ 3 * K + 6 := (Nat.log_le_self 2 _).trans (by omega)
  have hlog2 : Nat.log 2 ((k + 3) ^ 2) < 2 * (K + 3) :=
    Nat.log_lt_of_lt_pow (b := 2) (pow_ne_zero 2 (by omega)) <|
      (Nat.pow_lt_pow_left (lt_of_le_of_lt (by omega : k + 3 ≤ K + 3) Nat.lt_two_pow_self)
        (by decide)).trans_eq (by rw [← pow_mul, mul_comm])
  exact Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [hofShiftCount]; omega)
    (Nat.mul_le_mul (by omega) (by omega)))
    ((Nat.div_le_self _ _).trans (by dsimp only [hofLogBound, hofShiftCount]; omega))

/-- Scaled constant term `c_0 = -(k + 2) * (2 * bias + 1)`. -/
@[expose] def hofCoeff0 (k : ℕ) (bias : ℤ) : ℤ :=
  -((k + 2 : ℕ) : ℤ) * (2 * bias + 1)

/-- Scaled weight `c_i = 2 * (k + 2) * w`. -/
@[expose] def hofCoeffW (k : ℕ) (w : ℤ) : ℤ :=
  2 * ((k + 2 : ℕ) : ℤ) * w

/-- Mixed-radix truncated coefficient `hofTrunc2 c j + (2 k + 1) * hofTrunc2 c (j + 1)`. -/
@[expose] def hofMixedCoeff (k : ℕ) (c : ℤ) (j : ℕ) : ℤ :=
  hofTrunc2 c j + (2 * (k : ℤ) + 1) * hofTrunc2 c (j + 1)

/-- Lower endpoint `(2 k + 1) * v + k + 2` of the target interval for `v ∈ [1, k + 1]`. -/
@[expose] def hofIntervalLo (k v : ℕ) : ℕ :=
  (2 * k + 1) * v + k + 2

/-- Upper endpoint `(2 k + 3) * v + k + 1` of the target interval for `v ∈ [1, k + 1]`. -/
@[expose] def hofIntervalHi (k v : ℕ) : ℕ :=
  (2 * k + 3) * v + k + 1

/-- A single signed small-weight integer threshold gate on `k` Boolean inputs. -/
structure HofAtomicGate (k : ℕ) where
  /-- Integer weight vector. -/
  weight : Fin k → ℤ
  /-- Integer threshold (`threshold ≤ ∑ i, weight i * (x i).toNat`). -/
  threshold : ℤ

/-- Evaluate a `HofAtomicGate` on `x : BitString k`. -/
@[expose] def HofAtomicGate.eval {k : ℕ} (g : HofAtomicGate k) (x : BitString k) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin k, g.weight i * ((x i).toNat : ℤ))

/-- An executable single-prime Hofmeister bundle for a `k`-input integer threshold gate. -/
structure HofAtomicBundle (k : ℕ) where
  /-- Small-weight shifted threshold gates (`G^+` and `G^-` pairs). -/
  gates : List (HofAtomicGate k)
  /-- Constant shift `offset = t * J * (k + 1) ^ 2` subtracted from the raw gate sum. -/
  offset : ℕ
  /-- Prime pool size `t`. -/
  precision : ℕ

/-- Build the `2 (k + 1)` wrap-safe shifted threshold gates for a single `(p, j, v)` block. -/
@[expose] def hofBlockGates (op : IntThreshold.Op) (p j v : ℕ) : List (HofAtomicGate op.arity) :=
  let k := op.arity
  let r0 : ℕ := (hofMixedCoeff k (hofCoeff0 k op.bias) j % (p : ℤ)).toNat
  let rw : Fin k → ℕ := fun i => (hofMixedCoeff k (hofCoeffW k (op.weight i)) j % (p : ℤ)).toNat
  let lo := hofIntervalLo k v
  let hi := hofIntervalHi k v
  (List.range (k + 1)).flatMap fun q =>
    [⟨fun i => (rw i : ℤ), Int.ofNat (q * p + lo) - Int.ofNat r0⟩,
     ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * p + hi)⟩]

/-- Executable single-prime symmetric-truncation Hofmeister bundle for `op : IntThreshold.Op`
with bit-width bound `B` and precision `t`. -/
@[expose] def hofAtomicBundle (op : IntThreshold.Op) (B t : ℕ) : HofAtomicBundle op.arity :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let gates :=
    P.flatMap fun p =>
      (List.range J).flatMap fun j =>
        (List.range (k + 1)).flatMap fun idx =>
          hofBlockGates op p j (idx + 1)
  ⟨gates, t * J * (k + 1) ^ 2, t⟩

/-! ### 2. Single-prime symmetric-truncation arithmetic and bundle sandwich -/

private theorem hofTrunc2_zero (z : ℤ) : hofTrunc2 z 0 = z := by
  simp only [hofTrunc2, pow_zero, Nat.div_one]; grind

private theorem hofTrunc2_eq_zero_of_lt {z : ℤ} {j : ℕ} (h : z.natAbs < 2 ^ j) :
    hofTrunc2 z j = 0 := by
  simp only [hofTrunc2, Nat.div_eq_of_lt h, Nat.cast_zero, neg_zero, ite_self]

private theorem hofTrunc2_natAbs (z : ℤ) (j : ℕ) : (hofTrunc2 z j).natAbs = z.natAbs / 2 ^ j := by
  unfold hofTrunc2
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

private theorem hofTrunc2_step_natAbs_le (z : ℤ) (j : ℕ) :
    (hofTrunc2 z j - 2 * hofTrunc2 z (j + 1)).natAbs ≤ 1 := by
  unfold hofTrunc2
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs <;> omega

private def hofA (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofTrunc2 (hofCoeff0 op.arity op.bias) j +
    ∑ i : Fin op.arity, hofTrunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)

private def hofDelta (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x - 2 * hofA op (j + 1) x

private def hofM (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x + (2 * (op.arity : ℤ) + 1) * hofA op (j + 1) x

private theorem hofA_lincomb (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) (α : ℤ) :
    hofA op j x + α * hofA op (j + 1) x =
      (hofTrunc2 (hofCoeff0 op.arity op.bias) j +
        α * hofTrunc2 (hofCoeff0 op.arity op.bias) (j + 1)) +
        ∑ i : Fin op.arity,
          (hofTrunc2 (hofCoeffW op.arity (op.weight i)) j +
            α * hofTrunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ) := by
  simp only [hofA, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]; ring

private theorem natAbs_add_sum_bit_le {k B : ℕ} {f0 : ℤ} {f : Fin k → ℤ} {x : BitString k}
    (h0 : f0.natAbs ≤ B) (hf : ∀ i, (f i).natAbs ≤ B) :
    (f0 + ∑ i : Fin k, f i * ((x i).toNat : ℤ)).natAbs ≤ (k + 1) * B :=
  (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add h0 <| ((Int.natAbs_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ => B) fun i _ => by cases x i <;> simp [hf i]).trans_eq
      (by simp) : _ ≤ k * B)).trans_eq (by ring)

private theorem hofA_zero_eq (op : IntThreshold.Op) (x : BitString op.arity) :
    hofA op 0 x = ((op.arity + 2 : ℕ) : ℤ) *
      (2 * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) - (2 * op.bias + 1)) := by
  simp only [hofA, hofCoeff0, hofCoeffW, hofTrunc2_zero, mul_assoc, ← Finset.mul_sum]; ring

private theorem hofA_zero_ge_of_true (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op 0 x := by
  have := of_decide_eq_true hx
  exact hofA_zero_eq op x ▸ le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)

private theorem hofA_zero_le_of_false (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = false) :
    hofA op 0 x ≤ -((op.arity + 2 : ℕ) : ℤ) := by
  have := of_decide_eq_false hx
  exact hofA_zero_eq op x ▸
    (mul_le_mul_of_nonneg_left (by omega : _ ≤ (-1 : ℤ)) (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem hofCoeff_mul_lt {arity B c : ℕ} (hc : c < 2 * 2 ^ B) :
    (arity + 2) * c < 2 ^ hofShiftCount arity B := by
  rw [hofShiftCount, Nat.add_assoc, pow_add]
  exact ((Nat.mul_lt_mul_of_pos_left hc (by omega)).trans_eq (by ring)).trans <|
    Nat.mul_lt_mul_of_pos_left
      ((by omega : 2 * arity + 4 < 3 * arity + 6).trans (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.two_pow_pos B)

private theorem hofCoeff0_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) :
    (hofCoeff0 op.arity op.bias).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hb : op.bias.natAbs < 2 ^ B :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans hB))
  rw [hofCoeff0, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact hofCoeff_mul_lt (by omega)

private theorem hofCoeffW_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (i : Fin op.arity) :
    (hofCoeffW op.arity (op.weight i)).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hw : (op.weight i).natAbs < 2 ^ B := (Nat.lt_size_self _).trans_le <|
    Nat.pow_le_pow_right (by decide) <|
      (List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans ((le_max_right _ _).trans hB)
  rw [hofCoeffW, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  simpa only [show (2 : ℤ).natAbs = 2 from rfl, mul_left_comm, mul_assoc] using
    hofCoeff_mul_lt (arity := op.arity) (B := B) (c := 2 * (op.weight i).natAbs) (by omega)

private theorem hofA_shiftCount_eq_zero (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity) :
    hofA op (hofShiftCount op.arity B) x = 0 := by
  simp [hofA, hofTrunc2_eq_zero_of_lt (hofCoeff0_natAbs_lt op hB),
    fun i => hofTrunc2_eq_zero_of_lt (hofCoeffW_natAbs_lt op hB i)]

private theorem hofDelta_natAbs_le (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    (hofDelta op j x).natAbs ≤ op.arity + 1 := by
  rw [show hofDelta op j x = hofA op j x + (-2) * hofA op (j + 1) x by simp only [hofDelta]; ring,
    hofA_lincomb]
  simpa only [mul_one, neg_mul, ← sub_eq_add_neg] using
    natAbs_add_sum_bit_le (B := 1) (hofTrunc2_step_natAbs_le _ j)
      fun i => hofTrunc2_step_natAbs_le _ j

private theorem hofA_downward (op : IntThreshold.Op) {r j : ℕ} (hrj : r ≤ j)
    (x : BitString op.arity) (h : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op r x := by
  induction j, hrj using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have : (hofA op m x - 2 * hofA op (m + 1) x).natAbs ≤ op.arity + 1 := hofDelta_natAbs_le op m x
    exact ih (by omega)

private theorem hofM_eq_packed (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    hofM op j x = (2 * (op.arity : ℤ) + 3) * hofA op (j + 1) x + hofDelta op j x := by
  simp only [hofM, hofDelta]; ring

private theorem hofIntervalHi_add_one (k v : ℕ) :
    hofIntervalHi k v + 1 = hofIntervalLo k v + 2 * v := by
  simp only [hofIntervalLo, hofIntervalHi]; ring

private theorem hofIntervalHi_le_primeFloor {k v : ℕ} (hv : v ≤ k + 1) :
    hofIntervalHi k v ≤ hofPrimeFloor k :=
  (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) k) 1).trans <|
    (Nat.le_add_right _ (k + 1)).trans_eq (by dsimp only [hofPrimeFloor]; ring)

private theorem hofM_eq_interval_spec (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity)
    {v t : ℕ} (hv2 : v ≤ op.arity + 1)
    (ht1 : hofIntervalLo op.arity v ≤ t) (ht2 : t ≤ hofIntervalHi op.arity v)
    (hM : hofM op j x = (t : ℤ)) :
    hofA op (j + 1) x = (v : ℤ) ∧ ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x := by
  have hd := hofDelta_natAbs_le op j x
  have hlo : (2 * (op.arity : ℤ) + 1) * v + op.arity + 2 ≤ t := by exact_mod_cast ht1
  have hhi : (t : ℤ) ≤ (2 * op.arity + 3) * v + op.arity + 1 := by exact_mod_cast ht2
  have hpack := hM ▸ hofM_eq_packed op j x
  have h1 := lt_of_mul_lt_mul_left (a := 2 * (op.arity : ℤ) + 3) (b := v - 1)
    (c := hofA op (j + 1) x)
    (by rw [show (2 * (op.arity : ℤ) + 3) * (v - 1) =
          (2 * op.arity + 1) * v + 2 * v - 2 * op.arity - 3 by ring]
        omega) (by omega)
  have h2 := lt_of_mul_lt_mul_left (a := 2 * (op.arity : ℤ) + 3) (b := hofA op (j + 1) x)
    (c := v + 1)
    (by rw [show (2 * (op.arity : ℤ) + 3) * (v + 1) =
          (2 * op.arity + 3) * v + 2 * op.arity + 3 by ring]
        omega) (by omega)
  have hA : hofA op (j + 1) x = v := by omega
  rw [hofM, hA] at hM
  exact ⟨hA, by omega⟩

private theorem hofTransition_exists_of_true (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ∃ j < hofShiftCount op.arity B,
      ∃ v, 1 ≤ v ∧ v ≤ op.arity + 1 ∧
        ∃ t, hofIntervalLo op.arity v ≤ t ∧ t ≤ hofIntervalHi op.arity v ∧
          hofM op j x = (t : ℤ) := by
  obtain ⟨j, hj, hAj, hAj1⟩ : ∃ j < hofShiftCount op.arity B,
      ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧ hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) := by
    by_contra hall
    push Not at hall
    have hind : ∀ j ≤ hofShiftCount op.arity B, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x :=
      Nat.rec (fun _ => hofA_zero_ge_of_true op x hx) fun m ih hm =>
        Nat.cast_succ (R := ℤ) _ ▸ Int.add_one_le_of_lt (hall m (by omega) (ih (by omega)))
    have := hofA_shiftCount_eq_zero op hB x ▸ hind _ le_rfl
    omega
  have hd : (hofA op j x - 2 * hofA op (j + 1) x).natAbs ≤ op.arity + 1 := hofDelta_natAbs_le op j x
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ hofA op (j + 1) x)
  have hlo : (hofIntervalLo op.arity v : ℤ) ≤ hofM op j x := by
    simp only [hofM, hv, hofIntervalLo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega
  have hhi : hofM op j x ≤ (hofIntervalHi op.arity v : ℤ) := by
    simp only [hofM_eq_packed, hofDelta, hv, hofIntervalHi, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]; omega
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le ((Nat.cast_nonneg _).trans hlo)
  exact ⟨j, hj, v, by omega, by omega, t, Int.ofNat_le.mp (ht ▸ hlo),
    Int.ofNat_le.mp (ht ▸ hhi), ht⟩

private theorem hofTransition_unique (op : IntThreshold.Op) (x : BitString op.arity)
    {j₁ j₂ v₁ v₂ t₁ t₂ : ℕ}
    (hv₁ : 1 ≤ v₁ ∧ v₁ ≤ op.arity + 1) (hv₂ : 1 ≤ v₂ ∧ v₂ ≤ op.arity + 1)
    (ht₁ : hofIntervalLo op.arity v₁ ≤ t₁ ∧ t₁ ≤ hofIntervalHi op.arity v₁)
    (ht₂ : hofIntervalLo op.arity v₂ ≤ t₂ ∧ t₂ ≤ hofIntervalHi op.arity v₂)
    (hM₁ : hofM op j₁ x = (t₁ : ℤ)) (hM₂ : hofM op j₂ x = (t₂ : ℤ)) :
    j₁ = j₂ ∧ v₁ = v₂ ∧ t₁ = t₂ := by
  obtain ⟨hA1, h1a⟩ := hofM_eq_interval_spec op j₁ x hv₁.2 ht₁.1 ht₁.2 hM₁
  obtain ⟨hA2, h2a⟩ := hofM_eq_interval_spec op j₂ x hv₂.2 ht₂.1 ht₂.2 hM₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd (hofA_downward op (show j₁ + 1 ≤ j₂ by omega) x h2a) (by omega)
  · exact ⟨rfl, by omega, by omega⟩
  · exact absurd (hofA_downward op (show j₂ + 1 ≤ j₁ by omega) x h1a) (by omega)

private theorem hofDiff_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (j : ℕ) (x : BitString op.arity)
    {v t : ℕ} (hv2 : v ≤ op.arity + 1) (ht2 : t ≤ hofIntervalHi op.arity v) :
    (hofM op j x - (t : ℤ)).natAbs < 2 ^ hofLogBound op.arity B := by
  let k := op.arity
  have h2J : 2 ^ hofShiftCount k B = 2 * 2 ^ (B + Nat.log 2 (3 * k + 6)) :=
    (pow_succ ..).trans (mul_comm ..)
  have hH_gt : k + 1 < 2 ^ (B + Nat.log 2 (3 * k + 6)) := by
    have := h2J ▸ (Nat.lt_pow_succ_log_self one_lt_two (3 * k + 6)).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp only [hofShiftCount]; omega))
    omega
  have hdiff_lt : (hofM op j x - (t : ℤ)).natAbs < (k + 3) ^ 2 * 2 ^ hofShiftCount k B := by
    generalize 2 ^ (B + Nat.log 2 (3 * k + 6)) = H at h2J hH_gt
    have hA_le (r : ℕ) : (hofA op r x).natAbs ≤ (k + 1) * (2 ^ hofShiftCount k B / 2 ^ r) :=
      natAbs_add_sum_bit_le
        ((hofTrunc2_natAbs _ r).trans_le (Nat.div_le_div_right (hofCoeff0_natAbs_lt op hB).le))
        fun i => (hofTrunc2_natAbs _ r).trans_le
          (Nat.div_le_div_right (hofCoeffW_natAbs_lt op hB i).le)
    have hAj : (hofA op j x).natAbs ≤ (k + 1) * (2 * H) :=
      (hA_le j).trans <|
        (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans_eq (congrArg ((k + 1) * ·) h2J)
    have hAj1 : (hofA op (j + 1) x).natAbs ≤ (k + 1) * H :=
      (hA_le (j + 1)).trans (Nat.mul_le_mul_left _ <| by
        rw [h2J, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by decide)]
        exact Nat.div_le_self _ _)
    have hM : (hofM op j x).natAbs ≤ (2 * k + 3) * (k + 1) * H :=
      (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add hAj <|
        ((Int.natAbs_mul ..).trans <|
          congrArg (· * _) (by omega : (2 * (k : ℤ) + 1).natAbs = 2 * k + 1)).trans_le
          (Nat.mul_le_mul_left _ hAj1)).trans_eq (by ring)
    rw [h2J]
    exact ((Int.natAbs_sub_le (hofM op j x) (t : ℤ)).trans_eq (by simp)).trans_lt <|
      (Nat.add_lt_add_of_le_of_lt hM ((ht2.trans (hofIntervalHi_le_primeFloor hv2)).trans_lt
        (Nat.mul_lt_mul_of_pos_left hH_gt (by omega)))).trans_le <| (add_mul _ _ _).symm.trans_le <|
        (Nat.mul_le_mul_right H ((Nat.le_add_right _ (5 * k + 10)).trans_eq (by ring) :
          _ ≤ 2 * (k + 3) ^ 2)).trans_eq (by ring)
  exact (hdiff_lt.trans (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_pow_succ_log_self one_lt_two _) (Nat.two_pow_pos _))).trans_eq
    ((pow_add ..).symm.trans (congrArg (2 ^ ·) (by dsimp only [hofLogBound, k]; omega)))

private abbrev hofHit (op : IntThreshold.Op) (p j idx : ℕ) (x : BitString op.arity) : ℕ :=
  (decide (hofIntervalLo op.arity (idx + 1) ≤ (hofM op j x % (p : ℤ)).toNat ∧
    (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi op.arity (idx + 1))).toNat

private theorem card_hofPrimePool_toFinset (k t : ℕ) : (hofPrimePool k t).toFinset.card = t :=
  (List.toFinset_card_of_nodup (nodup_hofPrimePool k t)).trans (length_hofPrimePool k t)

private theorem sum_map_flatMap_toFinset {α β : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = ∑ a ∈ l.toFinset, ((f a).map g).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_toFinset _ hl]
  rfl

private theorem sum_map_flatMap_range {β : Type*} (N : ℕ) (f : ℕ → List β) (g : β → ℕ) :
    (((List.range N).flatMap f).map g).sum = ∑ i ∈ Finset.range N, ((f i).map g).sum := by
  rw [sum_map_flatMap_toFinset List.nodup_range, List.toFinset_range]

private theorem hofBlockGates_sum_eq (op : IntThreshold.Op) {p j v : ℕ}
    (hp : hofPrimeFloor op.arity < p) (hv1 : 1 ≤ v) (hv2 : v ≤ op.arity + 1)
    (x : BitString op.arity) :
    ((hofBlockGates op p j v).map fun g => (g.eval x).toNat).sum =
      (op.arity + 1) +
        (decide (hofIntervalLo op.arity v ≤ (hofM op j x % (p : ℤ)).toNat ∧
          (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi op.arity v)).toNat := by
  have hp_pos : 0 < p := (Nat.mul_pos (by omega) (by omega)).trans hp
  have hmod_lt (z : ℤ) : (z % (p : ℤ)).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg z (Nat.cast_pos.mpr hp_pos).ne')).mpr
      (Int.emod_lt_of_pos z (Nat.cast_pos.mpr hp_pos))
  have hmod_eq (z : ℤ) : ((z % (p : ℤ)).toNat : ℤ) ≡ z [ZMOD (p : ℤ)] :=
    (Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr hp_pos).ne')).symm ▸
      Int.mod_modEq z (p : ℤ)
  let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
  let rw : Fin op.arity → ℕ := fun i =>
    (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat
  let R : ℕ := r0 + ∑ i : Fin op.arity, rw i * (x i).toNat
  have hR_lt : R < (op.arity + 1) * p :=
    (Nat.add_lt_add_of_lt_of_le (hmod_lt _) ((Finset.sum_le_sum (g := fun _ => p) fun i _ => by
      cases x i <;> simp [rw, (hmod_lt _).le]).trans_eq (by simp) : _ ≤ op.arity * p)).trans_eq
      (by ring)
  have hR_mod : R % p = (hofM op j x % (p : ℤ)).toNat := by
    have hcong : (R : ℤ) ≡ hofM op j x [ZMOD (p : ℤ)] := by
      rw [Nat.cast_add, hofM, hofA_lincomb, Nat.cast_sum]
      exact Int.ModEq.add
        (by simpa only [r0, hofMixedCoeff] using
              hmod_eq (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j))
        (Int.ModEq.sum fun i _ => by
          simpa only [rw, Nat.cast_mul, hofMixedCoeff] using
            (hmod_eq (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j)).mul_right _)
    rw [← show (R : ℤ) % p = hofM op j x % p from hcong, ← Int.natCast_emod, Int.toNat_natCast]
  let lo := hofIntervalLo op.arity v
  let hi := hofIntervalHi op.arity v
  have hlo_le_hi : lo ≤ hi := Nat.lt_succ_iff.mp <|
    (Nat.lt_add_of_pos_right (by omega : 0 < 2 * v)).trans_eq
      (hofIntervalHi_add_one op.arity v).symm
  have hhi_lt_p : hi < p := (hofIntervalHi_le_primeFloor hv2).trans_lt hp
  rw [hofBlockGates, sum_map_flatMap_range]
  trans ∑ q ∈ Finset.range (op.arity + 1), (1 + (decide (q * p + lo ≤ R ∧ R ≤ q * p + hi)).toNat)
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      HofAtomicGate.eval, neg_mul, Finset.sum_neg_distrib, ← Nat.cast_mul, ← Nat.cast_sum,
      Int.ofNat_eq_natCast]
    rw [show decide (((q * p + lo : ℕ) : ℤ) - (r0 : ℤ) ≤ ((∑ i, rw i * (x i).toNat : ℕ) : ℤ)) =
        decide (q * p + lo ≤ R) from decide_eq_decide.mpr (by dsimp only [R]; omega),
      show decide ((r0 : ℤ) - ((q * p + hi : ℕ) : ℤ) ≤ -((∑ i, rw i * (x i).toNat : ℕ) : ℤ)) =
        decide (R ≤ q * p + hi) from decide_eq_decide.mpr (by dsimp only [R]; omega)]
    by_cases ha : q * p + lo ≤ R <;> by_cases hb : R ≤ q * p + hi <;> simp [ha, hb]
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ← hR_mod]
  have hdm : R / p * p + R % p = R := mul_comm p (R / p) ▸ Nat.div_add_mod R p
  rw [Finset.sum_eq_single_of_mem (R / p)
      (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp_pos).mpr hR_lt)) fun q _ hne => by
        simp only [decide_eq_false (p := q * p + lo ≤ R ∧ R ≤ q * p + hi) fun ⟨h1, h2⟩ =>
          hne (Nat.div_eq_of_lt_le (by omega) ((Nat.succ_mul q p).symm ▸ by omega)).symm,
          Bool.toNat_false],
    show decide (R / p * p + lo ≤ R ∧ R ≤ R / p * p + hi) = decide (lo ≤ R % p ∧ R % p ≤ hi) from
      decide_eq_decide.mpr (by omega)]

private theorem hofModInterval_iff_exists_dvd {k v p : ℕ} {M : ℤ}
    (hp : hofPrimeFloor k < p) (hv2 : v ≤ k + 1) :
    (hofIntervalLo k v ≤ (M % (p : ℤ)).toNat ∧ (M % (p : ℤ)).toNat ≤ hofIntervalHi k v) ↔
      ∃ t ∈ Finset.Icc (hofIntervalLo k v) (hofIntervalHi k v), (p : ℤ) ∣ M - (t : ℤ) := by
  have hp_pos : (0 : ℤ) < p := by dsimp only [hofPrimeFloor] at hp; omega
  have hhi_lt : hofIntervalHi k v < p := (hofIntervalHi_le_primeFloor hv2).trans_lt hp
  refine ⟨fun h => ⟨(M % (p : ℤ)).toNat, Finset.mem_Icc.mpr h, ⟨M / p, by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg M hp_pos.ne')]
        have := Int.emod_add_mul_ediv M p
        omega⟩⟩,
    fun ⟨t, ht, hdvd⟩ => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      rw [(Int.modEq_iff_dvd.mpr (by simpa [dvd_sub_comm] using hdvd)).symm,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      exact ⟨h1, h2⟩⟩

private theorem card_hofPrimePool_dvd_le {k t L : ℕ} {z : ℤ} (hz : z ≠ 0) (hlt : z.natAbs < 2 ^ L) :
    ((hofPrimePool k t).toFinset.filter fun p : ℕ => (p : ℤ) ∣ z).card ≤
      L / max 1 (Nat.log 2 (hofPrimeFloor k + 1)) := by
  set S := (hofPrimePool k t).toFinset.filter fun p : ℕ => (p : ℤ) ∣ z
  have hlogPos : 1 ≤ Nat.log 2 (hofPrimeFloor k + 1) :=
    Nat.log_pos one_lt_two <| Nat.succ_le_succ <|
      (by omega : 1 ≤ 2 * k + 5).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hprod : (2 ^ Nat.log 2 (hofPrimeFloor k + 1)) ^ S.card ≤ z.natAbs :=
    (Finset.prod_const _).symm.trans_le <| (Finset.prod_le_prod fun p hp =>
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)).trans
        (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2.1).trans
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Finset.prod_primes_dvd (s := S) _
        (fun p hp =>
          (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).1.prime)
        fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2))
  rw [max_eq_right hlogPos]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr <| Nat.le_of_lt <|
    (Nat.pow_lt_pow_iff_right one_lt_two).mp ((pow_mul' ..).trans_lt (hprod.trans_lt hlt))

private theorem hofAtomicBundle_rawSum_eq (op : IntThreshold.Op) (B t : ℕ)
    (x : BitString op.arity) :
    ((hofAtomicBundle op B t).gates.map fun g => (g.eval x).toNat).sum =
      (hofAtomicBundle op B t).offset +
        ∑ p ∈ (hofPrimePool op.arity t).toFinset,
          ∑ j ∈ Finset.range (hofShiftCount op.arity B),
            ∑ idx ∈ Finset.range (op.arity + 1), hofHit op p j idx x := by
  rw [hofAtomicBundle, sum_map_flatMap_toFinset (nodup_hofPrimePool op.arity t)]
  simp_rw [sum_map_flatMap_range]
  trans ∑ p ∈ (hofPrimePool op.arity t).toFinset,
      ∑ j ∈ Finset.range (hofShiftCount op.arity B),
        ∑ idx ∈ Finset.range (op.arity + 1), ((op.arity + 1) + hofHit op p j idx x)
  · exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun idx hidx => hofBlockGates_sum_eq op
        (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1 (Nat.succ_pos _)
        (Finset.mem_range.mp hidx) x
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      card_hofPrimePool_toFinset, sq, mul_assoc]; ring

private theorem hofAtomicBundle_hitSum_ge (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (t : ℕ) (x : BitString op.arity) :
    t * (IntThreshold.interpretation op x).toNat ≤
      ∑ p ∈ (hofPrimePool op.arity t).toFinset,
        ∑ j ∈ Finset.range (hofShiftCount op.arity B),
          ∑ idx ∈ Finset.range (op.arity + 1), hofHit op p j idx x := by
  cases hx : IntThreshold.interpretation op x with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ := hofTransition_exists_of_true op hB x hx
    rw [Bool.toNat_true]
    refine (show t * 1 = ∑ _ ∈ (hofPrimePool op.arity t).toFinset, 1 by
      simp [card_hofPrimePool_toFinset]).trans_le (Finset.sum_le_sum fun p hp => ?_)
    exact (show 1 = hofHit op p j0 (v0 - 1) x by
      simp only [hofHit, Nat.sub_add_cancel hv01, hM0,
        Int.emod_eq_of_lt (Nat.cast_nonneg t0) (Nat.cast_lt.mpr <|
          (ht02.trans (hofIntervalHi_le_primeFloor hv02)).trans_lt
            (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1),
        Int.toNat_natCast, decide_eq_true (And.intro ht01 ht02), Bool.toNat_true]).le.trans <|
      (Finset.single_le_sum (f := fun idx => hofHit op p j0 idx x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans <|
      Finset.single_le_sum (f := fun j => ∑ idx ∈ Finset.range (op.arity + 1), hofHit op p j idx x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj0)

private theorem hofAtomicBundle_hitSum_le (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (t : ℕ) (x : BitString op.arity) :
    (∑ p ∈ (hofPrimePool op.arity t).toFinset,
        ∑ j ∈ Finset.range (hofShiftCount op.arity B),
          ∑ idx ∈ Finset.range (op.arity + 1), hofHit op p j idx x) ≤
      t * (IntThreshold.interpretation op x).toNat + hofCollisionBound op.arity B := by
  let k := op.arity
  let J := hofShiftCount k B
  let Pfin := (hofPrimePool k t).toFinset
  let I (idx : ℕ) : Finset ℕ := Finset.Icc (hofIntervalLo k (idx + 1)) (hofIntervalHi k (idx + 1))
  set perWrong := hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1))
  trans ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1),
      ∑ tv ∈ I idx, if (p : ℤ) ∣ hofM op j x - (tv : ℤ) then 1 else 0
  · refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun idx hidx => if hh : hofIntervalLo op.arity (idx + 1) ≤
          (hofM op j x % (p : ℤ)).toNat ∧
          (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi op.arity (idx + 1) then
        let ⟨tv, htv, hdvd⟩ := (hofModInterval_iff_exists_dvd
          (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1 (Finset.mem_range.mp hidx)).mp hh
        (by simpa [hofHit, hh, hdvd] using Finset.single_le_sum
              (f := fun tv : ℕ => if (p : ℤ) ∣ hofM op j x - (tv : ℤ) then 1 else 0)
              (fun _ _ => Nat.zero_le _) htv)
      else by simpa only [hofHit, decide_eq_false hh, Bool.toNat_false] using Nat.zero_le _
  trans (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
        if hofM op j x = (tv : ℤ) then t else 0) +
      ∑ _j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ _tv ∈ I idx, perWrong
  · rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Pfin), ← Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun idx hidx =>
      Finset.sum_le_sum fun tv htv => ?_
    split_ifs with heq
    · exact ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (card_hofPrimePool_toFinset k t)).trans (Nat.le_add_right _ _)
    · exact (card_hofPrimePool_dvd_le (sub_ne_zero.mpr heq)
        (hofDiff_natAbs_lt op hB j x (v := idx + 1) (Finset.mem_range.mp hidx)
          (Finset.mem_Icc.mp htv).2)).trans_eq (Nat.zero_add _).symm
  rw [show (∑ _j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ _tv ∈ I idx, perWrong) =
      hofCollisionBound k B by
    have hsum : ∀ n, ∑ idx ∈ Finset.range (n + 1), 2 * (idx + 1) = (n + 1) * (n + 2) :=
      Nat.rec rfl fun m ih =>
        (Finset.sum_range_succ ..).trans (by rw [ih, Nat.succ_eq_add_one]; ring)
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, Finset.card_range, I, Nat.card_Icc,
      hofIntervalHi_add_one, Nat.add_sub_cancel_left, hsum]
    simp only [hofCollisionBound, J, perWrong, mul_assoc]]
  refine Nat.add_le_add_right (match hx : IntThreshold.interpretation op x with
    | false => (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun idx hidx =>
        Finset.sum_eq_zero fun tv htv => ite_eq_right fun hEq => by
          have := hofA_downward op (Nat.zero_le j) x (hofM_eq_interval_spec op j x
            (Finset.mem_range.mp hidx) (Finset.mem_Icc.mp htv).1 (Finset.mem_Icc.mp htv).2 hEq).2
          have := hofA_zero_le_of_false op x hx
          omega).trans_le (Nat.zero_le _)
    | true => by
      obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ :=
        hofTransition_exists_of_true op hB x hx
      have hzero {j idx tv : ℕ} (hi : idx ∈ Finset.range (k + 1)) (ht : tv ∈ I idx)
          (hne : j ≠ j0 ∨ idx ≠ v0 - 1 ∨ tv ≠ t0) : (if hofM op j x = (tv : ℤ) then t else 0) = 0 :=
        ite_eq_right fun hEq => by
          obtain ⟨_, _, _⟩ := hofTransition_unique op x ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
            ⟨hv01, hv02⟩ (Finset.mem_Icc.mp ht) ⟨ht01, ht02⟩ hEq hM0
          omega
      rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_range.mpr hj0) (fun _ _ h =>
            Finset.sum_eq_zero fun _ hi => Finset.sum_eq_zero fun _ ht => hzero hi ht (Or.inl h)),
        Finset.sum_eq_single_of_mem (v0 - 1) (Finset.mem_range.mpr (by omega)) (fun _ hi h =>
            Finset.sum_eq_zero fun _ ht => hzero hi ht (Or.inr (Or.inl h))),
        Finset.sum_eq_single_of_mem t0
            (by simpa only [I, Nat.sub_add_cancel hv01] using Finset.mem_Icc.mpr ⟨ht01, ht02⟩)
            (fun _ ht h => hzero (Finset.mem_range.mpr (by omega)) ht (Or.inr (Or.inr h)))]
      simp [hM0, hx]) _

/-- Single-prime Hofmeister bundle sandwich: when `intThresholdBitWidth op ≤ B`, the raw sum of
active bundle gates satisfies
`offset + t * op(x) ≤ sum ≤ offset + t * op(x) + hofCollisionBound`. -/
theorem hitCount_hofAtomicBundle_bounds (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (t : ℕ) (x : BitString op.arity) :
    let b := hofAtomicBundle op B t
    let rawSum := (b.gates.map fun g => (g.eval x).toNat).sum
    b.offset + t * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
      rawSum ≤ b.offset + t * (IntThreshold.interpretation op x).toNat +
        hofCollisionBound op.arity B := by
  dsimp only
  rw [hofAtomicBundle_rawSum_eq, Nat.add_assoc]
  exact ⟨Nat.add_le_add_left (hofAtomicBundle_hitSum_ge op hB t x) _,
    Nat.add_le_add_left (hofAtomicBundle_hitSum_le op hB t x) _⟩

/-! ### 3. Adversarial signed-perturbation invariance and `O(d)`-degree precision schedule -/

/-- **Adversarial signed-perturbation invariance over `ℤ`:** if `t ≥ 2 * W * E + 1` and each
perturbed coordinate `i` satisfies `t * y_i ≤ z_i ≤ t * y_i + E` while exact coordinates satisfy
`z_i = t * y_i`, and the total `ℓ₁`-weight on perturbed coordinates is at most `W`, then shifting
the scaled threshold `t * θ` down by `W * E` preserves the exact integer threshold predicate
regardless of the signs of `α i`. -/
theorem signed_perturbation_threshold_iff {k t W E : ℕ} {α : Fin k → ℤ} {θ : ℤ}
    {y : BitString k} {z : Fin k → ℤ} {perturbed : Fin k → Bool}
    (ht : 2 * W * E + 1 ≤ t)
    (hW : (∑ i : Fin k, if perturbed i then (α i).natAbs else 0) ≤ W)
    (hz : ∀ i : Fin k,
      if perturbed i then
        (t : ℤ) * ((y i).toNat : ℤ) ≤ z i ∧ z i ≤ (t : ℤ) * ((y i).toNat : ℤ) + (E : ℤ)
      else z i = (t : ℤ) * ((y i).toNat : ℤ)) :
    ((t : ℤ) * θ - (W : ℤ) * (E : ℤ) ≤ ∑ i : Fin k, α i * z i) ↔
      (θ ≤ ∑ i : Fin k, α i * ((y i).toNat : ℤ)) := by
  let e : Fin k → ℤ := fun i => z i - (t : ℤ) * ((y i).toNat : ℤ)
  have hsum : (∑ i : Fin k, α i * z i) =
      (t : ℤ) * (∑ i : Fin k, α i * ((y i).toNat : ℤ)) + ∑ i : Fin k, α i * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [e]; ring
  have herr : (∑ i : Fin k, α i * e i).natAbs ≤ W * E :=
    (Int.natAbs_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun i => (if perturbed i then (α i).natAbs else 0) * E) fun i _ => by
        have hzi := hz i
        cases hp : perturbed i <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hzi ⊢
        · simp [e, hzi]
        · exact (Int.natAbs_mul ..).trans_le <|
            Nat.mul_le_mul_left _ (by dsimp only [e]; omega)).trans <|
        (Finset.sum_mul ..).symm.trans_le (Nat.mul_le_mul_right E hW)
  have htZ : 2 * ((W : ℤ) * (E : ℤ)) + 1 ≤ (t : ℤ) := by
    exact_mod_cast (mul_assoc 2 W E ▸ ht : 2 * (W * E) + 1 ≤ t)
  rw [hsum]
  set S := ∑ i : Fin k, α i * ((y i).toNat : ℤ)
  refine ⟨fun h => by_contra fun hnot => ?_, fun h => ?_⟩
  · have := (mul_add_one (t : ℤ) S).symm.trans_le
      (mul_le_mul_of_nonneg_left (show S + 1 ≤ θ by omega) (Nat.cast_nonneg t))
    omega
  · have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)
    omega

/-- Top-down layer precision schedule `t_{d - r}` indexed by distance `r` from the top layer `d`:
each step multiplies by a single quasilinear factor `O(K * E * log(...))`, giving linear `O(d)`
degree in `(K, B)` rather than `Θ(2 ^ d)`. -/
@[expose] def hofLayerPrecision (K E : ℕ) : ℕ → ℕ
  | 0 => E + 1
  | r + 1 =>
    let t := hofLayerPrecision K E r
    let W := K * Nat.chebyshevPrimeBound (hofPrimeFloor K + t)
    max (E + 1) (2 * W * E + 1)

/-- Maximum per-gate bottom `ℓ₁`-weight cap at distance `r` from the top layer `d`. -/
@[expose] def hofLayerWeightCap (K E r : ℕ) : ℕ :=
  K * Nat.chebyshevPrimeBound (hofPrimeFloor K + hofLayerPrecision K E r)

/-- `hofLayerPrecision K E r` is monotone in the collision bound `E`. -/
theorem hofLayerPrecision_mono_E {K E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) :
    ∀ r, hofLayerPrecision K E₁ r ≤ hofLayerPrecision K E₂ r
  | 0 => Nat.add_le_add_right hE 1
  | r + 1 => max_le_max (Nat.add_le_add_right hE 1) <| Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K
        (Nat.chebyshevPrimeBound_mono
          (Nat.add_le_add_left (hofLayerPrecision_mono_E hE r) _)))) hE) 1

/-- Explicit `O(d)`-degree DAG gate-count upper bound for `compileIntThrDepth d` in terms of
the five circuit parameters `(d, n, s, K, B)`. -/
@[expose] def hofDagSizeBound (d n s K B : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K (hofCollisionCap K B) d
  n + 1 + s * (2 + 4 * tMax * J * (K + 1) ^ 2)

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) upper bound for
`compileIntThrDepth d` in terms of `(d, n, s, K, B)`. -/
@[expose] def hofDagWireBound (d n s K B : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K (hofCollisionCap K B) d
  let pMax := Nat.chebyshevPrimeBound (hofPrimeFloor K + tMax)
  let gateFanIn := max 1 (2 * K * pMax * tMax * J * (K + 1) ^ 2)
  n + (2 * tMax * J * (K + 1) ^ 2) +
    s * (4 * tMax * J * (K + 1) ^ 2 * (1 + gateFanIn))

private theorem mul_pow_le {a b c₁ c₂ M e₁ e₂ e : ℕ}
    (h₁ : a ≤ c₁ * M ^ e₁) (h₂ : b ≤ c₂ * M ^ e₂) (hM : 0 < M) (he : e₁ + e₂ ≤ e) :
    a * b ≤ (c₁ * c₂) * M ^ e :=
  (Nat.mul_le_mul h₁ h₂).trans <|
    (by rw [mul_mul_mul_comm, ← pow_add] : _ = (c₁ * c₂) * M ^ (e₁ + e₂)).le.trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM he)

private theorem scale_pow_le {c a c₂ M e₂ e : ℕ}
    (h : a ≤ c₂ * M ^ e₂) (hM : 0 < M) (he : e₂ ≤ e) : c * a ≤ (c * c₂) * M ^ e :=
  (Nat.mul_le_mul_left c h).trans <|
    (mul_assoc c c₂ _).symm.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM he))

private theorem add_pow_le {a b c₁ c₂ M e : ℕ}
    (h₁ : a ≤ c₁ * M ^ e) (h₂ : b ≤ c₂ * M ^ e) : a + b ≤ (c₁ + c₂) * M ^ e :=
  (Nat.add_le_add h₁ h₂).trans_eq (add_mul ..).symm

private theorem le_pow_of_le {a M e : ℕ} (ha : a ≤ M) (he : e ≠ 0) : a ≤ 1 * M ^ e :=
  (one_mul (M ^ e)).symm ▸ ha.trans (Nat.le_self_pow he M)

private theorem hofChebyshevBound_step_le {K M C e t : ℕ} (hKM : K + 2 ≤ M)
    (ht : t ≤ C * M ^ e) (he : 2 ≤ e) :
    Nat.chebyshevPrimeBound (hofPrimeFloor K + t) ≤
      (C + 4) * (2 * C + 2 * e + 14) * M ^ (e + 1) := by
  have hM_pos : 0 < M := by omega
  have hF : hofPrimeFloor K ≤ 3 * M ^ e :=
    (mul_pow_le (by rw [pow_one]; omega : 2 * K + 5 ≤ 3 * M ^ 1)
      (le_pow_of_le (e := 1) (by omega) (by decide)) hM_pos (by omega)).trans_eq (by rw [mul_one])
  have hm_le : hofPrimeFloor K + t + 1 ≤ (C + 4) * M ^ e :=
    (add_pow_le (add_pow_le hF ht) (le_pow_of_le (by omega) (by omega))).trans_eq
      (congrArg (· * M ^ e) (by omega))
  have hlog_lt : Nat.log 2 (hofPrimeFloor K + t + 1) < C + 4 + e * M :=
    Nat.log_lt_of_lt_pow (by omega) <| hm_le.trans_lt <|
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (pow_pos hM_pos e)).trans_le <|
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le e)).trans_eq <| by
          rw [← pow_mul, mul_comm M e, ← pow_add]
  refine mul_pow_le hm_le ?_ hM_pos le_rfl
  have := (by omega : 2 * C + 10 ≤ 2 * C + 14).trans (Nat.le_mul_of_pos_right _ hM_pos)
  rw [pow_one, show (2 * C + 2 * e + 14) * M = (2 * C + 14) * M + 2 * (e * M) by ring]
  omega

private theorem hofLayerPrecision_le_linear_deg :
    ∀ r : ℕ, ∃ C : ℕ, ∀ K E : ℕ, hofLayerPrecision K E r ≤ C * (K + E + 2) ^ (3 * r + 2)
  | 0 => ⟨1, fun _ _ => le_pow_of_le (by dsimp only [hofLayerPrecision]; omega) (by decide)⟩
  | r + 1 => by
    obtain ⟨C, hC⟩ := hofLayerPrecision_le_linear_deg r
    refine ⟨2 * ((C + 4) * (2 * C + 2 * (3 * r + 2) + 14)) + 1, fun K E => ?_⟩
    set M := K + E + 2
    have hM_pos : 0 < M := by omega
    exact max_le
      ((le_pow_of_le (by omega : E + 1 ≤ M) (by omega)).trans (Nat.mul_le_mul_right _ (by omega)))
      (add_pow_le ((mul_pow_le (e := 3 * (r + 1) + 2)
          (scale_pow_le (mul_pow_le (le_pow_of_le (e := 1) (by omega) (by decide))
            (hofChebyshevBound_step_le (K := K) (M := M) (C := C) (e := 3 * r + 2)
              (by omega) (hC K E) (by omega)) hM_pos le_rfl) hM_pos le_rfl)
          (le_pow_of_le (e := 1) (by omega) (by decide)) hM_pos (by omega)).trans_eq
          (by simp only [one_mul, mul_one]))
        (le_pow_of_le (by omega) (by omega)))

private theorem hofCollisionCap_le_pow {n s K B : ℕ} :
    K + hofCollisionCap K B + 2 ≤ 29 * (n + s + K + B + 2) ^ 4 := by
  set M := n + s + K + B + 2
  have hM : 0 < M := by omega
  exact (show K + hofCollisionCap K B + 2 = (K + 2) + hofCollisionCap K B by omega).trans_le <|
    add_pow_le (le_pow_of_le (by omega) (by decide)) <|
      mul_pow_le (mul_pow_le (by rw [pow_one]; omega : B + 3 * K + 7 ≤ 4 * M ^ 1)
          (mul_pow_le (le_pow_of_le (e := 1) (by omega) (by decide))
            (le_pow_of_le (e := 1) (by omega) (by decide)) hM le_rfl) hM le_rfl)
        (by rw [pow_one]; omega : B + 5 * K + 14 ≤ 7 * M ^ 1) hM le_rfl

private theorem hofPrecisionCap_le (d : ℕ) :
    ∃ A P : ℕ, ∀ n s K B : ℕ,
      let M := n + s + K + B + 2
      let t := hofLayerPrecision K (hofCollisionCap K B) d
      t ≤ A * M ^ (12 * d + 8) ∧
      Nat.chebyshevPrimeBound (hofPrimeFloor K + t) ≤ P * M ^ (12 * d + 12) := by
  obtain ⟨Ct, hCt⟩ := hofLayerPrecision_le_linear_deg d
  let Cp := (Ct + 4) * (2 * Ct + 2 * (3 * d + 2) + 14)
  refine ⟨Ct * 29 ^ (3 * d + 2), Cp * 29 ^ (3 * d + 3), fun n s K B => ?_⟩
  have hpow {x c e e' : ℕ} (hx : x ≤ c * (K + hofCollisionCap K B + 2) ^ e) (he : 4 * e = e') :
      x ≤ (c * 29 ^ e) * (n + s + K + B + 2) ^ e' :=
    hx.trans <| (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hofCollisionCap_le_pow e)).trans_eq
      (by rw [mul_pow, ← pow_mul, ← mul_assoc, he])
  exact ⟨hpow (hCt K _) (by omega), hpow (hofChebyshevBound_step_le (K := K)
    (M := K + hofCollisionCap K B + 2) (C := Ct) (e := 3 * d + 2) (by omega) (hCt K _) (by omega))
    (by omega)⟩

private theorem hofBaseTerm_le {d n s K B A : ℕ}
    (ht : hofLayerPrecision K (hofCollisionCap K B) d ≤ A * (n + s + K + B + 2) ^ (12 * d + 8)) :
    hofLayerPrecision K (hofCollisionCap K B) d * hofShiftCount K B * (K + 1) ^ 2 ≤
      4 * A * (n + s + K + B + 2) ^ (12 * d + 11) := by
  set M := n + s + K + B + 2
  have hJ : hofShiftCount K B ≤ 4 * M ^ 1 := by
    have := Nat.log_le_self 2 (3 * K + 6)
    simp only [hofShiftCount, pow_one]; omega
  have hK1 : (K + 1) ^ 2 ≤ 1 * M ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 2).trans_eq (one_mul (M ^ 2)).symm
  simpa only [mul_one, mul_comm A 4] using
    mul_pow_le (mul_pow_le ht hJ (by omega) le_rfl) hK1 (by omega) (by omega)

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagSizeBound d n s K B`. -/
theorem hofDagSizeBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B : ℕ,
      hofDagSizeBound d n s K B ≤ C * (n + s + K + B + 2) ^ (12 * d + 12) := by
  obtain ⟨A, _, hAP⟩ := hofPrecisionCap_le d
  refine ⟨4 + 4 * (4 * A), fun n s K B => ?_⟩
  set M := n + s + K + B + 2
  set B0 := hofLayerPrecision K (hofCollisionCap K B) d * hofShiftCount K B * (K + 1) ^ 2
  rw [show hofDagSizeBound d n s K B = (n + 1 + 2 * s) + s * (4 * B0) by
    simp only [hofDagSizeBound, B0]; ring]
  exact add_pow_le
    ((by omega : n + 1 + 2 * s ≤ 4 * M).trans <|
      Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) M))
    (by simpa only [one_mul] using mul_pow_le
          (le_pow_of_le (a := s) (e := 1) (by omega) (by decide))
          (scale_pow_le (hofBaseTerm_le (hAP n s K B).1) (by omega) le_rfl) (by omega) (by omega))

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagWireBound d n s K B`. -/
theorem hofDagWireBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B : ℕ,
      hofDagWireBound d n s K B ≤ C * (n + s + K + B + 2) ^ (36 * d + 36) := by
  obtain ⟨A, P, hAP⟩ := hofPrecisionCap_le d
  refine ⟨1 + 2 * (4 * A) + 4 * (4 * A) * (1 + (1 + 2 * P * (4 * A))), fun n s K B => ?_⟩
  set M := n + s + K + B + 2
  set B0 := hofLayerPrecision K (hofCollisionCap K B) d * hofShiftCount K B * (K + 1) ^ 2
  have hB0 := hofBaseTerm_le (hAP n s K B).1
  have hM : 0 < M := by omega
  rw [show hofDagWireBound d n s K B = n + 2 * B0 + s * (4 * B0 * (1 +
      max 1 (2 * K * Nat.chebyshevPrimeBound (hofPrimeFloor K +
        hofLayerPrecision K (hofCollisionCap K B) d) * B0))) by
    simp only [hofDagWireBound, B0, mul_assoc]]
  exact add_pow_le (add_pow_le (le_pow_of_le (by omega) (by omega))
      (scale_pow_le hB0 hM (by omega))) <| by
    simpa only [one_mul] using mul_pow_le (le_pow_of_le (a := s) (e := 1) (by omega) (by decide))
      (mul_pow_le (scale_pow_le hB0 hM le_rfl)
        (add_pow_le (e := 24 * d + 24) (le_pow_of_le (by omega) (by omega))
          (max_le (Nat.mul_le_mul (Nat.le_add_right 1 _) (Nat.one_le_pow _ _ hM))
            ((mul_pow_le (mul_pow_le (by rw [pow_one]; omega : 2 * K ≤ 2 * M ^ 1)
                (hAP n s K B).2 hM le_rfl)
              hB0 hM (by omega)).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1)))))
        hM le_rfl) hM (by omega)

end Cslib.Circuits.Boolean.WeightedThreshold
