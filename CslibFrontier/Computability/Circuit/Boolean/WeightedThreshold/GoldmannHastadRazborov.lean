/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldmann–Håstad–Razborov / Hofmeister weight elimination (`THR ⊆ MAJ ∘ MAJ`, `THR^d ⊆ MAJ^{d+1}`)

This module formalizes the weight-elimination theorems of Goldmann–Håstad–Razborov
[GoldmannHastadRazborov1992] and Hofmeister [Hofmeister1996] using an original deterministic
scaled-shift prime-pair Bézout-CRT construction (following the prime-modulus approach of
[Hofmeister1996], rather than the randomized rounding of [GoldmannHastadRazborov1992]):

1. **Single-gate weight elimination (`THR ⊆ MAJ ∘ MAJ`):** Every arbitrary real-weight linear
   threshold gate `ltfEval w θ` on `k` Boolean inputs is computed identically by a polynomial-size
   depth-2 unweighted threshold / majority circuit (`MajOfMajGate k` with unit top weights and
   polynomial bottom `ℓ₁`-weights, and canonical `Circuit Threshold.signature k 1` of threshold
   depth at most `2` with polynomial gate count and total wire count `Circuit.totalFanIn`).
2. **Depth-2 collapse (`MAJ ∘ THR = MAJ ∘ MAJ`):** Every `MajOfThrGate k` of top `ℓ₁`-weight `W`
   (with arbitrary real-weight bottom gates and arbitrary bottom gate count) is computed by a
   `MajOfMajGate k` with nonnegative top weights and polynomial gate count, top `ℓ₁`-weight, and
   bottom `ℓ₁`-weight in `(k, W)`. Consequently, `MajOfThrClass = MajOfMajClass`.
3. **Depth-`d` inductive simulation (`THR^d ⊆ MAJ^{d+1}`):** Inducting on depth over
   `MAJ ∘ THR^d`, every depth-`d` arbitrary real-weight `WeightedThreshold` circuit of size `s` on
   `n` inputs is computed identically by a canonical `Circuit Threshold.signature n 1` of threshold
   depth at most `d + 1` (raw depth at most `d + 2`) and polynomial gate count and total wire count
   `Circuit.totalFanIn`, and likewise by a `Circuit Unbounded.extSignature n 1` over
   `Unbounded.extInterpretation majority` of majority-gate depth at most `d + 1` (via
   `exists_majorityCircuit_of_thresholdCircuit` in `TC0`).
4. **Class inclusions and `TC⁰` equalities (`THR^d ⊆ MAJ^{d+1}`, `TC⁰ = THR⁰`):**
   * `ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1)` for every `d : ℕ`
     (in particular at `d = 2`, `THR ∘ THR ⊆ MAJ ∘ MAJ ∘ MAJ`).
   * `ConstDepth WeightedThreshold.interpretation = TC0` and `(⋃ d, MajDepth d) = TC0` — showing
     that constant-depth arbitrary real-weight threshold circuits and polynomial-wire unweighted
     threshold circuits coincide with `TC⁰`.

## Proof outline

Given `w_real : Fin k → ℝ` and `θ_real : ℝ`, Muroga's theorem
(`exists_intLtfEval_eq_ltfEval` combined with `factorial_succ_le_two_pow`) produces integer weights
`(w, θ)` of magnitude at most `2 ^ (k * (Nat.log 2 (k + 1) + 1))`. Doubling and offsetting gives an
odd integer margin `S(x) = (1 - 2 θ) + ∑ i, (2 w i) x_i` with `S(x) ≠ 0`,
`ltfEval w_real θ_real x = decide (0 < S x)`, and `|S(x)| < 2 ^ K'(k)`.

Scaling by `R = 4 (k + 1)` and taking floor-shifted quotients `Q_j(x)` by `2^j` satisfies
`R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`, which makes `Q_j(x) < R` upward-closed in `j`.
Testing each candidate `(j, u, v)` modulo `t` disjoint prime pairs `(p_r, p'_r)` via Bézout's
identity (`M_r = p_r p'_r`, bounded polynomially via `Nat.le_card_primesLE_mul_log`) yields an
exact integer hit counter `hitCount(x)` satisfying
`t · 1[g(x)] ≤ hitCount(x) ≤ t · 1[g(x)] + ghrCollisionBound k`.
Each congruence modulo `M_r` decomposes into `2 (k + 1)` polynomial-weight integer threshold gates
with `+1` top weights. Choosing `t = ghrCollisionBound k + 1` gives `THR ⊆ MAJ ∘ MAJ`; choosing
`t = W · ghrCollisionBound k + 1` gives `MAJ ∘ THR ⊆ MAJ ∘ MAJ`; inducting on depth over
`MAJ ∘ THR^d` yields `THR^d ⊆ MAJ^{d+1}` with polynomial gate count and total wire count.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ghrCollisionBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrAtomicGateCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrAtomicBottomL1`: explicit polynomial parameter bounds
  for single-gate weight elimination.
* `Cslib.Circuits.Boolean.WeightedThreshold.ghrMajThrGateCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrMajThrBotL1`: explicit polynomial size and weight
  bounds for `MAJ ∘ THR ⊆ MAJ ∘ MAJ`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ghrDepthSize`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrDepthWire`: explicit depth-`d` polynomial gate-count
  and wire-count bounds for `THR^d ⊆ MAJ^{d+1}`.
* `Cslib.Circuits.Boolean.WeightedThreshold.MajDepth`: depth-`d` polynomial-wire unweighted
  threshold/majority language class.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfMajGate_eq_ltfEval`: single real-weight
  LTF in `MAJ ∘ MAJ` (`MajOfMajGate`) with unit top weights and polynomial gate/weight bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thresholdCircuit_eq_ltfEval`: single
  real-weight LTF as a canonical `Circuit Threshold.signature k 1` of threshold depth at most `2`
  with polynomial size and total wire count.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfMajGate_eq_majOfThrGate`:
  `MAJ ∘ THR ⊆ MAJ ∘ MAJ` with polynomial bounds in `(k, topWeightL1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfThrClass_eq_majOfMajClass`:
  `MajOfThrClass = MajOfMajClass`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thresholdCircuit_of_weightedThreshold`:
  depth-`d` real-weight `WeightedThreshold` circuits compile to depth-`(d + 1)` polynomial-size,
  polynomial-wire `Threshold.signature` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majorityCircuit_of_weightedThreshold`:
  depth-`d` real-weight `WeightedThreshold` circuits compile to majority-depth-`(d + 1)`
  polynomial-size, polynomial-wire `Unbounded.extSignature` majority circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.constDepthAt_weightedThreshold_subset_majDepth_succ`:
  `ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.constDepth_weightedThreshold_eq_TC0`,
  `Cslib.Circuits.Boolean.WeightedThreshold.iUnion_majDepth_eq_TC0`: exact non-uniform `TC⁰`
  class equalities across real weights and polynomial-wire unweighted threshold circuits.

## References

* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*]
  [GoldmannHastadRazborov1992]
* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*][Hofmeister1996]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-! ### 1. Explicit parameter bounds -/

/-- Bit-width exponent `k * (Nat.log 2 (k + 1) + 1)` from Muroga's factorial bound
(`factorial_succ_le_two_pow`). -/
private def murogaBitWidth (k : ℕ) : ℕ :=
  k * (Nat.log 2 (k + 1) + 1)

/-- Resolution scale `R(k) = 4 (k + 1)` ensuring monotonicity of `Q_j(x) < R(k)`. -/
private def ghrScaleR (k : ℕ) : ℕ :=
  4 * (k + 1)

/-- Number of dyadic shifts `K'(k) = murogaBitWidth k + ⌊log₂(2 k + 4)⌋ + 1`. -/
private def ghrShiftCount (k : ℕ) : ℕ :=
  murogaBitWidth k + Nat.log 2 (2 * k + 4) + 1

/-- Bit-length bound `L(k) = K'(k) + ⌊log₂(15 (k + 1))⌋ + 1` on nonzero candidate differences. -/
private def ghrLogBound (k : ℕ) : ℕ :=
  ghrShiftCount k + Nat.log 2 (15 * (k + 1)) + 1

/-- Upper bound `E(k)` on total prime-pair false positives across all `(j, u, v)` candidates. -/
def ghrCollisionBound (k : ℕ) : ℕ :=
  ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * ghrLogBound k

/-- Offset `C₀(k, t) = t · K'(k) · (6 k + 6) · (4 k + 3) · (k + 1)` in the atomic LTF sandwich. -/
private abbrev ghrOffset (k t : ℕ) : ℕ :=
  t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1)

/-- Number of bottom polynomial-weight gates per real-weight LTF at precision parameter `t`. -/
def ghrAtomicGateCount (k t : ℕ) : ℕ :=
  t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1) * 2

/-- Maximum bottom `ℓ₁`-weight per gate in the precision-`t` simulation on `k` inputs. -/
def ghrAtomicBottomL1 (k t : ℕ) : ℕ :=
  k * Nat.chebyshevPrimeBound (2 * t) ^ 2

/-- Gate-count and top `ℓ₁`-weight bound for `MAJ ∘ THR ⊆ MAJ ∘ MAJ` on `k` inputs with top
`ℓ₁`-weight `W`. -/
def ghrMajThrGateCount (k W : ℕ) : ℕ :=
  W * ghrAtomicGateCount k (W * ghrCollisionBound k + 1)

/-- Maximum bottom `ℓ₁`-weight bound for `MAJ ∘ THR ⊆ MAJ ∘ MAJ` on `k` inputs with top
`ℓ₁`-weight `W`. -/
def ghrMajThrBotL1 (k W : ℕ) : ℕ :=
  ghrAtomicBottomL1 k (W * ghrCollisionBound k + 1)

private theorem murogaBitWidth_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    murogaBitWidth k₁ ≤ murogaBitWidth k₂ :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

private theorem ghrShiftCount_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrShiftCount k₁ ≤ ghrShiftCount k₂ :=
  Nat.add_le_add_right (Nat.add_le_add (murogaBitWidth_mono h) (Nat.log_mono_right (by omega))) 1

private theorem ghrLogBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrLogBound k₁ ≤ ghrLogBound k₂ :=
  Nat.add_le_add_right (Nat.add_le_add (ghrShiftCount_mono h) (Nat.log_mono_right (by omega))) 1

/-- Monotonicity of `ghrCollisionBound` in the input arity `k`. -/
theorem ghrCollisionBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrCollisionBound k₁ ≤ ghrCollisionBound k₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ghrShiftCount_mono h) (by omega)) (by omega))
    (ghrLogBound_mono h)

/-- Monotonicity of `ghrAtomicGateCount` in both arity `k` and precision `t`. -/
theorem ghrAtomicGateCount_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicGateCount k₁ t₁ ≤ ghrAtomicGateCount k₂ t₂ :=
  Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul ht (ghrShiftCount_mono hk)) (by omega)) (by omega)) (by omega))

/-- Monotonicity of `ghrAtomicBottomL1` in both arity `k` and precision `t`. -/
theorem ghrAtomicBottomL1_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicBottomL1 k₁ t₁ ≤ ghrAtomicBottomL1 k₂ t₂ :=
  Nat.mul_le_mul hk (Nat.pow_le_pow_left (Nat.chebyshevPrimeBound_mono (by omega)) 2)

/-- Monotonicity of `ghrMajThrGateCount` in arity `k` and top `ℓ₁`-weight `W`. -/
theorem ghrMajThrGateCount_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrGateCount k₁ W₁ ≤ ghrMajThrGateCount k₂ W₂ :=
  Nat.mul_le_mul hW (ghrAtomicGateCount_mono hk
    (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1))

/-- Monotonicity of `ghrMajThrBotL1` in arity `k` and top `ℓ₁`-weight `W`. -/
theorem ghrMajThrBotL1_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrBotL1 k₁ W₁ ≤ ghrMajThrBotL1 k₂ W₂ :=
  ghrAtomicBottomL1_mono hk (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1)

/-- `ghrCollisionBound` is polynomially bounded in `k`. -/
@[fun_prop]
theorem polynomiallyBounded_ghrCollisionBound : PolynomiallyBounded ghrCollisionBound := by
  unfold ghrCollisionBound ghrLogBound ghrShiftCount murogaBitWidth; fun_prop

/-- `ghrAtomicGateCount (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicGateCount {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicGateCount (f n) (g n)) := by
  unfold ghrAtomicGateCount ghrShiftCount murogaBitWidth; fun_prop

/-- `ghrAtomicBottomL1 (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicBottomL1 {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicBottomL1 (f n) (g n)) := by
  unfold ghrAtomicBottomL1 Nat.chebyshevPrimeBound; fun_prop

/-- `ghrMajThrGateCount (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrMajThrGateCount {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrMajThrGateCount (f n) (g n)) := by
  unfold ghrMajThrGateCount; fun_prop

/-- `ghrMajThrBotL1 (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrMajThrBotL1 {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrMajThrBotL1 (f n) (g n)) := by
  unfold ghrMajThrBotL1; fun_prop

/-! ### 2. Scaled shifted quotients and unique transition scale -/

/-- Upper bound on a Boolean-masked integer sum whose coefficients are bounded above by `B ≥ 0`. -/
private theorem sum_mul_toNat_le_mul {k : ℕ} {f : Fin k → ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hf : ∀ i, f i ≤ B) (x : BitString k) :
    (∑ i : Fin k, f i * ((x i).toNat : ℤ)) ≤ (k : ℤ) * B :=
  (sum_le_sum (g := fun _ => B) fun i _ =>
    Bool.rec (motive := fun b => f i * (b.toNat : ℤ) ≤ B)
      (by simpa using hB) (by simpa using hf i) (x i)).trans_eq (by simp)

/-- Odd integer margin `S(x) = (1 - 2 θ) + ∑ i, (2 w i) x_i` with `S(x) > 0 ↔ intLtfEval w θ x`. -/
private def oddMargin {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : ℤ :=
  (1 - 2 * θ) + ∑ i : Fin k, (2 * w i) * ((x i).toNat : ℤ)

private theorem oddMargin_eq {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    oddMargin w θ x = 2 * ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ) + 1 := by
  simp only [oddMargin, mul_assoc, ← mul_sum]; ring

private theorem intLtfEval_eq_decide_oddMargin_pos {k : ℕ} (w : Fin k → ℤ) (θ : ℤ)
    (x : BitString k) :
    intLtfEval w θ x = decide (0 < oddMargin w θ x) := by
  rw [intLtfEval, oddMargin_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; omega

private theorem oddMargin_ne_zero {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    oddMargin w θ x ≠ 0 := by
  rw [oddMargin_eq]; omega

private theorem oddMargin_natAbs_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    (oddMargin w θ x).natAbs < 2 ^ ghrShiftCount k := by
  have hsum : (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs ≤ k * 2 ^ murogaBitWidth k :=
    (Int.natAbs_sum_le _ _).trans <|
      (sum_le_sum (g := fun _ => 2 ^ murogaBitWidth k) fun i _ => by
        cases x i <;> simp [hw i]).trans_eq (by simp)
  refine ((show (oddMargin w θ x).natAbs < (2 * k + 4) * 2 ^ murogaBitWidth k by
    have : 1 ≤ 2 ^ murogaBitWidth k := Nat.one_le_two_pow
    rw [oddMargin_eq, Nat.add_mul, Nat.mul_assoc]; omega).trans_le <|
    Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans_eq ?_
  rw [← pow_add, ghrShiftCount, Nat.add_comm _ (murogaBitWidth k), Nat.succ_eq_add_one,
    ← Nat.add_assoc]

/-- Scaled quotient weight `q_{i, j} = ⌊(R · 2 w_i) / 2^j⌋`. -/
private def quotWeight {k : ℕ} (w : Fin k → ℤ) (j : ℕ) (i : Fin k) : ℤ :=
  ((ghrScaleR k : ℤ) * (2 * w i)) / (2 ^ j : ℤ)

/-- Scaled quotient constant `q_{0, j} = ⌊(R · (1 - 2 θ)) / 2^j⌋`. -/
private def quotConst (k : ℕ) (θ : ℤ) (j : ℕ) : ℤ :=
  ((ghrScaleR k : ℤ) * (1 - 2 * θ)) / (2 ^ j : ℤ)

/-- Scaled shifted quotient `Q_j(x) = q_{0, j} + ∑ i, q_{i, j} x_i`. -/
private def quotSum {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) : ℤ :=
  quotConst k θ j + ∑ i : Fin k, quotWeight w j i * ((x i).toNat : ℤ)

private theorem quotSum_zero {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    quotSum w θ 0 x = (ghrScaleR k : ℤ) * oddMargin w θ x := by
  simp only [quotSum, quotConst, quotWeight, oddMargin, pow_zero, Int.ediv_one, mul_add, mul_assoc,
    ← mul_sum]

/-- Exact floor-shift sandwich `R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`. -/
private theorem quotSum_bounds {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    (ghrScaleR k : ℤ) * oddMargin w θ x - ((k + 1 : ℕ) : ℤ) * (2 ^ j : ℤ) <
        (2 ^ j : ℤ) * quotSum w θ j x ∧
      (2 ^ j : ℤ) * quotSum w θ j x ≤ (ghrScaleR k : ℤ) * oddMargin w θ x := by
  have hd : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
  have hdiff : (ghrScaleR k : ℤ) * oddMargin w θ x - (2 ^ j : ℤ) * quotSum w θ j x =
      ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % (2 ^ j : ℤ) +
        ∑ i : Fin k, (((ghrScaleR k : ℤ) * (2 * w i)) % (2 ^ j : ℤ)) * ((x i).toNat : ℤ) := by
    simp only [Int.emod_def, oddMargin, quotSum, quotConst, quotWeight, mul_add, mul_sum, sub_mul,
      sum_sub_distrib, mul_assoc]; ring
  exact ⟨by
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [Int.emod_lt_of_pos ((ghrScaleR k : ℤ) * (1 - 2 * θ)) hd,
        sum_mul_toNat_le_mul hd.le
          (fun i => (Int.emod_lt_of_pos ((ghrScaleR k : ℤ) * (2 * w i)) hd).le) x],
    by linarith [Int.emod_nonneg ((ghrScaleR k : ℤ) * (1 - 2 * θ)) hd.ne',
      sum_nonneg (s := univ) fun (i : Fin k) _ => mul_nonneg
        (Int.emod_nonneg ((ghrScaleR k : ℤ) * (2 * w i)) hd.ne')
        (Int.natCast_nonneg (x i).toNat)]⟩

private theorem quotSum_succ_rel {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    2 * quotSum w θ (j + 1) x < quotSum w θ j x + ((k + 1 : ℕ) : ℤ) ∧
      quotSum w θ j x < 2 * quotSum w θ (j + 1) x + 2 * ((k + 1 : ℕ) : ℤ) := by
  have ⟨h1l, h1u⟩ := quotSum_bounds w θ j x
  have ⟨h2l, h2u⟩ := quotSum_bounds w θ (j + 1) x
  rw [pow_succ'] at h2l h2u
  exact ⟨lt_of_mul_lt_mul_left (by linarith) (by positivity : (0 : ℤ) ≤ 2 ^ j),
    lt_of_mul_lt_mul_left (by linarith) (by positivity : (0 : ℤ) ≤ 2 ^ j)⟩

private theorem quotSum_lt_R_of_le {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) {j₁ j₂ : ℕ} (x : BitString k)
    (h12 : j₁ ≤ j₂) (h : quotSum w θ j₁ x < (ghrScaleR k : ℤ)) :
    quotSum w θ j₂ x < (ghrScaleR k : ℤ) :=
  Nat.le_induction h (fun m _ ih => by
    have := (quotSum_succ_rel w θ m x).1
    simp only [ghrScaleR] at ih ⊢; omega) j₂ h12

private theorem quotSum_top_lt_R {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    quotSum w θ (ghrShiftCount k) x < (ghrScaleR k : ℤ) :=
  lt_of_mul_lt_mul_left ((quotSum_bounds w θ (ghrShiftCount k) x).2.trans_lt <|
    (mul_lt_mul_of_pos_left
      (Int.le_natAbs.trans_lt (Int.ofNat_lt.mpr (oddMargin_natAbs_lt hw hθ x)))
      (show (0 : ℤ) < (ghrScaleR k : ℤ) by unfold ghrScaleR; positivity)).trans_eq (mul_comm _ _))
    (by positivity)

private theorem quotSum_neg_of_oddMargin_neg {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ)
    (x : BitString k) (hneg : oddMargin w θ x < 0) :
    quotSum w θ j x < 0 :=
  lt_of_mul_lt_mul_left (a := (2 ^ j : ℤ)) ((quotSum_bounds w θ j x).2.trans_lt <|
    (mul_neg_of_pos_of_neg (by unfold ghrScaleR; positivity) hneg).trans_eq (mul_zero _).symm)
    (by positivity)

/-- Candidate value `u ∈ [R, 10 (k + 1))` indexed by `Fin (6 * k + 6)`. -/
private def candU (k : ℕ) (u : Fin (6 * k + 6)) : ℤ :=
  (ghrScaleR k : ℤ) + (u.val : ℤ)

private theorem candU_bounds (k : ℕ) (u : Fin (6 * k + 6)) :
    0 < candU k u ∧ candU k u < 10 * ((k + 1 : ℕ) : ℤ) := by
  simp only [candU, ghrScaleR]; omega

/-- Candidate value `v ∈ [1, R)` indexed by `Fin (4 * k + 3)`. -/
private def candV (k : ℕ) (v : Fin (4 * k + 3)) : ℤ :=
  1 + (v.val : ℤ)

private theorem candV_bounds (k : ℕ) (v : Fin (4 * k + 3)) :
    0 ≤ candV k v ∧ candV k v < 10 * ((k + 1 : ℕ) : ℤ) := by
  simp only [candV]; omega

/-- Candidate triple `(shift, valU, valV)` for the transition scale and shifted quotient values. -/
private abbrev GhrCand (k : ℕ) :=
  Fin (ghrShiftCount k) × Fin (6 * k + 6) × Fin (4 * k + 3)

private theorem card_ghrCand (k : ℕ) :
    Fintype.card (GhrCand k) = ghrShiftCount k * (6 * k + 6) * (4 * k + 3) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Index of an atomic congruence gate `((pair, cand), (level, sign))`. -/
private abbrev GhrGateIdx (k t : ℕ) :=
  (Fin t × GhrCand k) × (Fin (k + 1) × Bool)

private theorem card_ghrGateIdx (k t : ℕ) :
    Fintype.card (GhrGateIdx k t) = ghrAtomicGateCount k t := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ghrAtomicGateCount]; ring

/-- When `oddMargin w θ x > 0`, there is a unique candidate `c : GhrCand k` hitting
`(Q_{c.1}(x), Q_{c.1 + 1}(x))`. -/
private theorem existsUnique_transition_of_pos {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k)
    (hpos : 0 < oddMargin w θ x) :
    ∃! c : GhrCand k,
      quotSum w θ c.1.val x = candU k c.2.1 ∧
        quotSum w θ (c.1.val + 1) x = candV k c.2.2 := by
  have hEx : ∃ m, quotSum w θ m x < (ghrScaleR k : ℤ) := ⟨_, quotSum_top_lt_R hw hθ x⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, quotSum w θ m x < (ghrScaleR k : ℤ) ∧
      ∀ i < m, (ghrScaleR k : ℤ) ≤ quotSum w θ i x :=
    ⟨Nat.find hEx, Nat.find_spec hEx, fun i hi => not_lt.mp (Nat.find_min hEx hi)⟩
  obtain ⟨jstar, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 => not_lt.mpr
    ((le_mul_of_one_le_right (by positivity) (by omega)).trans_eq (quotSum_zero w θ x).symm)
    (h0 ▸ hm)
  rw [Nat.succ_eq_add_one] at hm
  have hj_lt : jstar < ghrShiftCount k :=
    lt_of_not_ge fun h => not_lt.mpr (hmin _ (by omega)) (quotSum_top_lt_R hw hθ x)
  have hj_ge := hmin jstar (Nat.lt_succ_self jstar)
  have hrel := quotSum_succ_rel w θ jstar x
  have hR : (ghrScaleR k : ℤ) = 4 * (k : ℤ) + 4 := by simp only [ghrScaleR]; omega
  refine ⟨(⟨jstar, hj_lt⟩, ⟨(quotSum w θ jstar x - ghrScaleR k).toNat, by omega⟩,
      ⟨(quotSum w θ (jstar + 1) x - 1).toNat, by omega⟩),
    ⟨by dsimp only [candU]; omega, by dsimp only [candV]; omega⟩, ?_⟩
  rintro ⟨j, u, v⟩ ⟨hu, hv⟩
  dsimp only [candU, candV] at hu hv
  have hv_lt := v.isLt
  have hj' : j = ⟨jstar, hj_lt⟩ := Fin.ext <| le_antisymm
    (le_of_not_gt fun h => not_lt.mpr (by omega) (quotSum_lt_R_of_le w θ x h hm))
    (le_of_not_gt fun h => absurd (hmin (j.val + 1) (Nat.succ_lt_succ h)) (by omega))
  subst hj'
  exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only at hu ⊢; omega))
    (Fin.ext (by dsimp only at hv ⊢; omega)))

/-- Bit-length bound on `|Q_j(x) - c|` for any `j ≤ K'(k)` and `0 ≤ c < 10 (k + 1)`. -/
private theorem natAbs_quotSum_sub_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (j : ℕ) (x : BitString k)
    {c : ℤ} (hc0 : 0 ≤ c) (hc_hi : c < 10 * ((k + 1 : ℕ) : ℤ)) :
    (quotSum w θ j x - c).natAbs < 2 ^ ghrLogBound k := by
  have ⟨hlo, hhi⟩ := quotSum_bounds w θ j x
  set K := ghrShiftCount k
  set M : ℤ := ((k + 1 : ℕ) : ℤ) * (2 ^ K : ℤ)
  simp only [ghrScaleR, Nat.cast_mul, Nat.cast_ofNat] at hlo hhi
  have hRS : -(4 * M) ≤ 4 * ((k + 1 : ℕ) : ℤ) * oddMargin w θ x ∧
      4 * ((k + 1 : ℕ) : ℤ) * oddMargin w θ x ≤ 4 * M :=
    abs_le.mp <| by
      rw [abs_mul, abs_of_nonneg (by positivity), Int.abs_eq_natAbs]
      exact (mul_le_mul_of_nonneg_left
        (Int.ofNat_lt.mpr (oddMargin_natAbs_lt hw hθ x)).le (by positivity)).trans_eq
        (by simp only [M, Nat.cast_pow, Nat.cast_ofNat]; ring)
  have hle {z : ℤ} (hz : (2 ^ j : ℤ) * z ≤ 4 * M) : z ≤ 4 * M :=
    (le_or_gt z 0).elim (fun h => h.trans (by positivity)) fun h =>
      (le_mul_of_one_le_left h.le (by exact_mod_cast Nat.one_le_two_pow (n := j))).trans hz
  have hQ_hi := hle (hhi.trans hRS.2)
  have hQ_lo := hle (z := -(quotSum w θ j x + ((k + 1 : ℕ) : ℤ))) (by linarith)
  have hAM : ((k + 1 : ℕ) : ℤ) ≤ M :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.one_le_two_pow (n := K))
  have hle15 : (quotSum w θ j x - c).natAbs ≤ 15 * (k + 1) * 2 ^ K :=
    Nat.cast_le.mp <| (show ((quotSum w θ j x - c).natAbs : ℤ) ≤ 15 * M by omega).trans_eq <| by
      simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  refine (hle15.trans_lt <| Nat.mul_lt_mul_of_pos_right
    (Nat.lt_pow_succ_log_self one_lt_two (15 * (k + 1))) (by positivity)).trans_eq ?_
  rw [← pow_add, ghrLogBound, Nat.add_comm _ K, Nat.succ_eq_add_one, ← Nat.add_assoc]

/-! ### 3. Disjoint prime pairs and Bézout CRT reduction -/

/-- `t` disjoint pairs of distinct primes, all bounded by `Nat.chebyshevPrimeBound (2 * t)`. -/
private theorem exists_prime_pairs (t : ℕ) :
    ∃ p₁ p₂ : Fin t → ℕ,
      Function.Injective p₁ ∧ Function.Injective p₂ ∧
      (∀ r : Fin t, (p₁ r).Prime ∧ (p₂ r).Prime ∧ p₁ r ≠ p₂ r ∧
        p₁ r ≤ Nat.chebyshevPrimeBound (2 * t) ∧ p₂ r ≤ Nat.chebyshevPrimeBound (2 * t)) := by
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq (Nat.le_card_primesLE_mul_log (2 * t))
  let e : Fin (2 * t) ≃ P := (P.equivFinOfCardEq hPcard).symm
  have hidx {a b : Fin (2 * t)} (h : (e a).val = (e b).val) : a.val = b.val :=
    congrArg Fin.val (e.injective (Subtype.ext h))
  have hmem (a : Fin (2 * t)) := Nat.mem_primesLE.mp (hPsub (e a).property)
  exact ⟨fun r => (e ⟨2 * r.val, by omega⟩).val, fun r => (e ⟨2 * r.val + 1, by omega⟩).val,
    fun _ _ h => Fin.ext (Nat.mul_left_cancel two_pos (hidx h)),
    fun _ _ h => Fin.ext (Nat.mul_left_cancel two_pos (Nat.add_right_cancel (hidx h))),
    fun r => ⟨(hmem _).2, (hmem _).2, fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (hidx h),
      (hmem _).1, (hmem _).1⟩⟩

/-- Bézout CRT characterization for a pair of distinct primes. -/
private theorem bezout_crt_dvd_iff {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (X Y : ℤ) :
    let α : ℤ := (p₂ : ℤ) * Nat.gcdB p₁ p₂
    let β : ℤ := (p₁ : ℤ) * Nat.gcdA p₁ p₂
    ((p₁ * p₂ : ℕ) : ℤ) ∣ α * X + β * Y ↔ (p₁ : ℤ) ∣ X ∧ (p₂ : ℤ) ∣ Y := by
  intro α β
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hab : α + β = 1 := by
    simpa only [α, β, hcop.gcd_eq_one, Nat.cast_one, add_comm] using (Nat.gcd_eq_gcd_ab p₁ p₂).symm
  have h1 : α * X + β * Y = X + β * (Y - X) := by rw [eq_sub_of_add_eq hab]; ring
  have h2 : α * X + β * Y = Y + α * (X - Y) := by rw [eq_sub_of_add_eq' hab]; ring
  rw [Nat.cast_mul]
  exact ⟨fun h => ⟨(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
      (h1 ▸ (dvd_mul_right _ _).trans h),
    (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
      (h2 ▸ (dvd_mul_left _ _).trans h)⟩,
    fun ⟨a, b⟩ => (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
      (h1.symm ▸ dvd_add a (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      (h2.symm ▸ dvd_add b (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))⟩

/-- Indicator of a linear congruence modulo `M` as a shifted sum of `2 (k + 1)` integer threshold
gates with weights bounded in `ℓ₁` by `k * M`. -/
private theorem exists_congruence_threshold_sum {k M : ℕ} (hM : 0 < M)
    (c : Fin k → ℤ) (c₀ : ℤ) :
    ∃ (w : Fin (k + 1) → Bool → Fin k → ℤ) (θ : Fin (k + 1) → Bool → ℤ),
      (∀ m b, (∑ i : Fin k, (w m b i).natAbs) ≤ k * M) ∧
      ∀ x : BitString k,
        (∑ m : Fin (k + 1), ∑ b : Bool, (intLtfEval (w m b) (θ m b) x).toNat) =
          (if (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) then 1 else 0) + (k + 1) := by
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  let wMod (i : Fin k) : ℤ := c i % (M : ℤ)
  let target : ℤ := (-c₀) % (M : ℤ)
  let Z (x : BitString k) : ℤ := ∑ i : Fin k, wMod i * ((x i).toNat : ℤ)
  let U (m : Fin (k + 1)) : ℤ := target + (m.val : ℤ) * (M : ℤ)
  have hwMod (i : Fin k) : 0 ≤ wMod i ∧ wMod i < (M : ℤ) :=
    ⟨Int.emod_nonneg _ hMZ.ne', Int.emod_lt_of_pos _ hMZ⟩
  refine ⟨fun _ b i => if b then wMod i else -wMod i, fun m b => if b then U m else -U m,
    fun _ b => (sum_le_sum (g := fun _ => M) fun i _ => by
      have := hwMod i
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] <;> omega).trans_eq
      (by simp), fun x => ?_⟩
  rw [sum_congr rfl fun m _ => show (∑ b : Bool, _) = (if Z x = U m then 1 else 0) + 1 by
      simp only [Fintype.sum_bool, intLtfEval, ↓reduceIte, Bool.false_eq_true, neg_mul,
        sum_neg_distrib, neg_le_neg_iff]
      split_ifs with h
      · simp [Z, h]
      · rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [Z, h1.le, h1.not_ge],
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 1
  set Sx : ℤ := ∑ i : Fin k, c i * ((x i).toNat : ℤ)
  have hdvd_iff : (M : ℤ) ∣ c₀ + Sx ↔ Z x % (M : ℤ) = target := by
    have hsub : (M : ℤ) ∣ Sx - Z x := by
      rw [← sum_sub_distrib]
      exact dvd_sum fun i _ =>
        sub_mul (c i) (wMod i) _ ▸ (Int.modEq_iff_dvd.mp (Int.mod_modEq (c i) M)).mul_right _
    rw [show c₀ + Sx = (c₀ + Z x) + (Sx - Z x) by ring, dvd_add_left hsub,
      ← dvd_neg, show -(c₀ + Z x) = (-c₀) - Z x by ring]
    exact Int.modEq_iff_dvd.symm
  have hU_inj : Function.Injective U := fun _ _ h => Fin.ext <| by
    exact_mod_cast mul_right_cancel₀ hMZ.ne' (add_left_cancel h)
  by_cases hdvd : (M : ℤ) ∣ c₀ + Sx
  · have hq_nn : 0 ≤ Z x / (M : ℤ) :=
      Int.ediv_nonneg (sum_nonneg fun i _ => mul_nonneg (hwMod i).1 (by positivity)) hMZ.le
    have hq_le : Z x / (M : ℤ) ≤ (k : ℤ) :=
      Int.ediv_le_of_le_mul hMZ (sum_mul_toNat_le_mul hMZ.le (fun i => (hwMod i).2.le) x)
    let m₀ : Fin (k + 1) := ⟨(Z x / (M : ℤ)).toNat, by omega⟩
    have hm₀ : Z x = U m₀ := by
      simp only [U, m₀, Int.toNat_of_nonneg hq_nn]
      linarith [hdvd_iff.mp hdvd ▸ Int.mul_ediv_add_emod (Z x) (M : ℤ)]
    simp only [ite_eq_left hdvd, hm₀, hU_inj.eq_iff, sum_ite_eq, mem_univ, ↓reduceIte]
  · rw [ite_eq_right hdvd]
    exact sum_eq_zero fun m _ => ite_eq_right fun hEq => hdvd <| hdvd_iff.mpr <| by
      simp [U, hEq, target]

/-! ### 4. Core pointwise `t`-approximation of any real-weight LTF -/

/-- Number of indices where `q r` implies `p r ∣ z` (for injective primes `p` and `0 < |z| < 2 ^ L`)
is at most `L`. -/
private theorem sum_ite_le_of_prime_dvd {t L : ℕ} {p : Fin t → ℕ} {q : Fin t → Prop}
    [DecidablePred q] (hinj : Function.Injective p) (hpr : ∀ r, (p r).Prime)
    {z : ℤ} (hz0 : z ≠ 0) (hz : z.natAbs < 2 ^ L) (hq : ∀ r, q r → (p r : ℤ) ∣ z) :
    (∑ r : Fin t, if q r then 1 else 0) ≤ L := by
  rw [← card_filter]
  exact (card_le_card_of_injOn (t := (univ.image p).filter fun m : ℕ => (m : ℤ) ∣ z) p
    (fun r hr => mem_filter.mpr ⟨mem_image_of_mem p (mem_univ r), hq r (mem_filter.mp hr).2⟩)
    hinj.injOn).trans <| (Nat.card_filter_prime_dvd_le_log (fun _m hm =>
      match mem_image.mp hm with | ⟨r, _, hr⟩ => hr ▸ hpr r) hz0).trans
    (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hz0) hz).le

/-- **Core GHR/Hofmeister atomic sandwich**: for every real-weight LTF `ltfEval w_real θ_real` on
`k` bits and every precision parameter `t`, there exist `G = ghrAtomicGateCount k t` integer-weight
threshold gates `(bw, bθ)` of bottom `ℓ₁`-weight at most `ghrAtomicBottomL1 k t` and an explicit
offset `C₀` such that for every `x : BitString k`,
`C₀ + t · 1[ltfEval w_real θ_real x] ≤ ∑ ι, 1[intLtfEval (bw ι) (bθ ι) x]
  ≤ C₀ + t · 1[ltfEval w_real θ_real x] + ghrCollisionBound k`. -/
private theorem exists_atomic_ltf_sandwich {k t : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ (bw : Fin (ghrAtomicGateCount k t) → Fin k → ℤ)
      (bθ : Fin (ghrAtomicGateCount k t) → ℤ),
      (∀ ι, (∑ i : Fin k, (bw ι i).natAbs) ≤ ghrAtomicBottomL1 k t) ∧
      ∀ x : BitString k,
        let bit := (ltfEval w_real θ_real x).toNat
        ghrOffset k t + t * bit ≤
          (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) ∧
        (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) ≤
          ghrOffset k t + t * bit + ghrCollisionBound k := by
  obtain ⟨w, θ, heq, -, -, hw0, hθ0, -⟩ := exists_intLtfEval_eq_ltfEval w_real θ_real
  have hw (i : Fin k) := (hw0 i).trans (factorial_succ_le_two_pow k)
  have hθ := hθ0.trans (factorial_succ_le_two_pow k)
  obtain ⟨p₁, p₂, hinj1, hinj2, hp⟩ := exists_prime_pairs t
  let α (r : Fin t) : ℤ := (p₂ r : ℤ) * Nat.gcdB (p₁ r) (p₂ r)
  let β (r : Fin t) : ℤ := (p₁ r : ℤ) * Nat.gcdA (p₁ r) (p₂ r)
  choose gw gθ hgL1 hgSum using fun (r : Fin t) (c : GhrCand k) =>
    exists_congruence_threshold_sum (Nat.mul_pos (hp r).1.pos (hp r).2.1.pos)
      (fun i => α r * quotWeight w c.1.val i + β r * quotWeight w (c.1.val + 1) i)
      (α r * (quotConst k θ c.1.val - candU k c.2.1) +
        β r * (quotConst k θ (c.1.val + 1) - candV k c.2.2))
  let e := (Fintype.equivFinOfCardEq (card_ghrGateIdx k t)).symm
  refine ⟨fun ι => gw (e ι).1.1 (e ι).1.2 (e ι).2.1 (e ι).2.2,
    fun ι => gθ (e ι).1.1 (e ι).1.2 (e ι).2.1 (e ι).2.2, fun ι => (hgL1 _ _ _ _).trans <|
      Nat.mul_le_mul_left k ((Nat.mul_le_mul (hp _).2.2.2.1 (hp _).2.2.2.2).trans_eq (sq _).symm),
    fun x => ?_⟩
  let hit (r : Fin t) (c : GhrCand k) : Prop :=
    (p₁ r : ℤ) ∣ (quotSum w θ c.1.val x - candU k c.2.1) ∧
      (p₂ r : ℤ) ∣ (quotSum w θ (c.1.val + 1) x - candV k c.2.2)
  let hitOf (c : GhrCand k) : ℕ := ∑ r : Fin t, if hit r c then 1 else 0
  have hsum_coll (A : Finset (GhrCand k))
      (hA : ∀ c ∈ A, ¬ (quotSum w θ c.1.val x = candU k c.2.1 ∧
        quotSum w θ (c.1.val + 1) x = candV k c.2.2)) :
      (∑ c ∈ A, hitOf c) ≤ ghrCollisionBound k :=
    ((sum_le_sum (g := fun _ => ghrLogBound k) fun c hc =>
      if hu : quotSum w θ c.1.val x ≠ candU k c.2.1 then
        sum_ite_le_of_prime_dvd hinj1 (fun r => (hp r).1) (sub_ne_zero.mpr hu)
          (natAbs_quotSum_sub_lt hw hθ _ x (candU_bounds k _).1.le (candU_bounds k _).2)
          fun _ h => h.1
      else sum_ite_le_of_prime_dvd hinj2 (fun r => (hp r).2.1)
        (sub_ne_zero.mpr fun hv => hA c hc ⟨not_not.mp hu, hv⟩)
        (natAbs_quotSum_sub_lt hw hθ _ x (candV_bounds k _).1 (candV_bounds k _).2)
        fun _ h => h.2).trans_eq (by simp)).trans <|
      (Nat.mul_le_mul_right (ghrLogBound k) (card_le_univ A)).trans_eq
        (by rw [ghrCollisionBound, card_ghrCand])
  rw [← heq x, intLtfEval_eq_decide_oddMargin_pos,
    show (∑ ι, _) = ghrOffset k t + ∑ c, hitOf c by
      rw [e.sum_comp fun g => (intLtfEval (gw g.1.1 g.1.2 g.2.1 g.2.2)
          (gθ g.1.1 g.1.2 g.2.1 g.2.2) x).toNat, Fintype.sum_prod_type, Fintype.sum_prod_type,
        sum_congr rfl fun r _ => sum_congr rfl fun c _ =>
          show _ = (if hit r c then 1 else 0) + (k + 1) by
            rw [Fintype.sum_prod_type, hgSum r c x, if_congr (show _ ↔ hit r c by
              convert bezout_crt_dvd_iff (hp r).1 (hp r).2.1 (hp r).2.2.1
                (quotSum w θ c.1.val x - candU k c.2.1)
                (quotSum w θ (c.1.val + 1) x - candV k c.2.2) using 2
              simp only [quotSum, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring) rfl rfl],
        sum_congr rfl fun _ _ => sum_add_distrib, sum_add_distrib, sum_comm, Nat.add_comm]
      simp only [sum_const, card_univ, Fintype.card_fin, card_ghrCand, smul_eq_mul, ghrOffset,
        mul_assoc, hitOf]]
  by_cases hpos : 0 < oddMargin w θ x
  · obtain ⟨cstar, hcstar_eq, hcstar_uniq⟩ := existsUnique_transition_of_pos hw hθ x hpos
    rw [← add_sum_erase univ hitOf (mem_univ cstar),
      show hitOf cstar = t by simp [hitOf, hit, hcstar_eq.1, hcstar_eq.2]]
    have := hsum_coll (univ.erase cstar) fun c hc hm => (mem_erase.mp hc).1 (hcstar_uniq c hm)
    simp only [hpos, decide_true, Bool.toNat_true, mul_one]; omega
  · have := hsum_coll univ fun c _ hm => absurd
      (hm.1 ▸ quotSum_neg_of_oddMargin_neg w θ c.1.val x
        (lt_of_le_of_ne (not_lt.mp hpos) (oddMargin_ne_zero w θ x)))
      (not_lt.mpr (candU_bounds k c.2.1).1.le)
    simp only [hpos, decide_false, Bool.toNat_false, mul_zero, add_zero]; omega

/-! ### 5. Single-gate `THR ⊆ MAJ ∘ MAJ` and depth-2 `MAJ ∘ THR = MAJ ∘ MAJ` -/

/-- **Goldmann–Håstad–Razborov / Hofmeister weight elimination (single-gate `MajOfMajGate` form)**
([GoldmannHastadRazborov1992], [Hofmeister1996]): every arbitrary real-weight linear threshold
function `ltfEval w_real θ_real` on `k` bits is computed identically by a `MajOfMajGate k` with
all top weights equal to `+1`, gate count `ghrAtomicGateCount k (ghrCollisionBound k + 1)` (which
equals `topWeightL1`), and maximum bottom `ℓ₁`-weight at most
`ghrAtomicBottomL1 k (ghrCollisionBound k + 1)` — all polynomial in `k`. -/
theorem exists_majOfMajGate_eq_ltfEval {k : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ C : MajOfMajGate k,
      (∀ x : BitString k, C.eval x = ltfEval w_real θ_real x) ∧
      (∀ j : Fin C.gateCount, C.topWeight j = 1) ∧
      C.gateCount = ghrAtomicGateCount k (ghrCollisionBound k + 1) ∧
      C.topWeightL1 = ghrAtomicGateCount k (ghrCollisionBound k + 1) ∧
      C.maxBottomWeightL1 ≤ ghrAtomicBottomL1 k (ghrCollisionBound k + 1) := by
  set t := ghrCollisionBound k + 1
  obtain ⟨bw, bθ, hL1, hsand⟩ := exists_atomic_ltf_sandwich (t := t) w_real θ_real
  refine ⟨⟨ghrAtomicGateCount k t, fun _ => 1, (ghrOffset k t + t : ℕ), bw, bθ⟩, fun x => ?_,
    fun _ => rfl, rfl, by simp [MajOfMajGate.topWeightL1], Finset.sup_le fun j _ => hL1 j⟩
  have ⟨hlo, hhi⟩ := hsand x
  rw [MajOfMajGate.eval, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [one_mul, ← Nat.cast_sum, Nat.cast_le]
  cases hb : ltfEval w_real θ_real x <;> simp [hb] at hlo hhi ⊢ <;> omega

/-- Conditional negation of a real-weight linear threshold function is again a real-weight linear
threshold function (via Muroga integer representation). -/
private theorem exists_ltfEval_eq_cond_not {k : ℕ} (neg : Prop) [Decidable neg]
    (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w' : Fin k → ℝ) (θ' : ℝ),
      ∀ x : BitString k, ltfEval w' θ' x = if neg then !ltfEval w θ x else ltfEval w θ x := by
  by_cases h : neg
  · obtain ⟨w_int, θ_int, heq, -⟩ := exists_intLtfEval_eq_ltfEval w θ
    refine ⟨fun i => ((-w_int i : ℤ) : ℝ), ((1 - θ_int : ℤ) : ℝ), fun x => ?_⟩
    rw [ite_eq_left h, ltfEval_intCast, ← heq x, intLtfEval, intLtfEval, Bool.eq_iff_iff,
      decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [neg_mul, sum_neg_distrib]; omega
  · exact ⟨w, θ, fun _ => (ite_eq_right h).symm⟩

/-- **Goldmann–Håstad–Razborov depth-2 weight collapse (`MAJ ∘ THR ⊆ MAJ ∘ MAJ`)**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every `MajOfThrGate k` `C` of top `ℓ₁`-weight `W = C.topWeightL1` (with
arbitrary real bottom weights and unrestricted bottom gate count) is computed identically by a
`MajOfMajGate k` `D` with nonnegative top weights, `D.gateCount ≤ ghrMajThrGateCount k W`,
`D.topWeightL1 = ghrMajThrGateCount k W`, and `D.maxBottomWeightL1 ≤ ghrMajThrBotL1 k W`. -/
theorem exists_majOfMajGate_eq_majOfThrGate {k : ℕ} (C : MajOfThrGate k) :
    ∃ D : MajOfMajGate k,
      (∀ x : BitString k, D.eval x = C.eval x) ∧
      (∀ j : Fin D.gateCount, 0 ≤ D.topWeight j) ∧
      D.gateCount ≤ ghrMajThrGateCount k C.topWeightL1 ∧
      D.topWeightL1 = ghrMajThrGateCount k C.topWeightL1 ∧
      D.maxBottomWeightL1 ≤ ghrMajThrBotL1 k C.topWeightL1 := by
  set W := C.topWeightL1
  set S : Finset (Fin C.gateCount) := univ.filter fun a => C.topWeight a ≠ 0
  let eS : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
  have hsum_eS {f : Fin C.gateCount → ℕ} (hf : ∀ a, C.topWeight a = 0 → f a = 0) :
      (∑ a : Fin S.card, f (eS a).val) = ∑ a, f a :=
    (eS.sum_comp fun s : S => f s.val).trans <| (sum_coe_sort S f).trans <|
      sum_subset (subset_univ S) fun a _ ha => hf a (by simpa [S] using ha)
  let dCoeff (a : Fin S.card) : ℕ := (C.topWeight (eS a).val).natAbs
  have hd_sum : ∑ a, dCoeff a = W :=
    hsum_eS (f := fun a => (C.topWeight a).natAbs) (by simp +contextual)
  have hS_card : S.card ≤ W := hd_sum ▸ (sum_le_sum (f := fun _ => 1) fun a _ =>
    Int.natAbs_pos.mpr (mem_filter.mp (eS a).property).2).trans_eq' (by simp)
  choose wFlip θFlip hFlip using fun a : Fin S.card =>
    exists_ltfEval_eq_cond_not (C.topWeight (eS a).val < 0)
      (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val)
  set t := W * ghrCollisionBound k + 1
  set G := ghrAtomicGateCount k t
  set C₀ := ghrOffset k t
  choose bw bθ hbL1 hbsand using fun a : Fin S.card =>
    exists_atomic_ltf_sandwich (t := t) (wFlip a) (θFlip a)
  let ePair : Fin (S.card * G) ≃ Fin S.card × Fin G := finProdFinEquiv.symm
  let θShift : ℤ := C.topThreshold +
    ∑ a : Fin C.gateCount, if C.topWeight a < 0 then ((C.topWeight a).natAbs : ℤ) else 0
  refine ⟨⟨S.card * G, fun idx => (dCoeff (ePair idx).1 : ℤ), (t : ℤ) * θShift + (W : ℤ) * (C₀ : ℤ),
      fun idx => bw (ePair idx).1 (ePair idx).2, fun idx => bθ (ePair idx).1 (ePair idx).2⟩,
    fun x => ?_, fun _ => Int.natCast_nonneg _, Nat.mul_le_mul_right G hS_card, ?_,
    Finset.sup_le fun idx _ => hbL1 (ePair idx).1 (ePair idx).2⟩
  · let bit (a : Fin S.card) : ℕ := (ltfEval (wFlip a) (θFlip a) x).toNat
    let targetSum : ℕ := ∑ a : Fin S.card, dCoeff a * bit a
    let actualSum : ℕ :=
      ∑ a : Fin S.card, dCoeff a * ∑ ι : Fin G, (intLtfEval (bw a ι) (bθ a ι) x).toNat
    have hC_rewrite : _ = (targetSum : ℤ) :=
      (Cslib.sum_int_mul_toNat_add_negWeightShift C.topWeight
        (fun a => ltfEval (C.bottomWeight a) (C.bottomThreshold a) x)).trans <|
        congrArg Nat.cast <| (hsum_eS (by simp +contextual)).symm.trans <|
          sum_congr rfl fun a _ => by rw [← hFlip a x]
    have hbase : ∑ a, dCoeff a * (C₀ + t * bit a) = W * C₀ + t * targetSum := by
      simp only [mul_add, mul_left_comm (dCoeff _) t, sum_add_distrib, ← sum_mul, ← mul_sum, hd_sum,
        targetSum]
    have hlo : (W : ℤ) * C₀ + t * targetSum ≤ actualSum := by
      exact_mod_cast hbase.symm.trans_le <|
        sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).1
    have hhi : (actualSum : ℤ) < W * C₀ + t * (targetSum + 1) := by
      exact_mod_cast (((sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).2).trans_eq <| by
          rw [sum_congr rfl fun a _ => mul_add _ _ _, sum_add_distrib, hbase, ← sum_mul, hd_sum]
        ).trans_lt (Nat.add_lt_add_left (Nat.lt_succ_self _) _)).trans_eq
          (by simp only [Nat.succ_eq_add_one, t]; ring)
    dsimp only [MajOfMajGate.eval, MajOfThrGate.eval]
    rw [intLtfEval, intLtfEval,
      show (∑ idx, _) = (actualSum : ℤ) by
        rw [ePair.sum_comp fun p : Fin S.card × Fin G =>
          (dCoeff p.1 : ℤ) * ((intLtfEval (bw p.1 p.2) (bθ p.1 p.2) x).toNat : ℤ)]
        simp only [Fintype.sum_prod_type, actualSum, Nat.cast_sum, Nat.cast_mul, mul_sum],
      Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      show (C.topThreshold ≤ _) ↔ θShift ≤ (targetSum : ℤ) by dsimp only [θShift]; omega]
    exact ⟨fun hD => by_contra fun hlt => by
        linarith only [hD, hhi, mul_le_mul_of_nonneg_left
          (show (targetSum : ℤ) + 1 ≤ θShift by omega) (Nat.cast_nonneg t)],
      fun hC => by linarith only [hlo, mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg t)]⟩
  · exact (ePair.sum_comp fun p : Fin S.card × Fin G => ((dCoeff p.1 : ℤ)).natAbs).trans <| by
      simp only [Fintype.sum_prod_type, Int.natAbs_natCast, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, ← sum_mul, hd_sum, mul_comm G, G, t, ghrMajThrGateCount]

/-- **Depth-2 threshold class collapse**: `MajOfThrClass = MajOfMajClass`
([GoldmannHastadRazborov1992]). Every language computed by polynomial-top-weight `MAJ ∘ THR`
circuits (with arbitrary real bottom weights and unrestricted bottom fan-in) is computed by
polynomial-weight `MAJ ∘ MAJ` circuits. -/
theorem majOfThrClass_eq_majOfMajClass : MajOfThrClass = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ majOfMajClass_subset_majOfThrClass
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => max (ghrMajThrGateCount n (s n)) (ghrMajThrBotL1 n (s n)),
    (polynomiallyBounded_ghrMajThrGateCount PolynomiallyBounded.id hs).max
      (polynomiallyBounded_ghrMajThrBotL1 PolynomiallyBounded.id hs), fun n => ?_⟩
  obtain ⟨C, htop, heval⟩ := hL n
  obtain ⟨D, hDeval, -, -, hDtop, hDbot⟩ := exists_majOfMajGate_eq_majOfThrGate C
  exact ⟨D, (hDtop.le.trans (ghrMajThrGateCount_mono le_rfl htop)).trans (le_max_left _ _),
    (hDbot.trans (ghrMajThrBotL1_mono le_rfl htop)).trans (le_max_right _ _),
    fun x => (heval x).trans (by rw [hDeval x])⟩

/-! ### 6. Lowering integer-weight gates to canonical `Circuit Threshold.signature` -/

private def weightWireList {m : ℕ} (w : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (w i) i

private theorem length_weightWireList {m : ℕ} (w : Fin m → ℕ) :
    (weightWireList w).length = ∑ i : Fin m, w i := by
  simp [weightWireList, List.length_flatMap, Fin.sum_univ_def]

private theorem weight_get_weightWireList {m : ℕ} (w : Fin m → ℕ) (x : BitString m) :
    BitString.weight (fun a : Fin (weightWireList w).length => x ((weightWireList w).get a)) =
      ∑ i : Fin m, w i * (x i).toNat := by
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_def]
  change (List.map ((fun i => (x i).toNat) ∘ (weightWireList w).get) _).sum = _
  rw [← List.map_map, List.map_get_finRange, weightWireList, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- Single unweighted `Threshold` gate implementing a non-negative integer LTF by replicating
input wire `i` with multiplicity `w i`. -/
def nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    Circuit Threshold.signature m 1 :=
  let L := weightWireList w
  let cutoff : ℕ := if θ ≤ 0 then 0 else if (L.length : ℤ) < θ then L.length + 1 else θ.toNat
  Circuit.oneGate (σ := Threshold.signature) (.threshold L.length cutoff) (fun a => L.get a)

/-- `nonnegIntLtfGate w θ` computes `intLtfEval (fun i => (w i : ℤ)) θ`. -/
theorem eval_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) (x : BitString m) :
    (nonnegIntLtfGate w θ).eval Threshold.interpretation x 0 =
      intLtfEval (fun i => (w i : ℤ)) θ x := by
  simp only [nonnegIntLtfGate, intLtfEval, Circuit.eval_oneGate, Threshold.interpretation_threshold,
    threshold_apply, weight_get_weightWireList, length_weightWireList, ← Nat.cast_mul,
    ← Nat.cast_sum]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hle_W : (∑ i : Fin m, w i * (x i).toNat) ≤ ∑ i : Fin m, w i :=
    sum_le_sum fun i _ => by cases x i <;> simp
  split_ifs <;> omega

/-- `nonnegIntLtfGate` has size `1`. -/
theorem size_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).size = 1 := by
  simp [nonnegIntLtfGate]

/-- `nonnegIntLtfGate` has raw depth `1`. -/
theorem depth_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depth = 1 :=
  Circuit.depth_oneGate _ _

/-- `nonnegIntLtfGate` has threshold depth `1`. -/
theorem depthWith_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depthWith Threshold.thresholdCost = 1 :=
  Circuit.depthWith_oneGate _ _ _

/-- Total wire count of `nonnegIntLtfGate w θ` equals `∑ i, w i`. -/
theorem totalFanIn_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).totalFanIn = ∑ i : Fin m, w i := by
  simpa only [nonnegIntLtfGate, Circuit.totalFanIn, Circuit.cost_program_oneGate] using
    length_weightWireList w

private def signedInputLayer {m : ℕ} (w : Fin m → ℤ) : Circuit Threshold.signature m m :=
  Circuit.pi fun i =>
    if w i < 0 then Circuit.oneGate (σ := Threshold.signature) .not (fun _ => i)
    else Circuit.wiring Threshold.signature (fun _ => i)

private theorem eval_signedInputLayer {m : ℕ} (w : Fin m → ℤ) (x : BitString m) (i : Fin m) :
    (signedInputLayer w).eval Threshold.interpretation x i =
      if w i < 0 then !x i else x i := by
  unfold signedInputLayer; rw [Circuit.eval_pi]; dsimp only; split_ifs <;> rfl

private theorem totalFanIn_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).totalFanIn ≤ m := by
  rw [signedInputLayer, Circuit.totalFanIn, Circuit.cost_program_pi]
  exact (sum_le_sum (g := fun _ => 1) fun i _ => by
    by_cases h : w i < 0
    · rw [ite_eq_left h, Circuit.cost_program_oneGate]
    · rw [ite_eq_right h, Circuit.cost_program_wiring]
      exact Nat.zero_le 1).trans_eq (by simp)

/-- Unweighted `Threshold` circuit implementing a signed integer LTF `intLtfEval w θ` using one
negation input layer and one unweighted threshold gate. -/
def signedIntLtfCircuit {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    Circuit Threshold.signature m 1 :=
  (nonnegIntLtfGate (fun i => (w i).natAbs)
      (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)).comp (signedInputLayer w)

/-- `signedIntLtfCircuit w θ` computes `intLtfEval w θ`. -/
theorem eval_signedIntLtfCircuit {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) (x : BitString m) :
    (signedIntLtfCircuit w θ).eval Threshold.interpretation x 0 = intLtfEval w θ x := by
  have hsum := Cslib.sum_int_mul_toNat_add_negWeightShift w x
  simp only [signedIntLtfCircuit, Circuit.eval_comp, eval_nonnegIntLtfGate, intLtfEval,
    eval_signedInputLayer]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [Nat.cast_sum, Nat.cast_mul] at hsum; omega

/-- Size of `signedIntLtfCircuit w θ` is at most `m + 1`. -/
theorem size_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).size ≤ m + 1 := by
  circuit_bound [signedIntLtfCircuit, size_nonnegIntLtfGate, signedInputLayer]

/-- Raw depth of `signedIntLtfCircuit w θ` is at most `2`. -/
theorem depth_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depth ≤ 2 := by
  circuit_bound [signedIntLtfCircuit, depth_nonnegIntLtfGate, signedInputLayer]

/-- Threshold depth of `signedIntLtfCircuit w θ` is at most `1`. -/
theorem depthWith_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depthWith Threshold.thresholdCost ≤ 1 := by
  circuit_bound [signedIntLtfCircuit, depthWith_nonnegIntLtfGate, signedInputLayer,
    Threshold.thresholdCost]

/-- Total wire count of `signedIntLtfCircuit w θ` is at most `m + ∑ i, |w i|`. -/
theorem totalFanIn_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).totalFanIn ≤ m + ∑ i : Fin m, (w i).natAbs := by
  rw [signedIntLtfCircuit, Circuit.totalFanIn, Circuit.cost_program_comp]
  exact Nat.add_le_add (totalFanIn_signedInputLayer_le w) (totalFanIn_nonnegIntLtfGate _ _).le

/-- Compose a nonnegative-top-weight `MajOfMajGate` over a parallel layer of bottom circuits. -/
private theorem exists_thresholdCircuit_of_majOfMajGate {n k d₁ d₂ Sbot Wbot : ℕ}
    (M' : MajOfMajGate k) (hnn : ∀ j, 0 ≤ M'.topWeight j)
    (Dbot : Fin M'.gateCount → Circuit Threshold.signature n 1) (f : BitString n → BitString k)
    (heval : ∀ j x, (Dbot j).eval Threshold.interpretation x 0 =
      intLtfEval (M'.bottomWeight j) (M'.bottomThreshold j) (f x))
    (hd1 : ∀ j, (Dbot j).depthWith Threshold.thresholdCost ≤ d₁)
    (hd2 : ∀ j, (Dbot j).depth ≤ d₂)
    (hS : ∀ j, (Dbot j).size ≤ Sbot) (hW : ∀ j, (Dbot j).totalFanIn ≤ Wbot) :
    ∃ D : Circuit Threshold.signature n 1,
      (∀ x, D.eval Threshold.interpretation x 0 = M'.eval (f x)) ∧
      D.depthWith Threshold.thresholdCost ≤ d₁ + 1 ∧
      D.depth ≤ d₂ + 1 ∧
      D.size ≤ 1 + M'.gateCount * Sbot ∧
      D.totalFanIn ≤ M'.topWeightL1 + M'.gateCount * Wbot := by
  refine ⟨(nonnegIntLtfGate (fun j => (M'.topWeight j).natAbs) M'.topThreshold).comp
      (Circuit.pi Dbot), fun x => ?_,
    by circuit_bound [depthWith_nonnegIntLtfGate],
    by circuit_bound [depth_nonnegIntLtfGate],
    by circuit_bound [size_nonnegIntLtfGate], ?_⟩
  · simp only [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi, heval, MajOfMajGate.eval,
      show (fun j => ((M'.topWeight j).natAbs : ℤ)) = M'.topWeight from
        funext fun j => Int.natAbs_of_nonneg (hnn j)]
  · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_pi, Nat.add_comm]
    exact Nat.add_le_add (totalFanIn_nonnegIntLtfGate _ _).le
      ((sum_le_sum fun j _ => hW j).trans_eq (by simp))

/-- **Single real-weight threshold gate in canonical depth-2 unweighted `Threshold` circuits**
([GoldmannHastadRazborov1992], [Hofmeister1996]): every arbitrary real-weight
`ltfEval w_real θ_real` on `k` inputs is computed by a canonical `Circuit Threshold.signature k 1`
of threshold depth at most `2` (raw depth at most `3`) with polynomial gate count and total wire
count. -/
theorem exists_thresholdCircuit_eq_ltfEval {k : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ D : Circuit Threshold.signature k 1,
      D.Computes Threshold.interpretation (single (ltfEval w_real θ_real)) ∧
      D.depthWith Threshold.thresholdCost ≤ 2 ∧
      D.depth ≤ 3 ∧
      D.size ≤ 1 + ghrAtomicGateCount k (ghrCollisionBound k + 1) * (k + 1) ∧
      D.totalFanIn ≤
        ghrAtomicGateCount k (ghrCollisionBound k + 1) *
          (1 + k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
  obtain ⟨C, hCeval, hCtop1, hCcnt, hCtopL1, hCbotL1⟩ :=
    exists_majOfMajGate_eq_ltfEval w_real θ_real
  obtain ⟨D, hDeval, hDt, hDd, hDs, hDw⟩ := exists_thresholdCircuit_of_majOfMajGate C
    (fun j => by rw [hCtop1 j]; omega)
    (fun j => signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)) (fun x => x)
    (fun j x => eval_signedIntLtfCircuit _ _ x)
    (fun _ => depthWith_signedIntLtfCircuit_le _ _) (fun _ => depth_signedIntLtfCircuit_le _ _)
    (fun _ => size_signedIntLtfCircuit_le _ _)
    (fun j => (totalFanIn_signedIntLtfCircuit_le _ _).trans <| Nat.add_le_add_left
      ((le_sup (f := fun j => ∑ i : Fin k, (C.bottomWeight j i).natAbs) (mem_univ j)).trans
        hCbotL1) k)
  exact ⟨D, fun x => funext fun o => by rw [Subsingleton.elim o 0, single_apply, hDeval, hCeval],
    hDt, hDd, hCcnt ▸ hDs, hDw.trans_eq (by rw [hCtopL1, hCcnt]; ring)⟩

/-! ### 7. Depth-`d` inductive simulation (`MAJ ∘ THR^d ⊆ MAJ^{d+1}` and `THR^d ⊆ MAJ^{d+1}`) -/

/-- Gate-count upper bound for compiling a `MAJ ∘ THR^d` circuit on `N = n + g` wires with top
`ℓ₁`-weight `W` into a depth-`(d + 1)` unweighted `Threshold` circuit. -/
def ghrDepthSize : ℕ → ℕ → ℕ → ℕ
  | 0, N, _ => N + 1
  | d + 1, N, W => 1 + ghrMajThrGateCount N W * ghrDepthSize d N (ghrMajThrBotL1 N W)

/-- Total wire-count (`Circuit.totalFanIn`) upper bound for compiling a `MAJ ∘ THR^d` circuit on
`N = n + g` wires with top `ℓ₁`-weight `W` into a depth-`(d + 1)` unweighted `Threshold`
circuit. -/
def ghrDepthWire : ℕ → ℕ → ℕ → ℕ
  | 0, N, W => N + W
  | d + 1, N, W =>
    ghrMajThrGateCount N W + ghrMajThrGateCount N W * ghrDepthWire d N (ghrMajThrBotL1 N W)

/-- Monotonicity of `ghrDepthSize` in wire count `N` and top `ℓ₁`-weight `W`. -/
theorem ghrDepthSize_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
    N₁ ≤ N₂ → W₁ ≤ W₂ → ghrDepthSize d N₁ W₁ ≤ ghrDepthSize d N₂ W₂
  | 0, _, _, _, _, hN, _ => Nat.add_le_add_right hN 1
  | d + 1, _, _, _, _, hN, hW => Nat.add_le_add_left (Nat.mul_le_mul (ghrMajThrGateCount_mono hN hW)
      (ghrDepthSize_mono d hN (ghrMajThrBotL1_mono hN hW))) 1

/-- Monotonicity of `ghrDepthWire` in wire count `N` and top `ℓ₁`-weight `W`. -/
theorem ghrDepthWire_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
    N₁ ≤ N₂ → W₁ ≤ W₂ → ghrDepthWire d N₁ W₁ ≤ ghrDepthWire d N₂ W₂
  | 0, _, _, _, _, hN, hW => Nat.add_le_add hN hW
  | d + 1, _, _, _, _, hN, hW => Nat.add_le_add (ghrMajThrGateCount_mono hN hW)
      (Nat.mul_le_mul (ghrMajThrGateCount_mono hN hW)
        (ghrDepthWire_mono d hN (ghrMajThrBotL1_mono hN hW)))

/-- For every fixed depth `d`, `ghrDepthSize d (f n) (g n)` is polynomially bounded whenever `f`
and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrDepthSize : ∀ (d : ℕ) {f g : ℕ → ℕ},
    PolynomiallyBounded f → PolynomiallyBounded g →
    PolynomiallyBounded (fun n => ghrDepthSize d (f n) (g n))
  | 0, _, _, hf, _ => hf.add (.const 1)
  | d + 1, _, _, hf, hg => (PolynomiallyBounded.const 1).add
      ((polynomiallyBounded_ghrMajThrGateCount hf hg).mul
        (polynomiallyBounded_ghrDepthSize d hf (polynomiallyBounded_ghrMajThrBotL1 hf hg)))

/-- For every fixed depth `d`, `ghrDepthWire d (f n) (g n)` is polynomially bounded whenever `f`
and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrDepthWire : ∀ (d : ℕ) {f g : ℕ → ℕ},
    PolynomiallyBounded f → PolynomiallyBounded g →
    PolynomiallyBounded (fun n => ghrDepthWire d (f n) (g n))
  | 0, _, _, hf, hg => hf.add hg
  | d + 1, _, _, hf, hg =>
    let hcnt := polynomiallyBounded_ghrMajThrGateCount hf hg
    hcnt.add (hcnt.mul
      (polynomiallyBounded_ghrDepthWire d hf (polynomiallyBounded_ghrMajThrBotL1 hf hg)))

/-- Core depth-`d` inductive collapse (`MAJ ∘ THR^d ⊆ MAJ^{d+1}`): any integer-weight threshold
gate reading wires of depth at most `d` in a real-weight `WeightedThreshold` program `p` is
computed by a canonical `Circuit Threshold.signature n 1` of threshold depth at most `d + 1`,
raw depth at most `d + 2`, size at most `ghrDepthSize d (n + g) W`, and wire count at most
`ghrDepthWire d (n + g) W`. -/
private theorem exists_thresholdCircuit_of_maj_over_program {n g : ℕ}
    (p : Program WeightedThreshold.signature n g) :
    ∀ (d : ℕ) {m : ℕ} (c : Fin m → ℤ) (θ : ℤ) (ws : Fin m → Wire n g),
      (∀ a : Fin m, p.wireDepths (ws a) ≤ d) →
      ∃ D : Circuit Threshold.signature n 1,
        (∀ x : BitString n,
          D.eval Threshold.interpretation x 0 =
            intLtfEval c θ fun a => p.trace WeightedThreshold.interpretation x (ws a)) ∧
        D.depthWith Threshold.thresholdCost ≤ d + 1 ∧
        D.depth ≤ d + 2 ∧
        D.size ≤ ghrDepthSize d (n + g) (∑ a : Fin m, (c a).natAbs) ∧
        D.totalFanIn ≤ ghrDepthWire d (n + g) (∑ a : Fin m, (c a).natAbs)
  | 0, m, c, θ, ws, hws => by
    choose inIdx hinIdx using fun a : Fin m => show ∃ i : Fin n, ws a = .input i from
      match hw : ws a with
      | .input i => ⟨i, rfl⟩
      | .gate k => absurd (hw ▸ hws a : p.wireDepths (.gate k) ≤ 0) (not_le.mpr (p.depths_pos k))
    let wIn (i : Fin n) : ℤ := ∑ a : Fin m with inIdx a = i, c a
    exact ⟨signedIntLtfCircuit wIn θ, fun x => (eval_signedIntLtfCircuit wIn θ x).trans <|
        congrArg (fun s => decide (θ ≤ s)) <|
          (sum_mul_comp_eq_sum_fiberwise c inIdx fun i => ((x i).toNat : ℤ)).symm.trans <|
            sum_congr rfl fun a _ => by simp [hinIdx a, Program.trace],
      depthWith_signedIntLtfCircuit_le wIn θ, depth_signedIntLtfCircuit_le wIn θ,
      (size_signedIntLtfCircuit_le wIn θ).trans (Nat.add_le_add_right (Nat.le_add_right n g) 1),
      (totalFanIn_signedIntLtfCircuit_le wIn θ).trans (Nat.add_le_add (Nat.le_add_right n g)
        ((sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq
          (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _)))⟩
  | d + 1, m, c, θ, ws, hws => by
    set N := n + g
    set W := ∑ a : Fin m, (c a).natAbs
    let Good : Finset (Wire n g) := univ.filter fun w => p.wireDepths w ≤ d
    have hGood_le : Good.card ≤ N := (card_filter_le _ _).trans_eq (card_univ.trans Wire.card)
    let eG : Fin Good.card ≃ Good := (Good.equivFinOfCardEq rfl).symm
    let goodWires (idx : Fin Good.card) : Wire n g := (eG idx).val
    choose botW botθ hbotEval using fun a : Fin m =>
      exists_ltfEval_trace_of_wireDepths_le_succ p goodWires
        (fun u hu => ⟨eG.symm ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩,
          by simp only [goodWires, Equiv.apply_symm_apply]⟩) (hws a)
    obtain ⟨M', hM'eval, hM'nn, hM'cnt, hM'topL1, hM'botL1⟩ :=
      exists_majOfMajGate_eq_majOfThrGate (⟨m, c, θ, botW, botθ⟩ : MajOfThrGate Good.card)
    choose Dbot hDbot_eval hDbot_tdepth hDbot_depth hDbot_size hDbot_wire using
      fun j : Fin M'.gateCount => exists_thresholdCircuit_of_maj_over_program p d
        (M'.bottomWeight j) (M'.bottomThreshold j) goodWires
        fun idx => (mem_filter.mp (eG idx).property).2
    have hbot_le (j : Fin M'.gateCount) :
        (∑ idx, (M'.bottomWeight j idx).natAbs) ≤ ghrMajThrBotL1 N W :=
      (le_sup (f := fun j => ∑ idx, (M'.bottomWeight j idx).natAbs) (mem_univ j)).trans
        (hM'botL1.trans (ghrMajThrBotL1_mono hGood_le le_rfl))
    obtain ⟨D, hDeval, hDt, hDd, hDs, hDw⟩ := exists_thresholdCircuit_of_majOfMajGate M' hM'nn Dbot
      (fun x idx => p.trace WeightedThreshold.interpretation x (goodWires idx)) hDbot_eval
      hDbot_tdepth hDbot_depth
      (fun j => (hDbot_size j).trans (ghrDepthSize_mono d le_rfl (hbot_le j)))
      (fun j => (hDbot_wire j).trans (ghrDepthWire_mono d le_rfl (hbot_le j)))
    have hcnt := hM'cnt.trans (ghrMajThrGateCount_mono hGood_le le_rfl)
    exact ⟨D, fun x => (hDeval x).trans <| (hM'eval _).trans <|
        congrArg (intLtfEval c θ) (funext fun a => hbotEval a x),
      hDt, hDd, hDs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcnt) 1),
      hDw.trans (Nat.add_le_add (hM'topL1.le.trans (ghrMajThrGateCount_mono hGood_le le_rfl))
        (Nat.mul_le_mul_right _ hcnt))⟩

/-- **Goldmann–Håstad–Razborov depth-`d` weight-elimination theorem (`THR^d ⊆ MAJ^{d+1}`)**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every depth-`d` arbitrary real-weight `WeightedThreshold` circuit `C` on `n`
inputs of size `C.size` is computed identically by a canonical unweighted
`Circuit Threshold.signature n 1` of threshold depth at most `d + 1`, raw depth at most `d + 2`,
size at most `ghrDepthSize d (n + C.size) 1`, and total wire count at most
`ghrDepthWire d (n + C.size) 1` (both polynomial in `n + C.size` for every fixed `d`). -/
theorem exists_thresholdCircuit_of_weightedThreshold {n d : ℕ}
    (C : Circuit WeightedThreshold.signature n 1) (hd : C.depth ≤ d) :
    ∃ D : Circuit Threshold.signature n 1,
      D.eval Threshold.interpretation = C.eval WeightedThreshold.interpretation ∧
      D.depthWith Threshold.thresholdCost ≤ d + 1 ∧
      D.depth ≤ d + 2 ∧
      D.size ≤ ghrDepthSize d (n + C.size) 1 ∧
      D.totalFanIn ≤ ghrDepthWire d (n + C.size) 1 := by
  obtain ⟨D, hDeval, hDt, hDd, hDs, hDw⟩ := exists_thresholdCircuit_of_maj_over_program C.program d
    (fun _ : Fin 1 => (1 : ℤ)) 1 (fun _ : Fin 1 => C.outputs 0)
    (fun _ => (C.outputDepths_le_depth 0).trans hd)
  refine ⟨D, funext fun x => funext fun o => ?_, hDt, hDd, by simpa using hDs, by simpa using hDw⟩
  rw [Subsingleton.elim o 0, hDeval x]
  simp only [intLtfEval, Circuit.eval, Fin.sum_univ_one, one_mul, Function.comp_apply]
  cases C.program.trace WeightedThreshold.interpretation x (C.outputs 0) <;> decide

/-- **Goldmann–Håstad–Razborov depth-`d` simulation by canonical unweighted majority circuits**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every depth-`d` real-weight `WeightedThreshold` circuit `C` on `n` inputs is
computed identically by a `Circuit Unbounded.extSignature n 1` over
`Unbounded.extInterpretation majority` of majority-gate depth at most `d + 1`, raw depth at most
`2 * (d + 2)`, size at most `3 * ghrDepthSize d (n + C.size) 1`, and total wire count at most
`2 * ghrDepthWire d (n + C.size) 1 + 2 * ghrDepthSize d (n + C.size) 1`. -/
theorem exists_majorityCircuit_of_weightedThreshold {n d : ℕ}
    (C : Circuit WeightedThreshold.signature n 1) (hd : C.depth ≤ d) :
    ∃ D : Circuit Unbounded.extSignature n 1,
      D.eval (Unbounded.extInterpretation majority) = C.eval WeightedThreshold.interpretation ∧
      D.depthWith majorityCost ≤ d + 1 ∧
      D.depth ≤ 2 * (d + 2) ∧
      D.size ≤ 3 * ghrDepthSize d (n + C.size) 1 ∧
      D.totalFanIn ≤
        2 * ghrDepthWire d (n + C.size) 1 + 2 * ghrDepthSize d (n + C.size) 1 := by
  obtain ⟨T, hTeval, hTmd, hTd, hTs, hTw⟩ := exists_thresholdCircuit_of_weightedThreshold C hd
  obtain ⟨D, hDeval, hDmd, hDd, hDs, hDw⟩ := exists_majorityCircuit_of_thresholdCircuit T
  exact ⟨D, hDeval.trans hTeval, hDmd.trans hTmd, hDd.trans (Nat.mul_le_mul_left 2 hTd),
    hDs.trans (Nat.mul_le_mul_left 3 hTs),
    hDw.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hTw) (Nat.mul_le_mul_left 2 hTs))⟩

/-! ### 8. Depth-`d` classes and `TC⁰` equalities -/

/-- Non-uniform depth-`d` polynomial-wire unweighted threshold/majority class (`MAJ^d`):
languages decided by `Threshold.signature` circuits of threshold depth at most `d`, raw depth
at most `d + 1` (at most one negation layer along any path), polynomially bounded gate count, and
polynomially bounded total wire count (`Circuit.totalFanIn`). -/
@[expose]
def MajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Threshold.signature n 1,
      C.Computes Threshold.interpretation (single (L.slice n)) ∧
      C.depthWith Threshold.thresholdCost ≤ d ∧
      C.depth ≤ d + 1 ∧
      C.size ≤ s n ∧
      C.totalFanIn ≤ s n}

/-- **`THR^d ⊆ MAJ^{d+1}`** ([GoldmannHastadRazborov1992]): every language in
`ConstDepthAt WeightedThreshold.interpretation d` lies in the polynomial-wire unweighted threshold
class `MajDepth (d + 1)`. -/
theorem constDepthAt_weightedThreshold_subset_majDepth_succ (d : ℕ) :
    ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1) := by
  rintro L ⟨s, hs, hL⟩
  have hns := PolynomiallyBounded.id.add hs
  refine ⟨fun n => max (ghrDepthSize d (n + s n) 1) (ghrDepthWire d (n + s n) 1),
    (polynomiallyBounded_ghrDepthSize d hns (.const 1)).max
      (polynomiallyBounded_ghrDepthWire d hns (.const 1)), fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hL n
  obtain ⟨D, hDeval, hDt, hDd, hDs, hDw⟩ := exists_thresholdCircuit_of_weightedThreshold C hCd
  exact ⟨D, fun x => (congrFun hDeval x).trans (hCc x), hDt, hDd,
    (hDs.trans (ghrDepthSize_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans (le_max_left _ _),
    (hDw.trans (ghrDepthWire_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans (le_max_right _ _)⟩

/-- **`ConstDepth WeightedThreshold.interpretation = TC0`** ([GoldmannHastadRazborov1992],
[Hofmeister1996]): constant-depth polynomial-size arbitrary real-weight threshold circuits decide
the exact same class of languages as `TC⁰`. -/
theorem constDepth_weightedThreshold_eq_TC0 :
    ConstDepth WeightedThreshold.interpretation = TC0 := by
  refine Set.Subset.antisymm (fun L hL => ?_)
    (TC0_eq_constDepth_threshold ▸ ConstDepth.mono WeightedThreshold.ofThreshold)
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.mp hL
  obtain ⟨s', hs', hD⟩ := constDepthAt_weightedThreshold_subset_majDepth_succ d ⟨s, hs, hC⟩
  exact TC0_eq_constDepth_threshold ▸ ConstDepth.mem_iff.mpr ⟨d + 2, s', hs', fun n =>
    match hD n with | ⟨D, hDc, _, hDd, hDs, _⟩ => ⟨D, hDc, hDd, hDs⟩⟩

/-- **`⋃ d, MajDepth d = TC0`**: the union of depth-`d` polynomial-wire unweighted threshold classes
is exactly `TC⁰`. -/
theorem iUnion_majDepth_eq_TC0 : (⋃ d, MajDepth d) = TC0 := by
  refine Set.Subset.antisymm (fun L hL => ?_) fun L hL => ?_
  · obtain ⟨d, s, hs, hC⟩ := Set.mem_iUnion.mp hL
    exact TC0_eq_constDepth_threshold ▸ ConstDepth.mem_iff.mpr ⟨d + 1, s, hs, fun n =>
      match hC n with | ⟨C, hCc, _, hCd, hCs, _⟩ => ⟨C, hCc, hCd, hCs⟩⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (iUnion_constDepthAt WeightedThreshold.interpretation ▸
      constDepth_weightedThreshold_eq_TC0.symm ▸ hL)
    exact Set.mem_iUnion.mpr ⟨d + 1, constDepthAt_weightedThreshold_subset_majDepth_succ d hd⟩

end Cslib.Circuits.Boolean.WeightedThreshold
