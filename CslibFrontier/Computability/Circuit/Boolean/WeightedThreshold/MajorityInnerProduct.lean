/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Languages.InnerProduct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Communication.Discrepancy.LinearThreshold
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds for `MAJ ∘ MAJ`, `MAJ ∘ THR`, and `THR_∞ ∘ AND` on inner product

Unconditional exponential lower bounds and complexity separations on inner product modulo 2 for
three classical depth-two threshold circuit classes:

1. **`MAJ ∘ MAJ_W` (Hajnal–Maass–Pudlák–Szegedy–Turán 1993 [HMPST1993]):** Combining the
   unconditional signed-top discriminator lemma
   (`Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree`) with a fiber-wise Lindsey bound
   over `2 W + 1` integer partial-sum fibers gives exact (`m ≥ 1`) and
   `(1 - 1 / (4 (W_top + 1)))`-agreement (`m ≥ 2`) lower bounds
   `W_top ≥ √(2 ^ m) / (4 √(2 W + 1))` and `W_top ≥ √(2 ^ m) / (8 √(2 W + 1))` for any bottom
   left `ℓ₁`-weight bound `W : ℕ`.
2. **`MAJ ∘ THR` with unrestricted bottom real weights and gate count (Goldmann–Håstad–Razborov
   1992 [GoldmannHastadRazborov1992] / Forster 2002 [Forster2002]):** Sorting `X` via `Tuple.sort`
   turns every two-party comparison predicate `0 ≤ u x + v y` into `rk x < cut y`; reusing
   `Communication.indicator_lt_decomp` gives the dyadic-prefix Lindsey lemma
   (`abs_sum_signVal_dotProduct_mul_gt_le`,
   `abs_sum_signVal_dotProduct_mul_signVal_gt_le`), bounding the correlation of every real-weight
   LTF with `IP₂(m)` by `√2 * m * 2 ^ m * √(2 ^ m) + 3 * 2 ^ m`
   (`abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le`). This yields the sharp lower bounds
   `√(2 ^ m) / (2 * (m + 2)) ≤ W_top` (exact, `m ≥ 1`) and
   `√(2 ^ m) / (4 * (m + 2)) ≤ W_top` (`(1 - 1 / (4 (W_top + 1)))`-agreement, `m ≥ 2`).
3. **Complexity separations (`P ⊄ MAJ ∘ THR`, `P ⊄ THR_∞ ∘ AND`):** Canonical
   `Cslib.Language.innerProduct` lies in `Cslib.Complexity.P encBits` (`innerProduct_mem_P`),
   separating `P` from `MajOfThrClass` (hence `MajOfMajClass`) and `ThrOfAndClass`. Concrete
   positive membership witnesses (`firstBitLang_mem_majOfMajClass` and a checked `private example`
   for `ThrOfAndClass`) confirm non-vacuity of the circuit classes on an input-reading
   language. Here the top `MAJ` gate is measured by its signed `ℓ₁`-weight (equivalently unweighted
   fan-in / top wire multiplicity) `W_top := ∑ j, (c j).natAbs`; unrestricted exponential top
   weights (`THR ∘ THR`) remain open and are kept distinct.
4. **`THR_∞ ∘ AND` (unrestricted-degree sparse real PTFs, Forster 2002 [Forster2002]):** Splitting
   each literal conjunction across `x ‖ y` shows each bottom term has communication-matrix rank at
   most `1`, so `Communication.signRank_le_of_realThreshold` gives `signRank ≤ t + 1` and Forster's
   bound gives `2 ^ m ≤ (t + 1) ^ 2` for every `m : ℕ`, yielding `P ⊄ ThrOfAndClass`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfMajGate`: depth-two signed integer-weight
  threshold circuit (`MAJ ∘ MAJ`).
* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfThrGate`: depth-two signed integer-weight top gate
  over arbitrary real-weight bottom LTFs (`MAJ ∘ THR`).
* `Cslib.Circuits.Boolean.WeightedThreshold.literalTermEval`: literal conjunction evaluator.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfAndGate`: depth-two arbitrary real-weight
  threshold gate over literal conjunctions (`THR_∞ ∘ AND`).
* `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang`: concrete input-reading language
  accepting bit strings whose first bit is `true`.
* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfMajClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.MajOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfAndClass`: non-uniform polynomial-weight /
  polynomial-term language classes.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfThrGate_of_depthTwo`:
  bridge from native `WeightedThreshold.depthTwo` to `MajOfThrGate`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMajClass_subset_majOfThrClass`:
  class inclusion `MAJ ∘ MAJ ⊆ MAJ ∘ THR`.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_intLtfEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le`:
  integer-weight fiber Lindsey bounds on `BitString (m + m)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_disagree_ineq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_topWeightL1_ge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_approx_topWeightL1_ge`:
  exact (`m ≥ 1`) and high-agreement (`m ≥ 2`) HMPST lower bounds for `MAJ ∘ MAJ_W`.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_gt_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_gt_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le`:
  dyadic-prefix Lindsey correlation bounds for arbitrary two-party comparison gates and real-weight
  LTFs on `IP₂`.
* `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_intLtf_gt_dotProduct_approx`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_intLtf_gt_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfThr_dotProduct_approx`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfThr_dotProduct`:
  sharp `√(2 ^ m) / (4 * (m + 2))` and `√(2 ^ m) / (2 * (m + 2))` exponential lower bounds for
  `MAJ ∘ GT` and `MAJ ∘ THR`.
* `Cslib.Circuits.Boolean.WeightedThreshold.signRank_thrOfAnd_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_thrOfAnd_dotProduct_succ_sq`:
  sign-rank upper bound and exact `2 ^ m ≤ (t + 1) ^ 2` lower bound for `THR_∞ ∘ AND`.
* `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_mem_P`,
  `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_notMem_majOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_notMem_thrOfAndClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_majOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_thrOfAndClass`:
  unconditional complexity separations from `P`.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [M. Goldmann, J. Håstad, A. A. Razborov, *Majority gates vs. general weighted threshold
  gates*][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Matrix Filter Turing.MultiTapeTM

/-! ### 1. Depth-two circuit models and language classes -/

/-- A depth-two signed integer-weight threshold circuit (`MAJ ∘ MAJ`) on `n` input bits. -/
structure MajOfMajGate (n : ℕ) where
  /-- Number of bottom integer-weight threshold gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Integer weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℤ

/-- Evaluate a `MajOfMajGate` on a `BitString n`. -/
@[expose]
def MajOfMajGate.eval {n : ℕ} (C : MajOfMajGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    intLtfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Top signed `ℓ₁`-weight (equivalently unary top fan-in) `∑ j, |c_j|`. -/
@[expose]
def MajOfMajGate.topWeightL1 {n : ℕ} (C : MajOfMajGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Maximum `ℓ₁`-weight across bottom integer-weight threshold gates. -/
@[expose]
def MajOfMajGate.maxBottomWeightL1 {n : ℕ} (C : MajOfMajGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- A depth-two circuit with a signed integer-weight top gate over arbitrary real-weight bottom
linear threshold gates (`MAJ ∘ THR`) on `n` input bits. -/
structure MajOfThrGate (n : ℕ) where
  /-- Number of bottom real-weight threshold gates (unrestricted in lower bounds). -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Arbitrary real weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℝ
  /-- Arbitrary real threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℝ

/-- Evaluate a `MajOfThrGate` on a `BitString n`. -/
@[expose]
noncomputable def MajOfThrGate.eval {n : ℕ} (C : MajOfThrGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    ltfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Top signed `ℓ₁`-weight (equivalently unary top fan-in) `∑ j, |c_j|`. -/
@[expose]
def MajOfThrGate.topWeightL1 {n : ℕ} (C : MajOfThrGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Embed a `MajOfMajGate` into `MajOfThrGate` by casting bottom integer weights to `ℝ`. -/
@[expose]
def MajOfMajGate.toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) : MajOfThrGate n where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  bottomWeight j a := (C.bottomWeight j a : ℝ)
  bottomThreshold j := (C.bottomThreshold j : ℝ)

@[simp]
theorem MajOfMajGate.eval_toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) (z : BitString n) :
    C.toMajOfThrGate.eval z = C.eval z := by
  simp only [MajOfThrGate.eval, MajOfMajGate.eval, MajOfMajGate.toMajOfThrGate, ltfEval_intCast]

@[simp]
theorem MajOfMajGate.topWeightL1_toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) :
    C.toMajOfThrGate.topWeightL1 = C.topWeightL1 :=
  rfl

/-- Bridge from native `WeightedThreshold.depthTwo`: any `depthTwo top bottom args` whose top
gate has integer weights and threshold evaluates identically to a `MajOfThrGate n` with top
`ℓ₁`-weight `∑ j, (c j).natAbs`. -/
theorem exists_majOfThrGate_of_depthTwo {n : ℕ} (top : Op) (bottom : Fin top.arity → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin n)
    (c : Fin top.arity → ℤ) (θ : ℤ)
    (hw : top.weight = fun j => (c j : ℝ)) (hθ : top.threshold = (θ : ℝ)) :
    ∃ C : MajOfThrGate n,
      C.topWeightL1 = ∑ j : Fin top.arity, (c j).natAbs ∧
      ∀ z : BitString n, (depthTwo top bottom args).eval interpretation z 0 = C.eval z := by
  refine ⟨⟨top.arity, c, θ, fun j a => ∑ b with args j b = a, (bottom j).weight b,
    fun j => (bottom j).threshold⟩, rfl, fun z => ?_⟩
  rw [eval_depthTwo, interpretation_eq_ltfEval, hw, hθ, ltfEval_intCast, MajOfThrGate.eval]
  exact congrArg (intLtfEval c θ) <| funext fun j =>
    congrArg (fun s => decide ((bottom j).threshold ≤ s)) <|
      sum_mul_comp_eq_sum_fiberwise (bottom j).weight (args j) fun a => ((z a).toNat : ℝ)

/-- Evaluate the literal conjunction `(⋀_{a ∈ P} z_a) ∧ (⋀_{a ∈ N} ¬ z_a)`. -/
@[expose]
def literalTermEval {n : ℕ} (P N : Finset (Fin n)) (z : BitString n) : Bool :=
  decide ((∀ a ∈ P, z a = true) ∧ (∀ a ∈ N, z a = false))

/-- A depth-two `THR_∞ ∘ AND` circuit (sparse unrestricted-degree real polynomial threshold
function over literals) on `n` input bits. -/
structure ThrOfAndGate (n : ℕ) where
  /-- Number of literal conjunction terms. -/
  termCount : ℕ
  /-- Arbitrary real weight of each conjunction term. -/
  weight : Fin termCount → ℝ
  /-- Arbitrary real threshold (ties accepted). -/
  threshold : ℝ
  /-- Positive literal coordinates for each term. -/
  posLits : Fin termCount → Finset (Fin n)
  /-- Negative literal coordinates for each term. -/
  negLits : Fin termCount → Finset (Fin n)

/-- Evaluate a `ThrOfAndGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfAndGate.eval {n : ℕ} (C : ThrOfAndGate n) (z : BitString n) : Bool :=
  ltfEval C.weight C.threshold fun r => literalTermEval (C.posLits r) (C.negLits r) z

/-- Non-uniform `MAJ ∘ MAJ` language class: languages decided by `MajOfMajGate` families whose top
and maximum bottom `ℓ₁`-weights are polynomially bounded in the input length `n`. -/
@[expose]
def MajOfMajClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfMajGate n, C.topWeightL1 ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `MAJ ∘ THR` language class: languages decided by `MajOfThrGate` families whose top
signed `ℓ₁`-weight is polynomially bounded in `n`, with completely unrestricted bottom real weights
and unrestricted bottom gate count. -/
@[expose]
def MajOfThrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfThrGate n, C.topWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `THR_∞ ∘ AND` language class: languages decided by `ThrOfAndGate` families with
polynomially many unrestricted-degree literal conjunctions and arbitrary real weights. -/
@[expose]
def ThrOfAndClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfAndGate n, C.termCount ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Concrete input-reading language accepting bit strings whose first bit is `true`. -/
@[expose]
def firstBitLang : Set (List Bool) :=
  {w | w.headD false = true}

/-- `firstBitLang ∈ MAJ ∘ MAJ`: checked non-vacuity witness for `MajOfMajClass` (and hence
`MajOfThrClass`). -/
theorem firstBitLang_mem_majOfMajClass : firstBitLang ∈ MajOfMajClass := by
  refine ⟨fun _ => 1, by fun_prop, ?_⟩
  rintro (_ | k)
  · exact ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, by simp [MajOfMajGate.topWeightL1],
      by simp [MajOfMajGate.maxBottomWeightL1], fun x => by
        simp [firstBitLang, MajOfMajGate.eval, intLtfEval]⟩
  · refine ⟨⟨1, fun _ => 1, 1, fun _ i => if i = 0 then 1 else 0, fun _ => 1⟩,
      by simp [MajOfMajGate.topWeightL1],
      by simp [MajOfMajGate.maxBottomWeightL1, apply_ite Int.natAbs], fun x => ?_⟩
    simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
      MajOfMajGate.eval, intLtfEval, one_mul, Fin.sum_univ_one, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    cases x 0 <;> decide

-- Checked non-vacuity witness for `ThrOfAndClass`.
private example : firstBitLang ∈ ThrOfAndClass := by
  refine ⟨fun _ => 1, by fun_prop, ?_⟩
  rintro (_ | k)
  · exact ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, Nat.zero_le 1,
      fun x => by simp [firstBitLang, ThrOfAndGate.eval, ltfEval]⟩
  · refine ⟨⟨1, fun _ => 1, 1, fun _ => {0}, fun _ => ∅⟩, le_rfl, fun x => ?_⟩
    simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
      ThrOfAndGate.eval, ltfEval, literalTermEval, Fin.sum_univ_one, one_mul,
      mem_singleton, forall_eq, notMem_empty, false_implies, forall_const, and_true]
    cases x 0 <;> simp

/-- `MAJ ∘ MAJ ⊆ MAJ ∘ THR`. -/
theorem majOfMajClass_subset_majOfThrClass : MajOfMajClass ⊆ MajOfThrClass := by
  rintro L ⟨s, hs, hL⟩
  exact ⟨s, hs, fun n => let ⟨C, htop, _, heval⟩ := hL n
    ⟨C.toMajOfThrGate, htop, fun x => by
      simpa only [MajOfMajGate.eval_toMajOfThrGate] using heval x⟩⟩

/-! ### 2. Exact `IP₂` bias and shared fiber-Lindsey lemma -/

/-- Exact signed sum of the `m`-pair inner product modulo 2: `∑ x y, signVal (x ⬝ᵥ y) = 2 ^ m`. -/
private theorem sum_signVal_dotProduct (m : ℕ) :
    (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y)) = (2 : ℝ) ^ m := by
  simp only [signVal, BitString.sum_ite_dotProduct (R := ℝ), Fintype.card_fin, sum_ite_eq',
    mem_univ, ite_true]

private theorem abs_sum_signVal_dotProduct_le {m : ℕ} (A B : Finset (BitString m)) :
    |∑ x ∈ A, ∑ y ∈ B, signVal (x ⬝ᵥ y)| ≤ √((2 : ℝ) ^ m) * √((A.card : ℝ) * (B.card : ℝ)) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simpa only [Fintype.card_fin, mul_comm ((2 : ℝ) ^ m), mul_assoc] using
    BitString.sq_sum_signVal_dotProduct_le A B

private theorem sum_sqrt_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, √(a i * b i) ≤ √((∑ i ∈ s, a i) * ∑ i ∈ s, b i) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(a i)) (fun i => √(b i))
  rw [sum_congr rfl fun i hi => Real.sqrt_mul (ha i hi) _]
  rw [sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi),
    sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)] at hsq
  exact hsq

/-- Generic fiber-Lindsey bound: if `g x y = cond (τ x) y` with `τ x ∈ R`, then
`|∑ x y, signVal (x ⬝ᵥ y) * (g x y).toNat| ≤ 2 ^ m * √(#R * 2 ^ m)`. -/
private theorem abs_sum_signVal_dotProduct_mul_of_fiber {m : ℕ} {ι : Type*}
    (R : Finset ι) (τ : BitString m → ι) (hτ : ∀ x, τ x ∈ R)
    (cond : ι → BitString m → Bool) (g : BitString m → BitString m → Bool)
    (hg : ∀ x y, g x y = cond (τ x) y) :
    |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)| ≤
      (2 : ℝ) ^ m * √((R.card : ℝ) * (2 : ℝ) ^ m) := by
  classical
  let X (r : ι) : Finset (BitString m) := univ.filter fun x => τ x = r
  have hpart : (∑ r ∈ R, ((X r).card : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := R)
      fun x _ => hτ x).symm.trans (card_univ.trans BitString.card)
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := R) (g := τ) fun x _ => hτ x,
    sum_congr rfl fun r _ => sum_congr rfl fun x hx => (sum_congr rfl fun y _ => by
      rw [hg x y, (mem_filter.mp hx).2]
      cases cond r y <;> norm_num).trans
        (sum_filter (fun y => cond r y = true) (fun y => signVal (x ⬝ᵥ y))).symm]
  exact ((abs_sum_le_sum_abs _ _).trans <|
    sum_le_sum (g := fun r => (2 : ℝ) ^ m * √((X r).card : ℝ)) fun r _ =>
      (abs_sum_signVal_dotProduct_le (X r) (univ.filter fun y => cond r y = true)).trans <|
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (card_le_univ _).trans_eq BitString.card : (_ : ℝ) ≤ (2 : ℝ) ^ m)
          (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)).trans_eq <| by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm,
              Real.mul_self_sqrt (by positivity), mul_comm]).trans <|
    (Finset.mul_sum ..).symm.trans_le <| mul_le_mul_of_nonneg_left (by
      simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one, hpart] using
        sum_sqrt_mul_le R (fun _ => (1 : ℝ)) (fun r => ((X r).card : ℝ))
          (fun _ _ => zero_le_one) (fun _ _ => Nat.cast_nonneg _)) (by positivity)

private theorem abs_sum_signVal_dotProduct_mul_signVal_le {m : ℕ}
    (g : BitString m → BitString m → Bool) :
    |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * signVal (g x y)| ≤
      (2 : ℝ) ^ m +
        2 * |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)| := by
  rw [show (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * signVal (g x y)) =
      (2 : ℝ) ^ m -
        2 * ∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ) from by
    rw [← sum_signVal_dotProduct]
    simp_rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      cases g x y <;> simp only [signVal_true, signVal_false, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero] <;> ring]
  simpa only [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_sub ((2 : ℝ) ^ m) (2 * _)

/-! ### 3. Exact and high-agreement HMPST 1993 for `MAJ ∘ MAJ_W` -/

/-- **Integer-weight fiber Lindsey bound**: for `g(x, y) = intLtfEval w θ (Fin.append x y)` with
left `ℓ₁`-weight `W_X := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs`,
`|∑ x y, signVal (x ⬝ᵥ y) * (g(x, y)).toNat| ≤ 2 ^ m * √((2 W_X + 1) * 2 ^ m)`. -/
theorem abs_sum_signVal_dotProduct_mul_intLtfEval_le {m : ℕ}
    (w : Fin (m + m) → ℤ) (θ : ℤ) :
    let WX : ℕ := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * ((intLtfEval w θ (Fin.append x y)).toNat : ℝ)| ≤
      (2 : ℝ) ^ m * √(((2 * WX + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  intro WX
  let sX (x : BitString m) : ℤ := ∑ a : Fin m, w (Fin.castAdd m a) * ((x a).toNat : ℤ)
  let sY (y : BitString m) : ℤ := ∑ b : Fin m, w (Fin.natAdd m b) * ((y b).toNat : ℤ)
  simpa only [Int.card_Icc, show (WX : ℤ) + 1 - -(WX : ℤ) = (2 * WX + 1 : ℕ) by omega,
    Int.toNat_natCast] using
    abs_sum_signVal_dotProduct_mul_of_fiber (Finset.Icc (-(WX : ℤ)) (WX : ℤ)) sX (fun x => by
      have habs : (sX x).natAbs ≤ WX :=
        (Int.natAbs_sum_le _ _).trans <| sum_le_sum fun a _ => by cases x a <;> simp
      rw [Finset.mem_Icc]
      omega) (fun v y => decide (θ ≤ v + sY y)) (fun x y => intLtfEval w θ (Fin.append x y))
      fun x y => by
        simp only [intLtfEval, sX, sY, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Signed correlation bound for an integer-weight LTF on `IP₂(m + m)`. -/
theorem abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le {m : ℕ}
    (w : Fin (m + m) → ℤ) (θ : ℤ) :
    let WX : ℕ := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (intLtfEval w θ (Fin.append x y))| ≤
      (2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * WX + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  intro WX
  linarith [abs_sum_signVal_dotProduct_mul_signVal_le
      (fun x y : BitString m => intLtfEval w θ (Fin.append x y)),
    abs_sum_signVal_dotProduct_mul_intLtfEval_le w θ]

private theorem signed_top_discriminator_ip2 {m t : ℕ}
    (c : Fin t → ℤ) (θ : ℤ) (g : Fin t → BitString m → BitString m → Bool) (B : ℝ)
    (hg : ∀ j, |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (g j x y)| ≤ B) :
    (2 : ℝ) ^ (2 * m) -
        2 * (((∑ j, (c j).natAbs : ℕ) : ℝ) + 1) *
          (#(univ.filter fun p : BitString m × BitString m =>
            intLtfEval c θ (fun j => g j p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) -
        (((∑ j, (c j).natAbs : ℕ) : ℝ) + 1) * (2 : ℝ) ^ m ≤
      ((∑ j, (c j).natAbs : ℕ) : ℝ) * B := by
  have hdisc := sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree c θ
    (fun j (p : BitString m × BitString m) => g j p.1 p.2) (fun p => p.1 ⬝ᵥ p.2)
  rw [Fintype.card_prod, BitString.card, ← pow_add, ← two_mul, Nat.cast_pow, Nat.cast_ofNat,
    Fintype.sum_prod_type, sum_signVal_dotProduct,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hdisc
  exact hdisc.trans <| (sum_le_sum (g := fun j => ((c j).natAbs : ℝ) * B) fun j _ =>
    mul_le_mul_of_nonneg_left (by
      rw [Fintype.sum_prod_type]
      simpa only [mul_comm (signVal (g j _ _))] using hg j) (Nat.cast_nonneg _)).trans_eq <| by
        rw [← Finset.sum_mul, Nat.cast_sum]

/-- Shared scaled-discrepancy lower bound converting
`2^(2m) / c - 2^m ≤ W * (R * 2^m)` (with `R ≤ (3/4) * D * √(2^m)` for `2 ≤ √(2^m)`)
into `√(2^m) / (c * D) ≤ W`. -/
private theorem sqrt_two_pow_div_le_of_scaled {m W : ℕ} {c D R : ℝ}
    (hc : 1 ≤ c) (h2m : 2 * c ≤ (2 : ℝ) ^ m) (hD : 2 ≤ D)
    (hR : 2 ≤ √((2 : ℝ) ^ m) → R ≤ 3 / 4 * D * √((2 : ℝ) ^ m))
    (hineq : (2 : ℝ) ^ (2 * m) / c - (2 : ℝ) ^ m ≤ (W : ℝ) * (R * (2 : ℝ) ^ m)) :
    √((2 : ℝ) ^ m) / (c * D) ≤ (W : ℝ) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : (2 : ℝ) ^ m / c - 1 ≤ (W : ℝ) * R := le_of_mul_le_mul_right (by
    rw [sub_mul, div_mul_eq_mul_div, ← pow_add, ← two_mul, one_mul]
    linarith) h2m_pos
  by_cases h4c : 4 * c ≤ (2 : ℝ) ^ m
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m / c / 4 :=
      (le_div_iff₀ (by norm_num)).mpr ((le_div_iff₀ (by linarith)).mpr (by linarith))
    have hsq : 3 / 4 * (√((2 : ℝ) ^ m) / c) * √((2 : ℝ) ^ m) = 3 / 4 * ((2 : ℝ) ^ m / c) := by
      rw [mul_assoc, div_mul_eq_mul_div (√((2 : ℝ) ^ m)), Real.mul_self_sqrt h2m_pos.le]
    have hWR : (W : ℝ) * R ≤ 3 / 4 * ((W : ℝ) * D) * √((2 : ℝ) ^ m) := by
      simpa only [mul_assoc, mul_left_comm (W : ℝ)] using
        mul_le_mul_of_nonneg_left (hR (Real.le_sqrt_of_sq_le (by linarith)))
          (Nat.cast_nonneg (α := ℝ) W)
    have hcancel := le_of_mul_le_mul_right (by linarith :
      3 / 4 * (√((2 : ℝ) ^ m) / c) * √((2 : ℝ) ^ m) ≤ 3 / 4 * ((W : ℝ) * D) * √((2 : ℝ) ^ m))
      (Real.sqrt_pos.mpr h2m_pos)
    rw [← div_div, div_le_iff₀ (by linarith)]
    linarith
  · have hW1 : (1 : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.cast_zero, zero_mul] at hdiv
        linarith [(le_div_iff₀ (by linarith : 0 < c)).mpr h2m]
    refine ((div_le_one (by positivity)).mpr (le_of_sq_le_sq ?_ (by positivity))).trans hW1
    rw [Real.sq_sqrt h2m_pos.le, mul_comm c D, mul_pow, sq D, sq c]
    exact (not_le.mp h4c).le.trans <| (show 4 * c = (2 * 2) * (1 * c) by ring).trans_le (by gcongr)

private theorem two_mul_disagree_le_half {m W E : ℕ}
    (hE : E * (4 * (W + 1)) ≤ 2 ^ (2 * m)) :
    2 * ((W : ℝ) + 1) * (E : ℝ) ≤ (2 : ℝ) ^ (2 * m) / 2 :=
  (le_div_iff₀ two_pos).mpr <|
    (show 2 * ((W : ℝ) + 1) * (E : ℝ) * 2 = (E : ℝ) * (4 * ((W : ℝ) + 1)) by ring).trans_le
      (by exact_mod_cast hE)

/-- General HMPST correlation inequality for `MAJ ∘ MAJ_W` on `BitString (m + m)` for all `m : ℕ`
and arbitrary disagreement count. -/
theorem majOfMaj_dotProduct_disagree_ineq {m W : ℕ}
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ W) :
    (2 : ℝ) ^ (2 * m) -
        2 * ((C.topWeightL1 : ℝ) + 1) *
          (#(univ.filter fun p : BitString m × BitString m =>
            C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤
      (2 * (C.topWeightL1 : ℝ) + 1) * (2 : ℝ) ^ m +
        2 * (C.topWeightL1 : ℝ) * (2 : ℝ) ^ m * √(((2 * W + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) :=
  (sub_le_iff_le_add.mp <| signed_top_discriminator_ip2 C.topWeight C.topThreshold
    (fun j x y => intLtfEval (C.bottomWeight j) (C.bottomThreshold j) (Fin.append x y))
    ((2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * W + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)) fun j =>
      (abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le _ _).trans <| by
        gcongr
        exact hW j).trans_eq (by dsimp only [MajOfMajGate.topWeightL1]; ring)

private theorem majOfMaj_scaled {m W : ℕ} {c : ℝ} (hc : 1 ≤ c) (h2m : 2 * c ≤ (2 : ℝ) ^ m)
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ W)
    (hE : 2 * ((C.topWeightL1 : ℝ) + 1) * (#(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤
      (2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ (2 * m) / c) :
    √((2 : ℝ) ^ m) / (c * (4 * √((2 * W + 1 : ℕ) : ℝ))) ≤ (C.topWeightL1 : ℝ) := by
  have hineq := majOfMaj_dotProduct_disagree_ineq C hW
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hineq
  have h1 : (1 : ℝ) ≤ √((2 * W + 1 : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ 2 * W + 1))
  exact sqrt_two_pow_div_le_of_scaled (R := 2 + 2 * √((2 * W + 1 : ℕ) : ℝ) * √((2 : ℝ) ^ m))
    hc h2m (by linarith)
    (fun hs2 => by linarith [le_mul_of_one_le_left (Real.sqrt_nonneg ((2 : ℝ) ^ m)) h1])
    (by linarith)

/-- **Exact HMPST 1993 lower bound for `MAJ ∘ MAJ_W`** [HMPST1993]: for all `m ≥ 1` and `W : ℕ`,
any `MajOfMajGate (m + m)` with left bottom `ℓ₁`-weights `≤ W` computing `x ⬝ᵥ y` satisfies
`√(2 ^ m) / (4 √(2 W + 1)) ≤ C.topWeightL1`. -/
theorem majOfMaj_dotProduct_topWeightL1_ge {m W : ℕ} (hm : 1 ≤ m)
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ W)
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (4 * √((2 * W + 1 : ℕ) : ℝ)) ≤ (C.topWeightL1 : ℝ) := by
  simpa only [one_mul] using majOfMaj_scaled (c := 1) le_rfl
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) C hW (by simp [h])

/-- **High-agreement HMPST 1993 lower bound for `MAJ ∘ MAJ_W`** [HMPST1993]: for all `m ≥ 2` and
`W : ℕ`, any `MajOfMajGate (m + m)` with left bottom `ℓ₁`-weights `≤ W` disagreeing with `x ⬝ᵥ y`
on at most `2 ^ (2 * m) / (4 * (W_top + 1))` inputs satisfies
`√(2 ^ m) / (8 √(2 W + 1)) ≤ C.topWeightL1`. -/
theorem majOfMaj_dotProduct_approx_topWeightL1_ge {m W : ℕ} (hm : 2 ≤ m)
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ W)
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (8 * √((2 * W + 1 : ℕ) : ℝ)) ≤ (C.topWeightL1 : ℝ) :=
  (show (2 : ℝ) * (4 * √((2 * W + 1 : ℕ) : ℝ)) = 8 * √((2 * W + 1 : ℕ) : ℝ) by ring) ▸
    majOfMaj_scaled (c := 2) (by norm_num)
      (by simpa [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) C hW
      (by linarith [two_mul_disagree_le_half hE])

/-! ### 4. Dyadic-prefix Lindsey and exponential `MAJ ∘ THR` lower bounds -/

private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) :
    #(univ.filter p) = #(univ.filter q) :=
  Finset.card_bij (fun a _ => e a)
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (h a).mp (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b,
      mem_filter.mpr ⟨mem_univ _, (h _).mpr (by simpa using (mem_filter.mp hb).2)⟩,
      e.apply_symm_apply b⟩)

/-- Exactly half of `Fin (2 ^ k)` have `(a / 2 ^ j) % 2 = 0` for `j < k`. -/
private theorem card_fin_two_pow_div_mod_zero {k : ℕ} (j : Fin k) :
    #(univ.filter fun a : Fin (2 ^ k) => (a.val / 2 ^ j.val) % 2 = 0) = 2 ^ (k - 1) := by
  let p (a : Fin (2 ^ k)) : Prop := (a.val / 2 ^ j.val) % 2 = 0
  let flip (a : Fin (2 ^ k)) : Fin (2 ^ k) :=
    ⟨a.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow a.isLt (Nat.pow_lt_pow_right one_lt_two j.isLt)⟩
  have hflip (a : Fin (2 ^ k)) : flip (flip a) = a := Fin.ext (by simp [flip, Nat.xor_assoc])
  have hbit (a : Fin (2 ^ k)) : p a ↔ ¬ p (flip a) := by
    have h : (flip a).val.testBit j.val = !(a.val.testBit j.val) := by
      simp only [flip, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
    dsimp only [p]
    omega
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ k)))) p
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) :=
    (congrArg (2 ^ ·) (Nat.sub_add_cancel (Nat.zero_lt_of_lt j.isLt)).symm).trans (pow_succ' 2 _)
  rw [card_univ, Fintype.card_fin, ← card_filter_equiv ⟨flip, flip, hflip, hflip⟩
    (q := fun a => ¬ p a) hbit] at htot
  change #(univ.filter p) = _
  omega

/-- Dyadic-prefix bilinear decomposition bound: given `M : Matrix X Y ℝ` with rectangle discrepancy
parameter `lam` (`|∑_{x∈A, y∈B} M x y| ≤ lam * √(#A * #B)`), any comparison predicate
`decide (0 ≤ u x + v y)` decomposes via `Communication.indicator_lt_decomp` into
`k = Nat.clog 2 |X|` dyadic bit levels plus the full-column slice
`B_full = {y | ∀ x, 0 ≤ u x + v y}`. -/
private theorem abs_sum_mul_halfspace_core {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ A : Finset X, ∀ B : Finset Y,
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ lam * √((A.card : ℝ) * (B.card : ℝ)))
    (u : X → ℝ) (v : Y → ℝ) {Acap : ℝ}
    (hAcap : ∀ (rk : X ≃ Fin (Fintype.card X)) (j : Fin (Nat.clog 2 (Fintype.card X))),
      (#(univ.filter fun x : X => ((rk x).val / 2 ^ j.val) % 2 = 0) : ℝ) ≤ Acap)
    (hAcap_nn : 0 ≤ Acap) :
    |∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      (Nat.clog 2 (Fintype.card X) : ℝ) * lam * √(Acap * (Fintype.card Y : ℝ)) +
        |∑ x : X, ∑ y ∈ univ.filter (fun y : Y => ∀ x : X, 0 ≤ u x + v y), M x y| := by
  classical
  set N : ℕ := Fintype.card X
  let e0 : X ≃ Fin N := Fintype.equivFin X
  let rk : X ≃ Fin N := e0.trans (Tuple.sort fun i => -u (e0.symm i)).symm
  set k : ℕ := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog one_lt_two N
  let T (y : Y) : Finset (Fin N) := univ.filter fun i => ¬ 0 ≤ u (rk.symm i) + v y
  let cut (y : Y) : ℕ := if h : (T y).Nonempty then ((T y).min' h).val else N
  have hcut_iff (x : X) (y : Y) : 0 ≤ u x + v y ↔ (rk x).val < cut y := by
    dsimp only [cut]
    split_ifs with hne
    · refine ⟨fun hge => lt_of_not_ge fun hle => (mem_filter.mp (min'_mem _ hne)).2 <| by
        linarith [show u x ≤ u (rk.symm ((T y).min' hne)) by
          simpa [rk] using Tuple.monotone_sort (fun i => -u (e0.symm i)) (Fin.le_def.mpr hle)],
        fun hlt => by_contra fun hnot => not_le_of_gt hlt
          (min'_le _ (rk x) (mem_filter.mpr ⟨mem_univ _, by rwa [Equiv.symm_apply_apply]⟩))⟩
    · exact ⟨fun _ => (rk x).isLt, fun _ => by_contra fun hnot =>
        hne ⟨rk x, mem_filter.mpr ⟨mem_univ _, by rwa [Equiv.symm_apply_apply]⟩⟩⟩
  let Bfull : Finset Y := univ.filter fun y : Y => ∀ x : X, 0 ≤ u x + v y
  let A (j : Fin k) (q : Fin (2 ^ k)) : Finset X :=
    univ.filter fun x : X => (rk x).val / 2 ^ (j.val + 1) = q.val ∧ ((rk x).val / 2 ^ j.val) % 2 = 0
  let B (j : Fin k) (q : Fin (2 ^ k)) : Finset Y :=
    univ.filter fun y : Y =>
      y ∉ Bfull ∧ cut y / 2 ^ (j.val + 1) = q.val ∧ (cut y / 2 ^ j.val) % 2 = 1
  have hpt (x : X) (y : Y) :
      M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) =
        (∑ j : Fin k, ∑ q : Fin (2 ^ k), if x ∈ A j q ∧ y ∈ B j q then M x y else 0) +
          if y ∈ Bfull then M x y else 0 := by
    by_cases hf : y ∈ Bfull
    · simp [(mem_filter.mp hf).2 x, hf,
        show ∀ j q, y ∉ B j q from fun _ _ hy => (mem_filter.mp hy).2.1 hf]
    · have hne : (T y).Nonempty :=
        let ⟨x₀, hx₀⟩ := not_forall.mp (show ¬ ∀ x, 0 ≤ u x + v y from by simpa [Bfull] using hf)
        ⟨rk x₀, mem_filter.mpr ⟨mem_univ _, by simpa using hx₀⟩⟩
      rw [show ((decide (0 ≤ u x + v y)).toNat : ℝ) = if (rk x).val < cut y then 1 else 0 from by
          by_cases h : (rk x).val < cut y <;> simp [h, hcut_iff x y],
        Communication.indicator_lt_decomp ((dite_eq_left hne : cut y = _).trans_lt
          (((T y).min' hne).isLt.trans_le hN_le)), mul_sum, ite_eq_right hf, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨(rk x).val / 2 ^ (j.val + 1),
          (Nat.div_le_self _ _).trans_lt ((rk x).isLt.trans_le hN_le)⟩
        (fun _ _ hq => ite_eq_right fun h => hq (Fin.ext (mem_filter.mp h.1).2.1.symm))
        (fun h => absurd (mem_univ _) h)]
      simp only [A, B, mem_filter, mem_univ, true_and, hf, not_false_eq_true, mul_ite, mul_one,
        mul_zero]
      exact if_congr ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩ rfl rfl
  simp_rw [hpt, sum_add_distrib, sum_ite_mem, univ_inter]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  simp_rw [Finset.sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Fin k)))]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Fin (2 ^ k)))),
    Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset (Fin (2 ^ k)))),
    ite_and, Finset.sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  refine ((abs_sum_le_sum_abs _ _).trans <|
    sum_le_sum (g := fun _ => lam * √(Acap * (Fintype.card Y : ℝ))) fun j _ => ?_).trans_eq <| by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hsumA : (∑ q : Fin (2 ^ k), ((A j q).card : ℝ)) ≤ Acap :=
    (Nat.cast_sum (R := ℝ) ..).symm ▸ (Nat.cast_le.mpr <|
      (card_biUnion fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ =>
        hne (Fin.ext (h₁.1.symm.trans h₂.1))).symm.trans_le <|
      card_le_card fun _ hx => let ⟨_, _, hxq⟩ := mem_biUnion.mp hx
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxq).2.2⟩).trans (hAcap rk j)
  have hsumB : (∑ q : Fin (2 ^ k), ((B j q).card : ℝ)) ≤ (Fintype.card Y : ℝ) :=
    (Nat.cast_sum (R := ℝ) ..).symm ▸ Nat.cast_le.mpr
      ((card_biUnion fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ =>
        hne (Fin.ext (h₁.2.1.symm.trans h₂.2.1))).symm.trans_le (card_le_univ _))
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => hM (A j q) (B j q))).trans <|
    (Finset.mul_sum ..).symm.trans_le <| mul_le_mul_of_nonneg_left
      ((sum_sqrt_mul_le _ _ _ (fun _ _ => Nat.cast_nonneg _)
        (fun _ _ => Nat.cast_nonneg _)).trans (Real.sqrt_le_sqrt
          (mul_le_mul hsumA hsumB (sum_nonneg fun _ _ => Nat.cast_nonneg _) hAcap_nn))) hlam

/-- **Generic dyadic-prefix Lindsey lemma for halfspaces**: for any finite `X, Y`, matrix
`M : Matrix X Y ℝ` obeying `|∑_{x∈A, y∈B} M x y| ≤ lam * √(#A * #B)`, and arbitrary real functions
`u : X → ℝ`, `v : Y → ℝ`,
`|∑ x y, M x y * 1[0 ≤ u x + v y]| ≤ (Nat.clog 2 |X| + 1) * lam * √(|X| * |Y|)`. -/
theorem abs_sum_mul_halfspace_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {lam : ℝ}
    (hM : ∀ A : Finset X, ∀ B : Finset Y,
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ lam * √((A.card : ℝ) * (B.card : ℝ)))
    (u : X → ℝ) (v : Y → ℝ) :
    |∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      ((Nat.clog 2 (Fintype.card X) : ℝ) + 1) * lam *
        √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · simp
  have hlam : 0 ≤ lam := by simpa using (abs_nonneg _).trans (hM {x₀} {y₀})
  have hcore := abs_sum_mul_halfspace_core M hlam hM u v (Acap := (Fintype.card X : ℝ))
    (fun _ _ => Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)) (Nat.cast_nonneg _)
  have hfull : _ ≤ lam * √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    (hM univ (univ.filter fun y : Y => ∀ x : X, 0 ≤ u x + v y)).trans <| by
      rw [card_univ]
      gcongr
      exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)
  linarith

/-- **Dyadic-prefix Lindsey bound for a two-party comparison gate on `IP₂(m)`**:
for every `m : ℕ` and arbitrary `u, v : BitString m → ℝ`,
`|∑ x y, signVal (x ⬝ᵥ y) * 1[0 ≤ u x + v y]| ≤ (m / √2) * 2 ^ m * √(2 ^ m) + 2 ^ m`. -/
theorem abs_sum_signVal_dotProduct_mul_gt_le {m : ℕ} (u v : BitString m → ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Fintype.sum_unique, dotProduct, univ_eq_empty, sum_empty, Nat.cast_zero, zero_mul,
      zero_div, pow_zero, zero_add]
    rw [show (0 : Bool) = false from rfl, signVal_false, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Bool.toNat_le _
  have hclog : Nat.clog 2 (Fintype.card (BitString m)) = m :=
    BitString.card (n := m) ▸ Nat.clog_pow 2 m one_lt_two
  have hcore := abs_sum_mul_halfspace_core (fun x y : BitString m => signVal (x ⬝ᵥ y))
    (Real.sqrt_nonneg _) abs_sum_signVal_dotProduct_le u v (Acap := ((2 ^ (m - 1) : ℕ) : ℝ))
    (fun rk j => by
      rw [← card_fin_two_pow_div_mod_zero ⟨j.val, j.isLt.trans_eq hclog⟩]
      exact le_of_eq <| congrArg Nat.cast <|
        card_filter_equiv (rk.trans (finCongr BitString.card)) fun _ => Iff.rfl)
    (Nat.cast_nonneg _)
  have hfull :
      |∑ x : BitString m, ∑ y ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y),
          signVal (x ⬝ᵥ y)| ≤ (2 : ℝ) ^ m := by
    rw [Finset.sum_comm, sum_congr rfl fun y _ => by
      simpa only [dotProduct_comm, signVal, Fintype.card_fin] using
        BitString.sum_ite_dotProduct (R := ℝ) y, Finset.sum_ite_eq']
    split_ifs <;> simp [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hsqrt_eq : √((2 : ℝ) ^ m) * √(((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)) =
      (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 := by
    rw [show ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 / 2 by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
          mul_right_comm, ← pow_succ, Nat.sub_add_cancel hm, sq],
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_div_assoc,
      mul_comm (√((2 : ℝ) ^ m))]
  rw [hclog, BitString.card, mul_assoc, hsqrt_eq, ← mul_div_assoc, ← mul_assoc] at hcore
  linarith

/-- Signed `±1` correlation bound for any two-party comparison gate on `IP₂(m)` (all `m : ℕ`). -/
theorem abs_sum_signVal_dotProduct_mul_signVal_gt_le {m : ℕ} (u v : BitString m → ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (decide (0 ≤ u x + v y))| ≤
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m := by
  have h2 : 2 * ((m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2) =
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) := by
    rw [← mul_div_assoc, mul_div_right_comm,
      (div_eq_iff (by positivity)).mpr (Real.mul_self_sqrt (by norm_num)).symm, ← mul_assoc,
      ← mul_assoc]
  linarith [abs_sum_signVal_dotProduct_mul_signVal_le fun x y => decide (0 ≤ u x + v y),
    abs_sum_signVal_dotProduct_mul_gt_le u v]

private theorem ltfEval_append_eq_decide {m : ℕ} (w : Fin (m + m) → ℝ) (θ : ℝ)
    (x y : BitString m) :
    ltfEval w θ (Fin.append x y) =
      decide (0 ≤ (∑ a : Fin m, w (Fin.castAdd m a) * ((x a).toNat : ℝ)) +
        ((∑ b : Fin m, w (Fin.natAdd m b) * ((y b).toNat : ℝ)) - θ)) := by
  simp only [ltfEval, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← add_sub_assoc,
    sub_nonneg]

/-- **Single arbitrary real-weight LTF correlation bound on `IP₂(m + m)`** via the dyadic-prefix
Lindsey lemma (`abs_sum_signVal_dotProduct_mul_signVal_gt_le`), holding for all `m : ℕ`. -/
theorem abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le {m : ℕ}
    (w_real : Fin (m + m) → ℝ) (θ_real : ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (ltfEval w_real θ_real (Fin.append x y))| ≤
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m := by
  simp_rw [ltfEval_append_eq_decide]
  exact abs_sum_signVal_dotProduct_mul_signVal_gt_le _ _

private theorem intLtf_gt_scaled {m t : ℕ} {k : ℝ} (hk : 1 ≤ k) (h2m : 2 * k ≤ (2 : ℝ) ^ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (hE : 2 * (((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) + 1) *
        (#(univ.filter fun p : BitString m × BitString m =>
          intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤
      (2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ (2 * m) / k) :
    √((2 : ℝ) ^ m) / (k * (2 * ((m : ℝ) + 2))) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) :=
  have hdisc := signed_top_discriminator_ip2 c θ (fun j x y => decide (0 ≤ u j x + v j y))
    (√2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m)
    (fun j => abs_sum_signVal_dotProduct_mul_signVal_gt_le (u j) (v j))
  sqrt_two_pow_div_le_of_scaled (R := √2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4) hk h2m
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun hs2 => by
      have hsqrt2 : √2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt2 (Nat.cast_nonneg m)) (Real.sqrt_nonneg ((2 : ℝ) ^ m))
      linarith) (by linarith)

/-- **High-agreement `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 2`): any signed integer-weight
top threshold gate over two-party comparison gates `decide (0 ≤ u_j x + v_j y)` disagreeing with
`x ⬝ᵥ y` on at most a `1 / (4 * (W_top + 1))` fraction of inputs satisfies
`√(2 ^ m) / (4 * (m + 2)) ≤ W_top`. Sharp at `m = 2`: for `m = 1`, the constant-`false` gate
(`W_top = 0`) disagrees on `1` of `4` inputs (`1 * 4 ≤ 4`). -/
theorem sqrt_two_pow_le_intLtf_gt_dotProduct_approx {m t : ℕ} (hm : 2 ≤ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) *
          (4 * ((∑ j : Fin t, (c j).natAbs) + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (4 * ((m : ℝ) + 2)) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) :=
  (show (2 : ℝ) * (2 * ((m : ℝ) + 2)) = 4 * ((m : ℝ) + 2) by ring) ▸
    intLtf_gt_scaled (k := 2) (by norm_num)
      (by simpa [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) c θ u v
      (by linarith [two_mul_disagree_le_half hE])

/-- **Exact `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 1`): any signed integer-weight top
threshold gate over two-party comparison gates computing `x ⬝ᵥ y` satisfies
`√(2 ^ m) / (2 * (m + 2)) ≤ W_top`. Sharp at `m = 1`: `IP₂(0)` is constant `false` (`W_top = 0`). -/
theorem sqrt_two_pow_le_intLtf_gt_dotProduct {m t : ℕ} (hm : 1 ≤ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (h : ∀ x y : BitString m,
      intLtfEval c θ (fun j => decide (0 ≤ u j x + v j y)) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) := by
  simpa only [one_mul] using intLtf_gt_scaled (k := 1) le_rfl
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) c θ u v (by simp [h])

/-- **High-agreement `MAJ ∘ THR` lower bound on `IP₂(m + m)`** (sharp `m ≥ 2`):
for every `m ≥ 2` and every `MajOfThrGate (m + m)` with unrestricted bottom real weights and
gate count disagreeing with `x ⬝ᵥ y` on at most `2 ^ (2 * m) / (4 * (W_top + 1))` inputs,
`√(2 ^ m) / (4 * (m + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_le_majOfThr_dotProduct_approx {m : ℕ} (hm : 2 ≤ m)
    (C : MajOfThrGate (m + m))
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (4 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct_approx hm C.topWeight C.topThreshold
    (fun j x => ∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ))
    (fun j y => (∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
      C.bottomThreshold j)
    (by simpa only [MajOfThrGate.topWeightL1, MajOfThrGate.eval, ltfEval_append_eq_decide] using hE)

/-- **Exact `MAJ ∘ THR` lower bound on `IP₂(m + m)`** (sharp `m ≥ 1`):
for every `m ≥ 1` and every `MajOfThrGate (m + m)` computing `x ⬝ᵥ y`,
`√(2 ^ m) / (2 * (m + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_le_majOfThr_dotProduct {m : ℕ} (hm : 1 ≤ m)
    (C : MajOfThrGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct hm C.topWeight C.topThreshold
    (fun j x => ∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ))
    (fun j y => (∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
      C.bottomThreshold j)
    fun x y => by simpa only [MajOfThrGate.eval, ltfEval_append_eq_decide] using h x y

/-! ### 5. Unconditional `2 ^ (m / 2)` lower bound for `THR_∞ ∘ AND` -/

private theorem literalTermEval_append {m₁ m₂ : ℕ} (P N : Finset (Fin (m₁ + m₂)))
    (x : BitString m₁) (y : BitString m₂) :
    literalTermEval P N (Fin.append x y) =
      (literalTermEval (univ.filter fun a : Fin m₁ => Fin.castAdd m₂ a ∈ P)
          (univ.filter fun a : Fin m₁ => Fin.castAdd m₂ a ∈ N) x &&
       literalTermEval (univ.filter fun b : Fin m₂ => Fin.natAdd m₁ b ∈ P)
          (univ.filter fun b : Fin m₂ => Fin.natAdd m₁ b ∈ N) y) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [literalTermEval, decide_eq_true_eq, mem_filter, mem_univ, true_and,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  exact and_and_and_comm

/-- **Sign-rank upper bound for `THR_∞ ∘ AND`**: for any bipartite split `m₁ + m₂`, every `t`-term
`ThrOfAndGate (m₁ + m₂)` has sign-rank at most `t + 1`. -/
theorem signRank_thrOfAnd_le {m₁ m₂ : ℕ} (C : ThrOfAndGate (m₁ + m₂)) :
    Communication.signRank (fun (x : BitString m₁) (y : BitString m₂) =>
        C.eval (Fin.append x y)) ≤
      C.termCount + 1 := by
  refine (Communication.signRank_le_of_realThreshold C.weight C.threshold
    fun r x y => literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)).trans ?_
  rw [Nat.add_comm]
  refine Nat.add_le_add_right ((sum_le_sum (g := fun _ => 1) fun r _ => ?_).trans_eq (by simp)) 1
  let fL x := literalTermEval (univ.filter fun a : Fin m₁ => Fin.castAdd m₂ a ∈ C.posLits r)
    (univ.filter fun a : Fin m₁ => Fin.castAdd m₂ a ∈ C.negLits r) x
  let fR y := literalTermEval (univ.filter fun b : Fin m₂ => Fin.natAdd m₁ b ∈ C.posLits r)
    (univ.filter fun b : Fin m₂ => Fin.natAdd m₁ b ∈ C.negLits r) y
  refine (show Communication.communicationMatrix ℝ (fun (x : BitString m₁) (y : BitString m₂) =>
      literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)) =
      Matrix.vecMulVec (fun x => if fL x then (1 : ℝ) else 0)
        (fun y => if fR y then (1 : ℝ) else 0) from ?_) ▸ Matrix.rank_vecMulVec_le _ _
  ext x y
  simp only [Communication.communicationMatrix_apply, Matrix.vecMulVec_apply,
    literalTermEval_append]
  change (if (fL x && fR y) = true then (1 : ℝ) else 0) = _
  cases fL x <;> cases fR y <;> norm_num

/-- **Forster sign-rank lower bound for `THR_∞ ∘ AND` on `IP₂(m + m)`** [Forster2002]:
for every `m : ℕ`, any `ThrOfAndGate (m + m)` computing `x ⬝ᵥ y` obeys
`2 ^ m ≤ (C.termCount + 1) ^ 2`. -/
theorem two_pow_le_thrOfAnd_dotProduct_succ_sq {m : ℕ} (C : ThrOfAndGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (C.termCount + 1) ^ 2 := by
  have hsr : Communication.signRank (fun x y : BitString m => x ⬝ᵥ y) ≤ C.termCount + 1 := by
    simpa only [h] using signRank_thrOfAnd_le C
  exact (Fintype.card_fin m ▸ Communication.two_pow_card_le_signRank_dotProduct_sq).trans
    (Nat.pow_le_pow_left hsr 2)

/-! ### 6. `Cslib.Language.innerProduct ∈ P` and unconditional separations -/

private theorem countP_range_testBit_zero :
    ∀ n : ℕ, (List.range n).countP (fun i => i.testBit 0) = n / 2
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.countP_append, countP_range_testBit_zero n, List.countP_singleton,
        Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem dotProduct_eq_countP_testBit_zero (f g : ℕ → Bool) :
    ∀ k : ℕ, (fun i : Fin k => f i.val) ⬝ᵥ (fun i : Fin k => g i.val) =
      ((List.range k).countP fun i => f i && g i).testBit 0
  | 0 => by simp [dotProduct, show (0 : Bool) = false from rfl]
  | k + 1 => by
      rw [dotProduct, Fin.sum_univ_castSucc, List.range_succ, List.countP_append,
        List.countP_singleton]
      simp only [Fin.val_castSucc]
      rw [← dotProduct, dotProduct_eq_countP_testBit_zero f g k]
      simp only [Fin.val_last, Bool.add_eq_xor, Bool.mul_eq_and, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one ((List.range k).countP fun i => f i && g i) with hc | hc <;>
        cases f k <;> cases g k <;> simp [hc, Nat.add_mod]

/-- **`Cslib.Language.innerProduct ∈ P encBits`**: the canonical unmarked binary inner-product
language is decidable in polynomial time on a multi-tape Turing machine. -/
theorem innerProduct_mem_P :
    (Cslib.Language.innerProduct : Set (List Bool)) ∈ Complexity.P encBits := by
  let f (w : List Bool) : Bool :=
    !(w.length.testBit 0) &&
      ((List.range (w.length / 2)).countP fun i =>
        w.getD i false && w.getD (w.length / 2 + i) false).testBit 0
  have hdiv2 : ComputableInPolyTime (fun w : List Bool => w.length / 2) encBits encUnary := by
    simpa only [countP_range_testBit_zero] using
      (by polytime : ComputableInPolyTime
        (fun w : List Bool => (List.range w.length).countP fun i => i.testBit 0) encBits encUnary)
  refine ⟨f, by dsimp only [f]; polytime, fun w => ?_⟩
  by_cases hpar : w.length % 2 = 0
  · let m := w.length / 2
    let a : BitString m := fun i => w.getD i.val false
    let b : BitString m := fun i => w.getD (m + i.val) false
    have hw : w = List.ofFn a ++ List.ofFn b := List.ext_getElem
      (by simp only [List.length_append, List.length_ofFn, m]; omega) fun i h₁ _ => by
        by_cases hi : i < m
        · simp [List.getElem_append_left, hi, a, List.getD, List.getElem?_eq_getElem h₁]
        · simp [List.getElem_append_right (by simp only [List.length_ofFn]; omega :
            (List.ofFn a).length ≤ i), b, List.getD, show m + (i - m) = i by omega,
            List.getElem?_eq_getElem h₁]
    rw [show f w = a ⬝ᵥ b from by
      simp only [f, show (!w.length.testBit 0) = true by simp [hpar], Bool.true_and, m, a, b,
        dotProduct_eq_countP_testBit_zero (w.getD · false) (fun i => w.getD (m + i) false) m]]
    exact hw.symm ▸ Cslib.Language.ofFn_append_mem_innerProduct_iff a b
  · exact ⟨fun h => absurd h.1 hpar, by simp [f, hpar]⟩

private theorem eq_dotProduct_of_mem_innerProduct_iff {m : ℕ} {g : BitString (m + m) → Bool}
    (h : ∀ z : BitString (m + m), List.ofFn z ∈ Cslib.Language.innerProduct ↔ g z = true)
    (x y : BitString m) : g (Fin.append x y) = x ⬝ᵥ y :=
  Bool.eq_iff_iff.mpr ((h (Fin.append x y)).symm.trans
    (List.ofFn_fin_append x y ▸ Cslib.Language.ofFn_append_mem_innerProduct_iff x y))

/-- **`Cslib.Language.innerProduct ∉ MAJ ∘ THR`**: no polynomially bounded top `ℓ₁`-weight
`MAJ ∘ THR` family (even with unrestricted bottom real weights and gate count) decides
`Cslib.Language.innerProduct`. -/
theorem innerProduct_notMem_majOfThrClass : Cslib.Language.innerProduct ∉ MajOfThrClass := by
  rintro ⟨s, hs, hC⟩
  have hdiv : PolynomiallyBounded (fun n => n / 2) :=
    PolynomiallyBounded.id.mono (Eventually.of_forall fun n => Nat.div_le_self n 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((by fun_prop : PolynomiallyBounded fun n =>
      (2 * (n / 2 + 2) * s n) ^ 2).eventually_lt_two_pow_div (m := 2) (by decide))
  let m := max N 1
  obtain ⟨C, hW, heval⟩ := hC (m + m)
  have hmul : √((2 : ℝ) ^ m) ≤ ((2 * (m + 2) * s (m + m) : ℕ) : ℝ) := by
    have hlb := (div_le_iff₀ (by positivity)).mp <| sqrt_two_pow_le_majOfThr_dotProduct
      (by omega : 1 ≤ m) C (eq_dotProduct_of_mem_innerProduct_iff heval)
    push_cast
    exact hlb.trans ((mul_comm (C.topWeightL1 : ℝ) _).trans_le <|
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hW) (by positivity))
  have hnat : 2 ^ m ≤ (2 * (m + 2) * s (m + m)) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)) ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hmul 2
  exact absurd hnat (not_le.mpr
    (by simpa [show (m + m) / 2 = m by omega] using hN (m + m) (by omega)))

/-- **`Cslib.Language.innerProduct ∉ THR_∞ ∘ AND`**: no polynomially sparse unrestricted-degree
real literal PTF family decides `Cslib.Language.innerProduct`. -/
theorem innerProduct_notMem_thrOfAndClass : Cslib.Language.innerProduct ∉ ThrOfAndClass := by
  rintro ⟨s, hs, hC⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((by fun_prop : PolynomiallyBounded fun n => (s n + 1) ^ 2).eventually_lt_two_pow_div
      (m := 2) (by decide))
  obtain ⟨C, ht, heval⟩ := hC (N + N)
  have hlb := two_pow_le_thrOfAnd_dotProduct_succ_sq C
    (eq_dotProduct_of_mem_innerProduct_iff heval)
  have hub := hN (N + N) (by omega)
  rw [show (N + N) / 2 = N by omega] at hub
  exact absurd (hlb.trans (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) 2)) (not_le.mpr hub)

/-- **`P ⊄ MAJ ∘ THR`**. -/
theorem P_not_subset_majOfThrClass : ¬ Complexity.P encBits ⊆ MajOfThrClass :=
  fun h => innerProduct_notMem_majOfThrClass (h innerProduct_mem_P)

/-- **`P ⊄ THR_∞ ∘ AND`**. -/
theorem P_not_subset_thrOfAndClass : ¬ Complexity.P encBits ⊆ ThrOfAndClass :=
  fun h => innerProduct_notMem_thrOfAndClass (h innerProduct_mem_P)

end Cslib.Circuits.Boolean.WeightedThreshold
