/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Gadgets
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast

/-!
# Sign-rank exponential lower bounds for `THR_∞ ∘ THR_{poly}` and `THR_∞ ∘ SYM`

This module gives a self-contained formalization of the sign-rank lower-bound pipeline for
depth-two Boolean circuits whose top gate is an unrestricted real-weight linear threshold gate
(`THR_∞`), combining elementary `0/1` communication-matrix rank bounds proved here with
`Communication.signRank_le_of_realThreshold` and Forster's Hadamard sign-rank lower bound imported
from `CslibFrontier.Computability.Communication.Forster`
(`Communication.two_pow_card_le_signRank_dotProduct_sq`, following [Forster2002] via
[SherstovWu2019, Section A.2]). The sign-rank-sum approach to depth-two threshold circuits is due
to Forster and Forster–Krause–Lokam–Mubarakzjanov–Schmitt–Simon (FST TCS 2001); the primary
circuit-complexity texts were not consulted for theorem-level locators, so the circuit statements
below are presented as self-contained formalizations in this library's exact models:

* **Conventions:** Linear threshold gates (`ltfEval` and `intLtfEval`) read `{0, 1}` Boolean
  inputs and accept ties (`θ ≤ ∑ j, w j * (g j).toNat`). Communication matrices
  `Communication.communicationMatrix ℝ g` have `{0, 1}` entries, whereas sign matrices
  `Communication.signMatrix ℝ f` have `{-1, +1}` entries (`-1` on `true`, `+1` on `false`, so
  `SignRepresents A f` requires `A x y < 0` on `true` and `0 < A x y` on `false`). Bottom
  symmetric gates (`SymLitGate`) act on arbitrary signed literal multisets (`fanIn`, `wire`,
  `negated`, `symFn`), covering both bounded wire multiplicities (`maxBottomFanIn`) and simple
  signed-literal gates (`Function.Injective fun i => (g.wire i, g.negated i)`).

1. **Communication-matrix rank bounds for symmetric bottom gates:**
   Every symmetric Boolean gate on `k = k_L + k_R` signed input literals (`SymLitGate`) has
   communication-matrix rank at most `min k_L k_R + 1` (`rank_communicationMatrix_symLitGate_le`),
   and at most `min m₁ m₂ + 1` whenever no signed literal `(wire, polarity)` is repeated
   (`rank_communicationMatrix_symLitGate_le_of_injective`).
2. **Exponential lower bounds on `IP₂`:**
   Combining `Communication.signRank_le_of_realThreshold` with `Forster.lean`'s inner-product
   sign-rank bound (`Communication.two_pow_card_le_signRank_dotProduct_sq`), for inner product
   modulo 2 on `m + m` bits:
   - Every `ThrOfSymGate (m + m)` computing `x ⬝ᵥ y` obeys
     `2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2`
     (`two_pow_le_thrOfSym_dotProduct_sq`), and when bottom gates have no repeated signed literals,
     `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (m + 1)`
     (`two_pow_half_le_thrOfSym_dotProduct_of_injective_lit`).
   - Every `ThrOfPolyThrGate (m + m)` computing `x ⬝ᵥ y` obeys
     `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`
     (`two_pow_half_le_thrOfPolyThr_dotProduct`), completing the depth-two threshold classification
     beside `MajorityInnerProduct.lean` (`MAJ ∘ THR`, `MAJ ∘ MAJ`, `THR_∞ ∘ AND`) and isolating
     dual-layer exponential weights (`THR_∞ ∘ THR_∞`) as the sole remaining open depth-two regime.
3. **Unconditional complexity-class separations:**
   Canonical `Cslib.Language.innerProduct` is computed by a depth-2 `MOD_2 ∘ AND_2` circuit of size
   `n / 2 + 1` on even lengths and constant `false` on odd lengths, placing it in `AC0Mod 2`
   (`innerProduct_mem_AC0Mod_two`, hence in `TC0` by `AC0Mod_subset_TC0 2`), alongside
   `innerProduct_mem_P`. Since `Cslib.Language.innerProduct ∉ ThrOfSymClass`
   (`innerProduct_notMem_thrOfSymClass`) and
   `MajOfMajClass, ThrOfAndClass ⊆ ThrOfPolyThrClass ⊆ ThrOfSymClass`, we obtain unconditional
   separations `P ⊄ THR_∞ ∘ SYM`, `AC⁰[2] ⊄ THR_∞ ∘ SYM`, and `TC⁰ ⊄ THR_∞ ∘ SYM` (and by
   `thrOfPolyThrClass_subset_thrOfSymClass`, the same against `THR_∞ ∘ THR_{poly}`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SymLitGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.SymLitGate.eval`: symmetric Boolean gate on signed
  input literals.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate.eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate.maxBottomWeightL1`: depth-two
  unrestricted-real-weight threshold top over integer-weight LTF bottom gates (`THR_∞ ∘ THR_W`).
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate.eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate.maxBottomFanIn`: depth-two
  unrestricted-real-weight threshold top over symmetric literal bottom gates (`THR_∞ ∘ SYM`).
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymClass`: non-uniform polynomial-size language
  classes for `THR_∞ ∘ THR_{poly}` and `THR_∞ ∘ SYM`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_symLitGate_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_symLitGate_le_of_injective`,
  `Cslib.Circuits.Boolean.WeightedThreshold.signRank_le_one_add_mul_thrOfSym`,
  `Cslib.Circuits.Boolean.WeightedThreshold.signRank_le_one_add_mul_thrOfPolyThr`:
  communication-matrix rank and sign-rank bounds for symmetric literal gates, `THR_∞ ∘ SYM`, and
  `THR_∞ ∘ THR_W`.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_thrOfSym_dotProduct_sq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_half_le_thrOfSym_dotProduct_of_injective_lit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_half_le_thrOfPolyThr_dotProduct`:
  sign-rank exponential lower bounds on `IP₂`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thrOfPolyThrGate_of_depthTwo`: bridge from
  native `WeightedThreshold.depthTwo` with integer-weight bottom gates to `ThrOfPolyThrGate`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMajClass_subset_thrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thrOfAndClass_subset_thrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thrOfPolyThrClass_subset_thrOfSymClass`:
  class inclusions among depth-two threshold classes.
* `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_mem_AC0Mod_two`,
  `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_notMem_thrOfSymClass`: membership of
  `Cslib.Language.innerProduct` in `AC⁰[2]` and non-membership in `THR_∞ ∘ SYM`.
* `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_thrOfSymClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.AC0Mod_two_not_subset_thrOfSymClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.TC0_not_subset_thrOfSymClass`: unconditional
  complexity-class separations.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002] (imported Hadamard sign-rank bound via `Forster.lean`)
* [A. A. Sherstov and P. Wu, *Near-optimal lower bounds on the threshold degree and sign-rank of
  AC⁰*][SherstovWu2019] (Section A.2, source of `Forster.lean`'s Hadamard sign-rank bound)
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Matrix Filter Turing.MultiTapeTM

/-! ### 1. Depth-two circuit models (`THR_∞ ∘ SYM` and `THR_∞ ∘ THR_W`) -/

/-- A symmetric Boolean gate on `fanIn` signed input literals of `BitString n`: each literal wire
reads coordinate `wire i`, optionally negated when `negated i = true`, and `symFn` is applied to
the count of satisfied literals. -/
structure SymLitGate (n : ℕ) where
  /-- Number of literal inputs (wire fan-in) fed into the symmetric gate. -/
  fanIn : ℕ
  /-- Input coordinate read by each literal wire. -/
  wire : Fin fanIn → Fin n
  /-- Polarity of each literal wire (`true` negates the input bit). -/
  negated : Fin fanIn → Bool
  /-- Symmetric Boolean predicate evaluated on the number of satisfied literals. -/
  symFn : ℕ → Bool

/-- Evaluate a `SymLitGate` on a `BitString n`. -/
@[expose]
def SymLitGate.eval {n : ℕ} (g : SymLitGate n) (z : BitString n) : Bool :=
  g.symFn (∑ i : Fin g.fanIn, (if g.negated i then !z (g.wire i) else z (g.wire i)).toNat)

/-- A depth-two circuit with an unrestricted real-weight top threshold gate over integer-weight
linear threshold bottom gates (`THR_∞ ∘ THR_W`) on `n` input bits. -/
structure ThrOfPolyThrGate (n : ℕ) where
  /-- Number of bottom integer-weight linear threshold gates. -/
  gateCount : ℕ
  /-- Arbitrary real weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℝ
  /-- Arbitrary real threshold of the top gate (ties accepted). -/
  topThreshold : ℝ
  /-- Integer weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℤ

/-- Evaluate a `ThrOfPolyThrGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfPolyThrGate.eval {n : ℕ} (C : ThrOfPolyThrGate n) (z : BitString n) : Bool :=
  ltfEval C.topWeight C.topThreshold fun j =>
    intLtfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Maximum `ℓ₁`-weight across bottom integer-weight threshold gates. -/
@[expose]
def ThrOfPolyThrGate.maxBottomWeightL1 {n : ℕ} (C : ThrOfPolyThrGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- A depth-two circuit with an unrestricted real-weight top threshold gate over symmetric Boolean
gates on signed input literals (`THR_∞ ∘ SYM`) on `n` input bits. -/
structure ThrOfSymGate (n : ℕ) where
  /-- Number of bottom symmetric gates. -/
  gateCount : ℕ
  /-- Arbitrary real weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℝ
  /-- Arbitrary real threshold of the top gate (ties accepted). -/
  topThreshold : ℝ
  /-- Bottom symmetric Boolean gates on signed input literals. -/
  bottomGate : Fin gateCount → SymLitGate n

/-- Evaluate a `ThrOfSymGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfSymGate.eval {n : ℕ} (C : ThrOfSymGate n) (z : BitString n) : Bool :=
  ltfEval C.topWeight C.topThreshold fun j => (C.bottomGate j).eval z

/-- Maximum literal fan-in across bottom symmetric gates. -/
@[expose]
def ThrOfSymGate.maxBottomFanIn {n : ℕ} (C : ThrOfSymGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => (C.bottomGate j).fanIn

/-- Non-uniform `THR_∞ ∘ THR_{poly}` language class: languages decided by `ThrOfPolyThrGate`
families with polynomially many bottom gates and polynomially bounded bottom `ℓ₁`-weights, and
completely unrestricted real top weights and threshold. -/
@[expose]
def ThrOfPolyThrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfPolyThrGate n, C.gateCount ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `THR_∞ ∘ SYM` language class: languages decided by `ThrOfSymGate` families with
polynomially many bottom symmetric gates of polynomially bounded literal fan-in (subsuming both
simple literal subsets and polynomial wire multiplicities), and completely unrestricted real top
weights and threshold. -/
@[expose]
def ThrOfSymClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfSymGate n, C.gateCount ≤ s n ∧ C.maxBottomFanIn ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-! ### 2. Communication-matrix rank bounds for symmetric and integer-LTF gates -/

/-- Alice-side literal sum of a `SymLitGate (m₁ + m₂)`. -/
private def symLitLeftSum {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) (x : BitString m₁) : ℕ :=
  ∑ i : Fin g.fanIn with (g.wire i).val < m₁,
    if hi : (g.wire i).val < m₁ then
      (if g.negated i then !x ⟨(g.wire i).val, hi⟩ else x ⟨(g.wire i).val, hi⟩).toNat
    else 0

/-- Bob-side literal sum of a `SymLitGate (m₁ + m₂)`. -/
private def symLitRightSum {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) (y : BitString m₂) : ℕ :=
  ∑ i : Fin g.fanIn with m₁ ≤ (g.wire i).val,
    if hi : m₁ ≤ (g.wire i).val then
      (if g.negated i then !y ⟨(g.wire i).val - m₁, by omega⟩
        else y ⟨(g.wire i).val - m₁, by omega⟩).toNat
    else 0

/-- Split `g.eval (Fin.append x y)` into `g.symFn (symLitLeftSum g x + symLitRightSum g y)`. -/
private theorem symLitGate_eval_append {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂))
    (x : BitString m₁) (y : BitString m₂) :
    g.eval (Fin.append x y) = g.symFn (symLitLeftSum g x + symLitRightSum g y) := by
  simp only [SymLitGate.eval, symLitLeftSum, symLitRightSum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin g.fanIn))
    (fun i => (g.wire i).val < m₁)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
    have hlt : (g.wire i).val < m₁ := (mem_filter.mp hi).2
    simp only [hlt, dite_true, (congrArg (Fin.append x y)
      (Fin.ext rfl : g.wire i = Fin.castAdd m₂ ⟨_, hlt⟩)).trans (Fin.append_left x y _)])
    (sum_congr (by simp only [not_lt]) fun i hi => by
      have hge : m₁ ≤ (g.wire i).val := (mem_filter.mp hi).2
      simp only [hge, dite_true, (congrArg (Fin.append x y)
        (Fin.ext (Nat.add_sub_of_le hge).symm :
          g.wire i = Fin.natAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩)).trans
        (Fin.append_right x y _)])

/-- Swap the left `m₁` and right `m₂` coordinate halves of a `SymLitGate (m₁ + m₂)`. -/
private def symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) : SymLitGate (m₂ + m₁) where
  fanIn := g.fanIn
  wire i :=
    if h : (g.wire i).val < m₁ then Fin.natAdd m₂ ⟨(g.wire i).val, h⟩
    else Fin.castAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩
  negated := g.negated
  symFn := g.symFn

private theorem eval_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂))
    (x : BitString m₁) (y : BitString m₂) :
    (symLitGateSwap g).eval (Fin.append y x) = g.eval (Fin.append x y) :=
  congrArg g.symFn (sum_congr rfl fun i _ =>
    congrArg (fun b => (if g.negated i then !b else b).toNat) <| by
      dsimp only [symLitGateSwap]
      split_ifs with h
      · rw [Fin.append_right, (congrArg (Fin.append x y)
          (Fin.ext rfl : g.wire i = Fin.castAdd m₂ ⟨_, h⟩)).trans (Fin.append_left x y _)]
      · rw [Fin.append_left, (congrArg (Fin.append x y)
          (Fin.ext (Nat.add_sub_of_le (not_lt.mp h)).symm :
            g.wire i = Fin.natAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩)).trans
          (Fin.append_right x y _)])

private theorem rank_communicationMatrix_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (y : BitString m₂) (x : BitString m₁) =>
          (symLitGateSwap g).eval (Fin.append y x))).rank =
      (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank := by
  rw [← Matrix.rank_transpose]
  exact congrArg Matrix.rank (Matrix.ext fun y x => by
    simp only [Communication.communicationMatrix_apply, transpose_apply, eval_symLitGateSwap])

private theorem card_left_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    #{i : Fin (symLitGateSwap g).fanIn | ((symLitGateSwap g).wire i).val < m₂} =
      #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} := by
  rw [Finset.card_filter, Finset.card_filter]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [symLitGateSwap]
  by_cases h : (g.wire i).val < m₁
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h, show (g.wire i).val - m₁ < m₂ by omega]

private theorem injective_symLitGateSwap {m₁ m₂ : ℕ} {g : SymLitGate (m₁ + m₂)}
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    Function.Injective fun i => ((symLitGateSwap g).wire i, (symLitGateSwap g).negated i) := by
  intro i j hij
  have hwire : (symLitGateSwap g).wire i = (symLitGateSwap g).wire j := congrArg Prod.fst hij
  exact hinj (Prod.ext (by fin_index [symLitGateSwap]) (congrArg (·.2) hij : g.negated i = _))

private theorem rank_communicationMatrix_symLitGate_le_left {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      #{i : Fin g.fanIn | (g.wire i).val < m₁} + 1 := by
  let kL := #{i : Fin g.fanIn | (g.wire i).val < m₁}
  simpa only [Nat.card_Icc, Nat.sub_zero] using
    Communication.rank_communicationMatrix_le_of_left_factor ℝ (Finset.Icc 0 kL) (symLitLeftSum g)
      (fun x => Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (sum_le_sum (g := fun _ => 1) fun i hi => by
          simp only [(mem_filter.mp hi).2, ↓reduceDIte]
          exact Bool.toNat_le _).trans_eq (by simp [kL])⟩)
      (fun v y => g.symFn (v + symLitRightSum g y)) (fun x y => g.eval (Fin.append x y))
      (symLitGate_eval_append g)

/-- **Communication-matrix rank bound for symmetric literal gates**: a `SymLitGate (m₁ + m₂)` with
`k_L` left wires and `k_R` right wires has communication-matrix rank at most `min k_L k_R + 1`. -/
theorem rank_communicationMatrix_symLitGate_le {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      min #{i : Fin g.fanIn | (g.wire i).val < m₁}
        #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} + 1 := by
  rw [← min_add_add_right]
  refine le_min (rank_communicationMatrix_symLitGate_le_left g) ?_
  rw [← rank_communicationMatrix_symLitGateSwap g, ← card_left_symLitGateSwap g]
  exact rank_communicationMatrix_symLitGate_le_left (symLitGateSwap g)

private theorem rank_communicationMatrix_symLitGate_le_left_of_injective {m₁ m₂ : ℕ}
    (g : SymLitGate (m₁ + m₂))
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤ m₁ + 1 := by
  simpa only [Nat.card_Icc, Nat.sub_zero] using
    Communication.rank_communicationMatrix_le_of_left_factor ℝ (Finset.Icc 0 m₁)
      (symLitLeftSum g) (fun x => Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        let z := Fin.append x (fun _ : Fin m₂ => false)
        let S := univ.filter fun i : Fin g.fanIn =>
          (g.wire i).val < m₁ ∧ (if g.negated i then !z (g.wire i) else z (g.wire i)) = true
        rw [show symLitLeftSum g x = S.card by
          rw [symLitLeftSum, Finset.card_filter, Finset.sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases h : (g.wire i).val < m₁
          · have hz : z (g.wire i) = x ⟨(g.wire i).val, h⟩ :=
              (congrArg z (Fin.ext rfl : g.wire i = Fin.castAdd m₂ ⟨_, h⟩)).trans
                (Fin.append_left x _ _)
            simp only [h, dite_true, true_and, hz]
            cases (if g.negated i then !x ⟨(g.wire i).val, h⟩ else x ⟨(g.wire i).val, h⟩) <;> rfl
          · simp [h]]
        simpa only [card_image_of_injective _ (Fin.castAdd_injective m₁ m₂), card_univ,
          Fintype.card_fin] using Finset.card_le_card_of_injOn g.wire (s := S)
          (t := univ.image (Fin.castAdd m₂))
          (fun i hi => mem_coe.mpr (mem_image.mpr
            ⟨⟨(g.wire i).val, (mem_filter.mp (mem_coe.mp hi)).2.1⟩, mem_univ _, Fin.ext rfl⟩))
          (fun i hi j hj hw => hinj (Prod.ext hw ((by decide : ∀ c₁ c₂ b : Bool,
            (if c₁ then !b else b) = true → (if c₂ then !b else b) = true → c₁ = c₂) _ _ _
            (hw ▸ (mem_filter.mp (Finset.mem_coe.mp hi)).2.2)
            (mem_filter.mp (Finset.mem_coe.mp hj)).2.2)))⟩)
      (fun v y => g.symFn (v + symLitRightSum g y))
      (fun x y => g.eval (Fin.append x y)) (symLitGate_eval_append g)

/-- **Sharp rank bound for simple-literal symmetric gates**: if each signed literal
`(g.wire i, g.negated i)` occurs at most once (in particular whenever `g.wire` is injective), then
`(communicationMatrix ℝ (fun x y => g.eval (Fin.append x y))).rank ≤ min m₁ m₂ + 1`. -/
theorem rank_communicationMatrix_symLitGate_le_of_injective {m₁ m₂ : ℕ}
    (g : SymLitGate (m₁ + m₂))
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      min m₁ m₂ + 1 := by
  rw [← min_add_add_right]
  refine le_min (rank_communicationMatrix_symLitGate_le_left_of_injective g hinj) ?_
  rw [← rank_communicationMatrix_symLitGateSwap g]
  exact rank_communicationMatrix_symLitGate_le_left_of_injective
    (symLitGateSwap g) (injective_symLitGateSwap hinj)

/-- Translate an integer-weight linear threshold function `intLtfEval w θ` into an equivalent
`SymLitGate` of fan-in `∑ a, (w a).natAbs`, replacing negative weights with negated literal copies
and shifting the threshold. -/
private noncomputable def intLtfToSymLitGate {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) : SymLitGate n :=
  let W : ℕ := ∑ a : Fin n, (w a).natAbs
  let e : ((a : Fin n) × Fin (w a).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  let shift : ℤ := ∑ a : Fin n, if w a < 0 then ((w a).natAbs : ℤ) else 0
  { fanIn := W
    wire := fun i => (e.symm i).1
    negated := fun i => decide (w (e.symm i).1 < 0)
    symFn := fun c => decide (θ + shift ≤ (c : ℤ)) }

private theorem eval_intLtfToSymLitGate {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (z : BitString n) :
    (intLtfToSymLitGate w θ).eval z = intLtfEval w θ z := by
  let W : ℕ := ∑ a : Fin n, (w a).natAbs
  let e : ((a : Fin n) × Fin (w a).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  simp only [SymLitGate.eval, intLtfToSymLitGate, intLtfEval, decide_eq_true_eq]
  change decide (θ + _ ≤ ((∑ i : Fin W,
    (if w (e.symm i).1 < 0 then !z (e.symm i).1 else z (e.symm i).1).toNat : ℕ) : ℤ)) = _
  rw [show (∑ i : Fin W, (if w (e.symm i).1 < 0 then !z (e.symm i).1 else z (e.symm i).1).toNat) =
      ∑ a : Fin n, (w a).natAbs * (if w a < 0 then !z a else z a).toNat by
    simpa only [smul_eq_mul] using Cslib.sum_replicated (fun a => (w a).natAbs) e
      (fun a => (if w a < 0 then !z a else z a).toNat),
    ← Cslib.sum_int_mul_toNat_add_negWeightShift w z]
  exact decide_eq_decide.mpr (by omega)

/-- Convert a `ThrOfPolyThrGate n` into an equivalent `ThrOfSymGate n` with the same `gateCount`,
same top weights/threshold, and `maxBottomFanIn = maxBottomWeightL1`. -/
private noncomputable def toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) :
    ThrOfSymGate n where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  bottomGate j := intLtfToSymLitGate (C.bottomWeight j) (C.bottomThreshold j)

private theorem eval_toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) (z : BitString n) :
    (toThrOfSymGate C).eval z = C.eval z :=
  congrArg (ltfEval C.topWeight C.topThreshold)
    (funext fun j => eval_intLtfToSymLitGate (C.bottomWeight j) (C.bottomThreshold j) z)

/-- **Generic sign-rank upper bound for `THR_∞ ∘ SYM`**: for any bipartite split `m₁ + m₂`, every
`C : ThrOfSymGate (m₁ + m₂)` has sign-rank at most `1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)`.
-/
theorem signRank_le_one_add_mul_thrOfSym {m₁ m₂ : ℕ} (C : ThrOfSymGate (m₁ + m₂)) :
    Communication.signRank (fun (x : BitString m₁) (y : BitString m₂) =>
        C.eval (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomFanIn / 2 + 1) := by
  refine (Communication.signRank_le_of_realThreshold C.topWeight C.topThreshold
    fun j x y => (C.bottomGate j).eval (Fin.append x y)).trans (Nat.add_le_add_left ?_ 1)
  refine (sum_le_sum (g := fun _ => C.maxBottomFanIn / 2 + 1) fun j _ =>
    (rank_communicationMatrix_symLitGate_le (C.bottomGate j)).trans ?_).trans_eq (by simp)
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (C.bottomGate j).fanIn)))
    (fun i => ((C.bottomGate j).wire i).val < m₁)
  simp only [not_lt, card_univ, Fintype.card_fin] at hsum
  have hle : (C.bottomGate j).fanIn ≤ C.maxBottomFanIn :=
    Finset.le_sup (f := fun j' : Fin C.gateCount => (C.bottomGate j').fanIn) (mem_univ j)
  omega

/-- **Generic sign-rank upper bound for `THR_∞ ∘ THR_W`**: for any bipartite split `m₁ + m₂`,
every `C : ThrOfPolyThrGate (m₁ + m₂)` has sign-rank at most
`1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`. -/
theorem signRank_le_one_add_mul_thrOfPolyThr {m₁ m₂ : ℕ} (C : ThrOfPolyThrGate (m₁ + m₂)) :
    Communication.signRank (fun (x : BitString m₁) (y : BitString m₂) =>
        C.eval (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) :=
  (funext fun x => funext fun y => (eval_toThrOfSymGate C (Fin.append x y)).symm) ▸
    signRank_le_one_add_mul_thrOfSym (toThrOfSymGate C)

/-! ### 3. Sign-rank exponential lower bounds on `IP₂` -/

private theorem two_rpow_half_le_of_two_pow_le_sq {m k : ℕ} (h : 2 ^ m ≤ k ^ 2) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (k : ℝ) := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg k)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast h

/-- **Exponential lower bound for `THR_∞ ∘ SYM` on `IP₂(m + m)`**: combining
`signRank_le_one_add_mul_thrOfSym` with `Forster.lean`'s inner-product sign-rank bound, every
`ThrOfSymGate (m + m)` computing `x ⬝ᵥ y` obeys
`2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2`. -/
theorem two_pow_le_thrOfSym_dotProduct_sq {m : ℕ} (C : ThrOfSymGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2 :=
  (Fintype.card_fin m ▸ Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin m)).trans <|
    Nat.pow_le_pow_left
      ((funext fun x => funext fun y => h x y) ▸ signRank_le_one_add_mul_thrOfSym C) 2

/-- **Exponential lower bound for simple-literal `THR_∞ ∘ SYM` on `IP₂(m + m)`**: when no bottom
symmetric gate repeats a signed literal `(wire, polarity)`, combining
`rank_communicationMatrix_symLitGate_le_of_injective` with `Forster.lean`'s inner-product bound
gives `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (m + 1)`. -/
theorem two_pow_half_le_thrOfSym_dotProduct_of_injective_lit {m : ℕ} (C : ThrOfSymGate (m + m))
    (hinj : ∀ j : Fin C.gateCount,
      Function.Injective fun i => ((C.bottomGate j).wire i, (C.bottomGate j).negated i))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 1 + (C.gateCount : ℝ) * ((m : ℝ) + 1) := by
  have hsr : Communication.signRank (fun x y : BitString m => x ⬝ᵥ y) ≤
      1 + C.gateCount * (m + 1) :=
    (funext fun x => funext fun y => h x y) ▸
      (Communication.signRank_le_of_realThreshold C.topWeight C.topThreshold
        fun j x y => (C.bottomGate j).eval (Fin.append x y)).trans (Nat.add_le_add_left
        ((sum_le_sum fun j _ => by
          simpa only [min_self] using
            rank_communicationMatrix_symLitGate_le_of_injective (C.bottomGate j) (hinj j)).trans_eq
          (by simp)) 1)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
    two_rpow_half_le_of_two_pow_le_sq (k := 1 + C.gateCount * (m + 1))
      ((Fintype.card_fin m ▸ Communication.two_pow_card_le_signRank_dotProduct_sq).trans
        (Nat.pow_le_pow_left hsr 2))

/-- **Exponential lower bound for `THR_∞ ∘ THR_W` on `IP₂(m + m)`**: reducing each integer-weight
bottom LTF to a `SymLitGate` of fan-in equal to its `ℓ₁`-weight and applying
`two_pow_le_thrOfSym_dotProduct_sq` gives
`2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`. -/
theorem two_pow_half_le_thrOfPolyThr_dotProduct {m : ℕ} (C : ThrOfPolyThrGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 1 + (C.gateCount : ℝ) * ((C.maxBottomWeightL1 : ℝ) / 2 + 1) := by
  refine (two_rpow_half_le_of_two_pow_le_sq <| two_pow_le_thrOfSym_dotProduct_sq (toThrOfSymGate C)
    fun x y => (eval_toThrOfSymGate C (Fin.append x y)).trans (h x y)).trans ?_
  change ((1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) : ℕ) : ℝ) ≤ _
  cast_nlinarith [Nat.mul_div_le C.maxBottomWeightL1 2]

/-! ### 4. Bridges, class inclusions, `innerProduct ∈ AC⁰[2] ⊆ TC⁰`, and separations -/

/-- Bridge from native `WeightedThreshold.depthTwo`: any `depthTwo top bottom args` whose bottom
gates have integer weights and thresholds evaluates identically to a `ThrOfPolyThrGate n` with
`gateCount = top.arity` and `maxBottomWeightL1 ≤ sup_j ∑ b, |w j b|`. -/
theorem exists_thrOfPolyThrGate_of_depthTwo {n : ℕ} (top : Op) (bottom : Fin top.arity → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin n)
    (w : ∀ j, Fin (bottom j).arity → ℤ) (θ : Fin top.arity → ℤ)
    (hw : ∀ j, (bottom j).weight = fun b => (w j b : ℝ))
    (hθ : ∀ j, (bottom j).threshold = (θ j : ℝ)) :
    ∃ C : ThrOfPolyThrGate n,
      C.gateCount = top.arity ∧
      C.maxBottomWeightL1 ≤ (univ.sup fun j : Fin top.arity => ∑ b, (w j b).natAbs) ∧
      ∀ z : BitString n, (depthTwo top bottom args).eval interpretation z 0 = C.eval z := by
  refine ⟨⟨top.arity, top.weight, top.threshold,
    fun j a => ∑ b : Fin (bottom j).arity with args j b = a, w j b, θ⟩, rfl, ?_, fun z => ?_⟩
  · refine Finset.sup_le fun j _ => ?_
    have htri : (∑ a : Fin n, (∑ b : Fin (bottom j).arity with args j b = a, w j b).natAbs) ≤
        ∑ b : Fin (bottom j).arity, (w j b).natAbs :=
      (sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _)
    exact htri.trans
      (Finset.le_sup (f := fun j : Fin top.arity => ∑ b, (w j b).natAbs) (mem_univ j))
  · rw [eval_depthTwo, interpretation_eq_ltfEval, ThrOfPolyThrGate.eval]
    refine congrArg _ (funext fun j => ?_)
    rw [interpretation_eq_ltfEval, hw j, hθ j, ltfEval_intCast, intLtfEval, intLtfEval,
      sum_mul_comp_eq_sum_fiberwise (w j) (args j) fun a => ((z a).toNat : ℤ)]

/-- **`MAJ ∘ MAJ ⊆ THR_∞ ∘ THR_{poly}`**: dropping zero-weight top gates keeps
`gateCount ≤ topWeightL1` and preserves `maxBottomWeightL1`. -/
theorem majOfMajClass_subset_thrOfPolyThrClass : MajOfMajClass ⊆ ThrOfPolyThrClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, htop, hbot, heval⟩ := hL n
  let supp : Finset (Fin C.gateCount) := univ.filter fun j => C.topWeight j ≠ 0
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  refine ⟨⟨supp.card, fun k => (C.topWeight (e k).val : ℝ), (C.topThreshold : ℝ),
      fun k => C.bottomWeight (e k).val, fun k => C.bottomThreshold (e k).val⟩,
    ((by simp : supp.card = ∑ _j ∈ supp, 1).trans_le <|
      (sum_le_sum fun j hj => Int.natAbs_pos.mpr (mem_filter.mp hj).2).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)).trans htop,
    (Finset.sup_le fun k _ => Finset.le_sup
      (f := fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs)
      (mem_univ (e k).val)).trans hbot, fun x => ?_⟩
  refine (heval x).trans (Iff.of_eq (congrArg (· = true) ?_))
  rw [MajOfMajGate.eval, ThrOfPolyThrGate.eval, ← ltfEval_intCast, ltfEval, ltfEval]
  congr 2
  rw [← Finset.sum_subset (subset_univ supp) fun j _ hj => by
    simp [show C.topWeight j = 0 by simpa [supp] using hj],
    ← Finset.sum_coe_sort supp, ← e.sum_comp]

/-- Every literal conjunction `literalTermEval P N` is an integer LTF of `ℓ₁`-weight at most
`#(P ∪ N)` (hence at most `#P + #N` and at most `n`). -/
theorem exists_intLtfEval_eq_literalTermEval {n : ℕ} (P N : Finset (Fin n)) :
    ∃ (w : Fin n → ℤ) (θ : ℤ),
      (∑ a : Fin n, (w a).natAbs) ≤ (P ∪ N).card ∧
      ∀ x : BitString n, intLtfEval w θ x = literalTermEval P N x := by
  classical
  by_cases hdisj : Disjoint P N
  · let w (a : Fin n) : ℤ := if a ∈ P then 1 else if a ∈ N then -1 else 0
    refine ⟨w, P.card, le_of_eq ?_, fun x => ?_⟩
    · rw [show (P ∪ N).card = ∑ a : Fin n, if a ∈ P ∪ N then 1 else 0 by
        simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]]
      exact sum_congr rfl fun a _ => by
        by_cases haP : a ∈ P <;> by_cases haN : a ∈ N <;> simp [w, haP, haN]
    · let d (a : Fin n) : ℤ := (if a ∈ P then 1 else 0) - w a * ((x a).toNat : ℤ)
      have hd_nn (a : Fin n) : 0 ≤ d a := by
        by_cases haP : a ∈ P <;> by_cases haN : a ∈ N <;> cases hx : x a <;>
          simp [d, w, haP, haN, hx]
      have hd_sum : (∑ a : Fin n, d a) = (P.card : ℤ) - ∑ a : Fin n, w a * ((x a).toNat : ℤ) :=
        by simp [d, sum_sub_distrib]
      have hd0 (a : Fin n) : d a = 0 ↔ (a ∈ P → x a = true) ∧ (a ∈ N → x a = false) := by
        by_cases haP : a ∈ P <;> by_cases haN : a ∈ N
        · exact absurd haN (Finset.disjoint_left.mp hdisj haP)
        all_goals cases hx : x a <;> simp [d, w, haP, haN, hx]
      rw [intLtfEval, literalTermEval, decide_eq_decide,
        show ((P.card : ℤ) ≤ ∑ a : Fin n, w a * ((x a).toNat : ℤ)) ↔ ∑ a : Fin n, d a = 0 by
          have := sum_nonneg (s := (univ : Finset (Fin n))) fun a _ => hd_nn a
          omega,
        Finset.sum_eq_zero_iff_of_nonneg fun a _ => hd_nn a]
      simp only [mem_univ, true_implies, hd0, forall_and]
  · refine ⟨0, 1, by simp, fun x => ?_⟩
    obtain ⟨a, haP, haN⟩ := Finset.not_disjoint_iff.mp hdisj
    simpa [intLtfEval, literalTermEval] using fun hP => ⟨a, haN, hP a haP⟩

/-- **`THR_∞ ∘ AND ⊆ THR_∞ ∘ THR_{poly}`**: every literal conjunction is an integer LTF of
`ℓ₁`-weight at most `n`. -/
theorem thrOfAndClass_subset_thrOfPolyThrClass : ThrOfAndClass ⊆ ThrOfPolyThrClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => s n + n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, ht, heval⟩ := hL n
  choose wBot θBot hwBot hterm using
    fun r : Fin C.termCount => exists_intLtfEval_eq_literalTermEval (C.posLits r) (C.negLits r)
  refine ⟨⟨C.termCount, C.weight, C.threshold, wBot, θBot⟩, ht.trans (Nat.le_add_right _ _),
    Nat.le_trans (Finset.sup_le fun r _ => (hwBot r).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin n))) (Nat.le_add_left n (s n)),
    fun x => by simp only [heval x, ThrOfPolyThrGate.eval, ThrOfAndGate.eval, hterm]⟩

/-- **`THR_∞ ∘ THR_{poly} ⊆ THR_∞ ∘ SYM`**. -/
theorem thrOfPolyThrClass_subset_thrOfSymClass : ThrOfPolyThrClass ⊆ ThrOfSymClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, hg, hw, heval⟩ := hL n
  exact ⟨toThrOfSymGate C, hg, hw, fun x => by simpa only [eval_toThrOfSymGate] using heval x⟩

-- Checked non-vacuity witnesses for `ThrOfPolyThrClass` and `ThrOfSymClass`.
private example : firstBitLang ∈ ThrOfPolyThrClass :=
  majOfMajClass_subset_thrOfPolyThrClass firstBitLang_mem_majOfMajClass

private example : firstBitLang ∈ ThrOfSymClass :=
  thrOfPolyThrClass_subset_thrOfSymClass
    (majOfMajClass_subset_thrOfPolyThrClass firstBitLang_mem_majOfMajClass)

/-- **`Cslib.Language.innerProduct ∈ AC⁰[2]`**: on even lengths `n`, `innerProduct` is computed by
a depth-2 `MOD_2 ∘ AND_2` circuit of size `n / 2 + 1`, and on odd lengths by constant `false`. -/
theorem innerProduct_mem_AC0Mod_two : Cslib.Language.innerProduct ∈ AC0Mod 2 := by
  refine ConstDepth.mem_iff.2 ⟨2, fun n => n / 2 + 1, by fun_prop, fun n => ?_⟩
  by_cases hpar : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + m := ⟨n / 2, by omega⟩
    refine ⟨Unbounded.innerProductCircuit m, fun x => funext fun o => ?_,
      Unbounded.depth_innerProductCircuit_le m,
      (Unbounded.size_innerProductCircuit m).trans_le (show m + 1 ≤ (m + m) / 2 + 1 by omega)⟩
    rw [Subsingleton.elim o 0, single_apply, ← BitString.append_fstBits_sndBits x,
      Unbounded.eval_innerProductCircuit, Language.slice, Bool.eq_iff_iff,
      @decide_eq_true_iff _ (Classical.propDecidable _), List.ofFn_fin_append,
      Cslib.Language.ofFn_append_mem_innerProduct_iff]
  · refine ⟨Unbounded.constCircuit Unbounded.toExt false, fun x => funext fun o => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by omega),
      (Unbounded.size_constCircuit false).le.trans (Nat.le_add_left 1 _)⟩
    rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit, eq_comm, Language.slice,
      decide_eq_false_iff_not]
    exact fun hmem => hpar (by simpa only [List.length_ofFn] using hmem.1)

/-- **`Cslib.Language.innerProduct ∉ THR_∞ ∘ SYM`**: no polynomial-size, polynomial-fan-in
`THR_∞ ∘ SYM` family (even with completely unrestricted real top weights and threshold) decides
`Cslib.Language.innerProduct`. -/
theorem innerProduct_notMem_thrOfSymClass : Cslib.Language.innerProduct ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hC⟩
  have : PolynomiallyBounded (fun n => s n / 2) :=
    hs.mono (Eventually.of_forall fun n => Nat.div_le_self (s n) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    PolynomiallyBounded.eventually_lt_two_pow_div (m := 2)
      (by fun_prop : PolynomiallyBounded (fun n => (1 + s n * (s n / 2 + 1)) ^ 2)) (by decide)
  obtain ⟨C, hg, hfan, heval⟩ := hC (N + N)
  have hlb := (two_pow_le_thrOfSym_dotProduct_sq C fun x y =>
    Bool.eq_iff_iff.mpr ((heval (Fin.append x y)).symm.trans
      ((List.ofFn_fin_append x y) ▸ Cslib.Language.ofFn_append_mem_innerProduct_iff x y))).trans
    (by gcongr : (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2 ≤
      (1 + s (N + N) * (s (N + N) / 2 + 1)) ^ 2)
  have hub := hN (N + N) (by omega)
  rw [show (N + N) / 2 = N by omega] at hub
  omega

/-- **`P ⊄ THR_∞ ∘ SYM`** (unconditional; implies `P ⊄ THR_∞ ∘ THR_{poly}` via
`thrOfPolyThrClass_subset_thrOfSymClass`). -/
theorem P_not_subset_thrOfSymClass : ¬ Complexity.P encBits ⊆ ThrOfSymClass :=
  fun h => innerProduct_notMem_thrOfSymClass (h innerProduct_mem_P)

/-- **`AC⁰[2] ⊄ THR_∞ ∘ SYM`** (unconditional; implies `AC⁰[2] ⊄ THR_∞ ∘ THR_{poly}` via
`thrOfPolyThrClass_subset_thrOfSymClass`). -/
theorem AC0Mod_two_not_subset_thrOfSymClass :
    ¬ (AC0Mod 2 : Set (Set (List Bool))) ⊆ ThrOfSymClass :=
  fun h => innerProduct_notMem_thrOfSymClass (h innerProduct_mem_AC0Mod_two)

/-- **`TC⁰ ⊄ THR_∞ ∘ SYM`** (unconditional; follows from `innerProduct ∈ AC⁰[2] ⊆ TC⁰` and
`innerProduct ∉ THR_∞ ∘ SYM`). -/
theorem TC0_not_subset_thrOfSymClass : ¬ (TC0 : Set (Set (List Bool))) ⊆ ThrOfSymClass :=
  fun h => innerProduct_notMem_thrOfSymClass (h (AC0Mod_subset_TC0 2 innerProduct_mem_AC0Mod_two))

end Cslib.Circuits.Boolean.WeightedThreshold
