/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Spec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.ParityFactorEval.Amplifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate circuit structural transformations and parity amplification (after Chen–Tal–Wang)

This module provides **intermediate polynomial-time circuit-transformation steps** toward `#16252`,
modeled after [Chen, Tal, Wang, Section 3, Lemmas 3.4 and 3.12][ChenTalWang2026] on native
`Turing.MultiTapeTM` over `IntLTFCode`; these are internal pipeline helpers, not standalone
registered cited endpoints:

1. **`ETHR` gates and conjunction collapse (`andEthrToEthr`, after Lemma 3.4 Item 1)**: encodes
   exact linear threshold gates `∑ w_i x_i = t` (`evalIntETHRCode`), realizes each as an `AND_2` of
   two `IntLTFCode`s (`ethrToTwoLTFs`), and collapses any `AND` of `ETHR` gates into a single
   `ETHR` gate via base-`B` Horner combination (`combineEthrWithBase`, `andEthrToEthr`) in
   polynomial time.
2. **Disjoint-OR `ETHR` decomposition (`thrToDorEthr`, after Lemma 3.4 Item 2)**: converts any
   `IntLTFCode` on `n` inputs of weight bit-width `W` into a disjoint OR of
   `2 + W (n + 1) (n + 2)` `ETHR` gates via dyadic quotients
   `Q_b(x) = ∑ (w_i / 2^b) x_i - (t / 2^b)` (monotone threshold `Q_b ≥ 2`), with exact
   `countP = (evalIntLTFCode).toNat` and polynomial-time computability.
3. **Mod-`2 ^ ℓ` parity amplification (`parityAmpModTwoPow`, after Lemma 3.12)**: computes the
   degree-`(2ℓ - 1)` coefficients of `1 - Polynomial.parityAmplifier ℓ` modulo `2 ^ ℓ` in unary
   polynomial time, satisfying `∑_{k < 2ℓ} c_k y^k ≡ y % 2 [MOD 2^ℓ]` with `c_0 = 0`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.evalIntETHRCode`, `.ethrToTwoLTFs`, `.combineEthrStep`,
  `.combineEthrWithBase`, `.andEthrToEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.thrToDorEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.parityAmpModTwoPow`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.evalIntETHRCode_combineEthrStep`,
  `.evalIntETHRCode_combineEthrWithBase`, `.evalIntETHRCode_andEthrToEthr`,
  `.computableInPolyTime_combineEthrStep`, `.computableInPolyTime_andEthrToEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.countP_evalIntETHRCode_thrToDorEthr`,
  `.computableInPolyTime_thrToDorEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.eval_parityAmpModTwoPow_mod`,
  `.computableInPolyTime_parityAmpModTwoPow`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 3, Lemmas 3.4 and 3.12][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Exact threshold (`ETHR`) gates and Lemma 3.4 Item 1 -/

/-- Evaluate an integer-weight exact linear threshold (`ETHR`) gate code on an `n`-bit input `x`:
accepts iff `∑ i, (if x i then L.weights.getD i 0 else 0) = L.threshold`. -/
@[expose] def evalIntETHRCode (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) = L.threshold)

/-- Realize an `ETHR` gate `L` as the conjunction of two `IntLTFCode`s (`≥ t` and `≤ t`). -/
@[expose] def ethrToTwoLTFs (L : IntLTFCode) : List IntLTFCode :=
  [L, ⟨L.weights.map (-·), -L.threshold⟩]

/-- The conjunction of the two LTFs in `ethrToTwoLTFs L` equals `evalIntETHRCode n L`. -/
theorem all_evalIntLTFCode_ethrToTwoLTFs (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    (ethrToTwoLTFs L).all (fun g => evalIntLTFCode n g x) = evalIntETHRCode n L x := by
  simp only [ethrToTwoLTFs, List.all_cons, List.all_nil, Bool.and_true, evalIntLTFCode,
    evalIntETHRCode]
  have hneg : (∑ i : Fin n, if x i then (L.weights.map (-·)).getD i.val 0 else 0) =
      -(∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i
    · simp
    · simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases L.weights[i.val]? <;> simp
  rw [hneg, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Polynomial-time computability of `ethrToTwoLTFs`. -/
@[fun_prop]
theorem computableInPolyTime_ethrToTwoLTFs :
    ComputableInPolyTime ethrToTwoLTFs encIntLTFCode (encList encIntLTFCode) := by
  have _ : ComputableInPolyTime (fun L : IntLTFCode => L.weights.map (-·))
      encIntLTFCode (encList encIntBin) :=
    (ComputableInPolyTime.map intBin_neg).comp (by polytime)
  have _ : ComputableInPolyTime (fun L : IntLTFCode => -L.threshold)
      encIntLTFCode encIntBin := intBin_neg.comp (by polytime)
  unfold ethrToTwoLTFs
  polytime

/-- Sum of absolute threshold and absolute weights on indices `< n`. -/
@[expose] def ltfAbsSum (n : ℕ) (L : IntLTFCode) : ℕ :=
  L.threshold.natAbs + ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum

/-- Every weight `L.weights.getD i 0` has `natAbs < 2 ^ ltfBits L`. -/
theorem natAbs_getD_lt_two_pow_ltfBits (L : IntLTFCode) (i : ℕ) :
    (L.weights.getD i 0).natAbs < 2 ^ ltfBits L :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    (by have := natAbs_getD_size_succ_le_ltfBits L i; omega))

/-- The threshold `L.threshold` has `natAbs < 2 ^ ltfBits L`. -/
theorem natAbs_threshold_lt_two_pow_ltfBits (L : IntLTFCode) :
    L.threshold.natAbs < 2 ^ ltfBits L :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    (le_trans (Nat.le_succ _) (le_max_left _ _)))

/-- Bound on `|(∑ i, if x i then w_i else 0) - t|` by `ltfAbsSum n L`. -/
theorem natAbs_ltfMargin_le_ltfAbsSum (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    ((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold).natAbs ≤
      ltfAbsSum n L := by
  have hsum : (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0).natAbs ≤
      ∑ i : Fin n, (L.weights.getD i.val 0).natAbs :=
    (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by cases x i <;> simp)
  have hlist : (∑ i : Fin n, (L.weights.getD i.val 0).natAbs) =
      ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (L.weights.getD i 0).natAbs),
      List.sum_map_range_eq_sum_range]
  have hsub := Int.natAbs_sub_le
    (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) L.threshold
  unfold ltfAbsSum
  omega

/-- Base `B = 2 * max_{g ∈ gs} ltfAbsSum n g + 1` for collapsing `AND` of `ETHR` gates. -/
@[expose] def andEthrBase (n : ℕ) (gs : List IntLTFCode) : ℕ :=
  2 * listMax (ltfAbsSum n) gs + 1

/-- Single base-`B` Horner conjunction step combining an `ETHR` gate `E` with an accumulator
`acc` on `n` bits (`w_i = E.w_i + B · acc.w_i`, `t = E.t + B · acc.t`). -/
@[expose] def combineEthrStep (n B : ℕ) (E acc : IntLTFCode) : IntLTFCode :=
  ⟨(List.range n).map fun i => E.weights.getD i 0 + (B : ℤ) * acc.weights.getD i 0,
   E.threshold + (B : ℤ) * acc.threshold⟩

@[simp, scoped grind =]
theorem weights_length_combineEthrStep (n B : ℕ) (E acc : IntLTFCode) :
    (combineEthrStep n B E acc).weights.length = n := by
  simp [combineEthrStep]

/-- Horner base-`B` combination of a list of `ETHR` gates into a single `ETHR` gate on `n` bits. -/
@[expose] def combineEthrWithBase (n B : ℕ) (gs : List IntLTFCode) : IntLTFCode :=
  ⟨(List.range n).map fun i => gs.foldr (fun g acc => g.weights.getD i 0 + (B : ℤ) * acc) 0,
   gs.foldr (fun g acc => g.threshold + (B : ℤ) * acc) 0⟩

@[simp, scoped grind =]
theorem combineEthrWithBase_nil (n B : ℕ) :
    combineEthrWithBase n B [] = ⟨List.replicate n 0, 0⟩ := by
  simp [combineEthrWithBase, List.map_const']

/-- Unfolding `combineEthrWithBase` on `E :: gs` as one `combineEthrStep`. -/
theorem combineEthrWithBase_cons (n B : ℕ) (E : IntLTFCode) (gs : List IntLTFCode) :
    combineEthrWithBase n B (E :: gs) = combineEthrStep n B E (combineEthrWithBase n B gs) := by
  simp only [combineEthrWithBase, combineEthrStep, List.foldr_cons, IntLTFCode.mk.injEq, and_true]
  exact List.map_congr_left fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.mem_range.mp hi]

/-- Intermediate step after [ChenTalWang2026] (Lemma 3.4 Item 1): collapse a conjunction of `ETHR`
gates into a single `ETHR` gate on `n` inputs. -/
@[expose] def andEthrToEthr (n : ℕ) (gs : List IntLTFCode) : IntLTFCode :=
  combineEthrWithBase n (andEthrBase n gs) gs

private theorem natAbs_weight_getD_le_ltfAbsSum {n i : ℕ} (hi : i < n) (g : IntLTFCode) :
    (g.weights.getD i 0).natAbs ≤ ltfAbsSum n g := by
  have hmem : (g.weights.getD i 0).natAbs ∈
      (List.range n).map (fun j => (g.weights.getD j 0).natAbs) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  unfold ltfAbsSum
  exact (List.le_sum_of_mem hmem).trans (Nat.le_add_left _ _)

/-- Exact correctness of a single base-`B` Horner step `combineEthrStep n B E acc` whenever
`ltfAbsSum n E < B` (no magnitude bound on `acc` is needed). -/
theorem evalIntETHRCode_combineEthrStep {n B : ℕ} {E acc : IntLTFCode}
    (hB : ltfAbsSum n E < B) (x : Fin n → Bool) :
    evalIntETHRCode n (combineEthrStep n B E acc) x =
      (evalIntETHRCode n E x && evalIntETHRCode n acc x) := by
  set Δ := (∑ i : Fin n, if x i then E.weights.getD i.val 0 else 0) - E.threshold
  set R := (∑ i : Fin n, if x i then acc.weights.getD i.val 0 else 0) - acc.threshold
  have hmargin :
      (∑ i : Fin n, if x i then (combineEthrStep n B E acc).weights.getD i.val 0 else 0) -
        (combineEthrStep n B E acc).threshold = Δ + (B : ℤ) * R := by
    have hsum : (∑ i : Fin n, if x i then (combineEthrStep n B E acc).weights.getD i.val 0 else 0) =
        (∑ i : Fin n, if x i then E.weights.getD i.val 0 else 0) +
          (B : ℤ) * (∑ i : Fin n, if x i then acc.weights.getD i.val 0 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp [combineEthrStep, List.getD_eq_getElem?_getD, i.isLt]
    dsimp only [Δ, R, combineEthrStep] at *
    linarith
  have hΔ : Δ.natAbs < B := (natAbs_ltfMargin_le_ltfAbsSum n E x).trans_lt hB
  rw [Bool.eq_iff_iff, evalIntETHRCode, decide_eq_true_eq, ← sub_eq_zero, hmargin]
  simp only [Bool.and_eq_true, evalIntETHRCode, decide_eq_true_eq]
  rw [show ((∑ i : Fin n, if x i then E.weights.getD i.val 0 else 0) = E.threshold) ↔ Δ = 0 from
      sub_eq_zero.symm,
    show ((∑ i : Fin n, if x i then acc.weights.getD i.val 0 else 0) = acc.threshold) ↔ R = 0 from
      sub_eq_zero.symm]
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]; ring⟩
  have hΔ0 : Δ = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp ⟨-R, by linarith⟩)
    omega
  exact ⟨hΔ0, (mul_eq_zero.mp (by linarith : (B : ℤ) * R = 0)).resolve_left (by omega)⟩

/-- Exact correctness of `combineEthrWithBase` whenever `ltfAbsSum n g < B` for all `g ∈ gs`. -/
theorem evalIntETHRCode_combineEthrWithBase (n B : ℕ) (gs : List IntLTFCode)
    (hB : ∀ g ∈ gs, ltfAbsSum n g < B) (x : Fin n → Bool) :
    evalIntETHRCode n (combineEthrWithBase n B gs) x = gs.all (fun g => evalIntETHRCode n g x) := by
  induction gs with
  | nil => simp [combineEthrWithBase, evalIntETHRCode]
  | cons g gs ih =>
    rw [combineEthrWithBase_cons, evalIntETHRCode_combineEthrStep (hB g List.mem_cons_self),
      ih fun h hh => hB h (List.mem_cons_of_mem g hh), List.all_cons]

/-- Bit-width bound for `combineEthrStep` with power-of-two base `2 ^ b`: adding a gate with
`ltfBits E ≤ b` increases `ltfBits` by at most `b`. -/
theorem ltfBits_combineEthrStep_le (n b : ℕ) {E acc : IntLTFCode} (hE : ltfBits E ≤ b) :
    ltfBits (combineEthrStep n (2 ^ b) E acc) ≤ ltfBits acc + b := by
  have hcomb : ∀ u v : ℤ, u.natAbs.size + 1 ≤ b → v.natAbs.size + 1 ≤ ltfBits acc →
      (u + ((2 ^ b : ℕ) : ℤ) * v).natAbs.size + 1 ≤ ltfBits acc + b := fun u v hu hv => by
    have hu_lt : u.natAbs < 2 ^ b :=
      (Nat.lt_size_self u.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hv_lt : v.natAbs < 2 ^ (ltfBits acc - 1) :=
      (Nat.lt_size_self v.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have htri := (Int.natAbs_add_le u (((2 ^ b : ℕ) : ℤ) * v)).trans_eq (by
      rw [Int.natAbs_mul, Int.natAbs_natCast])
    have hmul : 2 ^ b * v.natAbs + 2 ^ b ≤ 2 ^ b * 2 ^ (ltfBits acc - 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hv_lt
    have hsz : (u + ((2 ^ b : ℕ) : ℤ) * v).natAbs.size ≤ b + (ltfBits acc - 1) :=
      Nat.size_le.mpr (by rw [pow_add]; omega)
    have hacc1 : 1 ≤ ltfBits acc := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
    omega
  refine max_le (hcomb _ _ ((le_max_left _ _).trans hE) (le_max_left _ _))
    (listMax_le fun w hw => ?_)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  exact hcomb _ _ ((natAbs_getD_size_succ_le_ltfBits E i).trans hE)
    (natAbs_getD_size_succ_le_ltfBits acc i)

/-- Polynomial-time computability of `combineEthrStep`. -/
@[fun_prop]
theorem computableInPolyTime_combineEthrStep :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) => combineEthrStep q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)) encIntLTFCode := by
  let encQ := encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)
  have hB : ComputableInPolyTime (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) => (q.1.2 : ℤ))
      encQ encIntBin := intBin_natCast.comp (by polytime)
  have hthr : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) =>
        q.2.1.threshold + (q.1.2 : ℤ) * q.2.2.threshold)
      encQ encIntBin := by
    have _ := hB
    polytime
  have hw_i : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (IntLTFCode × IntLTFCode)) × ℕ =>
        r.1.2.1.weights.getD r.2 0 + (r.1.1.2 : ℤ) * r.1.2.2.weights.getD r.2 0)
      (encProd encQ encUnary) encIntBin := by
    have _ := hB.comp (ComputableInPolyTime.fst encQ encUnary)
    have _ := ComputableInPolyTime.listGetDWithInput (by polytime : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (IntLTFCode × IntLTFCode)) × ℕ => r.1.2.1.weights)
      (encProd encQ encUnary) (encList encIntBin)) (ComputableInPolyTime.snd encQ encUnary) (0 : ℤ)
    have _ := ComputableInPolyTime.listGetDWithInput (by polytime : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (IntLTFCode × IntLTFCode)) × ℕ => r.1.2.2.weights)
      (encProd encQ encUnary) (encList encIntBin)) (ComputableInPolyTime.snd encQ encUnary) (0 : ℤ)
    polytime
  have _ := ComputableInPolyTime.mapWithInput (encIn := encQ)
    (f := fun q i => q.2.1.weights.getD i 0 + (q.1.2 : ℤ) * q.2.2.weights.getD i 0)
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) => q.1.1) encQ encUnary)) hw_i
  have _ := hthr
  unfold combineEthrStep
  polytime

/-- Exactness of `andEthrToEthr n gs` (a step of Lemma 3.4 Item 1): computes the conjunction of
`gs`. -/
theorem evalIntETHRCode_andEthrToEthr (n : ℕ) (gs : List IntLTFCode) (x : Fin n → Bool) :
    evalIntETHRCode n (andEthrToEthr n gs) x = gs.all (fun g => evalIntETHRCode n g x) :=
  evalIntETHRCode_combineEthrWithBase n (andEthrBase n gs) gs
    (fun g hg => by have := le_listMax (f := ltfAbsSum n) hg; unfold andEthrBase; omega) x

private theorem natAbs_combineEthrWithBase_le (n B : ℕ) (gs : List IntLTFCode)
    (hB : ∀ g ∈ gs, ltfAbsSum n g < B) :
    (combineEthrWithBase n B gs).threshold.natAbs ≤ B ^ gs.length ∧
    ∀ w ∈ (combineEthrWithBase n B gs).weights, w.natAbs ≤ B ^ gs.length := by
  have hfold : ∀ (l : List IntLTFCode) (f : IntLTFCode → ℤ), (∀ g ∈ l, (f g).natAbs < B) →
      (l.foldr (fun g acc => f g + (B : ℤ) * acc) 0).natAbs < B ^ l.length := by
    intro l f hf
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.foldr_cons, List.length_cons, pow_succ']
      have h1 := hf g List.mem_cons_self
      have h2 := ih fun h hh => hf h (List.mem_cons_of_mem g hh)
      have h3 := Int.natAbs_add_le (f g) ((B : ℤ) * l.foldr (fun g acc => f g + (B : ℤ) * acc) 0)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
      nlinarith
  refine ⟨(hfold gs (fun g => g.threshold) fun g hg =>
      (Nat.le_add_right _ _).trans_lt (hB g hg)).le, fun w hw => ?_⟩
  simp only [combineEthrWithBase, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact (hfold gs (fun g => g.weights.getD i 0) fun g hg =>
    (natAbs_weight_getD_le_ltfAbsSum hi g).trans_lt (hB g hg)).le

private theorem ltfBits_andEthrToEthr_le (n : ℕ) (gs : List IntLTFCode) :
    ltfBits (andEthrToEthr n gs) ≤ gs.length * (andEthrBase n gs).size + 2 := by
  have hB : ∀ g ∈ gs, ltfAbsSum n g < andEthrBase n gs := fun g hg => by
    have := le_listMax (f := ltfAbsSum n) hg
    unfold andEthrBase
    omega
  obtain ⟨ht, hw⟩ := natAbs_combineEthrWithBase_le n (andEthrBase n gs) gs hB
  have hsz : ∀ z : ℤ, z.natAbs ≤ (andEthrBase n gs) ^ gs.length →
      z.natAbs.size + 1 ≤ gs.length * (andEthrBase n gs).size + 2 := fun z hz => by
    have := (Nat.size_le_size hz).trans (Nat.size_pow_le (andEthrBase n gs) gs.length)
    omega
  exact max_le (hsz _ ht) (listMax_le fun w hwm => hsz w (hw w hwm))

/-- Polynomial-time computability of `ltfAbsSum`. -/
@[fun_prop]
theorem computableInPolyTime_ltfAbsSum :
    ComputableInPolyTime (fun p : ℕ × IntLTFCode => ltfAbsSum p.1 p.2)
      (encProd encUnary encIntLTFCode) encNat := by
  let encP := encProd encUnary encIntLTFCode
  have hrange : ComputableInPolyTime (fun p : ℕ × IntLTFCode => List.range p.1)
      encP (encList encNat) :=
    ComputableInPolyTime.range_binary' (ComputableInPolyTime.fst _ _)
  have hget : ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × ℕ => (q.1.2.weights.getD q.2 0).natAbs)
      (encProd encP encNat) encNat :=
    intBin_natAbs.comp (by
      simpa only [List.getD_eq_getElem?_getD] using
        optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
          (by polytime) (ComputableInPolyTime.snd encP encNat))
          (const (encOut := encIntBin) (0 : ℤ)))
  have hsum : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => ((List.range p.1).map fun i => (p.2.weights.getD i 0).natAbs).sum)
      encP encNat :=
    binary_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP) hrange hget)
  have _ := hsum
  unfold ltfAbsSum
  polytime

/-- Binary-tape encoding for an ambient input arity in unary (`encUnary`) paired via `encProd` with
a length-prefixed binary list (`encList encIntLTFCode`) of integer-weight threshold gates (each
gate's weights and threshold encoded in sign-magnitude binary `encIntBin`). -/
abbrev encArityIntLTFList : (ℕ × List IntLTFCode) ↪ List Bool :=
  encProd encUnary (encList encIntLTFCode)

/-- Exponential encoded-length upper bound on `ltfAbsSum n g` for any `g` in a list of gates. -/
theorem ltfAbsSum_lt_two_pow_enc (n : ℕ) (gs : List IntLTFCode) {g : IntLTFCode} (hg : g ∈ gs) :
    ltfAbsSum n g < 2 ^ (encArityIntLTFList (n, gs)).length := by
  have hlen_g := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) gs g hg
  have hlen_in : n + (encIntLTFCode g).length ≤ (encArityIntLTFList (n, gs)).length := by
    enc_len [encArityIntLTFList]
  have hgw : (encList encIntBin g.weights).length ≤ (encIntLTFCode g).length ∧
      (encIntBin g.threshold).length ≤ (encIntLTFCode g).length := by
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
    dsimp only
    omega
  have hlt_thr : g.threshold.natAbs < 2 ^ (encIntLTFCode g).length := by
    have h1 := hgw.2
    rw [length_encIntBin] at h1
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt_w : ∀ j < n, (g.weights.getD j 0).natAbs < 2 ^ (encIntLTFCode g).length := fun j _ => by
    by_cases hj : j < g.weights.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
        (encL := encList encIntBin) g.weights _ (List.getElem_mem hj)
      rw [length_encIntBin] at h1
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        Option.getD_none]
      exact Nat.two_pow_pos _
  have hs : ((List.range n).map fun j => (g.weights.getD j 0).natAbs).sum ≤
      n * 2 ^ (encIntLTFCode g).length := calc
    _ ≤ ((List.range n).map fun _ => 2 ^ (encIntLTFCode g).length).sum :=
          List.sum_le_sum fun j hj => (hlt_w j (List.mem_range.mp hj)).le
    _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hlt : ltfAbsSum n g < (n + 1) * 2 ^ (encIntLTFCode g).length := by
    unfold ltfAbsSum; nlinarith
  exact hlt.trans_le ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt n.lt_two_pow_self)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hlen_in))

private theorem size_andEthrBase_le (n : ℕ) (gs : List IntLTFCode) :
    (andEthrBase n gs).size ≤ (encArityIntLTFList (n, gs)).length + 2 := by
  have hmax : listMax (ltfAbsSum n) gs ≤ 2 ^ (encArityIntLTFList (n, gs)).length - 1 :=
    listMax_le fun g hg => Nat.le_sub_one_of_lt (ltfAbsSum_lt_two_pow_enc n gs hg)
  have hpos : 0 < 2 ^ (encArityIntLTFList (n, gs)).length := Nat.two_pow_pos _
  exact Nat.size_le.mpr (by unfold andEthrBase; rw [pow_succ, pow_succ]; omega)

/-- Polynomial-time computability of `andEthrBase`. -/
@[fun_prop]
theorem computableInPolyTime_andEthrBase :
    ComputableInPolyTime (fun p : ℕ × List IntLTFCode => andEthrBase p.1 p.2)
      encArityIntLTFList encNat := by
  let encIn := encProd encUnary (encList encIntLTFCode)
  have hms := ComputableInPolyTime.mapWithInput (encIn := encIn)
    (f := fun p g => ltfAbsSum p.1 g) (ComputableInPolyTime.snd _ _) (by polytime)
  have hmaxStep : ComputableInPolyTime (fun q : (Unit × ℕ) × ℕ => max q.1.2 q.2)
      (encProd (encProd encUnit encNat) encNat) encNat :=
    (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime
        (fun q : (Unit × ℕ) × ℕ => decide (q.1.2 ≤ q.2)) _ encBool)
      (ComputableInPolyTime.snd (encProd encUnit encNat) encNat)
      ((ComputableInPolyTime.snd encUnit encNat).comp
        (ComputableInPolyTime.fst (encProd encUnit encNat) encNat))).of_enc_eq fun q =>
        congrArg encNat (by by_cases h : q.1.2 ≤ q.2 <;> simp [h, le_of_not_ge])
  have hmax : ComputableInPolyTime (fun p : ℕ × List IntLTFCode => listMax (ltfAbsSum p.1) p.2)
      encIn encNat := (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encUnit)
    (encA := encNat) (encB := encNat) (encL := encList encNat)
    (par := fun _ => ()) (list := fun p => p.2.map (ltfAbsSum p.1)) (init := fun _ => 0)
    (step := fun _ acc a => max acc a) (by polytime) hms (const (encOut := encNat) 0) hmaxStep
    (invariant := fun p _ acc => acc.size ≤ (encIn p).length)
    (fun _ => by simp)
    (fun p _ acc a hpre hacc => by
      rcases le_total acc a with h | h
      · rw [max_eq_right h]
        have ha : a ∈ p.2.map (ltfAbsSum p.1) := hpre.subset (by simp)
        obtain ⟨g, hg, hga⟩ := List.mem_map.mp ha
        exact hga ▸ Nat.size_le.mpr (ltfAbsSum_lt_two_pow_enc p.1 p.2 hg)
      · rwa [max_eq_left h])
    (size := fun p => (encIn p).length) (by growth_poly)
    (fun _ _ _ _ hinv => by rw [length_encNat_eq_size]; exact hinv)).1.of_enc_eq fun p =>
      congrArg encNat (by simp [List.foldl_map, foldl_max_eq_listMax])
  have _ := hmax
  unfold andEthrBase
  polytime

private theorem computableInPolyTime_hornerEthr {α : Type} {encA : α ↪ List Bool}
    (proj : α → ℕ × List IntLTFCode)
    (hproj : ComputableInPolyTime proj encA encArityIntLTFList)
    (val : α → IntLTFCode → ℤ)
    (hval : ComputableInPolyTime (fun q : α × IntLTFCode => val q.1 q.2)
      (encProd encA encIntLTFCode) encIntBin)
    (hval_lt : ∀ a, ∀ g ∈ (proj a).2, (val a g).natAbs < andEthrBase (proj a).1 (proj a).2) :
    ComputableInPolyTime (fun a => (proj a).2.foldr
      (fun g acc => val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc) 0)
      encA encIntBin := by
  have hstep : ComputableInPolyTime
      (fun q : (α × ℤ) × IntLTFCode =>
        val q.1.1 q.2 + (andEthrBase (proj q.1.1).1 (proj q.1.1).2 : ℤ) * q.1.2)
      (encProd (encProd encA encIntBin) encIntLTFCode) encIntBin := by
    have _ : ComputableInPolyTime (fun q : (α × ℤ) × IntLTFCode => val q.1.1 q.2)
        (encProd (encProd encA encIntBin) encIntLTFCode) encIntBin :=
      hval.comp (((ComputableInPolyTime.fst encA encIntBin).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have _ : ComputableInPolyTime (fun q : (α × ℤ) × IntLTFCode => proj q.1.1)
        (encProd (encProd encA encIntBin) encIntLTFCode) encArityIntLTFList :=
      hproj.comp ((ComputableInPolyTime.fst encA encIntBin).comp (ComputableInPolyTime.fst _ _))
    polytime
  have _ := hproj.polyBounded_length
  have hfold := (ComputableInPolyTime.foldlWith_spec (encIn := encA) (encP := encA)
    (encA := encIntLTFCode) (encB := encIntBin) (encL := encList encIntLTFCode)
    (par := id) (list := fun a => (proj a).2.reverse) (init := fun _ => (0 : ℤ))
    (step := fun a acc g => val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc)
    id' (ComputableInPolyTime.listReverseWithInput ((ComputableInPolyTime.snd _ _).comp hproj))
    (const (encOut := encIntBin) (0 : ℤ)) hstep
    (invariant := fun a consumed acc =>
      acc.natAbs < (andEthrBase (proj a).1 (proj a).2) ^ consumed.length)
    (fun _ => by simp)
    (fun a consumed acc g hpre hacc => by
      have hg : g ∈ (proj a).2 := List.mem_reverse.mp (hpre.subset (by simp))
      have h3 := Int.natAbs_add_le (val a g) ((andEthrBase (proj a).1 (proj a).2 : ℤ) * acc)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
      rw [List.length_append, List.length_singleton, pow_succ']
      dsimp only [id_eq]
      nlinarith [hval_lt a g hg, hacc])
    (size := fun a => (encArityIntLTFList (proj a)).length *
      ((encArityIntLTFList (proj a)).length + 2) + 2)
    (by growth_poly)
    (fun a consumed acc hpre hinv => by
      rw [length_encIntBin]
      have hlen : (proj a).2.length ≤ (encArityIntLTFList (proj a)).length :=
        (length_le_length_encList encIntLTFCode _).trans (by enc_len [encArityIntLTFList])
      have htl : consumed.length ≤ (encArityIntLTFList (proj a)).length :=
        (by simpa using hpre.length_le : consumed.length ≤ (proj a).2.length).trans hlen
      have hsz := (Nat.size_le_size hinv.le).trans (Nat.size_pow_le _ _)
      have hmul := Nat.mul_le_mul htl (size_andEthrBase_le (proj a).1 (proj a).2)
      rw [Prod.mk.eta] at hmul
      omega)).1
  exact hfold.of_enc_eq fun a => congrArg encIntBin (by rw [← List.foldl_reverse]; rfl)

/-- Polynomial-time computability of `andEthrToEthr` (a step of Lemma 3.4 Item 1). -/
@[fun_prop]
theorem computableInPolyTime_andEthrToEthr :
    ComputableInPolyTime (fun p : ℕ × List IntLTFCode => andEthrToEthr p.1 p.2)
      encArityIntLTFList encIntLTFCode := by
  let encIn := encProd encUnary (encList encIntLTFCode)
  have hthr : ComputableInPolyTime
      (fun p : ℕ × List IntLTFCode => (andEthrToEthr p.1 p.2).threshold) encIn encIntBin :=
    (computableInPolyTime_hornerEthr id id' (fun _ g => g.threshold) (by polytime)
      fun p g hg => by
        have h1 : g.threshold.natAbs ≤ ltfAbsSum p.1 g := Nat.le_add_right _ _
        have h2 := le_listMax (f := ltfAbsSum p.1) hg
        dsimp only [id] at h2 ⊢
        unfold andEthrBase
        omega).of_enc_eq fun _ => rfl
  have hget : ComputableInPolyTime
      (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode =>
        if r.1.2 < r.1.1.1 then r.2.weights.getD r.1.2 0 else 0)
      (encProd (encProd encIn encUnary) encIntLTFCode) encIntBin :=
    (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode =>
        decide (r.1.2 < r.1.1.1)) _ encBool)
      (ComputableInPolyTime.listGetDWithInput
        (by polytime : ComputableInPolyTime (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode =>
          r.2.weights) (encProd (encProd encIn encUnary) encIntLTFCode) (encList encIntBin))
        (by polytime : ComputableInPolyTime (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode =>
          r.1.2) (encProd (encProd encIn encUnary) encIntLTFCode) encUnary) (0 : ℤ))
      (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun r =>
        congrArg encIntBin (by by_cases h : r.1.2 < r.1.1.1 <;> simp [h])
  have hw_i := computableInPolyTime_hornerEthr (fun q : (ℕ × List IntLTFCode) × ℕ => q.1)
    (ComputableInPolyTime.fst encIn encUnary)
    (fun q g => if q.2 < q.1.1 then g.weights.getD q.2 0 else 0) hget fun q g hg => by
      split_ifs with hi
      · have h1 := natAbs_weight_getD_le_ltfAbsSum hi g
        have h2 := le_listMax (f := ltfAbsSum q.1.1) hg
        unfold andEthrBase
        omega
      · unfold andEthrBase
        simp
  have hwts : ComputableInPolyTime
      (fun p : ℕ × List IntLTFCode => (andEthrToEthr p.1 p.2).weights)
      encIn (encList encIntBin) :=
    (ComputableInPolyTime.mapWithInput (encIn := encIn)
      (f := fun p i => p.2.foldr (fun g acc =>
        (if i < p.1 then g.weights.getD i 0 else 0) + (andEthrBase p.1 p.2 : ℤ) * acc) 0)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)) hw_i).of_enc_eq fun p =>
      congrArg (encList encIntBin) (by
        unfold andEthrToEthr combineEthrWithBase
        refine List.map_congr_left fun i hi => ?_
        have him : i < p.1 := List.mem_range.mp hi
        simp [him])
  have _ := hwts
  have _ := hthr
  exact (ComputableInPolyTime.of_enc_eq (f := fun p : ℕ × List IntLTFCode =>
    (⟨(andEthrToEthr p.1 p.2).weights, (andEthrToEthr p.1 p.2).threshold⟩ : IntLTFCode))
    (by polytime) fun _ => rfl)

/-! ### 2. Lemma 3.4 Item 2: `THR ⊆ DOR ∘ ETHR` (`thrToDorEthr`) -/

/-- Dyadic quotient of an `IntLTFCode`: divides weights and threshold by `2 ^ b` (`Int.ediv`). -/
@[expose] def dyadicQuotLTF (L : IntLTFCode) (b : ℕ) : IntLTFCode :=
  ⟨L.weights.map fun w => w / (2 : ℤ) ^ b, L.threshold / (2 : ℤ) ^ b⟩

/-- Shift the threshold of an `ETHR` gate by `δ`: tests `∑ w_i x_i - t = δ`. -/
@[expose] def ethrShiftThr (L : IntLTFCode) (δ : ℤ) : IntLTFCode :=
  ⟨L.weights, L.threshold + δ⟩

/-- Intermediate step after [ChenTalWang2026] (Lemma 3.4 Item 2): convert an `IntLTFCode` on `n`
inputs into a disjoint OR of `2 + ltfBits L * (n + 1) * (n + 2)` `ETHR` gates via dyadic
quotients. -/
@[expose] def thrToDorEthr (n : ℕ) (L : IntLTFCode) : List IntLTFCode :=
  [ethrShiftThr L 0, ethrShiftThr L 1] ++
  (List.range (ltfBits L)).flatMap fun b : ℕ =>
    let Lb := dyadicQuotLTF L b
    let Lb1 := dyadicQuotLTF L (b + 1)
    (List.range (n + 1)).flatMap fun uOff : ℕ =>
      (List.range (n + 2)).map fun vOff : ℕ =>
        andEthrToEthr n
          [ethrShiftThr Lb ((uOff : ℤ) + 2), ethrShiftThr Lb1 ((vOff : ℤ) - (n : ℤ))]

@[simp, scoped grind =]
theorem length_thrToDorEthr (n : ℕ) (L : IntLTFCode) :
    (thrToDorEthr n L).length = 2 + ltfBits L * ((n + 1) * (n + 2)) := by
  simp [thrToDorEthr, List.length_flatMap, List.map_const', List.sum_replicate]
  omega

private def dyadicQuotMargin (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) (b : ℕ) : ℤ :=
  (∑ i : Fin n, if x i then (dyadicQuotLTF L b).weights.getD i.val 0 else 0) -
    (dyadicQuotLTF L b).threshold

private theorem dyadicQuotMargin_bounds (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    (∀ b, -1 ≤ dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) ∧
      dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) ≤ (n : ℤ)) ∧
    dyadicQuotMargin n L x (ltfBits L) ≤ 1 := by
  constructor
  · intro b
    have hdiv : ∀ z : ℤ, z / (2 : ℤ) ^ (b + 1) = (z / (2 : ℤ) ^ b) / 2 := fun z => by
      have h2b : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      have h2b1 : (0 : ℤ) < (2 : ℤ) ^ (b + 1) := by positivity
      have h1 := Int.emod_add_mul_ediv z ((2 : ℤ) ^ b)
      have h1lo := Int.emod_nonneg z h2b.ne'
      have h1hi := Int.emod_lt_of_pos z h2b
      have h2 := Int.emod_add_mul_ediv (z / (2 : ℤ) ^ b) 2
      have h2lo := Int.emod_nonneg (z / (2 : ℤ) ^ b) (by decide : (2 : ℤ) ≠ 0)
      have h2hi := Int.emod_lt_of_pos (z / (2 : ℤ) ^ b) (by decide : (0 : ℤ) < 2)
      have hpow : (2 : ℤ) ^ (b + 1) = (2 : ℤ) ^ b * 2 := pow_succ _ _
      have hge : (z / (2 : ℤ) ^ b) / 2 ≤ z / (2 : ℤ) ^ (b + 1) :=
        (Int.le_ediv_iff_mul_le h2b1).mpr (by rw [hpow]; nlinarith)
      have hlt : z / (2 : ℤ) ^ (b + 1) < (z / (2 : ℤ) ^ b) / 2 + 1 :=
        (Int.ediv_lt_iff_lt_mul h2b1).mpr (by rw [hpow]; nlinarith)
      omega
    have hmod : ∀ z : ℤ, 0 ≤ z / (2 : ℤ) ^ b - 2 * (z / (2 : ℤ) ^ (b + 1)) ∧
        z / (2 : ℤ) ^ b - 2 * (z / (2 : ℤ) ^ (b + 1)) ≤ 1 := fun z => by
      rw [hdiv]
      have := Int.emod_add_mul_ediv (z / (2 : ℤ) ^ b) 2
      have := Int.emod_nonneg (z / (2 : ℤ) ^ b) (by decide : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (z / (2 : ℤ) ^ b) (by decide : (0 : ℤ) < 2)
      omega
    have hget : ∀ (k : ℕ) (i : Fin n),
        (dyadicQuotLTF L k).weights.getD i.val 0 = (L.weights.getD i.val 0) / (2 : ℤ) ^ k :=
      fun k i => by
        simp only [dyadicQuotLTF, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases L.weights[i.val]? <;> simp
    have hdiff : dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) =
        (∑ i : Fin n, if x i then
            (L.weights.getD i.val 0) / (2 : ℤ) ^ b -
              2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
          else 0) - (L.threshold / (2 : ℤ) ^ b - 2 * (L.threshold / (2 : ℤ) ^ (b + 1))) := by
      have hsum_sub :
          (∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b else 0) -
          2 * (∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1) else 0) =
          ∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b -
            2 * (L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1)) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp
      simp only [dyadicQuotMargin, hget]
      change _ - L.threshold / (2 : ℤ) ^ b - 2 * (_ - L.threshold / (2 : ℤ) ^ (b + 1)) = _
      linarith
    have hs_ge : 0 ≤ ∑ i : Fin n, if x i then
        (L.weights.getD i.val 0) / (2 : ℤ) ^ b - 2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
      else 0 := Finset.sum_nonneg fun i _ => by
        cases x i
        · simp
        · simp only [↓reduceIte]
          exact (hmod (L.weights.getD i.val 0)).1
    have hs_le : (∑ i : Fin n, if x i then
        (L.weights.getD i.val 0) / (2 : ℤ) ^ b - 2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
      else 0) ≤ (n : ℤ) :=
      (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => by
        cases x i
        · simp
        · simp only [↓reduceIte]
          exact (hmod (L.weights.getD i.val 0)).2).trans (by simp)
    have ⟨ht1, ht2⟩ := hmod L.threshold
    omega
  · have hdiv_le : ∀ z : ℤ, z.natAbs < 2 ^ ltfBits L →
        -1 ≤ z / (2 : ℤ) ^ ltfBits L ∧ z / (2 : ℤ) ^ ltfBits L ≤ 0 := fun z hz => by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ ltfBits L := by positivity
      have hzZ : -((2 : ℤ) ^ ltfBits L) < z ∧ z < (2 : ℤ) ^ ltfBits L :=
        abs_lt.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hz)
      exact ⟨(Int.le_ediv_iff_mul_le h2p).mpr (by linarith),
        Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul h2p).mpr (by linarith))⟩
    have hs0 : (∑ i : Fin n,
        if x i then (dyadicQuotLTF L (ltfBits L)).weights.getD i.val 0 else 0) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        cases x i
        · simp
        · simp only [↓reduceIte, dyadicQuotLTF, List.getD_eq_getElem?_getD, List.getElem?_map]
          have h1 := (hdiv_le (L.weights.getD i.val 0)
            (natAbs_getD_lt_two_pow_ltfBits L i.val)).2
          cases h : L.weights[i.val]? with
          | none => simp
          | some v =>
            simp only [List.getD_eq_getElem?_getD, h, Option.getD_some] at h1
            simpa using h1
    have ht1 := (hdiv_le L.threshold (natAbs_threshold_lt_two_pow_ltfBits L)).1
    dsimp only [dyadicQuotMargin, dyadicQuotLTF] at *
    omega

private theorem countP_thrToDorEthr_block (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) (b : ℕ) :
    (((List.range (n + 1)).flatMap fun uOff : ℕ =>
      (List.range (n + 2)).map fun vOff : ℕ =>
        andEthrToEthr n
          [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]).countP
      fun g => evalIntETHRCode n g x) =
    if 2 ≤ dyadicQuotMargin n L x b ∧ dyadicQuotMargin n L x (b + 1) ≤ 1 then 1 else 0 := by
  let Q := dyadicQuotMargin n L x
  have hQstep : -1 ≤ Q b - 2 * Q (b + 1) ∧ Q b - 2 * Q (b + 1) ≤ (n : ℤ) :=
    (dyadicQuotMargin_bounds n L x).1 b
  have hev (uOff vOff : ℕ) :
      evalIntETHRCode n (andEthrToEthr n
        [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
         ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]) x =
      (decide (Q b = (uOff : ℤ) + 2) && decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ))) := by
    rw [evalIntETHRCode_andEthrToEthr]
    simp only [List.all_cons, List.all_nil, Bool.and_true, evalIntETHRCode, ethrShiftThr]
    congr 1 <;> rw [decide_eq_decide] <;> dsimp only [Q, dyadicQuotMargin] <;> omega
  have hrange_eq (N : ℕ) (k c : ℤ) :
      ((List.range N).countP fun j : ℕ => decide (k = (j : ℤ) + c)) =
        if c ≤ k ∧ k < (N : ℤ) + c then 1 else 0 := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    split_ifs with h
    · exact Finset.card_eq_one.mpr ⟨(k - c).toNat, by ext j; simp; omega⟩
    · exact Finset.card_eq_zero.mpr (by ext j; simp; omega)
  rw [List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map, hev, List.sum_map_range_eq_sum_range]
  have hinner (uOff : ℕ) :
      ((List.range (n + 2)).countP fun vOff : ℕ =>
        decide (Q b = (uOff : ℤ) + 2) && decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ))) =
      if Q b = (uOff : ℤ) + 2 ∧ -(n : ℤ) ≤ Q (b + 1) ∧ Q (b + 1) ≤ 1 then 1 else 0 := by
    by_cases hu : Q b = (uOff : ℤ) + 2
    · simp only [hu, decide_true, Bool.true_and, true_and]
      have h1 := hrange_eq (n + 2) (Q (b + 1)) (-(n : ℤ))
      simp only [← sub_eq_add_neg] at h1
      exact h1.trans (if_congr (by omega) rfl rfl)
    · simp [hu]
  simp_rw [hinner]
  change (∑ uOff ∈ Finset.range (n + 1), _) = if 2 ≤ Q b ∧ Q (b + 1) ≤ 1 then 1 else 0
  split_ifs with hcond
  · exact (Finset.sum_eq_single (Q b - 2).toNat (fun _ _ hne => ite_eq_right (by omega))
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim)).trans
      (ite_eq_left ⟨by omega, by omega, hcond.2⟩)
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hc => hcond ⟨by omega, hc.2.2⟩

/-- Exactness & disjointness of `thrToDorEthr` (a step of Lemma 3.4 Item 2): on every
`x ∈ {0, 1}^n`, the number of accepting `ETHR` gates in `thrToDorEthr n L` equals
`(evalIntLTFCode n L x).toNat` (at most one accepts). -/
theorem countP_evalIntETHRCode_thrToDorEthr (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    ((thrToDorEthr n L).countP fun g => evalIntETHRCode n g x) =
      (evalIntLTFCode n L x).toNat := by
  let Q := dyadicQuotMargin n L x
  obtain ⟨hQstep, hQW⟩ := dyadicQuotMargin_bounds n L x
  have hQ0 : Q 0 = (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold := by
    simp only [Q, dyadicQuotMargin, dyadicQuotLTF, pow_zero, Int.ediv_one, List.map_id']
  have hmono : ∀ {a b}, a ≤ b → 2 ≤ Q b → 2 ≤ Q a := fun hab => by
    induction hab with
    | refl => exact id
    | @step k _ ih =>
      exact fun h => ih (by
        have := (hQstep k).1
        rw [Nat.succ_eq_add_one] at h
        dsimp only [Q] at *
        omega)
  rw [thrToDorEthr, List.countP_append, List.countP_flatMap]
  simp only [Function.comp_def, countP_thrToDorEthr_block, List.sum_map_range_eq_sum_range]
  have hhead : ([ethrShiftThr L 0, ethrShiftThr L 1].countP fun g => evalIntETHRCode n g x) =
      (if Q 0 = 0 then 1 else 0) + (if Q 0 = 1 then 1 else 0) := by
    simp only [List.countP_cons, List.countP_nil, evalIntETHRCode, ethrShiftThr, zero_add,
      add_zero, decide_eq_true_eq]
    rw [add_comm]
    congr 1 <;> exact if_congr (by omega) rfl rfl
  have hdec : (evalIntLTFCode n L x).toNat = if 0 ≤ Q 0 then 1 else 0 := by
    rw [evalIntLTFCode]
    split_ifs with h
    · rw [decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false (by omega)]; rfl
  rw [hhead, hdec]
  change (if Q 0 = 0 then 1 else 0) + (if Q 0 = 1 then 1 else 0) +
      ∑ b ∈ Finset.range (ltfBits L), (if 2 ≤ Q b ∧ Q (b + 1) ≤ 1 then 1 else 0) =
    if 0 ≤ Q 0 then 1 else 0
  by_cases h2 : Q 0 < 2
  · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun hc => by
      have := hmono (Nat.zero_le b) hc.1; omega]
    split_ifs <;> omega
  · have hex : ∃ b < ltfBits L, 2 ≤ Q b ∧ Q (b + 1) ≤ 1 := by
      by_contra hall
      push Not at hall
      have hall2 : ∀ k ≤ ltfBits L, 2 ≤ Q k := fun k => by
        induction k with
        | zero => intro _; omega
        | succ k ih => intro hk; have := hall k (by omega) (ih (by omega)); omega
      have := hall2 (ltfBits L) le_rfl
      have : Q (ltfBits L) ≤ 1 := hQW
      omega
    obtain ⟨b0, hb0_lt, hb0_ge, hb0_le⟩ := hex
    rw [Finset.sum_eq_single b0 (fun b _ hne => ite_eq_right fun ⟨hge, hle⟩ => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono (show b + 1 ≤ b0 by omega) hb0_ge
          omega
        · have := hmono (show b0 + 1 ≤ b by omega) hge
          omega)
      (fun h => (h (Finset.mem_range.mpr hb0_lt)).elim)]
    simp [hb0_ge, hb0_le, show 0 ≤ Q 0 by omega, show Q 0 ≠ 0 by omega, show Q 0 ≠ 1 by omega]

/-- Uniform weight bit-width bound on every `ETHR` gate in `thrToDorEthr n L`. -/
theorem ltfBits_thrToDorEthr_le (n : ℕ) (L : IntLTFCode) {g : IntLTFCode}
    (hg : g ∈ thrToDorEthr n L) :
    ltfBits g ≤ 2 * ltfBits L + 2 * (n + 4).size + 16 := by
  have hshift_bits (M : IntLTFCode) (δ : ℤ) :
      ltfBits (ethrShiftThr M δ) ≤ max (ltfBits M) δ.natAbs.size + 2 := by
    have ht := (Nat.size_le_size (Int.natAbs_add_le M.threshold δ)).trans (Nat.size_add_le_max _ _)
    have h1 : M.threshold.natAbs.size + 1 ≤ ltfBits M := le_max_left _ _
    have h2 : listMax (fun w : ℤ => w.natAbs.size + 1) M.weights ≤ ltfBits M := le_max_right _ _
    exact max_le (by dsimp only [ethrShiftThr]; omega) (h2.trans (by omega))
  have hdiv_bits (b : ℕ) : ltfBits (dyadicQuotLTF L b) ≤ ltfBits L + 1 := by
    have hsz_le (z : ℤ) : (z / (2 : ℤ) ^ b).natAbs.size ≤ z.natAbs.size + 1 := by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast Nat.one_le_two_pow
      have h1 : -((z.natAbs : ℤ) + 1) ≤ z / (2 : ℤ) ^ b := (Int.le_ediv_iff_mul_le h2p).mpr (by
        have := neg_le_of_abs_le (show |z| ≤ (z.natAbs : ℤ) by rw [Int.abs_eq_natAbs]); nlinarith)
      have h2 : z / (2 : ℤ) ^ b ≤ (z.natAbs : ℤ) := Int.lt_add_one_iff.mp
        ((Int.ediv_lt_iff_lt_mul h2p).mpr (by
          have := le_of_abs_le (show |z| ≤ (z.natAbs : ℤ) by rw [Int.abs_eq_natAbs]); nlinarith))
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have := Nat.size_pos.mpr (Int.natAbs_pos.mpr hz)
        have := (Nat.size_le_size (show (z / (2 : ℤ) ^ b).natAbs ≤ z.natAbs + 1 by omega)).trans
          (Nat.size_add_le_max z.natAbs 1)
        have : (1 : ℕ).size = 1 := by decide
        omega
    refine max_le (by
        have := hsz_le L.threshold
        have : L.threshold.natAbs.size + 1 ≤ ltfBits L := le_max_left _ _
        dsimp only [dyadicQuotLTF]
        omega)
      (listMax_le fun w hw => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have := hsz_le v
        have : v.natAbs.size + 1 ≤ ltfBits L :=
          (le_listMax (f := fun u : ℤ => u.natAbs.size + 1) hv).trans (le_max_right _ _)
        omega)
  simp only [thrToDorEthr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with (rfl | rfl) | ⟨b, _, uOff, hu, vOff, hv, rfl⟩
  · have := hshift_bits L 0; simp at this; omega
  · have := hshift_bits L 1; simp at this; omega
  · refine (ltfBits_andEthrToEthr_le n _).trans ?_
    simp only [List.length_cons, List.length_nil]
    have habs (M : IntLTFCode) (δ : ℤ) (hM : ltfBits M ≤ ltfBits L + 1) (hδ : δ.natAbs ≤ n + 2) :
        ltfAbsSum n (ethrShiftThr M δ) < 2 * (n + 4) * 2 ^ (ltfBits L + 1) := by
      have h1 := (natAbs_threshold_lt_two_pow_ltfBits M).trans_le
        (Nat.pow_le_pow_right (by decide) hM)
      have h2 := Int.natAbs_add_le M.threshold δ
      have hs : ((List.range n).map fun i => (M.weights.getD i 0).natAbs).sum ≤
          n * 2 ^ (ltfBits L + 1) :=
        (List.sum_le_sum fun i _ => ((natAbs_getD_lt_two_pow_ltfBits M i).trans_le
          (Nat.pow_le_pow_right (by decide) hM)).le).trans (by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range])
      have : 1 ≤ 2 ^ (ltfBits L + 1) := Nat.one_le_two_pow
      unfold ltfAbsSum ethrShiftThr
      nlinarith
    have hmax_le : listMax (ltfAbsSum n)
        [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
         ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))] <
        2 * (n + 4) * 2 ^ (ltfBits L + 1) :=
      max_lt (habs _ _ (hdiv_bits b) (by omega))
        (max_lt (habs _ _ (hdiv_bits (b + 1)) (by omega)) (by positivity))
    have hbase_le : andEthrBase n [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
        ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))] ≤
        4 * (n + 4) * 2 ^ (ltfBits L + 2) := by
      have : 2 ^ (ltfBits L + 2) = 2 * 2 ^ (ltfBits L + 1) := by rw [pow_succ]; ring
      unfold andEthrBase
      nlinarith
    have hsz := (Nat.size_le_size hbase_le).trans
      (Nat.size_mul_le (4 * (n + 4)) (2 ^ (ltfBits L + 2)))
    have hsz1 : (4 * (n + 4)).size ≤ (n + 4).size + 3 :=
      (Nat.size_mul_le 4 (n + 4)).trans (by rw [show (4 : ℕ).size = 3 by decide]; omega)
    have hsz2 : (2 ^ (ltfBits L + 2)).size ≤ ltfBits L + 3 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega

@[local fun_prop]
private theorem computableInPolyTime_dyadicQuotLTF :
    ComputableInPolyTime (fun p : IntLTFCode × ℕ => dyadicQuotLTF p.1 p.2)
      (encProd encIntLTFCode encUnary) encIntLTFCode := by
  let encP := encProd encIntLTFCode encUnary
  have h2b : ComputableInPolyTime (fun p : IntLTFCode × ℕ => ((2 : ℤ) ^ p.2)) encP encIntBin :=
    (intBin_natCast.comp (binary_two_pow.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ =>
      rfl
  have hw := ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun p w => w / (2 : ℤ) ^ p.2)
    (by polytime : ComputableInPolyTime (fun p : IntLTFCode × ℕ => p.1.weights)
      encP (encList encIntBin))
    (intBin_div' (ComputableInPolyTime.snd encP encIntBin)
      (h2b.comp (ComputableInPolyTime.fst encP encIntBin)))
  have ht : ComputableInPolyTime (fun p : IntLTFCode × ℕ => p.1.threshold / (2 : ℤ) ^ p.2)
      encP encIntBin := intBin_div' (by polytime) h2b
  have _ := hw
  have _ := ht
  unfold dyadicQuotLTF
  polytime

/-- Polynomial-time computability of `thrToDorEthr` (a step of Lemma 3.4 Item 2). -/
@[fun_prop]
theorem computableInPolyTime_thrToDorEthr :
    ComputableInPolyTime (fun p : ℕ × IntLTFCode => thrToDorEthr p.1 p.2)
      (encProd encUnary encIntLTFCode) (encList encIntLTFCode) := by
  let encIn := encProd encUnary encIntLTFCode
  have _ : ComputableInPolyTime (fun q : IntLTFCode × ℤ => ethrShiftThr q.1 q.2)
      (encProd encIntLTFCode encIntBin) encIntLTFCode := by unfold ethrShiftThr; polytime
  let encB := encProd encIn encUnary
  let encBU := encProd encB encUnary
  let encBUV := encProd encBU encUnary
  have hcell : ComputableInPolyTime
      (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ =>
        andEthrToEthr q.1.1.1.1
          [ethrShiftThr (dyadicQuotLTF q.1.1.1.2 q.1.1.2) ((q.1.2 : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF q.1.1.1.2 (q.1.1.2 + 1)) ((q.2 : ℤ) - (q.1.1.1.1 : ℤ))])
      encBUV encIntLTFCode := by
    have _ : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => (q.1.2 : ℤ))
        encBUV encIntBin := intBin_natCast_unary.comp (by polytime)
    have _ : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => (q.2 : ℤ))
        encBUV encIntBin := intBin_natCast_unary.comp (by polytime)
    have _ : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => (q.1.1.1.1 : ℤ))
        encBUV encIntBin := intBin_natCast_unary.comp (by polytime)
    polytime
  have hinner := ComputableInPolyTime.mapWithInput (encIn := encBU)
    (f := fun q (v : ℕ) => andEthrToEthr q.1.1.1
      [ethrShiftThr (dyadicQuotLTF q.1.1.2 q.1.2) ((q.2 : ℤ) + 2),
       ethrShiftThr (dyadicQuotLTF q.1.1.2 (q.1.2 + 1)) ((v : ℤ) - (q.1.1.1 : ℤ))])
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × IntLTFCode) × ℕ) × ℕ => q.1.1.1 + 2) encBU encUnary)) hcell
  have hmid := ComputableInPolyTime.flatMapWithInput (encIn := encB)
    (f := fun q (u : ℕ) => (List.range (q.1.1 + 2)).map fun v : ℕ => andEthrToEthr q.1.1
      [ethrShiftThr (dyadicQuotLTF q.1.2 q.2) ((u : ℤ) + 2),
       ethrShiftThr (dyadicQuotLTF q.1.2 (q.2 + 1)) ((v : ℤ) - (q.1.1 : ℤ))])
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × ℕ => q.1.1 + 1) encB encUnary)) hinner
  have htail := ComputableInPolyTime.flatMapWithInput (encIn := encIn)
    (f := fun p b => (List.range (p.1 + 1)).flatMap fun u : ℕ =>
      (List.range (p.1 + 2)).map fun v : ℕ => andEthrToEthr p.1
        [ethrShiftThr (dyadicQuotLTF p.2 b) ((u : ℤ) + 2),
         ethrShiftThr (dyadicQuotLTF p.2 (b + 1)) ((v : ℤ) - (p.1 : ℤ))])
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => ltfBits p.2) encIn encUnary))
    (hmid.of_enc_eq fun _ => rfl)
  have _ := htail
  unfold thrToDorEthr
  polytime

/-! ### 3. Lemma 3.12: Computable parity-amplifying polynomial modulo `2 ^ ℓ` -/

/-- Explicit coefficient list `[c_0, …, c_{2ℓ - 1}]` modulo `2 ^ ℓ` of the odd-parity amplifier
`1 - Polynomial.parityAmplifier ℓ` (after [ChenTalWang2026], Lemma 3.12), obtained by reducing
`1 - Cslib.parityPolyCoeffs ℓ` modulo `2 ^ ℓ`. -/
@[expose] def parityAmpModTwoPow (ℓ : ℕ) : List ℕ :=
  let M := 2 ^ ℓ
  let pAmp := parityPolyCoeffs ℓ
  (List.range (2 * ℓ)).map fun k =>
    let z := (if k = 0 then (1 : ℤ) else 0) - pAmp.getD k 0
    if z < 0 then (M - z.natAbs % M) % M else z.natAbs % M

@[simp, scoped grind =]
theorem length_parityAmpModTwoPow (ℓ : ℕ) : (parityAmpModTwoPow ℓ).length = 2 * ℓ := by
  simp [parityAmpModTwoPow]

/-- Every coefficient in `parityAmpModTwoPow ℓ` is strictly less than `2 ^ ℓ`. -/
theorem mem_parityAmpModTwoPow_lt (ℓ : ℕ) {c : ℕ} (hc : c ∈ parityAmpModTwoPow ℓ) : c < 2 ^ ℓ := by
  simp only [parityAmpModTwoPow, List.mem_map, List.mem_range] at hc
  obtain ⟨k, _, rfl⟩ := hc
  split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos ℓ)

/-- Exactness of `parityAmpModTwoPow` (a step of Lemma 3.12): for `1 ≤ ℓ`, `parityAmpModTwoPow ℓ`
has zero constant term and evaluates modulo `2 ^ ℓ` to `y % 2` for every `y : ℕ`. -/
theorem eval_parityAmpModTwoPow_mod {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℕ) :
    (parityAmpModTwoPow ℓ).getD 0 0 = 0 ∧
    (∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k) % 2 ^ ℓ = y % 2 := by
  set M := 2 ^ ℓ
  have hM : 2 ≤ M := (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hℓ)
  have hcoeff (k : ℕ) : (parityPolyCoeffs ℓ).getD k 0 = (Polynomial.parityAmplifier ℓ).coeff k := by
    rw [← ofCoeffList_parityPolyCoeffs_eq_parityAmplifier, Polynomial.coeff_ofCoeffList]
  have hc0 : (Polynomial.parityAmplifier ℓ).coeff 0 = 1 := by
    have hev := _root_.map_dvd (Polynomial.evalRingHom (0 : ℤ))
      (Polynomial.X_pow_dvd_one_sub_parityAmplifier hℓ)
    simp [zero_pow (by omega : ℓ ≠ 0), ← Polynomial.coeff_zero_eq_eval_zero] at hev
    omega
  have hred (z : ℤ) : ((if z < 0 then (M - z.natAbs % M) % M else z.natAbs % M : ℕ) : ℤ) ≡
      z [ZMOD M] := by
    split_ifs with hz
    · have hmod := (Nat.mod_lt z.natAbs (by omega : 0 < M)).le
      have h1 : (((M - z.natAbs % M) % M : ℕ) : ℤ) ≡ -((z.natAbs : ℤ) % (M : ℤ)) [ZMOD M] := by
        rw [Int.ModEq, Int.natCast_emod, Int.emod_emod, Nat.cast_sub hmod,
          sub_eq_neg_add, Int.add_emod_right, Int.natCast_emod]
      have hzn : -(z.natAbs : ℤ) = z := by omega
      have h2 : -((z.natAbs : ℤ) % (M : ℤ)) ≡ -(z.natAbs : ℤ) [ZMOD M] :=
        (Int.mod_modEq (z.natAbs : ℤ) (M : ℤ)).neg
      rw [hzn] at h2
      exact h1.trans h2
    · have hzp : (z.natAbs : ℤ) = z := by omega
      rw [Int.ModEq, Int.natCast_emod, hzp, Int.emod_emod]
  have hzero0 : (parityAmpModTwoPow ℓ).getD 0 0 = 0 := by
    unfold parityAmpModTwoPow
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range, ↓reduceIte, hcoeff 0, hc0,
      sub_self, lt_self_iff_false, Int.natAbs_zero, Nat.zero_mod]
  have hdeg : (1 - Polynomial.parityAmplifier ℓ).natDegree < 2 * ℓ :=
    (Polynomial.natDegree_sub_le 1 _).trans_lt (max_lt (by simp; omega) <| by
      rw [Polynomial.parityAmplifier]
      have h1 : ((1 - Polynomial.X : Polynomial ℤ) ^ ℓ).natDegree ≤ ℓ :=
        (Polynomial.natDegree_pow_le ..).trans (by
          have : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
          nlinarith)
      have h2 : (Polynomial.parityKernel ℓ).natDegree ≤ ℓ - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le (Finset.range ℓ) _ fun j hj =>
          Polynomial.natDegree_mul_le.trans (by
            simp [Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)])
      exact Polynomial.natDegree_mul_le.trans_lt (by omega))
  refine ⟨hzero0, Nat.cast_inj (R := ℤ) |>.mp ?_⟩
  have h1 : ((∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k : ℕ) : ℤ) ≡
      1 - (Polynomial.parityAmplifier ℓ).eval (y : ℤ) [ZMOD (M : ℕ)] := by
    rw [← Polynomial.eval_one, ← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' hdeg]
    push_cast
    refine Int.ModEq.sum fun k hk => Int.ModEq.mul_right _ ?_
    have hk' := Finset.mem_range.mp hk
    rw [show (parityAmpModTwoPow ℓ).getD k 0 =
        let z := (if k = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs ℓ).getD k 0
        if z < 0 then (M - z.natAbs % M) % M else z.natAbs % M by
      unfold parityAmpModTwoPow
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
      simp [M]]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ← hcoeff k]
    exact hred _
  have h4 : (1 : ℤ) - (if Even (y : ℤ) then (1 : ℤ) else 0) = ((y % 2 : ℕ) : ℤ) := by
    rcases Nat.even_or_odd y with h | h
    · simp [Int.even_natCast, h, Nat.even_iff.mp h]
    · simp [Int.even_natCast, Nat.not_even_iff_odd.mpr h, Nat.odd_iff.mp h]
  rw [Int.natCast_emod, h1.trans (h4 ▸ (Int.ModEq.refl (1 : ℤ)).sub
      (Polynomial.parityAmplifier_eval_modEq_two_pow hℓ y)),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (Nat.mod_lt y (by decide)).trans_le hM)]

/-- Polynomial-time computability of `parityAmpModTwoPow` in unary `ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_parityAmpModTwoPow :
    ComputableInPolyTime parityAmpModTwoPow encUnary (encList encNat) := by
  let encP := encProd encUnary encUnary
  have hpAmp : ComputableInPolyTime (fun q : ℕ × ℕ => parityPolyCoeffs q.1)
      encP (encList encIntBin) :=
    computableInPolyTime_parityPolyCoeffs (ComputableInPolyTime.fst encUnary encUnary)
  have hget : ComputableInPolyTime (fun q : ℕ × ℕ => (parityPolyCoeffs q.1).getD q.2 0)
      encP encIntBin :=
    ComputableInPolyTime.listGetDWithInput hpAmp
      (ComputableInPolyTime.snd encUnary encUnary) (0 : ℤ)
  have h01 : ComputableInPolyTime (fun q : ℕ × ℕ => if q.2 = 0 then (1 : ℤ) else 0)
      encP encIntBin :=
    (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime
        (fun q : ℕ × ℕ => decide (q.2 = 0)) encP encBool)
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun q => congrArg encIntBin (by by_cases h : q.2 = 0 <;> simp [h])
  have hz : ComputableInPolyTime
      (fun q : ℕ × ℕ => (if q.2 = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs q.1).getD q.2 0)
      encP encIntBin := intBin_sub' h01 hget
  have hM : ComputableInPolyTime (fun q : ℕ × ℕ => 2 ^ q.1) encP encNat :=
    binary_two_pow.comp (ComputableInPolyTime.fst encUnary encUnary)
  have habs : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        ((if q.2 = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs q.1).getD q.2 0).natAbs)
      encP encNat := intBin_natAbs.comp hz
  have hfin : ComputableInPolyTime (fun q : ℕ × ℕ =>
      let z := (if q.2 = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs q.1).getD q.2 0
      if z < 0 then (2 ^ q.1 - z.natAbs % 2 ^ q.1) % 2 ^ q.1 else z.natAbs % 2 ^ q.1)
      encP encNat := by
    have _ := hM
    have _ := habs
    have hneg : ComputableInPolyTime (fun q : ℕ × ℕ =>
        decide (((if q.2 = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs q.1).getD q.2 0) < 0))
        encP encBool := intBin_isNeg.comp hz
    have hthen : ComputableInPolyTime (fun q : ℕ × ℕ =>
        (2 ^ q.1 - ((if q.2 = 0 then (1 : ℤ) else 0) -
          (parityPolyCoeffs q.1).getD q.2 0).natAbs % 2 ^ q.1) % 2 ^ q.1) encP encNat := by
      polytime
    have helse : ComputableInPolyTime (fun q : ℕ × ℕ =>
        ((if q.2 = 0 then (1 : ℤ) else 0) -
          (parityPolyCoeffs q.1).getD q.2 0).natAbs % 2 ^ q.1) encP encNat := by
      polytime
    exact (ComputableInPolyTime.ite hneg hthen helse).of_enc_eq fun q => congrArg encNat (by simp)
  exact (ComputableInPolyTime.mapWithInput (encIn := encUnary)
    (f := fun ℓ k =>
      let z := (if k = 0 then (1 : ℤ) else 0) - (parityPolyCoeffs ℓ).getD k 0
      if z < 0 then (2 ^ ℓ - z.natAbs % 2 ^ ℓ) % 2 ^ ℓ else z.natAbs % 2 ^ ℓ)
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime (fun ℓ => 2 * ℓ)
      encUnary encUnary)) hfin).of_enc_eq fun _ => rfl

/-- Checked concrete witnesses for `andEthrToEthr`, `thrToDorEthr`, and `parityAmpModTwoPow`. -/
private example :
    evalIntETHRCode 2 (andEthrToEthr 2 [⟨[1, 0], 1⟩, ⟨[0, 1], 1⟩]) (fun _ => true) = true ∧
    ((thrToDorEthr 2 ⟨[1, 1], 1⟩).countP fun g => evalIntETHRCode 2 g (fun _ => true)) = 1 ∧
    parityAmpModTwoPow 2 = [0, 0, 3, 2] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
