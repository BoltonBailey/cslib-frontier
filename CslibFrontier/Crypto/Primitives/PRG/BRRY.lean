/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.Nisan
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.PolyTime.BitString.SmallBias
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine
import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The BRRY pseudorandom generator for regular read-once branching programs

This module formalizes the Braverman–Rao–Raz–Yehudayoff [BRRY2014] pseudorandom generator for
ordered regular read-once branching programs (`ReadOnceProgram.IsRegular` in
`CslibFrontier.Computability.BranchingProgram.Regular`), using a self-contained computable
recursive Cayley-expander instantiation built directly on `Cslib.BitString.poweringWord` over
`Cslib.BinaryField.fieldTable` (Alon–Goldreich–Håstad–Peralta powering) and
`Cslib.RotationMap.cubeCayley`.

## Construction and seed length

At recursion depth `k` with expansion parameter `p`, `brryGenerator k p` maps a binary seed of
length `seedLen p k` bits to `2 ^ k` bits:
* Base `k = 0`: `seedLen p 0 = 1`, outputting a single uniform bit (`error = 0`).
* Step `j → j + 1`: `seedLen p (j + 1) = seedLen p j + 2 * stepHalfBits (seedLen p j) p`, where
  `stepHalfBits s p = Nat.log 2 (max 1 (s * 2 ^ p)) + 1` (`= BitString.smallBiasDegree s (2 ^ p)`),
  taking an independent small-bias step `e` in the Boolean cube Cayley expander on
  `BitString (seedLen p j)` with spectral expansion `λ ≤ 2 ^ (-p)` and concatenating the left and
  shifted right recursive outputs.

Solving the recurrence gives `seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2))`.
Choosing `p = brryParam k w d := d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1)` achieves error
at most `2 ^ (-d)` against all width-`w` regular read-once branching programs on `n = 2 ^ k` bits,
with seed length (`seedLen_brryParam_le`):
`seedLen (brryParam k w d) k ≤`
`1 + k * (8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10)`,
i.e., `O((log w + log(1/ε) + log log n) * log n)`. For constant width `w` and constant (or
`1 / poly(log n)`) error `ε = 2 ^ (-d)`, this gives `O(log n * log log n)` seed bits,
exponentially improving over Nisan's `O(log² n)` seed length
(`CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits`).

## Proof overview & scope

* **Literature theorems (`[BRRY2014]`, Theorems 5–6):** The recursive INW-style error induction with
  the weight-potential bound (`Regular.totalWeight_le_half_sq`, corresponding to [BRRY2014]
  Lemma 4) yields error at most
  `√w * k * 2 ^ (-p) * (totalWeight P / 2) ≤ √w * w² * k / (4 * 2 ^ p)`.
  The proof bounds the Cayley cross-correlation directly via vector expander mixing
  (`RegularWidth4INW.abs_expect_inner_neighbor_le`) and pointwise backward telescoping
  (`Regular.abs_detRun_sub_avgRun_le`), avoiding any amplification across recursion levels.
* **Distributional scope:** Each expander step is instantiated computably (with zero
  `Classical.choose`) via `BitString.poweringWord` over `BinaryField.fieldTable` and
  `RotationMap.cubeCayley`, delegating the bias bound directly to
  `BitString.isSmallBias_poweringWord`. All security theorems below are **distributional PRG
  security bounds** (`Generator.Secure`) on the computable generator `brryGenerator` and make no
  claim about uniform logspace or `MultiTapeTM` evaluation complexity (matching
  `CslibFrontier.Crypto.Primitives.PRG.INW`).

## Main definitions

* `Cslib.Crypto.PRG.IsRegularReadOnceTest`: admissible test class for regular read-once branching
  programs of width `w`.
* `Cslib.Crypto.PRG.BRRY.stepHalfBits`, `Cslib.Crypto.PRG.BRRY.seedLen`,
  `Cslib.Crypto.PRG.BRRY.brryParam`: explicit bit-length and expansion-parameter schedules.
* `Cslib.Crypto.PRG.BRRY.cayleyStepMap`, `Cslib.Crypto.PRG.BRRY.brryGenerator`: the computable
  AGHP-powering Cayley step map and recursive BRRY generator (with spec lemmas
  `brryGenerator_zero`, `brryGenerator_succ`).

## Main results

* `Cslib.Crypto.PRG.BRRY.isSmallBias_cayleyStepMap`: `2 ^ (-p)`-bias of `cayleyStepMap`.
* `Cslib.Crypto.PRG.BRRY.seedLen_le`, `Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le`: explicit
  `O((log w + log(1/ε) + log log n) * log n)` seed-length bounds (`O(log n * log log n)` at
  constant width and constant / `1 / poly(log n)` error).
* `Cslib.Crypto.PRG.BRRY.abs_dens_eval_brryGenerator_sub_le_weight`: weight-parametric error bound
  for any width-`w` read-once branching program.
* `Cslib.Crypto.PRG.BRRY.abs_dens_eval_brryGenerator_sub_le`: BRRY error bound
  `√w * w² * k / (4 * 2 ^ p)` for regular ROBPs.
* `Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular`,
  `Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam`: distributional
  `Generator.Secure` certificates for regular ROBPs.

## References

* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*, SIAM J. Comput. 43(3), 973–986][BRRY2014]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Finset
open scoped BigOperators NNReal

/-! ### Admissible regular read-once test class -/

/-- Tests on `BitString L` computed by regular read-once branching programs of width `w`
[BRRY2014]. -/
@[expose] def IsRegularReadOnceTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) Bool, P.IsRegular ∧ adversary = fun x => PMF.pure (P.eval x)

/-- Every regular read-once test is a read-once test. -/
theorem IsRegularReadOnceTest.isReadOnceTest {L w : ℕ} {adv : Adversary (BitString L)}
    (h : IsRegularReadOnceTest w adv) : IsReadOnceTest w adv :=
  let ⟨P, _, hEq⟩ := h
  ⟨P, hEq⟩

namespace BRRY

/-! ### Section 1: Seed-length schedule and Cayley small-bias expander step -/

/-- Half the bit length of the small-bias powering seed used at state seed size `s` and expansion
parameter `p`: `Nat.log 2 (max 1 (s * 2 ^ p)) + 1` (equal to `BitString.smallBiasDegree s (2 ^ p)`).
-/
@[expose] def stepHalfBits (s p : ℕ) : ℕ :=
  Nat.log 2 (max 1 (s * 2 ^ p)) + 1

/-- Exact seed bit length of `brryGenerator k p`: starts at `1` bit (`k = 0`) and adds
`2 * stepHalfBits (seedLen p j) p` expander-step bits at each recursion level `j`. -/
@[expose] def seedLen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => seedLen p j + 2 * stepHalfBits (seedLen p j) p

/-- Expansion parameter achieving error `≤ 2 ^ (-d)` for length `2 ^ k` and width `w`. -/
@[expose] def brryParam (k w d : ℕ) : ℕ :=
  d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1)

private lemma stepHalfBits_le (s p : ℕ) : stepHalfBits s p ≤ p + Nat.clog 2 (s + 1) + 1 := by
  have hs : s * 2 ^ p < 2 ^ (p + Nat.clog 2 (s + 1) + 1) := by
    have h1 : s * 2 ^ p ≤ 2 ^ (p + Nat.clog 2 (s + 1)) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ ((Nat.le_succ s).trans (Nat.le_pow_clog one_lt_two _))
    exact h1.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hlog : Nat.log 2 (max 1 (s * 2 ^ p)) ≤ p + Nat.clog 2 (s + 1) :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity)
      (max_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) hs))
  exact Nat.add_le_add_right hlog 1

private lemma two_mul_add_twelve_le_two_pow (p : ℕ) : 2 * p + 12 ≤ 2 ^ (2 * p + 4) := by
  induction p with
  | zero => decide
  | succ p ih =>
    have hpow : 2 ^ (2 * (p + 1) + 4) = 4 * 2 ^ (2 * p + 4) := by
      rw [show 2 * (p + 1) + 4 = (2 * p + 4) + 2 by omega, pow_add]
      ring
    omega

private lemma sq_succ_add_one_le_two_pow (j : ℕ) : (j + 1) ^ 2 + 1 ≤ 2 ^ (2 * j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (2 * (j + 1) + 2) = 4 * 2 ^ (2 * j + 2) := by
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]
      ring
    nlinarith

private lemma seedLen_le_quad (p j : ℕ) : seedLen p j ≤ (2 * p + 12) * (j + 1) ^ 2 := by
  induction j with
  | zero => simp [seedLen]
  | succ j ih =>
    have hpow : seedLen p j + 1 ≤ 2 ^ (2 * p + 2 * j + 6) := by
      have h2 := Nat.mul_le_mul (two_mul_add_twelve_le_two_pow p) (sq_succ_add_one_le_two_pow j)
      rw [← pow_add, show 2 * p + 4 + (2 * j + 2) = 2 * p + 2 * j + 6 by omega] at h2
      nlinarith
    have hclog := (Nat.clog_le_iff_le_pow one_lt_two).2 hpow
    have hstep := stepHalfBits_le (seedLen p j) p
    simp only [seedLen]
    nlinarith

private lemma clog_seedLen_succ_le {p j k : ℕ} (hj : j ≤ k) :
    Nat.clog 2 (seedLen p j + 1) ≤ 4 + 3 * Nat.clog 2 (p + k + 2) := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
  have hc : p + k + 2 ≤ 2 ^ Nat.clog 2 (p + k + 2) := Nat.le_pow_clog one_lt_two _
  have h1 : seedLen p j + 1 ≤ (2 * p + 12) * (k + 1) ^ 2 + 1 :=
    Nat.add_le_add_right ((seedLen_le_quad p j).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))) 1
  have h2 : (2 * p + 12) * (k + 1) ^ 2 + 1 ≤ 16 * (p + k + 2) ^ 3 := by
    have hmul := Nat.mul_le_mul (show 2 * p + 12 ≤ 12 * (p + k + 2) by omega)
      (Nat.pow_le_pow_left (by omega : k + 1 ≤ p + k + 2) 2)
    have hpos : 1 ≤ (p + k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h3 : 16 * (p + k + 2) ^ 3 ≤ 2 ^ (4 + 3 * Nat.clog 2 (p + k + 2)) := by
    rw [pow_add, mul_comm 3, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hc 3)
  exact h1.trans (h2.trans h3)

/-- Explicit upper bound on the BRRY seed length at depth `k` and expansion parameter `p`:
`seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * ⌈log₂(p + k + 2)⌉)`. -/
theorem seedLen_le (k p : ℕ) :
    seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2)) := by
  suffices ∀ j ≤ k, seedLen p j ≤ 1 + j * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2)) from
    this k le_rfl
  intro j
  induction j with
  | zero => intro _; simp [seedLen]
  | succ j ih =>
    intro hj
    have hih := ih (by omega)
    have hclog := clog_seedLen_succ_le (p := p) (by omega : j ≤ k)
    have hstep := stepHalfBits_le (seedLen p j) p
    simp only [seedLen]
    nlinarith

/-- **BRRY explicit seed-length bound** [BRRY2014]:
for length `n = 2 ^ k`, width `w`, and target error `2 ^ (-d)`, the seed length is at most
`1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10)` — i.e.,
`O((log w + log(1/ε) + log log n) * log n)`, specializing to `O(log n * log log n)` for constant
width `w` and constant (or `1 / poly(log n)`) error `ε`. -/
theorem seedLen_brryParam_le (k w d : ℕ) :
    seedLen (brryParam k w d) k ≤
      1 + k * (8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10) := by
  set p := brryParam k w d
  have hclog_pk : Nat.clog 2 (p + k + 2) ≤ p + Nat.clog 2 (k + 2) :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 <| by
      rw [pow_add]
      exact (show p + k + 2 ≤ (p + 1) * (k + 2) by nlinarith).trans
        (Nat.mul_le_mul (Nat.lt_two_pow_self (n := p)) (Nat.le_pow_clog one_lt_two (k + 2)))
  have hk_mono : Nat.clog 2 (k + 1) ≤ Nat.clog 2 (k + 2) := Nat.clog_mono_right 2 (by omega)
  have hlin : 2 * p + 10 + 6 * Nat.clog 2 (p + k + 2) ≤
      8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10 := by
    have : p = d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1) := rfl
    omega
  exact (seedLen_le k p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlin) 1)

private def splitStepEquiv (s p : ℕ) :
    BitString (stepHalfBits s p) × BitString (stepHalfBits s p) ≃
      BitString (2 * stepHalfBits s p) :=
  (Fin.appendEquiv (stepHalfBits s p) (stepHalfBits s p)).trans
    (Equiv.arrowCongr (finCongr (two_mul (stepHalfBits s p)).symm) (Equiv.refl Bool))

/-- Linear-time accumulator evaluating `BitString.poweringWord tab n x y` into an `Array Bool` in
`n` field multiplications by maintaining the running power `x ^ i`. -/
private def poweringArrayAux (tab : List (List (List Bool))) (x y : List Bool) :
    ℕ → List Bool → Array Bool → Array Bool
  | 0, _, acc => acc
  | n + 1, cur, acc =>
    poweringArrayAux tab x y n (BinaryField.fieldMul tab cur x)
      (acc.push (BitString.listDot (BitString.listRow tab.length 0 cur) y))

private def poweringArray (tab : List (List (List Bool))) (n : ℕ) (x y : List Bool) :
    Array Bool :=
  poweringArrayAux tab x y n [true] (Array.mkEmpty n)

private lemma toList_poweringArrayAux (tab : List (List (List Bool))) (x y : List Bool) :
    ∀ (n k : ℕ) (acc : Array Bool),
      (poweringArrayAux tab x y n (BinaryField.powerWord tab x k) acc).toList =
        acc.toList ++ (List.range n).map fun i =>
          BitString.listDot
            (BitString.listRow tab.length 0 (BinaryField.powerWord tab x (k + i))) y
  | 0, _, acc => by simp [poweringArrayAux]
  | n + 1, k, acc => by
    have hstep : BinaryField.fieldMul tab (BinaryField.powerWord tab x k) x =
        BinaryField.powerWord tab x (k + 1) := by
      simp only [BinaryField.powerWord, Function.iterate_succ_apply']
    rw [poweringArrayAux, hstep, toList_poweringArrayAux tab x y n (k + 1), Array.toList_push,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc,
      List.singleton_append, Nat.add_zero]
    congr 2
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 i]

private lemma getD_poweringArray (tab : List (List (List Bool))) (n : ℕ) (x y : List Bool)
    (i : ℕ) :
    (poweringArray tab n x y).getD i false = (BitString.poweringWord tab n x y).getD i false := by
  have h : (poweringArray tab n x y).toList = BitString.poweringWord tab n x y := by
    simpa [poweringArray, BinaryField.powerWord, BitString.poweringWord] using
      toList_poweringArrayAux tab x y n 0 (Array.mkEmpty n)
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList, h]

private lemma getD_ofFn_array {n : ℕ} (f : BitString n) (idx : Fin n) :
    (Array.ofFn f).getD idx.val false = f idx := by
  simp [Array.getD_eq_getD_getElem?, idx.isLt]

private def cayleyStepBit (s p : ℕ) (e : BitString (2 * stepHalfBits s p)) (i : Fin s) : Bool :=
  let h := stepHalfBits s p
  let pr := (splitStepEquiv s p).symm e
  let tab := BinaryField.fieldTable h
  BitString.listDot
    (BitString.listRow h 0 (BinaryField.powerWordBinary tab (List.ofFn pr.1) i.val))
    (List.ofFn pr.2)

/-- Computable small-bias Cayley step map on `BitString s`, evaluating the AGHP powering
construction (`BitString.poweringWord`) over the explicit binary field multiplication table
`BinaryField.fieldTable (stepHalfBits s p)` via binary powering (`BinaryField.powerWordBinary`). -/
def cayleyStepMap (s p : ℕ) : BitString (2 * stepHalfBits s p) → BitString s :=
  cayleyStepBit s p

private lemma listRow_powerWordBinary_eq {h : ℕ} (hh : h ≠ 0) (x : List Bool) (i : ℕ) :
    BitString.listRow h 0 (BinaryField.powerWordBinary (BinaryField.fieldTable h) x i) =
      BitString.listRow h 0 (BinaryField.powerWord (BinaryField.fieldTable h) x i) := by
  have hfield :
      BinaryField.fieldOfBits (BinaryField.basis hh)
          (BinaryField.powerWordBinary (BinaryField.fieldTable h) x i) =
        BinaryField.fieldOfBits (BinaryField.basis hh)
          (BinaryField.powerWord (BinaryField.fieldTable h) x i) := by
    rw [BinaryField.fieldOfBits_powerWordBinary_of_isMulTable
        (BinaryField.isMulTable_fieldTable hh) (BinaryField.fieldOfBits_one hh),
      BinaryField.fieldOfBits_powerWord hh]
  apply List.ext_getElem (by simp)
  intro j hj _
  have hjh : j < h := by simpa using hj
  rw [BitString.getElem_listRow hjh, BitString.getElem_listRow hjh, Nat.zero_mul, Nat.zero_add,
    ← BinaryField.equivBits_fieldOfBits hh _ ⟨j, hjh⟩,
    ← BinaryField.equivBits_fieldOfBits hh _ ⟨j, hjh⟩, hfield]

private lemma cayleyStepMap_eq_ofList_poweringWord (s p : ℕ)
    (e : BitString (2 * stepHalfBits s p)) :
    cayleyStepMap s p e =
      let pr := (splitStepEquiv s p).symm e
      BitString.ofList s (BitString.poweringWord (BinaryField.fieldTable (stepHalfBits s p)) s
        (List.ofFn pr.1) (List.ofFn pr.2)) := by
  funext i
  have hh : stepHalfBits s p ≠ 0 := Nat.succ_ne_zero _
  simp only [cayleyStepMap, cayleyStepBit, BitString.ofList, BitString.poweringWord,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
    Option.getD_some, (BinaryField.isMulTable_fieldTable hh).1, listRow_powerWordBinary_eq hh]

/-- Under uniform seeds, `cayleyStepMap s p` is `2 ^ (-p)`-biased. -/
theorem isSmallBias_cayleyStepMap (s p : ℕ) :
    IsSmallBias (((2 : ℝ) ^ p)⁻¹) ((PMF.uniformOfFintype _).map (cayleyStepMap s p)) := by
  intro S hS
  have h := BitString.isSmallBias_poweringWord s (Nat.two_pow_pos p) S hS
  rw [bias_uniformOfFintype_map] at h ⊢
  have he := Fintype.expect_equiv (splitStepEquiv s p)
    (fun pr => chi ℝ S (BitString.ofList s (BitString.poweringWord
      (BinaryField.fieldTable (stepHalfBits s p)) s (List.ofFn pr.1) (List.ofFn pr.2))))
    (fun e => chi ℝ S (cayleyStepMap s p e))
    (fun _ => by simp only [cayleyStepMap_eq_ofList_poweringWord, Equiv.symm_apply_apply])
  rw [← he]
  simp only [one_div, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-! ### Section 2: Recursive BRRY generator definition -/

/-- Compute bit `i` of the depth-`j` BRRY output from a materialized seed array `z` whose first
`seedLen p j` entries hold the level-`j` seed. Each right-branch step computes the Cayley expander
shift once into a fresh materialized `Array Bool` before recursing, eliminating repeated closure
re-evaluation across recursion levels. -/
private def brryBit (p : ℕ) : (j : ℕ) → Array Bool → ℕ → Bool
  | 0, z, _ => z.getD 0 false
  | j + 1, z, i =>
    let half := 2 ^ j
    if i < half then
      brryBit p j z i
    else
      let s := seedLen p j
      let h := stepHalfBits s p
      let e₁ := List.ofFn fun t : Fin h => z.getD (s + t.val) false
      let e₂ := List.ofFn fun t : Fin h => z.getD (s + h + t.val) false
      let step := poweringArray (BinaryField.fieldTable h) s e₁ e₂
      let z' := Array.ofFn fun idx : Fin s =>
        xor (z.getD idx.val false) (step.getD idx.val false)
      brryBit p j z' (i - half)

private lemma brryBit_congr (p : ℕ) :
    ∀ (j : ℕ) {z₁ z₂ : Array Bool},
      (∀ idx : Fin (seedLen p j), z₁.getD idx.val false = z₂.getD idx.val false) →
      ∀ i : ℕ, brryBit p j z₁ i = brryBit p j z₂ i
  | 0, _, _, hz, _ => hz ⟨0, Nat.zero_lt_one⟩
  | j + 1, z₁, z₂, hz, i => by
    have hlen : seedLen p (j + 1) = seedLen p j + 2 * stepHalfBits (seedLen p j) p := rfl
    simp only [brryBit]
    split_ifs
    · exact brryBit_congr p j (fun idx => hz ⟨idx.val, by omega⟩) i
    · have he₁ :
          (List.ofFn fun t : Fin (stepHalfBits (seedLen p j) p) =>
            z₁.getD (seedLen p j + t.val) false) =
          List.ofFn fun t : Fin (stepHalfBits (seedLen p j) p) =>
            z₂.getD (seedLen p j + t.val) false :=
        congrArg List.ofFn <| funext fun t => hz ⟨seedLen p j + t.val, by omega⟩
      have he₂ :
          (List.ofFn fun t : Fin (stepHalfBits (seedLen p j) p) =>
            z₁.getD (seedLen p j + stepHalfBits (seedLen p j) p + t.val) false) =
          List.ofFn fun t : Fin (stepHalfBits (seedLen p j) p) =>
            z₂.getD (seedLen p j + stepHalfBits (seedLen p j) p + t.val) false :=
        congrArg List.ofFn <| funext fun t =>
          hz ⟨seedLen p j + stepHalfBits (seedLen p j) p + t.val, by omega⟩
      rw [he₁, he₂]
      refine brryBit_congr p j (fun idx => ?_) (i - 2 ^ j)
      rw [getD_ofFn_array, getD_ofFn_array, hz ⟨idx.val, by omega⟩]

/-- Computable recursive BRRY output map at depth `j` and expansion parameter `p`, mapping
`seedLen p j` seed bits to `2 ^ j` output bits. Materializes the seed into an `Array Bool` before
descending the `j`-level binary tree so emitting any output bit evaluates at most `j` Cayley steps.
-/
private def brryMap (p : ℕ) (j : ℕ) (z : BitString (seedLen p j)) : BitString (2 ^ j) :=
  let zArr := Array.ofFn z
  fun i => brryBit p j zArr i.val

/-- **The BRRY pseudorandom generator** (`depth k`, expansion parameter `p`): computably
stretches `seedLen p k` uniform seed bits into `2 ^ k` pseudorandom bits [BRRY2014]. -/
def brryGenerator (k p : ℕ) :
    Generator (BitString (seedLen p k)) (BitString (2 ^ k)) :=
  ⟨brryMap p k⟩

/-- Base-case specification of `brryGenerator` at depth `0`: outputs the single seed bit. -/
theorem brryGenerator_zero (p : ℕ) (z : BitString (seedLen p 0)) :
    brryGenerator 0 p z = fun _ => z ⟨0, Nat.zero_lt_one⟩ := by
  funext i
  simp only [brryGenerator, Generator.coe_mk, brryMap, brryBit]
  exact getD_ofFn_array z ⟨0, Nat.zero_lt_one⟩

/-- Recursive specification of `brryGenerator` on a concatenated seed `Fin.append x e`. -/
theorem brryGenerator_succ (j p : ℕ) (x : BitString (seedLen p j))
    (e : BitString (2 * stepHalfBits (seedLen p j) p)) :
    brryGenerator (j + 1) p (Fin.append x e) =
      fun i =>
        Fin.append (brryGenerator j p x)
          (brryGenerator j p (x + cayleyStepMap (seedLen p j) p e))
          (i.cast (by rw [pow_succ, mul_two])) := by
  funext i
  let s := seedLen p j
  let h := stepHalfBits s p
  let z : BitString (seedLen p (j + 1)) := Fin.append x e
  have hleft (idx : Fin s) : (Array.ofFn z).getD idx.val false = x idx :=
    (getD_ofFn_array z (Fin.castAdd (2 * h) idx)).trans (Fin.append_left x e idx)
  have hright (idx : Fin (2 * h)) : (Array.ofFn z).getD (s + idx.val) false = e idx :=
    (getD_ofFn_array z (Fin.natAdd s idx)).trans (Fin.append_right x e idx)
  simp only [brryGenerator, Generator.coe_mk, brryMap]
  change brryBit p (j + 1) (Array.ofFn z) i.val = _
  rw [brryBit]
  by_cases hi : i.val < 2 ^ j
  · simp only [hi, ↓reduceIte, Fin.append, Fin.addCases, Fin.val_cast, ↓reduceDIte, Fin.val_castLT]
    exact brryBit_congr p j (fun idx => by rw [hleft idx, getD_ofFn_array]) i.val
  · simp only [hi, ↓reduceIte, Fin.append, Fin.addCases, Fin.val_cast, ↓reduceDIte,
      Fin.val_subNat, eq_rec_constant]
    have he₁ :
        (List.ofFn fun t : Fin h => (Array.ofFn z).getD (s + t.val) false) =
        List.ofFn ((splitStepEquiv s p).symm e).1 :=
      congrArg List.ofFn <| funext fun t =>
        Eq.trans
          (by simpa only [Fin.val_cast, Fin.val_castAdd] using
            hright ((Fin.castAdd h t).cast (two_mul h).symm))
          (by
            simp only [splitStepEquiv, Fin.appendEquiv, Equiv.symm_trans_apply,
              Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
              Equiv.coe_fn_symm_mk, finCongr_symm]
            rfl)
    have he₂ :
        (List.ofFn fun t : Fin h => (Array.ofFn z).getD (s + h + t.val) false) =
        List.ofFn ((splitStepEquiv s p).symm e).2 :=
      congrArg List.ofFn <| funext fun t => by
        rw [Nat.add_assoc]
        exact Eq.trans
          (by simpa only [Fin.val_cast, Fin.val_natAdd] using
            hright ((Fin.natAdd h t).cast (two_mul h).symm))
          (by
            simp only [splitStepEquiv, Fin.appendEquiv, Equiv.symm_trans_apply,
              Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
              Equiv.coe_fn_symm_mk, finCongr_symm]
            rfl)
    refine brryBit_congr p j (fun idx => ?_) (i.val - 2 ^ j)
    rw [getD_ofFn_array, getD_ofFn_array, hleft idx, he₁, he₂, getD_poweringArray]
    have hstep : (BitString.poweringWord (BinaryField.fieldTable h) s
        (List.ofFn ((splitStepEquiv s p).symm e).1)
        (List.ofFn ((splitStepEquiv s p).symm e).2)).getD idx.val false =
        cayleyStepMap s p e idx := by
      rw [cayleyStepMap_eq_ofList_poweringWord]
      rfl
    rw [hstep]
    rfl

/-! ### Section 3: Inductive error bound via pointwise backward telescoping -/

private noncomputable def genExp {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (t j : ℕ) (μ q : Fin w → ℝ) : ℝ :=
  ∑ u : Fin w, μ u * 𝔼 z : BitString (seedLen p j), q (Regular.detRun δ t (brryGenerator j p z) u)

private noncomputable def uniExp {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w)
    (t j : ℕ) (μ q : Fin w → ℝ) : ℝ :=
  ∑ u : Fin w, μ u * Regular.avgRun δ t (2 ^ j) q u

/-- Collapse a weighted state-transition indicator sum across intermediate states. -/
private lemma indicator_sum_collapse {w : ℕ} (μ h : Fin w → ℝ) (r : Fin w → Fin w) :
    ∑ v : Fin w, (∑ u : Fin w, μ u * (if r u = v then (1 : ℝ) else 0)) * h v =
      ∑ u : Fin w, μ u * h (r u) := by
  simp_rw [Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

private lemma detRun_cast_append {w n m : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ)
    (y₁ y₂ : BitString m) (h : n = m + m) (v : Fin w) :
    Regular.detRun δ t (fun i : Fin n => Fin.append y₁ y₂ (i.cast h)) v =
      Regular.detRun δ (t + m) y₂ (Regular.detRun δ t y₁ v) := by
  rw [Regular.detRun_eq_foldlIdx, List.ofFn_congr h]
  simp only [Fin.cast_cast, Fin.cast_eq_self, ← Regular.detRun_eq_foldlIdx, Regular.detRun_append]

/-- Recursive expectation split for `genExp` at depth `j + 1` into the left-half `genExp` against
`qMid = avgRun δ (t + 2 ^ j) (2 ^ j) q` plus the Cayley-step cross-correlation sum. -/
private theorem genExp_succ_decomp {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (j t : ℕ) (μ q : Fin w → ℝ) :
    let s := seedLen p j
    let dBits := 2 * stepHalfBits s p
    let t' := t + 2 ^ j
    let qMid : Fin w → ℝ := Regular.avgRun δ t' (2 ^ j) q
    let f : Fin w → BitString s → ℝ := fun v x =>
      ∑ u : Fin w, μ u * (if Regular.detRun δ t (brryGenerator j p x) u = v then 1 else 0)
    let g : Fin w → BitString s → ℝ := fun v y =>
      q (Regular.detRun δ t' (brryGenerator j p y) v) - qMid v
    genExp p δ t (j + 1) μ q =
      genExp p δ t j μ qMid +
      ∑ v : Fin w, 𝔼 x : BitString s, 𝔼 e : BitString dBits,
        f v x * g v (x + cayleyStepMap s p e) := by
  intro s dBits t' qMid f g
  have hsplit (u : Fin w) :
      (𝔼 z : BitString (seedLen p (j + 1)), q (Regular.detRun δ t (brryGenerator (j + 1) p z) u)) =
        𝔼 x : BitString s, 𝔼 e : BitString dBits,
          q (Regular.detRun δ t' (brryGenerator j p (x + cayleyStepMap s p e))
            (Regular.detRun δ t (brryGenerator j p x) u)) := by
    change (𝔼 z : BitString (s + dBits), q (Regular.detRun δ t (brryGenerator (j + 1) p z) u)) = _
    rw [← Fintype.expect_equiv (Fin.appendEquiv s dBits)
        (fun pr => q (Regular.detRun δ t (brryGenerator (j + 1) p (Fin.append pr.1 pr.2)) u))
        (fun z => q (Regular.detRun δ t (brryGenerator (j + 1) p z) u)) (fun _ => rfl),
      Fintype.expect_prod_type]
    exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun e _ => by
      rw [brryGenerator_succ, detRun_cast_append]
  have hterm1 : genExp p δ t j μ qMid = ∑ v : Fin w, 𝔼 x : BitString s, 𝔼 _ : BitString dBits,
      f v x * qMid v := by
    simp only [genExp, Finset.mul_expect, ← Finset.expect_sum_comm, Fintype.expect_const]
    exact Finset.expect_congr rfl fun x _ => (indicator_sum_collapse μ qMid _).symm
  have hsum_in : genExp p δ t (j + 1) μ q =
      ∑ v : Fin w, 𝔼 x : BitString s, 𝔼 e : BitString dBits,
        f v x * q (Regular.detRun δ t' (brryGenerator j p (x + cayleyStepMap s p e)) v) := by
    simp only [genExp, hsplit, Finset.mul_expect, ← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun e _ =>
      (indicator_sum_collapse μ
        (fun v => q (Regular.detRun δ t' (brryGenerator j p (x + cayleyStepMap s p e)) v))
        (fun u => Regular.detRun δ t (brryGenerator j p x) u)).symm
  rw [hsum_in, hterm1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.expect_add_distrib, g]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by ring

/-- Cayley-expander vector mixing bound summed across `w` intermediate states, delegating directly
to `RegularWidth4INW.abs_expect_inner_neighbor_le` on `RotationMap.cubeCayley`. -/
private theorem abs_sum_cayley_mixing_le {w : ℕ} (s p : ℕ)
    (f g : Fin w → BitString s → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf0 : ∀ v x, 0 ≤ f v x) (hf1 : ∀ v x, f v x ≤ 1)
    (hν1 : ∑ v : Fin w, 𝔼 x : BitString s, f v x = 1)
    (hg : ∀ v y, |g v y| ≤ B) :
    |∑ v : Fin w,
        ((𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
            f v x * g v (x + cayleyStepMap s p e)) -
          (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y))| ≤
      √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * B := by
  set d := 2 ^ (2 * stepHalfBits s p)
  have : NeZero d := ⟨pow_ne_zero _ two_ne_zero⟩
  let eFin : Fin d ≃ BitString (2 * stepHalfBits s p) := (BitString.equivFin _).symm
  let G : RotationMap (BitString s) (Fin d) := RotationMap.cubeCayley (cayleyStepMap s p ∘ eFin)
  have hlam : G.spectralExpansion ≤ ((2 : ℝ) ^ p)⁻¹ :=
    RotationMap.spectralExpansion_cubeCayley_le _ (by positivity) fun S hS => by
      have heq := Fintype.expect_equiv eFin
        (fun i => chi ℝ S (cayleyStepMap s p (eFin i)))
        (fun e => chi ℝ S (cayleyStepMap s p e)) fun _ => rfl
      simpa only [bias_uniformOfFintype_map, Function.comp_apply, heq] using
        isSmallBias_cayleyStepMap s p S hS
  let F (x : BitString s) (v : Fin w) : ℝ := f v x - 𝔼 x' : BitString s, f v x'
  have hrew : (∑ v : Fin w,
      ((𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
          f v x * g v (x + cayleyStepMap s p e)) -
        (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y))) =
      𝔼 x : BitString s, 𝔼 i : Fin d, ∑ v : Fin w, F x v * g v (G.neighbor x i) := by
    simp_rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have heStep : (𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
        f v x * g v (x + cayleyStepMap s p e)) =
        𝔼 x : BitString s, 𝔼 i : Fin d, f v x * g v (G.neighbor x i) :=
      Finset.expect_congr rfl fun x _ => (Fintype.expect_equiv eFin _ _ fun _ => rfl).symm
    have hshift : (𝔼 x : BitString s, 𝔼 i : Fin d, g v (G.neighbor x i)) = 𝔼 y, g v y :=
      G.expect_walk (g v)
    rw [heStep]
    simp only [F, sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect, hshift]
  have hF_sq : 𝔼 x : BitString s, ∑ v : Fin w, F x v ^ 2 ≤ 1 := by
    rw [Finset.expect_sum_comm, ← hν1]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Fintype.expect_sub_expect_sq]
    exact (sub_le_self _ (sq_nonneg _)).trans <| Finset.expect_le_expect fun x _ => by
      nlinarith [hf0 v x, hf1 v x]
  have hH_sq : 𝔼 y : BitString s, ∑ v : Fin w, g v y ^ 2 ≤ (w : ℝ) * B ^ 2 :=
    (Finset.expect_le_expect fun y _ =>
      (Finset.sum_le_sum fun v _ => show g v y ^ 2 ≤ B ^ 2 from
        sq_abs (g v y) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg v y) 2).trans_eq (by simp)).trans_eq
      (Fintype.expect_const _)
  rw [hrew]
  have hF_rt : √(𝔼 x : BitString s, ∑ v : Fin w, F x v ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt hF_sq).trans_eq Real.sqrt_one
  have hH_rt : √(𝔼 y : BitString s, ∑ v : Fin w, g v y ^ 2) ≤ √(w : ℝ) * B :=
    (Real.sqrt_le_sqrt hH_sq).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg w), Real.sqrt_sq hB])
  calc _ ≤ G.spectralExpansion * √(𝔼 x : BitString s, ∑ v : Fin w, F x v ^ 2) *
          √(𝔼 y : BitString s, ∑ v : Fin w, g v y ^ 2) :=
        RegularWidth4INW.abs_expect_inner_neighbor_le G F (fun y v => g v y)
          fun v => Fintype.expect_balance _
    _ ≤ ((2 : ℝ) ^ p)⁻¹ * 1 * (√(w : ℝ) * B) := by gcongr
    _ = √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * B := by ring

/-- Core BRRY recursion induction: for ANY transition function `δ`, start layer `t`, depth `j`,
start probability distribution `μ`, and terminal payoff vector `q`,
`|genExp p δ t j μ q - uniExp δ t j μ q| ≤ √w * j * 2 ^ (-p) * (sliceWeight δ t (2 ^ j) q / 2)`. -/
private theorem abs_genExp_sub_uniExp_le {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (j t : ℕ) (μ q : Fin w → ℝ),
      (∀ u, 0 ≤ μ u) → (∑ u : Fin w, μ u = 1) →
      |genExp p δ t j μ q - uniExp δ t j μ q| ≤
        √(w : ℝ) * (j : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.sliceWeight δ t (2 ^ j) q / 2)
  | 0, t, μ, q, _, _ => by
    have h0 (u : Fin w) :
        (𝔼 z : BitString (seedLen p 0), q (Regular.detRun δ t (brryGenerator 0 p z) u)) =
          Regular.avgRun δ t (2 ^ 0) q u := by
      rw [← Regular.expect_detRun_eq_avgRun]
      exact Finset.expect_congr rfl fun z _ => congrArg (fun x => q (Regular.detRun δ t x u)) <|
        funext fun i => congrArg z (Fin.ext (Nat.lt_one_iff.1 i.isLt).symm)
    simp [genExp, uniExp, h0]
  | j + 1, t, μ, q, hμ0, hμ1 => by
    set s := seedLen p j
    set t' := t + 2 ^ j
    let qMid : Fin w → ℝ := Regular.avgRun δ t' (2 ^ j) q
    let f v (x : BitString s) : ℝ :=
      ∑ u : Fin w, μ u * (if Regular.detRun δ t (brryGenerator j p x) u = v then 1 else 0)
    let ν v := 𝔼 x : BitString s, f v x
    let g v (y : BitString s) : ℝ := q (Regular.detRun δ t' (brryGenerator j p y) v) - qMid v
    have hf0 v x : 0 ≤ f v x :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hμ0 u) (by split_ifs <;> norm_num)
    have hf_sum x : ∑ v : Fin w, f v x = 1 := by
      simpa only [mul_one, hμ1] using indicator_sum_collapse μ (fun _ => 1)
        (fun u => Regular.detRun δ t (brryGenerator j p x) u)
    have hf1 v x : f v x ≤ 1 :=
      (Finset.single_le_sum (fun v' _ => hf0 v' x) (mem_univ v)).trans_eq (hf_sum x)
    have hν0 v : 0 ≤ ν v := Finset.expect_nonneg fun x _ => hf0 v x
    have hν1 : ∑ v : Fin w, ν v = 1 := by
      rw [← Finset.expect_sum_comm]
      simp [hf_sum]
    have huni_split : uniExp δ t (j + 1) μ q = uniExp δ t j μ qMid :=
      Finset.sum_congr rfl fun _ _ => by
        rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ, mul_two], Regular.avgRun_add]
    have hdecomp : genExp p δ t (j + 1) μ q - uniExp δ t (j + 1) μ q =
        (genExp p δ t j μ qMid - uniExp δ t j μ qMid) +
        (genExp p δ t' j ν q - uniExp δ t' j ν q) +
        ∑ v : Fin w, ((𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
            f v x * g v (x + cayleyStepMap s p e)) -
          (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y)) := by
      rw [genExp_succ_decomp p δ j t μ q, huni_split]
      simp only [genExp, uniExp, g, qMid, ν, Finset.expect_sub_distrib, Fintype.expect_const,
        mul_sub, Finset.sum_sub_distrib]
      ring
    have hT1 := abs_genExp_sub_uniExp_le p δ j t μ qMid hμ0 hμ1
    have hT2 := abs_genExp_sub_uniExp_le p δ j t' ν q hν0 hν1
    have hWR_nn := Regular.sliceWeight_nonneg δ t' (2 ^ j) q
    have hWL_nn := Regular.sliceWeight_nonneg δ t (2 ^ j) qMid
    have hT3 := abs_sum_cayley_mixing_le s p f g (Regular.sliceWeight δ t' (2 ^ j) q / 2)
      (by positivity) hf0 hf1 hν1
      fun v y => Regular.abs_detRun_sub_avgRun_le δ (2 ^ j) t' (brryGenerator j p y) q v
    have hW_add : Regular.sliceWeight δ t (2 ^ (j + 1)) q =
        Regular.sliceWeight δ t (2 ^ j) qMid + Regular.sliceWeight δ t' (2 ^ j) q := by
      rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ, mul_two], Regular.sliceWeight_add]
    have htri := hdecomp ▸ (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [hW_add, Nat.cast_succ]
    nlinarith [show 0 ≤ √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ by positivity]

/-! ### Section 4: Headline BRRY PRG theorems -/

/-- **Weight-parametric BRRY error bound**: for ANY width-`w` read-once branching program `P` on
`2 ^ k` bits, `brryGenerator k p` fools `P` with error at most
`√w * k * 2 ^ (-p) * (totalWeight P / 2)`. -/
theorem abs_dens_eval_brryGenerator_sub_le_weight {k p w : ℕ}
    (P : ReadOnceProgram (2 ^ k) (Fin w) Bool) :
    |(dens {z : BitString (seedLen p k) | P.eval (brryGenerator k p z) = true} : ℝ) -
      dens {y : BitString (2 ^ k) | P.eval y = true}| ≤
      √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.totalWeight P / 2) := by
  have h := abs_genExp_sub_uniExp_le p P.stepAt k 0 (fun u => if u = P.start then 1 else 0)
    (fun s => if P.accept s then 1 else 0) (fun _ => by split_ifs <;> norm_num) (by simp)
  have huni : Regular.avgRun P.stepAt 0 (2 ^ k) (fun s => if P.accept s then 1 else 0) P.start =
      (dens {y : BitString (2 ^ k) | P.eval y = true} : ℝ) := by
    simpa only [Regular.valAt, Nat.sub_zero] using Regular.valAt_zero_start P
  simp only [genExp, uniExp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
    Regular.detRun_stepAt_eq_finalState, huni] at h
  rw [← Fintype.expect_boole]
  exact h

/-- **Distributional BRRY (2014) error bound** on the computable generator `brryGenerator`
(distributional scope only; makes no claim about uniform logspace or `MultiTapeTM` evaluation
complexity): for every regular read-once branching program `P` of width `w` on `2 ^ k`
bits, `brryGenerator k p` fools `P` with error at most `√w * w² * k / (4 * 2 ^ p)`. -/
theorem abs_dens_eval_brryGenerator_sub_le {k p w : ℕ}
    {P : ReadOnceProgram (2 ^ k) (Fin w) Bool} (hreg : P.IsRegular) :
    |(dens {z : BitString (seedLen p k) | P.eval (brryGenerator k p z) = true} : ℝ) -
      dens {y : BitString (2 ^ k) | P.eval y = true}| ≤
      √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ p) := by
  refine (abs_dens_eval_brryGenerator_sub_le_weight P).trans ?_
  have hwt := Regular.totalWeight_le_half_sq hreg
  calc √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.totalWeight P / 2)
      ≤ √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (((w : ℝ) ^ 2 / 2) / 2) := by gcongr
    _ = √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ p) := by ring

/-- Distributional PRG security bound for the computable generator `brryGenerator k p` against
width-`w` regular read-once branching programs (distributional scope only; makes no claim about
uniform logspace or `MultiTapeTM` evaluation complexity). -/
theorem secure_brryGenerator_regular (k p w : ℕ) :
    (brryGenerator k p).Secure (IsRegularReadOnceTest w)
      (NNReal.sqrt w * w ^ 2 * k / (4 * 2 ^ p)) := by
  rintro _ ⟨P, hreg, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  simpa using abs_dens_eval_brryGenerator_sub_le (k := k) (p := p) hreg

/-- **Distributional BRRY (2014) parameterized security bound** on the computable generator
`brryGenerator` (distributional scope only; makes no claim about uniform logspace or `MultiTapeTM`
evaluation complexity): at expansion parameter `brryParam k w d`,
`brryGenerator` is `(2 ^ d)⁻¹`-secure against all width-`w` regular read-once branching programs
on `2 ^ k` bits, with seed length
`O((log w + d + log k) * k) = O((log w + log(1/ε) + log log n) * log n)`
(`seedLen_brryParam_le`). -/
theorem secure_brryGenerator_regular_of_brryParam (k w d : ℕ) :
    (brryGenerator k (brryParam k w d)).Secure (IsRegularReadOnceTest w) ((2 ^ d)⁻¹) := by
  refine fun A hA => (secure_brryGenerator_regular k (brryParam k w d) w A hA).trans ?_
  have hsqrt : √(w : ℝ) ≤ (w : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg w, by exact_mod_cast Nat.le_self_pow two_ne_zero w⟩
  have hw_pow : (w : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
    exact_mod_cast (Nat.le_succ w).trans (Nat.le_pow_clog one_lt_two (w + 1))
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
    exact_mod_cast (Nat.le_succ k).trans (Nat.le_pow_clog one_lt_two (k + 1))
  have hnum : √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) ≤
      (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
    rw [mul_comm 3, pow_mul]
    calc √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) ≤ (w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) := by gcongr
      _ = (w : ℝ) ^ 3 * (k : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ Nat.clog 2 (w + 1)) ^ 3 * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by gcongr
  have hreal : √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ brryParam k w d) ≤
      ((2 : ℝ) ^ d)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), brryParam, pow_add,
      pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
      show (0 : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) *
        (2 : ℝ) ^ Nat.clog 2 (k + 1) by positivity]
  simpa only [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, Real.coe_sqrt, NNReal.coe_inv] using hreal

/-! ### Section 5: Positive and boundary witnesses -/

/- Positive computable witness: `brryGenerator` and `cayleyStepMap` evaluate directly on concrete
seeds at depths `k = 0, 1` (with `p = 1`), and a non-zero Cayley shift makes the depth-`1`
right-half output bit differ from the left-half output bit. -/
private example :
    let z0 : BitString (seedLen 1 0) := fun _ => true
    let z1 : BitString (seedLen 1 1) := fun i => i.val % 2 == 1
    let eEven : BitString (2 * stepHalfBits 1 1) := fun i => i.val % 2 == 0
    let eOdd : BitString (2 * stepHalfBits 1 1) := fun i => i.val % 2 == 1
    brryGenerator 0 1 z0 ⟨0, by decide⟩ = true ∧
      brryGenerator 1 1 z1 ⟨0, by decide⟩ = false ∧
      brryGenerator 1 1 z1 ⟨1, by decide⟩ = true ∧
      cayleyStepMap 1 1 eEven ⟨0, by decide⟩ = true ∧
      cayleyStepMap 1 1 eOdd ⟨0, by decide⟩ = false ∧
      brryGenerator 1 1 z1 ⟨0, by decide⟩ ≠ brryGenerator 1 1 z1 ⟨1, by decide⟩ := by
  decide

/- Negative and boundary witnesses: small depths `k = 0, 1` fail `Generator.IsExpanding`
(`seedLen 1 0 = 1 = 2 ^ 0` and `seedLen 1 1 = 5 ≥ 2 ^ 1`), and a sink-absorbing 2-state read-once
branching program fails `ReadOnceProgram.IsRegular` (regularity boundary of
`IsRegularReadOnceTest`). -/
private example :
    ¬ (brryGenerator 0 1).IsExpanding ∧
      ¬ (brryGenerator 1 1).IsExpanding ∧
      ∃ P : ReadOnceProgram 1 (Fin 2) Bool, ¬ P.IsRegular := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Generator.IsExpanding, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
    simp [seedLen]
  · have hlog : Nat.log 2 2 = 1 := by decide
    simp [Generator.IsExpanding, seedLen, stepHalfBits, hlog]
  · refine ⟨⟨0, fun _ _ _ => 0, fun s => s == 1⟩, fun h => ?_⟩
    have hcard := h 0 1
    exact absurd hcard (by decide)

end BRRY

end Cslib.Crypto.PRG
