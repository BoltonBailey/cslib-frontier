/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PietrzakVDF.Scheme
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness of word-level Pietrzak VDF in the random-oracle model

This module formalizes the low-order assumption `SignedLowOrderHard` over the full signed-unit
quotient `SignedUnit N := (ZMod N)ˣ ⧸ {±1}` (order `φ(N)/2` for `N ≥ 3`). Boneh–Bünz–Fisch
[2018] explicitly propose this full quotient for RSA and contrast it with the index-two image of
quadratic residues that Pietrzak [2019] uses for safe-prime RSA. The module also proves non-vacuity
and boundary exclusions,
deterministic forking extraction from two distinct challenges at the first dishonest halving round,
and the certified strict-PPT Fiat–Shamir soundness reduction `PietrzakFSSoundness`.

## Main definitions

* `Cslib.Crypto.isSignedLowOrderSolution`, `SignedLowOrderAdversary`, `signedLowOrderGame`,
  `Cslib.Crypto.SignedLowOrderHard`: computational low-order hardness assumption in `SignedUnit N`.
* `Cslib.Crypto.PietrzakVDF.PietrzakFSAdversary`, `pietrzakFSGame`, `PietrzakFSSoundness`:
  adaptive Fiat–Shamir soundness experiment in the word random-oracle model.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSForkingAdversary`: strict-PPT two-pass forking reduction.

## Main results

* `Cslib.Crypto.not_signedLowOrderHard_of_witness`, `not_signedLowOrderHard_const_15`,
  `Cslib.Crypto.signedLowOrderHard_const_le_three`: non-vacuity and boundary exclusions.
* `Cslib.Crypto.PietrzakVDF.isSignedLowOrderSolution_of_fork`: algebraic extraction of a
  `SignedLowOrderHard` witness from two valid verifying transcripts that fork at a dishonest round.
* `Cslib.Crypto.PietrzakVDF.isPPT_pietrzakFSForkingAdversary`: uniform strict PPT certificate
  for the native saved-coin forking reduction.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSGame_succProbability_le`: concrete forking-lemma reduction
  bound connecting `pietrzakFSGame` to `signedLowOrderGame` via `pietrzakFSForkingAdversary`.
* `Cslib.Crypto.SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard`: Fiat–Shamir
  soundness step reducing `PietrzakFSSoundness` to `SignedLowOrderHard`.

## Scope

* VDF sequentiality (parallel-depth lower bounds `< T` / Rivest–Shamir–Wagner time-lock) is out of
  scope because no parallel-depth Turing or circuit complexity model exists in the library yet.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019].
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.PietrzakVDF
open scoped ENNReal NNReal BigOperators

/-! ### Signed-unit low-order assumption (`SignedLowOrderHard`) -/

/-- Valid nontrivial low-order element witness `(u, e)` in `SignedUnit N`: `u` is a canonical
non-identity signed unit (`u ≠ 1`), exponent `2 ≤ e`, and `u ^ e = 1` in `SignedUnit N`. -/
@[expose] def isSignedLowOrderSolution (N : ℕ) (sol : ℕ × ℕ) : Bool :=
  isSignedUnit N sol.1 && decide (sol.1 ≠ 1) && decide (2 ≤ sol.2) &&
    decide (signedPow N sol.1 sol.2 = 1)

theorem isSignedLowOrderSolution_iff {N u e : ℕ} :
    isSignedLowOrderSolution N (u, e) = true ↔
      ∃ hu : isSignedUnit N u = true, signedUnitOf N u hu ≠ 1 ∧ 2 ≤ e ∧
        (signedUnitOf N u hu) ^ e = 1 := by
  unfold isSignedLowOrderSolution
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hu, hne⟩, he⟩, hpow⟩
    have hN := isSignedUnit_one_lt hu
    refine ⟨hu, fun h1 => hne (signedUnitOf_inj hu (isSignedUnit_one hN)
      (h1.trans (signedUnitOf_one hN).symm)), he, ?_⟩
    rw [← signedUnitOf_signedPow hu e]
    simpa only [hpow] using signedUnitOf_one hN
  · rintro ⟨hu, hne, he, hpow⟩
    have hN := isSignedUnit_one_lt hu
    refine ⟨⟨⟨hu, fun h1 => hne (by subst h1; exact signedUnitOf_one hN)⟩, he⟩, ?_⟩
    apply signedUnitOf_inj (isSignedUnit_signedPow hu e) (isSignedUnit_one hN)
    rw [signedUnitOf_signedPow hu e, signedUnitOf_one hN, hpow]

/-- Adversary for the signed-unit low-order problem: receives unary security parameter `n` and
binary modulus `N`, and outputs a candidate pair `(u, e)`. -/
abbrev SignedLowOrderAdversary := ℕ → ℕ → ProbComp (ℕ × ℕ)

/-- Uniform strict-PPT admissibility predicate for `SignedLowOrderAdversary`. -/
abbrev SignedLowOrderAdversary.IsPPT (A : SignedLowOrderAdversary) : Prop :=
  IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun p => A p.1 p.2

/-- Security game for the signed-unit low-order problem on modulus sampler `setup`. -/
@[expose] noncomputable def signedLowOrderGame (setup : ℕ → PMF ℕ) (A : SignedLowOrderAdversary)
    (n : ℕ) : Game := do
  let N ← setup n
  let sol ← ProbComp.eval (A n N)
  return isSignedLowOrderSolution N sol

/-- The **computational signed-unit low-order hardness assumption**: no uniform strict-PPT
adversary finds a nontrivial low-order element `(u, e)` (`u ≠ 1`, `2 ≤ e`, `u ^ e = 1`) in the
full signed-unit quotient `SignedUnit N := (ZMod N)ˣ ⧸ {±1}` generated by `setup`, except
with negligible probability.

This definition is **novel to this library**: it captures low-order hardness in the `{±1}` quotient
`SignedUnit N = (ZMod N)ˣ ⧸ {±1}` (background context in [BonehBunzFisch2018] and [Pietrzak2019];
eliminating the unconditional order-2 element `-1 ∈ (ZMod N)ˣ`), quantifies over an arbitrary
modulus sampler `setup : ℕ → PMF ℕ`, allows binary-encoded exponents `2 ≤ e`, and charges uniform
strict-PPT adversaries (`SignedLowOrderAdversary.IsPPT`). For a product of distinct Blum primes,
the image of quadratic residues has odd order and index two. There is an involution
represented by a mixed-sign CRT root `u² ≡ 1 mod N`, with `u ≢ ±1 mod N`. Computing
`gcd(u - 1, N)` then yields a proper factor. This reasoning does not apply to arbitrary moduli
or representatives satisfying `u² ≡ -1 mod N`. Related to
`StrongRSA` (differing on group structure and order vs root extraction); it is plausible for
safe-prime RSA / unknown-order moduli and false when `setup` emits moduli with known small-order
signed units such as `N = 15`. -/
@[expose] def SignedLowOrderHard (setup : ℕ → PMF ℕ) : Prop :=
  ∀ A : SignedLowOrderAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (signedLowOrderGame setup A n)

/-- Any explicit low-order witness `(u, e)` for a fixed modulus `N` refutes `SignedLowOrderHard`
on the point-mass setup `fun _ => PMF.pure N`. -/
theorem not_signedLowOrderHard_of_witness {N u e : ℕ}
    (hw : isSignedLowOrderSolution N (u, e) = true) :
    ¬ SignedLowOrderHard (fun _ => PMF.pure N) := by
  intro hHard
  let A : SignedLowOrderAdversary := fun _ _ => pure (u, e)
  have hPPT : A.IsPPT := (ComputableInPolyTime.const (u, e)).isPPTOn
  have hneg := hHard A hPPT
  have hsucc : ∀ n, Game.succProbability (signedLowOrderGame (fun _ => PMF.pure N) A n) = 1 := by
    intro n
    simp [signedLowOrderGame, Game.succProbability, A, hw]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Non-vacuity witness: `N = 15` admits the nontrivial signed-unit order-2 element `(4, 2)`
(`4 ≢ ±1 [MOD 15]`, `4 ^ 2 ≡ 1 [MOD 15]`), so `SignedLowOrderHard` is false on `PMF.pure 15`. -/
theorem not_signedLowOrderHard_const_15 : ¬ SignedLowOrderHard (fun _ => PMF.pure 15) :=
  not_signedLowOrderHard_of_witness (by decide : isSignedLowOrderSolution 15 (4, 2) = true)

/-- Boundary exclusion: `-1 ≡ N - 1` is canonicalized modulo `{±1}` and never satisfies
`isSignedLowOrderSolution N (N - 1, e)`. -/
theorem isSignedLowOrderSolution_neg_one (N e : ℕ) :
    isSignedLowOrderSolution N (N - 1, e) = false := by
  by_contra htrue
  have h := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨hu, hne, _⟩ := isSignedLowOrderSolution_iff.mp h
  have hN := isSignedUnit_one_lt hu
  rcases Nat.lt_trichotomy N 2 with h2 | rfl | h2
  · omega
  · simp [signedUnitOf_one] at hne
  · have habs : absMod N (N - 1) = 1 := by
      have hm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
      rw [absMod, hm, Nat.sub_sub_self (by omega), min_eq_right (by omega)]
    have hunit := isSignedUnit_absMod hu
    rw [habs] at hunit
    omega

/-- Boundary exclusion: `0` is never a signed unit and fails `isSignedLowOrderSolution`. -/
theorem isSignedLowOrderSolution_zero (N e : ℕ) :
    isSignedLowOrderSolution N (0, e) = false := by
  simp [isSignedLowOrderSolution, isSignedUnit]
  omega

/-- Boundary exclusion: for `N ≤ 3`, `SignedUnit N` is trivial so no low-order witness exists. -/
theorem isSignedLowOrderSolution_le_three {N : ℕ} (hN : N ≤ 3) (sol : ℕ × ℕ) :
    isSignedLowOrderSolution N sol = false := by
  by_contra htrue
  obtain ⟨hu, hne, _⟩ := isSignedLowOrderSolution_iff.mp (Bool.eq_true_of_not_eq_false htrue)
  have h1 := isSignedUnit_one_lt hu
  have hhalf := absMod_le_half N sol.1
  rw [isSignedUnit_absMod hu] at hhalf
  have hgcd := isSignedUnit_gcd hu
  rcases show sol.1 = 0 ∨ sol.1 = 1 by omega with h0 | h1'
  · rw [h0] at hgcd; simp at hgcd; omega
  · exact hne ((signedUnitOf_congr hu (isSignedUnit_one h1) h1').trans
      (signedUnitOf_one h1))

/-- For every degenerate modulus `N ≤ 3`, `SignedLowOrderHard (fun _ => PMF.pure N)` holds
vacuously because `SignedUnit N` has order `1`. -/
theorem signedLowOrderHard_const_le_three {N : ℕ} (hN : N ≤ 3) :
    SignedLowOrderHard (fun _ => PMF.pure N) := by
  intro A _
  have h0 : ∀ n, Game.succProbability (signedLowOrderGame (fun _ => PMF.pure N) A n) = 0 := by
    intro n
    simp [signedLowOrderGame, Game.succProbability, isSignedLowOrderSolution_le_three hN]
  negligible using fun n => (h0 n).le

namespace PietrzakVDF

/-! ### Algebraic fork witness extraction and bit-length bounds -/

private theorem lowOrder_of_fork_lt {N t curx cury μ r₁ r₂ : ℕ}
    (hx : isSignedUnit N curx = true) (hy : isSignedUnit N cury = true)
    (hμ : isSignedUnit N μ = true) (hne : cury ≠ wordEval N (t + 1) curx) (hlt : r₁ < r₂)
    (h1 : (wordFold N (curx, cury) μ r₁).2 = wordEval N t (wordFold N (curx, cury) μ r₁).1)
    (h2 : (wordFold N (curx, cury) μ r₂).2 = wordEval N t (wordFold N (curx, cury) μ r₂).1) :
    let u := signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))
    isSignedLowOrderSolution N (u, r₂ - r₁) = true := by
  let gx := signedUnitOf N curx hx
  let gy := signedUnitOf N cury hy
  let gμ := signedUnitOf N μ hμ
  have heval_u : isSignedUnit N (wordEval N (t + 1) curx) = true :=
    isSignedUnit_wordIterSquare hx _
  have heval_t1 : signedUnitOf N (wordEval N (t + 1) curx) heval_u = eval gx (2 * 2 ^ t) := by
    rw [eval, ← signedUnitOf_signedPow hx (2 ^ (2 * 2 ^ t))]
    have heq : wordEval N (t + 1) curx = signedPow N curx (2 ^ (2 * 2 ^ t)) := by
      rw [wordEval, wordIterSquare_eq_signedPow hx, Nat.pow_succ, Nat.mul_comm _ 2]
    exact signedUnitOf_congr heval_u _ heq
  have hne_g : gy ≠ eval gx (2 * 2 ^ t) := fun h => hne <|
    signedUnitOf_inj hy heval_u (h.trans heval_t1.symm)
  have hfold_eq (r : ℕ) (hver : (wordFold N (curx, cury) μ r).2 =
      wordEval N t (wordFold N (curx, cury) μ r).1) :
      (foldInstance ⟨gx, gy⟩ gμ r).y = eval (foldInstance ⟨gx, gy⟩ gμ r).x (2 ^ t) := by
    let nx := (wordFold N (curx, cury) μ r).1
    let ny := (wordFold N (curx, cury) μ r).2
    have hnx : isSignedUnit N nx = true := isSignedUnit_signedMul (isSignedUnit_signedPow hx r) hμ
    have hny : isSignedUnit N ny = true := isSignedUnit_signedMul (isSignedUnit_signedPow hμ r) hy
    have hfx : (foldInstance ⟨gx, gy⟩ gμ r).x = signedUnitOf N nx hnx := by
      dsimp only [foldInstance]
      rw [← signedUnitOf_signedPow hx r, ← signedUnitOf_signedMul (isSignedUnit_signedPow hx r) hμ]
      exact signedUnitOf_congr _ hnx rfl
    have hfy : (foldInstance ⟨gx, gy⟩ gμ r).y = signedUnitOf N ny hny := by
      dsimp only [foldInstance]
      rw [← signedUnitOf_signedPow hμ r, ← signedUnitOf_signedMul (isSignedUnit_signedPow hμ r) hy]
      exact signedUnitOf_congr _ hny rfl
    rw [hfx, hfy, eval, ← signedUnitOf_signedPow hnx (2 ^ 2 ^ t)]
    refine signedUnitOf_congr _ _ (hver.trans ?_)
    rw [wordEval, wordIterSquare_eq_signedPow hnx]
  obtain ⟨hne_mid, _, hpow1⟩ := halving_lowOrder_of_fork ⟨gx, gy⟩ (2 ^ t) hne_g hlt
    (hfold_eq r₁ h1) (hfold_eq r₂ h2)
  have hmid_u : isSignedUnit N (wordIterSquare N curx (2 ^ t)) = true :=
    isSignedUnit_wordIterSquare hx _
  have hu : isSignedUnit N (signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))) = true :=
    isSignedUnit_signedMul hμ (isSignedUnit_signedInv hmid_u)
  have hgu : signedUnitOf N (signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))) hu =
      gμ * (eval gx (2 ^ t))⁻¹ := by
    rw [signedUnitOf_signedMul hμ (isSignedUnit_signedInv hmid_u), signedUnitOf_signedInv hmid_u]
    congr 2
    rw [eval, ← signedUnitOf_signedPow hx (2 ^ 2 ^ t)]
    exact signedUnitOf_congr _ _ (wordIterSquare_eq_signedPow hx (2 ^ t))
  have hgu_ne : signedUnitOf N _ hu ≠ 1 := by
    rw [hgu]; intro h
    exact hne_mid (mul_inv_eq_one.mp h)
  dsimp only at hpow1
  have hge_2 : 2 ≤ r₂ - r₁ := by
    by_contra hlt2
    have he1 : r₂ - r₁ = 1 := by omega
    rw [he1, pow_one, ← hgu] at hpow1
    exact hgu_ne hpow1
  refine isSignedLowOrderSolution_iff.mpr ⟨hu, hgu_ne, hge_2, ?_⟩
  rw [hgu, hpow1]

/-- **Algebraic fork extraction**: from two accepted halvings `(x_j, y_j)` of a non-matching
claim `y_j ≠ wordEval N (t + 1) x_j` with common midpoint `μ` and distinct challenges `r₁ ≠ r₂`,
extracts a valid `SignedLowOrderHard` witness `(u, |r₁ - r₂|)`. -/
theorem isSignedLowOrderSolution_of_fork {N t curx cury μ r₁ r₂ : ℕ}
    (hx : isSignedUnit N curx = true) (hy : isSignedUnit N cury = true)
    (hμ : isSignedUnit N μ = true) (hne : cury ≠ wordEval N (t + 1) curx) (hr : r₁ ≠ r₂)
    (h1 : (wordFold N (curx, cury) μ r₁).2 = wordEval N t (wordFold N (curx, cury) μ r₁).1)
    (h2 : (wordFold N (curx, cury) μ r₂).2 = wordEval N t (wordFold N (curx, cury) μ r₂).1) :
    let u := signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))
    let e := if r₁ < r₂ then r₂ - r₁ else r₁ - r₂
    isSignedLowOrderSolution N (u, e) = true := by
  by_cases hlt : r₁ < r₂
  · simpa only [hlt, ↓reduceIte] using lowOrder_of_fork_lt hx hy hμ hne hlt h1 h2
  · have hlt' : r₂ < r₁ := by omega
    simpa only [hlt, ↓reduceIte] using lowOrder_of_fork_lt hx hy hμ hne hlt' h2 h1

/-! ### Deterministic dishonest-round finder -/

/-- Witness returned by `findDishonestRound`. -/
structure DishonestWitness where
  /-- Whether a dishonest round was found. -/
  found : Bool
  /-- First dishonest halving round index `j < k`. -/
  round : ℕ
  /-- Sub-instance input `x_j` at round `j`. -/
  curX : ℕ
  /-- Sub-instance output `y_j` at round `j`. -/
  curY : ℕ
  /-- Submitted halving midpoint `μ_j` at round `j`. -/
  midpoint : ℕ
  deriving DecidableEq

/-- Polynomial-time encoding of `DishonestWitness`. -/
enc_structure encDishonestWitness : DishonestWitness where
  found : encBool, round : encUnary, curX : encNat, curY : encNat, midpoint : encNat

/-- Accumulator state while scanning halving rounds `0 .. k - 1`:
`(stepIdx, curX, curY, witness)`. -/
private abbrev DishonestScan := ℕ × ℕ × ℕ × DishonestWitness

/-- Bit-string encoding of `DishonestScan`. -/
private abbrev encDishonestScan : DishonestScan ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat encDishonestWitness))

/-- One scan step in `findDishonestRound`. -/
private def findDishonestRoundStep (N k : ℕ) (π r : List ℕ)
    (acc : DishonestScan) : DishonestScan :=
  if acc.2.2.2.found then (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
  else
    let μ := π.getD acc.1 0
    let ri := r.getD acc.1 0
    let next := wordFold N (acc.2.1, acc.2.2.1) μ ri
    let nextValid := decide (next.2 = wordEval N (k - (acc.1 + 1)) next.1)
    let w := if nextValid then ⟨true, acc.1, acc.2.1, acc.2.2.1, μ⟩ else acc.2.2.2
    (acc.1 + 1, next.1, next.2, w)

/-- Deterministically locate the first halving round `j < k` where `(curX, curY)` disagrees with
`wordEval N (k - j) curX` while the folded next pair agrees with `wordEval N (k - (j + 1))`. -/
@[expose] def findDishonestRound (N k x y : ℕ) (π r : List ℕ) : DishonestWitness :=
  let (_, _, _, witness) := Nat.iterate
    (fun (stepIdx, curX, curY, witness) =>
      if witness.found then (stepIdx + 1, curX, curY, witness)
      else
        let μ := π.getD stepIdx 0
        let ri := r.getD stepIdx 0
        let next := wordFold N (curX, curY) μ ri
        let nextValid := decide (next.2 = wordEval N (k - (stepIdx + 1)) next.1)
        let w := if nextValid then ⟨true, stepIdx, curX, curY, μ⟩ else witness
        (stepIdx + 1, next.1, next.2, w))
    k (0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩)
  witness

private theorem wordEval_zero_of_unit {N x : ℕ} (hx : isSignedUnit N x = true) :
    wordEval N 0 x = signedMul N x x := by
  simp [wordEval, wordIterSquare, Function.iterate_one, isSignedUnit_absMod hx]

private theorem findDishonestRound_scan (N k x y : ℕ) (π r : List ℕ)
    (hπ : π.length = k) (hr : r.length = k) (hne0 : absMod N y ≠ wordEval N k (absMod N x))
    (m : ℕ) (hm : m ≤ k) :
    let scan := Nat.iterate (findDishonestRoundStep N k π r) m
      (0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩)
    scan.1 = m ∧
    (scan.2.2.2.found = false →
      (scan.2.1, scan.2.2.1) = ((π.zip r).take m).foldl
        (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
      scan.2.2.1 ≠ wordEval N (k - m) scan.2.1) ∧
    (scan.2.2.2.found = true →
      scan.2.2.2.round < m ∧ scan.2.2.2.midpoint = π.getD scan.2.2.2.round 0 ∧
      (scan.2.2.2.curX, scan.2.2.2.curY) =
        ((π.zip r).take scan.2.2.2.round).foldl
          (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
      scan.2.2.2.curY ≠ wordEval N (k - scan.2.2.2.round) scan.2.2.2.curX ∧
      (wordFold N (scan.2.2.2.curX, scan.2.2.2.curY) scan.2.2.2.midpoint
          (r.getD scan.2.2.2.round 0)).2 =
        wordEval N (k - (scan.2.2.2.round + 1))
          (wordFold N (scan.2.2.2.curX, scan.2.2.2.curY) scan.2.2.2.midpoint
            (r.getD scan.2.2.2.round 0)).1) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, List.take_zero, List.foldl_nil]
    exact ⟨trivial, fun _ => ⟨trivial, hne0⟩, fun h => by simp at h⟩
  | succ m ih =>
    obtain ⟨hidx, hfalse, htrue⟩ := ih (Nat.le_of_succ_le hm)
    rw [Function.iterate_succ_apply']
    set sc := Nat.iterate (findDishonestRoundStep N k π r) m
      (0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩)
    by_cases hf : sc.2.2.2.found = true
    · obtain ⟨hrnd, hmid, hfold, hneq, hok⟩ := htrue hf
      simp only [findDishonestRoundStep, hf, ↓reduceIte]
      exact ⟨by simp [hidx], fun h => by simp at h,
        fun _ => ⟨by omega, hmid, hfold, hneq, hok⟩⟩
    · have hf' : sc.2.2.2.found = false := Bool.eq_false_iff.mpr hf
      obtain ⟨hfold, hneq⟩ := hfalse hf'
      have hzip : m < (π.zip r).length := by simp [List.length_zip, hπ, hr]; omega
      have hzip_m : (π.zip r)[m]'hzip = (π.getD m 0, r.getD m 0) := by
        simp [List.getD_eq_getElem?_getD, hπ, hr, show m < k by omega]
      have hfold_succ : ((π.zip r).take (m + 1)).foldl
          (fun cur (p : ℕ × ℕ) => wordFold N cur p.1 p.2) (absMod N x, absMod N y) =
          wordFold N (sc.2.1, sc.2.2.1) (π.getD m 0) (r.getD m 0) := by
        rw [List.take_succ_eq_append_getElem hzip, List.foldl_concat, hzip_m, ← hfold]
      simp only [findDishonestRoundStep, hf', Bool.false_eq_true, ↓reduceIte, hidx]
      by_cases hvalid : decide ((wordFold N (sc.2.1, sc.2.2.1) (π.getD m 0) (r.getD m 0)).2 =
          wordEval N (k - (m + 1)) (wordFold N (sc.2.1, sc.2.2.1) (π.getD m 0)
            (r.getD m 0)).1) = true
      · simp only [hvalid, ↓reduceIte]
        exact ⟨trivial, fun h => by simp at h, fun _ =>
          ⟨Nat.lt_succ_self m, trivial, hfold, hneq, decide_eq_true_eq.mp hvalid⟩⟩
      · have hvalid' : decide _ = false := Bool.eq_false_iff.mpr hvalid
        simp only [hvalid', Bool.false_eq_true, ↓reduceIte, hf']
        exact ⟨trivial, fun _ => ⟨hfold_succ.symm, decide_eq_false_iff_not.mp hvalid'⟩,
          fun h => by simp at h⟩

private theorem isSignedUnit_wordFold {N : ℕ} {cur : ℕ × ℕ} {μ : ℕ} (r : ℕ)
    (h1 : isSignedUnit N cur.1 = true) (h2 : isSignedUnit N cur.2 = true)
    (hμ : isSignedUnit N μ = true) :
    isSignedUnit N (wordFold N cur μ r).1 = true ∧
      isSignedUnit N (wordFold N cur μ r).2 = true :=
  ⟨isSignedUnit_signedMul (isSignedUnit_signedPow h1 r) hμ,
   isSignedUnit_signedMul (isSignedUnit_signedPow hμ r) h2⟩

/-- If `wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true` yet `y ≠ wordEval N k x`, then
`findDishonestRound N k x y π r` finds a round `j < k` with `found = true`, valid units along
the prefix, `curY ≠ wordEval N (k - j) curX`, and verified next round `j + 1`. -/
theorem findDishonestRound_spec {N k x y : ℕ} {π r : List ℕ}
    (hver : wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true) (hne : y ≠ wordEval N k x) :
    let w := findDishonestRound N k x y π r
    w.found = true ∧ w.round < k ∧ w.midpoint = π.getD w.round 0 ∧
      isSignedUnit N w.curX = true ∧ isSignedUnit N w.curY = true ∧
      isSignedUnit N w.midpoint = true ∧
      w.curY ≠ wordEval N (k - w.round) w.curX ∧
      (wordFold N (w.curX, w.curY) w.midpoint (r.getD w.round 0)).2 =
        wordEval N (k - (w.round + 1))
          (wordFold N (w.curX, w.curY) w.midpoint (r.getD w.round 0)).1 := by
  have hva := hver
  unfold wordVerify at hva
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hva
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hπ⟩, hr⟩, hπu⟩, hfin⟩ := hva
  have hne0 : absMod N y ≠ wordEval N k (absMod N x) := by
    rwa [isSignedUnit_absMod hx, isSignedUnit_absMod hy]
  have hfold_u : ∀ (l : List (ℕ × ℕ)) (init : ℕ × ℕ),
      isSignedUnit N init.1 = true → isSignedUnit N init.2 = true →
      (∀ p ∈ l, isSignedUnit N p.1 = true) →
      isSignedUnit N (l.foldl (fun cur p => wordFold N cur p.1 p.2) init).1 = true ∧
        isSignedUnit N (l.foldl (fun cur p => wordFold N cur p.1 p.2) init).2 = true := by
    intro l init h1 h2 hl
    induction l generalizing init h1 h2 with
    | nil => exact ⟨h1, h2⟩
    | cons p ps ih =>
      have hstep := isSignedUnit_wordFold p.2 h1 h2 (hl p (List.mem_cons_self ..))
      exact ih _ hstep.1 hstep.2 fun q hq => hl q (List.mem_cons_of_mem _ hq)
  obtain ⟨_, hfalse, htrue⟩ := findDishonestRound_scan N k x y π r hπ hr hne0 k le_rfl
  have hfound : (findDishonestRound N k x y π r).found = true := by
    by_contra hf
    obtain ⟨hfold, hneq⟩ := hfalse (Bool.eq_false_iff.mpr hf)
    have htake : (π.zip r).take k = π.zip r := by
      rw [List.take_of_length_le]; simp [List.length_zip, hπ, hr]
    rw [htake] at hfold
    have hu_full := hfold_u (π.zip r) (absMod N x, absMod N y)
      (by simpa [isSignedUnit_absMod hx] using hx)
      (by simpa [isSignedUnit_absMod hy] using hy)
      fun p hp => hπu p.1 (List.of_mem_zip hp).1
    rw [← hfold] at hfin hu_full
    exact hneq (by simpa only [Nat.sub_self, wordEval_zero_of_unit hu_full.1] using hfin)
  have hfd : findDishonestRound N k x y π r =
      (Nat.iterate (findDishonestRoundStep N k π r) k
        (0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩)).2.2.2 := rfl
  obtain ⟨hrnd, hmid, hfold, hneq, hok⟩ := htrue hfound
  have hu_pair := hfold_u ((π.zip r).take (findDishonestRound N k x y π r).round)
    (absMod N x, absMod N y) (by simpa [isSignedUnit_absMod hx] using hx)
    (by simpa [isSignedUnit_absMod hy] using hy) fun p hp =>
      hπu p.1 (List.of_mem_zip (List.mem_of_mem_take hp)).1
  rw [hfd] at hu_pair
  rw [← hfold] at hu_pair
  have hmu : isSignedUnit N (findDishonestRound N k x y π r).midpoint = true := by
    rw [hfd, hmid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    exact hπu _ (List.getElem_mem (by omega))
  exact ⟨hfound, hrnd, hmid, hu_pair.1, hu_pair.2, hmu, hneq, hok⟩

private theorem length_encDishonestScan_le {N L km : ℕ} {sc : DishonestScan} (π : List ℕ)
    (hNL : (encNat N).length ≤ L) (hπL : (encList encNat π).length ≤ L)
    (hstep : sc.1 ≤ km) (hx : sc.2.1 ≤ N) (hy : sc.2.2.1 ≤ N)
    (hrnd : sc.2.2.2.round ≤ sc.1) (hwx : sc.2.2.2.curX ≤ N) (hwy : sc.2.2.2.curY ≤ N)
    (hwμ : sc.2.2.2.midpoint = 0 ∨ sc.2.2.2.midpoint ∈ π) :
    (encDishonestScan sc).length ≤ 4 * km + 10 * L + 16 := by
  have hx' := (length_encNat_mono hx).trans hNL
  have hy' := (length_encNat_mono hy).trans hNL
  have hwx' := (length_encNat_mono hwx).trans hNL
  have hwy' := (length_encNat_mono hwy).trans hNL
  have hwμ' : (encNat sc.2.2.2.midpoint).length ≤ L + 1 := by
    rcases hwμ with h0 | hmem
    · simp [h0, encNat_apply]
    · exact (length_le_encList_of_mem encNat hmem).trans (by omega)
  enc_len [encDishonestScan, encDishonestWitness_apply]

private abbrev ScanStepIn := ((ℕ × ℕ) × (List ℕ × List ℕ)) × DishonestScan

private abbrev encScanStepIn : ScanStepIn ↪ List Bool :=
  encProd (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
    encDishonestScan

private theorem findDishonestRoundStep_param {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun q : ScanStepIn =>
        findDishonestRoundStep q.1.1.2 (rounds q.1.1.1) q.1.2.1 q.1.2.2 q.2)
      encScanStepIn encDishonestScan := by
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  have hexp : ComputableInPolyTime
      (fun q : ScanStepIn => 2 ^ (rounds q.1.1.1 - (q.2.1 + 1))) encScanStepIn encUnary := by
    refine ComputableInPolyTime.two_pow_unary (by polytime)
      (PolyBounded.of_forall_le c d fun q => ?_)
    refine (Nat.pow_le_pow_right (by decide) (by omega)).trans ((hle q.1.1.1).trans ?_)
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [encScanStepIn, id_eq]) d)
  have heval : ComputableInPolyTime
      (fun q : ScanStepIn =>
        wordIterSquare q.1.1.2
          (wordFold q.1.1.2 (q.2.2.1, q.2.2.2.1) (q.1.2.1.getD q.2.1 0)
            (q.1.2.2.getD q.2.1 0)).1
          (2 ^ (rounds q.1.1.1 - (q.2.1 + 1)))) encScanStepIn encNat :=
    computableInPolyTime_wordIterSquare.comp
      (by polytime : ComputableInPolyTime (fun q : ScanStepIn =>
        ((q.1.1.2, (wordFold q.1.1.2 (q.2.2.1, q.2.2.2.1) (q.1.2.1.getD q.2.1 0)
          (q.1.2.2.getD q.2.1 0)).1), 2 ^ (rounds q.1.1.1 - (q.2.1 + 1))))
        encScanStepIn _)
  realize_ppt [findDishonestRoundStep, wordEval, encScanStepIn, encDishonestScan]

private abbrev FindDishonestIn := (ℕ × ℕ) × (ℕ × ℕ) × (List ℕ × List ℕ)

private abbrev encFindDishonestIn : FindDishonestIn ↪ List Bool :=
  encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))

private def dishonestScanInv (rounds : ℕ → ℕ) (p : FindDishonestIn) (i : ℕ)
    (sc : DishonestScan) : Prop :=
  i ≤ rounds p.1.1 ∧ sc.1 = i ∧ sc.2.1 ≤ p.1.2 ∧ sc.2.2.1 ≤ p.1.2 ∧
    sc.2.2.2.round ≤ i ∧ sc.2.2.2.curX ≤ p.1.2 ∧ sc.2.2.2.curY ≤ p.1.2 ∧
    (sc.2.2.2.midpoint = 0 ∨ sc.2.2.2.midpoint ∈ p.2.2.1)

private theorem dishonestScanInv_step {rounds : ℕ → ℕ} {p : FindDishonestIn} {i : ℕ}
    {sc : DishonestScan} (hi : i + 1 ≤ rounds p.1.1) (hinv : dishonestScanInv rounds p i sc) :
    dishonestScanInv rounds p (i + 1)
      (findDishonestRoundStep p.1.2 (rounds p.1.1) p.2.2.1 p.2.2.2 sc) := by
  rcases hinv with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [dishonestScanInv, findDishonestRoundStep] at *
  split_ifs <;> dsimp only
  · exact ⟨hi, by omega, h2, h3, by omega, h5, h6, h7⟩
  · have hbd := wordFold_le_modulus p.1.2 (sc.2.1, sc.2.2.1)
      (p.2.2.1.getD sc.1 0) (p.2.2.2.getD sc.1 0)
    have hm : p.2.2.1.getD sc.1 0 = 0 ∨ p.2.2.1.getD sc.1 0 ∈ p.2.2.1 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : p.2.2.1[sc.1]? with
      | none => exact .inl rfl
      | some _ => exact .inr (List.mem_of_getElem? hget)
    exact ⟨hi, by omega, hbd.1, hbd.2, by omega, h2, h3, hm⟩
  · have hbd := wordFold_le_modulus p.1.2 (sc.2.1, sc.2.2.1)
      (p.2.2.1.getD sc.1 0) (p.2.2.2.getD sc.1 0)
    exact ⟨hi, by omega, hbd.1, hbd.2, by omega, h5, h6, h7⟩

/-- `findDishonestRound` runs in deterministic polynomial time when `2 ^ rounds n` is
polynomially bounded. -/
theorem computableInPolyTime_findDishonestRound {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) × (List ℕ × List ℕ) =>
        findDishonestRound p.1.2 (rounds p.1.1) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd (encProd encUnary encNat)
        (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat))))
      encDishonestWitness := by
  change ComputableInPolyTime
    (fun p : FindDishonestIn =>
      findDishonestRound p.1.2 (rounds p.1.1) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    encFindDishonestIn encDishonestWitness
  have hcount : ComputableInPolyTime (fun p : FindDishonestIn => rounds p.1.1)
      encFindDishonestIn encUnary := by polytime
  obtain ⟨hiter, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := fun p : FindDishonestIn => (p.1, p.2.2))
    (count := fun p : FindDishonestIn => rounds p.1.1)
    (init := fun p : FindDishonestIn =>
      ((0, absMod p.1.2 p.2.1.1, absMod p.1.2 p.2.1.2, ⟨false, 0, 0, 0, 0⟩) : DishonestScan))
    (step := fun q sc => findDishonestRoundStep q.1.2 (rounds q.1.1) q.2.1 q.2.2 sc)
    (encIn := encFindDishonestIn)
    (by polytime) hcount (by polytime) (findDishonestRoundStep_param hrounds hbudget)
    (dishonestScanInv rounds)
    (fun p => ⟨Nat.zero_le _, rfl,
      by have := absMod_le_half p.1.2 p.2.1.1; dsimp only; omega,
      by have := absMod_le_half p.1.2 p.2.1.2; dsimp only; omega,
      le_rfl, Nat.zero_le _, Nat.zero_le _, .inl rfl⟩)
    (fun _ _ _ hi hinv => dishonestScanInv_step hi hinv)
    (size := fun p => 4 * rounds p.1.1 + 10 * (encFindDishonestIn p).length + 16)
    (by growth_poly)
    (fun p _ sc hi ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ =>
      length_encDishonestScan_le p.2.2.1 (by enc_len [encFindDishonestIn])
        (by enc_len [encFindDishonestIn]) (by omega) h2 h3 (by omega) h5 h6 h7)
  exact (by polytime : ComputableInPolyTime (fun sc : DishonestScan => sc.2.2.2)
    encDishonestScan encDishonestWitness).comp hiter

/-! ### Fiat–Shamir soundness game -/

/-- Uniform oracle-PPT adversary breaking Fiat–Shamir soundness of word-level Pietrzak VDF. -/
abbrev PietrzakFSAdversary := ℕ → ℕ → FunctionOracleComp Unit (ℕ × ℕ × VdfProof)

/-- Uniform strict oracle-PPT admissibility predicate for `PietrzakFSAdversary`. -/
abbrev PietrzakFSAdversary.IsOraclePPT (A : PietrzakFSAdversary) : Prop :=
  IsOraclePPTOn (encProd encUnary encNat) (encProd encNat (encProd encNat encVdfProof))
    fun p => A p.1 p.2

/-- Fiat–Shamir soundness game in the word random-oracle model: given `N ← setup n`, the
adversary queries `wordHashHandler (challengeBits n)` and outputs `(x, y, prf)`; it wins when
`wordFSVerify` accepts `(N, x, y, prf)` against the shared cache and
`y ≠ wordEval N (rounds n) x`. -/
@[expose] noncomputable def pietrzakFSGame (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    (A : PietrzakFSAdversary) (n : ℕ) : Game := do
  let N ← setup n
  let ((x, y, prf), cache) ←
    ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []
  let (acc, _) ← ProbOracleComp.runWith (wordHashHandler (challengeBits n))
    (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache
  return acc && decide (y ≠ wordEval N (rounds n) x)

/-- Fiat–Shamir soundness of Pietrzak VDF for setup `setup`, round schedule `rounds`, and
challenge bit-width `challengeBits`. -/
@[expose] def PietrzakFSSoundness (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ) : Prop :=
  ∀ A : PietrzakFSAdversary, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (pietrzakFSGame setup rounds challengeBits A n)

/-! ### Native saved-coin forking pass and reduction adversary -/

/-- Total polynomial-time decoder for `(x, y, prf)`. -/
private def vdfOutputDecoder : Decoder (encProd encNat (encProd encNat encVdfProof)) :=
  Decoder.nat.pair (Decoder.nat.pair vdfProofDecoder)

/-- One cached oracle entry in a native Pietrzak forking pass. -/
private structure VdfForkEntry where
  /-- Encoded query word. -/
  query : List Bool
  /-- Challenge reply word. -/
  answer : List Bool
  /-- Zero-based index of this fresh query. -/
  index : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkEntry`. -/
private enc_structure encVdfForkEntry : VdfForkEntry where
  query : encBits, answer : encBits, index : encUnary

/-- Native oracle-table state of a Pietrzak forking pass. -/
private structure VdfForkState where
  /-- Recorded distinct queries (newest first). -/
  table : List VdfForkEntry
  /-- Number of distinct queries made so far. -/
  count : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkState`. -/
private enc_structure encVdfForkState : VdfForkState where
  table : (encList encVdfForkEntry), count : encUnary

/-- Input to one native pass of the Pietrzak Fiat–Shamir forking reduction. -/
private structure VdfForkPassInput where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- RSA or unknown-order modulus. -/
  modulus : ℕ
  /-- Adversary's saved coin tape. -/
  tape : List Bool
  /-- Presampled bank of oracle reply words. -/
  answers : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkPassInput`. -/
private enc_structure encVdfForkPassInput : VdfForkPassInput where
  secParam : encUnary, modulus : encNat, tape : encBits, answers : (encList encBits)

/-- Output of one native Pietrzak forking pass. -/
structure VdfForkPassOut where
  /-- One-based fork position (`0` for none). -/
  tag : ℕ
  /-- Dishonest halving round `j < rounds n`. -/
  round : ℕ
  /-- Sub-instance input `x_j`. -/
  curX : ℕ
  /-- Sub-instance output `y_j`. -/
  curY : ℕ
  /-- Midpoint `μ_j` submitted at round `j`. -/
  midpoint : ℕ
  /-- Challenge `r_j` received at round `j`. -/
  challenge : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkPassOut`. -/
enc_structure encVdfForkPassOut : VdfForkPassOut where
  tag : encUnary, round : encUnary, curX : encNat, curY : encNat, midpoint : encNat,
  challenge : encNat

private abbrev VdfStepIn := List (List Bool) × (Unit × List Bool) × VdfForkState

private def encVdfStepIn : VdfStepIn ↪ List Bool :=
  encProd (encList encBits) (encProd (encProd encUnit encBits) encVdfForkState)

private def vdfForkFreshFrom (p : VdfStepIn × List Bool) : List Bool × VdfForkState :=
  (p.2, ⟨⟨p.1.2.1.2, p.2, p.1.2.2.count⟩ :: p.1.2.2.table, p.1.2.2.count + 1⟩)

private def vdfForkSkipWith (p : VdfStepIn × List Bool) : List Bool × VdfForkState :=
  (p.2, p.1.2.2)

private def vdfForkStepProj (x : VdfStepIn) : List Bool × VdfForkState :=
  (x.2.2.table.find? (fun e => e.query == x.2.1.2)).elim
    ((x.1[x.2.2.count]?).elim (vdfForkSkipWith (x, [])) fun ans => vdfForkFreshFrom (x, ans))
    fun e => vdfForkSkipWith (x, e.answer)

/-- Deterministic answer-bank lookup/programming step on `VdfForkState`. -/
private def vdfForkStep (answers : List (List Bool)) (req : Unit × List Bool) (st : VdfForkState) :
    List Bool × VdfForkState :=
  match st.table.find? (fun e => e.query == req.2) with
  | some e => (e.answer, st)
  | none =>
    match answers[st.count]? with
    | some ans => (ans, ⟨⟨req.2, ans, st.count⟩ :: st.table, st.count + 1⟩)
    | none => ([], st)

private theorem vdfForkStep_eq_proj (x : VdfStepIn) :
    vdfForkStep x.1 x.2.1 x.2.2 = vdfForkStepProj x := by
  rcases x with ⟨answers, req, st⟩
  simp only [vdfForkStep, vdfForkStepProj]
  cases st.table.find? (fun e => e.query == req.2) with
  | some e => rfl
  | none => cases answers[st.count]? <;> rfl

private theorem computableInPolyTime_vdfForkStep :
    ComputableInPolyTime
      (fun p : List (List Bool) × (Unit × List Bool) × VdfForkState =>
        vdfForkStep p.1 p.2.1 p.2.2)
      (encProd (encList encBits) (encProd (encProd encUnit encBits) encVdfForkState))
      (encProd encBits encVdfForkState) := by
  change ComputableInPolyTime (fun p : VdfStepIn => vdfForkStep p.1 p.2.1 p.2.2)
    encVdfStepIn (encProd encBits encVdfForkState)
  rw [show (fun p : VdfStepIn => vdfForkStep p.1 p.2.1 p.2.2) = vdfForkStepProj from
    funext vdfForkStep_eq_proj]
  have hanswer : ComputableInPolyTime (fun x : VdfStepIn => x.1[x.2.2.count]?)
      encVdfStepIn (encOption encBits) :=
    ComputableInPolyTime.getElem? (by polytime) (by polytime)
  realize_ppt [vdfForkStepProj, vdfForkFreshFrom, vdfForkSkipWith, encVdfStepIn]

attribute [local fun_prop] computableInPolyTime_vdfForkStep

private theorem length_le_encList_bits {w : List Bool} {ws : List (List Bool)}
    (hw : w ∈ ws) : w.length ≤ (encList encBits ws).length := by
  simpa [encBits_apply] using length_le_encList_of_mem encBits hw

private theorem length_encVdfForkState_cons_le (e : VdfForkEntry) (t : List VdfForkEntry) (c : ℕ) :
    (encVdfForkState ⟨e :: t, c + 1⟩).length ≤
      (encVdfForkState ⟨t, c⟩).length + 4 * (encVdfForkEntry e).length + 3 := by
  simp only [encVdfForkState_apply, length_encProd, length_encList, List.map_cons, List.sum_cons,
    encUnary_apply, List.length_replicate]
  omega

private theorem length_encVdfForkEntry_le (q ans : List Bool) (idx : ℕ) :
    (encVdfForkEntry ⟨q, ans, idx⟩).length = 2 * q.length + 2 * ans.length + idx + 2 := by
  simp only [encVdfForkEntry_apply, length_encProd, encBits_apply, encUnary_apply,
    List.length_replicate]
  omega

private def VdfForkInvariant (answers : List (List Bool)) (st : VdfForkState) : Prop :=
  st.count ≤ answers.length ∧
    (∀ e ∈ st.table, e.index < st.count ∧ answers[e.index]? = some e.answer)

private theorem vdfForkStep_preserve (answers : List (List Bool)) (req : Unit × List Bool)
    (st : VdfForkState) (hinv : VdfForkInvariant answers st) :
    let res := vdfForkStep answers req st
    VdfForkInvariant answers res.2 ∧
      res.1.length ≤ 32 * (req.2.length + (encList encBits answers).length + 1) ∧
      (encVdfForkState res.2).length ≤ (encVdfForkState st).length +
        32 * (req.2.length + (encList encBits answers).length + 1) := by
  rcases st with ⟨tab, cnt⟩
  rcases hinv with ⟨hcnt, hent⟩
  have hla : answers.length ≤ (encList encBits answers).length :=
    Cslib.Encoding.length_le_length_encList encBits answers
  simp only [vdfForkStep]
  cases hfind : tab.find? (fun e => e.query == req.2) with
  | some e =>
    have he := length_le_encList_bits
      (List.mem_of_getElem? (hent e (List.mem_of_find?_eq_some hfind)).2)
    exact ⟨⟨hcnt, hent⟩, by dsimp only; omega, by dsimp only; omega⟩
  | none =>
    cases hans : answers[cnt]? with
    | none => exact ⟨⟨hcnt, hent⟩, by simp, by dsimp only; omega⟩
    | some ans =>
      have hlt : cnt < answers.length := (List.getElem?_eq_some_iff.mp hans).1
      have ha := length_le_encList_bits (List.mem_of_getElem? hans)
      have h1 := length_encVdfForkState_cons_le ⟨req.2, ans, cnt⟩ tab cnt
      have h2 := length_encVdfForkEntry_le req.2 ans cnt
      refine ⟨⟨by simp; omega, fun e' he' => ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
      rcases List.mem_cons.mp he' with rfl | hold
      · exact ⟨Nat.lt_succ_self _, hans⟩
      · exact ⟨Nat.lt_succ_of_lt (hent e' hold).1, (hent e' hold).2⟩

/-- Native saved-coin oracle replay for a Pietrzak adversary over `VdfForkState`. -/
private noncomputable def vdfRunReplay {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (inp : VdfForkPassInput) :
    ProbComp (List Bool × VdfForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
      (fun req st => pure (vdfForkStep inp.answers req st)))
    (Turing.MultiTapePTM.runCoins machine (fun op word => ProbOracleComp.query (op, word)) inp.tape
      (encProd encUnary encNat (inp.secParam, inp.modulus)))).run ⟨[], 0⟩

/-- Uniform strict PPT certificate for `vdfRunReplay`. -/
private theorem isPPTOn_vdfRunReplay {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) :
    IsPPTOn encVdfForkPassInput (encProd encBits encVdfForkState) (vdfRunReplay machine) := by
  have hprep : ComputableInPolyTime (fun inp : VdfForkPassInput =>
      (inp.tape, encProd encUnary encNat (inp.secParam, inp.modulus)))
      encVdfForkPassInput (encProd encBits encBits) := by polytime
  have hhand : IsPPTOn
      (encProd encVdfForkPassInput (encProd (encProd encUnit encBits) encVdfForkState))
      (encProd encBits encVdfForkState)
      (fun ⟨inp, req, st⟩ => pure (vdfForkStep inp.answers req st)) :=
    (computableInPolyTime_vdfForkStep.comp (by polytime : ComputableInPolyTime
      (fun p : VdfForkPassInput × (Unit × List Bool) × VdfForkState =>
        (p.1.answers, (p.2.1, p.2.2))) _ _)).isPPTOn
  have hres : ComputableInPolyTime (fun pair : VdfForkPassInput × List Bool =>
      32 * (pair.2.length + (encList encBits pair.1.answers).length + 1))
      (encProd encVdfForkPassInput encBits) encUnary := by polytime
  refine (Turing.MultiTapePTM.isOraclePPTOn_runCoins machine).run_interpret_preprocess
    (resources := fun inp q => 32 * (q.length + (encList encBits inp.answers).length + 1))
    hprep hhand (.const (⟨[], 0⟩ : VdfForkState))
    (fun inp st => VdfForkInvariant inp.answers st)
    (fun _ => ⟨Nat.zero_le _, fun _ h => by simp at h⟩) hres
    fun inp req st hinv res hmem => ?_
  supp_cases hmem
  exact vdfForkStep_preserve inp.answers req st hinv

/-- Verifier-replay accumulator for Phase 2 of a native Pietrzak forking pass. -/
private structure VdfVerifyScan where
  /-- Current halving round index. -/
  round : ℕ
  /-- Current sub-instance input `x_j`. -/
  curX : ℕ
  /-- Current sub-instance output `y_j`. -/
  curY : ℕ
  /-- Deterministic oracle table state. -/
  forkSt : VdfForkState
  /-- Reversed list of verifier challenges collected so far. -/
  revChal : List ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfVerifyScan`. -/
private enc_structure encVdfVerifyScan : VdfVerifyScan where
  round : encUnary, curX : encNat, curY : encNat, forkSt : encVdfForkState,
  revChal : (encList encNat)

/-- One deterministic verifier halving step against `VdfForkState`. -/
private def vdfVerifyScanStep (challengeBits : ℕ → ℕ)
    (q : (ℕ × ℕ) × (VdfProof × List (List Bool))) (sc : VdfVerifyScan) : VdfVerifyScan :=
  match q with
  | ((secParam, modulus), (proof, answers)) =>
    let μ := proof.midpoints.getD sc.round 0
    let query := encVdfChallengeQuery ⟨modulus, sc.round, sc.curX, sc.curY, μ⟩
    let step := vdfForkStep answers ((), query) sc.forkSt
    let r := ofBits (step.1.take (challengeBits secParam))
    let next := wordFold modulus (sc.curX, sc.curY) μ r
    ⟨sc.round + 1, next.1, next.2, step.2, r :: sc.revChal⟩

private abbrev VdfVerifyStepIn := ((ℕ × ℕ) × (VdfProof × List (List Bool))) × VdfVerifyScan

private abbrev encVdfVerifyStepIn : VdfVerifyStepIn ↪ List Bool :=
  encProd (encProd (encProd encUnary encNat) (encProd encVdfProof (encList encBits)))
    encVdfVerifyScan

private theorem vdfVerifyScanStep_param {challengeBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime (fun p : VdfVerifyStepIn => vdfVerifyScanStep challengeBits p.1 p.2)
      encVdfVerifyStepIn encVdfVerifyScan := by
  have hstep : ComputableInPolyTime
      (fun p : VdfVerifyStepIn =>
        vdfForkStep p.1.2.2
          ((), encVdfChallengeQuery ⟨p.1.1.2, p.2.round, p.2.curX, p.2.curY,
            p.1.2.1.midpoints.getD p.2.round 0⟩) p.2.forkSt)
      encVdfVerifyStepIn (encProd encBits encVdfForkState) :=
    computableInPolyTime_vdfForkStep.comp
      (by polytime : ComputableInPolyTime
        (fun p : VdfVerifyStepIn =>
          (p.1.2.2, (((), encVdfChallengeQuery ⟨p.1.1.2, p.2.round, p.2.curX, p.2.curY,
            p.1.2.1.midpoints.getD p.2.round 0⟩), p.2.forkSt))) encVdfVerifyStepIn _)
  polytime [vdfVerifyScanStep]

private theorem length_encVdfChallengeQuery_le (N r x y μ : ℕ) :
    (encVdfChallengeQuery ⟨N, r, x, y, μ⟩).length ≤
      16 * (encNat N).length + 4 * r + 8 * (encNat x).length + 4 * (encNat y).length +
        2 * (encNat μ).length + 16 := by
  enc_len [encVdfChallengeQuery_apply]

private theorem length_encVdfVerifyScan_le (sc : VdfVerifyScan) :
    (encVdfVerifyScan sc).length ≤
      2 * sc.round + 4 * (encNat sc.curX).length + 8 * (encNat sc.curY).length +
        16 * (encVdfForkState sc.forkSt).length + 16 * (encList encNat sc.revChal).length + 16 := by
  enc_len [encVdfVerifyScan_apply]

private theorem length_vdfVerifyForkStep_le (N r x y μ : ℕ) (answers : List (List Bool))
    (st : VdfForkState) (hxN : x ≤ N) (hyN : y ≤ N) {M : ℕ}
    (hNM : (encNat N).length ≤ M) (hrM : r ≤ M) (hμM : (encNat μ).length ≤ M)
    (hansM : (encList encBits answers).length ≤ M) :
    (encVdfForkState (vdfForkStep answers ((), encVdfChallengeQuery ⟨N, r, x, y, μ⟩) st).2).length ≤
      (encVdfForkState st).length + 512 * (M + 1) := by
  rcases st with ⟨tab, cnt⟩
  simp only [vdfForkStep]
  cases tab.find? _ with
  | some _ => dsimp only; omega
  | none =>
    cases hans : answers[cnt]? with
    | none => dsimp only; omega
    | some ans =>
      have hx' := (length_encNat_mono hxN).trans hNM
      have hy' := (length_encNat_mono hyN).trans hNM
      have hq := length_encVdfChallengeQuery_le N r x y μ
      have ha := length_le_encList_bits (List.mem_of_getElem? hans)
      have hcnt : cnt ≤ M := ((List.getElem?_eq_some_iff.mp hans).1.le.trans
        (Cslib.Encoding.length_le_length_encList encBits answers)).trans hansM
      have h1 := length_encVdfForkState_cons_le
        ⟨encVdfChallengeQuery ⟨N, r, x, y, μ⟩, ans, cnt⟩ tab cnt
      have h2 := length_encVdfForkEntry_le (encVdfChallengeQuery ⟨N, r, x, y, μ⟩) ans cnt
      dsimp only
      omega

private abbrev VdfVerifyPassIn := VdfForkPassInput × (List Bool × VdfForkState)

private abbrev encVdfVerifyPassIn : VdfVerifyPassIn ↪ List Bool :=
  encProd encVdfForkPassInput (encProd encBits encVdfForkState)

private def vdfVerifyInv (rounds challengeBits : ℕ → ℕ) (p : VdfVerifyPassIn) (i : ℕ)
    (sc : VdfVerifyScan) : Prop :=
  let N := p.1.modulus
  let dec := vdfOutputDecoder.decode p.2.1
  let k := rounds p.1.secParam
  let w := challengeBits p.1.secParam
  let L := (encVdfVerifyPassIn p).length
  let M := L + (encVdfProof dec.2.2).length + k
  i ≤ k ∧ sc.round = i ∧ sc.curX ≤ N ∧ sc.curY ≤ N ∧
    (encVdfForkState sc.forkSt).length ≤ (encVdfForkState p.2.2).length + i * (512 * (M + 1)) ∧
    (encList encNat sc.revChal).length ≤ i * (2 * w + 1)

private theorem length_encList_cons_nat (a : ℕ) (l : List ℕ) :
    (encList encNat (a :: l)).length = 2 * (encNat a).length + 1 + (encList encNat l).length := by
  simp only [length_encList, List.map_cons, List.sum_cons]

private theorem vdfVerifyInv_step (rounds challengeBits : ℕ → ℕ) (p : VdfVerifyPassIn)
    {i : ℕ} {sc : VdfVerifyScan} (hi : i + 1 ≤ rounds p.1.secParam)
    (hinv : vdfVerifyInv rounds challengeBits p i sc) :
    let dec := vdfOutputDecoder.decode p.2.1
    vdfVerifyInv rounds challengeBits p (i + 1)
      (vdfVerifyScanStep challengeBits
        ((p.1.secParam, p.1.modulus), (dec.2.2, p.1.answers)) sc) := by
  dsimp only [vdfVerifyInv, vdfVerifyScanStep] at hinv ⊢
  rcases hinv with ⟨_, hrnd, hx, hy, hst, hch⟩
  have hNM : (encNat p.1.modulus).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
  have hansM : (encList encBits p.1.answers).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
  let dec := vdfOutputDecoder.decode p.2.1
  let μ := dec.2.2.midpoints.getD sc.round 0
  have hμ_le : (encNat μ).length ≤ (encVdfProof dec.2.2).length + 1 := by
    rw [show μ = dec.2.2.midpoints[sc.round]?.getD 0 from List.getD_eq_getElem?_getD ..]
    cases hget : dec.2.2.midpoints[sc.round]? with
    | none => simp [encNat_apply]
    | some v =>
      have hv := length_le_encList_of_mem encNat (List.mem_of_getElem? hget)
      change (encNat v).length ≤ (encList encNat dec.2.2.midpoints).length + 1
      omega
  let ansStep := (vdfForkStep p.1.answers
    ((), encVdfChallengeQuery ⟨p.1.modulus, sc.round, sc.curX, sc.curY, μ⟩) sc.forkSt).1
  have hfold := wordFold_le_modulus p.1.modulus (sc.curX, sc.curY) μ
    (ofBits (ansStep.take (challengeBits p.1.secParam)))
  let M := (encVdfVerifyPassIn p).length + (encVdfProof dec.2.2).length + rounds p.1.secParam
  have hgrow := length_vdfVerifyForkStep_le p.1.modulus sc.round sc.curX sc.curY μ p.1.answers
    sc.forkSt hx hy (M := M) (by dsimp only [M]; omega) (by dsimp only [M]; omega)
    (by dsimp only [M]; omega) (by dsimp only [M]; omega)
  refine ⟨hi, by simp [hrnd], hfold.1, hfold.2, ?_, ?_⟩
  · rw [Nat.succ_mul i, ← Nat.add_assoc]
    exact hgrow.trans (Nat.add_le_add_right hst _)
  · rw [length_encList_cons_nat, Nat.succ_mul i]
    have hbit := (length_encNat_ofBits_le (ansStep.take (challengeBits p.1.secParam))).trans
      (List.length_take_le _ _)
    dsimp only [ansStep, μ, dec] at hbit
    omega

private theorem computableInPolyTime_vdfVerifyFinalScan {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : VdfVerifyPassIn =>
        let dec := vdfOutputDecoder.decode p.2.1
        Nat.iterate (vdfVerifyScanStep challengeBits ((p.1.secParam, p.1.modulus), (dec.2.2,
          p.1.answers))) (rounds p.1.secParam)
          ⟨0, absMod p.1.modulus dec.1, absMod p.1.modulus dec.2.1, p.2.2, []⟩)
      encVdfVerifyPassIn encVdfVerifyScan := by
  have hdec : ComputableInPolyTime (fun p : VdfVerifyPassIn => vdfOutputDecoder.decode p.2.1)
      encVdfVerifyPassIn (encProd encNat (encProd encNat encVdfProof)) :=
    vdfOutputDecoder.computableInPolyTime.comp (by polytime)
  have hcount : ComputableInPolyTime (fun p : VdfVerifyPassIn => rounds p.1.secParam)
      encVdfVerifyPassIn encUnary := by polytime
  have hprf : ComputableInPolyTime
      (fun p : VdfVerifyPassIn => (vdfOutputDecoder.decode p.2.1).2.2)
      encVdfVerifyPassIn encVdfProof := by polytime
  have hchal' : ComputableInPolyTime (fun p : VdfVerifyPassIn => challengeBits p.1.secParam)
      encVdfVerifyPassIn encUnary := by polytime
  obtain ⟨hiter, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := fun p : VdfVerifyPassIn =>
      ((p.1.secParam, p.1.modulus), ((vdfOutputDecoder.decode p.2.1).2.2, p.1.answers)))
    (count := fun p : VdfVerifyPassIn => rounds p.1.secParam)
    (init := fun p : VdfVerifyPassIn =>
      (⟨0, absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).1,
        absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1, p.2.2, []⟩ : VdfVerifyScan))
    (step := vdfVerifyScanStep challengeBits) (encIn := encVdfVerifyPassIn)
    (by polytime) hcount (by polytime) (vdfVerifyScanStep_param hchal)
    (vdfVerifyInv rounds challengeBits)
    (fun p => by
      have hx0 := absMod_le_half p.1.modulus (vdfOutputDecoder.decode p.2.1).1
      have hy0 := absMod_le_half p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1
      refine ⟨Nat.zero_le _, rfl, by dsimp only; omega, by dsimp only; omega, ?_, by simp⟩
      simp only [Nat.zero_mul, Nat.add_zero, le_rfl])
    (fun _ _ _ hi hinv => vdfVerifyInv_step rounds challengeBits _ hi hinv)
    (size := fun p =>
      2 * rounds p.1.secParam + 28 * (encVdfVerifyPassIn p).length +
        16 * (rounds p.1.secParam * (512 * ((encVdfVerifyPassIn p).length +
          (encVdfProof (vdfOutputDecoder.decode p.2.1).2.2).length +
          rounds p.1.secParam + 1))) +
        16 * (rounds p.1.secParam * (2 * challengeBits p.1.secParam + 1)) + 16)
    (by growth_poly)
    (fun p i sc hi ⟨_, hrnd, hx, hy, hst, hch⟩ => by
      have hNle : (encNat p.1.modulus).length ≤ (encVdfVerifyPassIn p).length := by
        enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
      have hst0 : (encVdfForkState p.2.2).length ≤ (encVdfVerifyPassIn p).length := by
        enc_len [encVdfVerifyPassIn]
      have hx' := (length_encNat_mono hx).trans hNle
      have hy' := (length_encNat_mono hy).trans hNle
      have hm1 := Nat.mul_le_mul_right (512 * ((encVdfVerifyPassIn p).length +
        (encVdfProof (vdfOutputDecoder.decode p.2.1).2.2).length + rounds p.1.secParam + 1)) hi
      have hm2 := Nat.mul_le_mul_right (2 * challengeBits p.1.secParam + 1) hi
      have hscan := length_encVdfVerifyScan_le sc
      omega)
  exact hiter

private abbrev VdfVerifyFinishIn := (ℕ × ℕ) × (ℕ × ℕ) × (VdfProof × VdfVerifyScan)

private abbrev encVdfVerifyFinishIn : VdfVerifyFinishIn ↪ List Bool :=
  encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encProd encVdfProof encVdfVerifyScan))

private def vdfFinishQueryWord
    (q : VdfVerifyFinishIn × (DishonestWitness × List ℕ)) : List Bool :=
  encVdfChallengeQuery ⟨q.1.1.2, q.2.1.round, q.2.1.curX, q.2.1.curY, q.2.1.midpoint⟩

private def vdfVerifyFinish (rounds : ℕ → ℕ) (q : VdfVerifyFinishIn) : VdfForkPassOut :=
  let (n, N) := q.1
  let (x, y) := q.2.1
  let (prf, finalScan) := q.2.2
  let k := rounds n
  let challenges := finalScan.revChal.reverse
  if wordVerify k ⟨N, x, y⟩ prf challenges && decide (y ≠ wordEval N k x) then
    let w := findDishonestRound N k x y prf.midpoints challenges
    let query := vdfFinishQueryWord (q, (w, challenges))
    (finalScan.forkSt.table.find? (fun e => e.query == query)).elim
      ⟨0, 0, 0, 0, 0, 0⟩
      fun e => ⟨e.index + 1, w.round, w.curX, w.curY, w.midpoint, challenges.getD w.round 0⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

private theorem computableInPolyTime_vdfVerifyFinish {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime (vdfVerifyFinish rounds) encVdfVerifyFinishIn encVdfForkPassOut := by
  have heval := computableInPolyTime_wordEval hrounds hbudget
  have hdish := computableInPolyTime_findDishonestRound hrounds hbudget
  realize_ppt [vdfVerifyFinish, vdfFinishQueryWord, encVdfVerifyFinishIn]

/-- Replay Phase 2 verifier + dishonest-round extraction deterministically on `VdfForkState`. -/
private def vdfVerifyPass (rounds challengeBits : ℕ → ℕ)
    (p : VdfForkPassInput × (List Bool × VdfForkState)) : VdfForkPassOut :=
  match p with
  | (inp, (outBits, forkSt)) =>
    let (x, (y, prf)) := vdfOutputDecoder.decode outBits
    let finalScan := Nat.iterate
      (vdfVerifyScanStep challengeBits ((inp.secParam, inp.modulus), (prf, inp.answers)))
      (rounds inp.secParam)
      ⟨0, absMod inp.modulus x, absMod inp.modulus y, forkSt, []⟩
    vdfVerifyFinish rounds ((inp.secParam, inp.modulus), (x, y), (prf, finalScan))

private theorem computableInPolyTime_vdfVerifyPass {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime (vdfVerifyPass rounds challengeBits)
      encVdfVerifyPassIn encVdfForkPassOut := by
  have hdec : ComputableInPolyTime (fun p : VdfVerifyPassIn => vdfOutputDecoder.decode p.2.1)
      encVdfVerifyPassIn (encProd encNat (encProd encNat encVdfProof)) :=
    vdfOutputDecoder.computableInPolyTime.comp (by polytime)
  have hfinal := computableInPolyTime_vdfVerifyFinalScan hrounds hchal
  exact (computableInPolyTime_vdfVerifyFinish hrounds hbudget).comp
    (by polytime : ComputableInPolyTime
      (fun p : VdfVerifyPassIn =>
        ((p.1.secParam, p.1.modulus),
          ((vdfOutputDecoder.decode p.2.1).1, (vdfOutputDecoder.decode p.2.1).2.1),
          ((vdfOutputDecoder.decode p.2.1).2.2, Nat.iterate (vdfVerifyScanStep challengeBits
            ((p.1.secParam, p.1.modulus), ((vdfOutputDecoder.decode p.2.1).2.2, p.1.answers)))
            (rounds p.1.secParam)
            ⟨0, absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).1,
              absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1, p.2.2, []⟩)))
      encVdfVerifyPassIn encVdfVerifyFinishIn)

/-- One full native pass of the Pietrzak Fiat–Shamir forking reduction. -/
private noncomputable def pietrzakFSNativePass {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (inp : VdfForkPassInput) : ProbComp VdfForkPassOut := do
  let res ← vdfRunReplay machine inp
  return vdfVerifyPass rounds challengeBits (inp, res)

/-- Uniform strict PPT certificate for `pietrzakFSNativePass`. -/
private theorem isPPTOn_pietrzakFSNativePass {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    IsPPTOn encVdfForkPassInput encVdfForkPassOut
      (pietrzakFSNativePass machine rounds challengeBits) :=
  (isPPTOn_vdfRunReplay machine).bind_with
    (computableInPolyTime_vdfVerifyPass hrounds hbudget hchal).isPPTOn

/-- Extract a candidate `SignedLowOrderHard` witness `(u, e)` from two native forking passes. -/
@[expose] def vdfForkExtract (n N : ℕ) (rounds : ℕ → ℕ) (first second : VdfForkPassOut) : ℕ × ℕ :=
  if first.tag != 0 && first.tag == second.tag && first.challenge != second.challenge then
    let t := rounds n - (first.round + 1)
    let u := signedMul N first.midpoint (signedInv N (wordIterSquare N first.curX (2 ^ t)))
    let e := if first.challenge < second.challenge
      then second.challenge - first.challenge
      else first.challenge - second.challenge
    (u, e)
  else (0, 0)

private theorem computableInPolyTime_vdfForkExtract {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        vdfForkExtract p.1.1 p.1.2 rounds p.2.1 p.2.2)
      (encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut))
      (encProd encNat encNat) := by
  let encIn := encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut)
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  have hexp : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        2 ^ (rounds p.1.1 - (p.2.1.round + 1))) encIn encUnary := by
    refine ComputableInPolyTime.two_pow_unary (by polytime)
      (PolyBounded.of_forall_le c d fun p => ?_)
    refine (Nat.pow_le_pow_right (by decide) (by omega)).trans ((hle p.1.1).trans ?_)
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [encIn, id_eq]) d)
  have hsq : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        wordIterSquare p.1.2 p.2.1.curX (2 ^ (rounds p.1.1 - (p.2.1.round + 1)))) encIn encNat :=
    computableInPolyTime_wordIterSquare.comp
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
          ((p.1.2, p.2.1.curX), 2 ^ (rounds p.1.1 - (p.2.1.round + 1)))) encIn _)
  dsimp only [encIn] at hexp hsq
  realize_ppt [vdfForkExtract]

/-- Native strict-PPT two-pass forking reduction from `PietrzakFSSoundness` to
`SignedLowOrderHard`. -/
noncomputable def pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) : SignedLowOrderAdversary := fun n N => do
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  let q := B + rounds n + 1
  let tape ← BitString.sampleList B
  let answers ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let answers' ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let first ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, answers⟩
  let spliced := answers.take (first.tag - 1) ++ answers'.drop (first.tag - 1)
  let second ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, spliced⟩
  return vdfForkExtract n N rounds first second

/-- Uniform strict PPT certificate for `pietrzakFSForkingAdversary`. -/
theorem isPPT_pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    (pietrzakFSForkingAdversary machine c d rounds challengeBits).IsPPT := by
  have hB : ComputableInPolyTime
      (fun p : ℕ × ℕ => c * ((encProd encUnary encNat p).length + 1) ^ d)
      (encProd encUnary encNat) encUnary := by
    have hpow := (ComputableInPolyTime.unary_pow d).comp
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (encProd encUnary encNat p).length + 1)
        (encProd encUnary encNat) encUnary)
    polytime
  have hpass := isPPTOn_pietrzakFSNativePass machine hrounds hbudget hchal
  have hextract := computableInPolyTime_vdfForkExtract hrounds hbudget
  realize_ppt [SignedLowOrderAdversary.IsPPT, pietrzakFSForkingAdversary]

/-! ### Typed random-oracle bridge and Fiat–Shamir soundness step -/

private abbrev WordQuerySpec : OracleSpec (List Bool) := fun _ : List Bool => List Bool

private abbrev liftWordQuery {α : Type} (p : OracleComp WordQuerySpec α) :
    FunctionOracleComp Unit α :=
  OracleComp.interpret
    (fun word => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)) p

private def vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (tape input : List Bool) : OracleComp WordQuerySpec (List Bool) :=
  Turing.MultiTapePTM.runCoins machine (fun _ word => OracleComp.query word) tape input

private theorem isQueryBounded_vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (tape input : List Bool) :
    (vdfReplayPure machine tape input).IsQueryBounded tape.length := by
  simpa only [vdfReplayPure, Nat.mul_one] using
    machine.isCostBounded_runCoins (fun _ word => OracleComp.query word) 1
      (fun _ word => .query word) tape input

private theorem liftWordQuery_runConfigFromCoins {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (coins : List Bool) {input : List Bool}
    (cfg : Turing.MultiTapeMachine.Config kTM Bool Control Unit input) :
    liftWordQuery (Turing.MultiTapePTM.runConfigFromCoins machine
        (fun _ word => OracleComp.query word) coins cfg) =
      Turing.MultiTapePTM.runConfigFromCoins machine
        (fun op word => ProbOracleComp.query (op, word)) coins cfg := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit cs ih =>
    rw [Turing.MultiTapePTM.runConfigFromCoins_cons, Turing.MultiTapePTM.runConfigFromCoins_cons]
    dsimp only [liftWordQuery]
    rw [OracleComp.interpret_bind]
    cases hs : cfg.tapes.state with
    | none =>
      simp [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom, hs]
    | some state =>
      simp only [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom,
        hs, map_pure, pure_bind]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step a s m => exact ih _
      | query op next =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
        congr 1 with ans
        exact ih _

private theorem liftWordQuery_vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (tape input : List Bool) :
    liftWordQuery (vdfReplayPure machine tape input) =
      Turing.MultiTapePTM.runCoins machine (fun op word => ProbOracleComp.query (op, word))
        tape input := by
  simp only [vdfReplayPure, Turing.MultiTapePTM.runCoins, Turing.MultiTapePTM.runFromCoins,
    OracleComp.interpret_map, liftWordQuery_runConfigFromCoins]

private def wordFSVerifyStepPure (w N : ℕ) (proof : VdfProof) :
    ℕ × (ℕ × ℕ) → OracleComp WordQuerySpec (ℕ × (ℕ × ℕ))
  | (j, state) => do
    let μ := proof.midpoints.getD j 0
    let reply ← OracleComp.query (encVdfChallengeQuery ⟨N, j, state.1, state.2, μ⟩)
    let r := ofBits (reply.take w)
    return (j + 1, wordFold N state μ r)

private theorem liftWordQuery_wordFSVerifyStepPure (w N : ℕ) (proof : VdfProof) (k : ℕ)
    (st : ℕ × (ℕ × ℕ)) :
    liftWordQuery (OracleComp.iterate k (wordFSVerifyStepPure w N proof) st) =
      OracleComp.iterate k (wordFSVerifyStep w N proof) st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    dsimp only [liftWordQuery] at ih ⊢
    simp only [OracleComp.iterate, OracleComp.interpret_bind]
    rw [show (OracleComp.interpret (fun word => ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), word))
        (OracleComp.iterate k (wordFSVerifyStepPure w N proof) st)) =
      OracleComp.iterate k (wordFSVerifyStep w N proof) st from ih st]
    rfl

private structure VdfTypedEntry (w : ℕ) where
  query : List Bool
  answer : BitString w
  index : ℕ

private structure VdfTypedState (w : ℕ) where
  table : List (VdfTypedEntry w)
  count : ℕ

private def vdfForkStateOfTyped {w : ℕ} (st : VdfTypedState w) : VdfForkState :=
  ⟨st.table.map fun e => ⟨e.query, List.ofFn e.answer, e.index⟩, st.count⟩

private def vdfCacheOfTyped {w : ℕ} (st : VdfTypedState w) : List (List Bool × BitString w) :=
  st.table.map fun e => (e.query, e.answer)

private def vdfTypedStep (w : ℕ) (q : List Bool) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w)) (List Bool) :=
  fun st =>
    match st.table.find? (fun e => e.query == q) with
    | some e => pure (List.ofFn e.answer, st)
    | none => (fun d => (List.ofFn d, ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩)) <$>
        OracleComp.query (spec := fun _ : List Bool => BitString w) q

private theorem find?_vdfForkStateOfTyped {w : ℕ} (st : VdfTypedState w) (q : List Bool) :
    (vdfForkStateOfTyped st).table.find? (fun e => e.query == q) =
      (st.table.find? (fun e => e.query == q)).map
        fun e => ⟨e.query, List.ofFn e.answer, e.index⟩ := by
  rcases st with ⟨tab, cnt⟩
  induction tab with
  | nil => rfl
  | cons hd tl ih =>
    simp only [vdfForkStateOfTyped, List.map_cons, List.find?_cons]
    cases hd.query == q
    · exact ih
    · rfl

private theorem lookup_vdfCacheOfTyped {w : ℕ} (st : VdfTypedState w) (q : List Bool) :
    @List.lookup (List Bool) (BitString w) instBEqOfDecidableEq q (vdfCacheOfTyped st) =
      (st.table.find? (fun e => e.query == q)).map VdfTypedEntry.answer := by
  rcases st with ⟨tab, cnt⟩
  induction tab with
  | nil => rfl
  | cons hd tl ih =>
    simp only [vdfCacheOfTyped, List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : hd.query = q
    · subst h; simp
    · simp only [beq_false_of_ne h]
      have hbeq : @BEq.beq _ instBEqOfDecidableEq q hd.query = false := by
        simpa [beq_iff_eq] using Ne.symm h
      simpa [hbeq, vdfCacheOfTyped] using ih

private theorem run_interpret_countingUniform_vdfTyped {α : Type} {w : ℕ}
    (p : OracleComp WordQuerySpec α) (st : VdfTypedState w) (cnt : ℕ) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (vdfTypedStep w) p).run st)).run cnt).map
        (fun ((a, st'), _) => (a, vdfCacheOfTyped st')) =
      ProbOracleComp.runWith (wordHashHandler w) (liftWordQuery p) (vdfCacheOfTyped st) := by
  induction p using OracleComp.induction generalizing st cnt with
  | pure a =>
    simp [liftWordQuery, OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
      PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, liftWordQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    cases hfind : st.table.find? (fun e => e.query == q) with
    | some e =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOfTyped st) = some e.answer := by
        rw [lookup_vdfCacheOfTyped, hfind]; rfl
      have hL : ((vdfTypedStep w q).run st) = pure (List.ofFn e.answer, st) := by
        change vdfTypedStep w q st = _
        simp [vdfTypedStep, hfind]
      have hR : wordHashHandler w ((), q) (vdfCacheOfTyped st) =
          PMF.pure (List.ofFn e.answer, vdfCacheOfTyped st) := by
        change ((Protocols.ROMSignature.oracle (BitString w) q).run (vdfCacheOfTyped st)).map
            (Prod.map List.ofFn id) = _
        rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some hl, PMF.pure_map]; rfl
      rw [hL, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
        hR, PMF.pure_bind]
      exact ih (List.ofFn e.answer) st cnt
    | none =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOfTyped st) = none := by
        rw [lookup_vdfCacheOfTyped, hfind]; rfl
      have hL : ((OracleComp.interpret OracleComp.countingUniform ((vdfTypedStep w q).run st)).run
          cnt) = (PMF.uniformOfFintype (BitString w)).map fun d =>
            ((List.ofFn d, ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩), cnt + 1) := by
        change ((OracleComp.interpret OracleComp.countingUniform (vdfTypedStep w q st)).run cnt) = _
        simp only [vdfTypedStep, hfind, OracleComp.interpret_map, OracleComp.interpret_query,
          StateT.run_map, PMF.monad_map_eq_map]
        rw [show ((OracleComp.countingUniform q).run cnt) =
            (PMF.uniformOfFintype (BitString w)).map (·, cnt + 1) from rfl, PMF.map_comp]
        rfl
      have hR : wordHashHandler w ((), q) (vdfCacheOfTyped st) =
          (PMF.uniformOfFintype (BitString w)).map fun d =>
            (List.ofFn d, (q, d) :: vdfCacheOfTyped st) := by
        change ((Protocols.ROMSignature.oracle (BitString w) q).run (vdfCacheOfTyped st)).map
            (Prod.map List.ofFn id) = _
        rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_none hl, PMF.map_bind]
        simp only [PMF.pure_map, Prod.map_apply, id_eq]
        rfl
      rw [hL, hR, PMF.bind_map, PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString w))) (funext fun d => ?_)
      exact ih (List.ofFn d) ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩ (cnt + 1)

private theorem isQueryBounded_vdfTypedStep (w : ℕ) (q : List Bool) (st : VdfTypedState w) :
    ((vdfTypedStep w q).run st).IsQueryBounded 1 := by
  change ((vdfTypedStep w q st).IsQueryBounded 1)
  dsimp only [vdfTypedStep]
  cases st.table.find? (fun e => e.query == q) with
  | some e => exact .pure _ 1
  | none =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString w) q)

private def vdfVerifyTypedAccStep (w N : ℕ) (prf : VdfProof) (sc : ℕ × ℕ × ℕ × List ℕ) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w))
      (ℕ × ℕ × ℕ × List ℕ) := do
  let μ := prf.midpoints.getD sc.1 0
  let reply ← vdfTypedStep w (encVdfChallengeQuery ⟨N, sc.1, sc.2.1, sc.2.2.1, μ⟩)
  let r := ofBits (reply.take w)
  let next := wordFold N (sc.2.1, sc.2.2.1) μ r
  return (sc.1 + 1, next.1, next.2, r :: sc.2.2.2)

private def vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof) (init : ℕ × ℕ × ℕ × List ℕ) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w))
      (ℕ × ℕ × ℕ × List ℕ) :=
  match k with
  | 0 => pure init
  | k + 1 => do
    let sc ← vdfVerifyTypedLoop w k N prf init
    vdfVerifyTypedAccStep w N prf sc

private theorem isQueryBounded_vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedLoop w k N prf init).run st).IsQueryBounded k := by
  induction k generalizing st with
  | zero => exact .pure _ 0
  | succ k ih =>
    simp only [vdfVerifyTypedLoop, StateT.run_bind]
    refine OracleComp.IsCostBounded.bind (ih st) fun ⟨sc, st'⟩ => ?_
    simp only [vdfVerifyTypedAccStep, StateT.run_bind, StateT.run_pure]
    exact (isQueryBounded_vdfTypedStep w _ st').bind fun _ => .pure _ 0

private def vdfTypedProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n)) (Option ℕ × VdfForkPassOut) := do
  let (outBits, st₁) ← (OracleComp.interpret (vdfTypedStep (challengeBits n))
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩
  let dec := vdfOutputDecoder.decode outBits
  let (sc, st₂) ← (vdfVerifyTypedLoop (challengeBits n) (rounds n) N dec.2.2
    (0, absMod N dec.1, absMod N dec.2.1, [])).run st₁
  let out := vdfVerifyFinish rounds
    ((n, N), (dec.1, dec.2.1), (dec.2.2, ⟨sc.1, sc.2.1, sc.2.2.1, vdfForkStateOfTyped st₂,
      sc.2.2.2⟩))
  return (if out.tag = 0 then none else some (out.tag - 1), out)

private theorem isQueryBounded_vdfTypedProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    (vdfTypedProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n + 1) := by
  refine OracleComp.IsCostBounded.mono ?_ (Nat.le_succ _)
  refine OracleComp.IsCostBounded.bind
    (OracleComp.IsCostBounded.run_interpret (fun q s => isQueryBounded_vdfTypedStep _ q s)
      (isQueryBounded_vdfReplayPure machine tape _) _) fun ⟨_, st₁⟩ => ?_
  refine OracleComp.IsCostBounded.bind (isQueryBounded_vdfVerifyTypedLoop _ (rounds n) N _ _ st₁)
    fun _ => .pure _ 0

private def vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n))
      (List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState (challengeBits n)) := do
  let (outBits, st₁) ← (OracleComp.interpret (vdfTypedStep (challengeBits n))
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩
  let dec := vdfOutputDecoder.decode outBits
  let (sc, st₂) ← (vdfVerifyTypedLoop (challengeBits n) (rounds n) N dec.2.2
    (0, absMod N dec.1, absMod N dec.2.1, [])).run st₁
  return (outBits, sc, st₂)

private theorem isQueryBounded_vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    (vdfCoreProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n) := by
  refine OracleComp.IsCostBounded.bind
    (OracleComp.IsCostBounded.run_interpret (fun q s => isQueryBounded_vdfTypedStep _ q s)
      (isQueryBounded_vdfReplayPure machine tape _) _) fun ⟨_, st₁⟩ =>
    OracleComp.IsCostBounded.bind (isQueryBounded_vdfVerifyTypedLoop _ (rounds n) N _ _ st₁)
      fun _ => .pure _ 0

private def vdfTypedFinishPair {w : ℕ} (rounds : ℕ → ℕ) (n N : ℕ)
    (p : List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState w) : Option ℕ × VdfForkPassOut :=
  let dec := vdfOutputDecoder.decode p.1
  let out := vdfVerifyFinish rounds ((n, N), (dec.1, dec.2.1),
    (dec.2.2, ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, vdfForkStateOfTyped p.2.2, p.2.1.2.2.2⟩))
  (if out.tag = 0 then none else some (out.tag - 1), out)

private theorem vdfTypedProgram_eq_map_vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    vdfTypedProgram machine rounds challengeBits n N tape =
      (vdfTypedFinishPair rounds n N) <$> vdfCoreProgram machine rounds challengeBits n N tape := by
  simp only [vdfTypedProgram, vdfCoreProgram, vdfTypedFinishPair, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]

private theorem map_dropChal_vdfVerifyTypedAccStep (w N : ℕ) (prf : VdfProof)
    (sc : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedAccStep w N prf sc).run st).map
        (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) =
      (OracleComp.interpret (vdfTypedStep w)
        (wordFSVerifyStepPure w N prf (sc.1, sc.2.1, sc.2.2.1))).run st := by
  change (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) <$>
      ((vdfVerifyTypedAccStep w N prf sc).run st) = _
  simp only [vdfVerifyTypedAccStep, wordFSVerifyStepPure, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem map_dropChal_vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedLoop w k N prf init).run st).map
        (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) =
      (OracleComp.interpret (vdfTypedStep w)
        (OracleComp.iterate k (wordFSVerifyStepPure w N prf)
          (init.1, init.2.1, init.2.2.1))).run st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    change (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) <$>
        ((vdfVerifyTypedLoop w (k + 1) N prf init).run st) = _
    simp only [vdfVerifyTypedLoop, OracleComp.iterate, OracleComp.interpret_bind, StateT.run_bind]
    have hih := ih st
    change (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) <$>
        ((vdfVerifyTypedLoop w k N prf init).run st) = _ at hih
    rw [← hih]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext ⟨sc, st'⟩
    simp only [Function.comp_apply, pure_bind]
    have hstep := map_dropChal_vdfVerifyTypedAccStep w N prf sc st'
    change (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) <$>
        ((vdfVerifyTypedAccStep w N prf sc).run st') = _ at hstep
    simpa only [map_eq_bind_pure_comp] using hstep

private theorem vdfVerifyTypedLoop_countingUniform_eq (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) (cnt : ℕ) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((vdfVerifyTypedLoop w k N prf init).run st)).run cnt).map
        (fun ((sc, st'), _) => ((sc.1, sc.2.1, sc.2.2.1), vdfCacheOfTyped st')) =
      ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate k (wordFSVerifyStep w N prf) (init.1, init.2.1, init.2.2.1))
        (vdfCacheOfTyped st) := by
  let drop : (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState w → (ℕ × ℕ × ℕ) × VdfTypedState w :=
    fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')
  have hmap : ((OracleComp.interpret OracleComp.countingUniform
        ((vdfVerifyTypedLoop w k N prf init).run st)).run cnt).map
        (fun ((sc, st'), _) => ((sc.1, sc.2.1, sc.2.2.1), vdfCacheOfTyped st')) =
      ((OracleComp.interpret OracleComp.countingUniform
          (drop <$> ((vdfVerifyTypedLoop w k N prf init).run st))).run cnt).map
        (fun ((sc, st'), _) => (sc, vdfCacheOfTyped st')) := by
    rw [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp]
    rfl
  rw [hmap, show drop <$> ((vdfVerifyTypedLoop w k N prf init).run st) =
    ((vdfVerifyTypedLoop w k N prf init).run st).map drop from rfl,
    map_dropChal_vdfVerifyTypedLoop, run_interpret_countingUniform_vdfTyped,
    ← liftWordQuery_wordFSVerifyStepPure w N prf k (init.1, init.2.1, init.2.2.1)]

private def VdfTypedAnswersInv {w : ℕ} (answers : List (BitString w)) (st : VdfTypedState w)
    (queries : List (List Bool)) : Prop :=
  st.count = queries.length ∧
    ∀ e ∈ st.table, e.index < queries.length ∧
      queries[e.index]? = some e.query ∧
      answers.getD e.index default = e.answer ∧
      st.table.find? (fun e' => e'.query == e.query) = some e

private theorem vdfTypedStep_preserve_find {w : ℕ} {q q0 : List Bool} {e : VdfTypedEntry w}
    (st : VdfTypedState w) (d : BitString w)
    (hnone : st.table.find? (fun e' => e'.query == q) = none)
    (hfind : st.table.find? (fun e' => e'.query == q0) = some e) :
    ((⟨q, d, st.count⟩ :: st.table).find? (fun e' => e'.query == q0)) = some e := by
  have hne : (q == q0) = false := by
    cases h : (q == q0) with
    | false => rfl
    | true =>
      have hqq0 : q = q0 := eq_of_beq h
      subst hqq0
      rw [hnone] at hfind
      cases hfind
  simp only [List.find?_cons, hne]
  exact hfind

private theorem vdfTypedAnswersInv_cons {w : ℕ} (answers : List (BitString w))
    (st : VdfTypedState w) (queries : List (List Bool)) (q : List Bool) (d : BitString w)
    (hinv : VdfTypedAnswersInv answers st queries)
    (hnone : st.table.find? (fun e' => e'.query == q) = none)
    (hd : d = (answers.drop queries.length).headD default) :
    VdfTypedAnswersInv answers ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩
      (queries ++ [q]) := by
  obtain ⟨hcount, hent⟩ := hinv
  refine ⟨by simp [hcount], fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | hold
  · refine ⟨by simp [hcount], ?_, ?_, ?_⟩
    · rw [hcount, List.getElem?_concat_length]
    · rw [hd, hcount, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    · simp
  · obtain ⟨hlt, hq, ha, hf⟩ := hent e hold
    refine ⟨by simp [Nat.lt_succ_of_lt hlt], ?_, ha, ?_⟩
    · rwa [List.getElem?_append_left hlt]
    · exact vdfTypedStep_preserve_find st d hnone hf

private theorem runWithAnswers_vdfTypedStep {w : ℕ} (answers : List (BitString w))
    (q : List Bool) (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfTypedStep w q).run st) (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfTypedStep w q).run st) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      (∀ {q0 : List Bool} {e0 : VdfTypedEntry w},
        st.table.find? (fun e' => e'.query == q0) = some e0 →
        run.1.2.table.find? (fun e' => e'.query == q0) = some e0) ∧
      (∃ e, run.1.2.table.find? (fun e' => e'.query == q) = some e ∧
        run.1.1 = List.ofFn e.answer) ∧
      vdfForkStep (answers.map List.ofFn) ((), q) (vdfForkStateOfTyped st) =
        (run.1.1, vdfForkStateOfTyped run.1.2) := by
  dsimp only [vdfTypedStep, StateT.run] at hlen ⊢
  cases hfind : st.table.find? (fun e' => e'.query == q) with
  | some e =>
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, vdfForkStep,
      find?_vdfForkStateOfTyped, hfind]
    exact ⟨hinv, fun {_ _} hf => hf, ⟨e, rfl, rfl⟩, rfl⟩
  | none =>
    rw [hfind] at hlen
    simp only [OracleComp.runWithAnswers_map_query] at hlen ⊢
    have hlt : queries.length < answers.length := by
      simp only [List.length_cons, List.length_nil] at hlen; omega
    have hcount := hinv.1
    set d := (answers.drop queries.length).headD default
    have hd_eq : d = answers[queries.length]'hlt := by
      simp only [d, List.headD_eq_head?_getD, List.head?_drop,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    have hinv' := vdfTypedAnswersInv_cons answers st queries q d hinv hfind rfl
    refine ⟨hinv', fun {_ _} hf0 => vdfTypedStep_preserve_find st d hfind hf0,
      ⟨⟨q, d, st.count⟩, by simp, rfl⟩, ?_⟩
    rw [vdfForkStep, find?_vdfForkStateOfTyped, hfind]
    simp only [Option.map_none, vdfForkStateOfTyped, hcount, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, hd_eq, List.map_cons]

private theorem runWithAnswers_interpret_vdfTypedStep {α : Type} {w : ℕ}
    (answers : List (BitString w)) (p : OracleComp WordQuerySpec α)
    (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w) p).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w) p).run st) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      (OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep (answers.map List.ofFn) ((), q) s) p).run
        (vdfForkStateOfTyped st) =
      (run.1.1, vdfForkStateOfTyped run.1.2) := by
  induction p using OracleComp.induction generalizing st queries with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.append_nil]
    exact ⟨hinv, rfl⟩
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, OracleComp.runWithAnswers_bind] at hlen ⊢
    generalize hrun₁ : OracleComp.runWithAnswers default ((vdfTypedStep w q).run st)
      (answers.drop queries.length) = r₁ at hlen ⊢
    have hlen₁ : queries.length + r₁.2.length ≤ answers.length := by
      rw [List.length_append] at hlen; omega
    have hstep := runWithAnswers_vdfTypedStep answers q st queries hinv (by rw [hrun₁]; exact hlen₁)
    rw [hrun₁] at hstep
    obtain ⟨hinv₁, _, _, hfork⟩ := hstep
    have hlen₂ : (queries ++ r₁.2).length + (OracleComp.runWithAnswers default
        ((OracleComp.interpret (vdfTypedStep w) (cont r₁.1.1)).run r₁.1.2)
        (answers.drop (queries ++ r₁.2).length)).2.length ≤ answers.length := by
      simpa only [List.length_append, List.drop_drop, Nat.add_comm r₁.2.length,
        Nat.add_assoc] using hlen
    have hih := ih r₁.1.1 r₁.1.2 (queries ++ r₁.2) hinv₁ hlen₂
    have hdrop : (answers.drop queries.length).drop r₁.2.length =
        answers.drop (queries ++ r₁.2).length := by
      rw [List.drop_drop, List.length_append]
    dsimp only at hih ⊢
    rw [List.append_assoc, ← hdrop] at hih
    refine ⟨hih.1, ?_⟩
    change (vdfForkStep (answers.map List.ofFn) ((), q) (vdfForkStateOfTyped st) |> fun p =>
      (OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep (answers.map List.ofFn) ((), q) s) (cont p.1)).run p.2) = _
    rw [hfork]
    dsimp only
    exact hih.2

private theorem eval_vdfReplay_handler {α : Type} (answers : List (List Bool))
    (p : OracleComp WordQuerySpec α) (st : VdfForkState) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req s => pure (vdfForkStep answers req s)))
      (liftWordQuery p)).run st) =
      PMF.pure ((OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep answers ((), q) s) p).run st) := by
  induction p using OracleComp.induction generalizing st with
  | pure a =>
    simp only [liftWordQuery, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, liftWordQuery, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind]
    change ProbComp.eval (PFunctor.FreeM.bind (pure (vdfForkStep answers ((), q) st)) _) = _
    rw [PFunctor.FreeM.bind_eq_bind, pure_bind]
    exact ih (vdfForkStep answers ((), q) st).1 (vdfForkStep answers ((), q) st).2

private def VdfTypedLoopRecord {w : ℕ} (N : ℕ) (prf : VdfProof) (x y k : ℕ)
    (st : VdfTypedState w) (sc : ℕ × ℕ × ℕ × List ℕ) : Prop :=
  sc.1 = k ∧ sc.2.2.2.length = k ∧
    (sc.2.1, sc.2.2.1) = (prf.midpoints.zip sc.2.2.2.reverse).foldl
      (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
    ∀ j < k,
      let cur := ((prf.midpoints.zip sc.2.2.2.reverse).take j).foldl
        (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y)
      let query := encVdfChallengeQuery ⟨N, j, cur.1, cur.2, prf.midpoints.getD j 0⟩
      ∃ e, st.table.find? (fun e' => e'.query == query) = some e ∧
        sc.2.2.2.reverse.getD j 0 = ofBits (List.ofFn e.answer)

private theorem vdfVerifyTypedLoop_record_step {w N k x y : ℕ} {prf : VdfProof}
    {answers : List (BitString w)} {st_k : VdfTypedState w} {sc_k : ℕ × ℕ × ℕ × List ℕ}
    {queries : List (List Bool)}
    (hπ : k < prf.midpoints.length)
    (hinv : VdfTypedAnswersInv answers st_k queries)
    (hrec : VdfTypedLoopRecord N prf x y k st_k sc_k)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf sc_k).run st_k)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf sc_k).run st_k) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      VdfTypedLoopRecord N prf x y (k + 1) run.1.2 run.1.1 := by
  set μ := prf.midpoints.getD sc_k.1 0
  set query := encVdfChallengeQuery ⟨N, sc_k.1, sc_k.2.1, sc_k.2.2.1, μ⟩
  have hstep_run : ((vdfVerifyTypedAccStep w N prf sc_k).run st_k) =
      (fun (reply, st') =>
        let r := ofBits (reply.take w)
        let next := wordFold N (sc_k.2.1, sc_k.2.2.1) μ r
        ((sc_k.1 + 1, next.1, next.2, r :: sc_k.2.2.2), st')) <$>
      ((vdfTypedStep w query).run st_k) := by
    simp only [vdfVerifyTypedAccStep, μ, query, StateT.run_bind, StateT.run_pure,
      map_eq_bind_pure_comp, Function.comp_def]
  simp only [hstep_run, OracleComp.runWithAnswers_map] at hlen ⊢
  generalize hr₀ : OracleComp.runWithAnswers default ((vdfTypedStep w query).run st_k)
    (answers.drop queries.length) = r₀ at hlen ⊢
  have hstep := runWithAnswers_vdfTypedStep answers query st_k queries hinv
    (by rw [hr₀]; exact hlen)
  rw [hr₀] at hstep
  obtain ⟨hinv', hpres, ⟨e, he_find, he_ans⟩, -⟩ := hstep
  obtain ⟨hk1, hklen, hkfold, hkj⟩ := hrec
  have htake : (List.ofFn e.answer).take w = List.ofFn e.answer :=
    List.take_of_length_le (by simp)
  have hzip : prf.midpoints.zip (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)]) =
      prf.midpoints.zip sc_k.2.2.2.reverse ++ [(μ, ofBits (List.ofFn e.answer))] := by
    refine List.ext_getElem (by simp [List.length_zip, hklen]; omega) fun i hi _ => ?_
    simp only [List.length_zip, List.length_append, List.length_reverse, List.length_singleton,
      hklen] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (Nat.min_le_right _ _))) with
      hilt | hi_eq
    · simp [List.getElem_append_left (by simp [List.length_zip, hklen]; omega :
          i < (prf.midpoints.zip sc_k.2.2.2.reverse).length),
        List.getElem_append_left (by simp [hklen, hilt] : i < sc_k.2.2.2.reverse.length)]
    · subst i
      have hlen_l : (prf.midpoints.zip sc_k.2.2.2.reverse).length = k := by
        simp [List.length_zip, hklen]; omega
      simp [List.getElem_append_right hlen_l.le,
        List.getElem_append_right (by simp [hklen] : sc_k.2.2.2.reverse.length ≤ k), hlen_l, hklen,
        μ, hk1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hπ]
  refine ⟨hinv', by simp [hk1], by simp [hklen], ?_, fun j hj => ?_⟩
  · simp only [he_ans, htake, List.reverse_cons, hzip, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← hkfold, Prod.mk.eta]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · obtain ⟨ej, hfj, hgj⟩ := hkj j hjlt
      have hlen_z : j ≤ (prf.midpoints.zip sc_k.2.2.2.reverse).length := by
        simp [List.length_zip, hklen]; omega
      simp only [he_ans, htake, List.reverse_cons, hzip, List.take_append_of_le_length hlen_z,
        List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hklen, hjlt] : j < sc_k.2.2.2.reverse.length)]
      exact ⟨ej, hpres hfj, by simpa [List.getD_eq_getElem?_getD] using hgj⟩
    · have hlen_z : (prf.midpoints.zip sc_k.2.2.2.reverse).length = k := by
        simp [List.length_zip, hklen]; omega
      rw [hjeq]
      simp only [he_ans, htake, List.reverse_cons, hzip, List.take_append_of_le_length hlen_z.ge,
        List.take_of_length_le hlen_z.le, ← hkfold, List.getD_eq_getElem?_getD]
      rw [show k = sc_k.2.2.2.reverse.length by simp [hklen], List.getElem?_concat_length]
      exact ⟨e, by
        simpa only [query, μ, hk1, List.length_reverse, hklen, List.getD_eq_getElem?_getD] using
          he_find,
        rfl⟩

private theorem vdfVerifyTypedLoop_runWithAnswers_succ_split (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w (k + 1) N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let r₁ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    let r₂ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf r₁.1.1).run r₁.1.2)
      (answers.drop (queries ++ r₁.2).length)
    queries.length + r₁.2.length ≤ answers.length ∧
      (queries ++ r₁.2).length + r₂.2.length ≤ answers.length ∧
      OracleComp.runWithAnswers default
        ((vdfVerifyTypedLoop w (k + 1) N prf (0, absMod N x, absMod N y, [])).run st)
        (answers.drop queries.length) =
      (r₂.1, r₁.2 ++ r₂.2) := by
  simp only [vdfVerifyTypedLoop, StateT.run_bind, OracleComp.runWithAnswers_bind] at hlen ⊢
  set r₁ := OracleComp.runWithAnswers default
    ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
    (answers.drop queries.length)
  have hdrop : (answers.drop queries.length).drop r₁.2.length =
      answers.drop (queries ++ r₁.2).length := by
    rw [List.drop_drop, List.length_append]
  rw [hdrop] at hlen ⊢
  simp only [List.length_append] at hlen ⊢
  exact ⟨by omega, by omega, trivial⟩

private theorem vdfVerifyTypedLoop_runWithAnswers_scan (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      Nat.iterate (vdfVerifyScanStep (fun _ => w) ((0, N), (prf, answers.map List.ofFn))) k
        ⟨0, absMod N x, absMod N y, vdfForkStateOfTyped st, []⟩ =
        ⟨run.1.1.1, run.1.1.2.1, run.1.1.2.2.1, vdfForkStateOfTyped run.1.2,
          run.1.1.2.2.2⟩ := by
  induction k with
  | zero =>
    simp [vdfVerifyTypedLoop, StateT.run_pure, OracleComp.runWithAnswers_pure, hinv]
  | succ k ih =>
    obtain ⟨hlen₁, hlen₂, hsplit⟩ := vdfVerifyTypedLoop_runWithAnswers_succ_split
      w k N x y prf answers st queries hlen
    set r₁ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    obtain ⟨hinv₁, hscan₁⟩ := ih hlen₁
    set query := encVdfChallengeQuery
      ⟨N, r₁.1.1.1, r₁.1.1.2.1, r₁.1.1.2.2.1, prf.midpoints.getD r₁.1.1.1 0⟩
    have hacc_run : ((vdfVerifyTypedAccStep w N prf r₁.1.1).run r₁.1.2) =
        (fun (reply, st') =>
          let r := ofBits (reply.take w)
          let next := wordFold N (r₁.1.1.2.1, r₁.1.1.2.2.1)
            (prf.midpoints.getD r₁.1.1.1 0) r
          ((r₁.1.1.1 + 1, next.1, next.2, r :: r₁.1.1.2.2.2), st')) <$>
        ((vdfTypedStep w query).run r₁.1.2) := by
      simp only [vdfVerifyTypedAccStep, query, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_def]
    have hlen₂' : (queries ++ r₁.2).length + (OracleComp.runWithAnswers default
        ((vdfTypedStep w query).run r₁.1.2) (answers.drop (queries ++ r₁.2).length)).2.length ≤
        answers.length := by
      simpa only [hacc_run, OracleComp.runWithAnswers_map] using hlen₂
    obtain ⟨hinv₂, -, -, hfork⟩ := runWithAnswers_vdfTypedStep answers query r₁.1.2
      (queries ++ r₁.2) hinv₁ hlen₂'
    rw [hsplit, hacc_run, OracleComp.runWithAnswers_map]
    refine ⟨by simpa only [List.append_assoc] using hinv₂, ?_⟩
    rw [Function.iterate_succ_apply', hscan₁]
    dsimp only [vdfVerifyScanStep]
    rw [show encVdfChallengeQuery
        ⟨N, r₁.1.1.1, r₁.1.1.2.1, r₁.1.1.2.2.1, prf.midpoints.getD r₁.1.1.1 0⟩ = query from rfl,
      hfork]

private theorem vdfVerifyTypedLoop_runWithAnswers_record (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hπ : k ≤ prf.midpoints.length)
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      VdfTypedLoopRecord N prf x y k run.1.2 run.1.1 := by
  induction k with
  | zero =>
    simp only [vdfVerifyTypedLoop, StateT.run_pure, OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨hinv, ⟨rfl, rfl, by simp, fun j hj => by cases hj⟩⟩
  | succ k ih =>
    obtain ⟨hlen₁, hlen₂, hsplit⟩ := vdfVerifyTypedLoop_runWithAnswers_succ_split
      w k N x y prf answers st queries hlen
    obtain ⟨hinv₁, hrec₁⟩ := ih (Nat.le_of_succ_le hπ) hlen₁
    have hstep := vdfVerifyTypedLoop_record_step hπ hinv₁ hrec₁ hlen₂
    rw [hsplit]
    exact ⟨by simpa only [List.append_assoc] using hstep.1, hstep.2⟩

private theorem vdfVerifyScanStep_congr_w {w₁ w₂ : ℕ} (hw : w₁ = w₂) (n₁ n₂ N : ℕ)
    (prf : VdfProof) (answers : List (List Bool)) (c₁ c₂ : ℕ → ℕ)
    (hc₁ : c₁ n₁ = w₁) (hc₂ : c₂ n₂ = w₂) :
    vdfVerifyScanStep c₁ ((n₁, N), (prf, answers)) =
      vdfVerifyScanStep c₂ ((n₂, N), (prf, answers)) := by
  funext sc
  simp [vdfVerifyScanStep, hc₁, hc₂, hw]

private theorem findDishonestRound_cur_eq_foldl {N k x y : ℕ} {π r : List ℕ}
    (hver : wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true) (hne : y ≠ wordEval N k x) :
    let w := findDishonestRound N k x y π r
    (w.curX, w.curY) = ((π.zip r).take w.round).foldl
      (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) := by
  have hva := hver
  unfold wordVerify at hva
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hva
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hπ⟩, hr⟩, _⟩, -⟩ := hva
  have hne0 : absMod N y ≠ wordEval N k (absMod N x) := by
    rwa [isSignedUnit_absMod hx, isSignedUnit_absMod hy]
  obtain ⟨_, _, htrue⟩ := findDishonestRound_scan N k x y π r hπ hr hne0 k le_rfl
  have hfound : (findDishonestRound N k x y π r).found = true :=
    (findDishonestRound_spec hver hne).1
  exact (htrue hfound).2.2.1

private theorem findDishonestRound_query_eq {N k x y : ℕ} {prf : VdfProof} {r : List ℕ}
    (hver : wordVerify k ⟨N, x, y⟩ prf r = true) (hne : y ≠ wordEval N k x) :
    let w := findDishonestRound N k x y prf.midpoints r
    let cur := ((prf.midpoints.zip r).take w.round).foldl
      (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y)
    encVdfChallengeQuery ⟨N, w.round, w.curX, w.curY, w.midpoint⟩ =
      encVdfChallengeQuery ⟨N, w.round, cur.1, cur.2, prf.midpoints.getD w.round 0⟩ := by
  have hcur := findDishonestRound_cur_eq_foldl hver hne
  have hmid := (findDishonestRound_spec hver hne).2.2.1
  have hx : (findDishonestRound N k x y prf.midpoints r).curX = _ := congrArg Prod.fst hcur
  have hy : (findDishonestRound N k x y prf.midpoints r).curY = _ := congrArg Prod.snd hcur
  dsimp only
  rw [hx, hy, hmid]

private theorem tag_eq_succ_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (answers : List (BitString (challengeBits n))) {idx : ℕ} {out : VdfForkPassOut}
    {qs : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) answers = ((some idx, out), qs)) :
    out.tag = idx + 1 := by
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map] at hout
  rcases Prod.mk.inj hout with ⟨hpair, -⟩
  dsimp only [vdfTypedFinishPair] at hpair
  obtain ⟨htag, hout_eq⟩ := Prod.mk.inj hpair
  rw [hout_eq] at htag
  by_cases h0 : out.tag = 0
  · simp [h0] at htag
  · simp only [h0, ↓reduceIte, Option.some.injEq] at htag
    omega

private def vdfCoreWin (rounds : ℕ → ℕ) (n N : ℕ)
    (outBits : List Bool) (sc : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let dec := vdfOutputDecoder.decode outBits
  isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
    decide (dec.2.2.midpoints.length = rounds n) &&
    dec.2.2.midpoints.all (isSignedUnit N) &&
    decide (sc.2.2.1 = signedMul N sc.2.1 sc.2.1) &&
    decide (dec.2.1 ≠ wordEval N (rounds n) dec.1)

private theorem runWithAnswers_vdfCoreProgram_spec {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (h : Fin q → BitString (challengeBits n))
    {outBits : List Bool} {sc : ℕ × ℕ × ℕ × List ℕ} {st₂ : VdfTypedState (challengeBits n)}
    {qs : List (List Bool)}
    (hcore : OracleComp.runWithAnswers default
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((outBits, sc, st₂), qs))
    (hlen : qs.length ≤ q)
    (hpre : (vdfOutputDecoder.decode outBits).2.2.midpoints.length = rounds n) :
    VdfTypedAnswersInv (List.ofFn h) st₂ qs ∧
      VdfTypedLoopRecord N (vdfOutputDecoder.decode outBits).2.2
        (vdfOutputDecoder.decode outBits).1 (vdfOutputDecoder.decode outBits).2.1
        (rounds n) st₂ sc := by
  rw [vdfCoreProgram, OracleComp.runWithAnswers_bind] at hcore
  generalize hrun₁ : OracleComp.runWithAnswers default
    ((OracleComp.interpret (vdfTypedStep (challengeBits n))
      (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩)
    (List.ofFn h) = r₁ at hcore
  simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
    List.append_nil] at hcore
  generalize hrun₂ : OracleComp.runWithAnswers default
    ((vdfVerifyTypedLoop (challengeBits n) (rounds n) N (vdfOutputDecoder.decode r₁.1.1).2.2
      (0, absMod N (vdfOutputDecoder.decode r₁.1.1).1,
        absMod N (vdfOutputDecoder.decode r₁.1.1).2.1, [])).run r₁.1.2)
    ((List.ofFn h).drop r₁.2.length) = r₂ at hcore
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := Prod.mk.inj hcore
  have hlen_fn : (r₁.2 ++ r₂.2).length ≤ (List.ofFn h).length := by
    simp only [List.length_ofFn]; exact hlen
  have hstep₁ := runWithAnswers_interpret_vdfTypedStep (List.ofFn h)
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N))) ⟨[], 0⟩ []
    ⟨rfl, fun _ hm => by simp at hm⟩
    (by simp only [List.length_nil, List.drop_zero, Nat.zero_add]; rw [hrun₁]
        rw [List.length_append] at hlen_fn; exact (Nat.le_add_right _ _).trans hlen_fn)
  dsimp only at hstep₁
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hstep₁
  rw [hrun₁] at hstep₁
  obtain ⟨hinv₂, hrec₂⟩ := vdfVerifyTypedLoop_runWithAnswers_record (challengeBits n) (rounds n) N
    (vdfOutputDecoder.decode r₁.1.1).1 (vdfOutputDecoder.decode r₁.1.1).2.1
    (vdfOutputDecoder.decode r₁.1.1).2.2 (List.ofFn h) r₁.1.2 r₁.2 (le_of_eq hpre.symm)
    hstep₁.1 (by rw [hrun₂]; rw [List.length_append] at hlen_fn; exact hlen_fn)
  rw [hrun₂] at hinv₂ hrec₂
  exact ⟨hinv₂, hrec₂⟩

private theorem validIndex_vdfCoreProgram_of_win {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (q : ℕ) (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    (run : (List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState (challengeBits n)) × List (List Bool))
    (hrun : OracleComp.runWithAnswers default
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = run)
    (hpre : let dec := vdfOutputDecoder.decode run.1.1
      (isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
        decide (dec.2.2.midpoints.length = rounds n) &&
        dec.2.2.midpoints.all (isSignedUnit N)) = true)
    (hfin : decide (run.1.2.1.2.2.1 = signedMul N run.1.2.1.2.1 run.1.2.1.2.1) = true)
    (hne : decide ((vdfOutputDecoder.decode run.1.1).2.1 ≠
      wordEval N (rounds n) (vdfOutputDecoder.decode run.1.1).1) = true) :
    let pair := vdfTypedFinishPair rounds n N run.1
    (OracleComp.validIndex q run.2.length pair.1).isSome = true := by
  have hbd : run.2.length ≤ tape.length + rounds n :=
    hrun ▸ (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)
  rcases run with ⟨⟨outBits, sc, st₂⟩, qs⟩
  dsimp only at hbd
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
  obtain ⟨hinv₂, ⟨-, hklen, hkfold, hkj⟩⟩ := runWithAnswers_vdfCoreProgram_spec machine rounds
    challengeBits n N tape h hrun (by omega) hpre.1.2
  have hver : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true := by
    simp only [wordVerify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨hpre.1.1.1, hpre.1.1.2⟩, hpre.1.2⟩, by simp [chals, hklen]⟩, hpre.2⟩,
      by simpa [dec, chals, ← hkfold] using decide_eq_true_eq.mp hfin⟩
  have hne' : dec.2.1 ≠ wordEval N (rounds n) dec.1 := decide_eq_true_eq.mp hne
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  obtain ⟨e, he_find, -⟩ := hkj wdish.round (findDishonestRound_spec hver hne').2.1
  have he_lt : e.index < qs.length := (hinv₂.2 e (List.mem_of_find?_eq_some he_find)).1
  have hfind_fork : (vdfForkStateOfTyped st₂).table.find? (fun e' => e'.query ==
      vdfFinishQueryWord (((n, N), (dec.1, dec.2.1), (dec.2.2,
        ⟨sc.1, sc.2.1, sc.2.2.1, vdfForkStateOfTyped st₂, sc.2.2.2⟩)), (wdish, chals))) =
      some ⟨e.query, List.ofFn e.answer, e.index⟩ := by
    rw [find?_vdfForkStateOfTyped]
    dsimp only [vdfFinishQueryWord, wdish]
    rw [findDishonestRound_query_eq hver hne', he_find]
    rfl
  dsimp only [dec, chals, wdish] at hver hne' hfind_fork
  have htag : (vdfTypedFinishPair rounds n N (outBits, sc, st₂)).1 = some e.index := by
    simp only [vdfTypedFinishPair, vdfVerifyFinish, hver, decide_eq_true_eq.mpr hne',
      Bool.and_self, ↓reduceIte, hfind_fork, Option.elim_some, Nat.succ_ne_zero, Nat.add_sub_cancel]
  exact Option.isSome_iff_exists.mpr ⟨⟨e.index, by omega⟩, by
    dsimp only
    rw [htag]
    simp [OracleComp.validIndex, show e.index < q by omega, he_lt]⟩

private theorem pietrzakFSGame_at_modulus_tape_le_core {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfCoreProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun ((outBits, sc, _), _) => PMF.pure (vdfCoreWin rounds n N outBits sc)) true := by
  intro B
  have hdec : ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) [] =
      (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) []).map
          (Prod.map vdfOutputDecoder.decode id) := by
    conv_lhs =>
      rw [show A n N = vdfOutputDecoder.decode <$>
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) by
        rw [← comp_map, show vdfOutputDecoder.decode ∘
          encProd encNat (encProd encNat encVdfProof) = id from
          funext vdfOutputDecoder.decode_enc, id_map]]
    rw [ProbOracleComp.runWith_map]
  rw [hdec, hrep n N [], PMF.map_bind, PMF.bind_bind]
  change ((PMF.uniformOfFintype (BitString B)).map List.ofFn |>.bind _) true ≤ _
  rw [PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
  dsimp only [Function.comp_def]
  rw [← liftWordQuery_vdfReplayPure,
    show ([] : List (List Bool × BitString (challengeBits n))) = vdfCacheOfTyped ⟨[], 0⟩ from rfl,
    ← run_interpret_countingUniform_vdfTyped (w := challengeBits n)
      (vdfReplayPure machine (List.ofFn tape) (encProd encUnary encNat (n, N))) ⟨[], 0⟩ 0,
    PMF.map_comp, PMF.bind_map]
  simp only [vdfCoreProgram, OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind,
    OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.bind_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨⟨outBits, st₁⟩, cnt₁⟩ _ => ?_
  dsimp only [Function.comp_def, Prod.map_apply, id_eq]
  set dec := vdfOutputDecoder.decode outBits
  by_cases hpre : (isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
      decide (dec.2.2.midpoints.length = rounds n) &&
      dec.2.2.midpoints.all (isSignedUnit N)) = true
  · rw [show wordFSVerify (challengeBits n) (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 =
        (fun final => decide (final.2.2 = signedMul N final.2.1 final.2.1)) <$>
          (OracleComp.iterate (rounds n) (wordFSVerifyStep (challengeBits n) N dec.2.2)
            (0, absMod N dec.1, absMod N dec.2.1)) by
        simp only [wordFSVerify, hpre, ↓reduceIte, map_eq_bind_pure_comp]
        rfl,
      ProbOracleComp.runWith_map, PMF.bind_map,
      ← vdfVerifyTypedLoop_countingUniform_eq (challengeBits n) (rounds n) N dec.2.2
        (0, absMod N dec.1, absMod N dec.2.1, []) st₁ cnt₁, PMF.bind_map]
    dsimp only [dec] at hpre ⊢
    simp only [vdfCoreWin, Prod.map_apply, hpre, Bool.true_and, Function.comp_def, le_rfl]
  · simp [wordFSVerify, hpre, ProbOracleComp.runWith_pure, PMF.pure_bind]

private theorem core_countingUniform_le_validIndex {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) (q : ℕ)
    (hq : tape.length + rounds n + 1 ≤ q) :
    ((OracleComp.interpret OracleComp.countingUniform
      (vdfCoreProgram machine rounds challengeBits n N tape)).run 0).bind
        (fun ((outBits, sc, _), _) => PMF.pure (vdfCoreWin rounds n N outBits sc)) true ≤
      ((OracleComp.interpret OracleComp.countingUniform
        (vdfTypedProgram machine rounds challengeBits n N tape)).run 0).bind
          (fun run => PMF.pure (OracleComp.validIndex q run.2 run.1.1).isSome) true := by
  let defAns : BitString (challengeBits n) := default
  rw [OracleComp.run_interpret_countingUniform_eq defAns _
        ((isQueryBounded_vdfCoreProgram machine rounds challengeBits n N tape).mono
          (show tape.length + rounds n ≤ q by omega)),
    OracleComp.run_interpret_countingUniform_eq defAns _
        ((isQueryBounded_vdfTypedProgram machine rounds challengeBits n N tape).mono hq),
    PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
  simp only [Function.comp_def, Nat.zero_add, vdfTypedProgram_eq_map_vdfCoreProgram,
    OracleComp.runWithAnswers_map]
  generalize hrun : OracleComp.runWithAnswers defAns
    (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = run
  by_cases hwin : vdfCoreWin rounds n N run.1.1 run.1.2.1 = true
  · simp only [vdfCoreWin, Bool.and_eq_true] at hwin
    have hvis := validIndex_vdfCoreProgram_of_win machine rounds challengeBits n N tape q hq h
      run hrun (by simpa only [Bool.and_eq_true] using hwin.1.1) hwin.1.2 hwin.2
    simp [vdfCoreWin, hwin, hvis]
  · simp [Bool.eq_false_iff.mpr hwin]

private theorem pietrzakFSGame_at_modulus_le_validIndex {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex q run.2 run.1.1).isSome) true := by
  refine (pietrzakFSGame_at_modulus_tape_le_core
    machine rounds challengeBits A c d hrep n N).trans ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
  exact core_countingUniform_le_validIndex machine rounds challengeBits n N
    (List.ofFn tape) _ (by simp)

private theorem forkPassOut_find?_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    {j : Fin q} {out : VdfForkPassOut} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((some j.val, out), queries)) :
    ∃ (outBits : List Bool) (sc : ℕ × ℕ × ℕ × List ℕ) (st₂ : VdfTypedState (challengeBits n))
      (e : VdfTypedEntry (challengeBits n)),
      let dec := vdfOutputDecoder.decode outBits
      let chals := sc.2.2.2.reverse
      let wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
      wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true ∧
      dec.2.1 ≠ wordEval N (rounds n) dec.1 ∧
      VdfTypedAnswersInv (List.ofFn h) st₂ queries ∧
      VdfTypedLoopRecord N dec.2.2 dec.1 dec.2.1 (rounds n) st₂ sc ∧
      e.index = j.val ∧
      st₂.table.find? (fun e' => e'.query ==
        encVdfChallengeQuery ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩) = some e ∧
      out = ⟨e.index + 1, wdish.round, wdish.curX, wdish.curY, wdish.midpoint,
        chals.getD wdish.round 0⟩ := by
  have hbd : queries.length ≤ tape.length + rounds n + 1 := by
    have hb := (isQueryBounded_vdfTypedProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)
    rw [hout] at hb
    exact hb
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map] at hout
  generalize hcore : OracleComp.runWithAnswers default
    (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = core at hout
  obtain ⟨⟨outBits, sc, st₂⟩, qs⟩ := core
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj hout
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  dsimp only [vdfTypedFinishPair, vdfVerifyFinish] at hpair
  have hif : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true ∧
      dec.2.1 ≠ wordEval N (rounds n) dec.1 := by
    by_cases hw : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true
    · exact ⟨hw, fun hne => by simp [dec, hne] at hpair⟩
    · simp only [Bool.not_eq_true] at hw
      simp [dec, chals, hw] at hpair
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  have hpair' := hpair
  have hne_d : decide (dec.2.1 ≠ wordEval N (rounds n) dec.1) = true :=
    decide_eq_true_eq.mpr hif.2
  simp only [vdfFinishQueryWord, dec, chals, hif.1, hne_d, Bool.and_self, ↓reduceIte,
    find?_vdfForkStateOfTyped] at hpair'
  cases hte : st₂.table.find? (fun e' => e'.query ==
      encVdfChallengeQuery ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩) with
  | none =>
    have hte' := hte
    dsimp only [wdish, dec, chals] at hte'
    simp only [hte', Option.map_none, Option.elim_none, Prod.mk.injEq] at hpair'
    simp at hpair'
  | some e =>
    have hte' := hte
    dsimp only [wdish, dec, chals] at hte'
    simp only [hte', Option.map_some, Option.elim_some, Prod.mk.injEq, Nat.succ_ne_zero,
      ↓reduceIte, Option.some.injEq, Nat.add_sub_cancel] at hpair'
    have hπlen : dec.2.2.midpoints.length = rounds n := by
      have hver' := hif.1
      simp only [wordVerify, Bool.and_eq_true, decide_eq_true_eq] at hver'
      exact hver'.1.1.1.2
    obtain ⟨hinv₂, hrec₂⟩ := runWithAnswers_vdfCoreProgram_spec machine rounds challengeBits n N
      tape h hcore (hbd.trans hq) hπlen
    exact ⟨outBits, sc, st₂, e, hif.1, hif.2, hinv₂, hrec₂, hpair'.1, hte, hpair'.2.symm⟩

private theorem forkPassOut_witness_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    {j : Fin q} {out : VdfForkPassOut} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((some j.val, out), queries)) :
    let t := rounds n - (out.round + 1)
    isSignedUnit N out.curX = true ∧ isSignedUnit N out.curY = true ∧
      isSignedUnit N out.midpoint = true ∧
      out.curY ≠ wordEval N (t + 1) out.curX ∧
      (wordFold N (out.curX, out.curY) out.midpoint out.challenge).2 =
        wordEval N t (wordFold N (out.curX, out.curY) out.midpoint out.challenge).1 ∧
      out.round < rounds n ∧
      queries[j.val]? = some (encVdfChallengeQuery
        ⟨N, out.round, out.curX, out.curY, out.midpoint⟩) ∧
      out.challenge = ofBits (List.ofFn (h j)) := by
  obtain ⟨outBits, sc, st₂, e, hver, hne, hinv₂, ⟨-, -, -, hkj⟩, hidx, he_find, hout_eq⟩ :=
    forkPassOut_find?_of_runWithAnswers machine rounds challengeBits n N tape hq h hout
  have hspec := findDishonestRound_spec hver hne
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  obtain ⟨e_rec, he_rec_find, he_rec_ans⟩ := hkj wdish.round hspec.2.1
  have he_q : e.query = encVdfChallengeQuery
      ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩ :=
    eq_of_beq (by simpa using List.find?_some he_find)
  have he_eq : e = e_rec := by
    have he_find' := he_find
    dsimp only [wdish] at he_find'
    rw [findDishonestRound_query_eq hver hne] at he_find'
    exact Option.some.inj (he_find'.symm.trans he_rec_find)
  subst he_eq
  obtain ⟨-, hq_get, ha_get, -⟩ := hinv₂.2 e (List.mem_of_find?_eq_some he_find)
  have ha_rec : e.answer = h j := by
    rw [← ha_get, hidx]
    simp [List.getD_eq_getElem?_getD, j.isLt]
  have hlt_w : wdish.round < rounds n := hspec.2.1
  have hsub : rounds n - wdish.round = rounds n - (wdish.round + 1) + 1 := by omega
  subst hout_eq
  refine ⟨hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    by rw [← hsub]; exact hspec.2.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.2, hlt_w,
    by simpa only [← hidx, ← he_q] using hq_get,
    he_rec_ans.trans (by rw [ha_rec])⟩

private theorem isSignedLowOrderSolution_of_mem_support_fork {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N B : ℕ)
    {j : Fin (B + rounds n + 1)} {pos₁ pos₂ : Option ℕ} {out₁ out₂ : VdfForkPassOut}
    {qs₁ qs₂ : List (List Bool)}
    (hmem : some (j, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂)) ∈
      (Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
        (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) (B + rounds n + 1)
          fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).support) :
    isSignedLowOrderSolution N (vdfForkExtract n N rounds out₁ out₂) = true := by
  obtain ⟨tape, -, h, h', -, hne, hout₁, hout₂, rfl, rfl, -, query, hq₁, hq₂⟩ :=
    OracleComp.mem_support_fork hmem
  have htag1 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hout₁.symm
  have htag2 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hout₂.symm
  have hw1 := forkPassOut_witness_of_runWithAnswers machine rounds challengeBits n N
    (List.ofFn tape) (by simp) h hout₁.symm
  have hw2 := forkPassOut_witness_of_runWithAnswers machine rounds challengeBits n N
    (List.ofFn tape) (by simp) h' hout₂.symm
  have hquery_eq : encVdfChallengeQuery ⟨N, out₁.round, out₁.curX, out₁.curY, out₁.midpoint⟩ =
      encVdfChallengeQuery ⟨N, out₂.round, out₂.curX, out₂.curY, out₂.midpoint⟩ :=
    (Option.some.inj (hq₁.symm.trans hw1.2.2.2.2.2.2.1)).symm.trans
      (Option.some.inj (hq₂.symm.trans hw2.2.2.2.2.2.2.1))
  obtain ⟨-, hrnd_eq, hx_eq, hy_eq, hμ_eq⟩ := VdfChallengeQuery.mk.inj
    (encVdfChallengeQuery.injective hquery_eq)
  have hchal_ne : out₁.challenge ≠ out₂.challenge := fun heq => hne <| funext fun i =>
    congrFun (List.ofFn_injective (Turing.MultiTapeTM.ofBits_injective_of_length_eq (by simp)
      (hw1.2.2.2.2.2.2.2.symm.trans (heq.trans hw2.2.2.2.2.2.2.2)))) i
  have hfork := isSignedLowOrderSolution_of_fork hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2.1 hchal_ne
    hw1.2.2.2.2.1 (by rw [hrnd_eq, hx_eq, hy_eq, hμ_eq]; exact hw2.2.2.2.2.1)
  simpa [vdfForkExtract, htag1, htag2, hchal_ne] using hfork

private theorem pass_eval_eq_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (h : Fin (tape.length + rounds n + 1) → BitString (challengeBits n)) :
    ProbComp.eval (pietrzakFSNativePass machine rounds challengeBits
        ⟨n, N, tape, (List.ofFn h).map List.ofFn⟩) =
      PMF.pure (OracleComp.runWithAnswers (default : BitString (challengeBits n))
        (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h)).1.2 := by
  have hbd_core : (OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h)).2.length ≤
      (List.ofFn h).length := by
    rw [List.length_ofFn]
    exact ((isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)).trans (Nat.le_succ _)
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map]
  dsimp only [vdfTypedFinishPair]
  rw [vdfCoreProgram, OracleComp.runWithAnswers_bind] at hbd_core ⊢
  generalize hrun₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
    ((OracleComp.interpret (vdfTypedStep (challengeBits n))
      (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩)
    (List.ofFn h) = r₁ at hbd_core ⊢
  simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
    List.append_nil] at hbd_core ⊢
  generalize hrun₂ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
    ((vdfVerifyTypedLoop (challengeBits n) (rounds n) N (vdfOutputDecoder.decode r₁.1.1).2.2
      (0, absMod N (vdfOutputDecoder.decode r₁.1.1).1,
        absMod N (vdfOutputDecoder.decode r₁.1.1).2.1, [])).run r₁.1.2)
    ((List.ofFn h).drop r₁.2.length) = r₂ at hbd_core ⊢
  have hstep₁ := runWithAnswers_interpret_vdfTypedStep (List.ofFn h)
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N))) ⟨[], 0⟩ []
    ⟨rfl, fun _ hm => by simp at hm⟩
    (by simp only [List.length_nil, List.drop_zero, Nat.zero_add]; rw [hrun₁]
        rw [List.length_append] at hbd_core; exact (Nat.le_add_right _ _).trans hbd_core)
  dsimp only at hstep₁
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hstep₁
  rw [hrun₁] at hstep₁
  obtain ⟨-, hscan⟩ := vdfVerifyTypedLoop_runWithAnswers_scan (challengeBits n) (rounds n) N
    (vdfOutputDecoder.decode r₁.1.1).1 (vdfOutputDecoder.decode r₁.1.1).2.1
    (vdfOutputDecoder.decode r₁.1.1).2.2 (List.ofFn h) r₁.1.2 r₁.2 hstep₁.1
    (by rw [hrun₂]; rw [List.length_append] at hbd_core; exact hbd_core)
  rw [hrun₂] at hscan
  simp only [pietrzakFSNativePass, ProbComp.eval_bind, ProbComp.eval_pure, vdfRunReplay,
    ← liftWordQuery_vdfReplayPure, eval_vdfReplay_handler, PMF.pure_bind]
  rw [show ({ table := [], count := 0 } : VdfForkState) = vdfForkStateOfTyped ⟨[], 0⟩ from rfl,
    hstep₁.2]
  simp only [vdfVerifyPass]
  rw [vdfVerifyScanStep_congr_w rfl 0 n N (vdfOutputDecoder.decode r₁.1.1).2.2 _
    (fun _ => challengeBits n) challengeBits rfl rfl] at hscan
  rw [hscan]

private theorem pass_eval_eq_runWithAnswers_ofFn {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N B : ℕ) (tape : BitString B)
    (h : Fin (B + rounds n + 1) → BitString (challengeBits n)) :
    ProbComp.eval (pietrzakFSNativePass machine rounds challengeBits
        ⟨n, N, List.ofFn tape, (List.ofFn h).map List.ofFn⟩) =
      PMF.pure (OracleComp.runWithAnswers (default : BitString (challengeBits n))
        (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h)).1.2 := by
  let g : Fin ((List.ofFn tape).length + rounds n + 1) → BitString (challengeBits n) :=
    h ∘ Fin.cast (by simp)
  have hlist : List.ofFn g = List.ofFn h :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn]; rfl
  simpa only [hlist] using
    pass_eval_eq_runWithAnswers machine rounds challengeBits n N (List.ofFn tape) g

private theorem fork_le_pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
      (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
        fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).map
      Option.isSome) true ≤
      ((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds challengeBits n N)).map
        (isSignedLowOrderSolution N)) true := by
  intro B q
  simp only [pietrzakFSForkingAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_replicate_sampleList, List.map_ofFn, PMF.bind_map, Probability.Forking.fork,
    Probability.Forking.onTapes, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape htape => ?_
  simp only [Function.comp_def, PMF.map_bind, PMF.pure_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h hh => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h' hh' => ?_
  have hofFn (f : Fin q → BitString (challengeBits n)) :
      (List.ofFn fun x => List.ofFn (f x)) = (List.ofFn f).map List.ofFn := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hofFn h, hofFn h', pass_eval_eq_runWithAnswers_ofFn, PMF.pure_bind]
  cases hvis₁ : (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
      (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) tape h).1 with
  | none => simp
  | some j =>
    generalize hrun₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h) = r₁
    have hpos₁ : r₁.1.1 = some j.val := by
      have hvis₁' := hvis₁
      dsimp only [OracleComp.forkingAlgorithm] at hvis₁'
      rw [hrun₁] at hvis₁'
      exact (OracleComp.validIndex_eq_some hvis₁').1
    have htag₁ := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N (List.ofFn tape)
      (List.ofFn h) (by rw [hrun₁]; exact Prod.ext (Prod.ext hpos₁ rfl) rfl)
    have hspliced : ((List.ofFn h).map List.ofFn).take (r₁.1.2.tag - 1) ++
        ((List.ofFn h').map List.ofFn).drop (r₁.1.2.tag - 1) =
        (List.ofFn (Probability.Forking.splice j h h')).map List.ofFn := by
      rw [htag₁, Nat.add_sub_cancel, ← List.map_take, ← List.map_drop, ← List.map_append,
        ← Probability.Forking.ofFn_splice]
    rw [hspliced, pass_eval_eq_runWithAnswers_ofFn, PMF.pure_bind]
    by_cases hwin : (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
        (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) tape
          (Probability.Forking.splice j h h')).1 = some j ∧ h j ≠ h' j
    · have hmem : some (j, r₁, OracleComp.runWithAnswers (default : BitString (challengeBits n))
            (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
            (List.ofFn (Probability.Forking.splice j h h'))) ∈
          (Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
            (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
              fun tape => vdfTypedProgram machine rounds challengeBits n N
                (List.ofFn tape))).support := by
        simp only [Probability.Forking.fork, Probability.Forking.onTapes, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.support_bind, Set.mem_iUnion, PMF.mem_support_pure_iff]
        refine ⟨tape, htape, h, hh, h', hh', ?_⟩
        simp only [hvis₁, eq_true hwin, ↓reduceIte]
        simp only [OracleComp.forkingAlgorithm, hrun₁]
      simp only [eq_true hwin, ↓reduceIte, Option.isSome_some,
        isSignedLowOrderSolution_of_mem_support_fork machine rounds challengeBits n N B hmem,
        le_rfl]
    · simp only [hwin, ↓reduceIte, Option.isSome_none, PMF.pure_apply, Bool.true_eq_false, zero_le]

private theorem pietrzakFSGame_perN_le {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    {n N Q : ℕ} (hqQ : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    (((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true).toReal ≤
      (Q : ℝ) * ((1 : ℝ) / 2 ^ challengeBits n) +
        √((Q : ℝ) * (((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds
          challengeBits n N)).map (isSignedLowOrderSolution N)) true).toReal) := by
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  have hqQ_real : ((B + rounds n + 1 : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hfr := OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.uniformOfFintype (BitString B))
    (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    (default : BitString (challengeBits n))
    (fun tape => by
      simpa [B, List.length_ofFn] using
        isQueryBounded_vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    ENNReal.zero_ne_top
    ((pietrzakFSGame_at_modulus_le_validIndex machine rounds challengeBits A c d hrep n N).trans
      le_self_add)
    (fork_le_pietrzakFSForkingAdversary machine c d rounds challengeBits n N)
    (PMF.apply_ne_top _ true)
  simp only [ENNReal.toReal_zero, add_zero, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfr
  refine hfr.trans (add_le_add ?_ (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hqQ_real ENNReal.toReal_nonneg)))
  rw [div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_right hqQ_real (by positivity)

/-- **Concrete Fiat–Shamir forking bound**: for any saved-coin realization `(machine, c, d)` of
adversary `A` and any uniform per-modulus query bound `Q` at security parameter `n`, the
winning probability of `A` in `pietrzakFSGame` is bounded by `Q / 2 ^ challengeBits n` plus
`√(Q · Pr[signedLowOrderGame setup (pietrzakFSForkingAdversary machine c d rounds
challengeBits) n])`. -/
theorem pietrzakFSGame_succProbability_le {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (Q : ℕ) (n : ℕ)
    (hQ : ∀ N ∈ (setup n).support,
      c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      (Q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ challengeBits n) +
        NNReal.sqrt ((Q : ℝ≥0) * Game.succProbability (signedLowOrderGame setup
          (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
  rw [← NNReal.coe_le_coe]
  push_cast [Real.coe_sqrt]
  simp only [pietrzakFSGame, signedLowOrderGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum]
  let c0 : ℝ := (Q : ℝ) * ((1 : ℝ) / 2 ^ challengeBits n)
  let f : ℕ → ℝ := fun N => (((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds
    challengeBits n N)).bind fun sol => PMF.pure (isSignedLowOrderSolution N sol)) true).toReal
  have hf1 : ∀ N, f N ≤ 1 := fun _ => Probability.PMF.toReal_apply_le_one _ _
  have hsrt : Summable fun N => ((setup n) N).toReal * √(f N) :=
    Probability.PMF.summable_toReal_mul_of_abs_le (setup n) _ (C := 1) fun N _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (hf1 N)
  have hs1 : Summable fun N => ((setup n) N).toReal * c0 :=
    (Probability.PMF.summable_toReal (setup n)).mul_right c0
  let g : ℕ → ℝ := fun N => (((ProbOracleComp.runWith (wordHashHandler (challengeBits n))
    (A n N) []).bind fun ((x, y, prf), cache) =>
      (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
        fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true).toReal
  have hsg : Summable fun N => ((setup n) N).toReal * g N :=
    Probability.PMF.summable_toReal_mul_of_abs_le (setup n) g (C := 1) fun N _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Probability.PMF.toReal_apply_le_one _ _
  have hle : (∑' N, ((setup n) N).toReal * g N) ≤
      ∑' N, ((setup n) N).toReal * (c0 + √(Q : ℝ) * √(f N)) :=
    Probability.PMF.tsum_toReal_mul_mono_support (setup n) hsg
      (by simpa only [mul_add, mul_left_comm] using hs1.add (hsrt.mul_left √(Q : ℝ))) fun N hN => by
        simpa only [g, f, c0, ← PMF.bind_pure_comp, Function.comp_def,
          Real.sqrt_mul (Nat.cast_nonneg _)] using
          pietrzakFSGame_perN_le machine rounds challengeBits A c d hrep (hQ N hN)
  refine hle.trans ?_
  have hsplit : (∑' N, ((setup n) N).toReal * (c0 + √(Q : ℝ) * √(f N))) =
      c0 + √(Q : ℝ) * ∑' N, ((setup n) N).toReal * √(f N) := by
    simp only [mul_add, mul_left_comm ((setup n) _).toReal √(Q : ℝ)]
    rw [hs1.tsum_add (hsrt.mul_left _), tsum_mul_right, Probability.PMF.tsum_toReal, one_mul,
      tsum_mul_left]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have hf0 : ∀ N, 0 ≤ f N := fun _ => ENNReal.toReal_nonneg
  have hjensen : (∑' N, ((setup n) N).toReal * √(f N)) ≤ √(∑' N, ((setup n) N).toReal * f N) :=
    Real.le_sqrt_of_sq_le <| by
      simpa only [Real.sq_sqrt (hf0 _)] using
        Probability.PMF.sq_tsum_le_tsum_sq (setup n) (fun _ => Real.sqrt_nonneg _)
          (fun N => Real.sqrt_le_one.mpr (hf1 N))
  exact (mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg _)).trans_eq
    (Real.sqrt_mul (Nat.cast_nonneg _) _).symm

end PietrzakVDF

open PietrzakVDF in
/-- **Fiat–Shamir soundness step for word-level Pietrzak VDF**: under the signed-unit low-order
assumption `SignedLowOrderHard setup`, the non-interactive Fiat–Shamir word scheme is sound whenever
`setup n` emits moduli of polynomially bounded bit-length in `n`, `rounds` is unary polynomial-time
with `2 ^ rounds n` polynomially bounded, and `challengeBits` is unary polynomial-time with
negligible `2 ^ (-challengeBits n)`. -/
theorem SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard
    {setup : ℕ → PMF ℕ} {rounds challengeBits : ℕ → ℕ}
    (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support, (encNat N).length ≤ cN * (n + 1) ^ dN)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (hchal_neg : Negligible fun n => (1 : ℝ≥0) / 2 ^ challengeBits n) :
    PietrzakFSSoundness setup rounds challengeBits := by
  intro A hA
  obtain ⟨kTM, Control, hfin, machine, c, d, -, hrep⟩ := hA.exists_savedCoins
  let := hfin
  obtain ⟨cN, dN, hsetup_le⟩ := hsetup
  obtain ⟨cr, dr, hr_le⟩ := hrounds.polyBounded.exists_le
  let Qbound : ℕ → ℕ := fun n =>
    c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d + cr * (n + 1) ^ dr + 1
  have hQ_poly : PolynomiallyBounded Qbound := by dsimp only [Qbound]; fun_prop
  have hA_fork := hHard (pietrzakFSForkingAdversary machine c d rounds challengeBits)
    (isPPT_pietrzakFSForkingAdversary machine c d hrounds hbudget hchal)
  have hbound : ∀ n, Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      (Qbound n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ challengeBits n) +
        NNReal.sqrt ((Qbound n : ℝ≥0) *
          Game.succProbability (signedLowOrderGame setup
            (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := fun n =>
    pietrzakFSGame_succProbability_le machine setup rounds challengeBits A c d
      (fun n' N' s => hrep (n', N') _ (wordHashHandler (challengeBits n')) s)
      (Qbound n) n fun N hN => by
        have hlenN := hsetup_le n N hN
        have hlenProd : (encProd encUnary encNat (n, N)).length ≤
            2 * n + 1 + cN * (n + 1) ^ dN := by enc_len
        have h1 : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d ≤
            c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
        have h2 : rounds n ≤ cr * (n + 1) ^ dr := by simpa [encUnary_apply] using hr_le n
        dsimp only [Qbound]
        omega
  negligible using hbound

end Cslib.Crypto
