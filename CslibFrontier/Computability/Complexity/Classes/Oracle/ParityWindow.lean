/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CellOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.XorMajorityThreshold
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Field.ZMod

/-!
# A window of cells against a majority machine with a parity oracle

Let `Q` be a clocked oracle machine and `r` a polynomial, and read `Q` as a verifier with
certificates of length `r (|y|)` for the language `Cslib.Complexity.parityLanguage Q r A` of the
words with an odd number of accepted certificates, relative to an oracle `A`: a language of `⊕P^A`.
Let `M` be a clocked oracle machine that, with this language as oracle, decides by majority of the
certificates of length `t`.

For a window of cells, that is, the oracle `Cslib.Complexity.cellOracle cell A₀ a` that agrees with
`A₀` off the cells and has `a c` at the cell `c`, the number of accepted certificates of `M` is a
threshold of polynomials of low degree in `a` over `ZMod 2`: the answers of the parity language are
sums over the certificates of `Q` (`Cslib.Complexity.mem_lowDegree_parityLanguage`), and the run of
`M` against polynomial answers is a polynomial
(`Cslib.Complexity.mem_lowDegree_accept_of_answers`). Such a threshold does not compute the xor of
majorities of blocks (`Cslib.BitString.not_forall_xorMajority_iff_threshold`), so some assignment of
the cells defeats `M`: this is the window step of the oracle with `⊕P^{PP^A} ⊄ PP^{⊕P^A}`
[Fortnow2026Oracle, Problem 5.5].

## Main definitions

* `Cslib.Complexity.parityLanguage`: the `⊕P^A` language of a machine and a certificate length.
* `Cslib.Complexity.ppCount`: the number of certificates of length `t` that `M` accepts with an
  instance `n` and an oracle language.

## Main results

* `Cslib.Complexity.mem_lowDegree_parityLanguage`: membership in a parity language is a
  polynomial in the cells over `ZMod 2`.
* `Cslib.Complexity.exists_assignment_not_majority`: for a large enough window some assignment of
  the cells makes the threshold of `M` disagree with the xor of majorities.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Problem 5.5
* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString OracleComp Turing.MultiTapeTM

/-- **The `⊕P^A` language of a verifier machine**: the words `y` with an odd number of
certificates of length `r |y|` accepted by `Q` run against `A`. -/
def parityLanguage (Q : ClockedOracleMachine) (r : Polynomial ℕ) (A : Set (List Bool)) :
    Set (List Bool) :=
  {y | Odd (acceptCount (fun a : List Bool × List Bool =>
    Q.acceptsWith A (encProd encBits encBits a)) y (r.eval y.length))}

/-- The number of certificates of length `t` that the machine `M`, run against the oracle
language `B`, accepts together with the unary instance `n`. -/
noncomputable def ppCount (M : ClockedOracleMachine) (B : Set (List Bool)) (n t : ℕ) : ℕ :=
  acceptCount (fun a : ℕ × List Bool => M.acceptsWith B (encProd encUnary encBits a)) n t

open Classical in
/-- **Membership in a parity language is a polynomial in the cells.** Over `ZMod 2`, the indicator
that a word lies in the parity language of `Q` relative to the language with free cells is a
polynomial in the assignment, of degree at most `s` whenever the clock of `Q` on the instances
`(y, w)` is at most `s`. -/
theorem mem_lowDegree_parityLanguage {ι : Type*} {cell : ι → List Bool}
    (hcell : Function.Injective cell) (C : Set (List Bool)) (Q : ClockedOracleMachine)
    (r : Polynomial ℕ) (y : List Bool) {s : ℕ}
    (hs : Q.clock (2 * y.length + 1 + r.eval y.length) ≤ s) :
    (fun x => bitVal (ZMod 2) (decide (y ∈ parityLanguage Q r (cellOracle cell C x)))) ∈
      lowDegree (ZMod 2) ι s := by
  have hsum : (fun x => bitVal (ZMod 2) (decide (y ∈ parityLanguage Q r (cellOracle cell C x)))) =
      ∑ w : Fin (r.eval y.length) → Bool, fun x => bitVal (ZMod 2)
        (Q.acceptsWith (cellOracle cell C x) (encProd encBits encBits (y, List.ofFn w))) := by
    funext x
    rw [Finset.sum_apply]
    have hcount : (acceptCount (fun a : List Bool × List Bool =>
        Q.acceptsWith (cellOracle cell C x) (encProd encBits encBits a)) y (r.eval y.length) :
          ZMod 2) = ∑ w : Fin (r.eval y.length) → Bool, bitVal (ZMod 2)
        (Q.acceptsWith (cellOracle cell C x) (encProd encBits encBits (y, List.ofFn w))) := by
      simp only [acceptCount, bitVal, Finset.sum_boole]
    rw [← hcount]
    set c := acceptCount (fun a : List Bool × List Bool =>
        Q.acceptsWith (cellOracle cell C x) (encProd encBits encBits a)) y (r.eval y.length)
      with hc
    have hmem : y ∈ parityLanguage Q r (cellOracle cell C x) ↔ Odd c := Iff.rfl
    rcases Nat.even_or_odd c with h | h
    · have hn : y ∉ parityLanguage Q r (cellOracle cell C x) := fun hy =>
        (Nat.not_odd_iff_even.mpr h) (hmem.mp hy)
      rw [(ZMod.natCast_eq_zero_iff_even).mpr h]
      simp [hn]
    · rw [(ZMod.natCast_eq_one_iff_odd).mpr h]
      simp [hmem.mpr h]
  rw [hsum]
  refine sum_mem_lowDegree _ fun w _ => lowDegree_mono (le_trans (le_of_eq ?_) hs)
    (mem_lowDegree_accept_cellOracle (R := ZMod 2) hcell C Q (encProd encBits encBits
      (y, List.ofFn w)))
  simp

/-- **The window step.** Let a window have `k` blocks of `2 * mm + 1` cells, with injective cell
words, and let `T` and `s` bound the clocks as follows: `M` has clock at most `T` on the instances
of length `2 * n + 1 + t`, and `Q` has clock at most `s` on instances `(y, w)` for `y` of length at
most `T`. If `2 ^ t * (4 * T * s / √(2 * mm + 1)) ^ k < 1`, then some assignment of the
cells defeats `M`: the number of certificates that `M` accepts, with the parity language of `Q`
relative to that assignment as oracle, is above half of the `2 ^ t` certificates exactly when the
xor of the majorities of the blocks is false. -/
theorem exists_assignment_not_majority {k mm : ℕ}
    {cell : Fin (k * (2 * mm + 1)) → List Bool} (hcell : Function.Injective cell)
    (A₀ : Set (List Bool)) (M Q : ClockedOracleMachine) (r : Polynomial ℕ) (n t T s : ℕ)
    (hT : M.clock (2 * n + 1 + t) ≤ T) (hs : Q.clock (2 * T + 1 + r.eval T) ≤ s)
    (hsmall : (2 : ℝ) ^ t * (4 * ((T * s : ℕ) : ℝ) / √((2 * mm + 1 : ℕ) : ℝ)) ^ k < 1) :
    ∃ a : BitString (k * (2 * mm + 1)),
      ¬ (xorMajority k (2 * mm + 1) a = true ↔
        2 ^ t < 2 * ppCount M (parityLanguage Q r (cellOracle cell A₀ a)) n t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk : 1 ≤ k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    rw [pow_zero, mul_one] at hsmall
    exact absurd hsmall (not_lt.mpr (one_le_pow₀ (by norm_num)))
  by_contra hcon
  have h : ∀ a : BitString (k * (2 * mm + 1)), xorMajority k (2 * mm + 1) a = true ↔
      2 ^ t < 2 * ppCount M (parityLanguage Q r (cellOracle cell A₀ a)) n t := fun a =>
    not_not.mp fun hn => hcon ⟨a, hn⟩
  refine not_forall_xorMajority_iff_threshold (F := ZMod 2) (W := Fin t → Bool) hk
    (fun w x => M.acceptsWith (parityLanguage Q r (cellOracle cell A₀ x))
      (encProd encUnary encBits (n, List.ofFn w))) (d := T * s) (fun w => ?_) (2 ^ t / 2 + 1) ?_
    fun x => ?_
  · have hu : (encProd encUnary encBits (n, List.ofFn w)).length = 2 * n + 1 + t := by
      simp
    refine lowDegree_mono (Nat.mul_le_mul_right s (hu ▸ hT)) ?_
    refine mem_lowDegree_accept_of_answers (R := ZMod 2)
      (fun x => parityLanguage Q r (cellOracle cell A₀ x)) M
      (encProd encUnary encBits (n, List.ofFn w)) fun y hy => ?_
    have hyT : y.length ≤ T := hy.trans (hu ▸ hT)
    refine mem_lowDegree_parityLanguage hcell A₀ Q r y (le_trans (Q.monotone_clock ?_) hs)
    have := Polynomial.eval_mono r hyT
    omega
  · simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using hsmall
  · refine (h x).trans ?_
    simp only [ppCount, acceptCount]
    omega

end Cslib.Complexity
