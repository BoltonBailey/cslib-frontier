/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic Bulletproofs Inner-Product Argument (IPA) Folding and Extraction

Formalizes the algebraic halving inner-product argument (IPA) folding and single-step extraction
core motivated by Bünz, Bootle, Boneh, Poelstra, Wuille, and Maxwell (*Bulletproofs: Short
Proofs for Confidential Transactions and More*, IEEE S&P 2018; building on Bootle et al.,
EUROCRYPT 2016) over any field `F` and `F`-module `G`, with vector lengths indexed by powers of
two `2 ^ k`.

A Pedersen-style vector commitment ([Pedersen1991]) to witness vectors `a, b : Fin n → F` under
generators `g, h : Fin n → G` and binding base `u : G` is defined by
`ipaCommit gens ⟨a, b⟩ = ∑ i, a i • gens.g i + ∑ i, b i • gens.h i + dotProduct a b • gens.u`.

## Scope

This module formalizes only deterministic completeness on fixed challenges (`ipaVerifies_ipaProve`,
`ipaVerify_ipaProve_eq_true`), single-step 4-challenge algebraic extraction (`ipaExtract3_spec`,
`ipaExtractStep`, `ipaExtractStep_of_foldWitness`, `foldWitness_of_ipaExtractStep_eq_witness`), and
its recursive composition over a given `4 ^ k`-leaf accepting transcript tree (`IPATree.extract`):

* Producing such a tree by rewinding a prover, interactive soundness / witness-extended emulation,
  Fiat–Shamir random-oracle security, and computational discrete-log reductions remain out of
  scope (multi-round tree forking is tracked in #12979).
* Bünz et al. (IEEE S&P 2018) and Bootle et al. (EUROCRYPT 2016) are cited as plain-prose
  background only; no section, page, or theorem locators are claimed or registered in
  `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.BulletproofIPA.IPAGens`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPAWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaCommit`: vector generators, witnesses, and commitments.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPARound`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaCrossTerms`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldGenerators`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldTarget`: single halving step from dimension
  `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPAProof`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaProve`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFinalGens`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFinalTarget`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPAVerifies`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify`: `k`-round recursive IPA prover and verifier.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPABasisDecomp`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaBasisCommit`,
  `Cslib.Crypto.Protocols.BulletproofIPA.DLRelation`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATripleDecomp`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtract3`: generator-basis decompositions,
  discrete-log relations, and 3-transcript `(L, P, R)` extraction.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPAExtractResult`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStepScalar`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStep`: constructive pure-scalar and
  group-level single-step algebraic extractors from four nonzero challenges with pairwise distinct
  squares.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPATree`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATree.Accepts`,
  `Cslib.Crypto.Protocols.BulletproofIPA.DLRelation.ofFold`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATree.extract`: `4 ^ k`-leaf transcript trees with four
  distinct-square challenges per node, their acceptance, lifting of relations through one fold,
  and the recursive tree extractor returning an opening of `P` or a relation among `gens`.

## Main results

* `Cslib.Crypto.Protocols.BulletproofIPA.ipaCommit_fold`: exact single-round folding identity
  `ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) = ipaFoldTarget P round x`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify_eq_true_iff`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerifies_ipaProve`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify_ipaProve_eq_true`: recursive completeness for all
  depths `k` and all nonzero challenges `xs : Fin k → Fˣ`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtract3_spec`: exact generator-basis reconstruction
  of `(L, P, R)` from three transcripts.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStep_of_foldWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.foldWitness_of_ipaExtractStep_eq_witness`: witness-branch
  specifications for `ipaExtractStep`.

## Implementation notes

* Power-of-two halving indexes `Fin (2 ^ (k + 1))` through `leftIdx`, `rightIdx`, and
  `combineHalves`, with `@[simp]` normal forms `combineHalves_leftIdx` and
  `combineHalves_rightIdx` so coordinate proofs split uniformly into left and right halves.
* Generator-basis decompositions `IPABasisDecomp` carry internal coordinatewise linear operations
  (`basisAdd`, `basisSub`, `basisSMul`) making `ipaBasisCommit` linear. Three-transcript extraction
  (`ipaExtract3`) explicitly inverts the `3 × 3` Vandermonde system on squared challenges
  `x_j ^ 2`, while the fourth transcript is checked against `ipaStepDiscrepancy` to emit either a
  witness opening (via polynomial root vanishing) or an explicit `DLRelation`.
* Shared `{F G : Type*} [Field F] [AddCommGroup G] [Module F G]` parameters are factored by
  `section` / `variable` blocks while keeping the weaker `[CommSemiring F]` assumptions where
  division is not needed (`ipaCommit`, `ipaCrossTerms`, `ipaBasisCommit`, `DLRelation`,
  `IPAExtractResult`).

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
-/

public section

namespace Cslib.Crypto.Protocols.BulletproofIPA

section Splitting

variable {k : ℕ} {α : Type*}

/-- Left-half embedding `Fin (2 ^ k) → Fin (2 ^ (k + 1))`. -/
@[expose] def leftIdx (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_add_right _ _)⟩

/-- Right-half embedding `Fin (2 ^ k) → Fin (2 ^ (k + 1))`. -/
@[expose] def rightIdx (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.val, by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left i.isLt (2 ^ k)⟩

private def splitPowTwoEquiv (k : ℕ) : (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ≃ Fin (2 ^ (k + 1)) where
  toFun := Sum.elim leftIdx rightIdx
  invFun j :=
    if h : j.val < 2 ^ k then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨j.val - 2 ^ k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
      (by simpa [Nat.pow_succ, Nat.mul_two] using j.isLt)⟩
  left_inv
    | Sum.inl i => by simp [leftIdx, i.isLt]
    | Sum.inr i => by simp [rightIdx]
  right_inv j := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))

/-- Left half of a length-`2 ^ (k + 1)` vector. -/
@[expose] def leftHalf (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (leftIdx i)

/-- Right half of a length-`2 ^ (k + 1)` vector. -/
@[expose] def rightHalf (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (rightIdx i)

/-- Concatenate left and right halves of length `2 ^ k` into a length-`2 ^ (k + 1)` vector. -/
@[expose] def combineHalves (l r : Fin (2 ^ k) → α) :
    Fin (2 ^ (k + 1)) → α :=
  fun j =>
    if h : j.val < 2 ^ k then l ⟨j.val, h⟩
    else r ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k + 2 ^ k := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        exact j.isLt
      omega⟩

/-- Left-half projection of `combineHalves`. -/
@[simp]
theorem combineHalves_leftIdx (l r : Fin (2 ^ k) → α) (i : Fin (2 ^ k)) :
    combineHalves l r (leftIdx i) = l i := by
  simp [combineHalves, leftIdx, i.isLt]

/-- Right-half projection of `combineHalves`. -/
@[simp]
theorem combineHalves_rightIdx (l r : Fin (2 ^ k) → α) (i : Fin (2 ^ k)) :
    combineHalves l r (rightIdx i) = r i := by
  simp [combineHalves, rightIdx]

private theorem sum_pow_two_succ {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), f (leftIdx i)) + (∑ i : Fin (2 ^ k), f (rightIdx i)) :=
  (Fintype.sum_equiv (splitPowTwoEquiv k) _ f fun _ => rfl).symm.trans (Fintype.sum_sum_type _)

end Splitting

section Commitments

/-- Pedersen-style vector commitment generators `(g, h)` of length `n` and scalar base `u`. -/
structure IPAGens (F G : Type*) (n : ℕ) where
  /-- Generators for the left witness vector `a`. -/
  g : Fin n → G
  /-- Generators for the right witness vector `b`. -/
  h : Fin n → G
  /-- Generator for the inner-product scalar `dotProduct a b`. -/
  u : G

/-- Witness pair `(a, b)` of length `n`. -/
@[ext] structure IPAWitness (F : Type*) (n : ℕ) where
  /-- Left witness vector. -/
  a : Fin n → F
  /-- Right witness vector. -/
  b : Fin n → F
  deriving DecidableEq

/-- Combined Pedersen vector commitment `∑ a_i • g_i + ∑ b_i • h_i + dotProduct a b • u`. -/
@[expose] def ipaCommit {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (w : IPAWitness F n) : G :=
  (∑ i : Fin n, w.a i • gens.g i) + (∑ i : Fin n, w.b i • gens.h i) + dotProduct w.a w.b • gens.u

end Commitments

section Folding

/-- One round's cross-term commitments `(L, R)`. -/
@[ext] structure IPARound (G : Type*) where
  /-- Cross-term commitment scaled by `x ^ 2`. -/
  L : G
  /-- Cross-term commitment scaled by `x⁻¹ ^ 2`. -/
  R : G
  deriving DecidableEq

/-- Prover cross-term message `(L, R)` for one halving step. -/
@[expose] def ipaCrossTerms {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) :
    IPARound G :=
  ⟨(∑ i : Fin (2 ^ k), leftHalf w.a i • rightHalf gens.g i) +
      (∑ i : Fin (2 ^ k), rightHalf w.b i • leftHalf gens.h i) +
      dotProduct (leftHalf w.a) (rightHalf w.b) • gens.u,
   (∑ i : Fin (2 ^ k), rightHalf w.a i • leftHalf gens.g i) +
      (∑ i : Fin (2 ^ k), leftHalf w.b i • rightHalf gens.h i) +
      dotProduct (rightHalf w.a) (leftHalf w.b) • gens.u⟩

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- Fold generators from dimension `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`. -/
@[expose] def ipaFoldGenerators (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) :
    IPAGens F G (2 ^ k) where
  g i := (x⁻¹ : Fˣ).val • leftHalf gens.g i + x.val • rightHalf gens.g i
  h i := x.val • leftHalf gens.h i + (x⁻¹ : Fˣ).val • rightHalf gens.h i
  u := gens.u

/-- Fold witness vectors from dimension `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`. -/
@[expose] def ipaFoldWitness (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    IPAWitness F (2 ^ k) where
  a i := x.val * leftHalf w.a i + (x⁻¹ : Fˣ).val * rightHalf w.a i
  b i := (x⁻¹ : Fˣ).val * leftHalf w.b i + x.val * rightHalf w.b i

/-- Folded target commitment `x ^ 2 • L + P + x⁻¹ ^ 2 • R`. -/
@[expose] def ipaFoldTarget (P : G) (round : IPARound G) (x : Fˣ) : G :=
  (x.val ^ 2) • round.L + P + ((x⁻¹ : Fˣ).val ^ 2) • round.R

private theorem smul_sum_fold (α : Fˣ) (u : Fin (2 ^ (k + 1)) → F) (g : Fin (2 ^ (k + 1)) → G) :
    (∑ i : Fin (2 ^ k),
        (α.val * leftHalf u i + (α⁻¹ : Fˣ).val * rightHalf u i) •
          ((α⁻¹ : Fˣ).val • leftHalf g i + α.val • rightHalf g i)) =
      (α.val ^ 2) • (∑ i : Fin (2 ^ k), leftHalf u i • rightHalf g i) +
        (∑ i : Fin (2 ^ (k + 1)), u i • g i) +
        ((α⁻¹ : Fˣ).val ^ 2) • (∑ i : Fin (2 ^ k), rightHalf u i • leftHalf g i) := by
  rw [sum_pow_two_succ (fun i => u i • g i), Finset.smul_sum, Finset.smul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_add, smul_smul, add_mul, add_smul, leftHalf, rightHalf]
  rw [mul_right_comm α.val (u (leftIdx i)) (α⁻¹ : Fˣ).val, Units.mul_inv, one_mul,
    mul_right_comm (α⁻¹ : Fˣ).val (u (rightIdx i)) α.val, Units.inv_mul, one_mul,
    mul_right_comm α.val (u (leftIdx i)) α.val, ← sq,
    mul_right_comm (α⁻¹ : Fˣ).val (u (rightIdx i)) (α⁻¹ : Fˣ).val, ← sq]
  abel

private theorem dotProduct_fold (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    dotProduct (ipaFoldWitness w x).a (ipaFoldWitness w x).b =
      (x.val ^ 2) * dotProduct (leftHalf w.a) (rightHalf w.b) +
        dotProduct w.a w.b +
        ((x⁻¹ : Fˣ).val ^ 2) * dotProduct (rightHalf w.a) (leftHalf w.b) := by
  simp only [dotProduct, Finset.mul_sum, sum_pow_two_succ (fun i => w.a i * w.b i),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ipaFoldWitness, leftHalf, rightHalf, Units.val_inv_eq_inv_val]
  field_simp [x.ne_zero]
  ring

/-- Exact single-round Bulletproofs IPA folding identity: folding generators and witness vectors on
challenge `x : Fˣ` yields commitment `(x.val ^ 2) • L + P + ((x⁻¹).val ^ 2) • R`. -/
theorem ipaCommit_fold (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1)))
    (x : Fˣ) :
    ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) =
      ipaFoldTarget (ipaCommit gens w) (ipaCrossTerms gens w) x := by
  have hh := smul_sum_fold x⁻¹ w.b gens.h
  simp only [inv_inv] at hh
  rw [ipaCommit, ipaCommit, ipaFoldTarget, ipaCrossTerms, dotProduct_fold]
  simp only [ipaFoldWitness, ipaFoldGenerators]
  rw [smul_sum_fold, hh]
  simp only [smul_add, add_smul, smul_smul]
  abel

end Folding

section Protocol

/-- Full `k`-round recursive IPA proof transcript (`k` pairs `(L, R)` plus final scalars). -/
structure IPAProof (F G : Type*) (k : ℕ) where
  /-- Round-by-round cross-term pairs from round `0` (length `2 ^ k`) to round `k - 1`. -/
  rounds : Fin k → IPARound G
  /-- Final scalar `a_0` at dimension `2 ^ 0 = 1`. -/
  finalA : F
  /-- Final scalar `b_0` at dimension `2 ^ 0 = 1`. -/
  finalB : F

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- Recursive Bulletproofs IPA prover running `k` halving rounds on challenges `xs : Fin k → Fˣ`. -/
@[expose] def ipaProve :
    {k : ℕ} → IPAGens F G (2 ^ k) → IPAWitness F (2 ^ k) → (Fin k → Fˣ) → IPAProof F G k
  | 0, _, w, _ => ⟨Fin.elim0, w.a 0, w.b 0⟩
  | _ + 1, gens, w, xs =>
    let round := ipaCrossTerms gens w
    let sub := ipaProve (ipaFoldGenerators gens (xs 0)) (ipaFoldWitness w (xs 0)) (Fin.tail xs)
    ⟨Fin.cons round sub.rounds, sub.finalA, sub.finalB⟩

/-- Fold generators recursively through all `k` verifier challenges `xs : Fin k → Fˣ`. -/
@[expose] def ipaFinalGens :
    {k : ℕ} → IPAGens F G (2 ^ k) → (Fin k → Fˣ) → IPAGens F G 1
  | 0, gens, _ => gens
  | _ + 1, gens, xs => ipaFinalGens (ipaFoldGenerators gens (xs 0)) (Fin.tail xs)

/-- Fold target commitment `P` through all `k` round messages and challenges `xs`. -/
@[expose] def ipaFinalTarget :
    {k : ℕ} → G → (Fin k → IPARound G) → (Fin k → Fˣ) → G
  | 0, P, _, _ => P
  | _ + 1, P, rounds, xs =>
    ipaFinalTarget (ipaFoldTarget P (rounds 0) (xs 0)) (Fin.tail rounds) (Fin.tail xs)

/-- Propositional verification predicate for a `k`-round IPA proof `pf` against target `P`. -/
@[expose] def IPAVerifies {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G) (xs : Fin k → Fˣ)
    (pf : IPAProof F G k) : Prop :=
  ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ =
    ipaFinalTarget P pf.rounds xs

/-- Boolean verifier for a `k`-round IPA proof `pf` against target commitment `P`. -/
@[expose] def ipaVerify [DecidableEq G] {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G)
    (xs : Fin k → Fˣ) (pf : IPAProof F G k) : Bool :=
  decide (ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ =
    ipaFinalTarget P pf.rounds xs)

theorem ipaVerify_eq_true_iff [DecidableEq G] {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G)
    (xs : Fin k → Fˣ) (pf : IPAProof F G k) :
    ipaVerify gens P xs pf = true ↔ IPAVerifies gens P xs pf := by
  simp only [ipaVerify, IPAVerifies, decide_eq_true_eq]

/-- Recursive completeness of `ipaProve` with respect to `IPAVerifies` for every depth `k` and
challenge tuple `xs : Fin k → Fˣ`. -/
theorem ipaVerifies_ipaProve :
    ∀ {k : ℕ} (gens : IPAGens F G (2 ^ k)) (w : IPAWitness F (2 ^ k)) (xs : Fin k → Fˣ),
      IPAVerifies gens (ipaCommit gens w) xs (ipaProve gens w xs)
  | 0, _, w, _ => by
    simp only [IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget]
    exact congrArg _ (IPAWitness.ext (funext fun i => congrArg w.a (Subsingleton.elim 0 i))
      (funext fun i => congrArg w.b (Subsingleton.elim 0 i)))
  | _ + 1, gens, w, xs => by
    simpa only [IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget, Fin.cons_zero, Fin.tail_cons,
      ipaCommit_fold] using
      ipaVerifies_ipaProve (ipaFoldGenerators gens (xs 0)) (ipaFoldWitness w (xs 0)) (Fin.tail xs)

/-- Executable boolean completeness of `ipaVerify (ipaProve gens w xs)`. -/
theorem ipaVerify_ipaProve_eq_true [DecidableEq G] {k : ℕ} (gens : IPAGens F G (2 ^ k))
    (w : IPAWitness F (2 ^ k)) (xs : Fin k → Fˣ) :
    ipaVerify gens (ipaCommit gens w) xs (ipaProve gens w xs) = true :=
  (ipaVerify_eq_true_iff gens (ipaCommit gens w) xs (ipaProve gens w xs)).mpr
    (ipaVerifies_ipaProve gens w xs)

end Protocol

section Extraction

/-- Coordinate decomposition of a group element in the generator basis `(g, h, u)`. -/
@[ext] structure IPABasisDecomp (F : Type*) (n : ℕ) where
  /-- Coefficients on `g_0, ..., g_{n-1}`. -/
  a : Fin n → F
  /-- Coefficients on `h_0, ..., h_{n-1}`. -/
  b : Fin n → F
  /-- Coefficient on `u`. -/
  z : F
  deriving DecidableEq

section BasisAlgebra

variable {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G] {n : ℕ}

/-- Evaluate a generator-basis decomposition in `G`. -/
@[expose] def ipaBasisCommit (gens : IPAGens F G n) (d : IPABasisDecomp F n) : G :=
  (∑ i : Fin n, d.a i • gens.g i) + (∑ i : Fin n, d.b i • gens.h i) + d.z • gens.u

private def basisAdd {F : Type*} [Add F] {n : ℕ}
    (d₁ d₂ : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := d₁.a i + d₂.a i
  b i := d₁.b i + d₂.b i
  z := d₁.z + d₂.z

private def basisSMul {F : Type*} [Mul F] {n : ℕ}
    (c : F) (d : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := c * d.a i
  b i := c * d.b i
  z := c * d.z

private theorem ipaBasisCommit_smul (gens : IPAGens F G n) (c : F) (d : IPABasisDecomp F n) :
    ipaBasisCommit gens (basisSMul c d) = c • ipaBasisCommit gens d := by
  simp only [ipaBasisCommit, basisSMul, smul_add, Finset.smul_sum, smul_smul]

private theorem ipaBasisCommit_sum {m : ℕ} (gens : IPAGens F G n) (d : Fin m → IPABasisDecomp F n) :
    ipaBasisCommit gens
        ⟨fun i => ∑ j : Fin m, (d j).a i,
          fun i => ∑ j : Fin m, (d j).b i,
          ∑ j : Fin m, (d j).z⟩ =
      ∑ j : Fin m, ipaBasisCommit gens (d j) := by
  simp only [ipaBasisCommit, Finset.sum_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => (d j).b i • gens.h i)]

/-- Non-trivial discrete-log / binding relation among the generators `(gens.g, gens.h, gens.u)`. -/
structure DLRelation (gens : IPAGens F G n) where
  /-- Coefficients of a non-trivial vanishing linear combination. -/
  coeffs : IPABasisDecomp F n
  /-- At least one coefficient is nonzero. -/
  nontrivial : (∃ i, coeffs.a i ≠ 0) ∨ (∃ i, coeffs.b i ≠ 0) ∨ coeffs.z ≠ 0
  /-- The linear combination evaluates to `0 : G`. -/
  sum_eq_zero : ipaBasisCommit gens coeffs = 0

/-- Output of single-step extraction: either a valid witness `(a, b)` for `P` or a non-trivial
discrete-log relation among `gens`. -/
inductive IPAExtractResult (gens : IPAGens F G n) (P : G) where
  | witness (w : IPAWitness F n) (hP : ipaCommit gens w = P)
  | relation (rel : DLRelation gens)

end BasisAlgebra

section SingleStep

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- Expand a folded witness `w'` at nonzero challenge `x` into its length-`2 ^ (k + 1)`
generator-basis coordinates. -/
@[expose] def ipaFoldDecomp (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) where
  a := combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i) (fun i => x.val * w'.a i)
  b := combineHalves (fun i => x.val * w'.b i) (fun i => (x⁻¹ : Fˣ).val * w'.b i)
  z := dotProduct w'.a w'.b

/-- Unfolding a folded-basis decomposition with arbitrary `u`-coefficient `z`. -/
private theorem ipaBasisCommit_unfold (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ)
    (w' : IPAWitness F (2 ^ k)) (z : F) :
    ipaBasisCommit gens ⟨(ipaFoldDecomp x w').a, (ipaFoldDecomp x w').b, z⟩ =
      ipaBasisCommit (ipaFoldGenerators gens x) ⟨w'.a, w'.b, z⟩ := by
  simp only [ipaBasisCommit, ipaFoldDecomp, ipaFoldGenerators,
    sum_pow_two_succ (fun j => combineHalves _ _ j • gens.g j),
    sum_pow_two_succ (fun j => combineHalves _ _ j • gens.h j),
    combineHalves_leftIdx, combineHalves_rightIdx, smul_add, smul_smul, Finset.sum_add_distrib,
    leftHalf, rightHalf]
  simp_rw [mul_comm (w'.a _) _, mul_comm (w'.b _) _]

private theorem ipaBasisCommit_foldDecomp (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ)
    (w' : IPAWitness F (2 ^ k)) :
    ipaBasisCommit gens (ipaFoldDecomp x w') = ipaCommit (ipaFoldGenerators gens x) w' :=
  ipaBasisCommit_unfold gens x w' _

private def ipaVandermonde3 (y : Fin 3 → F) (j k : Fin 3) : F :=
  match k with
  | 0 => 1
  | 1 => y j
  | 2 => y j ^ 2

private def lagrangeDenom (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 0 - y 1) * (y 0 - y 2)
  | 1 => (y 1 - y 0) * (y 1 - y 2)
  | 2 => (y 2 - y 0) * (y 2 - y 1)

private def ipaLagrangeR (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 1 * y 2) / lagrangeDenom y 0
  | 1 => (y 0 * y 2) / lagrangeDenom y 1
  | 2 => (y 0 * y 1) / lagrangeDenom y 2

private def ipaLagrangeP (y : Fin 3 → F) : Fin 3 → F
  | 0 => -(y 1 + y 2) / lagrangeDenom y 0
  | 1 => -(y 0 + y 2) / lagrangeDenom y 1
  | 2 => -(y 0 + y 1) / lagrangeDenom y 2

private def ipaLagrangeL (y : Fin 3 → F) : Fin 3 → F
  | 0 => 1 / lagrangeDenom y 0
  | 1 => 1 / lagrangeDenom y 1
  | 2 => 1 / lagrangeDenom y 2

private def ipaVandermonde3Inv (y : Fin 3 → F) (k j : Fin 3) : F :=
  match k with
  | 0 => ipaLagrangeR y j
  | 1 => ipaLagrangeP y j
  | 2 => ipaLagrangeL y j

private theorem ipaVandermonde3Inv_mul {y : Fin 3 → F}
    (hy : Pairwise (fun i j => y i ≠ y j)) (r m : Fin 3) :
    (∑ j : Fin 3, ipaVandermonde3Inv y r j * ipaVandermonde3 y j m) =
      if r = m then 1 else 0 := by
  have hne {i j : Fin 3} (hij : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.mpr (hy hij)
  fin_cases r <;> fin_cases m <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
      ipaVandermonde3Inv, ipaVandermonde3, ipaLagrangeR, ipaLagrangeP, ipaLagrangeL,
      lagrangeDenom] <;>
    field_simp [hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (0 : Fin 3) ≠ 2),
      hne (by decide : (1 : Fin 3) ≠ 0), hne (by decide : (1 : Fin 3) ≠ 2),
      hne (by decide : (2 : Fin 3) ≠ 0), hne (by decide : (2 : Fin 3) ≠ 1)] <;>
    ring

/-- Generator-basis decompositions for the triple `(L, P, R)` extracted from three transcripts. -/
structure IPATripleDecomp (F : Type*) (n : ℕ) where
  /-- Extracted decomposition of `L`. -/
  L : IPABasisDecomp F n
  /-- Extracted decomposition of `P`. -/
  P : IPABasisDecomp F n
  /-- Extracted decomposition of `R`. -/
  R : IPABasisDecomp F n

private def weightedDecomp (c : Fin 3 → F) (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) where
  a i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).a i
  b i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).b i
  z := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).z

/-- Extract explicit generator-basis decompositions `(L, P, R)` from three nonzero challenges
`x : Fin 3 → Fˣ` and folded witnesses `w' : Fin 3 → IPAWitness F (2 ^ k)` by inverting the
`3 × 3` Vandermonde system `[1, x_j ^ 2, x_j ^ 4]`. -/
def ipaExtract3 (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPATripleDecomp F (2 ^ (k + 1)) :=
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  { L := weightedDecomp (ipaLagrangeL y) x w'
    P := weightedDecomp (ipaLagrangeP y) x w'
    R := weightedDecomp (ipaLagrangeR y) x w' }

/-- Explicit 3-term Lagrange coordinate formulas for `ipaExtract3`. -/
theorem ipaExtract3_coords (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    let y : Fin 3 → F := fun j => (x j).val ^ 2
    let f (j : Fin 3) := ipaFoldDecomp (x j) (w' j)
    let cL : Fin 3 → F := ![
      (1 / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      (1 / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      (1 / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    let cP : Fin 3 → F := ![
      (-(y 1 + y 2) / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      (-(y 0 + y 2) / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      (-(y 0 + y 1) / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    let cR : Fin 3 → F := ![
      ((y 1 * y 2) / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      ((y 0 * y 2) / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      ((y 0 * y 1) / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    (ipaExtract3 x w').L =
        ⟨fun i => cL 0 * (f 0).a i + (cL 1 * (f 1).a i + cL 2 * (f 2).a i),
          fun i => cL 0 * (f 0).b i + (cL 1 * (f 1).b i + cL 2 * (f 2).b i),
          cL 0 * (f 0).z + (cL 1 * (f 1).z + cL 2 * (f 2).z)⟩ ∧
      (ipaExtract3 x w').P =
        ⟨fun i => cP 0 * (f 0).a i + (cP 1 * (f 1).a i + cP 2 * (f 2).a i),
          fun i => cP 0 * (f 0).b i + (cP 1 * (f 1).b i + cP 2 * (f 2).b i),
          cP 0 * (f 0).z + (cP 1 * (f 1).z + cP 2 * (f 2).z)⟩ ∧
      (ipaExtract3 x w').R =
        ⟨fun i => cR 0 * (f 0).a i + (cR 1 * (f 1).a i + cR 2 * (f 2).a i),
          fun i => cR 0 * (f 0).b i + (cR 1 * (f 1).b i + cR 2 * (f 2).b i),
          cR 0 * (f 0).z + (cR 1 * (f 1).z + cR 2 * (f 2).z)⟩ := by
  dsimp only [ipaExtract3, weightedDecomp]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [ipaLagrangeL, ipaLagrangeP, ipaLagrangeR, lagrangeDenom, Fin.sum_univ_three, add_assoc]

private theorem ipaBasisCommit_weightedDecomp (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (round : IPARound G) (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 3, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    (c : Fin 3 → F) :
    ipaBasisCommit gens (weightedDecomp c x w') =
      (∑ j : Fin 3, c j * 1) • round.R +
        (∑ j : Fin 3, c j * (x j).val ^ 2) • P +
        (∑ j : Fin 3, c j * ((x j).val ^ 2) ^ 2) • round.L := by
  refine (ipaBasisCommit_sum gens fun j =>
    basisSMul (c j * (x j).val ^ 2) (ipaFoldDecomp (x j) (w' j))).trans ?_
  simp only [ipaBasisCommit_smul, ipaBasisCommit_foldDecomp, hw, ipaFoldTarget, smul_add,
    smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, mul_assoc, ← mul_pow, Units.mul_inv,
    one_pow, ← sq]
  abel

/-- Exact generator-basis reconstruction of `(L, P, R)` from three transcripts with distinct
squared challenges. -/
theorem ipaExtract3_spec (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 3 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 3 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 3, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    ipaBasisCommit gens (ipaExtract3 x w').L = round.L ∧
      ipaBasisCommit gens (ipaExtract3 x w').P = P ∧
      ipaBasisCommit gens (ipaExtract3 x w').R = round.R := by
  have hmul (r m : Fin 3) := ipaVandermonde3Inv_mul hx r m
  simp only [ipaVandermonde3Inv, ipaVandermonde3] at hmul
  refine ⟨by simp [-mul_one, ipaExtract3, ipaBasisCommit_weightedDecomp gens P round x w' hw,
      hmul 2 0, hmul 2 1, hmul 2 2],
    by simp [-mul_one, ipaExtract3, ipaBasisCommit_weightedDecomp gens P round x w' hw,
      hmul 1 0, hmul 1 1, hmul 1 2],
    by simp [-mul_one, ipaExtract3, ipaBasisCommit_weightedDecomp gens P round x w' hw,
      hmul 0 0, hmul 0 1, hmul 0 2]⟩

private theorem poly_coeff_eq_zero_of_eval {n : ℕ}
    (c : Fin (n + 1) → F) {y : Fin (n + 1) → F} (hy : Pairwise (fun i j => y i ≠ y j))
    (hroots : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * y j ^ k.val) = 0)
    (k : Fin (n + 1)) :
    c k = 0 := by
  let p : Polynomial F := ∑ m : Fin (n + 1), Polynomial.C (c m) * Polynomial.X ^ m.val
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (fun _ _ h => Classical.byContradiction fun hne => hy hne h)
    (fun j => by simp [p, Polynomial.eval_finsetSum, hroots j])
    (by
      rw [Fintype.card_fin, Nat.lt_succ_iff]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.isLt))
  simpa [p, mul_ite, Fin.val_inj] using congrArg (fun q : Polynomial F => q.coeff k.val) hp

/-- Discrepancy decomposition `x^2 • dec.L + dec.P + x^{-2} • dec.R - ipaFoldDecomp x w'`. -/
@[expose] def ipaStepDiscrepancy (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fˣ)
    (w' : IPAWitness F (2 ^ k)) : IPABasisDecomp F (2 ^ (k + 1)) where
  a i := (x.val ^ 2 * dec.L.a i + (dec.P.a i + (x⁻¹ : Fˣ).val ^ 2 * dec.R.a i)) -
    (ipaFoldDecomp x w').a i
  b i := (x.val ^ 2 * dec.L.b i + (dec.P.b i + (x⁻¹ : Fˣ).val ^ 2 * dec.R.b i)) -
    (ipaFoldDecomp x w').b i
  z := (x.val ^ 2 * dec.L.z + (dec.P.z + (x⁻¹ : Fˣ).val ^ 2 * dec.R.z)) -
    (ipaFoldDecomp x w').z

private theorem ipaBasisCommit_stepDiscrepancy (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (round : IPARound G) (dec : IPATripleDecomp F (2 ^ (k + 1)))
    (hL : ipaBasisCommit gens dec.L = round.L)
    (hP : ipaBasisCommit gens dec.P = P)
    (hR : ipaBasisCommit gens dec.R = round.R)
    (x : Fˣ) (w' : IPAWitness F (2 ^ k))
    (hw : ipaCommit (ipaFoldGenerators gens x) w' = ipaFoldTarget P round x) :
    ipaBasisCommit gens (ipaStepDiscrepancy dec x w') = 0 := by
  trans (x.val ^ 2 • ipaBasisCommit gens dec.L + ipaBasisCommit gens dec.P +
      ((x⁻¹ : Fˣ).val ^ 2) • ipaBasisCommit gens dec.R) -
    ipaBasisCommit gens (ipaFoldDecomp x w')
  · simp only [ipaBasisCommit, ipaStepDiscrepancy, sub_smul, add_smul, smul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    abel
  · rw [hL, hP, hR, ipaBasisCommit_foldDecomp, hw, ipaFoldTarget, sub_self]

private theorem scalar_fold_consistency
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (L₁ P₁ R₁ L₂ P₂ R₂ : F) (v : Fin 4 → F)
    (h₁ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₁ + P₁ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₁ = ((x m)⁻¹ : Fˣ).val * v m)
    (h₂ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₂ + P₂ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₂ = (x m).val * v m)
    (j : Fin 4) :
    v j = (x j).val * P₁ + ((x j)⁻¹ : Fˣ).val * P₂ := by
  have hroots (m : Fin 4) :
      ∑ k : Fin 4, ![-R₂, R₁ - P₂, P₁ - L₂, L₁] k * ((x m).val ^ 2) ^ k.val = 0 := by
    have hm1 := h₁ m
    have hm2 := h₂ m
    simp only [Units.val_inv_eq_inv_val, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl] at hm1 hm2 ⊢
    field_simp [(x m).ne_zero] at hm1 hm2 ⊢
    linear_combination (x m).val ^ 2 * hm1 - hm2
  have hj1 := h₁ j
  simp only [show L₁ = 0 by simpa using poly_coeff_eq_zero_of_eval _ hx hroots 3,
    sub_eq_zero.mp (by simpa using poly_coeff_eq_zero_of_eval _ hx hroots 1 : R₁ - P₂ = 0),
    Units.val_inv_eq_inv_val] at hj1 ⊢
  field_simp [(x j).ne_zero] at hj1 ⊢
  linear_combination -hj1

private theorem foldWitness_of_all_discrepancy_zero (dec : IPATripleDecomp F (2 ^ (k + 1)))
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩) (j : Fin 4) :
    w' j = ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j) := by
  ext i
  · exact scalar_fold_consistency x hx _ _ _ _ _ _ _
      (fun m => by simpa [ipaStepDiscrepancy, ipaFoldDecomp, leftHalf, sub_eq_zero, add_assoc]
        using congrArg (·.a (leftIdx i)) (hzero m))
      (fun m => by simpa [ipaStepDiscrepancy, ipaFoldDecomp, rightHalf, sub_eq_zero, add_assoc]
        using congrArg (·.a (rightIdx i)) (hzero m)) j
  · simp only [ipaFoldWitness, add_comm (((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i)]
    exact scalar_fold_consistency x hx _ _ _ _ _ _ _
      (fun m => by simpa [ipaStepDiscrepancy, ipaFoldDecomp, rightHalf, sub_eq_zero, add_assoc]
        using congrArg (·.b (rightIdx i)) (hzero m))
      (fun m => by simpa [ipaStepDiscrepancy, ipaFoldDecomp, leftHalf, sub_eq_zero, add_assoc]
        using congrArg (·.b (leftIdx i)) (hzero m)) j

private theorem extract_witness_of_all_discrepancy_zero (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (hP : ipaBasisCommit gens dec.P = P)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩) :
    ipaCommit gens ⟨dec.P.a, dec.P.b⟩ = P := by
  have hPz : dec.P.z = dotProduct dec.P.a dec.P.b := sub_eq_zero.mp <|
    poly_coeff_eq_zero_of_eval
      ![dec.R.z - dotProduct (rightHalf dec.P.a) (leftHalf dec.P.b),
        dec.P.z - dotProduct dec.P.a dec.P.b,
        dec.L.z - dotProduct (leftHalf dec.P.a) (rightHalf dec.P.b)]
      (fun _ _ hij => hx ((Fin.castSucc_injective 3).ne hij)) (fun j => by
        have hz := congrArg IPABasisDecomp.z (hzero j.castSucc)
        simp only [ipaStepDiscrepancy, ipaFoldDecomp,
          foldWitness_of_all_discrepancy_zero dec x hx w' hzero j.castSucc,
          dotProduct_fold, Units.val_inv_eq_inv_val] at hz
        change ∑ m : Fin 3, _ = 0
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
        field_simp [(x j.castSucc).ne_zero] at hz ⊢
        linear_combination hz) 1
  simpa [ipaCommit, ipaBasisCommit, hPz] using hP

private def findNonzeroDiscrepancy [DecidableEq F]
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    Option (Fin 4) :=
  (List.finRange 4).find? fun j =>
    decide ((ipaStepDiscrepancy dec (x j) (w' j)).a ≠ 0 ∨
      (ipaStepDiscrepancy dec (x j) (w' j)).b ≠ 0 ∨
      (ipaStepDiscrepancy dec (x j) (w' j)).z ≠ 0)

/-- Pure-scalar 4-transcript single-step IPA extractor returning either a folded-up witness `.inl w`
or a discrepancy basis decomposition `.inr δ`. -/
def ipaExtractStepScalar [DecidableEq F]
    (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    IPAWitness F (2 ^ (k + 1)) ⊕ IPABasisDecomp F (2 ^ (k + 1)) :=
  let dec := ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
  match findNonzeroDiscrepancy dec x w' with
  | some j => .inr (ipaStepDiscrepancy dec (x j) (w' j))
  | none => .inl ⟨dec.P.a, dec.P.b⟩

/-- Explicit sequential `if`-branch unfolding of `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_eq_ite [DecidableEq F]
    (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    let dec := ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
    let δ (j : Fin 4) := ipaStepDiscrepancy dec (x j) (w' j)
    let nz (d : IPABasisDecomp F (2 ^ (k + 1))) := d.a ≠ 0 ∨ d.b ≠ 0 ∨ d.z ≠ 0
    ipaExtractStepScalar x w' =
      if nz (δ 0) then .inr (δ 0)
      else if nz (δ 1) then .inr (δ 1)
      else if nz (δ 2) then .inr (δ 2)
      else if nz (δ 3) then .inr (δ 3)
      else .inl ⟨dec.P.a, dec.P.b⟩ := by
  simp only [ipaExtractStepScalar, findNonzeroDiscrepancy,
    show List.finRange 4 = [0, 1, 2, 3] by decide, List.find?_cons, List.find?_nil]
  split_ifs <;> simp_all

/-- Witness-branch specification for `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_witness_spec [DecidableEq F]
    (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    {w : IPAWitness F (2 ^ (k + 1))}
    (hext : ipaExtractStepScalar x w' = .inl w) :
    ipaCommit gens w = P ∧ ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  dsimp only [ipaExtractStepScalar] at hext
  split at hext <;> cases hext
  let dec := ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
  obtain ⟨_, hP, _⟩ := ipaExtract3_spec gens P round (fun j => x j.castSucc)
    (fun _ _ hij => hx ((Fin.castSucc_injective 3).ne hij))
    (fun j => w' j.castSucc) (fun j => hw j.castSucc)
  have hnone (j : Fin 4) : ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩ := by
    have hfalse := List.find?_eq_none.mp ‹_› j (List.mem_finRange j)
    simp only [decide_eq_true_eq, not_or, not_not] at hfalse
    exact IPABasisDecomp.ext hfalse.1 hfalse.2.1 hfalse.2.2
  exact ⟨extract_witness_of_all_discrepancy_zero gens P dec hP x hx w' hnone,
    foldWitness_of_all_discrepancy_zero dec x hx w' hnone⟩

/-- Relation-branch specification for `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_relation_spec [DecidableEq F]
    (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    {δ : IPABasisDecomp F (2 ^ (k + 1))}
    (hext : ipaExtractStepScalar x w' = .inr δ) :
    ((∃ i, δ.a i ≠ 0) ∨ (∃ i, δ.b i ≠ 0) ∨ δ.z ≠ 0) ∧ ipaBasisCommit gens δ = 0 := by
  dsimp only [ipaExtractStepScalar] at hext
  split at hext <;> cases hext
  rename_i j hfind
  unfold findNonzeroDiscrepancy at hfind
  obtain ⟨hL, hP, hR⟩ := ipaExtract3_spec gens P round (fun m => x m.castSucc)
    (fun _ _ hij => hx ((Fin.castSucc_injective 3).ne hij))
    (fun m => w' m.castSucc) (fun m => hw m.castSucc)
  have hsat := List.find?_some hfind
  exact ⟨(decide_eq_true_eq.mp hsat).imp Function.ne_iff.mp (Or.imp_left Function.ne_iff.mp),
    ipaBasisCommit_stepDiscrepancy gens P round _ hL hP hR (x j) (w' j) (hw j)⟩

/-- Single-step algebraic Bulletproofs extractor: given commitment `P`, round message `round`,
four nonzero challenges `x : Fin 4 → Fˣ` with pairwise distinct squares `x_i ^ 2 ≠ x_j ^ 2`, and
valid folded openings `w' : Fin 4 → IPAWitness F (2 ^ k)`, returns either a valid opening
`w : IPAWitness F (2 ^ (k + 1))` of `P` (including exact inner product) or an explicit nontrivial
discrete-log relation among `gens`. -/
def ipaExtractStep [DecidableEq F] (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    IPAExtractResult gens P :=
  match hext : ipaExtractStepScalar x w' with
  | .inl w => IPAExtractResult.witness w
      (ipaExtractStepScalar_witness_spec gens P round x hx w' hw hext).1
  | .inr δ =>
    let ⟨hnt, hzero⟩ := ipaExtractStepScalar_relation_spec gens P round x hx w' hw hext
    IPAExtractResult.relation ⟨δ, hnt, hzero⟩

private theorem foldDecomp_ipaFoldWitness (w : IPAWitness F (2 ^ (k + 1))) (u : Fˣ) :
    ipaFoldDecomp u (ipaFoldWitness w u) =
      basisAdd
        (basisSMul (u.val ^ 2)
          ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
            dotProduct (leftHalf w.a) (rightHalf w.b)⟩)
        (basisAdd ⟨w.a, w.b, dotProduct w.a w.b⟩
          (basisSMul ((u⁻¹ : Fˣ).val ^ 2)
            ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
              dotProduct (rightHalf w.a) (leftHalf w.b)⟩)) := by
  refine IPABasisDecomp.ext (funext fun j => ?_) (funext fun j => ?_)
    (by simp [ipaFoldDecomp, basisAdd, basisSMul, dotProduct_fold, add_assoc])
  all_goals
    rcases (splitPowTwoEquiv k).surjective j with ⟨i | i, rfl⟩ <;>
    · simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        ipaFoldDecomp, ipaFoldWitness, basisAdd, basisSMul, combineHalves_leftIdx,
        combineHalves_rightIdx, leftHalf, rightHalf, Pi.zero_apply, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]
      ring

private theorem weightedDecomp_ipaFoldWitness (w : IPAWitness F (2 ^ (k + 1)))
    (x3 : Fin 3 → Fˣ) (c : Fin 3 → F) :
    weightedDecomp c x3 (fun j => ipaFoldWitness w (x3 j)) =
      basisAdd
        (basisSMul (∑ j : Fin 3, c j * ((x3 j).val ^ 2) ^ 2)
          ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
            dotProduct (leftHalf w.a) (rightHalf w.b)⟩)
        (basisAdd
          (basisSMul (∑ j : Fin 3, c j * (x3 j).val ^ 2) ⟨w.a, w.b, dotProduct w.a w.b⟩)
          (basisSMul (∑ j : Fin 3, c j * 1)
            ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
              dotProduct (rightHalf w.a) (leftHalf w.b)⟩)) := by
  ext <;>
  · simp only [weightedDecomp, foldDecomp_ipaFoldWitness, basisAdd, basisSMul,
      Units.val_inv_eq_inv_val, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [(x3 j).ne_zero]

/-- When every folded witness `w' j` is honestly formed as `ipaFoldWitness w (x j)`,
`ipaExtractStepScalar` returns `.inl w`. -/
theorem ipaExtractStepScalar_of_foldWitness [DecidableEq F]
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness F (2 ^ (k + 1))) (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j)) :
    ipaExtractStepScalar x w' = .inl w := by
  have hmul (r m : Fin 3) :=
    ipaVandermonde3Inv_mul (fun _ _ hij => hx ((Fin.castSucc_injective 3).ne hij)) r m
  simp only [ipaVandermonde3Inv, ipaVandermonde3] at hmul
  let d : IPATripleDecomp F (2 ^ (k + 1)) :=
    { L := ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
        dotProduct (leftHalf w.a) (rightHalf w.b)⟩
      P := ⟨w.a, w.b, dotProduct w.a w.b⟩
      R := ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
        dotProduct (rightHalf w.a) (leftHalf w.b)⟩ }
  have hdec : ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc) = d := by
    simp only [show (fun j : Fin 3 => w' j.castSucc) = fun j => ipaFoldWitness w (x j.castSucc) from
      funext fun j => hw' j.castSucc, ipaExtract3, weightedDecomp_ipaFoldWitness,
      hmul 2 0, hmul 2 1, hmul 2 2, hmul 1 0, hmul 1 1, hmul 1 2, hmul 0 0, hmul 0 1, hmul 0 2]
    congr 1 <;> ext <;> simp [basisAdd, basisSMul]
  dsimp only [ipaExtractStepScalar]
  rw [hdec, show findNonzeroDiscrepancy d x w' = none from
    List.find?_eq_none.mpr fun j _ => by
      have hz : ipaStepDiscrepancy d (x j) (w' j) = ⟨0, 0, 0⟩ := by
        rw [hw' j, ipaStepDiscrepancy, foldDecomp_ipaFoldWitness]
        ext <;> simp [d, basisAdd, basisSMul]
      simp [hz]]

/-- When every folded witness `w' j` is honestly formed as `ipaFoldWitness w (x j)`,
`ipaExtractStep` returns `.witness w hP`. -/
theorem ipaExtractStep_of_foldWitness [DecidableEq F]
    (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness F (2 ^ (k + 1))) (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    ∃ hP, ipaExtractStep gens P round x hx w' hw = .witness w hP := by
  have hsc := ipaExtractStepScalar_of_foldWitness x hx w w' hw'
  refine ⟨(ipaExtractStepScalar_witness_spec gens P round x hx w' hw hsc).1, ?_⟩
  dsimp only [ipaExtractStep]
  split <;> cases hsc.symm.trans ‹_›
  rfl

/-- Whenever `ipaExtractStep` returns `.witness w hP`, `w` folds to every transcript `w' j`. -/
theorem foldWitness_of_ipaExtractStep_eq_witness [DecidableEq F]
    {gens : IPAGens F G (2 ^ (k + 1))} {P : G} {round : IPARound G} {x : Fin 4 → Fˣ}
    {hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)}
    {w' : Fin 4 → IPAWitness F (2 ^ k)}
    {hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)}
    {w : IPAWitness F (2 ^ (k + 1))} {hP : ipaCommit gens w = P}
    (hext : ipaExtractStep gens P round x hx w' hw = .witness w hP) :
    ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  dsimp only [ipaExtractStep] at hext
  split at hext <;> cases hext
  exact (ipaExtractStepScalar_witness_spec gens P round x hx w' hw ‹_›).2

end SingleStep

end Extraction

section TreeExtraction

/-- A `4 ^ k`-leaf tree of IPA transcripts for `k` halving rounds. A node carries one round's
cross terms `(L, R)` and four nonzero challenges with pairwise distinct squares, each with a
subtree for the remaining rounds; a leaf carries the final scalars `(a, b)` at dimension `1`. -/
inductive IPATree (F G : Type*) [Field F] : ℕ → Type _ where
  /-- Final scalars at dimension `2 ^ 0 = 1`. -/
  | leaf (finalA finalB : F) : IPATree F G 0
  /-- One round's cross terms, four challenges with pairwise distinct squares, and the four
  subtrees answering them. -/
  | node {k : ℕ} (round : IPARound G) (x : Fin 4 → Fˣ)
      (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
      (children : Fin 4 → IPATree F G k) : IPATree F G (k + 1)

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- Every root-to-leaf transcript of the tree is accepted for target `P` under `gens`: each
subtree is accepted for the folded generators and folded target of its challenge. -/
@[expose] def IPATree.Accepts :
    {k : ℕ} → IPATree F G k → IPAGens F G (2 ^ k) → G → Prop
  | _, .leaf a b, gens, P => ipaCommit gens ⟨fun _ => a, fun _ => b⟩ = P
  | _, .node round x _ children, gens, P =>
    ∀ i, (children i).Accepts (ipaFoldGenerators gens (x i)) (ipaFoldTarget P round (x i))

/-- Lift a non-trivial relation among the folded generators `ipaFoldGenerators gens x` to one
among `gens`: a coefficient `c` on a folded generator becomes `x⁻¹ * c` and `x * c` (`g`) or
`x * c` and `x⁻¹ * c` (`h`) on its two halves, and the `u`-coefficient is unchanged. -/
@[expose] def DLRelation.ofFold {k : ℕ} {gens : IPAGens F G (2 ^ (k + 1))} {x : Fˣ}
    (rel : DLRelation (ipaFoldGenerators gens x)) : DLRelation gens where
  coeffs := ⟨(ipaFoldDecomp x ⟨rel.coeffs.a, rel.coeffs.b⟩).a,
    (ipaFoldDecomp x ⟨rel.coeffs.a, rel.coeffs.b⟩).b, rel.coeffs.z⟩
  nontrivial := by
    rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz
    · exact Or.inl ⟨leftIdx i, by simpa [ipaFoldDecomp] using hi⟩
    · exact Or.inr (Or.inl ⟨leftIdx i, by simpa [ipaFoldDecomp] using hi⟩)
    · exact Or.inr (Or.inr hz)
  sum_eq_zero := by exact (ipaBasisCommit_unfold gens x _ _).trans rel.sum_eq_zero

/-- Recursive algebraic tree extractor (an algebraic step towards multi-round knowledge soundness,
which is tracked in #12979): from an accepting `4 ^ k`-leaf transcript tree, returns either an
opening `w` of `P` under `gens` (with exact inner product) or a non-trivial relation among `gens`.
Each node first extracts its four subtrees; a relation from any subtree is lifted by
`DLRelation.ofFold`, and four openings are combined by `ipaExtractStep`. -/
def IPATree.extract [DecidableEq F] :
    {k : ℕ} → (t : IPATree F G k) → (gens : IPAGens F G (2 ^ k)) → (P : G) →
      t.Accepts gens P → IPAExtractResult gens P
  | _, .leaf a b, _, _, h => .witness ⟨fun _ => a, fun _ => b⟩ h
  | _, .node round x hx children, gens, P, h =>
    match (children 0).extract _ _ (h 0), (children 1).extract _ _ (h 1),
        (children 2).extract _ _ (h 2), (children 3).extract _ _ (h 3) with
    | .relation r, _, _, _ => .relation r.ofFold
    | _, .relation r, _, _ => .relation r.ofFold
    | _, _, .relation r, _ => .relation r.ofFold
    | _, _, _, .relation r => .relation r.ofFold
    | .witness w₀ h₀, .witness w₁ h₁, .witness w₂ h₂, .witness w₃ h₃ =>
      ipaExtractStep gens P round x hx ![w₀, w₁, w₂, w₃] fun j => by
        fin_cases j
        exacts [h₀, h₁, h₂, h₃]

end TreeExtraction

end Cslib.Crypto.Protocols.BulletproofIPA
