/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Public exponent claims for the compressor scalars

The public machine guesses one fixed-width exponent for each compressor scalar and each
position, and hands that claim to the private job at the position. Public counters add up the
claimed exponents of each scalar. For each claim, the private job at a position has some number
of accepting paths. For fixed claims these counts multiply, and the public weight is the scalar
monomial of the summed exponents. Summing over all claims recovers the product of the local
contractions.

The guesses arrive as one array of words with exactly the exponent width, stored scalar by
scalar. Every such array is a claim assignment, and every claim assignment arises from exactly
one array, whatever the numbering of the positions.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.Claim`: one exponent below
  `2 ^ bits` for each scalar.
* `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.totals`: the public total of each
  scalar's exponents.
* `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.guessedClaims`: the claims stored in an
  array of exact-width words.
* `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.guessedClaimsEquiv`: the bijection from
  exact-width arrays to claim assignments, cut into blocks by `Cslib.BitString.blocksEquiv`. Its
  interface lemmas are
  `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.guessedClaimsEquiv_apply`, which reads
  the claims stored in the array, and
  `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.totals_guessedClaims`, which says that
  the public totals of an array are those of the assignment it encodes.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims.prod_sum_claim_eq_sum_prod`: the product
  over positions of the local claim expansions is one sum over claim assignments.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), the exponent claims and “Checking the private counts”
  (pp. 62–63)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- An exponent for each of `k` scalars, supplied in a word of `bits` bits. -/
abbrev Claim (k bits : ℕ) := Fin k → Fin (2 ^ bits)

/-- Tally obtained by adding all local exponents of each compressor scalar. -/
@[expose] def totals {V : Type*} [Fintype V] {k bits : ℕ} (claims : V → Claim k bits)
    (i : Fin k) : ℕ :=
  ∑ v, (claims v i).val

/-- A product over positions of local claim expansions is a sum over one claim per position of
the product of the counts times the scalar monomial of the summed exponents. -/
theorem prod_sum_claim_eq_sum_prod {R V : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {k bits : ℕ} (scalar : Fin k → R) (count : V → Claim k bits → R) :
    ∏ v, ∑ claim, count v claim * ∏ i, scalar i ^ (claim i).val =
      ∑ claims : V → Claim k bits,
        (∏ v, count v (claims v)) * ∏ i, scalar i ^ ∑ v, (claims v i).val := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun claims _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum _ _ _)

/-- The claims stored in an array of exact-width words. The entry of scalar `i` at job `j` is at
offset `i * jobs + j`. -/
@[expose] def guessedClaims {k jobs bits : ℕ} (xs : Fin (k * jobs) → BitString bits)
    (j : Fin jobs) : Claim k bits :=
  fun i => BitString.equivFin bits (xs ⟨i.val * jobs + j.val, by
    rw [Nat.mul_comm i.val]
    exact Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt⟩)

/-- Exact-width arrays enumerate all claim assignments in any numbering of the jobs. -/
def guessedClaimsEquiv (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs) :
    (Fin (k * jobs) → BitString bits) ≃ (V → Claim k bits) :=
  BitString.blocksEquiv.trans <| (Equiv.piComm fun _ _ => BitString bits).trans <|
    Equiv.arrowCongr e.symm (Equiv.arrowCongr (Equiv.refl _) (BitString.equivFin bits))

/-- The bijection reads the claims of the job numbered by each position. -/
theorem guessedClaimsEquiv_apply (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs)
    (xs : Fin (k * jobs) → BitString bits) :
    guessedClaimsEquiv k bits e xs = fun v => guessedClaims xs (e v) := by
  funext v i
  simp only [guessedClaimsEquiv, guessedClaims, Equiv.trans_apply, BitString.blocksEquiv_apply,
    Equiv.piComm_apply, Equiv.arrowCongr_apply, BitString.block_apply, Equiv.symm_symm,
    Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  congr 2
  ext
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

/-- The public totals of an array are the totals of the claim assignment it encodes, in any
numbering of the jobs. -/
theorem totals_guessedClaims {k jobs bits : ℕ} {V : Type*} [Fintype V]
    (e : V ≃ Fin jobs) (xs : Fin (k * jobs) → BitString bits) :
    totals (guessedClaims xs) = fun i => ∑ v, (guessedClaimsEquiv k bits e xs v i).val := by
  rw [guessedClaimsEquiv_apply]
  funext i
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
