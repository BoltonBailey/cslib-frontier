/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.DiagonalHypersurface
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzUchiyama
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.ModularInverseInterval

/-!
# Weil Kloosterman Bounds, Salié Sums, Diagonal Hypersurfaces, and Carlitz–Uchiyama Laws

Umbrella module re-exporting the zero-cohomology exponential-sum development over arbitrary finite
fields `F` (including characteristic `2`), combining Stepanov's Hasse-derivative polynomial method
over extension towers with Carlitz's finite-Euler-product `L`-functions and pole-blowup
amplification:

* `CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums`:
  `traceAddChar`, classification of additive characters (`exists_mulShift_traceAddChar`), and exact
  Gauss–Jacobi identities (`gaussSum_norm_sq`, `gaussSum_quadraticChar_sq`,
  `jacobiSum_mul_gaussSum_and_norm`).
* `CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.DiagonalHypersurface`:
  Weil's (1949) diagonal hypersurface point-count bounds (`abs_card_diagonal_hypersurface_sub_le`
  for both `b ≠ 0` and `b = 0`).
* `KloostermanMomentsAndSalie`:
  `kloostermanSum`, `salieSum`, exact 1st–3rd Kloosterman moments (`kloostermanSum_moments`), and
  Salié's (1931) closed form (`salieSum_eq_and_norm_le`).
* `CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound`:
  Frobenius eigenvalue factorization and extension-field power-sum identity ([Carlitz1969], §5,
  (5.2) and (5.5), p. 187) together with Weil's root-norm equalities
  (`exists_kloosterman_frobenius_roots`), and Weil's (1948) sharp bound
  `norm_kloostermanSum_le_two_mul_sqrt` across every finite field.
* `CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzUchiyama`:
  Carlitz–Uchiyama (1957) polynomial bound (`norm_sum_addChar_eval_le`), full Artin–Schreier
  dichotomy (`norm_sum_traceAddChar_eval_dichotomy`), `𝔽₄` noncanonical sharpness witness
  (`exists_noncanonical_addChar_artinSchreier_counterexample`), and dual binary BCH weight sandwich
  (`carlitz_uchiyama_dual_bch_weight_sq_le`).
* `ModularInverseInterval`:
  equidistribution of modular inverses in short intervals (`abs_card_inv_mem_interval_sub_le`).

## Main results

All public definitions and theorems from the submodules listed above are re-exported unchanged in
`Cslib.NumberTheory`.

## Implementation notes

The proof machinery shared privately by the Weil Kloosterman and Carlitz–Uchiyama proofs is split
into four dedicated internal submodules under
`CslibFrontier/Foundations/NumberTheory/KloostermanSalieAndCarlitzUchiyama/`:
`PoleBlowupAndNewton`, `StepanovCoarse`, `StepanovKloosterman`, and `CarlitzFrobenius`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
* H. Salié, *Über die Kloostermanschen Summen `S(u, v; q)`*, Math. Z. 34 (1931), 91–109.
* L. Carlitz and S. Uchiyama, *Bounds for exponential sums*, Duke Math. J. 24 (1957), 37–41.
* [L. Carlitz, *Kloosterman sums and finite field extensions*][Carlitz1969], Acta Arith. 16
  (1969), 179–194 (§5, (5.2) and (5.5), p. 187).
-/
