/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi

register_result "cai-chen-li-permanent" where
  title := "Quadratic determinantal complexity lower bound for the permanent in characteristic ≠ 2"
  topic := "algebraic complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Arithmetic.sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero
  ]
  review := .recorded
  scope := "Library-original proof of the Mignon–Ressayre bound n² / 2 over every field of \
    characteristic ≠ 2, following the characteristic-zero result of Mignon–Ressayre \
    (MignonRessayre2004) and prior quadratic lower-bound work of Cai–Chen–Li (CaiChenLi2010, \
    Computational Complexity 19(1), 2010, §2.2, Corollary 2.4, p. 43; see caichenli2010 in \
    manual/sources.md). That published corollary obtains (n - 2)(n - 3) / 2 for infinitely many \
    positive n in each odd prime characteristic, so this bound \
    (n ^ 2 ≤ 2 * dc(perm_n) for all n and every field with (2 : K) ≠ 0) is strictly stronger. \
    Over any field K with (2 : K) ≠ 0 and every n : ℕ, proves \
    (n : ℕ∞) ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent in the \
    affine-linear matrix entry model (HasDeterminantalRepresentation / determinantalComplexity). \
    Boundary cases n < 4 follow from the characteristic-free Mignon–Ressayre lemma \
    sq_le_two_mul_determinantalComplexity_permanent since (n - 1)! ∈ {1, 2} is nonzero by h2; \
    the hypothesis (2 : K) ≠ 0 is necessary because in characteristic 2 permanent = determinant \
    has determinantal complexity n. For n ≥ 4, the proof uses a self-contained two-parameter \
    deformation over RatFunc (RatFunc K) and PowerSeries (RatFunc K) covering both \
    (n : K) - 1 ≠ 0 (full Hessian rank via Schur complement) and (n : K) - 1 = 0 (rank bound \
    restricted to ker (gradient x perm) via kerBasis)."
