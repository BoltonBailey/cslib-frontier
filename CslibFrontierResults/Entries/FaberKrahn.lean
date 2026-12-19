/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Sobolev.FaberKrahn

/-!
# Faber–Krahn inequality

Result registry entry accompanying `Foundations/Analysis/Sobolev/FaberKrahn.lean`.
-/

open Cslib.ForMathlib.Analysis

register_result "faber-krahn-dirichlet-first-eigenvalue" where
  title := "Faber–Krahn inequality for the first Dirichlet Laplacian eigenvalue"
  topic := "spectral geometry"
  sources := [
    { paper := Krahn1925,
      theorem := "Theorem (eqs. (1)--(3), p. 97; eq. (17), p. 100)",
      locator := "Mathematische Annalen 94 (1925), pp. 97--100 (GDZ scan, SHA-256 0c6fe24d)" },
    { paper := Krahn1926,
      theorem := "Section 3 (pp. 39--43)",
      locator := "Acta Comm. Univ. Dorpatensis A IX.1 (1926), monograph pp. 1--44 (OJS 29446)" }
  ]
  theorems := [
    faber_krahn_dirichletFirstEig,
    faber_krahn_rayleigh_le,
    faber_krahn_dirichletFirstEig_of_open
  ]
  review := .recorded
  scope := "Proves the weak n-dimensional Faber--Krahn inequality for dirichletFirstEig over \
    arbitrary sets Omega in EuclideanSpace Real (Fin n) (all n : Nat, including n = 0 \
    subsingleton and n = 1) with nonempty interior and volume at most Metric.ball 0 R. \
    Krahn1925 treats n = 2 (eqs. (1)--(3) p. 97, eq. (17) p. 100); Krahn1926 (Section 3, \
    pp. 39--43) treats n >= 3. Polarization covers all n uniformly without assuming 1 <= n or \
    0 < R (deriving 0 < R from nonempty interior or nonzero test function), using C_c^infty \
    Rayleigh quotients (nonempty interior via dirichletFirstEig_set_nonempty avoids Real.sInf \
    empty = 0). Strict equality and H_0^1 eigenfunction attainment are out of scope."
