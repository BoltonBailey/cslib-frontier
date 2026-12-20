/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `szegedy_simps`

Declares the domain simp set `szegedy_simps` in a dedicated `Init` module so that
`CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Swap` and
`CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk` can populate and invoke
`simp only [szegedy_simps]`.

## Main definitions

* `szegedy_simps`: normalizes Szegedy walk isometry/swap products (`Aᴴ A`, `Bᴴ B`, `Aᴴ B`, `Bᴴ A`,
  `Aᴴ S`, `Bᴴ S`, `S A`, `S S`), lifted Hermitian dot-product contractions, and lifted
  `WithLp.toLp 2` inner-product contractions.
-/

public meta section

/-- Domain simp set for Szegedy quantum walk operator algebra and lifted inner-product /
dot-product contractions. -/
register_simp_attr szegedy_simps

end
