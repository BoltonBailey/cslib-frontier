/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
public import CslibFrontier.Computability.Pebbling.Pyramid
public import CslibFrontier.Computability.Pebbling.BlackWhitePyramid.LowerBound

/-!
# Black-white pebbling of pyramids

This file determines the exact visiting and persistent black-white pebbling prices of every
vertex of the pyramid `Π_h` (`Cslib.Pebbling.pyramid h`) in Nordström's game without sliding
([Nordstrom2015Survey], Section 2, Definition 2.1), following Klawe [Klawe1985] and Nordström
[Nordstrom2015Survey], Section 4 (Definitions 4.15–4.16).

For every non-source vertex `v` at level `k = v.level ≥ 1`:

* `blackWhitePebblingPrice (pyramid h) v = (v.level + 1) / 2 + 2`
  (`3, 3, 4, 4, 5, 5, …` for `k = 1, 2, 3, 4, 5, 6, …`);
* `persistentBlackWhitePebblingPrice (pyramid h) v = v.level / 2 + 3`
  (`3, 4, 4, 5, 5, 6, …` for `k = 1, 2, 3, 4, 5, 6, …`).

Compared with [Klawe1985]'s sliding convention (`⌈h/2⌉ + 1` visiting, `⌊h/2⌋ + 2` persistent),
Nordström's non-sliding convention adds `+ 1` to both formulas, matching
`Cslib.Pebbling.blackPebblingPrice_pyramid_top` (`h + 2`, [Cook1974] via [Nordstrom2015Survey],
Theorem 4.8) and yielding an unconditional factor-2 separation between black and black-white
pebbling on `Π_h`.

## Module structure

The lower-bound machinery is factored into four submodules under
`CslibFrontier.Computability.Pebbling.BlackWhitePyramid`:

* `Measure`: level-slice filters, pyramid blocking, connected-component spreading, Klawe's
  measure/potential, and unified component-swap bounds.
* `Reduction`: Klawe's Limited Hiding Cardinality and Move-4 potential drop.
* `SlidingInvariant`: preservation of Klawe's two-clause invariant under disjoint sliding moves.
* `LowerBound`: sink lower bounds and subgraph-embedding pullback to every non-source vertex
  (`PyramidVertex.le_of_blackWhitePebblable`, `PyramidVertex.le_of_persistentBlackWhitePebblable`).

This module re-exports `LowerBound` and proves the matching upper bounds, exact prices, sharp
visiting-vs-persistent gap, and factor-2 black vs. black-white separations.

## Main results

* `Cslib.Pebbling.persistentBlackWhitePebblable_pyramid`,
  `Cslib.Pebbling.blackWhitePebblable_pyramid`: matching upper bounds.
* `Cslib.Pebbling.blackWhitePebblingPrice_pyramid`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid`: exact prices for every non-source
  vertex of `Π_h`.
* `Cslib.Pebbling.blackWhitePebblingPrice_pyramid_top`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top`: **Klawe's theorem** for the sink
  of `Π_h` (`h ≠ 0`).
* `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top_eq_add_one`: sharp `+1`
  visiting-vs-persistent gap on even-height pyramids `Π_{2(m + 1)}`.
* `Cslib.Pebbling.two_mul_blackWhitePebblingPrice_pyramid_top_le`,
  `Cslib.Pebbling.two_mul_persistentBlackWhitePebblingPrice_pyramid_top_le`: factor-2 black vs.
  black-white separation on `Π_h`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974] (black pyramid lower bound
  cited via [Nordstrom2015Survey], Theorem 4.8).
* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985] (internal
  JACM 1985 theorem/page locators recorded as `unverified` in the results registry).
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Section 2 (Definition 2.1,
  Definition 2.4, Proposition 2.5) and Section 4 (Theorem 4.8, Definitions 4.15–4.16; 25 March 2015
  manuscript).
-/

public section

namespace Cslib.Pebbling

/-! ## Upper bounds -/

private theorem pyramid_graded_succ {h : ℕ} (v : PyramidVertex h) (k : ℕ)
    (hvk : v.level = k + 1) :
    ∃ y z, y.level = k ∧ z.level = k ∧ ∀ u, (pyramid h).Adj u v → u = y ∨ u = z :=
  ⟨⟨k, v.pos, by
      have := v.le
      omega⟩,
    ⟨k, v.pos + 1, by
      have := v.le
      omega⟩,
    rfl, rfl, fun u hu => by
      simp only [pyramid_adj, PyramidVertex.ext_iff] at hu ⊢
      omega⟩

/-- Every non-source vertex `v` of `Π_h` is persistently black-white pebblable with
`v.level / 2 + 3` pebbles. -/
theorem persistentBlackWhitePebblable_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    PersistentBlackWhitePebblable (pyramid h) (v.level / 2 + 3) v :=
  persistentBlackWhitePebblable_of_graded_two_pred PyramidVertex.level
    (fun _ hv _ h => Nat.succ_ne_zero _ (hv ▸ (pyramid_adj.1 h).1).symm) pyramid_graded_succ hv

/-- Every non-source vertex `v` of `Π_h` is (visiting) black-white pebblable with
`(v.level + 1) / 2 + 2` pebbles. -/
theorem blackWhitePebblable_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    BlackWhitePebblable (pyramid h) ((v.level + 1) / 2 + 2) v :=
  blackWhitePebblable_of_graded_two_pred PyramidVertex.level
    (fun _ hv _ h => Nat.succ_ne_zero _ (hv ▸ (pyramid_adj.1 h).1).symm) pyramid_graded_succ hv

/-! ## Exact prices and separations -/

/-- Every source of `Π_h` has visiting black-white pebbling price `1`. -/
theorem blackWhitePebblingPrice_pyramid_source {h : ℕ} (v : PyramidVertex h) (hv : v.level = 0) :
    blackWhitePebblingPrice (pyramid h) v = 1 :=
  blackWhitePebblingPrice_eq_one_of_source fun _ h =>
    Nat.succ_ne_zero _ (hv ▸ (pyramid_adj.1 h).1).symm

/-- Every source of `Π_h` has persistent black-white pebbling price `1`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_source {h : ℕ} (v : PyramidVertex h)
    (hv : v.level = 0) :
    persistentBlackWhitePebblingPrice (pyramid h) v = 1 :=
  persistentBlackWhitePebblingPrice_eq_one_of_source fun _ h =>
    Nat.succ_ne_zero _ (hv ▸ (pyramid_adj.1 h).1).symm

/-- **Klawe's theorem (visiting form, arbitrary vertex).** Every non-source vertex `v` of `Π_h`
has visiting black-white pebbling price `(v.level + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    blackWhitePebblingPrice (pyramid h) v = ↑((v.level + 1) / 2 + 2) :=
  blackWhitePebblingPrice_eq (blackWhitePebblable_pyramid v hv)
    fun _ => PyramidVertex.le_of_blackWhitePebblable hv

/-- **Klawe's theorem (persistent form, arbitrary vertex).** Every non-source vertex `v` of `Π_h`
has persistent black-white pebbling price `v.level / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    persistentBlackWhitePebblingPrice (pyramid h) v = ↑(v.level / 2 + 3) :=
  persistentBlackWhitePebblingPrice_eq (persistentBlackWhitePebblable_pyramid v hv)
    fun _ => PyramidVertex.le_of_persistentBlackWhitePebblable hv

/-- **Klawe's theorem (visiting form).** The pyramid `Π_h` of height `h ≥ 1` has visiting
black-white pebbling price `(h + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_pyramid_top {h : ℕ} (hh : h ≠ 0) :
    blackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) = ↑((h + 1) / 2 + 2) :=
  blackWhitePebblingPrice_pyramid _ hh

/-- **Klawe's theorem (persistent form).** The pyramid `Π_h` of height `h ≥ 1` has persistent
black-white pebbling price `h / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_top {h : ℕ} (hh : h ≠ 0) :
    persistentBlackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) = ↑(h / 2 + 3) :=
  persistentBlackWhitePebblingPrice_pyramid _ hh

/-- On every pyramid of positive even height `2 * (m + 1)`, the persistent black-white pebbling
price strictly exceeds the visiting price by `1`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_top_eq_add_one (m : ℕ) :
    persistentBlackWhitePebblingPrice (pyramid (2 * (m + 1)))
        (PyramidVertex.top (2 * (m + 1))) =
      blackWhitePebblingPrice (pyramid (2 * (m + 1)))
        (PyramidVertex.top (2 * (m + 1))) + 1 := by
  rw [persistentBlackWhitePebblingPrice_pyramid_top (by omega),
    blackWhitePebblingPrice_pyramid_top (by omega)]
  norm_cast
  omega

/-- **Black vs. black-white separation on pyramids (visiting form).** For every `h ≥ 1`, twice the
visiting black-white price of `Π_h` exceeds Cook's black pebbling price by at most `3`. -/
theorem two_mul_blackWhitePebblingPrice_pyramid_top_le {h : ℕ} (hh : h ≠ 0) :
    2 * blackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) ≤
      blackPebblingPrice (pyramid h) (PyramidVertex.top h) + 3 := by
  rw [blackWhitePebblingPrice_pyramid_top hh, blackPebblingPrice_pyramid_top hh]
  norm_cast
  omega

/-- **Black vs. black-white separation on pyramids (persistent form).** For every `h ≥ 1`, twice
the persistent black-white price of `Π_h` exceeds Cook's black pebbling price by at most `4`. -/
theorem two_mul_persistentBlackWhitePebblingPrice_pyramid_top_le {h : ℕ} (hh : h ≠ 0) :
    2 * persistentBlackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) ≤
      blackPebblingPrice (pyramid h) (PyramidVertex.top h) + 4 := by
  rw [persistentBlackWhitePebblingPrice_pyramid_top hh, blackPebblingPrice_pyramid_top hh]
  norm_cast
  omega

end Cslib.Pebbling
