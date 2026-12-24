/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
meta import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance

/-!
# Tests for materialized `ExtendedSTNU.worstDist`

Kernel-verified boundary checks and compiled `@[csimp]` scaling regressions for
`Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.worstDist`:

* exact small-instance evaluation (`n = 2, 3`, empty pivots `ks = []`, duplicate pivots,
  disconnected vertex returning `⊤`, and zero contingent links `K = Fin 0`) verified by
  `decide +kernel`;
* compiled `#guard` checks on `n = 7` and `n = 15` (single-pair and full `n × n` multi-pair reads
  through a partially applied `let wd := N.worstDist ks`) plus a multi-link (`k = 3`) instance at
  `n = 10` that time out if `@[csimp]` materialization or LCNF arity-lifting protection is reverted.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.Uncertainty.WorstDistance

open Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.TemporalNetworks.ExtendedSTNU

/-- An `n`-vertex chain STNU with forward edges of weight `5`, backward edges of weight `-1`, one
contingent link `(0, 1)` with bounds `[1, 3]`, and uniform wait `-2`. -/
def chainStnu (n : ℕ) (hn : 0 < n) : ExtendedSTNU (Fin n) (Fin 1) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = j.val then (5 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act _ := ⟨0, hn⟩
  tgt _ := ⟨if h : 1 < n then 1 else 0, by split_ifs with h <;> omega⟩
  lower _ := 1
  upper _ := 3
  wait _ _ := (-2 : ℤ)

/-- An `n`-vertex STNU with `3` contingent links and an isolated vertex `n - 1` (no edges to or
from `n - 1`) to test multi-link waits alongside `⊤` entries. -/
def multiLinkStnu (n : ℕ) (hn : 4 < n) : ExtendedSTNU (Fin n) (Fin 3) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = n ∨ j.val + 1 = n then ⊤
    else if i.val + 1 = j.val then (4 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act k := ⟨k.val, by omega⟩
  tgt k := ⟨k.val + 1, by omega⟩
  lower _ := 1
  upper _ := 2
  wait x k := if x.val + 1 = n then ⊤ else if x.val = k.val + 2 then (-1 : ℤ) else ⊤

/-- An `n`-vertex network with zero contingent links (`K = Fin 0`). -/
def zeroLinkStnu (n : ℕ) : ExtendedSTNU (Fin n) (Fin 0) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = j.val then (3 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act k := k.elim0
  tgt k := k.elim0
  lower k := k.elim0
  upper k := k.elim0
  wait _ k := k.elim0

/-- Kernel-verified base values on `chainStnu 2` and `chainStnu 3`, plus empty-pivot (`ks = []`),
duplicate-pivot (`ks.length = 5` vs `3`), and zero-link boundary cases. -/
example :
    (chainStnu 2 (by decide)).worstDist (List.finRange 2) ⟨0, by decide⟩ ⟨1, by decide⟩ =
      ((0 : ℤ) : WithTop ℤ) ∧
    (chainStnu 3 (by decide)).worstDist (List.finRange 3) ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((4 : ℤ) : WithTop ℤ) ∧
    (chainStnu 3 (by decide)).worstDist [] ⟨0, by decide⟩ ⟨2, by decide⟩ = ⊤ ∧
    (chainStnu 3 (by decide)).worstDist [0, 0, 1, 2, 1] ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((2 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist (List.finRange 3) ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((6 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist [0, 0, 1, 2, 1] ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((6 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist (List.finRange 3) ⟨2, by decide⟩ ⟨0, by decide⟩ =
      ((-2 : ℤ) : WithTop ℤ) := by
  decide +kernel

/-- Sums all finite entries and counts non-`⊤` entries over all pairs `(x, y)` using a single
partially applied `let wd := N.worstDist ks` table. -/
meta def allPairsSummary {n c : ℕ} (N : ExtendedSTNU (Fin n) (Fin c) ℤ) (ks : List (Fin n)) :
    ℕ × ℤ :=
  let wd := N.worstDist ks
  let vs := List.finRange n
  vs.foldl (fun acc x =>
    vs.foldl (fun (cnt, sum) y =>
      match wd x y with
      | ⊤ => (cnt, sum)
      | (v : ℤ) => (cnt + 1, sum + v)) acc) (0, 0)

-- Compiled `@[csimp]` regressions: unmaterialized `worstDist` hangs past 20s already at `n = 7`
-- for a single pair and blows up as `Theta((n + k + 1)^n * n^3)`.
#guard (chainStnu 7 (by decide)).worstDist (List.finRange 7)
    ⟨0, by decide⟩ ⟨6, by decide⟩ == ((20 : ℤ) : WithTop ℤ)
#guard allPairsSummary (chainStnu 7 (by decide)) (List.finRange 7) == (49, 96)

#guard (chainStnu 15 (by decide)).worstDist (List.finRange 15)
    ⟨0, by decide⟩ ⟨14, by decide⟩ == ((52 : ℤ) : WithTop ℤ)
#guard allPairsSummary (chainStnu 15 (by decide)) (List.finRange 15) == (225, 1437)
#guard
  let wd := (chainStnu 15 (by decide)).worstDist (List.finRange 15)
  let rows := List.ofFn fun i : Fin 15 => List.ofFn fun j : Fin 15 => wd i j
  rows.length == 15 && decide (∀ u v : Fin 15, wd u v ≤ ((52 : ℤ) : WithTop ℤ))

-- Multi-link (`k = 3`) with an isolated vertex (`n - 1`) at `n = 10`: verifies both finite paths
-- across multiple contingent waits and `⊤` preservation for unreachable pairs.
#guard
  let N := multiLinkStnu 10 (by decide)
  let wd := N.worstDist (List.finRange 10)
  wd ⟨0, by decide⟩ ⟨8, by decide⟩ == ((26 : ℤ) : WithTop ℤ) &&
    wd ⟨8, by decide⟩ ⟨0, by decide⟩ == ((-8 : ℤ) : WithTop ℤ) &&
    wd ⟨0, by decide⟩ ⟨9, by decide⟩ == ⊤ &&
    wd ⟨9, by decide⟩ ⟨0, by decide⟩ == ⊤ &&
    wd ⟨9, by decide⟩ ⟨9, by decide⟩ == ((0 : ℤ) : WithTop ℤ)

-- Zero-link (`k = 0`) scaling check at `n = 10`.
#guard
  let N := zeroLinkStnu 10
  let wd := N.worstDist (List.finRange 10)
  wd ⟨0, by decide⟩ ⟨9, by decide⟩ == ((27 : ℤ) : WithTop ℤ) &&
    wd ⟨9, by decide⟩ ⟨0, by decide⟩ == ((-9 : ℤ) : WithTop ℤ)

end CslibFrontierTests.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
