/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpNegSqTable

/-!
# Tables of `exp (-y j²)` for a grid of step `σ / 32`

With grid step `h = σ / 32` and floor variance `v = σ²`, the Gaussian values at grid points are
`exp (-y j²)` with `y = h² / (2 v) = 1 / 2048`. The two tables below hold `2 ^ 64 exp (-y j²)`
for `j = 0, …, 32` (out to one standard deviation), rounded down and up. The kernel checks them,
and the last entries enclose `2 ^ 64 exp (-1 / 2)`.
-/

set_option linter.privateModule false

open Real Cslib.ForMathlib.Real

namespace Cslib.ExpNegSqTableTests

/-- `2 ^ 64 exp (-j² / 2048)`, rounded down, for `j = 0, …, 32`. -/
private def lowerTable : List ℕ :=
    [18446744073709551616, 18437739073120195921, 18410750438167364677, 18365857140667721872,
     18303190372430456777, 18222932906495498102, 18125318208971532142, 18010629307514100214,
     17879197424118840450, 17731400381472817780, 17567660793594453966, 17388444052887279731,
     17194256127023017947, 16985641180244903684, 16763179034733388857, 16527482488595491503,
     16279194507819420709, 16018985310172544814, 15747549359509537414, 15465602289296376640,
     15173877774344014890, 14873124369783675151, 14564102336206002228, 14247580469632231804,
     13924332954591997730, 13595136258055494205, 13260766081314726376, 12921994386137867526,
     12579586510641594427, 12234298389348829976, 11886873890834426608, 11538042285220393637,
     11188515852577165246]

/-- `2 ^ 64 exp (-j² / 2048)`, rounded up, for `j = 0, …, 32`. -/
private def upperTable : List ℕ :=
    [18446744073709551616, 18437739073120195922, 18410750438167364682, 18365857140667721883,
     18303190372430456796, 18222932906495498131, 18125318208971532183, 18010629307514100268,
     17879197424118840519, 17731400381472817866, 17567660793594454070, 17388444052887279855,
     17194256127023018092, 16985641180244903852, 16763179034733389049, 16527482488595491719,
     16279194507819420950, 16018985310172545081, 15747549359509537707, 15465602289296376960,
     15173877774344015238, 14873124369783675526, 14564102336206002630, 14247580469632232233,
     13924332954591998186, 13595136258055494688, 13260766081314726885, 12921994386137868060,
     12579586510641594985, 12234298389348830558, 11886873890834427213, 11538042285220394263,
     11188515852577165892]

/-- The lower table passes its check, with `2 ^ 64 exp (-1 / 2048)` bounded below through eight
Taylor terms. -/
private theorem lowerTable_ok :
    expNegSqLowerOk 64 8 18437739073120195921 (1 / 2048) lowerTable = true := by
  decide +kernel

/-- The upper table passes its check. -/
private theorem upperTable_ok :
    expNegSqUpperOk 64 8 18437739073120195922 (1 / 2048) upperTable = true := by
  decide +kernel

/-- The last entries enclose `2 ^ 64 exp (-1 / 2)`. -/
example : (lowerTable.getD 32 0 : ℝ) ≤ 2 ^ 64 * exp (-(1 / 2)) ∧
    2 ^ 64 * exp (-(1 / 2)) ≤ (upperTable.getD 32 0 : ℝ) := by
  have h1 := getD_le_of_expNegSqLowerOk lowerTable_ok 32
  have h2 := le_getD_of_expNegSqUpperOk upperTable_ok (j := 32) (by decide)
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- A wrong table is rejected: doubling the last entry of the lower table breaks its check. -/
example : expNegSqLowerOk 64 8 18437739073120195921 (1 / 2048)
    (lowerTable.set 32 (2 * lowerTable.getD 32 0)) = false := by
  decide +kernel

end Cslib.ExpNegSqTableTests
