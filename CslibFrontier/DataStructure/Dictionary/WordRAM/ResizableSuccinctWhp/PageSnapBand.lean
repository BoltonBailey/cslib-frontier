/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Page-Arena Snapshot Full-Page Selector and Drift Band

Pure natural-number snapshot full-page selection and hysteresis-band preservation under bounded
item-count drift for the resizable succinct high-probability dynamic dictionary. Both the selector
and theorem are **original**, motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul,
SOSA 2024, Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024].

This lightweight leaf module is shared by the Word-RAM tail initializer (`pageInitTailQbMod` in
`PageArenaInitProg`) and the page-arena unpermutation transfer proofs (`PageUnpermRank`) so that
the initializer does not depend on unpermutation rank analysis.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.snapFullPages`: snapshot full-page
  count selector targeting an initial tail count near `3 * pgB / 2`.

## Main results

* `snap_band_of_drift`: any item-count drift `|n_cur - n₀| ≤ pgB / 8` keeps
  `r_cur = n_cur - snapFullPages pgB n₀ * pgB` inside the hysteresis band
  `5 * pgB ≤ 4 * r_cur ≤ 11 * pgB` (`0 < snapFullPages pgB n₀`) for every `2 ≤ pgB`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

/-- Snapshot full-page count chosen for page size `pgB` and snapshot item count `n₀`, targeting
the initial tail count near `3 * pgB / 2`. -/
@[expose] def snapFullPages (pgB n₀ : ℕ) : ℕ :=
  if n₀ < pgB + (pgB + pgB / 2) then 0 else (n₀ - (pgB + pgB / 2)) / pgB

/-- Choosing `q₀ = snapFullPages pgB n₀` at snapshot `n₀` and shifting `n_cur` by
`|n_cur - n₀| ≤ pgB / 8` keeps `r_cur = n_cur - q₀ * pgB` inside the hysteresis band
`5 * pgB ≤ 4 * r_cur ≤ 11 * pgB` (`0 < q₀`) for every `2 ≤ pgB`. -/
theorem snap_band_of_drift {pgB n₀ n_cur : ℕ} (hB2 : 2 ≤ pgB)
    (hlo : n₀ ≤ n_cur + pgB / 8) (hhi : n_cur ≤ n₀ + pgB / 8) :
    let q₀ := snapFullPages pgB n₀
    q₀ * pgB ≤ n_cur ∧
    4 * (n_cur - q₀ * pgB) ≤ 11 * pgB ∧
    (0 < q₀ → 5 * pgB ≤ 4 * (n_cur - q₀ * pgB)) := by
  dsimp only [snapFullPages]
  split_ifs with hsm
  · exact ⟨by omega, by omega, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · have hbase : n₀ - (pgB + pgB / 2) =
        ((n₀ - (pgB + pgB / 2)) / pgB) * pgB + (n₀ - (pgB + pgB / 2)) % pgB := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod _ _).symm
    have hlt : (n₀ - (pgB + pgB / 2)) % pgB < pgB := Nat.mod_lt _ (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩

private example :
    snapFullPages 32 80 = 1 ∧
    1 * 32 ≤ 76 ∧ 4 * (76 - 1 * 32) ≤ 11 * 32 ∧ 5 * 32 ≤ 4 * (76 - 1 * 32) := by
  have h := snap_band_of_drift (pgB := 32) (n₀ := 80) (n_cur := 76)
    (by decide) (by decide) (by decide)
  dsimp only at h
  have hq : snapFullPages 32 80 = 1 := by decide
  rw [hq] at h
  obtain ⟨hge, hhi, hlo⟩ := h
  exact ⟨hq, hge, hhi, hlo (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
