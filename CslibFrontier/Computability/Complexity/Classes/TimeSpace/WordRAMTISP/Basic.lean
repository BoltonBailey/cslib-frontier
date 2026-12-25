/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Embedding
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.SnapDecoder
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockDecider

/-!
# Simultaneous Time and Space on the Word RAM (`RAMTISP`), Snapshots, and `RAMBlockLang`

Umbrella module re-exporting the deterministic word-RAM simultaneous time-and-space
(`Cslib.WordRAM.RAMTISP`) infrastructure imported by downstream probabilistic and quantum
time–space modules (`TimeSpace.Quantum.Basic`, `ArithmeticNepomnjascii.CRT`,
`TimeSpace.Quantum.VMWSimulation`):

* `WordRAMTISP.Defs`: sparse memory snapshots (`RAMWriteEntry`, `RAMSparseSnapshot`,
  `RAMSparseSnapshot.WellFormed`), write-footprint space semantics (`RunsInWriteSet`,
  `ExecutesInWriteSpace`, `RAMTISP`), and structural closure properties (`RAMTISP_subset_RAMTIME`,
  `RAMTISP_mono`, `RAMTISP_self_eq_RAMTIME`, `compl_mem_RAMTISP`, `RAMTISP_polylog_subset_rpow`).
* `WordRAMTISP.Embedding`: structured `Code` write-space lifting, `TISP ⊆ RAMTISP .additive`
  (`TISP_subset_RAMTISP_additive`), and the constant-space linear-time `palindromeLang` witness
  (`palindrome_mem_RAMTISP_additive_linear_const`).
* `WordRAMTISP.FlatSnap`: flat additive instruction and snapshot representations (`FlatAddInstr`,
  `FlatSnap`, `FlatSparseSnap`), strictly sorted write-table lemmas, and shared quasilinear fold
  primitives.
* `WordRAMTISP.SnapDecoder`: verified total snapshot decoder `decodeFlatSparseSnap` with soundness,
  completeness, and time/space bound `O(|encDecSnapIn q| + (|raw| + 1) * (decSnapW q) ^ D)`
  (`computableInO_decodeFlatSparseSnap`, `2 ≤ D`; pseudo-polynomial in binary-encoded `regs` and
  `w`, polynomial of degree `D ≥ 2` in `maxPC.size`, and quasilinear in `|raw|` when
  `maxPC.size, regs, w = polylog(|raw|)`).
* `WordRAMTISP.BlockLang`: guarded single-block transition language `RAMBlockLang` and query record
  `RAMBlockQuery` (`runs_of_mem_RAMBlockLang`, `mem_RAMBlockLang_of_honest`).
* `WordRAMTISP.BlockDecider`: `RAMTISP .additive` upper bound for the complement of `RAMBlockLang`
  (`ramBlockLang_compl_mem_RAMTISP`).
-/
