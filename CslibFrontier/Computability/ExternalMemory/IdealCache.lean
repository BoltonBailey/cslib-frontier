/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.Defs
public import Mathlib.Data.ENat.Monoid

/-!
# Resource-augmented LRU vs. ideal-cache replacement competitiveness

This file is an intermediate step toward the ideal-cache justification of
[Frigo, Leiserson, Prokop, and Ramachandran, *Cache-Oblivious
Algorithms*][FrigoLeisersonProkopRamachandran1999], Section 6 ("Theoretical justifications for the
ideal-cache model"): it formalizes **only the `2×` LRU-vs-ideal-cache replacement competitiveness
lemma** (Section 6, Lemma 12, via the LRU part of [Sleator and Tarjan, *Amortized Efficiency of
List Update and Paging Rules*, Section 4 ("Paging"), Theorem 6, pp. 207–208][SleatorTarjan1985]),
and **not** the full FLPR ideal-cache theorem (Section 6, Theorem 17).

* For any two machine parameterizations `P_opt` and `P_lru` with `P_opt.cacheBlocks ≤
  P_lru.cacheBlocks`, LRU with `k_lru = P_lru.cacheBlocks` blocks is
  `k_lru / (k_lru - k_opt + 1)`-competitive against the ideal cache with `k_opt = P_opt.cacheBlocks`
  blocks (with additive constant `k_opt` for arbitrary valid initial caches, and `0` from empty
  initial caches `∅`).
* Doubling the internal memory capacity from `(M, B)` to `(2 * M, B)` (`P.doubleMem`) satisfies
  `2 * P.cacheBlocks ≤ P.doubleMem.cacheBlocks` for every `0 < B ≤ M` (without assuming `B ∣ M`),
  yielding the `2×` LRU-vs-ideal-cache replacement competitiveness lemma (reparametrizing FLPR
  Section 6, Lemma 12 from `(Z, L)` vs `(Z / 2, L)` to `(2 * M, B)` vs `(M, B)`):
  * From an empty initial cache `∅`:
    `lruIOCost P.doubleMem ∅ reqs ≤ 2 * idealIOCost P ∅ reqs`.
  * From a valid initial LRU cache `s_lru` and any initial cache `s_opt` (the bound holds trivially
    as `≤ ⊤` when `s_opt` exceeds capacity):
    `lruIOCost P.doubleMem s_lru reqs ≤ 2 * idealIOCost P s_opt reqs + P.cacheBlocks`.

### Model boundaries and scope

All bounds live in the two-level fixed-block demand-paging miss-count model of
`CslibFrontier.Computability.ExternalMemory.Defs` (`1` per miss, `0` per hit, without separate
dirty write-back charges or explicit-DAM block repacking). In particular, this file does **not**
formalize FLPR's regularity assumption (Section 6, Corollary 13, eq. (14)), multilevel LRU
inclusion (Lemmas 14–15), 2-universal hashing to eliminate automatic replacement and full
associativity (Lemma 16), or expected optimality in multilevel models with explicit memory
management (Theorem 17).

## Main results

* `Cslib.ExternalMemory.lruIOCost_resource_augmented`,
  `Cslib.ExternalMemory.lruIOCost_empty_resource_augmented`: intermediate step lifting the LRU part
  of Sleator–Tarjan Theorem 6 to `ExternalMemory.Params`.
* `Cslib.ExternalMemory.lruIOCost_doubleMem_empty_le`,
  `Cslib.ExternalMemory.lruIOCost_doubleMem_le`: intermediate step formalizing the `2×`
  LRU-vs-ideal-cache replacement competitiveness lemma after FLPR Section 6, Lemma 12
  (`Q_LRU(2M, B) ≤ 2 · Q_OPT(M, B)` from `∅`, and `≤ 2 · Q_OPT(M, B) + M / B` from arbitrary valid
  initial caches).

## References

* [M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, *Cache-Oblivious
  Algorithms*][FrigoLeisersonProkopRamachandran1999], Section 6 ("Theoretical justifications for the
  ideal-cache model"), Lemma 12.
* [D. D. Sleator and R. E. Tarjan, *Amortized Efficiency of List Update and Paging
  Rules*][SleatorTarjan1985], Section 4 ("Paging"), Theorem 6, pp. 207–208.
-/

public section

namespace Cslib.ExternalMemory

open Cslib.DataStructure.Paging

/-- Intermediate step lifting the LRU part of [SleatorTarjan1985], Section 4, Theorem 6,
pp. 207–208 to the `(M, B)` demand-paging model (arbitrary valid initial LRU cache `s_lru` and
arbitrary `s_opt`; not the full cited theorem, which also covers FIFO): for
`P_opt.cacheBlocks ≤ P_lru.cacheBlocks`,
`(k_lru - k_opt + 1) * lruIOCost P_lru s_lru reqs ≤
  k_lru * idealIOCost P_opt s_opt reqs + (k_lru - k_opt + 1) * k_opt`. -/
theorem lruIOCost_resource_augmented {P_lru P_opt : Params}
    (hcap : P_opt.cacheBlocks ≤ P_lru.cacheBlocks) (s_lru : LRUState P_lru)
    (s_opt : Finset ℕ) (reqs : List ℕ) :
    ((P_lru.cacheBlocks - P_opt.cacheBlocks + 1 : ℕ) : ℕ∞) * lruIOCost P_lru s_lru reqs ≤
      P_lru.cacheBlocks * idealIOCost P_opt s_opt reqs +
        ((P_lru.cacheBlocks - P_opt.cacheBlocks + 1 : ℕ) : ℕ∞) * P_opt.cacheBlocks := by
  by_cases hs_opt : ValidCache P_opt.cacheBlocks s_opt
  · obtain ⟨states, hv, hcost⟩ := exists_validSchedule_idealIOCost P_opt hs_opt reqs
    rw [← hcost]
    have h := lruFaults_resource_augmented P_opt.cacheBlocks_pos hcap s_lru.nodup hs_opt hv
    rw [← ENat.natCast_mul, ← ENat.natCast_mul, ← ENat.natCast_mul, ← ENat.natCast_add]
    exact ENat.natCast_le_natCast.mpr h
  · rw [(idealIOCost_eq_top_iff P_opt s_opt reqs).mpr hs_opt,
      ENat.mul_top (fun h => P_lru.cacheBlocks_pos.ne' (ENat.natCast_inj.mp h)), top_add]
    exact le_top

/-- Intermediate step lifting the empty-cache LRU refinement after [SleatorTarjan1985], Section 4,
Theorem 6 and p. 208 remark to the `(M, B)` demand-paging model (zero additive constant):
for `P_opt.cacheBlocks ≤ P_lru.cacheBlocks`,
`(k_lru - k_opt + 1) * lruIOCost P_lru ∅ reqs ≤ k_lru * idealIOCost P_opt ∅ reqs`. -/
theorem lruIOCost_empty_resource_augmented {P_lru P_opt : Params}
    (hcap : P_opt.cacheBlocks ≤ P_lru.cacheBlocks) (reqs : List ℕ) :
    ((P_lru.cacheBlocks - P_opt.cacheBlocks + 1 : ℕ) : ℕ∞) * lruIOCost P_lru ∅ reqs ≤
      P_lru.cacheBlocks * idealIOCost P_opt ∅ reqs := by
  obtain ⟨states, hv, hcost⟩ :=
    exists_validSchedule_idealIOCost P_opt (validCache_empty P_opt.cacheBlocks) reqs
  rw [← hcost]
  have h := lruFaults_empty_resource_augmented P_opt.cacheBlocks_pos hcap hv
  rw [← lruIOCost_empty] at h
  rw [← ENat.natCast_mul, ← ENat.natCast_mul]
  exact ENat.natCast_le_natCast.mpr h

/-- Intermediate step formalizing the `2×` LRU-vs-ideal-cache replacement competitiveness lemma
from empty initial caches (after [FrigoLeisersonProkopRamachandran1999], Section 6, Lemma 12, via
[SleatorTarjan1985], Section 4, Theorem 6, pp. 207–208; not the full FLPR ideal-cache theorem of
Section 6, Theorem 17): in the two-level demand-paging miss-count model, an LRU cache with doubled
internal memory `(2 * M, B)` incurs at most twice as many block transfers as an ideal (offline
optimal) cache with internal memory `(M, B)`, with zero additive constant. -/
theorem lruIOCost_doubleMem_empty_le (P : Params) (reqs : List ℕ) :
    (lruIOCost P.doubleMem ∅ reqs : ℕ∞) ≤ 2 * idealIOCost P ∅ reqs := by
  obtain ⟨states, hv, hcost⟩ :=
    exists_validSchedule_idealIOCost P (validCache_empty P.cacheBlocks) reqs
  rw [← hcost]
  have h := lruFaults_double_le_two_mul P.cacheBlocks_pos P.two_mul_cacheBlocks_le_doubleMem hv
  rw [← lruIOCost_empty] at h
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_mul]
  exact ENat.natCast_le_natCast.mpr h

/-- Intermediate step refining the `2×` LRU-vs-ideal-cache replacement competitiveness lemma to
arbitrary initial caches (after [FrigoLeisersonProkopRamachandran1999], Section 6, Lemma 12,
and [SleatorTarjan1985], Section 4, Theorem 6, pp. 207–208; not the full FLPR ideal-cache theorem):
an LRU cache of capacity `(2 * M, B)` starting from any valid cache `s_lru` incurs at most
`2 * idealIOCost P s_opt reqs + M / B` block transfers against an ideal cache of capacity `(M, B)`
starting from any initial cache `s_opt`. -/
theorem lruIOCost_doubleMem_le (P : Params) (s_lru : LRUState P.doubleMem)
    (s_opt : Finset ℕ) (reqs : List ℕ) :
    (lruIOCost P.doubleMem s_lru reqs : ℕ∞) ≤ 2 * idealIOCost P s_opt reqs + P.cacheBlocks := by
  by_cases hs_opt : ValidCache P.cacheBlocks s_opt
  · obtain ⟨states, hv, hcost⟩ := exists_validSchedule_idealIOCost P hs_opt reqs
    rw [← hcost]
    have h := lruFaults_double_anyInit_le P.cacheBlocks_pos P.two_mul_cacheBlocks_le_doubleMem
      s_lru.nodup hs_opt hv
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_mul, ← ENat.natCast_add]
    exact ENat.natCast_le_natCast.mpr h
  · rw [(idealIOCost_eq_top_iff P s_opt reqs).mpr hs_opt,
      ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0), top_add]
    exact le_top

end Cslib.ExternalMemory
