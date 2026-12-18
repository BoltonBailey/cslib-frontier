/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.GameTheory.Network.ReverseReachability
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Selecting a seed by residual degree on the word RAM

The selection step of `BuildSeedSet` in [BorgsBrautbarChayesLucier2016],
arXiv:1212.0884v5, Algorithm 1, p. 6, chooses an unselected vertex of maximum
residual degree. `selectSeedCode` scans vertices in increasing order, changing its
candidate only on strict improvement. A score of zero marks a selected vertex.
An unselected vertex of degree zero still has score one and can win.

## Main results

* `selectSeedCode_spec` proves that the scan makes the same choice as
  `submodularGreedyStep` on vertices in increasing order.
-/

public section

namespace Cslib.Algorithms.WordRAM

open Cslib.WordRAM DFS.Reg Cslib.GameTheory.Network Cslib.Algorithms.Lean.Submodular

private def selectSeedBody : Code .standard 28 := ram[
  addr ← compB + jReg; vReg ← *addr;
  if jEndReg < vReg then [
    jEndReg ← vReg; uReg ← jReg
  ] else [ jEndReg ← jEndReg ];
  jReg ← jReg + cOne ]

/-- Scan the `nVerts` scores starting at `compB`. Return the vertex in `uReg`
and its score in `jEndReg`. -/
def selectSeedCode : Code .standard 28 := ram[
  jReg ← cZero; jEndReg ← cZero;
  ⟪.loop (.lt jReg nVerts) selectSeedBody⟫ ]

variable {n : ℕ} {ι : Type*} [Fintype ι] (samples : ι → Finset (Fin n)) (S : Finset (Fin n))

-- A scan of the unseen suffix, preceded by the current winner if one exists,
-- must give exactly the same result as a scan of all the vertices.
private def Pending (xs : List (Fin n)) (best score : ℕ) : Prop :=
  let step := fun ys => submodularGreedyStep (rrCoverage samples) ys S
  (score = 0 ∧ step xs = step (List.finRange n)) ∨
    ∃ b : Fin n, b ∉ S ∧ best = b.val ∧ score = rrResidualDegree samples S b + 1 ∧
      step (b :: xs) = step (List.finRange n)

private theorem Pending.next (v : Fin n) (xs : List (Fin n)) (b p q : ℕ)
    (hq : q = if v ∈ S then 0 else rrResidualDegree samples S v + 1)
    (h : Pending samples S (v :: xs) b p) :
    if p < q then Pending samples S xs v.val q else Pending samples S xs b p := by
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv] at hq
    rw [hq, ite_eq_right (Nat.not_lt_zero p)]
    simpa [Pending, submodularGreedyStep, List.filter_cons, hv] using h
  rw [ite_eq_right hv] at hq
  rcases h with ⟨rfl, he⟩ | ⟨u, hu, rfl, rfl, he⟩
  · rw [ite_eq_left (by omega : 0 < q)]
    exact Or.inr ⟨v, hv, rfl, hq, he⟩
  have hlt : rrCoverage samples (insert u S) < rrCoverage samples (insert v S) ↔
      rrResidualDegree samples S u + 1 < q := by
    rw [← sub_lt_sub_iff_right (rrCoverage samples S), ← marginalGain, ← marginalGain,
      marginalGain_rrCoverage, marginalGain_rrCoverage, Nat.cast_lt, hq, Nat.add_lt_add_iff_right]
  split
  · rename_i hp
    refine Or.inr ⟨v, hv, rfl, hq, ?_⟩
    simpa [submodularGreedyStep, hu, hv, scanCandidates, hlt.mpr hp] using he
  · rename_i hp
    refine Or.inr ⟨u, hu, rfl, rfl, ?_⟩
    simpa [submodularGreedyStep, hu, hv, scanCandidates, mt hlt.mp hp] using he

/-- With the residual scores already stored, a single read-only pass selects exactly the
vertex inserted by the coverage greedy step, including its tie-breaking rule. -/
theorem selectSeedCode_spec {w : ℕ} (hS : S.card < n) (base : ℕ) (hfit : Fits w (base + n))
    {x : Data 28} (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1)
    (hn : x.regs nVerts = n) (hb : x.regs compB = base)
    (hscores : ∀ v : Fin n, x.mem (base + v.val) =
      if v ∈ S then 0 else rrResidualDegree samples S v + 1) :
    ∃ y, ExecWithin w selectSeedCode x y (9 * n + 4) ∧ y.mem = x.mem ∧
      (∀ r : Fin 28, r.val < 23 → y.regs r = x.regs r) ∧
      ∃ v : Fin n, v ∉ S ∧ y.regs uReg = v.val ∧ y.regs jEndReg = rrResidualDegree samples S v + 1 ∧
        submodularGreedyStep (rrCoverage samples) (List.finRange n) S = insert v S := by
  wram_exec * [selectSeedCode, hc0]
  wram_loop_count
    (fun i y => y.mem = x.mem ∧
      Pending samples S ((List.finRange n).drop i) (y.regs uReg) (y.regs jEndReg))
    limit n cost 7 [hn]
  · exact Or.inl ⟨rfl, rfl⟩
  · rintro i hlt v m hi ⟨rfl, hp⟩
    rw [List.drop_eq_getElem_cons (by simpa using hlt), List.getElem_finRange] at hp
    have hnext := Pending.next samples S ⟨i, hlt⟩ _ _ _ _ (hscores ⟨i, hlt⟩) hp
    wram_exec * [selectSeedBody, hb, hi, hc1]
    all_goals
      wram_simp
      simpa [hc] using hnext
  · rintro v m _ ⟨hmem, hp⟩
    refine ⟨by omega, hmem, fun r hr => ?_, ?_⟩
    · have hpres : selectSeedBody.Preserves r := by revert r hr; decide +kernel
      wram_simp [Data.havoc_regs_of_preserves hpres]
    rw [List.drop_eq_nil_of_le (by simp)] at hp
    rcases hp with ⟨-, he⟩ | ⟨u, hu, hbest, hp, he⟩
    · obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show S.card < (Finset.univ : Finset (Fin n)).card by simpa)
      have h := submodularGreedyStep_eq_or (rrCoverage samples) (List.finRange n) S
      rcases h with ⟨hall, -⟩ | ⟨u', -, hu', hstep⟩
      · exact (hu (hall u (by simp))).elim
      · have hs : S = insert u' S := he.trans hstep
        exact (hu' (hs.symm ▸ Finset.mem_insert_self u' S)).elim
    · exact ⟨u, hu, hbest, hp, by simpa [submodularGreedyStep, hu, scanCandidates] using he.symm⟩

/-- The scan uses only the candidate and address registers. -/
theorem selectSeedCode_preserves (r : Fin 28) (h : r.val < 23) : selectSeedCode.Preserves r := by
  revert r h
  decide +kernel

-- No sample remains. Skip selected vertex 0, and keep 1 over 2 on a tie.
private example :
    let x : Data 28 := ⟨fun r => if r = nVerts then 3 else if r = cOne then 1 else 0,
      fun i => if i = 0 then 0 else 1⟩
    ∃ y, ExecWithin 2 selectSeedCode x y 31 ∧ y.regs uReg = 1 := by
  intro x
  let samples : Fin 0 → Finset (Fin 3) := fun _ => ∅
  obtain ⟨y, hy, -, -, v, hv, hreg, -, hstep⟩ :=
    selectSeedCode_spec samples {0} (by decide) 0 (w := 2) (x := x)
      (by decide) rfl rfl rfl rfl (by decide)
  refine ⟨y, hy, ?_⟩
  have he : submodularGreedyStep (rrCoverage samples) (List.finRange 3) {0} = {1, 0} := by
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp +decide [submodularGreedyStep, scanCandidates, rrCoverage_eq_card_filter, samples]
  have hm : v ∈ ({1, 0} : Finset (Fin 3)) := he ▸ (hstep.symm ▸ Finset.mem_insert_self v _)
  rw [hreg, (Finset.mem_insert.mp hm).resolve_right hv]
  rfl

end Cslib.Algorithms.WordRAM
