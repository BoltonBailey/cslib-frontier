/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Table
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Completeness
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Soundness

/-!
# Equisatisfiability of the constant-width Bitonic-trace 3-CNF encoding

Constructs `LinTable.ofNTM` for any finite `MultiTapeNTM k Bool State` deciding a language
`A ∈ NTIME encBits id`, and proves exact 3-CNF equisatisfiability:
`x ∈ A ↔ tbl.formula x ∈ ThreeSAT` (`exists_linTable_of_mem_NTIME_id`), with
`tbl.formula x ∈ ThreeSAT ↔ tbl.formula x ∈ SAT` (`LinTable.formula_mem_ThreeSAT_iff_mem_SAT`).

The internal proof is decomposed under `BitonicFormulaEquiv/`:
`Table` (`LinTable.ofNTM` and projection lemmas), `Gadgets` (encodings, bit-vector arithmetic,
`EquivCtx` table-lookup lemmas, and bidirectional 3-CNF gadget specs), `SortNet`
(Bitonic sorting network and sorted-adjacency equivalence), `Completeness`, and `Soundness`.

## Main definitions

* `Cslib.Complexity.TimeSpace.LinTable.ofNTM`: finite transition table of a `MultiTapeNTM`.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.formula_mem_ThreeSAT_iff_mem_SAT`: every `tbl.formula x` has
  exact 3-literal clauses, so `ThreeSAT` and `SAT` coincide on `tbl.formula x`.
* `Cslib.Complexity.TimeSpace.LinTable.acceptsAtTime_iff_formula_satisfiable`: exact equivalence
  between `2 ^ m - 1`-step acceptance of `ntm` on `x` and satisfiability of `(ofNTM ...).formula x`.
* `Cslib.Complexity.TimeSpace.exists_linTable_of_mem_NTIME_id`: every `A ∈ NTIME encBits id` has a
  fixed `tbl : LinTable` with `∀ x, x ∈ A ↔ tbl.formula x ∈ ThreeSAT`.
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity
open Cslib.Complexity.TimeSpace.BitonicEquiv

private theorem finite_validTrans {k : ℕ} {State : Type*} [Finite State]
    (ntm : MultiTapeNTM k Bool State) : Finite (ValidTrans ntm) :=
  Finite.of_injective
    (fun t : ValidTrans ntm => (t.curState, t.inSym, t.workSyms, t.action))
    (by
      rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
      cases h
      rfl)

namespace LinTable

/-- Exact equisatisfiability between `2 ^ m - 1`-step acceptance of `ntm` on `x` and
satisfiability of `(LinTable.ofNTM ...).formula x`. -/
theorem acceptsAtTime_iff_formula_satisfiable {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) (x : List Bool) :
    (∃ p : ntm.ComputationPath x,
      p.time = 2 ^ ((ofNTM ntm c₁ c₂ N e).m x.length) - 1 ∧
      p.last.Halted ∧ p.last.output = [true]) ↔
    ((ofNTM ntm c₁ c₂ N e).formula x).Satisfiable := by
  let ctx : EquivCtx k State := ⟨ntm, c₁, c₂, N, e, x⟩
  rw [acceptsAtTime_iff_exists_bitonicTraceWitness ctx.ntm ctx.x (ctx.tbl.one_le_m ctx.x.length)]
  constructor
  · rintro ⟨w, hv⟩
    obtain ⟨inLayer, hin⟩ :=
      (inRead_iff_exists_inputSortValid x (ctx.tbl.n_add_two_le_two_pow_m x.length) w.inPos
        (fun t => (w.trans t).inSym)).1 hv.in_read
    exact satisfiable_of_witness ctx w inLayer hv hin
  · exact witness_of_satisfiable ctx

/-- Every clause of `tbl.formula x` has exact length `3`, so membership in `ThreeSAT` and `SAT`
coincide on `tbl.formula x`. -/
theorem formula_mem_ThreeSAT_iff_mem_SAT (tbl : LinTable) (x : List Bool) :
    tbl.formula x ∈ ThreeSAT ↔ tbl.formula x ∈ SAT :=
  ⟨fun h => h.2, fun h => ⟨fun _ hc => (tbl.length_eq_three_of_mem_formula x hc).le, h⟩⟩

end LinTable

/-- Every language `A ∈ NTIME encBits id` has a fixed finite transition table `tbl : LinTable`
such that `x ∈ A ↔ tbl.formula x ∈ ThreeSAT` for every binary input `x`. -/
theorem exists_linTable_of_mem_NTIME_id {A : Set (List Bool)} (hA : A ∈ NTIME encBits id) :
    ∃ tbl : LinTable, ∀ x : List Bool, x ∈ A ↔ tbl.formula x ∈ ThreeSAT := by
  classical
  rcases hA with ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩
  have : Finite State := hfin
  have : Finite (ValidTrans ntm) := finite_validTrans ntm
  let e : ValidTrans ntm ≃ Fin (Nat.card (ValidTrans ntm)) := Finite.equivFin (ValidTrans ntm)
  refine ⟨LinTable.ofNTM ntm c₁ c₂ (Nat.card (ValidTrans ntm)) e, fun x => ?_⟩
  obtain ⟨hrun, hiff⟩ := hdec x
  simp only [encBits_apply] at hrun hiff
  have hrun_m : ntm.RunsInTime x (2 ^ ((LinTable.ofNTM ntm c₁ c₂ _ e).m x.length) - 1) :=
    hrun.mono ((LinTable.ofNTM ntm c₁ c₂ _ e).time_le_two_pow_m_sub_one x.length)
  rw [hiff, (LinTable.ofNTM ntm c₁ c₂ _ e).formula_mem_ThreeSAT_iff_mem_SAT x, mem_SAT,
    ← LinTable.acceptsAtTime_iff_formula_satisfiable ntm c₁ c₂ _ e x,
    MultiTapeNTM.accepts_iff_exists_time_eq hrun_m]
  constructor
  · rintro ⟨p, ht, hout⟩
    exact ⟨p, ht, hrun_m p ht.ge, hout⟩
  · rintro ⟨p, ht, -, hout⟩
    exact ⟨p, ht, hout⟩

end Cslib.Complexity.TimeSpace
