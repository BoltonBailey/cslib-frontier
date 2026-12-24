/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Symmetric
import CslibFrontier.Computability.Complexity.Classes.LogSpace.EquivalenceClosure.Reduction
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Symmetric.ConfigGraph
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Simulation
import CslibFrontier.Tactic.LogSpace

/-!
# Symmetric logarithmic space: Lewis–Papadimitriou reduction and deterministic simulation

Connects native symmetric multi-tape Turing machines (`Turing.MultiTapeSTM`) in logarithmic space
with undirected `s`–`t` connectivity (`Cslib.Complexity.USTCON`) and deterministic logarithmic
space (`Cslib.Complexity.L`):

* `Cslib.Complexity.MultiTapeSTM.logSpaceReducible_USTCON`: native-model analogue of
  [LewisPapadimitriou1982, Theorem 6], reducing any problem recognized by a finite-state binary
  `MultiTapeSTM` within space `c * (Nat.log2 n + 1)` in deterministic logarithmic space to the
  adjacency-matrix problem `USTCON` via its fixed-window base-4 configuration graph and the shared
  reduction `Cslib.Complexity.eqvGen_logSpaceReducible_USTCON` (whereas Lewis–Papadimitriou use
  one-sided finitely supported tapes and edge-list `UGAP` with fixed terminals `1` and `p`).
* `Cslib.Complexity.exists_multiTapeSTM_of_mem_L`: every problem in `L` is recognized by a
  finite-state binary `MultiTapeSTM` within logarithmic space, obtained by symmetrizing the
  reversible Lange–McKenzie–Tapp simulation (`lmtTM`).

## Main results

* `Cslib.Complexity.MultiTapeSTM.logSpaceReducible_USTCON`: native logspace reduction from any
  symmetric logspace Turing machine to `USTCON`.
* `Cslib.Complexity.exists_multiTapeSTM_of_mem_L`: every problem in `L` is recognized by a
  symmetric logspace multi-tape Turing machine.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*, Theoretical Computer
  Science 19(2):161–187, 1982][LewisPapadimitriou1982]
* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity

open Relation Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInLogSpace

/-- **Native logspace reduction to `USTCON`** (credited to [LewisPapadimitriou1982, Theorem 6]):
every problem recognized by a finite-state binary native `MultiTapeSTM` (bi-infinite work tapes,
distinct input endmarkers with head starting at `1`, summed visited cells) within space
`c * (Nat.log2 n + 1)` is logspace many-one reducible to adjacency-matrix `USTCON` with explicit
terminals (in contrast to Lewis–Papadimitriou's one-sided finitely supported tapes and edge-list
`UGAP`). -/
theorem MultiTapeSTM.logSpaceReducible_USTCON {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k c : ℕ} {State : Type} [Finite State] (stm : MultiTapeSTM k Bool State)
    (hrec : stm.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)) :
    LogSpaceReducible enc encUSTCON A USTCON := by
  classical
  let _ : Fintype State := Fintype.ofFinite State
  let eQ : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let trList : List (SymTransition k Bool State) := (Finset.univ.filter stm.Tr).toList
  have htrMem : ∀ t, t ∈ trList ↔ stm.Tr t := fun t => by simp [trList]
  let accList : List ℕ :=
    ((Finset.univ.filter fun q : State => stm.accept q = true).image fun q => (eQ q).val).toList
  have haccMem : ∀ q : State, (eQ q).val ∈ accList ↔ stm.accept q = true := fun q => by
    simp [accList, Fin.val_inj]
  have hV := SymCfgGraph.computableInLogSpace_vBound (enc := enc) k (Fintype.card State) c
  have hN : ComputableInLogSpace (fun a : α =>
      SymCfgGraph.vBound k (Fintype.card State) c (enc a).length + 1) enc encUnary := by logspace
  have hstart := SymCfgGraph.computableInLogSpace_startCfg (enc := enc) eQ c
    stm.toPeekingMultiTapeNTM
  have hE : {z : α × ℕ × ℕ |
      SymCfgGraph.cfgEdgeBool eQ c trList accList (enc z.1) z.2.1 z.2.2 = true} ∈
      L (encProd enc (encProd encUnary encUnary)) :=
    ⟨_, SymCfgGraph.computableInLogSpace_cfgEdgeBool eQ c trList accList, fun _ => Iff.rfl⟩
  obtain ⟨red, hredLog, hredSpec⟩ := eqvGen_logSpaceReducible_USTCON hN hstart hV hE
  refine ⟨red, hredLog, fun a =>
    (hrec a).2.trans ((?_ : stm.Accepts (enc a) ↔ _).trans (hredSpec a))⟩
  have hstart_head : ∀ i : Fin k, -(SymCfgGraph.sBound c (enc a).length : ℤ) ≤
      (stm.initCfg (enc a)).workTapePos i ∧ (stm.initCfg (enc a)).workTapePos i ≤
      SymCfgGraph.sBound c (enc a).length := fun _ => ⟨by simp, by simp⟩
  exact ⟨fun h => ⟨(SymCfgGraph.encodeCfg_lt eQ c _ hstart_head).trans (Nat.lt_succ_self _),
      Nat.lt_succ_self _,
      SymCfgGraph.cfgGraph_eqvGen_of_accepts eQ c stm.toPeekingMultiTapeNTM htrMem haccMem
        (hrec a).1 h⟩,
    fun h => SymCfgGraph.cfgGraph_accepts_of_eqvGen eQ c stm htrMem haccMem h.2.2⟩

/-! ### Deterministic logarithmic space inside symmetric logarithmic space -/

section DeterministicToSymmetric

open LangeMcKenzieTapp

private theorem symmetrizeLmt_runsInSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (accept : LmtState (k + 1) State M → Bool) {input : List Bool} {T B : ℕ}
    (hcomp : ∀ c : SymCfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input,
      Relation.ReflTransGen (symmetrizeTM (lmtTM M emptyAns) accept).Step
          ((symmetrizeTM (lmtTM M emptyAns) accept).initCfg input) c ↔
        ∃ j ≤ T, c.toCfg = (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)
    (hT_range : ∀ j ≤ T,
      InRange B ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)) :
    (symmetrizeTM (lmtTM M emptyAns) accept).RunsInSpace input
      (((k + 1) + (k + 1)) * (2 * B + 1)) := by
  intro p
  exact MultiTapeNTM.RunPath.InWindow.space_le (p := p.toRunPath.toHeadRunPath) (s := B)
    fun _ hc i => by
      obtain ⟨_, ⟨idx, rfl⟩, rfl⟩ := RelSeries.exists_of_mem_map hc
      obtain ⟨j, hj, hcfg⟩ := (hcomp (p.toRunPath idx)).mp (p.reachable_at idx)
      exact Finset.mem_Icc.mpr ((congrFun (congrArg Cfg.workTapePos hcfg) i) ▸ hT_range j hj i)

/-- Every language in deterministic logarithmic space `L` is recognized by a finite-state binary
symmetric multi-tape Turing machine within logarithmic space, obtained by symmetrizing the
reversible Lange–McKenzie–Tapp simulation (`lmtTM`). -/
theorem exists_multiTapeSTM_of_mem_L {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ L enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (stm : MultiTapeSTM k Bool State) (c : ℕ),
      stm.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1) := by
  classical
  obtain ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩ := mem_L_iff_mem_DSPACE.mp hA
  have _ : Fintype State := Fintype.ofFinite State
  let tm' := padOneTape tm
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let Ltm := lmtTM tm' emptyAns
  let stm := symmetrizeTM Ltm (fun q => decide (q = .haltFinal true))
  refine ⟨(k + 1) + (k + 1), LmtState (k + 1) State tm', inferInstance, stm,
    4 * (k + 1) * (c₁ + c₂ + 4), fun a => ?_⟩
  have ha := padOneTape_spec tm (htm a)
  have hempty : enc a = [] → emptyAns = indicator A a := fun hnil => by
    have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
    simp only [emptyAns, hex, ↓reduceDIte]
    rw [enc.injective ((Classical.choose_spec hex).trans hnil.symm)]
  obtain ⟨T, hT_st, hT_range, hT_nb, hT_live, hT_notHaltF⟩ :=
    lmtTM_spec_reaches_haltFinal tm' emptyAns ha hempty
  have hT_halt : (Ltm.runFrom (Ltm.initCfg (enc a)) (T + 1)).Halted := by
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hT_st, lmtTM_tr]
    rfl
  have hcomp := symmetrizeTM_reachable_iff (tm := Ltm) (input := enc a)
    (fun q => decide (q = .haltFinal true)) (lmtTM_isReversible tm' emptyAns)
    (lmtTM_output_none_of_isSome tm' emptyAns) hT_live hT_nb hT_halt
  constructor
  · intro p
    refine (symmetrizeLmt_runsInSpace tm' emptyAns _ hcomp hT_range p).trans ?_
    dsimp only
    have h1 : 2 * (c₁ * Nat.log2 (enc a).length + c₂ + 1 + 2) + 1 ≤
        2 * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1) := by
      nlinarith [Nat.zero_le (Nat.log2 (enc a).length)]
    calc ((k + 1) + (k + 1)) * (2 * (c₁ * Nat.log2 (enc a).length + c₂ + 1 + 2) + 1)
        ≤ (2 * (k + 1)) * (2 * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1)) :=
          Nat.mul_le_mul (by omega) h1
      _ = 4 * (k + 1) * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1) := by ring
  · constructor
    · intro haA
      rw [show indicator A a = true by simp [indicator, haA]] at hT_st
      set rT := Ltm.runFrom (Ltm.initCfg (enc a)) T
      let cT : SymCfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State tm') (enc a) :=
        ⟨.haltFinal true, rT.inputPos, rT.workTapes, rT.workTapePos⟩
      have hcT : cT.toCfg = rT :=
        Cfg.ext hT_st.symm rfl rfl rfl
          (MultiTapeTM.runFrom_output_nil (lmtTM_output_none_of_isSome tm' emptyAns) hT_live T
            le_rfl).symm
      exact ⟨cT, (hcomp cT).mpr ⟨T, le_rfl, hcT⟩, by simp [stm, cT]⟩
    · rintro ⟨cAcc, hreach, hacc⟩
      obtain ⟨j, hj, hcfg⟩ := (hcomp cAcc).mp hreach
      have hst_acc : cAcc.state = .haltFinal true := by simpa [stm] using hacc
      have hrun_st : (Ltm.runFrom (Ltm.initCfg (enc a)) j).state = some (.haltFinal true) :=
        hcfg ▸ congrArg some hst_acc
      have hjT : j = T := by
        by_contra hne
        exact hT_notHaltF j (by omega) true hrun_st
      subst hjT
      have htrue : indicator A a = true := by
        have h := Option.some.inj (hT_st.symm.trans hrun_st)
        injection h
      simpa [indicator] using htrue

end DeterministicToSymmetric

end Cslib.Complexity
