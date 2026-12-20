/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Compact-graph branch successors and polynomial clocks for counting machines

Provides logspace-computable compact configuration-graph branch successors (`branchSuccID` and
bounded lookup `branchSuccIDBound`) for native `Turing.MultiTapeCTM`s, together with pointwise
transition-list width bounds and uniform polynomial-clock stabilization (`acceptCount_polyClock_eq`)
used by the `(GapL > 0) ⊆ PL` construction.

## Main definitions

* `Cslib.Complexity.rejectAction`: one-step halting rejection action for out-of-bounds branches.
* `Cslib.Complexity.branchSuccID`: compact configuration-graph successor ID for branch `idx`.
* `Cslib.Complexity.branchSuccIDBound`: bounded-width lookup over `idx < m` for `branchSuccID`.

## Main results

* `Cslib.Complexity.branchSuccIDBound_budget`: `branchSuccIDBound` is computable in linear space.
* `Cslib.Complexity.branchSuccID_vertexID_of_getElem`: valid transition occurrences map `vertexID`
  to the successor view's `vertexID`.
* `Cslib.Complexity.branchTM_reject_fits`: out-of-bounds branch indices land in a fitting
  rejecting halted view.
* `Cslib.Complexity.acceptCount_polyClock_eq`: any `CountsInLogSpace` machine stabilizes its
  `acceptCount` at every polynomial clock `d ≥ d₀`.

## Implementation notes

* Fixing a branch index `idx` turns a `MultiTapeCTM` into a deterministic `MultiTapeTM`
  (`branchTM M idx`, halting rejecting via `rejectAction` when `idx` exceeds the transition list).
  Uniqueness of deterministic compact-graph edges (`edgeWithSymbol_target_unique`) then lets
  `Cslib.findCode` recover the unique successor vertex ID in logarithmic space.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
    _root_.Turing.MultiTapeNTM.ConfigurationGraph

section BranchSucc

variable {k : ℕ} {State : Type}

/-- One-step halting rejection action used when a branch index exceeds a transition list. -/
@[expose] def rejectAction (k : ℕ) (State : Type) : Turing.Action k Bool State :=
  { inputTape := 0, workTapes := fun _ => (none, 0), output := some false, state := none }

/-- Deterministic action selecting occurrence `idx` of a `MultiTapeCTM` (or halting rejecting if
`idx` is out of bounds). -/
private def branchAction (M : MultiTapeCTM k Bool State) (idx : ℕ)
    (q : State) (sym : Option Bool) (work : Fin k → Option Bool) : Turing.Action k Bool State :=
  match (M.tr q sym work Empty.elim)[idx]? with
  | some a0 => MultiTapeMachine.Action.emptyOracleEquiv a0
  | none => rejectAction k State

private def branchTM (M : MultiTapeCTM k Bool State) (idx : ℕ) :
    MultiTapeTM k Bool State :=
  MultiTapeTM.ofTr M.initial (branchAction M idx)

/-- Compact configuration-graph successor ID for occurrence index `idx` of `M` (defaulting to `0`
if no edge matches). -/
noncomputable def branchSuccID [Fintype State]
    (M : MultiTapeCTM k Bool State) (B n u : ℕ) (symbol : Option Bool) (idx : ℕ) : ℕ :=
  (Cslib.findCode
    (fun v => edgeWithSymbol (branchTM M idx).toMultiTapeNTM B n u v symbol)
    0 (vertexBound (k := k) B)).getD 0

/-- Bounded-width lookup table for `branchSuccID M B n u symbol idx` over `idx < m`. -/
noncomputable def branchSuccIDBound [Fintype State]
    (M : MultiTapeCTM k Bool State) : ℕ → ℕ → ℕ → ℕ → Option Bool → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | m + 1, B, n, u, sym, idx =>
    if idx = m then branchSuccID M B n u sym m
    else branchSuccIDBound M m B n u sym idx

private theorem branchSuccID_lt [Fintype State] (M : MultiTapeCTM k Bool State)
    {B : ℕ} (hB : 0 < B) (n u : ℕ) (symbol : Option Bool) (idx : ℕ) :
    branchSuccID M B n u symbol idx < vertexBound (k := k) B := by
  rw [branchSuccID, Cslib.findCode_eq]
  cases hf : (List.range' 0 (vertexBound (k := k) B)).find? _ with
  | none => exact pow_pos hB _
  | some v => simpa using (List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)).2

/-- Every bounded branch successor ID lies strictly below `vertexBound B` whenever `0 < B`. -/
theorem branchSuccIDBound_lt [Fintype State] (M : MultiTapeCTM k Bool State) (m : ℕ)
    {B : ℕ} (hB : 0 < B) (n u : ℕ) (symbol : Option Bool) (idx : ℕ) :
    branchSuccIDBound M m B n u symbol idx < vertexBound (k := k) B := by
  induction m with
  | zero => exact pow_pos hB _
  | succ m ih =>
    dsimp only [branchSuccIDBound]
    split_ifs
    · exact branchSuccID_lt M hB n u symbol m
    · exact ih

/-- For `idx < m`, `branchSuccIDBound` agrees with `branchSuccID`. -/
theorem branchSuccIDBound_eq [Fintype State] (M : MultiTapeCTM k Bool State)
    {m idx : ℕ} (h : idx < m) (B n u : ℕ) (symbol : Option Bool) :
    branchSuccIDBound M m B n u symbol idx = branchSuccID M B n u symbol idx := by
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp only [branchSuccIDBound]
    split_ifs with heq
    · exact congrArg (branchSuccID M B n u symbol) heq.symm
    · exact ih (by omega)

private theorem branchSuccID_of_branchAction [Fintype State] (M : MultiTapeCTM k Bool State)
    {B : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {q : State} {idx : ℕ}
    {act : Turing.Action k Bool State}
    (hvin : v.input = w) (hvst : v.state = some q)
    (hact : branchAction M idx q v.inputSymbol v.workTapeSymbols = act)
    (hfit : Fits B (registers v))
    (hfit' : Fits B (registers ((v.step act).summarizeOutput))) :
    branchSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? idx =
      vertexID B ((v.step act).summarizeOutput) := by
  subst hvin
  have hstep : (branchTM M idx).toMultiTapeNTM.ViewStep v ((v.step act).summarizeOutput) := by
    simp only [MultiTapeNTM.ViewStep, hvst]
    refine ⟨act, ?_, rfl⟩
    rw [MultiTapeTM.tr_iff]
    simpa [branchTM, MultiTapeTM.tr_ofTr] using hact
  have hedge := edge_complete hfit hfit' hstep
  have hmem : vertexID B ((v.step act).summarizeOutput) ∈
      List.range' 0 (vertexBound (k := k) B) :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using vertexID_lt hfit'⟩
  rw [branchSuccID, Cslib.findCode_eq]
  cases hx : (List.range' 0 (vertexBound (k := k) B)).find? fun z =>
      edgeWithSymbol (branchTM M idx).toMultiTapeNTM B v.input.length (vertexID B v) z
        v.input[queryIndex (k := k) B (vertexID B v)]? with
  | none => exact absurd hedge (List.find?_eq_none.mp hx _ hmem)
  | some x =>
    have hpx := List.find?_some hx
    exact edgeWithSymbol_target_unique (branchTM M idx) hpx hedge

/-- Selecting an in-bounds transition occurrence `idx` maps `vertexID B v` to the compact vertex ID
of the resulting view `(v.step act).summarizeOutput`. -/
theorem branchSuccID_vertexID_of_getElem [Fintype State] (M : MultiTapeCTM k Bool State)
    {B : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {q : State} {idx : ℕ}
    (hvin : v.input = w) (hvst : v.state = some q)
    (hlt : idx < (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim).length)
    (hfit : Fits B (registers v))
    (hfit' : Fits B (registers
      ((v.step (MultiTapeMachine.Action.emptyOracleEquiv
        ((M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]'hlt))).summarizeOutput))) :
    branchSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? idx =
      vertexID B
        ((v.step (MultiTapeMachine.Action.emptyOracleEquiv
          ((M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]'hlt))).summarizeOutput) :=
  branchSuccID_of_branchAction M hvin hvst (by simp [branchAction, List.getElem?_eq_getElem hlt])
    hfit hfit'

private structure BranchQuery where
  radix : ℕ
  len : ℕ
  id : ℕ
  symbol : Option Bool

private enc_structure encBranchQuery : BranchQuery where
  radix : encNat, len : encNat, id : encNat, symbol : (encSilentOption encBool)

private theorem branchEdge_inSpace [Fintype State] (M : MultiTapeCTM k Bool State) (idx : ℕ) :
    ComputableInSpaceWithOutput
      (fun p : BranchQuery × ℕ =>
        edgeWithSymbol (branchTM M idx).toMultiTapeNTM p.1.radix p.1.len p.1.id p.2 p.1.symbol)
      (encProd encBranchQuery encNat) encBool
      fun p => (encProd encBranchQuery encNat p).length :=
  let hq := fst encBranchQuery encNat
  edgeWithSymbol_budget (branchTM M idx).toMultiTapeNTM
    (encBranchQuery_radix_budget hq) (encBranchQuery_len_budget hq)
    (encBranchQuery_id_budget hq) (snd encBranchQuery encNat) (encBranchQuery_symbol_budget hq)

private theorem branchSuccID_fixed_budget [Fintype State] (M : MultiTapeCTM k Bool State)
    (idx : ℕ) {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B n u : β → ℕ} {symbol : β → Option Bool}
    (hB : ComputableInSpaceWithOutput B encB encNat SB)
      (hn : ComputableInSpaceWithOutput n encB encNat SB)
    (hu : ComputableInSpaceWithOutput u encB encNat SB)
    (hs : ComputableInSpaceWithOutput symbol encB (encSilentOption encBool) SB) :
    ComputableInSpaceWithOutput (fun a => branchSuccID M (B a) (n a) (u a) (symbol a) idx)
      encB encNat SB := by
  have hfind := ComputableInSpaceWithOutput.findCode (branchEdge_inSpace M idx)
  have := encBranchQuery_mk_budget hB hn hu hs
  have := vertexBound_budget (k := k) hB
  have hsearch : ComputableInSpaceWithOutput
      (fun a => Cslib.findCode
        (fun v => edgeWithSymbol (branchTM M idx).toMultiTapeNTM (B a) (n a) (u a) v (symbol a))
        0 (vertexBound (k := k) (B a)))
      encB (encSilentOption encNat) SB :=
    (budget_comp_linear hfind (by space : ComputableInSpaceWithOutput
      (fun a => (BranchQuery.mk (B a) (n a) (u a) (symbol a), 0, vertexBound (k := k) (B a)))
      encB (encProd encBranchQuery (encProd encNat encNat)) SB)).of_enc_eq fun _ => rfl
  space [branchSuccID]

/-- Bounded branch-successor lookup is computable in the ambient workspace budget `SB`. -/
theorem branchSuccIDBound_budget [Fintype State] (M : MultiTapeCTM k Bool State)
    (m : ℕ) {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B n u idx : β → ℕ} {symbol : β → Option Bool}
    (hB : ComputableInSpaceWithOutput B encB encNat SB)
      (hn : ComputableInSpaceWithOutput n encB encNat SB)
    (hu : ComputableInSpaceWithOutput u encB encNat SB)
    (hs : ComputableInSpaceWithOutput symbol encB (encSilentOption encBool) SB)
    (hidx : ComputableInSpaceWithOutput idx encB encNat SB) :
    ComputableInSpaceWithOutput
      (fun a => branchSuccIDBound M m (B a) (n a) (u a) (symbol a) (idx a))
      encB encNat SB := by
  induction m with
  | zero => exact budget_const 0
  | succ m ih =>
    have := branchSuccID_fixed_budget M m hB hn hu hs
    space [branchSuccIDBound]

/-- Out-of-bounds branch transitions of `branchTM` land in a fitting rejecting halted view. -/
theorem branchTM_reject_fits [Fintype State] (M : MultiTapeCTM k Bool State)
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hfit : Fits (radix (radixExponent State c) w.length) (registers v)) (hvin : v.input = w)
    {q : State} (hvst : v.state = some q) {idx : ℕ}
    (hnone : (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]? = none) :
    Fits (radix (radixExponent State c) w.length)
        (registers ((v.step (rejectAction k State)).summarizeOutput)) ∧
      ((v.step (rejectAction k State)).summarizeOutput).output ≠ [true] ∧
      branchSuccID M (radix (radixExponent State c) w.length) w.length
        (vertexID (radix (radixExponent State c) w.length) v)
        w[queryIndex (k := k) (radix (radixExponent State c) w.length)
          (vertexID (radix (radixExponent State c) w.length) v)]? idx =
        vertexID (radix (radixExponent State c) w.length)
          ((v.step (rejectAction k State)).summarizeOutput) := by
  set B := radix (radixExponent State c) w.length
  let v' := (v.step (rejectAction k State)).summarizeOutput
  have hfit' : Fits B (registers v') := by
    rw [registers_step]
    intro reg
    cases reg with
    | control =>
      exact (Fintype.equivFin (Option State) none).isLt.trans
        (Nat.lt_of_succ_lt (card_succ_lt_radix c w.length))
    | output =>
      have hD2 : 2 ≤ radixExponent State c := by
        simp only [radixExponent]
        omega
      have h3B : 3 < B := calc
        3 < 2 ^ 2 := by decide
        _ ≤ (w.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ B := Nat.pow_le_pow_right (by omega) hD2
      have ho : outputStep (registers v .output) (some false) < 3 := by
        simp only [outputStep]
        split_ifs <;> omega
      exact ho.trans h3B
    | inputPos => exact hfit .inputPos
    | head i => exact hfit (.head i)
    | left i => exact hfit (.left i)
    | right i => exact hfit (.right i)
  have hv'out : v'.output ≠ [true] := fun heq => by
    have ho := congrArg (· .output) (registers_step v (rejectAction k State))
    change outputCode v'.output = outputStep (outputCode v.output) (some false) at ho
    simp [heq, outputCode, outputStep] at ho
  exact ⟨hfit', hv'out,
    branchSuccID_of_branchAction M hvin hvst (by simp [branchAction, hnone]) hfit hfit'⟩

/-- Pointwise transition-list width bound from `MultiTapeCTM.exists_branchWidth`. -/
theorem tr_length_le_of_branchWidth (M : MultiTapeCTM k Bool State) {b₀ b : ℕ}
    (hb : b₀ ≤ b) (hbw : ∀ w (cfg : Cfg k Bool State w), (M.actions cfg).length ≤ 2 ^ b₀)
    (q : State) (sym : Option Bool) (work : Fin k → Option Bool) :
    (M.tr q sym work Empty.elim).length ≤ 2 ^ b := by
  have hcfg_le (w : List Bool) (pos : Fin (w.length + 2))
      (hsym : (Cfg.mk (some q) pos (fun i z => if z = 0 then work i else none) (fun _ => 0) [] :
        Cfg k Bool State w).inputSymbol = sym) :
      (M.tr q sym work Empty.elim).length ≤ 2 ^ b := by
    let cfg : Cfg k Bool State w :=
      ⟨some q, pos, fun i z => if z = 0 then work i else none, fun _ => 0, []⟩
    have hact := hbw w cfg
    have hw : cfg.workTapeSymbols = work := funext fun i => by simp [Cfg.workTapeSymbols, cfg]
    simp only [MultiTapeCTM.actions, cfg, List.length_map, hsym, hw] at hact
    exact hact.trans (Nat.pow_le_pow_right two_pos hb)
  cases sym with
  | none => exact hcfg_le [] 0 rfl
  | some x => exact hcfg_le [x] ⟨1, by simp⟩ rfl

/-- A logspace counting machine's `acceptCount` is stabilized by any polynomial clock `d ≥ d₀`. -/
theorem acceptCount_polyClock_eq [Finite State] {α : Type}
    (M : MultiTapeCTM k Bool State) {enc : α ↪ List Bool} {f : α → ℕ} {c : ℕ}
    (hM : M.CountsInSpace enc f fun a => c * (Nat.log2 (enc a).length + 1)) :
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → ∀ a,
      M.acceptCount (polyClock d (enc a).length) (Cfg.init M.initial (enc a)) = f a := by
  have hhalts_of_runs : ∀ {w : List Bool} {T : ℕ} {c : Cfg k Bool State w} {t : ℕ},
      M.HaltsWithin t c →
      (∀ p : M.toNTM.RunPath w, p.head = c → T ≤ p.length → p.last.Halted) →
      M.HaltsWithin T c := by
    intro w T
    induction T with
    | zero => exact fun _ hrun => .halt (hrun (RelSeries.singleton _ _) rfl le_rfl)
    | succ T ih =>
      intro c t hh hrun
      cases hh with
      | halt hs => exact .halt hs
      | step hne hnext =>
        cases hcs : c.state with
        | none => exact .halt hcs
        | some q =>
          refine .step hne fun idx => ih (hnext idx) fun p hp hlen => ?_
          have hstep : M.toNTM.Step c (((M.actions c)[idx]).apply c) := by
            simp only [MultiTapeNTM.Step, hcs]
            have hmem : (M.actions c)[idx] ∈ M.actions c := List.getElem_mem idx.isLt
            simp only [MultiTapeCTM.actions, hcs, List.mem_map] at hmem
            obtain ⟨a0, ha0, hact⟩ := hmem
            have hact' : (M.actions c)[idx] = MultiTapeMachine.Action.emptyOracleEquiv a0 := by
              simpa only [MultiTapeCTM.actions, hcs] using hact.symm
            refine ⟨(M.actions c)[idx], ?_, rfl⟩
            change MultiTapeMachine.Action.emptyOracleEquiv.symm (M.actions c)[idx] ∈ _
            rw [hact', Equiv.symm_apply_apply]
            exact ha0
          simpa using hrun (p.cons c (hp ▸ hstep)) rfl
            (by simpa only [RelSeries.cons_length] using Nat.succ_le_succ hlen)
  obtain ⟨d₀, hd₀⟩ := M.toNTM.exists_runsInTime_polynomial_of_runsInSpace_log c
  refine ⟨d₀, fun d hd a => ?_⟩
  obtain ⟨hs, t, hh, hc⟩ := hM a
  have hpoly : M.toNTM.RunsInTime (enc a) (polyClock d (enc a).length) :=
    (hd₀ hs fun p hp => hh.paths_halted p.toRunPath p.head_eq hp).mono
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hd))
  have hhT := hhalts_of_runs hh fun p hp hlen => hpoly ⟨p, hp⟩ hlen
  rcases le_total t (polyClock d (enc a).length) with hle | hle
  · exact (hh.branchCount_eq hle _).trans hc.symm
  · exact (hhT.branchCount_eq hle _).symm.trans hc.symm

end BranchSucc

end Cslib.Complexity
