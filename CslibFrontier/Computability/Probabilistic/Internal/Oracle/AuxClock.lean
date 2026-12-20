/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT.AuxClock.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-! # Internal primary-input clock and auxiliary-prefix machines

The public auxiliary-clock contracts are defined in `PPT.AuxClock.Basic`; this module keeps
primary-input-only budget construction, prefix truncation and exact joint-state proofs together.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle

open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

variable {Operation α β : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {output : β ↪ List Bool}

/-- Every `IsOraclePPTWithAux` program is a standard `IsOraclePPTOn` program on
`encProd input encBits`: the machine recovers `(input a).length` by unframing the self-delimiting
first component `delimit (input a)` without reading `z`. -/
theorem IsOraclePPTWithAux.isOraclePPTOn {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z) := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, h⟩ := h
  let clock (word : List Bool) : ℕ := c * ((undelimit word).length + 1) ^ d
  have hclock : ComputableInPolyTime clock encBits encUnary := by
    dsimp only [clock]
    fun_prop
  have htidy : IsTidyOraclePPTOn (encProd input encBits) encBits
      (fun (a, z) => output <$> program a z) := by
    refine ((IsTidyOraclePPTOn.runOracle_of_clock machine hclock).preprocess
      (ComputableInPolyTime.of_eq (encOut := encBits)
        (f := encProd input encBits) fun _ => rfl)).congr fun (a, z) State oracle s => ?_
    have hundelimit : clock (encProd input encBits (a, z)) = c * ((input a).length + 1) ^ d := by
      simp only [clock, encProd_apply, coe_encBits, id_eq, undelimit_delimit_append]
    rw [hundelimit, ← h a z State oracle s]
  exact IsOraclePPTOn.iff_encoded.mpr htidy.isOraclePPTOn

/-- Closed `IsPPTWithAux` programs lift to `IsOraclePPTWithAux` with no external operations. -/
theorem IsPPTWithAux.isOraclePPTWithAux {program : α → List Bool → ProbComp β}
    [Finite Operation] (h : IsPPTWithAux input output program) :
    IsOraclePPTWithAux (Operation := Operation) input output
      (fun a z => ProbOracleComp.sample (program a z)) := by
  obtain ⟨k, State, hfinite, machine, c, d, h⟩ := h
  refine ⟨inferInstance, k, State, hfinite, MultiTapePTM.ofClosed machine, c, d,
    fun a z OracleState oracle s => ?_⟩
  rw [MultiTapePTM.run_interpret_runOracle_ofClosed, ← h a z, ← ProbOracleComp.sample_map,
    ProbOracleComp.runWith_sample, ProbComp.eval_map]

/-- Every `IsPPTWithAux` program is a standard `IsPPTOn` program on `encProd input encBits`. -/
theorem IsPPTWithAux.isPPTOn {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    IsPPTOn (encProd input encBits) output (fun (a, z) => program a z) :=
  (h.isOraclePPTWithAux (Operation := Empty)).isOraclePPTOn.isPPTOn

/-- Truncating the auxiliary input word `z` to a polynomial in the primary input length
`(input a).length` is computable in plain polynomial time on `encProd input encBits`. -/
theorem computableInPolyTime_take_aux (input : α ↪ List Bool) (c d : ℕ) :
    ComputableInPolyTime
      (fun p : α × List Bool => (p.1, p.2.take (c * ((input p.1).length + 1) ^ d)))
      (encProd input encBits) (encProd input encBits) := by
  have hlen : ComputableInPolyTime (fun p : α × List Bool => (input p.1).length)
      (encProd input encBits) encUnary :=
    (ComputableInPolyTime.encoding_length input).comp (.fst input encBits)
  fun_prop

/-- Truncating the auxiliary input of a standard `IsPPTOn` program to a polynomial in the primary
input length preserves `IsPPTOn`. -/
theorem IsPPTOn.take_aux {program : α → List Bool → ProbComp β}
    (h : IsPPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsPPTOn (encProd input encBits) output
      (fun (a, z) => program a (z.take (c * ((input a).length + 1) ^ d))) :=
  h.preprocess (computableInPolyTime_take_aux input c d)

/-- Truncating the auxiliary input of a standard `IsOraclePPTOn` program to a polynomial in the
primary input length preserves `IsOraclePPTOn`. -/
theorem IsOraclePPTOn.take_aux {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsOraclePPTOn (encProd input encBits) output
      (fun (a, z) => program a (z.take (c * ((input a).length + 1) ^ d))) :=
  h.preprocess (computableInPolyTime_take_aux input c d)

/-! ### Upgrading prefix-truncated `IsOraclePPTOn` / `IsPPTOn` programs to
`IsOraclePPTWithAux` / `IsPPTWithAux` -/

private theorem RunsWords.of_runFrom {k : ℕ} {State : Type} {tm : MultiTapeTM k Bool State}
    {x : List Bool} {ws₀ ws₁ : Fin k → List Bool} {out₀ emitted : List Bool} {time : ℕ}
    (hrun : tm.runFrom (wordsCfg x (some tm.q₀) ws₀ out₀) time =
      wordsCfg x none ws₁ (out₀ ++ emitted)) :
    (ofDeterministic tm : MultiTapePTM k Bool State Operation).RunsWords
      x ws₀ out₀ time (pure emitted) (fun _ => ws₁) id := by
  intro OracleState oracle s cfg htapes hbuf
  have htapes' : cfg.tapes = wordsCfg x (some tm.q₀) ws₀ out₀ := htapes
  dsimp only
  rw [run_interpret_runOracleConfigFrom_ofDeterministic, htapes', hrun]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, id_eq, PMF.support_pure,
    Set.mem_singleton_iff, forall_eq, true_and]
  exact hbuf

private def undelimitPrefixCore : MultiTapeTM 0 Bool Bool :=
  ofTr false fun state inp _ =>
    match state, inp with
    | false, some true => ⟨1, Fin.elim0, none, some true⟩
    | true, some b => ⟨1, Fin.elim0, some b, some false⟩
    | _, _ => ⟨0, Fin.elim0, none, none⟩

private noncomputable def undelimitPrefixTM : MultiTapeTM 0 Bool (Bool ⊕ RewindState) :=
  undelimitPrefixCore.seq (MultiTapeTM.rewindInput Bool)

private def undelimitPrefixCfg (x : List Bool) (state : Option Bool) (idx : ℕ)
    (hidx : idx ≤ x.length) (out : List Bool) : Cfg 0 Bool Bool x where
  state := state
  inputPos := ⟨idx + 1, by lia⟩
  workTapes := Fin.elim0
  workTapePos := Fin.elim0
  output := out

private theorem runFrom_undelimitPrefixCore (x : List Bool) (rem : List Bool) :
    ∀ (pre suf : List Bool) (h : x = pre ++ delimit rem ++ suf) (out : List Bool),
      undelimitPrefixCore.runFrom
        (undelimitPrefixCfg x (some false) pre.length (by subst h; simp) out)
        (2 * rem.length + 1) =
      undelimitPrefixCfg x none (pre.length + 2 * rem.length)
        (by subst h; simp [length_delimit]; lia) (out ++ rem) := by
  induction rem with
  | nil =>
    intro pre suf h out
    have hlt : pre.length < x.length := by subst h; simp
    have hsym : (undelimitPrefixCfg x (some false) pre.length hlt.le out).inputSymbol =
        some false := by
      rw [inputSymbolInner pre.length (Nat.add_comm _ 1) hlt]
      subst h
      simp
    change undelimitPrefixCore.runFrom _ 1 = _
    rw [runFrom_one, step_of_state rfl]
    simp only [undelimitPrefixCore, tr_ofTr, hsym]
    tm_step [undelimitPrefixCfg]
  | cons b rem ih =>
    intro pre suf h out
    have hlt₁ : pre.length < x.length := by subst h; simp
    have hlt₂ : pre.length + 1 < x.length := by subst h; simp
    have hlen₃ : (pre ++ [true, b]).length ≤ x.length := by
      subst h
      simp [delimit_cons]
    have hsym₁ : (undelimitPrefixCfg x (some false) pre.length hlt₁.le out).inputSymbol =
        some true := by
      rw [inputSymbolInner pre.length (Nat.add_comm _ 1) hlt₁]
      subst h
      simp
    have hsym₂ : (undelimitPrefixCfg x (some true) (pre.length + 1) hlt₂.le out).inputSymbol =
        some b := by
      rw [inputSymbolInner (pre.length + 1) (Nat.add_comm _ 1) hlt₂]
      subst h
      simp [List.getElem_append_right]
    have hstep₁ : undelimitPrefixCore.step
        (undelimitPrefixCfg x (some false) pre.length hlt₁.le out) =
        undelimitPrefixCfg x (some true) (pre.length + 1) hlt₂.le out := by
      rw [step_of_state rfl]
      simp only [undelimitPrefixCore, tr_ofTr, hsym₁]
      tm_step [undelimitPrefixCfg]
    have hstep₂ : undelimitPrefixCore.step
        (undelimitPrefixCfg x (some true) (pre.length + 1) hlt₂.le out) =
        undelimitPrefixCfg x (some false) (pre ++ [true, b]).length hlen₃ (out ++ [b]) := by
      rw [step_of_state rfl]
      simp only [undelimitPrefixCore, tr_ofTr, hsym₂]
      tm_step [undelimitPrefixCfg, List.length_append, List.length_cons, List.length_nil]
    have hrun : undelimitPrefixCore.runFrom
        (undelimitPrefixCfg x (some false) pre.length hlt₁.le out) (2 * (b :: rem).length + 1) =
        undelimitPrefixCore.runFrom
          (undelimitPrefixCfg x (some false) (pre ++ [true, b]).length hlen₃ (out ++ [b]))
          (2 * rem.length + 1) := by
      rw [show 2 * (b :: rem).length + 1 = 2 * rem.length + 1 + 1 + 1 by simp; omega,
        runFrom_succ_eq_step, hstep₁, runFrom_succ_eq_step, hstep₂]
    rw [hrun,
      ih (pre ++ [true, b]) suf (by rw [h]; simp [delimit_cons, List.append_assoc]) (out ++ [b])]
    tm_step [undelimitPrefixCfg, List.append_assoc]

private theorem computesTidily_undelimitPrefixTM (u z : List Bool) :
    (ofDeterministic undelimitPrefixTM :
      MultiTapePTM 0 Bool (Bool ⊕ RewindState) Operation).ComputesTidily
      (delimit u ++ z) (4 * u.length + 3) (pure u) := by
  intro out₀
  apply RunsWords.of_runFrom
  have hcore := runFrom_undelimitPrefixCore (delimit u ++ z) u [] z (by simp) out₀
  simp only [List.length_nil, Nat.zero_add] at hcore
  have hrew : (MultiTapeTM.rewindInput Bool).runFrom
      ((undelimitPrefixCfg (delimit u ++ z) none (2 * u.length)
        (by simp [length_delimit]; omega) (out₀ ++ u)).withState
        (some (MultiTapeTM.rewindInput Bool).q₀)) (2 * u.length + 2) =
      wordsCfg (delimit u ++ z) none (fun _ => []) (out₀ ++ u) :=
    (MultiTapeTM.runFrom_rewindInput (input := delimit u ++ z)
      ⟨2 * u.length + 1, by simp [length_delimit]; omega⟩ Fin.elim0 Fin.elim0 (out₀ ++ u)).trans
      (by tm_step)
  have hseq := runFrom_seq hcore rfl hrew rfl
  rw [show 4 * u.length + 3 = (2 * u.length + 1) + (2 * u.length + 2) by omega]
  exact (congrArg (undelimitPrefixTM.runFrom · _) (by tm_step [undelimitPrefixCfg])).trans
    (hseq.trans (by tm_step))

private def takeFromWorkCore : MultiTapeTM 1 Bool Unit :=
  ofTr () fun _ inp work =>
    match work 0 with
    | some _ =>
      match inp with
      | some b => ⟨1, fun _ => (none, 1), some b, some ()⟩
      | none => ⟨0, fun _ => (none, 1), none, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

private noncomputable def takeFromWorkTM :
    MultiTapeTM 1 Bool ((Unit ⊕ RewindWorkState) ⊕ RewindState) :=
  (takeFromWorkCore.seq (MultiTapeTM.rewindWork Bool)).seq
    ((MultiTapeTM.rewindInput Bool).extendTapes (noTapes 1))

private def takeFromWorkCfg (x : List Bool) (K : ℕ) (state : Option Unit) (idx : ℕ)
    (hidx : idx ≤ x.length) (pos : ℕ) (out : List Bool) : Cfg 1 Bool Unit x where
  state := state
  inputPos := ⟨idx + 1, by lia⟩
  workTapes := fun _ => tapeOfList (List.replicate K true)
  workTapePos := fun _ => (pos : ℤ)
  output := out

private theorem runFrom_takeFromWorkCore (x : List Bool) (K : ℕ) (rem : ℕ) :
    ∀ (pos : ℕ) (_hpos : pos + rem = K) (idx : ℕ) (hidx : idx ≤ x.length) (out : List Bool),
      takeFromWorkCore.runFrom (takeFromWorkCfg x K (some ()) idx hidx pos out) (rem + 1) =
        takeFromWorkCfg x K none (min (idx + rem) x.length) (Nat.min_le_right _ _)
          (pos + rem) (out ++ (x.drop idx).take rem) := by
  induction rem with
  | zero =>
    intro pos hpos idx hidx out
    obtain rfl : pos = K := by omega
    have hwork : (takeFromWorkCfg x pos (some ()) idx hidx pos out).workTapeSymbols 0 = none := by
      simp [takeFromWorkCfg, Cfg.workTapeSymbols, tapeOfList]
    rw [runFrom_one, step_of_state rfl]
    simp only [takeFromWorkCore, tr_ofTr, hwork]
    tm_step [takeFromWorkCfg, Nat.min_eq_left hidx]
  | succ rem ih =>
    intro pos hpos idx hidx out
    have hltK : pos < K := by omega
    have hwork : (takeFromWorkCfg x K (some ()) idx hidx pos out).workTapeSymbols 0 =
        some true := by
      simp [takeFromWorkCfg, Cfg.workTapeSymbols, tapeOfList, hltK]
    by_cases hlt : idx < x.length
    · have hsym : (takeFromWorkCfg x K (some ()) idx hidx pos out).inputSymbol =
          some (x[idx]'hlt) :=
        inputSymbolInner idx (Nat.add_comm _ 1) hlt
      have hstep : takeFromWorkCore.step (takeFromWorkCfg x K (some ()) idx hidx pos out) =
          takeFromWorkCfg x K (some ()) (idx + 1) hlt (pos + 1) (out ++ [x[idx]'hlt]) := by
        rw [step_of_state rfl]
        simp only [takeFromWorkCore, tr_ofTr, hwork, hsym]
        tm_step [takeFromWorkCfg]
      have hdrop : x[idx]'hlt :: (x.drop (idx + 1)).take rem = (x.drop idx).take (rem + 1) := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      rw [runFrom_succ_eq_step, hstep, ih (pos + 1) (by omega) (idx + 1) hlt (out ++ [x[idx]'hlt])]
      tm_step [takeFromWorkCfg, List.append_assoc, hdrop]
    · obtain rfl : idx = x.length := by omega
      have hsym : (takeFromWorkCfg x K (some ()) x.length hidx pos out).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr (by simp [takeFromWorkCfg]))
      have hstep : takeFromWorkCore.step (takeFromWorkCfg x K (some ()) x.length hidx pos out) =
          takeFromWorkCfg x K (some ()) x.length le_rfl (pos + 1) out := by
        rw [step_of_state rfl]
        simp only [takeFromWorkCore, tr_ofTr, hwork, hsym]
        tm_step [takeFromWorkCfg]
      rw [runFrom_succ_eq_step, hstep, ih (pos + 1) (by omega) x.length le_rfl out]
      tm_step [takeFromWorkCfg]

private theorem runFrom_takeFromWorkTM (x : List Bool) (K : ℕ) (out₀ : List Bool) :
    takeFromWorkTM.runFrom
      (wordsCfg x (some takeFromWorkTM.q₀) (fun _ => List.replicate K true) out₀) (3 * K + 5) =
      wordsCfg x none (fun _ => List.replicate K true) (out₀ ++ x.take K) := by
  let w := List.replicate K true
  let p : Fin (x.length + 2) := ⟨min K x.length + 1, by omega⟩
  have hcore := runFrom_takeFromWorkCore x K K 0 (by omega) 0 (Nat.zero_le _) out₀
  simp only [Nat.zero_add, List.drop_zero] at hcore
  have hrewW : (MultiTapeTM.rewindWork Bool).runFrom
      ⟨some (MultiTapeTM.rewindWork Bool).q₀, p, fun _ => tapeOfList w, fun _ => (K : ℤ),
        out₀ ++ x.take K⟩ (K + 2) =
      ⟨none, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩ := by
    simpa only [w, List.length_replicate] using
      MultiTapeTM.runFrom_rewindWork_none (input := x) p (tapeOfList w) (out₀ ++ x.take K) rfl
        le_rfl
  let rewI : MultiTapeTM 1 Bool RewindState :=
    (MultiTapeTM.rewindInput Bool).extendTapes (noTapes 1)
  have hrewI_early : rewI.runFrom
      ⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩
      (min K x.length + 2) = wordsCfg x none (fun _ => w) (out₀ ++ x.take K) := by
    rw [runFrom_noTapes, show noTapesCfg (⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0,
        out₀ ++ x.take K⟩ : Cfg 1 Bool RewindState x) =
        ⟨some (MultiTapeTM.rewindInput Bool).q₀, p, Fin.elim0, Fin.elim0, out₀ ++ x.take K⟩ from
          Cfg.ext_zero_tapes rfl rfl rfl,
      show min K x.length + 2 = p.val - 1 + 2 by simp [p], MultiTapeTM.runFrom_rewindInput]
    exact Cfg.ext rfl rfl rfl rfl rfl
  have hrewI : rewI.runFrom
      ⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩ (K + 2) =
      wordsCfg x none (fun _ => w) (out₀ ++ x.take K) := by
    rw [runFrom_eq_of_halt rewI _ (by omega : min K x.length + 2 ≤ K + 2)
      (by rw [hrewI_early]; rfl), hrewI_early]
  have hseq := runFrom_seq (runFrom_seq hcore rfl hrewW rfl) rfl hrewI rfl
  rw [show 3 * K + 5 = ((K + 1) + (K + 2)) + (K + 2) by omega]
  exact (congrArg (takeFromWorkTM.runFrom · _) (by tm_step [takeFromWorkCfg, w])).trans
    (hseq.trans (by tm_step))

private noncomputable def takePrefixPTM {k : ℕ} {State : Type}
    (budget : MultiTapePTM k Bool State Operation) :
    MultiTapePTM (k + 1) Bool
      ((State ⊕ RewindWorkState) ⊕
        (((Unit ⊕ RewindWorkState) ⊕ RewindState) ⊕ Unit ⊕ RewindWorkState)) Operation :=
  budget.outputToWord.seq
    (((ofDeterministic takeFromWorkTM).extendTapes (tapeEmb (Fin.last k))).seq
      (ofDeterministic ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb (Fin.last k)))))

private theorem computesTidily_takePrefixPTM {k : ℕ} {State : Type}
    {budget : MultiTapePTM k Bool State Operation} {x : List Bool} {t K : ℕ}
    (hbudget : budget.ComputesTidily x t (pure (List.replicate K true))) :
    (takePrefixPTM budget).ComputesTidily x (t + 7 * K + 10) (pure (x.take K)) := by
  dsimp only [takePrefixPTM]
  rw [computesTidily_iff_nil_output]
  let w := List.replicate K true
  let ws : Fin (k + 1) → List Bool := Function.update (fun _ => []) (Fin.last k) w
  have hp₁ : budget.outputToWord.RunsWords x (fun _ => []) [] (t + (K + 2)) (pure ())
      (fun _ => ws) (fun _ => []) := by
    have h := hbudget.outputToWord_of_le (l := K) (fun _ _ _ _ _ hw' => by
      supp_cases hw' [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
      simp) []
    rw [← map_pure (fun _ : Unit => w) ()] at h
    exact h.of_mapped_program (fun _ : Unit => w)
  have hp₂ : ((ofDeterministic takeFromWorkTM : MultiTapePTM 1 Bool _ Operation).extendTapes
      (tapeEmb (Fin.last k))).RunsWords x ws [] (3 * K + 5) (pure ())
      (fun _ => ws) (fun _ => x.take K) := by
    have h1 : (ofDeterministic takeFromWorkTM : MultiTapePTM 1 Bool _ Operation).RunsWords
        x (fun j => ws (tapeEmb (Fin.last k) j)) [] (3 * K + 5) (pure ())
        (fun _ _ => w) (fun _ => x.take K) := by
      rw [show (fun j : Fin 1 => ws (tapeEmb (Fin.last k) j)) = fun _ => w by
        funext
        simp [ws, tapeEmb_apply]]
      have h := RunsWords.of_runFrom (Operation := Operation) (runFrom_takeFromWorkTM x K [])
      rw [← map_pure (fun _ : Unit => x.take K) ()] at h
      exact h.of_mapped_program (fun _ : Unit => x.take K)
    simpa only [show (fun (_ : Unit) (l : Fin (k + 1)) =>
        (MultiTapeTM.partialInv (tapeEmb (Fin.last k)) l).elim (ws l) (fun _ => w)) =
        fun _ => ws by
      funext _ l
      by_cases h : l = Fin.last k <;> simp [partialInv_tapeEmb, ws, h]]
      using h1.extendTapes (tapeEmb (Fin.last k))
  have hp₃ : (ofDeterministic (Oracle := Operation)
      ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb (Fin.last k)))).RunsWords
      x ws ([] ++ x.take K) (3 * (K + 1)) (pure ()) (fun _ _ => []) (fun _ => []) := by
    simpa only [w, ws, List.length_replicate] using RunsWords.of_transformsTapes
      (Operation := Operation) (x := x) (out₀ := [] ++ x.take K)
      (transformsTapes_clearWork_only (Fin.last k) w) rfl (fun _ _ hQ => hQ)
  have hseq := hp₁.seq_pure_left (hp₂.seq_pure_left hp₃)
  simp only [List.nil_append, List.append_nil] at hseq
  rw [show t + 7 * K + 10 = (t + (K + 2)) + ((3 * K + 5) + 3 * (K + 1)) by omega]
  simpa only [map_pure] using hseq.of_map (fun _ => x.take K) (fun _ _ => []) id

/-- **Upgrading prefix-truncated `IsOraclePPTOn` to `IsOraclePPTWithAux`.**
If `program` is a standard `IsOraclePPTOn` program on `encProd input encBits`, then truncating its
auxiliary input word `z` to a polynomial `c * ((input a).length + 1) ^ d` in the primary input
length `(input a).length` yields an `IsOraclePPTWithAux` program clocked in `a` alone. -/
theorem IsOraclePPTOn.isOraclePPTWithAux_take
    {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsOraclePPTWithAux input output
      (fun a z => program a (z.take (c * ((input a).length + 1) ^ d))) := by
  have hops := h.finite_operations
  let limitFn (u : List Bool) : ℕ := 2 * u.length + 1 + c * (u.length + 1) ^ d
  have hlimit : ComputableInPolyTime limitFn encBits encUnary := by
    dsimp only [limitFn]
    fun_prop
  obtain ⟨_, kL, ControlL, hfiniteL, tmLimit, cL, dL, htmLimit⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Operation) hlimit
  obtain ⟨_, kP, ControlP, hfiniteP, tmProg, cP, dP, htmProg⟩ := h.oraclePhase
  let tmUndelimit : MultiTapePTM 0 Bool (Bool ⊕ RewindState) Operation :=
    ofDeterministic undelimitPrefixTM
  let tmBudget := tmLimit.tidyComp tmUndelimit true
  let tmTrunc := takePrefixPTM tmBudget
  let tmFull := tmProg.tidyComp tmTrunc true
  let tUndelimit (n : ℕ) : ℕ := 4 * n + 3
  let tLimit (n : ℕ) : ℕ := cL * (n + 1) ^ dL
  let tBudget (n : ℕ) : ℕ := tUndelimit n + tLimit n + 4 * n + 9
  let K (n : ℕ) : ℕ := 2 * n + 1 + c * (n + 1) ^ d
  let tTrunc (n : ℕ) : ℕ := tBudget n + 7 * K n + 10
  let tProg (n : ℕ) : ℕ := cP * (K n + 1) ^ dP
  let tFull (n : ℕ) : ℕ := tTrunc n + tProg n + 4 * K n + 9
  have hpoly : Cslib.PolynomiallyBounded tFull := by
    dsimp only [tFull, tTrunc, tProg, tBudget, tUndelimit, tLimit, K]
    fun_prop
  obtain ⟨cF, dF, hleF⟩ :=
    (PolyBounded.of_polynomiallyBounded (fun a : α => (input a).length) hpoly).exists_le
  refine ⟨hops, _, _, inferInstance, tmFull, cF, dF, fun a z State oracle s => ?_⟩
  let u := input a
  let n := u.length
  let x := encProd input encBits (a, z)
  have hundelimit : tmUndelimit.ComputesTidily x (tUndelimit n) (pure u) :=
    computesTidily_undelimitPrefixTM u z
  have hbudget : tmBudget.ComputesTidily x (tBudget n) (pure (List.replicate (K n) true)) := by
    have hcomp := hundelimit.comp_of_le (prog₂ := fun w => pure (encUnary (limitFn w)))
      (t₂ := tLimit n) (l := n) true
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
        exact le_rfl)
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
        simpa only [map_pure, encBits_apply, tLimit, n] using htmLimit u)
    simpa only [pure_bind, encUnary_apply, limitFn, K, n] using hcomp
  have htrunc : tmTrunc.ComputesTidily x (tTrunc n)
      (pure (encProd input encBits (a, z.take (c * (n + 1) ^ d)))) := by
    have htake : x.take (K n) = encProd input encBits (a, z.take (c * (n + 1) ^ d)) := by
      simp [x, K, n, u, encProd_apply, encBits_apply, List.take_append, length_delimit]
    simpa only [htake] using computesTidily_takePrefixPTM hbudget
  let wTrunc := encProd input encBits (a, z.take (c * (n + 1) ^ d))
  have hwTrunc_len : wTrunc.length ≤ K n := by
    simp only [wTrunc, encProd_apply, encBits_apply, List.length_append, length_delimit, K, n]
    have := List.length_take_le (c * (u.length + 1) ^ d) z
    lia
  have hfull : tmFull.ComputesTidily x (cF * (n + 1) ^ dF)
      (output <$> program a (z.take (c * (n + 1) ^ d))) := by
    have hcomp := htrunc.comp_of_le
      (prog₂ := fun _ => output <$> program a (z.take (c * (n + 1) ^ d)))
      (t₂ := tProg n) (l := K n) true
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
        exact hwTrunc_len)
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
        refine (htmProg (a, z.take (c * (n + 1) ^ d))).mono ?_
        exact Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (Nat.add_le_add_right hwTrunc_len 1) dP))
    rw [pure_bind] at hcomp
    exact hcomp.mono (hleF a)
  exact (hfull.runOracle oracle s).symm

/-- **Upgrading prefix-truncated `IsPPTOn` to `IsPPTWithAux`.**
If `program` is a standard `IsPPTOn` program on `encProd input encBits`, then truncating its
auxiliary input word `z` to a polynomial `c * ((input a).length + 1) ^ d` in `(input a).length`
yields an `IsPPTWithAux` program clocked in `a` alone. -/
theorem IsPPTOn.isPPTWithAux_take {program : α → List Bool → ProbComp β}
    (h : IsPPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsPPTWithAux input output
      (fun a z => program a (z.take (c * ((input a).length + 1) ^ d))) := by
  have horacle :
      IsOraclePPTWithAux (Operation := Empty) input output
        (fun a z => ProbOracleComp.sample (program a (z.take (c * ((input a).length + 1) ^ d)))) :=
    IsOraclePPTOn.isOraclePPTWithAux_take
      (program := fun a z => ProbOracleComp.sample (program a z))
      (h.isOraclePPTOn (Operation := Empty)) c d
  obtain ⟨_, k, Control, hfinite, machine, c', d', hmachine⟩ := horacle
  refine ⟨k, Control, hfinite, machine, c', d', fun a z => ?_⟩
  have hrun := congrArg (PMF.map Prod.fst) (hmachine a z Unit (fun q => q.1.elim) ())
  rw [← ProbOracleComp.sample_map, ProbOracleComp.runWith_sample, runOracle_eq_sample_runClosed,
    ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp, ProbComp.eval_map] at hrun
  have hid : (Prod.fst ∘ fun word : List Bool => (word, ())) = id := rfl
  rwa [hid, PMF.map_id, PMF.map_id] at hrun

/-- Every supported encoded output of an `IsPPTWithAux` program has length bounded by a polynomial
in the primary input length `(input a).length`, uniformly over all auxiliary inputs `z`. -/
theorem IsPPTWithAux.length_le {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) (result : β),
      result ∈ (ProbComp.eval (program a z)).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨k, State, hfinite, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z result hresult => ?_⟩
  have hmap := (PMF.mem_support_map_iff output (ProbComp.eval (program a z))
    (output result)).mpr ⟨result, hresult, rfl⟩
  rw [h a z] at hmap
  exact machine.length_output_eval_runClosed_le _ _ _ hmap

/-- Every supported encoded output of an `IsOraclePPTWithAux` program has length bounded by a
polynomial in `(input a).length`, uniformly over all auxiliary inputs `z` and all oracle replies. -/
theorem IsOraclePPTWithAux.length_le {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool)) (s s' : State) (result : β),
      (result, s') ∈ (ProbOracleComp.runWith oracle (program a z) s).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨_, k, Control, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z State oracle s s' result hresult => ?_⟩
  have hmap : (output result, s') ∈ (ProbOracleComp.runWith oracle (output <$> program a z)
      s).support := by
    rw [ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(result, s'), hresult, rfl⟩
  rw [h a z State oracle s] at hmap
  exact machine.length_output_runOracle_le oracle _ _ _ s s' hmap

/-- **Prefix truncation for `IsPPTWithAux`.** A closed program clocked in `a` produces the exact
same output distribution on `(a, z.take m)` as on `(a, z)` whenever `m` is at least its polynomial
clock `c * ((input a).length + 1) ^ d`. -/
theorem IsPPTWithAux.exists_eval_take {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) {m : ℕ},
      c * ((input a).length + 1) ^ d ≤ m →
      ProbComp.eval (program a (z.take m)) = ProbComp.eval (program a z) := by
  obtain ⟨k, State, hfinite, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z {m} hm => PMF.map_injective output.injective ?_⟩
  rw [h a (z.take m), h a z]
  simp only [encProd_apply, coe_encBits, id]
  rw [machine.runClosed_append_take_of_le hm]

/-- **Prefix truncation for `IsOraclePPTWithAux`.** An oracle program clocked in `a` produces the
exact same joint distribution of `(result, finalState)` on `(a, z.take m)` as on `(a, z)` under
every stateful oracle handler whenever `m ≥ c * ((input a).length + 1) ^ d`. -/
theorem IsOraclePPTWithAux.exists_run_interpret_take
    {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) {m : ℕ},
      c * ((input a).length + 1) ^ d ≤ m →
      ∀ (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) (s : State),
        ProbOracleComp.runWith oracle (program a (z.take m)) s =
        ProbOracleComp.runWith oracle (program a z) s := by
  obtain ⟨_, k, Control, hfinite, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z {m} hm State oracle s => ?_⟩
  apply PMF.map_injective (output.injective.prodMap (Function.injective_id (α := State)))
  have h₁ := h a (z.take m) State oracle s
  have h₂ := h a z State oracle s
  simp only [ProbOracleComp.runWith_map] at h₁ h₂
  rw [h₁, h₂]
  simp only [encProd_apply, coe_encBits, id]
  rw [machine.runOracle_append_take_of_le hm]

private theorem exists_poly_trunc_bound {middle : β ↪ List Bool} {prepare : α → β}
    (hprepare : ComputableInPolyTime prepare input middle) (c d : ℕ) :
    ∃ C D : ℕ, ∀ a : α, c * ((middle (prepare a)).length + 1) ^ d ≤
      C * ((input a).length + 1) ^ D := by
  have hbound : ComputableInPolyTime
      (fun a : α => c * ((middle (prepare a)).length + 1) ^ d) input encUnary := by
    fun_prop
  exact hbound.polyBounded.exists_le

/-- Polynomial-time deterministic preprocessing of the primary input preserves `IsPPTWithAux`. -/
theorem IsPPTWithAux.preprocess {γ : Type} {middle : β ↪ List Bool} {out : γ ↪ List Bool}
    {program : β → List Bool → ProbComp γ} {prepare : α → β}
    (h : IsPPTWithAux middle out program)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsPPTWithAux input out (fun a z => program (prepare a) z) := by
  obtain ⟨c, d, htake⟩ := h.exists_eval_take
  obtain ⟨C, D, hle⟩ := exists_poly_trunc_bound hprepare c d
  have hppt : IsPPTOn (encProd input encBits) out (fun (a, z) => program (prepare a) z) :=
    h.isPPTOn.preprocess (prepare := fun (a, z) => (prepare a, z)) (by fun_prop)
  exact (hppt.isPPTWithAux_take C D).congr fun a z => htake (prepare a) z (hle a)

/-- Polynomial-time deterministic preprocessing of the primary input preserves
`IsOraclePPTWithAux`. -/
theorem IsOraclePPTWithAux.preprocess {γ : Type} {middle : β ↪ List Bool} {out : γ ↪ List Bool}
    {program : β → List Bool → FunctionOracleComp Operation γ} {prepare : α → β}
    (h : IsOraclePPTWithAux middle out program)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsOraclePPTWithAux input out (fun a z => program (prepare a) z) := by
  obtain ⟨c, d, htake⟩ := h.exists_run_interpret_take
  obtain ⟨C, D, hle⟩ := exists_poly_trunc_bound hprepare c d
  have hppt : IsOraclePPTOn (encProd input encBits) out (fun (a, z) => program (prepare a) z) :=
    h.isOraclePPTOn.preprocess (prepare := fun (a, z) => (prepare a, z)) (by fun_prop)
  exact (hppt.isOraclePPTWithAux_take C D).congr fun a z State oracle s =>
    htake (prepare a) z (hle a) State oracle s

end Cslib.Probability
