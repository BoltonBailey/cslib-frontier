/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle.Internal.MacroGraph

/-!
# Soundness and completeness of the `NL^O` macro-step configuration graph

Internal simulation proofs for `CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle`:
proves that reachability of the accepting sink `V(w)` in `MacroEdge M O c w` is equivalent to
`OracleAccepts M O w` for every Ruzzo–Simon–Tompa logarithmic-space oracle machine `M`.
-/

public section

namespace Cslib.Complexity.NLOracleInternal

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeNTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Shared helper lemmas -/

private theorem isHaltedID_eq_false_of_some {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    {ans : Option Bool} {q : State} (hf : Fits (oracleRadix State c w) (registers v))
    (hs : v.state = some q) :
    isHaltedID k State c w (oracleID (oracleRadix State c w) v ans) = false := by
  unfold isHaltedID
  rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
  simp only [registers, hs, stateCode_injective.eq_iff, reduceCtorEq, decide_false, Bool.and_false]

private theorem detStep_eq_two_mul_V_add_one_of_no_unique
    {M : MultiTapeMachine k Bool State Unit Set} {c : ℕ} {w : List Bool}
    {v : FiniteCfg k Bool State} {ans : Option Bool} {q : State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (hs : v.state = some q)
    (hno : ¬ ∃ act, M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {act}) :
    detStep M c w (oracleID (oracleRadix State c w) v ans) = 2 * oracleV k State c w + 1 := by
  set u := oracleID (oracleRadix State c w) v ans
  have hltV : ¬ oracleV k State c w ≤ u := Nat.not_le_of_gt (oracleID_lt hf ans)
  have hnh : isHaltedID k State c w u = false := isHaltedID_eq_false_of_some hf hs
  have hmiss : ∀ e ∈ uniqueEntries M, matchesObs c w u e.1 = false := by
    intro e he
    by_contra hne
    have hm : matchesObs c w u e.1 = true := by cases hm' : matchesObs c w u e.1 <;> simp_all
    obtain ⟨hs', hi', hw', ha'⟩ := (matchesObs_oracleID hw hf ans e.1).mp hm
    have hq : e.1.state = q := Option.some.inj (hs'.symm.trans hs)
    have htr := mem_uniqueEntries.mp he
    rw [hq, ← hi', ← hw', ← ha'] at htr
    exact hno ⟨e.2, htr⟩
  simp only [detStep, hltV, decide_false, Bool.false_eq_true, ↓reduceIte, hnh]
  exact foldr_unique_miss _ _ _ _ hmiss

omit [Fintype State] in
private theorem oracleStep_of_step {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    {cfg : MultiTapeMachine.Config k Bool State Unit w} {q : State}
    {a : Turing.Action k Bool State} {qsym : Unit → Option Bool} {amov : Unit → SignType}
    (hrep : OracleViewRep v ans cfg) (hs : v.state = some q)
    (htr : MultiTapeMachine.Action.step a qsym amov ∈
      M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans)) :
    OracleStep M O cfg (cfg.step a qsym amov) := by
  have hsym := hrep.tapes.symbols
  simp only [OracleStep, hrep.tapes.state.symm.trans hs]
  exact ⟨.step a qsym amov, by rwa [← hsym.1, ← hsym.2, hrep.answerSymbols], rfl⟩

omit [Fintype State] in
private theorem oracleStep_of_query {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    {cfg : MultiTapeMachine.Config k Bool State Unit w} {q nxt : State} {b : Bool}
    (hrep : OracleViewRep v ans cfg) (hs : v.state = some q)
    (htr : MultiTapeMachine.Action.query () nxt ∈
      M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans))
    (hb : b = true ↔ (cfg.channels ()).queryBuffer ∈ O) :
    OracleStep M O cfg (cfg.receive () nxt [b]) := by
  have hsym := hrep.tapes.symbols
  simp only [OracleStep, hrep.tapes.state.symm.trans hs]
  exact ⟨.query () nxt, by rwa [← hsym.1, ← hsym.2, hrep.answerSymbols], b, hb, rfl⟩

omit [Fintype State] in
private theorem relSeries_of_reflTransGen {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {a b : MultiTapeMachine.Config k Bool State Unit w}
    (h : Relation.ReflTransGen (OracleStep M O) a b) :
    ∃ p : OracleRunPath M O w, p.head = a ∧ p.last = b := by
  induction h with
  | refl => exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨p, hhead, hlast⟩ := ih
    have hstep : (p.last, d) ∈ {(x, y) | OracleStep M O x y} := hlast.symm ▸ hcd
    exact ⟨p.snoc d hstep, (RelSeries.head_snoc ..).trans hhead, RelSeries.last_snoc ..⟩

omit [Fintype State] in
private theorem amov_eq_zero_of_step {w : List Bool}
    {cfg : MultiTapeMachine.Config k Bool State Unit w}
    {a : Turing.Action k Bool State} {qsym : Unit → Option Bool} {amov : Unit → SignType}
    (h0 : (cfg.channels ()).answerPos = 0)
    (h1 : ((cfg.step a qsym amov).channels ()).answerPos = 0) : amov () = 0 := by
  have hadd : (0 : ℤ) + (amov () : ℤ) = 0 := by simpa [Config.step, h0] using h1
  cases h : amov () with
  | zero => rfl
  | neg_one => rw [h] at hadd; exact absurd hadd (by decide)
  | one => rw [h] at hadd; exact absurd hadd (by decide)

private theorem detIter_eq_of_hit_ge {M : MultiTapeMachine k Bool State Unit Set} {c : ℕ}
    {w : List Bool} {u₁ t : ℕ} (hu₁ : u₁ < oracleV k State c w) (ht : t ≤ oracleV k State c w + 1)
    (hge : oracleV k State c w ≤ (detStep M c w)^[t] u₁) :
    detIter M c w u₁ (oracleV k State c w + 1) = (detStep M c w)^[t] u₁ := by
  have hmin : min u₁ (2 * oracleV k State c w + 1) = u₁ := Nat.min_eq_left (by omega)
  dsimp only [detIter]
  rw [hmin, show oracleV k State c w + 1 = (oracleV k State c w + 1 - t) + t by omega,
    Function.iterate_add_apply]
  exact Function.iterate_fixed (detStep_fixed_of_ge M c w hge) _

private theorem fits_init (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) (w : List Bool) :
    Fits (oracleRadix State c w) (registers (FiniteCfg.init (k := k) M.initial w)) := by
  have hD : 2 ≤ radixExponent State c := by
    simp only [radixExponent]
    omega
  have hbase : w.length + 2 ≤ oracleRadix State c w :=
    (pow_one (w.length + 2)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : 3 < oracleRadix State c w := (by decide : 3 < 2 ^ 2).trans_le
    ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hD))
  intro r
  cases r with
  | inputPos => exact (FiniteCfg.init (k := k) M.initial w).inputPos.isLt.trans_le hbase
  | control => exact ((Fintype.equivFin (Option State) (some M.initial)).isLt.trans
      (Nat.lt_of_succ_lt (card_succ_lt_radix c w.length)))
  | output => exact (outputCode_lt _).trans h3
  | head _ =>
    simp only [registers]
    exact (symbolCode_lt _).trans h3
  | left _ | right _ =>
    change 0 < oracleRadix State c w
    omega

omit [Fintype State] in
private theorem oracleAccepts_of_rep_halted {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool}
    {cfg : MultiTapeMachine.Config k Bool State Unit w} {v : FiniteCfg k Bool State}
    {ans : Option Bool} (hreach : Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg)
    (hrep : OracleViewRep v ans cfg) (hs : v.state = none) (hout : v.output = [true]) :
    OracleAccepts M O w := by
  obtain ⟨p, hhead, hlast⟩ := relSeries_of_reflTransGen hreach
  refine ⟨⟨p, hhead⟩, ?_, ?_⟩
  · change p.last.tapes.Halted
    rw [hlast]
    exact hrep.tapes.state.symm.trans hs
  · change p.last.tapes.output = [true]
    rw [hlast]
    exact MultiTapeNTM.outputClass_eq_true_iff.mp (hrep.tapes.output.symm.trans hout)

/-! ### Soundness of deterministic query simulation and `MacroEdge` -/

private theorem oracleView_step_from_detStep {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (hrep : OracleViewRep v ans cfg) (hf : Fits (oracleRadix State c w) (registers v))
    (hlt : detStep M c w (oracleID (oracleRadix State c w) v ans) < oracleV k State c w) :
    ∃ (act : Turing.Action k Bool State) (qsym : Unit → Option Bool) (amov : Unit → SignType),
      amov () = 0 ∧
      OracleStep M O cfg (cfg.step act qsym amov) ∧
      OracleViewRep (v.step act).summarizeOutput ans (cfg.step act qsym amov) ∧
      Fits (oracleRadix State c w) (registers (v.step act).summarizeOutput) ∧
      detStep M c w (oracleID (oracleRadix State c w) v ans) =
        oracleID (oracleRadix State c w) (v.step act).summarizeOutput ans ∧
      emitAt M c w (oracleID (oracleRadix State c w) v ans) = (qsym ()).toList := by
  set u := oracleID (oracleRadix State c w) v ans
  cases hs : v.state with
  | none =>
    have hd := (detStep_oracleID_halted (M := M) (ans := ans) hf hs).1
    rw [hd] at hlt
    split_ifs at hlt <;> omega
  | some q =>
    by_cases hex : ∃ act, M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {act}
    · obtain ⟨act, htr⟩ := hex
      obtain ⟨hd, he⟩ := detStep_oracleID_running hrep.tapes.input hf hs htr
      cases act with
      | query u' _ =>
        cases u'
        dsimp only at hd
        rw [hd] at hlt
        omega
      | step a qsym amov =>
        dsimp only at hd he
        split_ifs at hd he with hcond
        · obtain ⟨ham, hfit⟩ := (Bool.and_eq_true _ _).mp hcond
          have ham0 : amov () = 0 := of_decide_eq_true ham
          have hfits := (fitsNextFn_eq hrep.tapes.input hf ans a).mp hfit
          have hstep : OracleStep M O cfg (cfg.step a qsym amov) :=
            oracleStep_of_step hrep hs (htr ▸ Set.mem_singleton _)
          exact ⟨a, qsym, amov, ham0, hstep, hrep.step a qsym amov ham0, hfits,
            hd.trans (nextOracleID_eq hrep.tapes.input hf ans a), he⟩
        · rw [hd] at hlt
          omega
    · have hd := detStep_eq_two_mul_V_add_one_of_no_unique hrep.tapes.input hf hs hex
      rw [hd] at hlt
      omega

private theorem sound_det_trace {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool} (m : ℕ)
    {v₀ : FiniteCfg k Bool State} {ans : Option Bool}
    {cfg₀ : MultiTapeMachine.Config k Bool State Unit w}
    (hrep₀ : OracleViewRep v₀ ans cfg₀) (hf₀ : Fits (oracleRadix State c w) (registers v₀))
    (hlt : ∀ j < m, (detStep M c w)^[j + 1] (oracleID (oracleRadix State c w) v₀ ans) <
      oracleV k State c w) :
    ∃ (cfg : MultiTapeMachine.Config k Bool State Unit w) (v : FiniteCfg k Bool State),
      Relation.ReflTransGen (OracleStep M O) cfg₀ cfg ∧
      OracleViewRep v ans cfg ∧
      Fits (oracleRadix State c w) (registers v) ∧
      (detStep M c w)^[m] (oracleID (oracleRadix State c w) v₀ ans) =
        oracleID (oracleRadix State c w) v ans ∧
      (cfg.channels ()).queryBuffer = (cfg₀.channels ()).queryBuffer ++
        ((List.range m).flatMap fun j =>
          emitAt M c w ((detStep M c w)^[j] (oracleID (oracleRadix State c w) v₀ ans))) := by
  induction m with
  | zero => exact ⟨cfg₀, v₀, .refl, hrep₀, hf₀, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨cfg, v, hreach, hrep, hf, hid, hbuf⟩ := ih fun j hj => hlt j (Nat.lt_succ_of_lt hj)
    have hstep_lt : detStep M c w (oracleID (oracleRadix State c w) v ans) <
        oracleV k State c w := by
      rw [← hid, ← Function.iterate_succ_apply' (detStep M c w)]
      exact hlt m (Nat.lt_succ_self m)
    obtain ⟨a, qsym, amov, ham, hst, hrep', hf', hnext, hemit⟩ :=
      oracleView_step_from_detStep (M := M) (O := O) hrep hf hstep_lt
    refine ⟨cfg.step a qsym amov, (v.step a).summarizeOutput, hreach.tail hst, hrep', hf',
      by rw [Function.iterate_succ_apply', hid, hnext], ?_⟩
    simp only [Config.step, hbuf, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      hid, hemit, List.append_assoc]

private theorem detStep_ne_two_mul_V_of_running {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool} {q : State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (hs : v.state = some q) :
    detStep M c w (oracleID (oracleRadix State c w) v ans) ≠ 2 * oracleV k State c w := by
  by_cases hex : ∃ act, M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {act}
  · obtain ⟨act, htr⟩ := hex
    rw [(detStep_oracleID_running hw hf hs htr).1]
    cases act with
    | query _ _ =>
      dsimp only
      have hlt : oracleID (oracleRadix State c w) v ans < oracleV k State c w :=
        oracleID_lt hf ans
      omega
    | step a _ amov =>
      dsimp only
      split_ifs with hft
      · have hfs := (fitsNextFn_eq hw hf ans a).mp ((Bool.and_eq_true _ _).mp hft).2
        rw [nextOracleID_eq hw hf ans a]
        have hltS : oracleID (oracleRadix State c w) (v.step a).summarizeOutput ans <
            oracleV k State c w := oracleID_lt hfs ans
        omega
      · omega
  · rw [detStep_eq_two_mul_V_add_one_of_no_unique hw hf hs hex]
    omega

private theorem exists_unique_query_of_detStep_range {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v))
    (hge : oracleV k State c w ≤ detStep M c w (oracleID (oracleRadix State c w) v ans))
    (hlt : detStep M c w (oracleID (oracleRadix State c w) v ans) < 2 * oracleV k State c w) :
    ∃ q nxt, v.state = some q ∧
      M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {.query () nxt} := by
  cases hs : v.state with
  | none =>
    have hd := (detStep_oracleID_halted (M := M) (ans := ans) hf hs).1
    rw [hd] at hlt
    split_ifs at hlt <;> omega
  | some q =>
    by_cases hexU : ∃ act', M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {act'}
    · obtain ⟨act', htr'⟩ := hexU
      have hd := (detStep_oracleID_running hw hf hs htr').1
      cases act' with
      | query u' nxt => cases u'; exact ⟨q, nxt, rfl, htr'⟩
      | step a _ amov =>
        dsimp only at hd
        rw [hd] at hge hlt
        split_ifs at hge hlt with hft
        · have hfs := (fitsNextFn_eq hw hf ans a).mp ((Bool.and_eq_true _ _).mp hft).2
          rw [nextOracleID_eq hw hf ans a] at hge
          have hltS : oracleID (oracleRadix State c w) (v.step a).summarizeOutput ans <
              oracleV k State c w := oracleID_lt hfs ans
          omega
        · omega
    · have hd := detStep_eq_two_mul_V_add_one_of_no_unique hw hf hs hexU
      rw [hd] at hlt
      omega

private theorem frozenReceiveID_eq_of_unique_query {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool} {q nxt : State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (hs : v.state = some q)
    (htr : M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {.query () nxt}) (b : Bool) :
    frozenReceiveID M c b w (oracleID (oracleRadix State c w) v ans) =
      oracleID (oracleRadix State c w) { v with state := some nxt } (some b) := by
  let u := oracleID (oracleRadix State c w) v ans
  let oM : OracleObs k State := ⟨q, v.inputSymbol, v.workTapeSymbols, ans⟩
  unfold frozenReceiveID
  refine (foldr_unique_hit (uniqueEntries M) (matchesObs c w u) _ _
    (mem_uniqueEntries.mpr htr) ((matchesObs_oracleID hw hf ans oM).mpr ⟨hs, rfl, rfl, rfl⟩)
    fun ⟨o', act'⟩ he' hm' => ?_).trans (receiveOracleID_eq hf ans nxt b)
  obtain ⟨hs', hi', hw', ha'⟩ := (matchesObs_oracleID hw hf ans o').mp hm'
  have ho : o' = oM := by
    cases o'
    dsimp only at hs' hi' hw' ha'
    have hq' := Option.some.inj (hs.symm.trans hs')
    subst hq' hi' hw' ha'
    rfl
  have ht := mem_uniqueEntries.mp he'
  rw [ho, htr] at ht
  exact Prod.ext ho (Set.singleton_eq_singleton_iff.mp ht).symm

private theorem detQueryWord_eq_of_stop {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {b₀ : Bool} {u₁ m : ℕ}
    (hu₁ : u₁ < oracleV k State c w) (hm : m ≤ oracleV k State c w)
    (hem : emitAt M c w ((detStep M c w)^[m] u₁) = [])
    (hge : oracleV k State c w ≤ (detStep M c w)^[m + 1] u₁) :
    detQueryWord M c b₀ w u₁ = b₀ :: ((List.range m).flatMap fun j =>
      emitAt M c w ((detStep M c w)^[j] u₁)) := by
  have hmin : min u₁ (2 * oracleV k State c w + 1) = u₁ := Nat.min_eq_left (by omega)
  simp only [detQueryWord, detIter, hmin]
  congr 1
  rw [show oracleV k State c w + 1 = m + (oracleV k State c w + 1 - m) by omega,
    List.range_add, List.flatMap_append]
  have hnil : ((List.range (oracleV k State c w + 1 - m)).map (m + ·)).flatMap
      (fun j => emitAt M c w ((detStep M c w)^[j] u₁)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    rintro j hj
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hj
    cases i with
    | zero => simpa using hem
    | succ i =>
      have hgej : oracleV k State c w ≤ (detStep M c w)^[m + (i + 1)] u₁ := by
        rw [show m + (i + 1) = i + (m + 1) by omega, Function.iterate_add_apply,
          Function.iterate_fixed (detStep_fixed_of_ge M c w hge)]
        exact hge
      exact emitAt_of_ge M c w hgej
  rw [hnil, List.append_nil]

private theorem macroEdge_sound_queryPhase {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool} {u' : ℕ} {b₀ : Bool}
    {cfg₁ : MultiTapeMachine.Config k Bool State Unit w} {v₁ : FiniteCfg k Bool State}
    {ans : Option Bool}
    (hreach₁ : Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg₁)
    (hbuf₁ : (cfg₁.channels ()).queryBuffer = [b₀])
    (hrep₁ : OracleViewRep v₁ ans cfg₁) (hf₁ : Fits (oracleRadix State c w) (registers v₁))
    (hrest : let u₁ := oracleID (oracleRadix State c w) v₁ ans
      let V := oracleV k State c w
      let e := detIter M c w u₁ (V + 1)
      (e = 2 * V ∧ u' = V) ∨ (V ≤ e ∧ e < 2 * V ∧
        ((u' = frozenReceiveID M c true w (e - V) ∧ detQueryWord M c b₀ w u₁ ∈ O) ∨
         (u' = frozenReceiveID M c false w (e - V) ∧ detQueryWord M c b₀ w u₁ ∉ O)))) :
    (u' = oracleV k State c w ∧ OracleAccepts M O w) ∨
    ∃ (cfg' : MultiTapeMachine.Config k Bool State Unit w) (v' : FiniteCfg k Bool State)
      (ans' : Option Bool),
      Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg' ∧
      (cfg'.channels ()).queryBuffer = [] ∧
      OracleViewRep v' ans' cfg' ∧
      Fits (oracleRadix State c w) (registers v') ∧
      u' = oracleID (oracleRadix State c w) v' ans' := by
  classical
  set u₁ := oracleID (oracleRadix State c w) v₁ ans
  set V := oracleV k State c w
  have hu₁_lt : u₁ < V := oracleID_lt hf₁ ans
  have hmin : min u₁ (2 * V + 1) = u₁ := Nat.min_eq_left (by omega)
  have hgeV1 : V ≤ (detStep M c w)^[V + 1] u₁ := by
    rcases hrest with ⟨he, -⟩ | ⟨hge, -⟩ <;> dsimp only [detIter] at * <;> rw [hmin] at * <;> omega
  have hex : ∃ t, V ≤ (detStep M c w)^[t] u₁ := ⟨V + 1, hgeV1⟩
  set t₀ := Nat.find hex
  have ht₀_ge : V ≤ (detStep M c w)^[t₀] u₁ := Nat.find_spec hex
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h => by
    rw [h, Function.iterate_zero_apply] at ht₀_ge
    omega
  have ht₀_le : t₀ ≤ V + 1 := Nat.find_min' hex hgeV1
  have hend : detIter M c w u₁ (V + 1) = (detStep M c w)^[t₀] u₁ :=
    detIter_eq_of_hit_ge hu₁_lt ht₀_le ht₀_ge
  obtain ⟨cfgM, vM, hreachM, hrepM, hfM, hidM, hbufM⟩ :=
    sound_det_trace (M := M) (O := O) (t₀ - 1) hrep₁ hf₁ fun j hj =>
      Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  have hstepM : detStep M c w (oracleID (oracleRadix State c w) vM ans) =
      (detStep M c w)^[t₀] u₁ := by
    rw [← hidM, ← Function.iterate_succ_apply' (detStep M c w), show (t₀ - 1).succ = t₀ by omega]
  rcases hrest with ⟨he, rfl⟩ | ⟨hge, hlt2, hbr⟩
  · rw [hend, ← hstepM] at he
    cases hsM : vM.state with
    | none =>
      have hd := (detStep_oracleID_halted (M := M) (ans := ans) hfM hsM).1
      rw [he] at hd
      have hout : vM.output = [true] := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hd
        omega
      exact .inl ⟨rfl, oracleAccepts_of_rep_halted (hreach₁.trans hreachM) hrepM hsM hout⟩
    | some qM => exact (detStep_ne_two_mul_V_of_running hrepM.tapes.input hfM hsM he).elim
  · rw [hend, ← hstepM] at hge hlt2 hbr
    obtain ⟨qM, nxt, hsM, htrQ⟩ :=
      exists_unique_query_of_detStep_range hrepM.tapes.input hfM hge hlt2
    obtain ⟨hdQ, heQ⟩ := detStep_oracleID_running hrepM.tapes.input hfM hsM htrQ
    have hsub : detStep M c w (oracleID (oracleRadix State c w) vM ans) - V =
        oracleID (oracleRadix State c w) vM ans := by
      rw [show detStep M c w (oracleID (oracleRadix State c w) vM ans) =
        V + oracleID (oracleRadix State c w) vM ans from hdQ, Nat.add_sub_cancel_left]
    have hqword : detQueryWord M c b₀ w u₁ = (cfgM.channels ()).queryBuffer := by
      rw [hbufM, hbuf₁, List.singleton_append]
      exact detQueryWord_eq_of_stop hu₁_lt (by omega) (hidM ▸ heQ)
        ((show t₀ - 1 + 1 = t₀ by omega) ▸ ht₀_ge)
    have hbr' : ∃ b : Bool, (b = true ↔ detQueryWord M c b₀ w u₁ ∈ O) ∧
        u' = frozenReceiveID M c b w
          (detStep M c w (oracleID (oracleRadix State c w) vM ans) - V) := by
      rcases hbr with ⟨hu', hmemO⟩ | ⟨hu', hmemO⟩
      · exact ⟨true, by simp [hmemO], hu'⟩
      · exact ⟨false, by simp [hmemO], hu'⟩
    obtain ⟨b, hb, hu'⟩ := hbr'
    refine .inr ⟨_, _, _, (hreach₁.trans hreachM).tail (oracleStep_of_query hrepM hsM
      (htrQ ▸ Set.mem_singleton _) (by simp [← hqword, hb])), by simp [Config.receive],
      hrepM.receive nxt b, fits_withState hfM nxt, ?_⟩
    rw [hu', hsub]
    exact frozenReceiveID_eq_of_unique_query hrepM.tapes.input hfM hsM htrQ b

private theorem macroEdge_sound {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool} {u u' : ℕ}
    {cfg : MultiTapeMachine.Config k Bool State Unit w} {v : FiniteCfg k Bool State}
    {ans : Option Bool}
    (hreach : Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg)
    (hbuf : (cfg.channels ()).queryBuffer = [])
    (hrep : OracleViewRep v ans cfg) (hf : Fits (oracleRadix State c w) (registers v))
    (hu : u = oracleID (oracleRadix State c w) v ans)
    (hedge : MacroEdge M O c w u u') :
    (u' = oracleV k State c w ∧ OracleAccepts M O w) ∨
    ∃ (cfg' : MultiTapeMachine.Config k Bool State Unit w) (v' : FiniteCfg k Bool State)
      (ans' : Option Bool),
      Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg' ∧
      (cfg'.channels ()).queryBuffer = [] ∧
      OracleViewRep v' ans' cfg' ∧
      Fits (oracleRadix State c w) (registers v') ∧
      u' = oracleID (oracleRadix State c w) v' ans' := by
  subst hu
  rcases hedge with ⟨hacc, rfl⟩ | ⟨act, hen, hact⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [isHaltedAcceptID, oracleReg_eq_readRegisters, oracleID_div_three,
      readRegisters_vertexID hf, registers, Bool.and_eq_true, decide_eq_true_eq,
      stateCode_injective.eq_iff, outputCode_eq_one_iff] at hacc
    exact oracleAccepts_of_rep_halted hreach hrep hacc.1.2 hacc.2
  · obtain ⟨q, hs, htr⟩ := (actionEnabled_oracleID hrep.tapes.input hf ans act).mp hen
    cases act with
    | query u₀ nxt =>
      cases u₀
      have hqbranch (b : Bool) (hu' : u' = receiveOracleID k c nxt b w
          (oracleID (oracleRadix State c w) v ans)) (hb : b = true ↔ ([] : List Bool) ∈ O) :
          ∃ (cfg' : MultiTapeMachine.Config k Bool State Unit w) (v' : FiniteCfg k Bool State)
            (ans' : Option Bool),
            Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg' ∧
            (cfg'.channels ()).queryBuffer = [] ∧ OracleViewRep v' ans' cfg' ∧
            Fits (oracleRadix State c w) (registers v') ∧
            u' = oracleID (oracleRadix State c w) v' ans' :=
        ⟨_, _, _, hreach.tail (oracleStep_of_query hrep hs htr (by simpa [hbuf] using hb)),
          by simp [Config.receive], hrep.receive nxt b, fits_withState hf nxt,
          hu'.trans (receiveOracleID_eq hf ans nxt b)⟩
      rcases hact with ⟨hu', hO⟩ | ⟨hu', hO⟩
      · exact .inr (hqbranch true hu' (by simp [hO]))
      · exact .inr (hqbranch false hu' (by simp [hO]))
    | step a qsym amov =>
      obtain ⟨ham, hfit, hrest⟩ := hact
      have hf1 := (fitsNextFn_eq hrep.tapes.input hf ans a).mp hfit
      have hst1 : OracleStep M O cfg (cfg.step a qsym amov) := oracleStep_of_step hrep hs htr
      have hrep1 := hrep.step a qsym amov ham
      cases hq : qsym () with
      | none =>
        rw [hq] at hrest
        exact .inr ⟨_, _, _, hreach.tail hst1, by simp [Config.step, hbuf, hq], hrep1, hf1,
          hrest.trans (nextOracleID_eq hrep.tapes.input hf ans a)⟩
      | some b₀ =>
        rw [hq, nextOracleID_eq hrep.tapes.input hf ans a] at hrest
        exact macroEdge_sound_queryPhase (hreach.tail hst1)
          (by simp [Config.step, hbuf, hq]) hrep1 hf1 hrest

private theorem accepts_of_macroReachable {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (h : Relation.ReflTransGen (fun u v => u < oracleV k State c w + 1 ∧
      v < oracleV k State c w + 1 ∧ MacroEdge M O c w u v)
      (oracleID (oracleRadix State c w) (FiniteCfg.init (k := k) M.initial w) none)
      (oracleV k State c w)) :
    OracleAccepts M O w := by
  suffices ∀ u, Relation.ReflTransGen (fun x y => x < oracleV k State c w + 1 ∧
      y < oracleV k State c w + 1 ∧ MacroEdge M O c w x y)
      (oracleID (oracleRadix State c w) (FiniteCfg.init (k := k) M.initial w) none) u →
      (u = oracleV k State c w ∧ OracleAccepts M O w) ∨
      ∃ (cfg : MultiTapeMachine.Config k Bool State Unit w) (v : FiniteCfg k Bool State)
        (ans : Option Bool),
        Relation.ReflTransGen (OracleStep M O) (M.initialConfig w) cfg ∧
        (cfg.channels ()).queryBuffer = [] ∧
        OracleViewRep v ans cfg ∧
        Fits (oracleRadix State c w) (registers v) ∧
        u = oracleID (oracleRadix State c w) v ans by
    rcases this (oracleV k State c w) h with ⟨-, hacc⟩ | ⟨_, v, ans, -, -, -, hf, heq⟩
    · exact hacc
    · exact absurd heq (oracleID_lt hf ans).ne'
  intro u hu
  induction hu with
  | refl => exact .inr ⟨M.initialConfig w, FiniteCfg.init (k := k) M.initial w, none, .refl, rfl,
      oracleViewRep_init M w, fits_init M c w, rfl⟩
  | @tail x y _ hxy ih =>
    rcases ih with ⟨rfl, hacc⟩ | ⟨cfg, v, ans, hreach, hbuf, hrep, hf, rfl⟩
    · rcases hxy.2.2 with ⟨hbad, -⟩ | ⟨act, hen, -⟩
      · simp [isHaltedAcceptID] at hbad
      · obtain ⟨o, -, hm⟩ := List.any_eq_true.mp hen; simp [matchesObs] at hm
    · exact macroEdge_sound hreach hbuf hrep hf rfl hxy.2.2

/-! ### Completeness via Ruzzo–Simon–Tompa determinism and query-phase length bound -/

private theorem exists_oracleView_of_path {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    (p : OracleComputationPath M O w) :
    ∃ (v : FiniteCfg k Bool State) (ans : Option Bool),
      OracleViewRep v ans p.last ∧ Fits (oracleRadix State c w) (registers v) := by
  obtain ⟨r, hr⟩ := p
  suffices ∀ (r : OracleRunPath M O w) (hr : r.head = M.initialConfig w),
      ∃ (v : FiniteCfg k Bool State) (ans : Option Bool), OracleViewRep v ans r.last by
    obtain ⟨v, ans, hrep⟩ := this r hr
    exact ⟨v, ans, hrep, oracleView_fits hs ⟨r, hr⟩ hrep.tapes⟩
  intro r hr
  induction r using RelSeries.inductionOn' with
  | singleton cfg =>
    simp only [RelSeries.head_singleton] at hr
    subst hr
    exact ⟨FiniteCfg.init (k := k) M.initial w, none, oracleViewRep_init M w⟩
  | snoc r cfg hstep ih =>
    simp only [RelSeries.head_snoc] at hr
    obtain ⟨v, ans, hrep⟩ := ih hr
    have hansPos : (cfg.channels ()).answerPos = 0 := by
      have hlast := (hs ⟨r.snoc cfg hstep, (RelSeries.head_snoc ..).trans hr⟩).2
        (Fin.last (r.snoc cfg hstep).length)
      change ((r.snoc cfg hstep).last.channels ()).answerPos = 0 at hlast
      rwa [RelSeries.last_snoc] at hlast
    cases hst : r.last.tapes.state with
    | none =>
      have heq := oracleStep_eq_of_none hstep hst
      exact ⟨v, ans, by rw [RelSeries.last_snoc, heq]; exact hrep⟩
    | some q =>
      obtain ⟨act, -, hact⟩ := oracleStep_of_some hstep hst
      cases act with
      | step a qsym amov =>
        subst hact
        have ham0 := amov_eq_zero_of_step hrep.answerPos hansPos
        exact ⟨_, ans, by rw [RelSeries.last_snoc]; exact hrep.step a qsym amov ham0⟩
      | query u nxt =>
        cases u
        obtain ⟨b, -, rfl⟩ := hact
        exact ⟨_, some b, by rw [RelSeries.last_snoc]; exact hrep.receive nxt b⟩

omit [Fintype State] in
private theorem oracleStep_fixed_of_halted {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {p : OracleRunPath M O w}
    (i : Fin (p.length + 1)) (hh : (p i).tapes.Halted) : p.last = p i := by
  suffices ∀ d (hd : i.val + d < p.length + 1), p ⟨i.val + d, hd⟩ = p i by
    have hfin : Fin.last p.length = ⟨i.val + (p.length - i.val), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [RelSeries.last, hfin]
    exact this (p.length - i.val) (by omega)
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    have hst : OracleStep M O (p ⟨i.val + d, by omega⟩) (p ⟨i.val + d + 1, hd⟩) :=
      p.step ⟨i.val + d, by omega⟩
    have hprev := ih (by omega)
    rw [hprev] at hst
    exact oracleStep_eq_of_none hst hh

omit [Fintype State] in
private theorem transport_nonquery_segment {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {ans : Option Bool}
    (r : OracleRunPath M O w) (v : Fin (r.length + 1) → FiniteCfg k Bool State)
    (hrep : ∀ i, OracleViewRep (v i) ans (r i))
    (hnoq : ∀ i : Fin r.length, ∃ a qsym amov, amov () = 0 ∧
      r i.succ = (r i.castSucc).step a qsym amov ∧
      ∃ q, (r i.castSucc).tapes.state = some q ∧
        MultiTapeMachine.Action.step a qsym amov ∈
          M.tr q (r i.castSucc).tapes.inputSymbol (r i.castSucc).tapes.workTapeSymbols
            (r i.castSucc).answerSymbols)
    {cfg₀ : MultiTapeMachine.Config k Bool State Unit w}
    (h0 : OracleViewRep (v 0) ans cfg₀) :
    ∃ r' : OracleRunPath M O w, r'.head = cfg₀ ∧ r'.length = r.length ∧
      OracleViewRep (v (Fin.last r.length)) ans r'.last := by
  suffices ∀ m (hm : m ≤ r.length), ∃ r' : OracleRunPath M O w,
      r'.head = cfg₀ ∧ r'.length = m ∧ OracleViewRep (v ⟨m, by omega⟩) ans r'.last from
    this r.length le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨RelSeries.singleton _ cfg₀, rfl, rfl, h0⟩
  | succ m ih =>
    obtain ⟨r', hhead, hlen, hlast⟩ := ih (by omega)
    obtain ⟨a, qsym, amov, ham, hnext, q, hsq, htr⟩ := hnoq ⟨m, by omega⟩
    have h1 := hrep ⟨m, by omega⟩
    have h2 := hrep ⟨m + 1, by omega⟩
    have hsym1 := h1.tapes.symbols
    have htrV : MultiTapeMachine.Action.step a qsym amov ∈
        M.tr q (v ⟨m, by omega⟩).inputSymbol (v ⟨m, by omega⟩).workTapeSymbols (fun _ => ans) := by
      rwa [hsym1.1, hsym1.2, ← h1.answerSymbols]
    have hstep' : OracleStep M O r'.last (r'.last.step a qsym amov) :=
      oracleStep_of_step hlast (h1.tapes.state.trans hsq) htrV
    have h2' : OracleViewRep (v ⟨m + 1, by omega⟩) ans ((r ⟨m, by omega⟩).step a qsym amov) :=
      hnext ▸ h2
    have hv_eq := h2'.eq_of_rep (h1.step a qsym amov ham)
    exact ⟨r'.snoc _ hstep', (RelSeries.head_snoc ..).trans hhead, by simp [hlen],
      by rw [RelSeries.last_snoc, hv_eq]; exact hlast.step a qsym amov ham⟩

omit [Fintype State] in
private theorem pump_nonquery_cycle {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {v₀ : FiniteCfg k Bool State} {ans : Option Bool}
    (p₀ : OracleComputationPath M O w) (hp₀ : OracleViewRep v₀ ans p₀.last)
    (seg : OracleRunPath M O w) (vseg : Fin (seg.length + 1) → FiniteCfg k Bool State)
    (hvseg : ∀ t, OracleViewRep (vseg t) ans (seg t))
    (hnoq : ∀ t : Fin seg.length, ∃ a qsym amov, amov () = 0 ∧
      seg t.succ = (seg t.castSucc).step a qsym amov ∧
      ∃ q, (seg t.castSucc).tapes.state = some q ∧
        MultiTapeMachine.Action.step a qsym amov ∈
          M.tr q (seg t.castSucc).tapes.inputSymbol (seg t.castSucc).tapes.workTapeSymbols
            (seg t.castSucc).answerSymbols)
    (hv0 : vseg 0 = v₀) (hvend : vseg (Fin.last seg.length) = v₀) (n : ℕ) :
    ∃ q : OracleComputationPath M O w,
      n * seg.length ≤ q.time ∧ OracleViewRep v₀ ans q.last := by
  induction n with
  | zero => exact ⟨p₀, by simp, hp₀⟩
  | succ n ih =>
    obtain ⟨q, hqlen, hqrep⟩ := ih
    obtain ⟨r', hr'head, hr'len, hr'rep⟩ :=
      transport_nonquery_segment seg vseg hvseg hnoq (hv0.symm ▸ hqrep)
    have hconn : q.toRunPath.last = r'.head := hr'head.symm
    refine ⟨⟨q.toRunPath.smash r' hconn, (RelSeries.head_smash ..).trans q.head_eq⟩, ?_, ?_⟩
    · change (n + 1) * seg.length ≤ q.toRunPath.length + r'.length
      rw [hr'len, Nat.succ_mul]
      exact Nat.add_le_add_right hqlen _
    · change OracleViewRep v₀ ans (q.toRunPath.smash r' hconn).last
      rw [RelSeries.last_smash, ← hvend]
      exact hr'rep

omit [Fintype State] in
/-- Along a non-query subsegment of a space-bounded run, the oracle answer remains constant and
every configuration admits a matching view with that fixed answer bit. -/
private theorem nonquery_segment_views [Finite State] {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    (p : OracleComputationPath M O w) {start stop : ℕ}
    (hstart : start ≤ stop) (hstop : stop ≤ p.toRunPath.length)
    {v₀ : FiniteCfg k Bool State} {ans : Option Bool}
    (hrep₀ : OracleViewRep v₀ ans (p.toRunPath ⟨start, by omega⟩))
    (hstep_noq : ∀ m (_hm1 : start ≤ m) (hm2 : m < stop), ∃ a qsym amov, amov () = 0 ∧
      p.toRunPath ⟨m + 1, by omega⟩ = (p.toRunPath ⟨m, by omega⟩).step a qsym amov) :
    let seg : OracleRunPath M O w :=
      (p.toRunPath.take ⟨stop, by omega⟩).drop ⟨start, by simp; omega⟩
    ∀ t : Fin (seg.length + 1), ∃ v', OracleViewRep v' ans (seg t) := by
  let _ : Fintype State := Fintype.ofFinite State
  intro seg
  have hseg_len : seg.length = stop - start := by simp [seg]
  have hseg_at (t : Fin (seg.length + 1)) : seg t = p.toRunPath ⟨start + t.val, by omega⟩ := by
    change p.toRunPath _ = p.toRunPath _
    congr 1
    exact Fin.ext (by dsimp [seg]; omega)
  have hans_const : ∀ t : Fin (seg.length + 1), ((seg t).channels ()).answer = ans.toList := by
    intro ⟨t, ht⟩
    induction t with
    | zero =>
      rw [hseg_at]
      simpa using hrep₀.answer
    | succ t ih =>
      obtain ⟨_, _, _, -, hnxt⟩ := hstep_noq (start + t) (by omega) (by omega)
      rw [hseg_at ⟨t + 1, ht⟩, show (⟨start + (t + 1), by omega⟩ : Fin _) =
        ⟨start + t + 1, by omega⟩ from Fin.ext (by dsimp only; omega), hnxt]
      exact (congrArg (fun c => (c.channels ()).answer) (hseg_at ⟨t, by omega⟩)).symm.trans
        (ih (by omega))
  intro t
  obtain ⟨v', ans', hrep', -⟩ := exists_oracleView_of_path hs
    ⟨p.toRunPath.take ⟨start + t.val, by omega⟩, (RelSeries.head_take ..).trans p.head_eq⟩
  have hrep_seg : OracleViewRep v' ans' (seg t) := by
    rw [hseg_at t]
    simpa [OracleComputationPath.last, RelSeries.last_take] using hrep'
  have h := hrep_seg.answer.symm.trans (hans_const t)
  cases ans' <;> cases hA : ans <;> rw [hA] at h <;>
    dsimp only [Option.toList] at h <;> cases h <;> exact ⟨v', hrep_seg⟩

private theorem nonquery_segment_length_le_V {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    {T : ℕ} (hT : OracleRunsInTime M O w T)
    (p : OracleComputationPath M O w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.toRunPath.length)
    (hstep_noq : ∀ m (_hm1 : i ≤ m) (hm2 : m < j), ∃ a qsym amov, amov () = 0 ∧
      p.toRunPath ⟨m + 1, by omega⟩ = (p.toRunPath ⟨m, by omega⟩).step a qsym amov ∧
      ∃ q, (p.toRunPath ⟨m, by omega⟩).tapes.state = some q ∧
        MultiTapeMachine.Action.step a qsym amov ∈
          M.tr q (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
            (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
            (p.toRunPath ⟨m, by omega⟩).answerSymbols) :
    j - i ≤ oracleV k State c w := by
  by_contra hgt
  set V := oracleV k State c w
  have hviews : ∀ t : Fin (V + 1), ∃ (v : FiniteCfg k Bool State) (ans : Option Bool),
      OracleViewRep v ans (p.toRunPath ⟨i + t.val, by omega⟩) ∧
      Fits (oracleRadix State c w) (registers v) := fun t => by
    simpa [OracleComputationPath.last, RelSeries.last_take] using
      exists_oracleView_of_path hs ⟨p.toRunPath.take ⟨i + t.val, by omega⟩,
        (RelSeries.head_take ..).trans p.head_eq⟩
  choose vs anss hreps hfits using hviews
  obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (V + 1)))) (t := (Finset.univ : Finset (Fin V)))
    (f := fun t : Fin (V + 1) => (⟨oracleID (oracleRadix State c w) (vs t) (anss t),
      oracleID_lt (hfits t) (anss t)⟩ : Fin V)) (by simp) fun _ _ => Finset.mem_univ _
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  have hveq := oracleID_injective ((hreps a).tapes.input.trans (hreps b).tapes.input.symm)
    (hreps a).canon (hreps b).canon (hfits a) (hfits b) (congrArg Fin.val heq)
  let seg : OracleRunPath M O w :=
    (p.toRunPath.take ⟨i + b.val, by omega⟩).drop ⟨i + a.val, by simp; omega⟩
  have hseg_len : seg.length = b.val - a.val := by
    simp [seg]
    omega
  have hseg_at (t : Fin (seg.length + 1)) : seg t = p.toRunPath ⟨i + a.val + t.val, by omega⟩ := by
    change p.toRunPath _ = p.toRunPath _
    congr 1
    exact Fin.ext (by dsimp [seg]; omega)
  choose vseg hvseg using nonquery_segment_views hs p (by omega : i + a.val ≤ i + b.val)
    (by omega) (hreps a) fun m hm1 hm2 => by
      obtain ⟨act, qsym, amov, ham, hnxt, -⟩ := hstep_noq m (by omega) (by omega)
      exact ⟨act, qsym, amov, ham, hnxt⟩
  have hv0 : vseg 0 = vs a := ((hseg_at 0 ▸ hvseg 0) : OracleViewRep _ _ _).eq_of_rep (hreps a)
  have hvend : vseg (Fin.last seg.length) = vs a := by
    have hlast : seg (Fin.last seg.length) = p.toRunPath ⟨i + b.val, by omega⟩ :=
      (RelSeries.last_drop ..).trans (RelSeries.last_take ..)
    exact ((hlast ▸ hvseg (Fin.last seg.length)).eq_of_rep (hveq.2 ▸ hreps b)).trans hveq.1.symm
  obtain ⟨q, hqlen, hqrep⟩ := pump_nonquery_cycle
    ⟨p.toRunPath.take ⟨i + a.val, by omega⟩, (RelSeries.head_take ..).trans p.head_eq⟩
    (by simpa [OracleComputationPath.last, RelSeries.last_take] using hreps a) seg vseg hvseg
    (fun t => by
      obtain ⟨act, qsym, amov, ham, hnxt, q0, hsq, htr⟩ :=
        hstep_noq (i + a.val + t.val) (by omega) (by omega)
      rw [hseg_at t.succ, hseg_at t.castSucc]
      exact ⟨act, qsym, amov, ham, by simpa [Nat.add_assoc] using hnxt, q0, hsq, htr⟩) hv0 hvend T
  obtain ⟨-, -, -, -, -, q0, hsq0, -⟩ := hstep_noq (i + a.val) (by omega) (by omega)
  have hsome := (hreps a).tapes.state.trans hsq0
  rw [hqrep.tapes.state.trans (hT q ((Nat.le_mul_of_pos_right T (by omega)).trans hqlen))] at hsome
  cases hsome

private theorem det_trace_of_nonquery_prefix {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    (p : OracleComputationPath M O w) {i₁ j : ℕ} (hi₁ : i₁ ≤ j) (hj : j ≤ p.toRunPath.length)
    {v₁ : FiniteCfg k Bool State} {ans : Option Bool} {b₀ : Bool}
    (hrep₁ : OracleViewRep v₁ ans (p.toRunPath ⟨i₁, by omega⟩))
    (hf₁ : Fits (oracleRadix State c w) (registers v₁))
    (hbuf₁ : ((p.toRunPath ⟨i₁, by omega⟩).channels ()).queryBuffer = [b₀])
    (hseg : ∀ m (hm1 : i₁ ≤ m) (hm2 : m < j), ∃ a' qsym' amov', amov' () = 0 ∧
      p.toRunPath ⟨m + 1, by omega⟩ = (p.toRunPath ⟨m, by omega⟩).step a' qsym' amov' ∧
      ∃ q', (p.toRunPath ⟨m, by omega⟩).tapes.state = some q' ∧
        M.tr q' (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
          (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
          (p.toRunPath ⟨m, by omega⟩).answerSymbols = {.step a' qsym' amov'}) :
    ∃ vJ, OracleViewRep vJ ans (p.toRunPath ⟨j, by omega⟩) ∧
      Fits (oracleRadix State c w) (registers vJ) ∧
      (detStep M c w)^[j - i₁] (oracleID (oracleRadix State c w) v₁ ans) =
        oracleID (oracleRadix State c w) vJ ans ∧
      ((p.toRunPath ⟨j, by omega⟩).channels ()).queryBuffer = b₀ :: ((List.range (j - i₁)).flatMap
        fun t => emitAt M c w ((detStep M c w)^[t] (oracleID (oracleRadix State c w) v₁ ans))) := by
  suffices ∀ r (hr : r ≤ j - i₁), ∃ vR,
      OracleViewRep vR ans (p.toRunPath ⟨i₁ + r, by omega⟩) ∧
      Fits (oracleRadix State c w) (registers vR) ∧
      (detStep M c w)^[r] (oracleID (oracleRadix State c w) v₁ ans) =
        oracleID (oracleRadix State c w) vR ans ∧
      ((p.toRunPath ⟨i₁ + r, by omega⟩).channels ()).queryBuffer = b₀ :: ((List.range r).flatMap
        fun t => emitAt M c w ((detStep M c w)^[t] (oracleID (oracleRadix State c w) v₁ ans))) by
    simpa only [show i₁ + (j - i₁) = j by omega] using this (j - i₁) le_rfl
  intro r hr
  induction r with
  | zero => exact ⟨v₁, hrep₁, hf₁, rfl, by simpa using hbuf₁⟩
  | succ r ihr =>
    obtain ⟨vR, hrepR, hfR, hidR, hbufR⟩ := ihr (by omega)
    obtain ⟨a', qsym', amov', ham', hnxt, q', hsq', htr_eq⟩ := hseg (i₁ + r) (by omega) (by omega)
    have hsymR := hrepR.tapes.symbols
    have htrV : M.tr q' vR.inputSymbol vR.workTapeSymbols (fun _ => ans) =
        {.step a' qsym' amov'} := by
      rwa [hsymR.1, hsymR.2, ← hrepR.answerSymbols]
    obtain ⟨hdR, heR⟩ := detStep_oracleID_running hrepR.tapes.input hfR
      (hrepR.tapes.state.trans hsq') htrV
    have hidx : (⟨i₁ + (r + 1), by omega⟩ : Fin (p.toRunPath.length + 1)) =
        ⟨i₁ + r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hrepR' : OracleViewRep (vR.step a').summarizeOutput ans
        (p.toRunPath ⟨i₁ + (r + 1), by omega⟩) := by
      rw [hidx, hnxt]; exact hrepR.step a' qsym' amov' ham'
    have hfR' : Fits (oracleRadix State c w) (registers (vR.step a').summarizeOutput) :=
      oracleView_fits hs ⟨p.toRunPath.take ⟨i₁ + (r + 1), by omega⟩,
        (RelSeries.head_take ..).trans p.head_eq⟩
        (by simpa [OracleComputationPath.last, RelSeries.last_take] using hrepR'.tapes)
    have hcond : (decide (amov' () = 0) &&
        fitsNextFn c a' w (oracleID (oracleRadix State c w) vR ans)) = true := by
      simp [ham', (fitsNextFn_eq hrepR.tapes.input hfR ans a').mpr hfR']
    dsimp only at hdR heR
    simp only [hcond, ↓reduceIte] at hdR heR
    rw [nextOracleID_eq hrepR.tapes.input hfR ans a'] at hdR
    refine ⟨_, hrepR', hfR', by rw [Function.iterate_succ_apply', hidR, hdR], ?_⟩
    rw [hidx, hnxt]
    simp [Config.step, hbufR, List.range_succ, List.flatMap_append, hidR, heR]

omit [Fintype State] in
private theorem tr_eq_singleton_of_nonempty_buf {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} (hdet : DeterministicWhileQuerying M O w)
    (p : OracleComputationPath M O w) {m : ℕ} (hm : m ≤ p.toRunPath.length) {q : State}
    {act : MultiTapeMachine.Action k Bool State Unit}
    (hsq : (p.toRunPath ⟨m, by omega⟩).tapes.state = some q)
    (hbuf : ((p.toRunPath ⟨m, by omega⟩).channels ()).queryBuffer ≠ [])
    (htr : act ∈ M.tr q (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
      (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
      (p.toRunPath ⟨m, by omega⟩).answerSymbols) :
    M.tr q (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
      (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
      (p.toRunPath ⟨m, by omega⟩).answerSymbols = {act} := by
  have hsub : (M.tr q (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
      (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
      (p.toRunPath ⟨m, by omega⟩).answerSymbols).Subsingleton := by
    simpa [OracleComputationPath.last, RelSeries.last_take] using
      hdet ⟨p.toRunPath.take ⟨m, by omega⟩, (RelSeries.head_take ..).trans p.head_eq⟩ q
        (by simpa [OracleComputationPath.last, RelSeries.last_take] using hsq)
        (by simpa [OracleComputationPath.last, RelSeries.last_take] using hbuf)
  exact Set.Subset.antisymm (fun x hx => hsub hx htr) (Set.singleton_subset_iff.mpr htr)

private theorem queryPhase_first_stop {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    {T : ℕ} (hT : OracleRunsInTime M O w T) (hdet : DeterministicWhileQuerying M O w)
    (p : OracleComputationPath M O w) (hp_halt : p.last.tapes.Halted)
    {i : ℕ} (hilt : i < p.toRunPath.length) {v₁ : FiniteCfg k Bool State} {ans : Option Bool}
    {b₀ : Bool} (hrep1 : OracleViewRep v₁ ans (p.toRunPath ⟨i + 1, by omega⟩))
    (hf1 : Fits (oracleRadix State c w) (registers v₁))
    (hbuf1 : ((p.toRunPath ⟨i + 1, by omega⟩).channels ()).queryBuffer = [b₀]) :
    ∃ (j : ℕ) (hj : j ≤ p.toRunPath.length) (vJ : FiniteCfg k Bool State),
      i + 1 ≤ j ∧ j - (i + 1) ≤ oracleV k State c w ∧
      OracleViewRep vJ ans (p.toRunPath ⟨j, by omega⟩) ∧
      Fits (oracleRadix State c w) (registers vJ) ∧
      (detStep M c w)^[j - (i + 1)] (oracleID (oracleRadix State c w) v₁ ans) =
        oracleID (oracleRadix State c w) vJ ans ∧
      ((p.toRunPath ⟨j, by omega⟩).channels ()).queryBuffer =
        b₀ :: ((List.range (j - (i + 1))).flatMap fun t =>
          emitAt M c w ((detStep M c w)^[t] (oracleID (oracleRadix State c w) v₁ ans))) ∧
      ((p.toRunPath ⟨j, by omega⟩).tapes.state = none ∨
        ∃ (_ : j < p.toRunPath.length) (q' nxt : State),
          (p.toRunPath ⟨j, by omega⟩).tapes.state = some q' ∧
          MultiTapeMachine.Action.query () nxt ∈
            M.tr q' (p.toRunPath ⟨j, by omega⟩).tapes.inputSymbol
              (p.toRunPath ⟨j, by omega⟩).tapes.workTapeSymbols
              (p.toRunPath ⟨j, by omega⟩).answerSymbols) := by
  classical
  let Stop (j : ℕ) : Prop :=
    ∃ (_ : j ≤ p.toRunPath.length), i + 1 ≤ j ∧
      ((p.toRunPath ⟨j, by omega⟩).tapes.state = none ∨
        ∃ (_ : j < p.toRunPath.length) (q' nxt : State),
          (p.toRunPath ⟨j, by omega⟩).tapes.state = some q' ∧
          MultiTapeMachine.Action.query () nxt ∈
            M.tr q' (p.toRunPath ⟨j, by omega⟩).tapes.inputSymbol
              (p.toRunPath ⟨j, by omega⟩).tapes.workTapeSymbols
              (p.toRunPath ⟨j, by omega⟩).answerSymbols)
  have hstop_ex : ∃ j, Stop j := ⟨p.toRunPath.length, le_rfl, by omega, .inl hp_halt⟩
  set j := Nat.find hstop_ex
  obtain ⟨hj_le, hi1_le, hj_stop⟩ := Nat.find_spec hstop_ex
  have hseg_step : ∀ m (hm1 : i + 1 ≤ m) (hmj : m < j),
      ((p.toRunPath ⟨m, by omega⟩).channels ()).queryBuffer ≠ [] ∧
      ∃ a' qsym' amov', amov' () = 0 ∧
        p.toRunPath ⟨m + 1, by omega⟩ = (p.toRunPath ⟨m, by omega⟩).step a' qsym' amov' ∧
        ∃ q', (p.toRunPath ⟨m, by omega⟩).tapes.state = some q' ∧
          M.tr q' (p.toRunPath ⟨m, by omega⟩).tapes.inputSymbol
            (p.toRunPath ⟨m, by omega⟩).tapes.workTapeSymbols
            (p.toRunPath ⟨m, by omega⟩).answerSymbols = {.step a' qsym' amov'} := by
    intro m hm1 hmj
    induction m with
    | zero => omega
    | succ m ihm =>
      have hbuf_m : ((p.toRunPath ⟨m + 1, by omega⟩).channels ()).queryBuffer ≠ [] := by
        rcases eq_or_lt_of_le hm1 with heq | hltm
        · have hm' : m + 1 = i + 1 := by omega
          simp [hm', hbuf1]
        · obtain ⟨hbm, a', qsym', amov', -, hnxt, -⟩ := ihm (by omega) (by omega)
          rw [hnxt]; simp only [Config.step, ne_eq, List.append_eq_nil_iff, not_and]
          exact fun h => (hbm h).elim
      have hnot_stop : ¬ Stop (m + 1) := Nat.find_min hstop_ex hmj
      cases hsm : (p.toRunPath ⟨m + 1, by omega⟩).tapes.state with
      | none => exact (hnot_stop ⟨by omega, hm1, .inl hsm⟩).elim
      | some q' =>
        have hst_m : OracleStep M O (p.toRunPath ⟨m + 1, by omega⟩)
            (p.toRunPath ⟨m + 2, by omega⟩) := p.toRunPath.step ⟨m + 1, by omega⟩
        obtain ⟨act', htr', hact'⟩ := oracleStep_of_some hst_m hsm
        have htr_eq := tr_eq_singleton_of_nonempty_buf hdet p (by omega) hsm hbuf_m htr'
        cases act' with
        | query u' nxt' =>
          cases u'
          exact (hnot_stop ⟨by omega, hm1, .inr ⟨by omega, q', nxt', hsm, htr'⟩⟩).elim
        | step a' qsym' amov' =>
          have ham' := amov_eq_zero_of_step ((hs p).2 ⟨m + 1, by omega⟩)
            (hact' ▸ (hs p).2 ⟨m + 2, by omega⟩)
          exact ⟨hbuf_m, a', qsym', amov', ham', hact', q', rfl, htr_eq⟩
  have hlen_le : j - (i + 1) ≤ oracleV k State c w :=
    nonquery_segment_length_le_V hs hT p hi1_le hj_le fun m hm1 hmj => by
      obtain ⟨-, a', qsym', amov', ham', hnxt, q', hsq', htr_eq⟩ := hseg_step m hm1 hmj
      exact ⟨a', qsym', amov', ham', hnxt, q', hsq', htr_eq ▸ Set.mem_singleton _⟩
  obtain ⟨vJ, hrepJ, hfJ, hidJ, hbufJ⟩ :=
    det_trace_of_nonquery_prefix hs p hi1_le hj_le hrep1 hf1 hbuf1
      fun m hm1 hmj => (hseg_step m hm1 hmj).2
  exact ⟨j, hj_le, vJ, hi1_le, hlen_le, hrepJ, hfJ, hidJ, hbufJ, hj_stop⟩

private theorem complete_queryPhase_step {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    {T : ℕ} (hT : OracleRunsInTime M O w T) (hdet : DeterministicWhileQuerying M O w)
    (p : OracleComputationPath M O w) (hp_halt : p.last.tapes.Halted)
    (hp_out : p.last.tapes.output = [true]) {i : ℕ} (hilt : i < p.toRunPath.length)
    {v : FiniteCfg k Bool State} {ans : Option Bool} {a : Turing.Action k Bool State}
    {qsym : Unit → Option Bool} {amov : Unit → SignType} {b₀ : Bool}
    (hrep : OracleViewRep v ans (p.toRunPath ⟨i, by omega⟩))
    (hf : Fits (oracleRadix State c w) (registers v))
    (hen : actionEnabled M c (.step a qsym amov) w (oracleID (oracleRadix State c w) v ans) = true)
    (ham : amov () = 0) (hq : qsym () = some b₀)
    (hrep1 : OracleViewRep (v.step a).summarizeOutput ans (p.toRunPath ⟨i + 1, by omega⟩))
    (hf1 : Fits (oracleRadix State c w) (registers (v.step a).summarizeOutput))
    (hbuf1 : ((p.toRunPath ⟨i + 1, by omega⟩).channels ()).queryBuffer = [b₀]) :
    MacroEdge M O c w (oracleID (oracleRadix State c w) v ans) (oracleV k State c w) ∨
    ∃ (j : ℕ) (hj : j + 1 ≤ p.toRunPath.length) (v' : FiniteCfg k Bool State) (ans' : Option Bool),
      i + 1 ≤ j ∧ ((p.toRunPath ⟨j + 1, by omega⟩).channels ()).queryBuffer = [] ∧
      OracleViewRep v' ans' (p.toRunPath ⟨j + 1, by omega⟩) ∧
      Fits (oracleRadix State c w) (registers v') ∧
      MacroEdge M O c w (oracleID (oracleRadix State c w) v ans)
        (oracleID (oracleRadix State c w) v' ans') := by
  set V := oracleV k State c w
  obtain ⟨j, hj_le, vJ, hi1_le, hlen_le, hrepJ, hfJ, hidJ, hbufJ, hj_stop⟩ :=
    queryPhase_first_stop hs hT hdet p hp_halt hilt hrep1 hf1 hbuf1
  set u₁ := oracleID (oracleRadix State c w) (v.step a).summarizeOutput ans
  have hu₁_lt : u₁ < V := oracleID_lt hf1 ans
  have hfit1 : fitsNextFn c a w (oracleID (oracleRadix State c w) v ans) = true :=
    (fitsNextFn_eq hrep.tapes.input hf ans a).mpr hf1
  rcases hj_stop with hj_halt | ⟨hj_lt, qJ, nxtJ, hsqJ, htrJ⟩
  · have houtJ : (p.toRunPath ⟨j, by omega⟩).tapes.output = [true] :=
      oracleStep_fixed_of_halted ⟨j, by omega⟩ hj_halt ▸ hp_out
    have hvJ_out : vJ.output = [true] :=
      hrepJ.tapes.output.trans (congrArg MultiTapeNTM.outputClass houtJ)
    have hdJ := (detStep_oracleID_halted (M := M) (ans := ans) hfJ
      (hrepJ.tapes.state.trans hj_halt)).1
    simp only [hvJ_out, ↓reduceIte] at hdJ
    have hstepJ : (detStep M c w)^[j - (i + 1) + 1] u₁ = 2 * V :=
      (Function.iterate_succ_apply' _ _ _).trans (hidJ ▸ hdJ)
    have hend : detIter M c w u₁ (V + 1) = 2 * V :=
      (detIter_eq_of_hit_ge hu₁_lt (by omega) (hstepJ ▸ Nat.le_mul_of_pos_left V (by decide))).trans
        hstepJ
    refine .inl (.inr ⟨.step a qsym amov, hen, ham, hfit1, ?_⟩)
    rw [hq, nextOracleID_eq hrep.tapes.input hf ans a]
    exact .inl ⟨hend, rfl⟩
  · have hbufJ_ne : ((p.toRunPath ⟨j, by omega⟩).channels ()).queryBuffer ≠ [] :=
      hbufJ ▸ List.cons_ne_nil _ _
    have htrJ_eq := tr_eq_singleton_of_nonempty_buf hdet p hj_le hsqJ hbufJ_ne htrJ
    have hstepJ : OracleStep M O (p.toRunPath ⟨j, by omega⟩) (p.toRunPath ⟨j + 1, by omega⟩) :=
      p.toRunPath.step ⟨j, hj_lt⟩
    obtain ⟨actJ, htrJ', hactJ⟩ := oracleStep_of_some hstepJ hsqJ
    rw [htrJ_eq, Set.mem_singleton_iff] at htrJ'
    subst htrJ'
    obtain ⟨bJ, hbJ, hnxtJ⟩ := hactJ
    have hsymJ := hrepJ.tapes.symbols
    have htrJV : M.tr qJ vJ.inputSymbol vJ.workTapeSymbols (fun _ => ans) = {.query () nxtJ} := by
      rwa [hsymJ.1, hsymJ.2, ← hrepJ.answerSymbols]
    obtain ⟨hdJ, heJ⟩ := detStep_oracleID_running hrepJ.tapes.input hfJ
      (hrepJ.tapes.state.trans hsqJ) htrJV
    have hstepJ' : (detStep M c w)^[j - (i + 1) + 1] u₁ =
        V + oracleID (oracleRadix State c w) vJ ans :=
      (Function.iterate_succ_apply' _ _ _).trans (hidJ ▸ hdJ)
    have hend : detIter M c w u₁ (V + 1) = V + oracleID (oracleRadix State c w) vJ ans :=
      (detIter_eq_of_hit_ge hu₁_lt (by omega) (hstepJ' ▸ Nat.le_add_right V _)).trans hstepJ'
    have hqword : detQueryWord M c b₀ w u₁ =
        ((p.toRunPath ⟨j, by omega⟩).channels ()).queryBuffer := by
      rw [hbufJ]
      exact detQueryWord_eq_of_stop hu₁_lt hlen_le (hidJ ▸ heJ) (hstepJ' ▸ Nat.le_add_right V _)
    have hfr := frozenReceiveID_eq_of_unique_query hrepJ.tapes.input hfJ
      (hrepJ.tapes.state.trans hsqJ) htrJV bJ
    refine .inr ⟨j, by omega, { vJ with state := some nxtJ }, some bJ, hi1_le,
      by simp [hnxtJ, Config.receive], hnxtJ.symm ▸ hrepJ.receive nxtJ bJ, fits_withState hfJ nxtJ,
      .inr ⟨.step a qsym amov, hen, ham, hfit1, ?_⟩⟩
    rw [hq, nextOracleID_eq hrep.tapes.input hf ans a]
    have hltJ : oracleID (oracleRadix State c w) vJ ans < V := oracleID_lt hfJ ans
    refine .inr ⟨hend ▸ Nat.le_add_right V _,
      hend ▸ (two_mul V ▸ Nat.add_lt_add_left hltJ V), ?_⟩
    rw [hend, Nat.add_sub_cancel_left]
    cases bJ
    · exact .inr ⟨hfr.symm, fun hmem => absurd (hbJ.mpr (hqword ▸ hmem)) Bool.false_ne_true⟩
    · exact .inl ⟨hfr.symm, hqword.symm ▸ hbJ.mp rfl⟩

private theorem isHaltedAcceptID_of_rep {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    {ans : Option Bool} {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (hrep : OracleViewRep v ans cfg) (hf : Fits (oracleRadix State c w) (registers v))
    (hst : cfg.tapes.state = none) (hout : cfg.tapes.output = [true]) :
    isHaltedAcceptID k State c w (oracleID (oracleRadix State c w) v ans) = true := by
  unfold isHaltedAcceptID
  rw [oracleReg_eq_readRegisters, oracleReg_eq_readRegisters, oracleID_div_three,
    readRegisters_vertexID hf]
  have hvout : v.output = [true] := by rw [← hrep.canon, hrep.tapes.output, hout]; rfl
  simp only [registers, hrep.tapes.state.trans hst, outputCode_eq_one_iff, hvout,
    decide_true, Bool.and_true]
  exact decide_eq_true (oracleID_lt hf ans)

private theorem macroEdge_of_empty_query {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    {nxt : State} {b : Bool} (hf : Fits (oracleRadix State c w) (registers v))
    (hen : actionEnabled M c (.query () nxt) w (oracleID (oracleRadix State c w) v ans) = true)
    (hb : b = true ↔ ([] : List Bool) ∈ O) :
    MacroEdge M O c w (oracleID (oracleRadix State c w) v ans)
      (oracleID (oracleRadix State c w) { v with state := some nxt } (some b)) := by
  refine .inr ⟨.query () nxt, hen, ?_⟩
  cases b
  · exact .inr ⟨(receiveOracleID_eq hf ans nxt false).symm,
      fun hmem => by have := hb.mpr hmem; cases this⟩
  · exact .inl ⟨(receiveOracleID_eq hf ans nxt true).symm, hb.mp rfl⟩

private theorem macroEdge_complete_from {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    {T : ℕ} (hT : OracleRunsInTime M O w T) (hdet : DeterministicWhileQuerying M O w)
    (p : OracleComputationPath M O w) (hp_halt : p.last.tapes.Halted)
    (hp_out : p.last.tapes.output = [true]) :
    ∀ (d i : ℕ) (hi : i ≤ p.toRunPath.length), p.toRunPath.length - i ≤ d →
      ((p.toRunPath ⟨i, by omega⟩).channels ()).queryBuffer = [] →
      ∀ (v : FiniteCfg k Bool State) (ans : Option Bool),
        OracleViewRep v ans (p.toRunPath ⟨i, by omega⟩) →
        Fits (oracleRadix State c w) (registers v) →
        Relation.ReflTransGen (fun u₁ u₂ => u₁ < oracleV k State c w + 1 ∧
          u₂ < oracleV k State c w + 1 ∧ MacroEdge M O c w u₁ u₂)
          (oracleID (oracleRadix State c w) v ans) (oracleV k State c w) := by
  set V := oracleV k State c w
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hi hdiff hbuf v ans hrep hf
    have hltU : oracleID (oracleRadix State c w) v ans < V := oracleID_lt hf ans
    cases hst : (p.toRunPath ⟨i, by omega⟩).tapes.state with
    | none =>
      have hout_i : (p.toRunPath ⟨i, by omega⟩).tapes.output = [true] := by
        rw [← oracleStep_fixed_of_halted ⟨i, by omega⟩ hst]
        exact hp_out
      exact Relation.ReflTransGen.single ⟨hltU.trans (Nat.lt_succ_self V), Nat.lt_succ_self V,
        .inl ⟨isHaltedAcceptID_of_rep hrep hf hst hout_i, rfl⟩⟩
    | some q =>
      have hilt : i < p.toRunPath.length := Nat.lt_of_le_of_ne hi fun h => by
        subst h
        exact absurd ((hp_halt : p.last.tapes.state = none).symm.trans hst) (by simp)
      have hstep : OracleStep M O (p.toRunPath ⟨i, by omega⟩) (p.toRunPath ⟨i + 1, by omega⟩) :=
        p.toRunPath.step ⟨i, hilt⟩
      obtain ⟨act, htr, hact⟩ := oracleStep_of_some hstep hst
      have hsym := hrep.tapes.symbols
      have hen : actionEnabled M c act w (oracleID (oracleRadix State c w) v ans) = true :=
        (actionEnabled_oracleID hrep.tapes.input hf ans act).mpr
          ⟨q, hrep.tapes.state.trans hst, by rwa [hsym.1, hsym.2, ← hrep.answerSymbols]⟩
      cases act with
      | query u₀ nxt =>
        cases u₀
        obtain ⟨b, hb, hnxt⟩ := hact
        have hf' := fits_withState hf nxt
        exact (ih (p.toRunPath.length - (i + 1)) (by omega) (i + 1) (by omega) le_rfl
          (by simp [hnxt, Config.receive]) _ _ (hnxt.symm ▸ hrep.receive nxt b) hf').head
          ⟨hltU.trans (Nat.lt_succ_self V), (oracleID_lt hf' (some b)).trans (Nat.lt_succ_self V),
            macroEdge_of_empty_query hf hen (hbuf ▸ hb)⟩
      | step a qsym amov =>
        have ham := amov_eq_zero_of_step hrep.answerPos (hact ▸ (hs p).2 ⟨i + 1, by omega⟩)
        have hrep1 : OracleViewRep (v.step a).summarizeOutput ans (p.toRunPath ⟨i + 1, by omega⟩) :=
          hact.symm ▸ hrep.step a qsym amov ham
        have hf1 := oracleView_fits hs ⟨p.toRunPath.take ⟨i + 1, by omega⟩,
            (RelSeries.head_take ..).trans p.head_eq⟩
            (by simpa [OracleComputationPath.last, RelSeries.last_take] using hrep1.tapes)
        cases hq : qsym () with
        | none =>
          exact (ih (p.toRunPath.length - (i + 1)) (by omega) (i + 1) (by omega) le_rfl
            (by simp [hact, Config.step, hbuf, hq]) _ _ hrep1 hf1).head
            ⟨hltU.trans (Nat.lt_succ_self V), (oracleID_lt hf1 ans).trans (Nat.lt_succ_self V),
              .inr ⟨.step a qsym amov, hen, ham, (fitsNextFn_eq hrep.tapes.input hf ans a).mpr hf1,
                by rw [hq]; exact (nextOracleID_eq hrep.tapes.input hf ans a).symm⟩⟩
        | some b₀ =>
          rcases complete_queryPhase_step hs hT hdet p hp_halt hp_out hilt hrep hf hen ham hq hrep1
              hf1 (by simp [hact, Config.step, hbuf, hq]) with
            hdirect | ⟨j, hj, v', ans', hij, hbuf', hrep', hf', hedge⟩
          · exact Relation.ReflTransGen.single
              ⟨hltU.trans (Nat.lt_succ_self V), Nat.lt_succ_self V, hdirect⟩
          · exact (ih (p.toRunPath.length - (j + 1)) (by omega) (j + 1) hj le_rfl
              hbuf' v' ans' hrep' hf').head
              ⟨hltU.trans (Nat.lt_succ_self V),
                (oracleID_lt hf' ans').trans (Nat.lt_succ_self V), hedge⟩

theorem oracleAccepts_iff_macroReachable {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {c : ℕ} {w : List Bool}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    (ht : ∃ t, OracleRunsInTime M O w t) (hdet : DeterministicWhileQuerying M O w) :
    OracleAccepts M O w ↔
      let s := oracleID (oracleRadix State c w) (FiniteCfg.init (k := k) M.initial w) none
      let N := oracleV k State c w + 1
      s < N ∧ oracleV k State c w < N ∧
      Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ MacroEdge M O c w u v)
        s (oracleV k State c w) := by
  have hfit0 : Fits (oracleRadix State c w) (registers (FiniteCfg.init (k := k) M.initial w)) :=
    fits_init M c w
  constructor
  · rintro ⟨p, hp_halt, hp_out⟩
    obtain ⟨T, hT⟩ := ht
    have hbuf0 : ((p.toRunPath ⟨0, by omega⟩).channels ()).queryBuffer = [] := by
      change (p.toRunPath.head.channels ()).queryBuffer = []
      rw [p.head_eq]; rfl
    have hrep0 : OracleViewRep (FiniteCfg.init (k := k) M.initial w) none
        (p.toRunPath ⟨0, by omega⟩) := by
      change OracleViewRep _ _ p.toRunPath.head
      rw [p.head_eq]; exact oracleViewRep_init M w
    refine ⟨(oracleID_lt hfit0 none).trans (Nat.lt_succ_self _), Nat.lt_succ_self _,
      macroEdge_complete_from hs hT hdet p hp_halt hp_out p.toRunPath.length 0
        (Nat.zero_le _) le_rfl hbuf0 _ _ hrep0 hfit0⟩
  · rintro ⟨-, -, hreach⟩
    exact accepts_of_macroReachable hreach

end Cslib.Complexity.NLOracleInternal
