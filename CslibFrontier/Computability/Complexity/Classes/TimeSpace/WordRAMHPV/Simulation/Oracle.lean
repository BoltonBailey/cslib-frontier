/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Core

/-!
# Stack-scanning oracle simulation (`oracleDispatch`)

Proves `Cslib.WordRAM.HPV.oracle_calls`, showing that the stack-scanning `oracleDispatch` loop
simulates `oracleHPV` within the call-tree accounting invariants (`OracleSpec`) given `EvalSpec`
at strictly smaller recursion measures.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.CallStack

private lemma oracleEnv_cons_kind3 (r twoPowW : ℕ) {f : HPVFrame} (h3 : f.kind = 3)
    (l : List HPVFrame) :
    oracleEnv r twoPowW (f :: l) = oracleEnv r twoPowW (l.drop (f.i + 1)) := by
  rw [oracleEnv_eq]
  simp only [oracleEnvFuel, h3, ↓reduceIte, List.length_cons]
  exact oracleEnvFuel_eq_of_le r twoPowW (by simp)

private lemma oracleEnv_drop_cons_oracle {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind = 3) :
    oracleEnv r twoPowW (l.drop k) =
      oracleEnv r twoPowW (l.drop (k + min (g.i + 1) rest.length + 1)) := by
  rw [hl, oracleStack_drop_jump hl, oracleEnv_cons_kind3 r twoPowW h3]

private lemma oracleEnv_drop_cons_skip {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind ≠ 3)
    (hskip : !g.layerActive = true ∨ g.kind ≠ 2 ∧ g.kind ≠ 1) :
    oracleEnv r twoPowW (l.drop k) = oracleEnv r twoPowW (l.drop (k + 1)) := by
  have hnl : g.toLayer? r twoPowW = none := by
    unfold HPVFrame.toLayer?
    rcases hskip with ha | ⟨h2, h1⟩
    · have ha' : g.layerActive = false := by revert ha; cases g.layerActive <;> simp
      simp [ha']
    · simp [h1, h2]
  rw [hl, oracleStack_drop_succ hl, oracleEnv_cons_nonLayer r twoPowW h3 hnl]

private lemma oracleEnv_drop_cons_c1 {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h2 : g.kind = 2) :
    oracleEnv r twoPowW (l.drop k) =
      .c1 g.R twoPowW g.i g.code g.mw :: oracleEnv r twoPowW (l.drop (k + 1)) := by
  rw [hl, oracleStack_drop_succ hl,
    oracleEnv_cons_layer r twoPowW (by omega) (HPVFrame.toLayer?_of_c1 r twoPowW ha h2)]

private lemma oracleEnv_drop_cons_c2 {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h1 : g.kind = 1) :
    oracleEnv r twoPowW (l.drop k) =
      .c2 g.L (g.L + g.j) (g.i + 2) (g.σL.toCPU r) g.mw ::
        oracleEnv r twoPowW (l.drop (k + 1)) := by
  rw [hl, oracleStack_drop_succ hl,
    oracleEnv_cons_layer r twoPowW (by omega) (HPVFrame.toLayer?_of_c2 r twoPowW ha h1)]

private lemma codeLookup_lt {hi V : ℕ} (hV : 0 < V) :
    ∀ {M code tau v : ℕ}, codeLookup hi V M code tau = some v → v < V
  | 0, _, _, _, h => by cases h
  | M + 1, code, tau, v, h => by
    simp only [codeLookup] at h
    split_ifs at h
    · cases h
      exact Nat.mod_lt _ hV
    · exact codeLookup_lt hV h

private lemma oracleDispatch_nil_calls {B : Basis} {r w T_root k tau addr : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} (hw : 0 < w) (hx : x.length < 2 ^ w)
    (hl : l.drop k = []) (hN : cost encHPVFrame l ≤ nRootCap p w T_root) :
    SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l k)
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr)) := by
  have him : initMem x addr < 2 ^ w := by
    unfold initMem
    split_ifs
    · exact hx
    · have hb := Bool.toNat_le (x.getD (addr - 1) false)
      have hp : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
      omega
  refine SimStep.of_eq (oracleDispatch_nil tau addr (w, 2 ^ w) x l k hl)
    (SimStep.ret hN ⟨RetBounded.mkDefault him, ?_⟩)
  simp [HPVRet.toEval, hl]

private lemma oracleDispatch_c2_calls {B : Basis} {r w T_root M k tau addr : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {g : HPVFrame} {rest : List HPVFrame}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (hkM : 2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M)
    (htau : tau ≤ T_root) (haddr : addr < 2 ^ w) (hlmem : StackBounded p w T_root l)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
      frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root)
    (hl : l.drop k = g :: rest) (ha : g.layerActive = true) (h1 : g.kind = 1)
    (hNext : SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l (k + 1))
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1))) tau addr))) :
    SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l k)
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr)) := by
  have hgb := hlmem g (List.mem_of_mem_drop (hl ▸ List.mem_cons_self))
  have hlt_len : k < l.length := by
    have hlen := congrArg List.length hl; simp only [List.length_drop, List.length_cons] at hlen
    omega
  have hora_env := oracleEnv_drop_cons_c2 (r := r) (twoPowW := 2 ^ w) hl ha h1
  refine SimStep.of_eq (oracleDispatch_cons_c2 tau addr (w, 2 ^ w) x l k hl ha h1)
    (SimStep.of_ite (fun hmw => SimStep.ret (by omega) ⟨RetBounded.mkDefault hgb.mwWords.2, ?_⟩)
      fun hmw => ?_)
  · simp [HPVRet.toEval, hora_env, oracleHPV_c2, hmw]
  · have hlen_le := length_le_cost_list encHPVFrame l
    have hsav : FrameBounded p w T_root (oracleFrame tau addr k) :=
      frameBounded_oracleFrame htau haddr (hlt_len.le.trans (by omega))
    have hsav_len := nonC1_frame_len_le hsav (by simp [oracleFrame])
    have hanc_eq : ancFree (oracleEnv r (2 ^ w) (l.drop k)) =
        (g.i + 2) + ancFree (oracleEnv r (2 ^ w) (oracleFrame tau addr k :: l)) := by
      simp [hora_env]
    have hci := (hgb.c2Inv h1).2
    have hbl := hgb.budgetLe
    have hPot' : cost encHPVFrame (oracleFrame tau addr k :: l) +
        stepSlope p w T_root *
          ((g.i + 2) + ancFree (oracleEnv r (2 ^ w) (oracleFrame tau addr k :: l))) ≤
        nRootCap p w T_root := by
      rw [← hanc_eq, cost_cons]
      omega
    refine SimStep.bind_eval hEval hlmem hsav (by omega) hgb.leL ((hgb.c2Inv h1).1.trans hgb.leR)
      haddr (by omega) (hgb.σLBounded (by omega)) hPot' fun r1 hr1_v hr1_eq => ?_
    have hr1_w : r1.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1)))
        g.L (g.L + g.j) addr (g.i + 2) (g.σL.toCPU r)).wrote := by
      simpa only [HPVRet.toEval_wrote, oracleEnv_cons_oracle] using congrArg EvalRet.wrote hr1_eq
    have hr1_val : r1.val = (evalHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1)))
        g.L (g.L + g.j) addr (g.i + 2) (g.σL.toCPU r)).val := by
      simpa only [HPVRet.toEval_val, oracleEnv_cons_oracle] using congrArg EvalRet.val hr1_eq
    by_cases hrw : r1.wrote = true
    · have hbody : hpvBody p
          ((((oracleFrame tau addr k, some r1), l), (w, 2 ^ w)), (x, T_root)) =
          (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, (w, 2 ^ w)) := by
        rw [hpvBody_oracle p _ _ _ _ _ rfl]
        simp [hrw]
      refine SimRuns.ret (CfgBounded.some hsav hr1_v.toRetBounded) (by omega) hbody
        ⟨RetBounded.mkDefault hr1_v.valLt, ?_⟩
      simp [HPVRet.toEval, hora_env, oracleHPV_c2, hmw, ← hr1_w, ← hr1_val, hrw]
    · have hrwf := Bool.eq_false_iff.mpr hrw
      have hbody : hpvBody p
          ((((oracleFrame tau addr k, some r1), l), (w, 2 ^ w)), (x, T_root)) =
          oracleDispatch tau addr (w, 2 ^ w) x l (k + 1) := by
        rw [hpvBody_oracle p _ _ _ _ _ rfl]
        simp [hrwf, oracleFrame]
      refine (hNext.apply (CfgBounded.some hsav hr1_v.toRetBounded) hbody).mono
        fun res ⟨hb, he⟩ => ⟨hb, ?_⟩
      simpa [hora_env, oracleHPV_c2, hmw, ← hr1_w, hrwf] using he

private lemma oracleDispatch_c1_calls {B : Basis} {r w T_root k tau addr : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {g : HPVFrame} {rest : List HPVFrame}
    (hlmem : StackBounded p w T_root l) (hN : cost encHPVFrame l ≤ nRootCap p w T_root)
    (hl : l.drop k = g :: rest) (ha : g.layerActive = true) (h2 : g.kind = 2)
    (hNext : SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l (k + 1))
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1))) tau addr))) :
    SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l k)
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr)) := by
  have hgb := hlmem g (List.mem_of_mem_drop (hl ▸ List.mem_cons_self))
  have hora_env := oracleEnv_drop_cons_c1 (r := r) (twoPowW := 2 ^ w) hl ha h2
  refine SimStep.of_eq (oracleDispatch_cons_c1 tau addr (w, 2 ^ w) x l k hl ha h2)
    (SimStep.of_ite (fun hlk => ?_) (fun hlk => ?_))
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlk
    refine SimStep.of_eq (by simp [hv])
      (SimStep.ret hN ⟨RetBounded.mkDefault (codeLookup_lt (Nat.two_pow_pos w) hv), ?_⟩)
    simp [HPVRet.toEval, hora_env, oracleHPV_c1, hv]
  · have hlk_none : codeLookup g.R (2 ^ w) g.i g.code tau = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun v hv => hlk (by simp [hv])
    refine SimStep.of_ite
      (fun hmw => SimStep.ret hN ⟨RetBounded.mkDefault hgb.mwWords.2, ?_⟩)
      (fun hmw => hNext.mono fun res ⟨hb, he⟩ => ⟨hb, ?_⟩)
    · simp [HPVRet.toEval, hora_env, oracleHPV_c1, hlk_none, hmw]
    · simpa [hora_env, oracleHPV_c1, hlk_none, hmw] using he

private lemma oracleDispatch_calls_aux {B : Basis} {r w T_root M : ℕ} {p : Program B r}
    {x : List Bool} (hw : 0 < w) (hx : x.length < 2 ^ w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') {l : List HPVFrame}
    (hlmem : StackBounded p w T_root l) :
    ∀ n k, l.length - k ≤ n →
      ∀ tau addr,
        2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M →
        k ≤ l.length → tau ≤ T_root → addr < 2 ^ w →
        cost encHPVFrame l +
          stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
          frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root →
        SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l k)
          (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr))
  | 0, k, hnk, _, _, _, _, _, _, hPot =>
    oracleDispatch_nil_calls hw hx (List.drop_eq_nil_of_le (by omega)) (by omega)
  | n + 1, k, hnk, tau, addr, hkM, hk_len, htau, haddr, hPot => by
    cases hd : l.drop k with
    | nil =>
      simpa only [hd] using oracleDispatch_nil_calls hw hx hd (by omega)
    | cons g rest =>
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      by_cases h3 : g.kind = 3
      · let k' := k + min (g.i + 1) rest.length + 1
        have henv := oracleEnv_drop_cons_oracle (r := r) (twoPowW := 2 ^ w) hd h3
        have hstep := oracleDispatch_calls_aux hw hx hEval hlmem n k' (by omega) tau addr
          (henv ▸ hkM) (by
            dsimp only [k']
            omega)
          htau haddr (henv ▸ hPot)
        rw [← hd, henv]
        exact SimStep.of_eq (oracleDispatch_cons_oracle tau addr (w, 2 ^ w) x l k hd h3) hstep
      · by_cases hact : g.layerActive = true ∧ (g.kind = 2 ∨ g.kind = 1)
        · rcases hact with ⟨ha_t, h2 | h1⟩
          · have henv := oracleEnv_drop_cons_c1 (r := r) (twoPowW := 2 ^ w) hd ha_t h2
            have hanc_eq : ancFree (oracleEnv r (2 ^ w) (l.drop (k + 1))) =
                ancFree (oracleEnv r (2 ^ w) (l.drop k)) := by simp [henv]
            have hnext := oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1) (by omega) tau addr
              (hanc_eq.symm ▸ hkM) (by omega) htau haddr (hanc_eq.symm ▸ hPot)
            simpa only [hd] using oracleDispatch_c1_calls hlmem (by omega) hd ha_t h2 hnext
          · have hanc_le : ancFree (oracleEnv r (2 ^ w) (l.drop (k + 1))) ≤
                ancFree (oracleEnv r (2 ^ w) (l.drop k)) := by
              rw [oracleEnv_drop_cons_c2 (r := r) (twoPowW := 2 ^ w) hd ha_t h1]
              simp
            have hm_anc := Nat.mul_le_mul_left (stepSlope p w T_root) hanc_le
            have hnext := oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1) (by omega) tau addr
              (by omega) (by omega) htau haddr (by omega)
            simpa only [hd] using oracleDispatch_c2_calls hEval hkM htau haddr hlmem hPot hd ha_t h1
              hnext
        · have hskip : (!g.layerActive = true) ∨ g.kind ≠ 2 ∧ g.kind ≠ 1 :=
            if ha : g.layerActive = true then Or.inr (not_or.mp (by simpa [ha] using hact))
            else Or.inl (by simp [Bool.eq_false_iff.mpr ha])
          have henv := oracleEnv_drop_cons_skip (r := r) (twoPowW := 2 ^ w) hd h3 hskip
          have hstep := oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1) (by omega) tau addr
            (henv ▸ hkM) (by omega) htau haddr (henv ▸ hPot)
          rw [← hd, henv]
          exact SimStep.of_eq (oracleDispatch_cons_skip tau addr (w, 2 ^ w) x l k hd h3 hskip)
            hstep

/-- `oracleDispatch` satisfies `OracleSpec` at measure `M` given `EvalSpec` below `M`. -/
theorem oracle_calls {B : Basis} {r w T_root M : ℕ} {p : Program B r} {x : List Bool}
    (hw : 0 < w) (hx : x.length < 2 ^ w) (hEval : ∀ M' < M, EvalSpec p w x T_root M') :
    OracleSpec p w x T_root M :=
  fun l k tau addr hkM hk_len htau haddr hlmem hPot =>
    oracleDispatch_calls_aux hw hx hEval hlmem (l.length - k) k le_rfl tau addr hkM hk_len htau
      haddr hPot

end Cslib.WordRAM.HPV
