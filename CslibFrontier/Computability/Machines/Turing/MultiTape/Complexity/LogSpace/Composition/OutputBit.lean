/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-space single-bit output extraction for multi-tape transducers

Given a deterministic multi-tape transducer computing `f : α → β` in time `T` and work-tape space
`S`, deciding bit `i` of `encOut (f a)` from `(a, i)` (encoded by `encProd encIn encNat`) needs
only work-tape space `O(S a + Nat.size (T a) + 1)`: a multi-pass fold simulates `f` via the
universal countdown-step certificate `Turing.MultiTapeTM.Universal.stepCount_inO`, counts emitted
output symbols in binary, and compares that counter bit-by-bit against the streamed `encNat i`
suffix of the input without storing `encOut (f a)` or copying `i`.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.outputBit`: single-bit output extraction in work
  space `O(S a + Nat.size (T a) + 1)`.
-/

namespace Turing.MultiTapeTM

open Universal ComputableInOWithOutput

private def pairTr : Translator (Option Bool) (Bool × Bool) :=
  ⟨none, fun
    | none, true => (some false, none)
    | none, false => (some true, none)
    | some false, b => (none, some (false, b))
    | some true, b => (some true, some (true, b))⟩

private lemma pairTr_run_idx : ∀ v : List Bool,
    pairTr.run (some true) v = (some true, v.map (true, ·))
  | [] => rfl
  | b :: v => by
    change ((pairTr.run (some true) v).1, (true, b) :: (pairTr.run (some true) v).2) = _
    rw [pairTr_run_idx v]
    rfl

private lemma pairTr_events (w v : List Bool) :
    pairTr.events (delimit w ++ v) = w.map (false, ·) ++ v.map (true, ·) :=
  List.rec (congrArg Prod.snd (pairTr_run_idx v)) (fun b _ ih => congrArg ((false, b) :: ·) ih) w

private def matchBit : List Bool × Bool → Bool → List Bool × Bool
  | (b' :: tl, true), b => if b' = b then (tl, true) else ([], false)
  | _, _ => ([], false)

private lemma foldl_matchBit_false (bs r : List Bool) :
    (bs.foldl matchBit (r, false)).2 = false :=
  List.rec (fun _ => rfl) (fun _ _ ih r => by cases r <;> exact ih []) bs r

private lemma foldl_matchBit_eq : ∀ (r bs : List Bool),
    (let p := bs.foldl matchBit (r, true); p.2 && p.1.isEmpty) = decide (r = bs)
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: tl => by simp [matchBit, foldl_matchBit_false]
  | b' :: r', b :: tl => by
    by_cases hb : b' = b
    · subst hb
      simpa [matchBit] using foldl_matchBit_eq r' tl
    · simp [matchBit, hb, foldl_matchBit_false]

private lemma matchBit_le (bs r : List Bool) (ok : Bool) :
    (bs.foldl matchBit (r, ok)).1.length ≤ r.length := by
  have hstep (p : List Bool × Bool) (b : Bool) : (matchBit p b).1.length ≤ p.1.length := by
    rcases p with ⟨_ | ⟨b', tl⟩, _ | _⟩ <;> simp only [matchBit] <;> try exact Nat.zero_le _
    split_ifs <;> simp
  exact List.rec (fun _ _ => le_rfl) (fun b _ ih r ok => (ih _ _).trans (hstep (r, ok) b)) bs r ok

private lemma finFn_inO {α β γ : Type} {enc : α ↪ List Bool} {eB : β ↪ List Bool} [Finite β]
    (eC : γ ↪ List Bool) (h : β → γ) {f : α → β} {T S : α → ℕ}
    (hf : ComputableInOWithOutput f enc eB T S) : ComputableInOWithOutput (h ∘ f) enc eC T S :=
  (ComputableInDegree.of_finite (encIn := eB) (encMid := eC) h).inO_one.comp_linear hf

private lemma isEmptyBits_inO :
    ComputableInOWithOutput (List.isEmpty : List Bool → Bool) encBits encBool
      (fun w => w.length) (fun w => w.length) :=
  of_linear (.of_isEmpty (f := List.isEmpty) fun l => by cases l <;> rfl)

private lemma tailBits_inO :
    ComputableInOWithOutput (List.tail : List Bool → List Bool) encBits encBits
      (fun w => w.length) (fun w => w.length) := by
  let τ : Transducer Bool Bool := ⟨false, fun | false, _ => (true, []) | true, b => (true, [b]),
    fun _ => [], fun q _ => by cases q <;> simp, fun _ => by simp⟩
  have hcopy (w) : τ.run true w = w := List.rec rfl (fun b _ ih => congrArg (b :: ·) ih) w
  exact (of_transducer (encIn := encBits) (encOut := encBits) τ fun w => by
    cases w with | nil => rfl | cons b w => simpa [Transducer.run, τ] using (hcopy w).symm).mono 1
    (fun _ => by simp) fun w => by simp [List.length_tail]; omega

private lemma headBit_inO :
    ComputableInOWithOutput (fun w : List Bool => w.headD false) encBits encBool
      (fun w => w.length) (fun w => w.length) := by
  let τ : Transducer Bool (Option Bool) := ⟨none, fun q b => (some (q.getD b), []),
    fun q => [q.getD false], fun _ _ => by simp, fun _ => by simp⟩
  have hconst (b) (w) : τ.run (some b) w = [b] := List.rec rfl (fun _ _ ih => ih) w
  exact (of_transducer (encIn := encBits) (encOut := encBool) τ fun w => by
    cases w with | nil => rfl | cons b w => simpa [Transducer.run, τ] using (hconst b w).symm).mono
    1 (fun _ => by simp) fun _ => by simp

private structure BitProbeSt where
  sim : SimState
  outCount : ℕ
  inCount : ℕ
  inCur : ℕ
  rem : List Bool
  ans : Bool
  matchOk : Bool

private enc_structure eBitProbeSt : BitProbeSt where
  sim : eSimState, outCount : encNat, inCount : encNat, inCur : encUnary, rem : encBits,
  ans : encBool, matchOk : encBool

private def probeInit (df : Desc) : BitProbeSt := ⟨⟨df, init df⟩, 0, 1, 0, [], false, true⟩
private def probeCont (s : BitProbeSt) : Bool := s.sim.cfg.state.isSome
private def probeSym (s : BitProbeSt) : Option ℕ :=
  if s.sim.cfg.inputPos = 0 ∨ s.inCount ≠ 0 then none else some s.inCur
private def outPref (df : Desc) (x : List ℕ) (r : ℕ) : List ℕ :=
  ((List.range r).map fun j => (Universal.step df x (Universal.run df x j)).2.toList).flatten
private def probeNext (p : BitProbeSt × (Bool × Bool)) : BitProbeSt :=
  if p.2.1 then
    let m := matchBit (p.1.rem, p.1.matchOk) p.2.2
    { p.1 with rem := m.1, matchOk := m.2 }
  else
    let sc := bitScan (p.1.inCount, p.1.inCur) p.2.2
    { p.1 with inCount := sc.1, inCur := sc.2 }
private def probePassEnd (s : BitProbeSt) : BitProbeSt :=
  let res := stepWith s.sim.desc s.sim.cfg (probeSym s)
  let outCount' := if res.2.isSome then s.outCount + 1 else s.outCount
  ⟨⟨s.sim.desc, res.1⟩, outCount', res.1.inputPos, 0, encNat outCount',
    if res.2.isSome then if s.matchOk && s.rem.isEmpty then decide (res.2.getD 0 ≠ 0) else s.ans
    else s.ans, true⟩

private lemma foldl_probeNext_in (s : BitProbeSt) (w : List Bool) :
    (w.map (false, ·)).foldl (fun st e => probeNext (st, e)) s =
      let sc := w.foldl bitScan (s.inCount, s.inCur)
      { s with inCount := sc.1, inCur := sc.2 } :=
  (List.foldl_map ..).trans <| List.foldl_hom
    (fun a : ℕ × ℕ => { s with inCount := a.1, inCur := a.2 }) (g₁ := bitScan)
    (g₂ := fun st b => probeNext (st, (false, b))) (l := w) (init := (s.inCount, s.inCur))
    fun _ _ => rfl

private lemma foldl_probeNext_idx (s : BitProbeSt) (v : List Bool) :
    (v.map (true, ·)).foldl (fun st e => probeNext (st, e)) s =
      let m := v.foldl matchBit (s.rem, s.matchOk)
      { s with rem := m.1, matchOk := m.2 } :=
  (List.foldl_map ..).trans <| List.foldl_hom
    (fun a : List Bool × Bool => { s with rem := a.1, matchOk := a.2 }) (g₁ := matchBit)
    (g₂ := fun st b => probeNext (st, (true, b))) (l := v) (init := (s.rem, s.matchOk))
    fun _ _ => rfl

private lemma streamState_probeNext_split (s : BitProbeSt) (w v : List Bool) (j : ℕ) :
    streamState s probeNext (w.map (false, ·) ++ v.map (true, ·)) j =
      if j ≤ w.length then
        let sc := (w.take j).foldl bitScan (s.inCount, s.inCur)
        { s with inCount := sc.1, inCur := sc.2 }
      else
        let sc := w.foldl bitScan (s.inCount, s.inCur)
        let m := (v.take (j - w.length)).foldl matchBit (s.rem, s.matchOk)
        { s with inCount := sc.1, inCur := sc.2, rem := m.1, matchOk := m.2 } := by
  split_ifs with hj
  · rw [streamState, List.take_append_of_le_length (by simpa using hj), ← List.map_take]
    exact foldl_probeNext_in s (w.take j)
  · rw [streamState, List.take_append, List.take_of_length_le (by simp; omega), List.foldl_append,
      List.length_map, ← List.map_take, foldl_probeNext_in, foldl_probeNext_idx]

private lemma getD_append_singleton_bool (L : List Bool) (b : Bool) (i : ℕ) :
    (L ++ [b]).getD i false = if L.length = i then b else L.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i L.length with h | rfl | h
  · rw [List.getElem?_append_left h, ite_eq_right fun he => h.ne he.symm]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le,
      ite_eq_right fun he => h.ne' he.symm]

private lemma passState_probeInit (df : Desc) (w : List Bool) (idx r : ℕ) :
    passState (probeInit df) probeNext probePassEnd
        (w.map (false, ·) ++ (encNat idx).map (true, ·)) r =
      let out := outPref df (w.map eBit) r
      ⟨⟨df, Universal.run df (w.map eBit) r⟩, out.length,
        (Universal.run df (w.map eBit) r).inputPos, 0, encNat out.length,
        (out.map fun n => decide (n ≠ 0)).getD idx false, true⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [passState, ih, streamState, List.take_length, List.foldl_append, foldl_probeNext_in,
      foldl_probeNext_idx, probePassEnd]
    dsimp only [probeSym]
    rw [← inputSymbol_bitScan, ← step_eq_stepWith, ← run_succ, foldl_matchBit_eq]
    simp only [encNat.injective.eq_iff, outPref, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton, List.length_append]
    rcases (Universal.step df (w.map eBit) (Universal.run df (w.map eBit) r)).2 with _ | v
    · simp
    · simp only [Option.toList_some, List.length_singleton, Option.isSome_some, ↓reduceIte,
        Option.getD_some, List.map_singleton, getD_append_singleton_bool, List.length_map]
      by_cases h : (outPref df (w.map eBit) r).length = idx <;> simp

private lemma probeNext_inO :
    ComputableInOWithOutput probeNext (encProd eBitProbeSt (encProd encBool encBool)) eBitProbeSt
      (fun p => ((encProd eBitProbeSt (encProd encBool encBool) p).length + 1) ^ 2)
      (fun p => (encProd eBitProbeSt (encProd encBool encBool) p).length + 1) := by
  have hs := fst eBitProbeSt (encProd encBool encBool)
  have htag := (snd eBitProbeSt (encProd encBool encBool)).fst'
  have hb := (snd eBitProbeSt (encProd encBool encBool)).snd'
  have hcnt := eBitProbeSt_inCount_inO.comp_linear hs
  have hpred := natPred.comp hcnt
  have hrem := eBitProbeSt_rem_inO.comp_linear hs
  have hbitOk := finFn_inO encBool (fun q : (Bool × Bool) × (Bool × Bool) =>
      q.1.1 && !q.1.2 && decide (q.2.1 = q.2.2))
    (((eBitProbeSt_matchOk_inO.comp_linear hs).prod (isEmptyBits_inO.comp_linear hrem)).prod
      ((headBit_inO.comp_linear hrem).prod hb))
  have hcnt1 := finFn_inO encBool (fun q : Bool × Bool => !q.1 && q.2)
    ((natIsZero.comp_linear hcnt).prod (natIsZero.comp_linear hpred))
  refine ((eBitProbeSt_mk_inO (eBitProbeSt_sim_inO.comp_linear hs)
    (eBitProbeSt_outCount_inO.comp_linear hs) (htag.ite hcnt hpred)
    (htag.ite (eBitProbeSt_inCur_inO.comp_linear hs)
      (hcnt1.ite (finFn_inO encUnary eBit hb) (eBitProbeSt_inCur_inO.comp_linear hs)))
    (htag.ite (hbitOk.ite (tailBits_inO.comp_linear hrem) (const (encMid := encBits) [])) hrem)
    (eBitProbeSt_ans_inO.comp_linear hs)
    (htag.ite hbitOk (eBitProbeSt_matchOk_inO.comp_linear hs))).of_enc_eq
    (g := probeNext) fun ⟨s, tag, b⟩ => ?_).mono 200 (fun p => ?_) fun p => ?_
  · cases tag
    · rcases hc : s.inCount with _ | _ | k <;> simp [probeNext, bitScan, hc]
    · rcases hr : s.rem with _ | ⟨b', tl⟩ <;> rcases hm : s.matchOk with _ | _ <;>
        simp [probeNext, matchBit, hr, hm]
      by_cases hb' : b' = b <;> simp [hb']
  all_goals
    have : (encNat p.1.inCount).length ≤
        (encProd eBitProbeSt (encProd encBool encBool) p).length := by enc_len [eBitProbeSt_apply]
    dsimp only [Function.comp_apply]
    split_ifs <;> nlinarith

private lemma probeStep_inO :
    ComputableInOWithOutput (fun s : BitProbeSt => stepWith s.sim.desc s.sim.cfg (probeSym s))
      eBitProbeSt (encProd eCfg eSym)
      (fun s => ((eBitProbeSt s).length + 1) ^ 3) fun s => (eBitProbeSt s).length + 1 :=
  stepCount_inO eBitProbeSt_sim_inO eBitProbeSt_inCount_inO eBitProbeSt_inCur_inO
    fun _ => by enc_len [eBitProbeSt_apply]

private lemma probePassEnd_inO :
    ComputableInOWithOutput probePassEnd eBitProbeSt eBitProbeSt
      (fun s => ((eBitProbeSt s).length + 1) ^ 3) fun s => (eBitProbeSt s).length + 1 := by
  have hcfg' := probeStep_inO.fst'
  have hsome := (ComputableInDegree.isSome encUnary).inO_one.comp_linear probeStep_inO.snd'
  have hnz := (finFn_inO encBool (!·) (of_linear (.of_isEmpty (encIn := encUnary)
    (f := fun n => decide (n = 0)) fun n => by cases n <;> simp))).comp_linear
    ((ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one.comp_linear
      probeStep_inO.snd')
  have hhit := finFn_inO encBool (fun q : Bool × Bool => q.1 && q.2)
    (eBitProbeSt_matchOk_inO.prod (isEmptyBits_inO.comp_linear eBitProbeSt_rem_inO))
  have hout' := hsome.ite (natSucc.comp eBitProbeSt_outCount_inO) eBitProbeSt_outCount_inO
  refine ((eBitProbeSt_mk_inO
    (eSimState_mk_inO (eSimState_desc_inO.comp_linear eBitProbeSt_sim_inO) hcfg') hout'
    (eCfg_inputPos_inO.comp_linear hcfg') (const (encMid := encUnary) 0)
    (hout'.of_enc_eq (g := fun s => encNat (if (stepWith s.sim.desc s.sim.cfg (probeSym s)).2.isSome
      then s.outCount + 1 else s.outCount)) (encC := encBits) fun _ => rfl)
    (hsome.ite (hhit.ite hnz eBitProbeSt_ans_inO) eBitProbeSt_ans_inO)
    (const (encMid := encBool) true)).of_enc_eq (g := probePassEnd) fun s => ?_).mono 200
    (fun s => ?_) fun s => ?_
  · simp only [probePassEnd, Function.comp_apply]
    cases (stepWith s.sim.desc s.sim.cfg (probeSym s)).2 <;> simp
  all_goals
    have : (encNat s.outCount).length ≤ (eBitProbeSt s).length := by enc_len [eBitProbeSt_apply]
    dsimp only [Function.comp_apply]
    split_ifs <;> nlinarith [Nat.pow_le_pow_right (show 1 ≤ (eBitProbeSt s).length + 1 by omega)
      (show 2 ≤ 3 by omega), Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eBitProbeSt s).length + 1)]

private lemma probeCont_inO :
    ComputableInOWithOutput probeCont eBitProbeSt encBool
      (fun s => ((eBitProbeSt s).length + 1) ^ 3) fun s => (eBitProbeSt s).length + 1 :=
  ((ComputableInDegree.isSome encUnary).inO_one.comp_linear
    (state_inO.comp_linear (eSimState_cfg_inO.comp_linear eBitProbeSt_sim_inO))).mono 1
    (fun s => by linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eBitProbeSt s).length + 1)])
    fun _ => by omega

private lemma length_outPref_le (df : Desc) (x : List ℕ) : ∀ r, (outPref df x r).length ≤ r
  | 0 => le_rfl
  | r + 1 => by
    have ih := length_outPref_le df x r
    simp only [outPref, List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, List.length_append]
    change (outPref df x r).length + _ ≤ _
    cases (Universal.step df x (Universal.run df x r)).2 <;> simp <;> omega

private lemma run_desc_inputPos_le {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (w : List Bool) (r : ℕ) :
    (Universal.run (desc eS eBit tm) (w.map eBit) r).inputPos ≤ r + 1 := by
  have h := congrArg (fun c => (c.inputPos : ℕ)) (toCfg_iterate eS eBit tm w r).1
  have hp : ((stepOut (desc eS eBit tm) (w.map eBit))^[r] (init (desc eS eBit tm), [])).1.inputPos ≤
      w.length + 1 := by simpa [List.length_map] using (toCfg_iterate eS eBit tm w r).2.inputPos_le
  simp only [Cfg.map, SCfg.toCfg, List.length_map, Fin.val_cast] at h
  have hle := tm.inputPos_runFrom_le (tm.initCfg w) r
  have h1 : ((tm.initCfg w).inputPos : ℕ) = 1 := by
    simp [MultiTapeNTM.initCfg, Cfg.init, Nat.mod_eq_of_lt]
  change ((stepOut (desc eS eBit tm) (w.map eBit))^[r] (init (desc eS eBit tm), [])).1.inputPos ≤ _
  omega

private lemma length_eBitProbeSt_mk_le {df : Desc} {cfg : SCfg} {oc ic cur T S : ℕ}
    {rem : List Bool} {a ok : Bool}
    (hcfg : (eCfg cfg).length ≤ (12 * descLen df + 40) * (S + Nat.size T + 1))
    (hoc : (encNat oc).length ≤ Nat.size T) (hic : (encNat ic).length ≤ Nat.size T + 1)
    (hcur : cur ≤ 1) (hrem : rem.length ≤ Nat.size T) :
    (eBitProbeSt ⟨⟨df, cfg⟩, oc, ic, cur, rem, a, ok⟩).length ≤
      (64 * descLen df + 320) * (S + Nat.size T + 1) := by
  have : (eBitProbeSt ⟨⟨df, cfg⟩, oc, ic, cur, rem, a, ok⟩).length ≤
      4 * descLen df + 2 * (eCfg cfg).length + 8 * Nat.size T + 32 := by
    enc_len [descLen, eBitProbeSt_apply, eSimState_apply] at hoc hic hcur hrem ⊢
  nlinarith

private lemma length_eBitProbeSt_le {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (w : List Bool) {T S : ℕ}
    (hs : tm.RunsInSpace w S) (idx r : ℕ) (hr : r ≤ T) (j : ℕ) :
    let df := desc eS eBit tm
    (eBitProbeSt (streamState (passState (probeInit df) probeNext probePassEnd
        (w.map (false, ·) ++ (encNat idx).map (true, ·)) r)
      probeNext (w.map (false, ·) ++ (encNat idx).map (true, ·)) j)).length ≤
      (64 * descLen df + 320) * (S + Nat.size T + 1) := by
  intro df
  rw [passState_probeInit, streamState_probeNext_split]
  have hT1 : (encNat (T + 1)).length ≤ Nat.size T + 1 :=
    (length_encNat_add_le T 1).trans_eq (by rw [encNat_apply, Nat.size_eq_bits_len])
  have hpos := (run_desc_inputPos_le eS tm w r).trans (Nat.add_le_add_right hr 1)
  have hcfg : (eCfg (Universal.run df (w.map eBit) r)).length ≤
      (12 * descLen df + 40) * (S + Nat.size T + 1) := by
    have h1 := length_eCfg_set_inputPos_le_space df (w.map eBit) r _ T hpos
    have := (simSpace_desc eS eBit tm w r).trans_le (RunsInSpace.space_le hs r)
    have : df.tapes ≤ descLen df := by enc_len [descLen, eDesc_apply]
    simp only [cfgSpaceBound] at h1
    nlinarith
  have houtL : (encNat (outPref df (w.map eBit) r).length).length ≤ Nat.size T := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size ((length_outPref_le df (w.map eBit) r).trans hr)
  have hsc (l : List Bool) := bitScan_le l (Universal.run df (w.map eBit) r).inputPos 0 (by omega)
  split_ifs <;> exact length_eBitProbeSt_mk_le hcfg houtL
    ((length_encNat_mono ((hsc _).1.trans hpos)).trans hT1) (hsc _).2
    (by first | exact houtL | exact (matchBit_le _ _ _).trans houtL)

private lemma mul_100_le {c a R S : ℕ} (ha : a ≤ 100) :
    c * (a * (R * S)) ≤ 100 * (c + 1) * R * S :=
  (show c * (a * (R * S)) = c * a * (R * S) by ring).trans_le <|
    (Nat.mul_le_mul_right (R * S) (by nlinarith : c * a ≤ 100 * (c + 1))).trans_eq (by ring)

private lemma probe_time_arith (c K T N M u E L : ℕ) (hu : u ≤ T + 1) (hE : E ≤ L)
    (hL : L ≤ K * M) (hM : 1 ≤ M) :
    c * (N + E + u * (N + (N + 1) * (40 * (L + 1) ^ 3 + L + 1))) ≤
      100 * (c + 1) * (K + 1) ^ 3 * ((T + 1) * (N + 1) ^ 2 * M ^ 3 + 1) := by
  set Q := (K + 1) ^ 3 * M ^ 3
  set P := (T + 1) * (N + 1) ^ 2 * M ^ 3
  have hL3 : (L + 1) ^ 3 ≤ Q :=
    (Nat.pow_le_pow_left (by nlinarith : L + 1 ≤ (K + 1) * M) 3).trans_eq (Nat.mul_pow ..)
  have hL1 : L + 1 ≤ Q := (Nat.le_self_pow (by norm_num) _).trans hL3
  have hN2 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h6 : N + (N + 1) * (40 * (L + 1) ^ 3 + L + 1) ≤ 42 * ((N + 1) ^ 2 * Q) := by
    have : 1 ≤ Q := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hM)
    nlinarith [Nat.mul_le_mul hN2 (show 40 * (L + 1) ^ 3 + L + 1 ≤ 41 * Q by linarith)]
  have h7 : u * (N + (N + 1) * (40 * (L + 1) ^ 3 + L + 1)) ≤ 42 * ((K + 1) ^ 3 * P) :=
    (Nat.mul_le_mul hu h6).trans_eq (by dsimp only [Q, P]; ring)
  have hN : N ≤ (K + 1) ^ 3 * P := by
    have : 1 ≤ (T + 1) * M ^ 3 := Nat.mul_pos (Nat.succ_pos T) (Nat.pow_pos hM)
    have : (N + 1) ^ 2 ≤ P := by dsimp only [P]; nlinarith
    nlinarith [Nat.one_le_pow 3 (K + 1) (by omega)]
  have hEl : E ≤ (K + 1) ^ 3 * P := (show E ≤ Q by linarith).trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos T) (Nat.pow_pos (by omega)))))
  exact (Nat.mul_le_mul_left c (by linarith [Nat.mul_le_mul_left ((K + 1) ^ 3) (Nat.le_succ P)] :
    N + E + u * (N + (N + 1) * (40 * (L + 1) ^ 3 + L + 1)) ≤
      44 * ((K + 1) ^ 3 * (P + 1)))).trans (mul_100_le (by omega))

private lemma probe_space_arith (c K M E L : ℕ) (hE : E ≤ L) (hL : L ≤ K * M) (hM : 1 ≤ M) :
    c * (0 + E + 20 * (L + 1) + L + 1) ≤ 100 * (c + 1) * (K + 1) ^ 3 * (M + 1) := by
  have hLp : L + 1 ≤ (K + 1) ^ 3 * (M + 1) :=
    (by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) (K + 1)] : L + 1 ≤ (K + 1) ^ 3 * M).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ M))
  exact (Nat.mul_le_mul_left c (by linarith : 0 + E + 20 * (L + 1) + L + 1 ≤
    23 * ((K + 1) ^ 3 * (M + 1)))).trans (mul_100_le (by omega))

private lemma probeNext_bounds (s : BitProbeSt) (e : Bool × Bool) {B : ℕ}
    (hs : (eBitProbeSt s).length ≤ B) :
    ((encProd eBitProbeSt (encProd encBool encBool) (s, e)).length + 1) ^ 2 ≤ 40 * (B + 1) ^ 3 ∧
      (encProd eBitProbeSt (encProd encBool encBool) (s, e)).length + 1 ≤ 20 * (B + 1) := by
  set n := (encProd eBitProbeSt (encProd encBool encBool) (s, e)).length
  have h2 : n ≤ 2 * B + 5 := by enc_len [n]
  have hsq := Nat.pow_le_pow_left (show n + 1 ≤ 6 * (B + 1) by omega) 2
  exact ⟨by nlinarith [hsq, Nat.pow_le_pow_right (show 1 ≤ B + 1 by omega) (show 2 ≤ 3 by omega)],
    by omega⟩

private lemma probeEnd_t_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    a + (a + 1) ^ 3 + (b + 1) ^ 3 ≤ 40 * (B + 1) ^ 3 := by
  linarith [Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) 3,
    Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 3,
    Nat.le_self_pow (by norm_num : 3 ≠ 0) (B + 1)]

/-- **Single-bit output extraction for multi-tape transducers.** Given a transducer computing `f`
in time `T` and work space `S`, deciding bit `i` of `encOut (f a)` from `(a, i)` (encoded by
`encProd encIn encNat`) takes work space `O(S a + Nat.size (T a) + 1)` without storing
`encOut (f a)` or copying `i`. -/
public theorem ComputableInTimeAndSpace.outputBit {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {T S : α → ℕ}
    (hf : ComputableInTimeAndSpace f encIn encOut T S) :
    ComputableInOWithOutput (fun p : α × ℕ => (encOut (f p.1)).getD p.2 false)
      (encProd encIn encNat) encBool
      (fun p => (T p.1 + 1) * ((encProd encIn encNat p).length + 1) ^ 2 *
        (S p.1 + Nat.size (T p.1) + 1) ^ 3)
      (fun p => S p.1 + Nat.size (T p.1) + 1) := by
  obtain ⟨k, State, _, tm, htm⟩ := hf
  let := Fintype.ofFinite State
  obtain ⟨eS, heS⟩ := Countable.exists_injective_nat State
  set df := desc ⟨eS, heS⟩ eBit tm
  choose u hu_le hu using fun a => exists_haltsAt_of_runsInTime (htm a).2.1
  have hsub (a : α) : u a - 1 + 1 = u a := Nat.sub_add_cancel (haltsAt_pos (hu a))
  have hle {a i : ℕ} (hi : i ≤ a - 1) : i ≤ a := hi.trans (Nat.sub_le _ _)
  have hlt {a i : ℕ} (ha : 0 < a) (hi : i ≤ a - 1) : i + 1 ≤ a := by omega
  set K := 64 * descLen df + 320
  let L : α × ℕ → ℕ := fun p => K * (S p.1 + Nat.size (T p.1) + 1)
  have hS_bd (p : α × ℕ) {i : ℕ} (hi : i ≤ u p.1) (j : ℕ) :
      (eBitProbeSt (streamState (passState (probeInit df) probeNext probePassEnd
        (pairTr.events (encProd encIn encNat p)) i) probeNext
        (pairTr.events (encProd encIn encNat p)) j)).length ≤ L p := by
    rw [encProd_apply, pairTr_events]
    exact length_eBitProbeSt_le ⟨eS, heS⟩ tm (encIn p.1) (htm p.1).2.2 p.2 i
      (hi.trans (hu_le p.1)) j
  have hPass (p : α × ℕ) {i : ℕ} (hi : i ≤ u p.1) :
      (eBitProbeSt (passState (probeInit df) probeNext probePassEnd
        (pairTr.events (encProd encIn encNat p)) i)).length ≤ L p := hS_bd p hi 0
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.multiPassFold_translate pairTr
    (encQ := encSilentOption encBool) (encE := encProd encBool encBool) (encS := eBitProbeSt)
    (encE' := encBits) (encF := encBool) (encIn := encProd encIn encNat) (encOut := encBool)
    (constZero (probeInit df)) probeNext_inO (const (encMid := encBits) ([] : List Bool))
    probePassEnd_inO probeCont_inO eBitProbeSt_ans_inO
    (g := fun p => (encOut (f p.1)).getD p.2 false) (passes := fun p => u p.1 - 1)
    (tMax := fun p => 40 * (L p + 1) ^ 3) (sMax := fun p => 20 * (L p + 1)) (lMax := L)
    (fun p i hi => by
      rw [encProd_apply, pairTr_events, passState_probeInit, probeCont, Bool.eq_iff_iff,
        Option.isSome_iff_ne_none, ne_eq, run_desc_halted ⟨eS, heS⟩ tm (encIn p.1) (hu p.1),
        decide_eq_true_iff]
      have := hsub p.1
      omega)
    (fun p => by
      rw [show ((List.range (u p.1 - 1 + 1)).map fun _ => encBits []).flatten = [] by simp,
        List.nil_append, encProd_apply, pairTr_events, hsub p.1, passState_probeInit]
      have hout : outPref df ((encIn p.1).map eBit) (u p.1) = (encOut (f p.1)).map eBit :=
        (congrArg Prod.fst (simulate_eq df _ (u p.1))).symm.trans
          (simulate_desc_output ⟨eS, heS⟩ tm (encIn p.1) (htm p.1).1 (hu p.1))
      have hid : (fun n => decide (n ≠ 0)) ∘ eBit = id := funext fun b => by cases b <;> rfl
      simp only [hout, List.map_map, hid, List.map_id])
    (fun p _ hi j _ => (probeNext_bounds _ _ (hS_bd p (hle hi) j)).1)
    (fun p _ hi j _ => (probeNext_bounds _ _ (hS_bd p (hle hi) j)).2)
    (fun p _ hi => probeEnd_t_le (hS_bd p (hle hi) _) (hPass p (hlt (haltsAt_pos (hu p.1)) hi)))
    (fun p _ hi => by
      linarith [hS_bd p (hle hi) (pairTr.events (encProd encIn encNat p)).length,
        hPass p (hlt (haltsAt_pos (hu p.1)) hi)])
    (fun p _ hi j _ => hS_bd p (hle hi) j)
    (fun p => hPass p (hsub p.1).le)
  refine ComputableInOWithOutput.of_bounds hc (100 * (c + 1) * (K + 1) ^ 3)
    (fun p => probe_time_arith c K (T p.1) (encProd encIn encNat p).length
      (S p.1 + Nat.size (T p.1) + 1) (u p.1 - 1 + 1) _ (L p)
      ((hsub p.1).le.trans ((hu_le p.1).trans (Nat.le_succ _)))
      (hPass p (hsub p.1).le) le_rfl (by omega))
    (fun p => probe_space_arith c K (S p.1 + Nat.size (T p.1) + 1) _ (L p)
      (hPass p (hsub p.1).le) le_rfl (by omega))
    fun _ => (show (encBool _).length = 1 by simp [encBool_apply]).trans_le
      (Nat.mul_pos (by positivity) (Nat.succ_pos _))

end Turing.MultiTapeTM
