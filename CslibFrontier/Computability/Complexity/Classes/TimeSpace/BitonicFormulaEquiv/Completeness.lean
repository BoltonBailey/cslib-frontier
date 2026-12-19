/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Gadgets
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.SortNet
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Completeness of the Bitonic-trace 3-CNF encoding

Constructs the canonical truth assignment from a valid `BitonicTraceWitness` and
`InputSortValid` witness and proves `satisfiable_of_witness`.
-/

namespace Cslib.Complexity.TimeSpace.BitonicEquiv

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity
open Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Part 1: Inverse coordinate decoding and auxiliary block evaluators -/

private def decodeRaw (tbl : LinTable) (n raw : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let sub := raw % tbl.rSub n
  let q1 := raw / tbl.rSub n
  let lay := q1 % tbl.rLay n
  let q2 := q1 / tbl.rLay n
  let tape := q2 % tbl.rTape
  let q3 := q2 / tbl.rTape
  (q3 / rBlk, q3 % rBlk, tape, lay, sub)

private theorem decodeRaw_rawVar (tbl : LinTable) (n : ℕ) {wire blk tape lay sub : ℕ}
    (hb : blk < rBlk) (ht : tape < tbl.rTape) (hl : lay < tbl.rLay n) (hs : sub < tbl.rSub n) :
    decodeRaw tbl n (tbl.rawVar n wire blk tape lay sub) = (wire, blk, tape, lay, sub) := by
  dsimp only [decodeRaw, rawVar]
  rw [Nat.mul_add_mod_of_lt hs, Nat.mul_add_div_of_lt _ hs, Nat.mul_add_mod_of_lt hl,
    Nat.mul_add_div_of_lt _ hl, Nat.mul_add_mod_of_lt ht, Nat.mul_add_div_of_lt _ ht,
    Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt _ hb]

private def blk5Val (n v vN d l s : ℕ) : Bool :=
  match l with
  | 0 => prefZero v s
  | 1 => prefEq v (n + 1) s
  | 2 => incCarry v s
  | 3 => v.testBit s ^^ incCarry v s
  | 4 => incCarry vN s
  | 5 => vN.testBit s ^^ incCarry vN s
  | _ =>
    match s with
    | 0 => ((d == 1) || ((d == 0) && decide (v = 0))) || ((d == 2) && decide (v = n + 1))
    | 1 => (d == 2) && !decide (v = n + 1)
    | 2 => (d == 0) && !decide (v = 0)
    | 3 => (d == 0) && decide (v = 0)
    | 4 => (d == 2) && decide (v = n + 1)
    | _ => (d == 1) || ((d == 0) && decide (v = 0))

private def blk7Val (v vN l s : ℕ) : Bool :=
  match l with
  | 0 => incCarry v s
  | 1 => v.testBit s ^^ incCarry v s
  | 2 => incCarry vN s
  | _ => vN.testBit s ^^ incCarry vN s

/-! ### Part 2: Bundled witness assignment and block-access lemmas -/

private structure WitnessCtx (k : ℕ) (State : Type*) [DecidableEq State] where
  ctx : EquivCtx k State
  w : BitonicTraceWitness ctx.ntm ctx.x (ctx.tbl.m ctx.x.length)
  inLayer :
    Fin (numBitonicLayers (ctx.tbl.m ctx.x.length + 1) + 1) →
      Fin (2 ^ (ctx.tbl.m ctx.x.length + 1)) → TapeRec (ctx.tbl.m ctx.x.length + 1)

section Witness

variable {k : ℕ} {State : Type*} [DecidableEq State] (W : WitnessCtx k State)
include W

local notation "nW" => W.ctx.x.length
local notation "mW" => W.ctx.tbl.m W.ctx.x.length
local notation "vW" => W.ctx.tbl.varIdx W.ctx.x.length

private noncomputable def WitnessCtx.coord (wire blk tape lay sub : ℕ) : Bool :=
  match blk with
  | 0 => if ht : wire < 2 ^ mW then decide (sub = (W.ctx.e (W.w.trans ⟨wire, ht⟩)).val) else false
  | 1 => if ht : wire < 2 ^ mW then decide ((W.ctx.e (W.w.trans ⟨wire, ht⟩)).val ≤ sub) else false
  | 2 => if ht : wire < 2 ^ mW then decide (sub = (W.w.outV ⟨wire, ht⟩).val) else false
  | 3 => if ht : wire < 2 ^ mW then (W.w.inPos ⟨wire, ht⟩).val.testBit sub else false
  | 4 =>
    if ht : wire < 2 ^ mW then
      if sub < 3 then decide (signCode (W.w.trans ⟨wire, ht⟩).action.inputTape = sub)
      else if sub = 3 then (optBoolBits (W.w.trans ⟨wire, ht⟩).inSym).1
      else (optBoolBits (W.w.trans ⟨wire, ht⟩).inSym).2
    else false
  | 5 =>
    if ht : wire < 2 ^ mW then
      let v := (W.w.inPos ⟨wire, ht⟩).val
      let vN := if ht1 : wire + 1 < 2 ^ mW then (W.w.inPos ⟨wire + 1, ht1⟩).val else 0
      blk5Val (nW) v vN (signCode (W.w.trans ⟨wire, ht⟩).action.inputTape) lay sub
    else false
  | 6 =>
    if hj : tape < k then
      if ht : wire < 2 ^ mW then
        if lay = 0 then (W.w.workPos ⟨tape, hj⟩ ⟨wire, ht⟩).val.testBit sub
        else decide (signCode ((W.w.trans ⟨wire, ht⟩).action.workTapes ⟨tape, hj⟩).2 = sub)
      else false
    else false
  | 7 =>
    if hj : tape < k then
      if ht : wire < 2 ^ mW then
        let v := (W.w.workPos ⟨tape, hj⟩ ⟨wire, ht⟩).val
        let vN :=
          if ht1 : wire + 1 < 2 ^ mW then (W.w.workPos ⟨tape, hj⟩ ⟨wire + 1, ht1⟩).val else 0
        blk7Val v vN lay sub
      else false
    else false
  | _ =>
    if hj : tape < k then sortAuxVal (W.w.sortLayer ⟨tape, hj⟩) blk wire lay sub
    else sortAuxVal W.inLayer blk wire lay sub

private theorem WitnessCtx.coord_ge8 {blk : ℕ} (h8 : 8 ≤ blk) (wire tape lay sub : ℕ) :
    W.coord wire blk tape lay sub =
      if hj : tape < k then sortAuxVal (W.w.sortLayer ⟨tape, hj⟩) blk wire lay sub
      else sortAuxVal W.inLayer blk wire lay sub := by
  match blk, h8 with
  | _ + 8, _ => rfl

private noncomputable def WitnessCtx.assign (v : ℕ) : Bool :=
  let (wire, blk, tape, lay, sub) := decodeRaw W.ctx.tbl (nW) (v - W.ctx.tbl.padVar (nW))
  W.coord wire blk tape lay sub

private theorem WitnessCtx.assign_varIdx (wire blk tape lay sub : ℕ)
    (hb : blk < rBlk) (ht : tape < W.ctx.tbl.rTape)
    (hl : lay < W.ctx.tbl.rLay (nW)) (hs : sub < W.ctx.tbl.rSub (nW)) :
    W.assign (vW wire blk tape lay sub) = W.coord wire blk tape lay sub := by
  dsimp only [WitnessCtx.assign, varIdx, padVar]
  rw [Nat.add_sub_cancel_left, decodeRaw_rawVar W.ctx.tbl (nW) hb ht hl hs]

private theorem WitnessCtx.wa_small (wire blk tape lay sub : ℕ)
    (hb : blk < 16 := by omega) (ht : tape ≤ k := by omega)
    (hl : lay < 8 := by omega) (hs : sub < 6 * mW + W.ctx.N + 24 := by omega) :
    W.assign (vW wire blk tape lay sub) = W.coord wire blk tape lay sub :=
  W.assign_varIdx wire blk tape lay sub hb (Nat.lt_succ_of_le ht)
    (rLay_lt_of_lt_eight _ _ lay hl) (by
      dsimp only [rSub]
      rw [ofNTM_numTr]
      omega)

private theorem WitnessCtx.wa_blk0 {t a : ℕ} (ht : t < 2 ^ mW) (ha : a < W.ctx.N) :
    W.assign (vW t 0 0 0 a) = decide (a = (W.ctx.e (W.w.trans ⟨t, ht⟩)).val) := by
  simpa only [WitnessCtx.coord, ht, ↓reduceDIte] using W.wa_small t 0 0 0 a

private theorem WitnessCtx.wa_blk3 {t b : ℕ} (ht : t < 2 ^ mW) (hb : b < mW + 1) :
    W.assign (vW t 3 0 0 b) = (W.w.inPos ⟨t, ht⟩).val.testBit b := by
  simpa only [WitnessCtx.coord, ht, ↓reduceDIte] using W.wa_small t 3 0 0 b

private theorem WitnessCtx.wa_blk4 {t s : ℕ} (ht : t < 2 ^ mW) (hs : s < 5 := by omega) :
    W.assign (vW t 4 0 0 s) =
      (if s < 3 then decide (signCode (W.w.trans ⟨t, ht⟩).action.inputTape = s)
       else if s = 3 then (optBoolBits (W.w.trans ⟨t, ht⟩).inSym).1
       else (optBoolBits (W.w.trans ⟨t, ht⟩).inSym).2) := by
  simpa only [WitnessCtx.coord, ht, ↓reduceDIte] using W.wa_small t 4 0 0 s

private theorem WitnessCtx.wa_blk5 {t l s : ℕ} (ht : t < 2 ^ mW)
    (hl : l < 7 := by omega) (hs : s < mW + 7 := by omega) :
    W.assign (vW t 5 0 l s) =
      blk5Val nW (W.w.inPos ⟨t, ht⟩).val
        (if ht1 : t + 1 < 2 ^ mW then (W.w.inPos ⟨t + 1, ht1⟩).val else 0)
        (signCode (W.w.trans ⟨t, ht⟩).action.inputTape) l s := by
  simpa only [WitnessCtx.coord, ht, ↓reduceDIte] using W.wa_small t 5 0 l s

private theorem WitnessCtx.wa_blk6 {t j l s : ℕ} (hj : j < k) (ht : t < 2 ^ mW)
    (hl : l < 2 := by omega) (hs : s < mW + 3 := by omega) :
    W.assign (vW t 6 j l s) =
      (if l = 0 then (W.w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val.testBit s
       else decide (signCode ((W.w.trans ⟨t, ht⟩).action.workTapes ⟨j, hj⟩).2 = s)) := by
  simpa only [WitnessCtx.coord, hj, ht, ↓reduceDIte] using W.wa_small t 6 j l s

private theorem WitnessCtx.wa_blk8_in {wi s : ℕ}
    (hwi : wi < 2 ^ (mW + 1)) (hs : s < 2 * (mW + 1) + 5 := by omega) :
    W.assign (vW wi 8 k 0 s) = recBit (W.inLayer 0 ⟨wi, hwi⟩) s := by
  simpa only [WitnessCtx.coord, sortAuxVal, lt_irrefl, Nat.zero_lt_succ, hwi, ↓reduceDIte,
    Fin.mk_zero] using W.wa_small wi 8 k 0 s

/-! ### Part 3: Sub-block completeness (`blk0Cl`–`blk4Cl` and `sortAux`) -/

private theorem WitnessCtx.symm_eq_trans {u : Fin (2 ^ mW)} {a : ℕ}
    (ha : a < W.ctx.N) (heq : a = (W.ctx.e (W.w.trans u)).val) :
    W.ctx.e.symm ⟨a, ha⟩ = W.w.trans u := by
  rw [show (⟨a, ha⟩ : Fin W.ctx.N) = W.ctx.e (W.w.trans u) from Fin.ext heq,
    Equiv.symm_apply_apply]

private theorem WitnessCtx.blk0Cl_complete (hv : W.w.Valid (W.ctx.tbl.one_le_m (nW))) (idx : ℕ) :
    (W.ctx.tbl.blk0Cl (nW) idx).eval W.assign = true := by
  dsimp only [blk0Cl]
  rw [ofNTM_numTr]
  set t := idx / W.ctx.tbl.blk0PerStep
  set r := idx % W.ctx.tbl.blk0PerStep
  refine eval_ite_taut fun ht => ?_
  have h2m_pos := Nat.two_pow_pos (mW)
  have hlast (htl : t + 1 = 2 ^ mW) :
      (⟨t, ht⟩ : Fin (2 ^ mW)) = ⟨2 ^ mW - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ :=
    Fin.ext (Nat.eq_sub_of_add_eq htl)
  have hblk2 (u : ℕ) (hu : u < 2 ^ mW) (v : ℕ) (hv3 : v < 3) :
      W.assign (vW u 2 0 0 v) = decide (v = (W.w.outV ⟨u, hu⟩).val) := by
    simpa only [WitnessCtx.coord, hu, ↓reduceDIte] using W.wa_small u 2 0 0 v
  have hfalse_of {P : Prop} [Decidable P] {look : Bool} (hP : P) (hget : look = decide P)
      (hnok : look = false) : False :=
    Bool.noConfusion ((decide_eq_true hP).symm.trans (hget.symm.trans hnok))
  refine ite_eval_of (fun hr1 => ?_) fun _ =>
    ite_eval_of (fun hr2 => eval_ite_taut fun hc2 => ?_) fun _ =>
    ite_eval_of (fun hr3 => eval_ite_taut fun hc3 => ?_) fun _ =>
    ite_eval_of (fun hr4 => eval_ite_taut fun hc4 => ?_) fun _ =>
    ite_eval_of (fun hr5 => ?_) fun _ => eval_ite_taut fun hc6 => ?_
  · exact (W.ctx.tbl.oneHotCl_eval_iff nW t 0 1 W.ctx.N W.ctx.one_le_N W.assign).2
      ⟨W.ctx.e (W.w.trans ⟨t, ht⟩), fun _ ha => W.wa_blk0 ht ha, fun a ha => by
        simpa only [WitnessCtx.coord, ht, ↓reduceDIte] using W.wa_small t 1 0 0 a⟩
      (r / 5) (Nat.div_lt_of_lt_mul (by omega)) (r % 5) (Nat.mod_lt _ (by omega))
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
    rw [unitCl_eval_iff, W.wa_blk0 ht (by omega), decide_eq_false]
    exact fun heq => hfalse_of ((Fin.ext hc2.1 : (⟨t, ht⟩ : Fin _) = ⟨0, h2m_pos⟩) ▸ hv.init_state)
      (W.symm_eq_trans (by omega) heq ▸ W.ctx.initOk_getD (by omega)) hc2.2
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc3
    rw [unitCl_eval_iff, W.wa_blk0 ht (by omega), decide_eq_false]
    exact fun heq => hfalse_of (hlast hc3.1 ▸ hv.accept_state)
      (W.symm_eq_trans (by omega) heq ▸ W.ctx.acceptOk_getD (by omega)) hc3.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc4
    have ha : (r - 7 * W.ctx.N) / W.ctx.N < W.ctx.N := Nat.div_lt_of_lt_mul (by omega)
    have hb : (r - 7 * W.ctx.N) % W.ctx.N < W.ctx.N := Nat.mod_lt _ W.ctx.one_le_N
    rw [binCl_eval_iff, W.wa_blk0 ht ha, W.wa_blk0 hc4.1 hb]
    simp only [decide_eq_false_iff_not, or_iff_not_imp_left, not_not]
    intro hae hbe
    exact hfalse_of (hv.step_state t hc4.1)
      (by simpa only [W.symm_eq_trans ha hae, W.symm_eq_trans hb hbe] using
        W.ctx.stepStateOk_getD ha hb) hc4.2
  · exact (blk0OutVCl_eval_iff W.ctx.tbl nW t W.assign).2 ⟨W.w.outV ⟨t, ht⟩, hblk2 t ht,
      fun ht0 => (Fin.ext ht0 : (⟨t, ht⟩ : Fin _) = ⟨0, h2m_pos⟩) ▸ hv.init_outV,
      fun htl => hlast htl ▸ hv.accept_outV⟩ _ (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc6
    obtain ⟨⟨ht1, hv3⟩, hnok⟩ := hc6
    set q := r - (7 * W.ctx.N + W.ctx.N * W.ctx.N + 6)
    have hv' : q % 3 < 3 := Nat.mod_lt _ (by omega)
    have ha : q / 3 % W.ctx.N < W.ctx.N := Nat.mod_lt _ W.ctx.one_le_N
    rw [triCl_eval_iff, hblk2 t ht _ hv3, W.wa_blk0 ht ha, hblk2 (t + 1) ht1 _ hv']
    simp only [decide_eq_false_iff_not, or_iff_not_imp_left, not_not]
    intro hve hae hv'e
    exact hfalse_of (hv.step_outV t ht1)
      (by simpa only [W.symm_eq_trans ha hae,
        show (⟨q / 3 / W.ctx.N, hv3⟩ : Fin 3) = W.w.outV ⟨t, ht⟩ from Fin.ext hve,
        show (⟨q % 3, hv'⟩ : Fin 3) = W.w.outV ⟨t + 1, ht1⟩ from Fin.ext hv'e] using
        W.ctx.outStepOk_getD hv3 ha hv') hnok

private theorem WitnessCtx.blk1_bit_complete (hv : W.w.Valid (W.ctx.tbl.one_le_m (nW)))
    {t : ℕ} (ht : t < 2 ^ mW) (b c : ℕ) (hc : c < 28) :
    (W.ctx.tbl.blk1BitCl (nW) t b c).eval W.assign = true := by
  by_cases hb : b < mW + 1
  · set v := (W.w.inPos ⟨t, ht⟩).val
    set vN := if ht1 : t + 1 < 2 ^ mW then (W.w.inPos ⟨t + 1, ht1⟩).val else 0
    set d := signCode (W.w.trans ⟨t, ht⟩).action.inputTape
    have h5 (l s : ℕ) (hl : l < 7 := by omega) (hs : s < mW + 7 := by omega) := W.wa_blk5 ht hl hs
    refine (blk1BitCl_eval_iff W.ctx.tbl nW t b hb W.assign).2 ⟨fun ht0 => ?_,
      by simp only [h5 0 b, h5 0 (b + 1), W.wa_blk3 ht hb, blk5Val, prefZero],
      by simp only [h5 1 b, h5 1 (b + 1), W.wa_blk3 ht hb, blk5Val, prefEq],
      fun ht1 c' _ => ?_⟩ c hc
    · have hv1 : (W.w.inPos ⟨t, ht⟩).val = 1 := (congrArg (fun i => (W.w.inPos i).val)
        (Fin.ext ht0 : (⟨t, ht⟩ : Fin _) = ⟨0, Nat.two_pow_pos _⟩)).trans
        (congrArg Fin.val hv.init_inPos)
      rw [W.wa_blk3 ht hb, hv1]
      cases b <;> simp [Nat.testBit_succ]
    · have hvN_eq : vN = (W.w.inPos ⟨t + 1, ht1⟩).val := dite_eq_left ht1
      have hmv : vN = if d = 0 then (if v = 0 then 0 else v - 1)
          else if d = 1 then v else (if v = nW + 1 then nW + 1 else v + 1) :=
        (hvN_eq.trans (congrArg Fin.val (hv.step_inPos t ht1))).trans (moveInputPos_val_cases _ _)
      exact headStep_clauses_complete W.ctx.tbl nW b c' W.assign v vN
        _ _ _ _ _ _ _ _ _ _ _ (W.wa_blk3 ht hb) ((W.wa_blk3 ht1 hb).trans (by rw [hvN_eq]))
        (h5 2 b) (h5 2 (b + 1)) (h5 3 b) (h5 4 b) (h5 4 (b + 1)) (h5 5 b)
        (fun hg => by
          simp only [h5 6 0, blk5Val, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hg
          rw [hmv]
          rcases hg with (hd1 | ⟨hd0, hv0⟩) | ⟨hd2, hvm⟩ <;> simp [v, d, *])
        (fun hg => by
          simp only [h5 6 1, blk5Val, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hg
          simp [hmv, v, d, hg.1, hg.2])
        (fun hg => by
          simp only [h5 6 2, blk5Val, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hg
          simp only [hmv, v, d, hg.1, ↓reduceIte, hg.2]
          omega)
  · simpa only [blk1BitCl, ite_eq_right hb] using W.ctx.tbl.tautCl_eval (nW) W.assign

private theorem WitnessCtx.blk1Cl_complete (hv : W.w.Valid (W.ctx.tbl.one_le_m (nW))) (idx : ℕ) :
    (W.ctx.tbl.blk1Cl (nW) idx).eval W.assign = true := by
  have hnx : nW + 2 ≤ 2 ^ mW := W.ctx.tbl.n_add_two_le_two_pow_m (nW)
  have hpow : 2 ^ (mW + 1) = 2 ^ mW * 2 := pow_succ 2 (mW)
  dsimp only [blk1Cl]
  rw [ofNTM_numTr]
  set t := idx / W.ctx.tbl.blk1PerStep (nW)
  set r := idx % W.ctx.tbl.blk1PerStep (nW)
  refine eval_ite_taut fun ht => ?_
  set v := (W.w.inPos ⟨t, ht⟩).val
  set d := signCode (W.w.trans ⟨t, ht⟩).action.inputTape
  have hv_lt : v < 2 ^ (mW + 1) := lt_of_lt_of_le (W.w.inPos ⟨t, ht⟩).isLt (by omega)
  have h5 (l s : ℕ) (hl : l < 7 := by omega) (hs : s < mW + 7 := by omega) := W.wa_blk5 ht hl hs
  refine ite_eval_of (fun hr1 => ?_) fun _ => ite_eval_of (fun hr2 => ?_) fun _ =>
    ite_eval_of (fun hr3 => ?_) fun _ => ite_eval_of (fun hr4 => ?_) fun _ =>
      W.blk1_bit_complete hv ht _ _ (Nat.mod_lt _ (by omega))
  · have ha : r / 3 < W.ctx.N := Nat.div_lt_of_lt_mul (by omega)
    exact eval_binCl_tr_lookup W.ctx.e ha
      (fun tr => decide (signCode tr.action.inputTape = r % 3)) (W.wa_blk0 ht ha)
      ((W.wa_blk4 ht).trans (ite_eq_left (Nat.mod_lt _ (by omega))))
      (W.ctx.inDirOk_getD ha (Nat.mod_lt _ (by omega)))
  · exact eval_binCl_tr_lookup W.ctx.e (by omega) (fun tr => (optBoolBits tr.inSym).1)
      (W.wa_blk0 ht (by omega)) ((W.wa_blk4 ht).trans (by simp))
      (W.ctx.inRead_getD (by omega)).1
  · exact eval_binCl_tr_lookup W.ctx.e (by omega) (fun tr => (optBoolBits tr.inSym).2)
      (W.wa_blk0 ht (by omega)) ((W.wa_blk4 ht).trans (by simp))
      (W.ctx.inRead_getD (by omega)).2
  · have h4d (s : ℕ) (hs : s < 3 := by omega) : W.assign (vW t 4 0 0 s) = (d == s) :=
      (W.wa_blk4 ht).trans ((ite_eq_left hs).trans (by by_cases h : d = s <;> simp [d, h]))
    have hinZ : W.assign (vW t 5 0 0 (mW + 1)) = decide (v = 0) :=
      (h5 0 (mW + 1)).trans (prefZero_eq hv_lt)
    have hinM : W.assign (vW t 5 0 1 (mW + 1)) = decide (v = nW + 1) :=
      (h5 1 (mW + 1)).trans (prefEq_eq hv_lt (by omega))
    have hcarry (p : Fin (2 ^ mW)) : incCarry (W.w.inPos p).val (mW + 1) = false :=
      (incCarry_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (W.w.inPos p).isLt 1) (by omega))).1
    refine (blk1CtrlCl_eval_iff W.ctx.tbl nW t W.assign).2
      ⟨h5 0 0, h5 1 0, h5 2 0, h5 4 0, fun _ _ => (h5 2 (mW + 1)).trans (hcarry ⟨t, ht⟩),
       fun ht1 _ => (h5 4 (mW + 1)).trans ((congrArg (incCarry · (mW + 1)) (dite_eq_left ht1)).trans
         (hcarry ⟨t + 1, ht1⟩)),
       ?_, ?_, ?_, ?_, ?_, ?_⟩ _ (by omega) <;>
      simp only [h4d 0, h4d 1, h4d 2, hinZ, hinM,
        h5 6 0, h5 6 1, h5 6 2, h5 6 3, h5 6 4, h5 6 5, blk5Val, v, d]

private theorem WitnessCtx.blk2Cl_complete (hv : W.w.Valid (W.ctx.tbl.one_le_m (nW))) (idx : ℕ) :
    (W.ctx.tbl.blk2Cl (nW) idx).eval W.assign = true := by
  dsimp only [blk2Cl]
  rw [ofNTM_numTr, ofNTM_k]
  set jt := idx / W.ctx.tbl.blk2PerStep (nW)
  set r := idx % W.ctx.tbl.blk2PerStep (nW)
  set j := jt / 2 ^ mW
  set t := jt % 2 ^ mW
  refine eval_ite_and_taut fun hj ht => ?_
  set v := (W.w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val
  set vN := if ht1 : t + 1 < 2 ^ mW then (W.w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val else 0
  set d := signCode ((W.w.trans ⟨t, ht⟩).action.workTapes ⟨j, hj⟩).2
  have h7 (l s : ℕ) (hl : l < 4 := by omega) (hs : s < mW + 2 := by omega) :
      W.assign (vW t 7 j l s) = blk7Val v vN l s := by
    simpa only [WitnessCtx.coord, hj, ht, ↓reduceDIte, v, vN] using W.wa_small t 7 j l s
  have hstep_rel (ht1 : t + 1 < 2 ^ mW) :
      (d = 1 → vN = v) ∧
      (d = 2 → vN = v + 1 ∧ v + 1 < 2 ^ (mW + 1)) ∧
      (d = 0 → vN + 1 = v ∧ vN + 1 < 2 ^ (mW + 1)) := by
    have hvN_eq : vN = (W.w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val := dite_eq_left ht1
    have hmv := hv.step_workPos ⟨j, hj⟩ t ht1
    have hlt0 := (W.w.workPos ⟨j, hj⟩ ⟨t, ht⟩).isLt
    have hlt1 : vN < 2 ^ (mW + 1) := hvN_eq ▸ (W.w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).isLt
    rw [← hvN_eq] at hmv
    cases hdir : ((W.w.trans ⟨t, ht⟩).action.workTapes ⟨j, hj⟩).2 <;>
      simp only [d, hdir, signCode, SignType.zero_eq_zero, SignType.coe_zero, SignType.pos_eq_one,
        SignType.coe_one, SignType.neg_eq_neg_one, SignType.coe_neg_one] at hmv ⊢ <;>
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  have hd_of (s : ℕ) (hg : W.assign (vW t 6 j 1 s) = true) (hs : s < 3 := by omega) : d = s := by
    rw [W.wa_blk6 hj ht (l := 1) (s := s)] at hg
    exact of_decide_eq_true (by simpa using hg)
  refine ite_eval_of (fun hr1 => ?_) fun _ => ite_eval_of (fun hr2 => ?_) fun _ => ?_
  · have ha : r / 3 < W.ctx.N := Nat.div_lt_of_lt_mul (by omega)
    exact eval_binCl_tr_lookup W.ctx.e ha
      (fun tr => decide (signCode (tr.action.workTapes ⟨j, hj⟩).2 = r % 3)) (W.wa_blk0 ht ha)
      ((W.wa_blk6 hj ht (l := 1) (s := r % 3)).trans (ite_eq_right (by decide : (1 : ℕ) ≠ 0)))
      (W.ctx.wkDirOk_getD hj ha (Nat.mod_lt _ (by omega)))
  · exact (blk2CtrlCl_eval_iff W.ctx.tbl nW j t W.assign).2
      ⟨h7 0 0, h7 2 0,
       fun ht1 hg => (h7 0 (mW + 1)).trans (incCarry_lt ((hstep_rel ht1).2.1 (hd_of 2 hg)).2).1,
       fun ht1 hg => (h7 2 (mW + 1)).trans (incCarry_lt ((hstep_rel ht1).2.2 (hd_of 0 hg)).2).1⟩
      _ (by omega)
  · set b := (r - (3 * W.ctx.N + 4)) / 22
    by_cases hb : b < mW + 1
    · refine (blk2BitCl_eval_iff W.ctx.tbl nW j t b hb W.assign).2 ⟨fun ht0 => ?_,
        fun ht1 c _ => ?_⟩ _ (Nat.mod_lt _ (by omega))
      · have hv0 : (W.w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val = 2 ^ mW :=
          (congrArg (fun i => (W.w.workPos ⟨j, hj⟩ i).val)
            (Fin.ext ht0 : (⟨t, ht⟩ : Fin _) = ⟨0, Nat.two_pow_pos _⟩)).trans
            (hv.init_workPos ⟨j, hj⟩)
        rw [W.wa_blk6 hj ht, ite_eq_left rfl, hv0, Nat.testBit_two_pow]
        exact Bool.eq_iff_iff.2
          ((Iff.of_eq decide_eq_true_eq).trans (eq_comm.trans beq_iff_eq.symm))
      · exact headStep_clauses_complete W.ctx.tbl nW b c W.assign v vN
          _ _ _ _ _ _ _ _ _ _ _ ((W.wa_blk6 hj ht).trans (ite_eq_left rfl))
          ((W.wa_blk6 hj ht1).trans (by simp only [vN, ↓reduceIte, dite_eq_left ht1]))
          (h7 0 b) (h7 0 (b + 1)) (h7 1 b) (h7 2 b) (h7 2 (b + 1)) (h7 3 b)
          (fun hg => (hstep_rel ht1).1 (hd_of 1 hg))
          (fun hg => ((hstep_rel ht1).2.1 (hd_of 2 hg)).1)
          (fun hg => ((hstep_rel ht1).2.2 (hd_of 0 hg)).1)
    · simpa only [blk2BitCl, ite_eq_right hb] using W.ctx.tbl.tautCl_eval nW W.assign

private theorem WitnessCtx.blk3Cl_complete (hv : W.w.Valid (W.ctx.tbl.one_le_m (nW))) (idx : ℕ) :
    (W.ctx.tbl.blk3Cl (nW) idx).eval W.assign = true := by
  dsimp only [blk3Cl]
  rw [ofNTM_numTr, ofNTM_k]
  set jt := idx / W.ctx.tbl.blk3PerStep (nW)
  set r := idx % W.ctx.tbl.blk3PerStep (nW)
  set j := jt / 2 ^ mW
  set t := jt % 2 ^ mW
  refine eval_ite_and_taut fun hj ht => ?_
  have h8 (s : ℕ) (hs : s < 2 * mW + 5 := by omega) :
      W.assign (vW t 8 j 0 s) = recBit (W.w.sortLayer ⟨j, hj⟩ 0 ⟨t, ht⟩) s := by
    simpa only [WitnessCtx.coord, sortAuxVal, hj, Nat.zero_lt_succ, ht, ↓reduceDIte,
      Fin.mk_zero] using W.wa_small t 8 j 0 s
  have hlay0 := hv.layer0 ⟨j, hj⟩ ⟨t, ht⟩
  by_cases hr1 : r < 3 * (mW + 1)
  · rw [ite_eq_left hr1]
    have hb : r / 3 < mW + 1 := Nat.div_lt_of_lt_mul (by omega)
    split_ifs with hc0 hbm
    · rw [unitCl_eval_iff, h8 (r / 3), hlay0, recBit_time _ hbm]
    · exact W.ctx.tbl.tautCl_eval nW W.assign
    · have hmod : r % 3 < 3 := Nat.mod_lt _ (by omega)
      simp only [beq_iff_eq] at hc0
      have h6 := (W.wa_blk6 hj ht (l := 0) (s := r / 3)).trans (ite_eq_left rfl)
      exact (W.ctx.tbl.eqCl_eval_iff nW W.assign _ _).2
        (by rw [h8 (mW + r / 3), hlay0, recBit_pos _ hb, h6]) (r % 3 - 1) (by omega)
  · rw [ite_eq_right hr1]
    have hrmod : r < 3 * (mW + 1) + 4 * W.ctx.N :=
      Nat.mod_lt _ (Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.succ_pos _)) _)
    set q := r - 3 * (mW + 1)
    have ha : q / 4 < W.ctx.N := Nat.div_lt_of_lt_mul (by omega)
    have hlu (s : ℕ) (f : ValidTrans W.ctx.ntm → Bool) {look : Bool}
        (hrec : recBit (L := mW) (W.w.sortLayer ⟨j, hj⟩ 0 ⟨t, ht⟩) s = f (W.w.trans ⟨t, ht⟩))
        (hlook : look = f (W.ctx.e.symm ⟨q / 4, ha⟩)) (hs : s < 2 * mW + 5 := by omega) :=
      eval_binCl_tr_lookup W.ctx.e ha f (W.wa_blk0 ht ha) ((h8 s hs).trans hrec) hlook
    split_ifs
    · exact hlu (2 * mW + 1) (fun tr => (optBoolBits (tr.workSyms ⟨j, hj⟩)).1)
        (by rw [hlay0, recBit_read0]) (W.ctx.wkRead_getD hj ha).1
    · exact hlu (2 * mW + 2) (fun tr => (optBoolBits (tr.workSyms ⟨j, hj⟩)).2)
        (by rw [hlay0, recBit_read1]) (W.ctx.wkRead_getD hj ha).2
    · exact hlu (2 * mW + 3) (fun tr => (optBoolBits (tr.writtenSym ⟨j, hj⟩)).1)
        (by rw [hlay0, recBit_write0]) (W.ctx.wkWrite_getD hj ha).1
    · exact hlu (2 * mW + 4) (fun tr => (optBoolBits (tr.writtenSym ⟨j, hj⟩)).2)
        (by rw [hlay0, recBit_write1]) (W.ctx.wkWrite_getD hj ha).2

private theorem WitnessCtx.blk4Cl_complete
    (hin : InputSortValid W.ctx.x (W.ctx.tbl.n_add_two_le_two_pow_m (nW))
      W.w.inPos (fun t => (W.w.trans t).inSym) W.inLayer) (idx : ℕ) :
    (W.ctx.tbl.blk4Cl (nW) idx).eval W.assign = true := by
  have hnx : nW + 2 ≤ 2 ^ mW := W.ctx.tbl.n_add_two_le_two_pow_m (nW)
  have hpow1 : 2 ^ (mW + 1) = 2 ^ mW * 2 := pow_succ 2 (mW)
  dsimp only [blk4Cl]
  set p := idx / W.ctx.tbl.blk4PerStep (nW)
  set r := idx % W.ctx.tbl.blk4PerStep (nW)
  refine eval_ite_taut fun hp => ?_
  have hp_lt_w2 : p < 2 ^ (mW + 1) := by omega
  have h2m_p : 2 ^ mW + p < 2 ^ (mW + 1) := by omega
  have h8p (s : ℕ) (hs : s < 2 * (mW + 1) + 5 := by omega) :=
    (W.wa_blk8_in hp_lt_w2 hs).trans (congrArg (recBit · s) (hin.layer0_init ⟨p, hp⟩))
  have h8t (s : ℕ) (hs : s < 2 * (mW + 1) + 5 := by omega) :=
    (W.wa_blk8_in h2m_p hs).trans (congrArg (recBit · s) (hin.layer0_read ⟨p, hp⟩))
  by_cases hr1 : r < 5 * (mW + 2)
  · rw [ite_eq_left hr1]
    have hb : r / 5 < mW + 2 := Nat.div_lt_of_lt_mul (by omega)
    exact (blk4BitCl_eval_iff W.ctx.tbl nW p (r / 5) W.assign).2 (by
      simp only [ofNTM_k]
      exact ⟨fun hbl => by
          rw [h8p (r / 5)]
          split_ifs <;> simp [recBit_time _ hbl],
        by
          rw [h8p (mW + 1 + r / 5)]
          split_ifs <;> simp [recBit_pos _ hb],
        fun hbl => by rw [h8t (r / 5), recBit_time _ hbl],
        fun _ => by
          rw [h8t (mW + 1 + (mW + 1)), recBit_pos (L := mW + 1) _ (by omega)]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (W.w.inPos ⟨p, hp⟩).isLt (by omega)),
        fun hbl => by rw [h8t (mW + 1 + r / 5), recBit_pos _ hb, W.wa_blk3 hp hbl]⟩)
      _ (Nat.mod_lt _ (by omega))
  · rw [ite_eq_right hr1]
    have hrmod : r < 5 * (mW + 2) + 14 := Nat.mod_lt _ (Nat.succ_pos _)
    have hs43 := W.wa_blk4 hp (s := 3)
    have hs44 := W.wa_blk4 hp (s := 4)
    simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte] at hs43 hs44
    exact (blk4SymCl_eval_iff W.ctx.tbl nW p W.assign).2 (by
      simp only [ofNTM_k]
      exact ⟨by
          rw [h8p (2 * (mW + 1) + 1)]
          split_ifs <;> simp [recBit_read0, optBoolBits],
        by
          rw [h8p (2 * (mW + 1) + 2)]
          split_ifs <;> simp [recBit_read1, optBoolBits],
        fun hnp => ⟨(h8p (2 * (mW + 1) + 3)).trans ((congrArg (recBit · _)
            (dite_eq_right (Nat.not_lt.2 hnp))).trans (recBit_write0 _)),
          (h8p (2 * (mW + 1) + 4)).trans ((congrArg (recBit · _)
            (dite_eq_right (Nat.not_lt.2 hnp))).trans (recBit_write1 _))⟩,
        by rw [h8t (2 * (mW + 1) + 1), recBit_read0, hs43],
        by rw [h8t (2 * (mW + 1) + 2), recBit_read1, hs44],
        by rw [h8t (2 * (mW + 1) + 3), recBit_write0, hs43],
        by rw [h8t (2 * (mW + 1) + 4), recBit_write1, hs44]⟩) _ (by omega)

end Witness

/-- Completeness: a valid `BitonicTraceWitness` and `InputSortValid` satisfy
`ctx.tbl.formula ctx.x`. -/
public theorem satisfiable_of_witness {k : ℕ} {State : Type*} [DecidableEq State]
    (ctx : EquivCtx k State)
    (w : BitonicTraceWitness ctx.ntm ctx.x (ctx.tbl.m ctx.x.length))
    (inLayer :
      Fin (numBitonicLayers (ctx.tbl.m ctx.x.length + 1) + 1) →
        Fin (2 ^ (ctx.tbl.m ctx.x.length + 1)) → TapeRec (ctx.tbl.m ctx.x.length + 1))
    (hv : w.Valid (ctx.tbl.one_le_m ctx.x.length))
    (hin : InputSortValid ctx.x (ctx.tbl.n_add_two_le_two_pow_m ctx.x.length)
      w.inPos (fun t => (w.trans t).inSym) inLayer) :
    (ctx.tbl.formula ctx.x).Satisfiable := by
  let W : WitnessCtx k State := ⟨ctx, w, inLayer⟩
  let m := ctx.tbl.m ctx.x.length
  have hnx : ctx.x.length + 2 ≤ 2 ^ m := ctx.tbl.n_add_two_le_two_pow_m ctx.x.length
  have hwork_sort (j : ℕ) (hj : j < k) :=
    sortAux_complete ctx.tbl ctx.x.length j m W.assign (Nat.le_succ _)
      (w.sortLayer ⟨j, hj⟩) (hv.layer_step ⟨j, hj⟩) ⟨hv.sorted_first ⟨j, hj⟩, hv.sorted_adj ⟨j, hj⟩⟩
      fun blk wire lay sub h8 h16 hl hs => by
        rw [W.assign_varIdx wire blk j lay sub h16 (Nat.lt_succ_of_lt hj) hl hs,
          W.coord_ge8 h8, dite_eq_left hj]
  have hin_sort :=
    sortAux_complete ctx.tbl ctx.x.length k (m + 1) W.assign le_rfl
      inLayer hin.layer_step ⟨hin.sorted_first, hin.sorted_adj⟩
      fun blk wire lay sub h8 h16 hl hs => by
        rw [W.assign_varIdx wire blk k lay sub h16 (Nat.lt_succ_self k) hl hs,
          W.coord_ge8 h8, dite_eq_right (lt_irrefl k)]
  refine ⟨W.assign, (CNF.eval_eq_true_iff W.assign (ctx.tbl.formula ctx.x)).2 fun cl hcl => ?_⟩
  simp only [formula, List.mem_append, List.mem_map, List.mem_range] at hcl
  rcases hcl with ⟨idx, _, rfl⟩ | ⟨idx, hidx, rfl⟩
  · dsimp only [indepClauseAt]
    exact ite_eval_of (fun _ => W.blk0Cl_complete hv _) fun _ =>
      ite_eval_of (fun _ => W.blk1Cl_complete hv _) fun _ =>
      ite_eval_of (fun _ => W.blk2Cl_complete hv _) fun _ =>
      ite_eval_of (fun _ => W.blk3Cl_complete hv _) fun _ =>
      ite_eval_of (fun _ => W.blk4Cl_complete hin _) fun _ =>
      ite_eval_of (fun _ => eval_ite_taut fun hj5 => (hwork_sort _ hj5).1 _ _ _ _ _) fun _ =>
      ite_eval_of (fun _ => hin_sort.1 _ _ _ _ _) fun _ =>
      ite_eval_of (fun _ => eval_ite_taut fun hj7 => (hwork_sort _ hj7).2 _ _ _) fun _ =>
      eval_ite_taut fun _ => hin_sort.2 _ _ _
  · dsimp only [inputClauseAt]
    have hp_lt_n : idx / 2 < ctx.x.length := by omega
    have hp_lt_W : idx / 2 < 2 ^ m := by omega
    have hp_lt_w2 : idx / 2 < 2 ^ (m + 1) :=
      lt_of_lt_of_le hp_lt_W (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
    have hinit_p := hin.layer0_init ⟨idx / 2, hp_lt_W⟩
    have hwa (s : ℕ) (hs : s < 2 * (m + 1) + 5) :
        W.assign (ctx.tbl.varIdx ctx.x.length (idx / 2) 8 k 0 s) =
          recBit (inLayer 0 ⟨idx / 2, hp_lt_w2⟩) s := W.wa_blk8_in hp_lt_w2 hs
    rw [ofNTM_k, ite_eq_left hp_lt_W]
    split_ifs
    · rw [unitCl_eval_iff, hwa _ (by omega), hinit_p, dite_eq_left hp_lt_n, recBit_write0]
      cases ctx.x[idx / 2] <;> rfl
    · rw [unitCl_eval_iff, hwa _ (by omega), hinit_p, dite_eq_left hp_lt_n, recBit_write1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt_n, Option.getD_some]
      cases ctx.x[idx / 2] <;> rfl

end Cslib.Complexity.TimeSpace.BitonicEquiv
