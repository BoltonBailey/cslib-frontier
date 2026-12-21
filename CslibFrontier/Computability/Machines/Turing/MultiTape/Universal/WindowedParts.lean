/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ZipFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# The cost of cutting, pasting and stepping windows

Cutting windows (`Turing.MultiTapeTM.Universal.Windowed.extract`) and pasting them back
(`Turing.MultiTapeTM.Universal.Windowed.restore`) take time linear in the encoded windows for each
window, so time `O((K + 1) * N)` for `K` windows of total encoded length `N`; every operation on
the cells of a window is linear in their encoded length. A windowed step
(`Turing.MultiTapeTM.Universal.Windowed.wstep`) takes time cubic in the encoded description and
windows. Halving a number of steps in unary takes linear time.

## Main results

* `Turing.MultiTapeTM.Universal.Windowed.extract_inO`, `.restore_inO`: cutting and pasting.
* `Turing.MultiTapeTM.Universal.Windowed.wstep_inO`: a windowed step.
* `Turing.MultiTapeTM.Universal.Windowed.firstHalf_inO`: the first half of a number of steps
  in unary.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

open ComputableInOWithOutput

/-! ### Sizes -/

/-- Cutting does not lengthen a window. -/
private lemma length_eTape_cut_le (r : ℕ) (t : Tape) :
    (eTape (cut r t)).length ≤ (eTape t).length := by
  have h₁ := one_le_length_encIntUnary t.head
  have h₂ := length_encList_take_le eSym t.left r
  have h₃ := length_encList_take_le eSym t.right (r + 1)
  enc_len [cut, eTape_apply, encIntUnary_zero]

/-- Pasting gives a window no longer than the two windows together. -/
private lemma length_eTape_paste_le (r : ℕ) (o i : Tape) :
    (eTape (paste r o i)).length ≤ (eTape o).length + (eTape i).length := by
  have h₁ := one_le_length_encIntUnary o.head
  have h₂ := length_encList_sublist eSym (List.drop_sublist r o.left)
  have h₃ := length_encList_sublist eSym (List.drop_sublist (r + 1) o.right)
  enc_len [paste, eTape_apply, encIntUnary_zero, encList_append]

/-- Zipping with a function whose values are no longer than its two arguments together. -/
private lemma length_encList_zipWith_le {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β → γ}
    (hf : ∀ a b, (encC (f a b)).length ≤ (encA a).length + (encB b).length) (l₁ : List α)
    (l₂ : List β) :
    (encList encC (List.zipWith f l₁ l₂)).length ≤
      (encList encA l₁).length + (encList encB l₂).length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    rcases l₂ with _ | ⟨b, l₂⟩
    · simp
    · have := hf a b
      have := ih l₂
      enc_len [List.zipWith_cons_cons] at *

/-! ### Cutting and pasting a window -/

/-- Cutting a window, in linear time. -/
private lemma cut_inO : ComputableInOWithOutput (fun q : ℕ × Tape => cut q.1 q.2)
    (encProd encUnary eTape) eTape (fun q => (encProd encUnary eTape q).length)
    fun q => (encProd encUnary eTape q).length := by
  unfold cut
  refine .mono (by fun_prop) 32 (fun q => ?_) fun q => ?_ <;>
    enc_len [eTape_apply]

/-- Pasting a window back, in linear time. -/
private lemma paste_inO : ComputableInOWithOutput (fun q : ℕ × Tape × Tape => paste q.1 q.2.1 q.2.2)
    (encProd encUnary (encProd eTape eTape)) eTape
    (fun q => (encProd encUnary (encProd eTape eTape) q).length)
    fun q => (encProd encUnary (encProd eTape eTape) q).length := by
  unfold paste
  refine .mono (by fun_prop) 64 (fun q => ?_) fun q => ?_ <;>
  · have h₁ := length_encList_sublist eSym (List.drop_sublist q.1 q.2.1.left)
    have h₂ := length_encList_sublist eSym (List.drop_sublist (q.1 + 1) q.2.1.right)
    enc_len [eTape_apply] at *

/-! ### Cutting and pasting all windows -/

/-- **Cutting windows** of radius `r`, in time linear in the encoded windows for each window. -/
theorem extract_inO :
    ComputableInOWithOutput (fun p : ℕ × Win => extract p.1 p.2) (encProd encUnary eWin) eWin
      (fun p => (p.2.tapes.length + 1) * ((encProd encUnary eWin p).length + 1))
      (fun p => (p.2.tapes.length + 1) * ((encProd encUnary eWin p).length + 1)) := by
  have hmap := mapWith (encP := encUnary) (enc := eTape) (encB := eTape) cut_inO
    (fst encUnary eWin) (eWin_tapes_inO.comp_linear (snd encUnary eWin))
  refine ((eWin_mk_inO (eWin_state_inO.comp_linear (snd encUnary eWin)) hmap).of_enc_eq
    (g := fun p : ℕ × Win => extract p.1 p.2) fun _ => rfl).mono 8
    (fun ⟨r, s, ts⟩ => ?_) fun ⟨r, s, ts⟩ => ?_
  all_goals
    have h₁ := length_encList_map_le eTape eTape (l := ts) fun t _ => length_eTape_cut_le r t
    have h₂ := listMax_le (f := fun a => (encProd encUnary eTape (r, a)).length) (l := ts)
      (b := 2 * (encUnary r).length + 1 + (encList eTape ts).length) fun a ha =>
        length_encProd encUnary eTape (r, a) ▸
          Nat.add_le_add_left (length_le_encList_of_mem eTape ha) _
    simp only [length_encProd, eWin_apply, Function.comp_apply] at *
    nlinarith

/-- Pasting a window back onto its outer window, if there is one. -/
private def pasteOne (r : ℕ) (t : Tape) (b : Option Tape) : Option Tape := b.map (paste r t)

private lemma zipFold_pasteOne (r : ℕ) (outer rest : List Tape) :
    zipFold pasteOne r outer rest = List.zipWith (paste r) outer rest := by
  induction outer generalizing rest with
  | nil => rfl
  | cons t outer ih => cases rest <;> simp [zipFold, pasteOne, ih]

attribute [local fun_prop] paste_inO in
private lemma pasteOne_inO : ComputableInOWithOutput (fun q : ℕ × Tape × Option Tape =>
    pasteOne q.1 q.2.1 q.2.2) (encProd encUnary (encProd eTape (encSilentOption eTape)))
    (encSilentOption eTape)
    (fun q => (encProd encUnary (encProd eTape (encSilentOption eTape)) q).length)
    fun q => (encProd encUnary (encProd eTape (encSilentOption eTape)) q).length := by
  refine (fun hb => ((by fun_prop : ComputableInOWithOutput (fun q : ℕ × Tape × Option Tape =>
    if q.2.2.isSome then some (paste q.1 q.2.1 (q.2.2.getD default)) else none)
    (encProd encUnary (encProd eTape (encSilentOption eTape)))
    (encSilentOption eTape) _ _).of_enc_eq
    fun ⟨_, _, b⟩ => by cases b <;> rfl).mono 1024 hb hb) fun ⟨r, t, b⟩ => ?_
  cases b with
  | none => enc_len [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some i =>
    have := length_eTape_paste_le r t i
    enc_len [Option.isSome_some, ↓reduceIte, Option.getD_some] at *

/-- **Pasting windows back**, in time linear in the encoded windows for each window. -/
theorem restore_inO :
    ComputableInOWithOutput (fun p : ℕ × Win × Win => restore p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd eWin eWin)) eWin
      (fun p => (p.2.1.tapes.length + 1) * ((encProd encUnary (encProd eWin eWin) p).length + 1))
      (fun p =>
        (p.2.1.tapes.length + 1) * ((encProd encUnary (encProd eWin eWin) p).length + 1)) := by
  have hzip := ComputableInOWithOutput.zipFold pasteOne_inO 2 fun r o w i => by
    have := length_encList_zipWith_le (length_eTape_paste_le r) (o.take i) w
    have := length_encList_take_le eTape o i
    enc_len [zipFold_pasteOne] at *
  have ho := (snd encUnary (encProd eWin eWin)).fst'
  have hi := (snd encUnary (encProd eWin eWin)).snd'
  refine ((eWin_mk_inO (eWin_state_inO.comp_linear hi) (hzip.comp
    ((fst encUnary (encProd eWin eWin)).prod ((eWin_tapes_inO.comp_linear ho).prod
      (eWin_tapes_inO.comp_linear hi))))).of_enc_eq (g := fun p : ℕ × Win × Win =>
      restore p.1 p.2.1 p.2.2) fun ⟨r, o, i⟩ => by
      simp only [restore, Function.comp_apply, zipFold_pasteOne]).mono 16
    (fun ⟨r, ⟨so, o⟩, ⟨si, w⟩⟩ => ?_) fun ⟨r, ⟨so, o⟩, ⟨si, w⟩⟩ => ?_
  all_goals
    simp only [length_encProd, eWin_apply, Function.comp_apply] at *
    grind

/-! ### Halving in unary -/

/-- The first half of a number of steps, in unary, in linear time. -/
theorem firstHalf_inO :
    ComputableInOWithOutput firstHalf encUnary encUnary (fun n => (encUnary n).length)
      (fun n => (encUnary n).length) :=
  ((computableInO_unary_div_const one_le_two).comp ComputableInDegree.unary_succ.inO_one).mono 4
    (fun n => by enc_len) (fun n => by enc_len) |>.of_enc_eq fun n =>
      congrArg encUnary (by grind [firstHalf])

/-! ### A windowed step -/

/-! #### Coded input cells -/

private lemma inPos_le (c : Option ℕ) : inPos c ≤ 1 := by
  grind [inPos]

private lemma length_inSym_le (c : Option ℕ) : (eSym (inSym c)).length ≤ (eSym c).length := by
  rcases c with _ | _ | v <;> simp [inSym]

attribute [local fun_prop] eq'

/-- `Turing.MultiTapeTM.Universal.Windowed.inPos`, in quadratic time. -/
@[local fun_prop]
private lemma inPos_inO : ComputableInOWithOutput inPos eSym encNat
    (fun c => ((eSym c).length + 1) ^ 2) fun c => (eSym c).length := by
  unfold inPos
  refine .mono (by fun_prop) 8 (fun c => ?_) fun c => ?_
  all_goals
    simp only [length_encProd, encSilentOption_some, encUnary_apply, List.length_cons,
      List.length_replicate]
    split_ifs <;> grind

/-- `Turing.MultiTapeTM.Universal.Windowed.inSym`, in quadratic time. -/
@[local fun_prop]
private lemma inSym_inO : ComputableInOWithOutput inSym eSym eSym
    (fun c => ((eSym c).length + 1) ^ 2) fun c => (eSym c).length := by
  refine ((by fun_prop : ComputableInOWithOutput (fun c : Option ℕ =>
    if c = some 0 then (none : Option ℕ)
    else if c.isSome then some (c.getD 0 - 1) else none) eSym eSym _ _).of_enc_eq
    fun c => by rcases c with _ | _ | v <;> simp [inSym]).mono 12 (fun c => ?_) fun c => ?_
  all_goals
    have := getD_le_length_eSym c
    simp only [length_encProd, encSilentOption_some, encUnary_apply, List.length_cons,
      List.length_replicate] at *
    split_ifs <;> grind

/-! #### The step -/

/-- The input window, or a blank window if there is none. -/
private def wHead (x : Desc × Win) : Tape := x.2.tapes.headD default

/-- The context of the step on a windowed configuration with at least one window. -/
private def wCtx (x : Desc × Win) : WCtx :=
  ((x.1, ⟨x.2.state, inPos (wHead x).read, x.2.tapes.tail⟩), inSym (wHead x).read)

/-- The windowed configuration after a step, from the input window, its coded position and the
result of the step. -/
private def wFin (y : (Tape × ℕ) × SCfg × Option ℕ) : Win × Option ℕ :=
  (⟨y.2.1.state, moveIn y.1.1 y.1.2 y.2.1.inputPos :: y.2.1.workTapes⟩, y.2.2)

/-- Reassembling the windowed configuration after a step, in quadratic time. -/
private lemma wFin_inO : ComputableInOWithOutput wFin
    (encProd (encProd eTape encNat) (encProd eCfg eSym)) (encProd eWin eSym)
    (fun y => ((encProd (encProd eTape encNat) (encProd eCfg eSym) y).length + 1) ^ 2)
    fun y => (encProd (encProd eTape encNat) (encProd eCfg eSym) y).length := by
  have ht := (fst (encProd eTape encNat) (encProd eCfg eSym)).fst'
  have hp := (fst (encProd eTape encNat) (encProd eCfg eSym)).snd'
  have hcfg := (snd (encProd eTape encNat) (encProd eCfg eSym)).fst'
  have hp' := eCfg_inputPos_inO.comp_linear hcfg
  have hmv := (eq' hp' (ComputableInOWithOutput.natSucc.comp hp)).ite
    (Universal.movePos_deg.inO_one.comp_linear ht)
    ((eq' (ComputableInOWithOutput.natSucc.comp hp') hp).ite
      (Universal.moveNeg_deg.inO_one.comp_linear ht) ht)
  refine (((eWin_mk_inO (eCfg_state_inO.comp_linear hcfg)
    ((ComputableInDegree.cons eTape).inO_one.comp_linear
      (hmv.prod (eCfg_workTapes_inO.comp_linear hcfg)))).prod
    (snd (encProd eTape encNat) (encProd eCfg eSym)).snd').of_enc_eq (g := wFin) fun y => by
      simp only [wFin, moveIn, Function.comp_apply, decide_eq_true_eq]).mono 64
    (fun ⟨⟨t, p⟩, ⟨s, p', ws⟩, o⟩ => ?_) fun ⟨⟨t, p⟩, ⟨s, p', ws⟩, o⟩ => ?_
  all_goals
    have := length_encNat_add_le p 1
    have := length_encNat_add_le p' 1
    simp only [Function.comp_apply, length_encProd, eCfg_apply, eCfgFields] at *
    split_ifs <;> nlinarith

/-! #### Sizes -/

private lemma length_read_headD_le (l : List Tape) :
    (eSym (l.headD default).read).length ≤ (encList eTape l).length := by
  cases l with
  | nil => exact le_rfl
  | cons t l =>
    have := length_eSym_read_le t
    enc_len [List.headD_cons]

private lemma length_eWCtx_wCtx_le (x : Desc × Win) :
    (eWCtx (wCtx x)).length ≤ 4 * (encProd eDesc eWin x).length + 8 := by
  have h₁ := length_inSym_le (wHead x).read
  have h₂ := length_read_headD_le x.2.tapes
  have h₃ := length_encList_sublist eTape (List.tail_sublist x.2.tapes)
  have h₄ : (encNat (inPos (wHead x).read)).length ≤ 1 :=
    (length_encNat_le_self _).trans (inPos_le _)
  enc_len [wCtx, wHead, eCfg_apply, eWin_apply] at *

private lemma wTime_wCtx_le (x : Desc × Win) :
    wTime (wCtx x) ≤ 32 * ((encProd eDesc eWin x).length + 1) ^ 3 := by
  set N := (encProd eDesc eWin x).length
  have hW := length_eWCtx_wCtx_le x
  have h₁ := length_le_length_encList eTape x.2.tapes
  have h₂ := length_le_length_encList (encProd eKey eAct) x.1.table
  have h₃ : (encNat (wCtx x).1.2.inputPos).length ≤ 1 :=
    (length_encNat_le_self _).trans (inPos_le _)
  have hN : x.2.tapes.tail.length + x.1.table.length ≤ N ∧ (eDesc x.1).length ≤ N := by
    enc_len [N, eWin_apply, eDesc_apply, List.length_tail]
  have : (x.2.tapes.tail.length + x.1.table.length + 1) * ((eDesc x.1).length + 1) *
      ((eWCtx (wCtx x)).length + 1) ≤ 9 * (N + 1) ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N + 1 by omega) (show _ ≤ N + 1 by omega))
      (show _ ≤ 9 * (N + 1) by omega)).trans_eq (by rw [Nat.mul_left_comm, ← sq, ← pow_succ])
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h₃ 1) 2
  have := Nat.one_le_pow 3 _ (show 0 < N + 1 by omega)
  change (x.2.tapes.tail.length + x.1.table.length + 1) * ((eDesc x.1).length + 1) *
    ((eWCtx (wCtx x)).length + 1) + ((encNat (wCtx x).1.2.inputPos).length + 1) ^ 2 ≤ _
  omega

/-- The arguments of the reassembly: the input window, its coded position and the result of the
step, in cubic time and linear space. -/
private lemma wArgs_inO : ComputableInOWithOutput
    (fun x : Desc × Win => ((wHead x, inPos (wHead x).read),
      stepWith (wCtx x).1.1 (wCtx x).1.2 (wCtx x).2))
    (encProd eDesc eWin) (encProd (encProd eTape encNat) (encProd eCfg eSym))
    (fun x => ((encProd eDesc eWin x).length + 1) ^ 3) fun x => (encProd eDesc eWin x).length := by
  have hw := snd eDesc eWin
  have hts := eWin_tapes_inO.comp_linear hw
  have hhead := (ComputableInDegree.listHeadD eTape default).inO_one.comp_linear hts
  have hread := Universal.read_deg.inO_one.comp_linear hhead
  have hpos := inPos_inO.comp hread
  have hctx := (((fst eDesc eWin).prod (eCfg_mk_inO (eWin_state_inO.comp_linear hw) hpos
    ((ComputableInDegree.listTail eTape).inO_one.comp_linear hts))).prod
    (inSym_inO.comp hread)).of_enc_eq (encOut := eWCtx) (g := wCtx) fun _ => rfl
  refine (((hhead.prod hpos).prod (stepWith_inO.comp hctx)).of_enc_eq (g := fun x : Desc × Win =>
    ((wHead x, inPos (wHead x).read), stepWith (wCtx x).1.1 (wCtx x).1.2 (wCtx x).2))
    fun _ => rfl).mono 128 (fun x => ?_) fun x => ?_
  all_goals
    set N := (encProd eDesc eWin x).length
    have h₁ := (length_read_headD_le x.2.tapes).trans (show (encList eTape x.2.tapes).length ≤ N by
      enc_len [N, eWin_apply])
    have := wTime_wCtx_le x
    have := length_eWCtx_wCtx_le x
    have := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 2
    have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (by decide : 2 ≤ 3)
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (N + 1)
    dsimp only [Function.comp_apply, N] at *
    omega

/-- **A windowed step**, in time cubic in the encoded description and windows. -/
theorem wstep_inO :
    ComputableInOWithOutput (fun p : Desc × Win => wstep p.1 p.2) (encProd eDesc eWin)
      (encProd eWin eSym)
      (fun p => ((encProd eDesc eWin p).length + 1) ^ 3)
      (fun p => ((encProd eDesc eWin p).length + 1) ^ 3) := by
  obtain ⟨c, hc⟩ := wArgs_inO.length_le
  have hw := snd eDesc eWin
  refine ((((ComputableInDegree.listIsEmpty eTape).inO_one.comp_linear
    (eWin_tapes_inO.comp_linear hw)).ite (hw.prod (const none))
    (wFin_inO.comp wArgs_inO)).of_enc_eq (g := fun x : Desc × Win => wstep x.1 x.2)
    fun ⟨_, ⟨_, l⟩⟩ => by cases l <;> rfl).mono (4 * (c + 2) ^ 2) (fun x => ?_) fun x => ?_
  all_goals
    have h := hc x
    dsimp only [Function.comp_apply] at h ⊢
    generalize (encProd eDesc eWin x).length = N at *
    generalize (encProd (encProd eTape encNat) (encProd eCfg eSym) _).length = G at *
    have hG : G + 1 ≤ (c + 1) * (N + 1) := by nlinarith
    have := Nat.mul_le_mul hG hG
    have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (by decide : 2 ≤ 3)
    split_ifs <;> nlinarith

end Turing.MultiTapeTM.Universal.Windowed
