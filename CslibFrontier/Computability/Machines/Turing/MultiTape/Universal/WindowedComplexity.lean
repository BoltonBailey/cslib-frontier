/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedParts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.DivConq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision
import CslibFrontier.Tactic.EncLen

/-!
# The universal function in time `O(t log t)`

The universal function (`Turing.MultiTapeTM.Universal.universal`), on a description `d`, an input
`x` and a number `t` of steps in binary, is computed by the windowed simulation
(`Turing.MultiTapeTM.Universal.Windowed.sim`, see
`Turing.MultiTapeTM.Universal.Windowed.universal_eq_sim`) run as a divide-and-conquer recursion
(`Turing.MultiTapeTM.ComputableInOWithOutput.divConq`). A problem is the description, a number of
steps in
unary and the windows. A problem of at most one step is solved by a windowed step; a larger one by
its first half on the cut windows, pasted back, and then its second half likewise.

Let `D` be the length of the encoded description and `M` the largest input symbol. The windows of a
problem of `n` steps, and those it computes, hold `O(n)` cells, each at most `D + M + 1`, and there
are at most `D + 1` of them (`Turing.MultiTapeTM.Universal.Windowed.WInv`). Cutting and pasting are
linear in the encoded windows for each window, so a problem of `n ≥ 2` steps costs
`O((D + M + 2) ^ 3 * (n + 1))` besides its halves, and a problem of at most one step
`O((D + M + 2) ^ 6)`. The recursion on `t` steps then costs
`O((D + M + 2) ^ 6 * (t + 1) * (log₂ (t + 1) + 1))`. The first problem is computed in time linear in
the encoded input plus `O((D + 1) ^ 3 + (t + 1) * (log₂ (t + 1) + 1))`.

The bound covers time and space alike; the space is not bounded separately here. It depends on the
largest input symbol `M` because the input cells hold the symbols in unary.

For a fixed machine on inputs over a fixed alphabet this is the `O(t log t)` simulation overhead of
[Arora and Barak, Theorem 1.9][AroraBarak09], attributed there to Hennie and Stearns, with an
additive term for reading the encoded input. It differs from that statement in several ways: the
number of steps is an input (a clocked simulation, not a run until the simulated machine halts);
the factor is an explicit polynomial in `D` and `M` rather than a constant depending on the
machine's alphabet, tapes and states; the space is not bounded by the simulated machine's space;
and the simulated model is the description format of `Turing.MultiTapeTM.Universal.Desc`, with a
read-only input and an emitted output. The construction is an original divide-and-conquer windowed
simulation, not the buffered tapes of Hennie and Stearns.

## The recursion as an interface

The recursion and its cost are public so callers can price blocks of windowed steps from arbitrary
`WInv`-valid initializers (`Turing.MultiTapeTM.Universal.computableInO_sim_of_init`). A problem is
a `Prob` (`Prob.desc`, `Prob.steps`, `Prob.win`; `eProb_desc_inO`,
`eProb_steps_inO`, `eProb_win_inO` read the fields and `length_eProb` is the encoded length). The
recursion is `simDC`, with the base
solution `baseSol` (`simDC_base_eq`: it is `sim`). Its four parts are computable within the costs
`Tb`, `Tl`, `Tm` and `Tj` (`base_inO`, `left_inO`, `mid_inO`, `join_inO`), the base test in linear
time (`isBase_inO`). The costs charged by the divide-and-conquer rule are `baseCost` and `nodeCost`,
and `eval_le` bounds every evaluation by `2 ^ (k + 1) (k + 1) · costA D B`.

## Main results

* `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`: the universal function in time and
  space `O(N + (D + M + 2) ^ 6 * (t + 1) * (log₂ (t + 1) + 1))`, for the length `N` of the encoded
  input.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

open ComputableInOWithOutput

/-! ### The divide-and-conquer form of the windowed simulation -/

/-- The solution of a base problem: no step or one step. -/
@[expose] def baseSol (a : Prob) : Sol :=
  if a.steps = 0 then ⟨a.win, []⟩ else ⟨(wstep a.desc a.win).1, (wstep a.desc a.win).2.toList⟩

/-- The windowed simulation as a divide-and-conquer recursion. -/
@[expose] def simDC : DivConq Prob Sol Saved where
  isBase := fun a => decide (a.steps ≤ 1)
  base := baseSol
  left := fun a => ⟨a.desc, firstHalf a.steps, extract (firstHalf a.steps) a.win⟩
  mid := fun (a, s₁) =>
    (⟨a.desc, a.steps / 2, extract (a.steps / 2) (restore (firstHalf a.steps) a.win s₁.win)⟩,
      ⟨a.steps / 2, restore (firstHalf a.steps) a.win s₁.win, s₁.out⟩)
  join := fun (s, s₂) => ⟨restore s.steps s.win s₂.win, s.out ++ s₂.out⟩

/-! ### The parts -/

section Parts

/-- The length of the encoding of a problem. -/
lemma length_eProb (a : Prob) : (eProb a).length =
    2 * descLen a.desc + 1 + (2 * a.steps + 1 + (eWin a.win).length) := by
  simp only [eProb_apply, eProbFields, length_encProd, encUnary_apply, List.length_replicate,
    descLen]

/-- The test for base problems, in linear time. -/
lemma isBase_inO : ComputableInOWithOutput simDC.isBase eProb encBool (fun a => (eProb a).length)
    (fun a => (eProb a).length) :=
  (ComputableInDegree.unary_isZero.inO_one.comp_linear
    (ComputableInDegree.unary_pred.inO_one.comp_linear eProb_steps_inO)).of_enc_eq fun _ =>
      congrArg encBool (decide_eq_decide.mpr Nat.sub_eq_zero_iff_le.symm)

/-- The time and space of a base problem. -/
@[expose] def Tb (a : Prob) : ℕ := ((eProb a).length + 1) ^ 3

/-- Base problems: no step, or one windowed step. -/
lemma base_inO : ComputableInOWithOutput simDC.base eProb eSol Tb Tb := by
  have hstep := wstep_inO.comp (eProb_desc_inO.prod eProb_win_inO)
  refine (fun hb => (((ComputableInDegree.unary_isZero.inO_one.comp_linear eProb_steps_inO).ite
    (eSol_mk_inO eProb_win_inO (const (encMid := encList encUnary) []))
    (eSol_mk_inO hstep.fst' hstep.snd'.optionToList')).mono 8 hb hb).of_enc_eq fun a => by
      simp only [simDC, baseSol, Function.comp_apply]
      split_ifs <;> simp_all) fun a => ?_
  simp only [Function.comp_apply, Tb, eProb_apply, eProbFields, length_encProd, encUnary_apply,
    List.length_replicate]
  split_ifs <;> grind

/-- The time and space of the first subproblem. -/
@[expose] def Tl (a : Prob) : ℕ := (a.win.tapes.length + 1) * ((eProb a).length + 1)

/-- The first subproblem: the first half of the steps on the cut windows. -/
lemma left_inO : ComputableInOWithOutput simDC.left eProb eProb Tl Tl := by
  have hfh := firstHalf_inO.comp_linear eProb_steps_inO
  refine (fun hb => ((eProb_mk_inO eProb_desc_inO hfh
    (extract_inO.comp (hfh.prod eProb_win_inO))).mono 8 hb hb).of_enc_eq fun _ => rfl) fun a => ?_
  have h₁ : (encProd encUnary eWin (firstHalf a.steps, a.win)).length ≤ (eProb a).length := by
    enc_len [length_eProb, firstHalf]
  have := Nat.mul_le_mul_left (a.win.tapes.length + 1) (Nat.add_le_add_right h₁ 1)
  have := Nat.le_mul_of_pos_left ((eProb a).length + 1) (show 0 < a.win.tapes.length + 1 by omega)
  simp only [Function.comp_apply, Tl] at *
  omega

/-- The time and space of the middle part: the windows after the first half are pasted back. -/
@[expose] def Tm : Prob × Sol → ℕ
  | p@(a, s₁) =>
    (a.win.tapes.length + 1) *
      ((encProd eProb eSol p).length + (eWin (restore (firstHalf a.steps) a.win s₁.win)).length + 1)

/-- The second subproblem and the saved data: the windows after the first half are pasted
back and cut again for the second half. -/
lemma mid_inO :
    ComputableInOWithOutput simDC.mid (encProd eProb eSol) (encProd eProb eSaved) Tm Tm := by
  have hn := eProb_steps_inO.comp_linear (fst eProb eSol)
  have hres := restore_inO.comp ((firstHalf_inO.comp_linear hn).prod
    ((eProb_win_inO.comp_linear (fst eProb eSol)).prod
      (eSol_win_inO.comp_linear (snd eProb eSol))))
  have hh := ((fun hb => (computableInO_unary_div_const one_le_two).mono 1 hb hb)
    (fun _ => by simp)).comp_linear hn
  refine (fun hb => (((eProb_mk_inO (eProb_desc_inO.comp_linear (fst eProb eSol)) hh
    (extract_inO.comp (hh.prod hres))).prod (eSaved_mk_inO hh hres
    (eSol_out_inO.comp_linear (snd eProb eSol)))).mono 16 hb hb).of_enc_eq fun _ => rfl)
    fun ⟨⟨d, n, w⟩, ⟨w₁', o₁⟩⟩ => ?_
  set P := (encProd eProb eSol (⟨d, n, w⟩, ⟨w₁', o₁⟩)).length
  set R := (eWin (restore (firstHalf n) w w₁')).length
  have := Nat.mul_le_mul (show (restore (firstHalf n) w w₁').tapes.length + 1 ≤
    w.tapes.length + 1 from Nat.add_le_add_right (List.length_zipWith ▸ min_le_left _ _) 1)
    (show (encProd encUnary eWin (n / 2, restore (firstHalf n) w w₁')).length + 1 ≤ P + R + 1 by
      enc_len [P, R, eProb_apply, eProbFields, eSol_apply, eSolFields])
  have := Nat.mul_le_mul_left (w.tapes.length + 1)
    (show (encProd encUnary (encProd eWin eWin) (firstHalf n, w, w₁')).length + 1 ≤ P + R + 1 by
      enc_len [P, eProb_apply, eProbFields, eSol_apply, eSolFields, firstHalf])
  have := Nat.le_mul_of_pos_left (P + R + 1) (show 0 < w.tapes.length + 1 by omega)
  simp only [Function.comp_apply, Tm, P, R] at *
  omega

/-- The time and space of the combination. -/
@[expose] def Tj : Saved × Sol → ℕ
  | q@(s, _) => (s.win.tapes.length + 1) * ((encProd eSaved eSol q).length + 1)

/-- The combination: the windows after the second half are pasted back and the emitted symbols
concatenated. -/
lemma join_inO : ComputableInOWithOutput simDC.join (encProd eSaved eSol) eSol Tj Tj := by
  have hs := fst eSaved eSol
  have hres := restore_inO.comp ((eSaved_steps_inO.comp_linear hs).prod
    ((eSaved_win_inO.comp_linear hs).prod (eSol_win_inO.comp_linear (snd eSaved eSol))))
  refine (fun hb => ((eSol_mk_inO hres ((eSaved_out_inO.comp_linear hs).listAppend'
    (eSol_out_inO.comp_linear (snd eSaved eSol)))).mono 8 hb hb).of_enc_eq fun _ => rfl)
    fun ⟨⟨r, w₁, o₁⟩, ⟨w₂', o₂⟩⟩ => ?_
  simp only [Function.comp_apply, Tj, eSaved_apply, eSavedFields, eSol_apply, eSolFields,
    length_encProd, encUnary_apply, List.length_replicate]
  grind

end Parts

/-! ### The cost recurrence -/

section Cost

/-- The cost of a base problem charged by `Turing.MultiTapeTM.ComputableInOWithOutput.divConq`. -/
@[expose] def baseCost (a : Prob) : ℕ :=
  (eProb a).length + (eProb a).length + Tb a + Tb a + (eProb a).length +
    (eSol (simDC.base a)).length + 1

/-- The cost of a node charged by `Turing.MultiTapeTM.ComputableInOWithOutput.divConq`. -/
@[expose] def nodeCost (a : Prob) (b₁ b₂ : Sol) : ℕ :=
  (eProb a).length + (eProb a).length + Tl a + Tl a + Tm (a, b₁) + Tm (a, b₁) +
    Tj ((simDC.mid (a, b₁)).2, b₂) + Tj ((simDC.mid (a, b₁)).2, b₂) +
    (eProb a).length + (eProb (simDC.left a)).length + (eSol b₁).length +
    (eProb (simDC.mid (a, b₁)).1).length + (eSaved (simDC.mid (a, b₁)).2).length +
    (eSol b₂).length + (eSol (simDC.join ((simDC.mid (a, b₁)).2, b₂))).length + 1

/-- The factor of the cost of the simulation, for a description of length `D` and cells at most
`B`. -/
@[expose] def costA (D B : ℕ) : ℕ := 10000000 * (D + B + 2) ^ 6

/-- The recursion solves a base problem by the windowed simulation. -/
lemma simDC_base_eq {d : Desc} {n : ℕ} (hn : n ≤ 1) (w : Win) :
    simDC.base ⟨d, n, w⟩ = sim d n w := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp [simDC, baseSol, sim]

/-- The cost of a base problem, within `costA`. -/
private lemma baseCost_le {d : Desc} {B n : ℕ} {w : Win} (hDB : descLen d ≤ B) (hn : n ≤ 1)
    (hw : WInv (descLen d) B 0 (2 * n + 1) w) : baseCost ⟨d, n, w⟩ ≤ costA (descLen d) B := by
  have hw' := length_eWin_le (hw.mono (h' := 1) (L' := 5) (by omega) (by omega))
  have hs := length_eWin_le ((hw.sim hDB n).mono (h' := 1) (L' := 5) (by omega) (by omega))
  have ho := (length_encList_sim_out_le d n w).trans
    ((Nat.mul_le_mul_right _ hn).trans_eq (Nat.one_mul _))
  have hY : (eProb ⟨d, n, w⟩).length + 1 ≤ 83 * (descLen d + B + 2) ^ 2 := by
    simp only [length_eProb, winBound] at hw' ⊢
    grind
  have hY3 : ((eProb ⟨d, n, w⟩).length + 1) ^ 3 ≤ 571787 * (descLen d + B + 2) ^ 6 :=
    (Nat.pow_le_pow_left hY 3).trans_eq (by grind)
  have := Nat.pow_le_pow_right (show 0 < descLen d + B + 2 by omega) (by decide : 2 ≤ 6)
  simp only [baseCost, costA, Tb, simDC_base_eq hn, eSol_apply, eSolFields, length_encProd,
    winBound] at hs ⊢
  grind

/-- The cost of a node of `n` steps, within `costA * (n + 1)`. -/
private lemma nodeCost_le {d : Desc} {B n : ℕ} {w : Win} (hDB : descLen d ≤ B)
    (hw : WInv (descLen d) B 0 (2 * n + 1) w) :
    nodeCost ⟨d, n, w⟩ (sim d (firstHalf n) (extract (firstHalf n) w))
      (sim d (n / 2) (extract (n / 2)
        (restore (firstHalf n) w (sim d (firstHalf n) (extract (firstHalf n) w)).win))) ≤
      costA (descLen d) B * (n + 1) := by
  have hfh : firstHalf n + n / 2 = n := by grind [firstHalf]
  set b₁ := sim d (firstHalf n) (extract (firstHalf n) w)
  set w₁ := restore (firstHalf n) w b₁.win with hw₁
  set b₂ := sim d (n / 2) (extract (n / 2) w₁)
  set Z := winBound (descLen d) B 1 (4 * n + 1)
  have hwin {h L w'} (hw' : WInv (descLen d) B h L w') (hh : h ≤ 1) (hL : L ≤ 4 * n + 1) :
      (eWin w').length ≤ Z := length_eWin_le (hw'.mono hh hL)
  have iL := (hw.extract (firstHalf n)).mono le_rfl (min_le_right _ _)
  have iw₁ := hw.restore_sim hDB (firstHalf n) (firstHalf n)
  have iM := (iw₁.extract (n / 2)).mono le_rfl (min_le_right _ _)
  have sw := hwin hw (by omega) (by omega)
  have sL := hwin iL (by omega) (by omega)
  have sb₁ : (eWin b₁.win).length ≤ Z := hwin (iL.sim hDB (firstHalf n)) le_rfl (by omega)
  have sw₁ : (eWin w₁).length ≤ Z := hwin iw₁ (by omega) (by omega)
  have sM : (eWin (extract (n / 2) w₁)).length ≤ Z := hwin iM (by omega) (by omega)
  have sb₂ : (eWin b₂.win).length ≤ Z := hwin (iM.sim hDB (n / 2)) le_rfl (by omega)
  have sJ : (eWin (restore (n / 2) w₁ b₂.win)).length ≤ Z :=
    hwin (iw₁.restore_sim hDB (n / 2) (n / 2)) (by omega) (by omega)
  have o₁ : (encList encUnary b₁.out).length ≤ firstHalf n * (2 * descLen d + 1) :=
    length_encList_sim_out_le _ _ _
  have o₂ : (encList encUnary b₂.out).length ≤ n / 2 * (2 * descLen d + 1) :=
    length_encList_sim_out_le _ _ _
  have o₁₂ : firstHalf n * (2 * descLen d + 1) + n / 2 * (2 * descLen d + 1) =
      n * (2 * descLen d + 1) := by rw [← Nat.add_mul, hfh]
  have hZ : Z + 1 ≤ 65 * ((descLen d + 1) * (B + 1) * (n + 1)) ∧
      descLen d + n + n * (2 * descLen d + 1) ≤ Z := by grind [winBound]
  have hfin : 100 * ((descLen d + 2) * (Z + 1)) ≤ costA (descLen d) B * (n + 1) := by
    have := Nat.pow_le_pow_right (show 0 < descLen d + B + 2 by omega) (by decide : 3 ≤ 6)
    have := Nat.mul_le_mul_left (descLen d + 2) hZ.1
    have := Nat.mul_le_mul_right (n + 1) (show (descLen d + 2) * ((descLen d + 1) * (B + 1)) ≤
      (descLen d + B + 2) ^ 3 by grind)
    unfold costA
    grind
  have hP {k m c : ℕ} (hk : k ≤ descLen d + 1) (hm : m ≤ c * (Z + 1)) :
      (k + 1) * m ≤ c * ((descLen d + 2) * (Z + 1)) :=
    (Nat.mul_le_mul (Nat.add_le_add_right hk 1) hm).trans_eq (by grind)
  have hTl : Tl ⟨d, n, w⟩ ≤ 5 * ((descLen d + 2) * (Z + 1)) :=
    hP hw.tapes (by enc_len [length_eProb])
  have hTm : Tm (⟨d, n, w⟩, b₁) ≤ 14 * ((descLen d + 2) * (Z + 1)) :=
    hP hw.tapes (by enc_len [← hw₁, length_eProb, eSol_apply, eSolFields] at sb₁ sw₁ ⊢)
  have hTj : Tj ((simDC.mid (⟨d, n, w⟩, b₁)).2, b₂) ≤ 11 * ((descLen d + 2) * (Z + 1)) :=
    hP iw₁.tapes (by
      enc_len [simDC, ← hw₁, eSaved_apply, eSavedFields, eSol_apply, eSolFields] at sb₂ sw₁ ⊢)
  have hZP : Z + 1 ≤ (descLen d + 2) * (Z + 1) := Nat.le_mul_of_pos_left _ (by omega)
  enc_len [nodeCost, simDC, ← hw₁, length_eProb, eSol_apply, eSolFields, eSaved_apply, eSavedFields,
    encList_append] at sw sL sb₁ sw₁ sM sb₂ sJ o₁ o₂ o₁₂ hZ hTl hTm hTj hZP hfin ⊢

private lemma eval_base {d : Desc} {B n : ℕ} {w : Win} (hDB : descLen d ≤ B) (hn : n ≤ 1)
    (hw : WInv (descLen d) B 0 (2 * n + 1) w) :
    ∃ c, simDC.Eval baseCost nodeCost ⟨d, n, w⟩ (sim d n w) c ∧ c ≤ costA (descLen d) B :=
  ⟨baseCost ⟨d, n, w⟩, simDC_base_eq hn w ▸ .base (by simp [simDC, hn]),
    baseCost_le hDB hn hw⟩

/-- **The cost recurrence**: on `n ≤ 2 ^ k` steps, the windowed simulation costs at most
`2 ^ (k + 1) * (k + 1) * costA D B`. -/
lemma eval_le (d : Desc) {B : ℕ} (hDB : descLen d ≤ B) (k : ℕ) :
    ∀ n w, n ≤ 2 ^ k → WInv (descLen d) B 0 (2 * n + 1) w →
      ∃ c, simDC.Eval baseCost nodeCost ⟨d, n, w⟩ (sim d n w) c ∧
        c ≤ 2 ^ (k + 1) * (k + 1) * costA (descLen d) B := by
  induction k with
  | zero =>
    exact fun n w hn hw =>
      (eval_base hDB (by simpa using hn) hw).imp fun _ ⟨hc, hle⟩ => ⟨hc, by grind⟩
  | succ k ih =>
    intro n w hn hw
    by_cases hn1 : n ≤ 1
    · exact (eval_base hDB hn1 hw).imp fun _ ⟨hc, hle⟩ =>
        ⟨hc, hle.trans (Nat.le_mul_of_pos_left _
          (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)))⟩
    obtain ⟨c₁, h₁, hc₁⟩ := ih (firstHalf n) _ (by grind [firstHalf])
      ((hw.extract (firstHalf n)).mono le_rfl (min_le_right _ _))
    have iw₁ := hw.restore_sim hDB (firstHalf n) (firstHalf n)
    obtain ⟨c₂, h₂, hc₂⟩ := ih (n / 2) _ (by omega)
      ((iw₁.extract (n / 2)).mono le_rfl (min_le_right _ _))
    have hcost := nodeCost_le hDB hw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [sim_add_two]
    refine ⟨_, DivConq.Eval.node (D := simDC) (a := ⟨d, m + 2, w⟩) (by grind [simDC]) h₁ h₂, ?_⟩
    have := Nat.mul_le_mul_left (costA (descLen d) B) (show m + 2 + 1 ≤ 2 * 2 ^ (k + 1) by omega)
    rw [pow_succ 2 (k + 1)]
    grind

end Cost

end Turing.MultiTapeTM.Universal.Windowed

namespace Turing.MultiTapeTM.Universal

open Windowed ComputableInOWithOutput

/-- The output of the universal function from the result of the windowed simulation. -/
private lemma post_inO :
    ComputableInOWithOutput (fun s : Sol => (s.out, s.win.state.isNone)) eSol eOut
    (fun s => (eSol s).length) (fun s => (eSol s).length) :=
  (eSol_out_inO.prod (optionIsNone (eWin_state_inO.comp_linear eSol_win_inO))).mono 2
    (fun _ => by omega) fun _ => by omega

/-- **Windowed simulation from an arbitrary `WInv`-valid problem initializer.**
If `init : γ → Prob` is computable within `(Tinit, Sinit)` and always produces a `WInv`-valid
radius-`n` problem with cell bound `B g`, then `g ↦ sim d n w` is computable in time and space
`O(Tinit g + Sinit g + |eγ g| + (D + B g + 2)^6 * (n + 1) * (log₂ (n + 1) + 1))`. -/
public theorem computableInO_sim_of_init {γ : Type} {eγ : γ ↪ List Bool}
    {init : γ → Prob} {Tinit Sinit B : γ → ℕ}
    (hinit : ComputableInOWithOutput init eγ eProb Tinit Sinit)
    (hW : ∀ g, WInv (descLen (init g).desc) (B g) 0 (2 * (init g).steps + 1) (init g).win) :
    ComputableInOWithOutput (fun g => sim (init g).desc (init g).steps (init g).win) eγ eSol
      (fun g =>
        Tinit g + Sinit g + (eγ g).length +
        (descLen (init g).desc + B g + 2) ^ 6 *
          (((init g).steps + 1) * (Nat.log 2 ((init g).steps + 1) + 1)))
      (fun g =>
        Tinit g + Sinit g + (eγ g).length +
        (descLen (init g).desc + B g + 2) ^ 6 *
          (((init g).steps + 1) * (Nat.log 2 ((init g).steps + 1) + 1))) := by
  have hev (g : γ) := eval_le (init g).desc (le_max_left _ (B g)) (Nat.log 2 (init g).steps + 1)
    (init g).steps (init g).win (Nat.lt_pow_succ_log_self (by decide) _).le
    ((hW g).mono_val (le_max_right _ _))
  choose C hC using hev
  have hdc := ComputableInOWithOutput.divConq simDC hinit isBase_inO
    base_inO left_inO mid_inO join_inO
    (cb := baseCost) (cn := nodeCost)
    (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun g => (hC g).1)
  refine (fun hb => hdc.mono 6000000000 hb hb) fun g => ?_
  set d := (init g).desc
  set t := (init g).steps
  have hlog : Nat.log 2 t ≤ Nat.log 2 (t + 1) := Nat.log_mono_right (show t ≤ t + 1 by omega)
  have hpow := Nat.pow_log_le_add_one 2 t
  have hC1 : 2 ^ (Nat.log 2 t + 1 + 1) * (Nat.log 2 t + 1 + 1) ≤
      8 * ((t + 1) * (Nat.log 2 (t + 1) + 1)) :=
    (Nat.mul_le_mul (show 2 ^ (Nat.log 2 t + 1 + 1) ≤ 4 * (t + 1) by
        rw [pow_succ, pow_succ]
        omega)
      (show Nat.log 2 t + 1 + 1 ≤ 2 * (Nat.log 2 (t + 1) + 1) by omega)).trans_eq (by grind)
  have hC2 : costA (descLen d) (max (descLen d) (B g)) ≤
      640000000 * (descLen d + B g + 2) ^ 6 := by
    have : (descLen d + max (descLen d) (B g) + 2) ^ 6 ≤ (2 * (descLen d + B g + 2)) ^ 6 :=
      Nat.pow_le_pow_left (by omega) 6
    grind [costA]
  have := (hC g).2.trans (Nat.mul_le_mul hC1 hC2)
  grind

/-- **The universal function in time `O(t log t)`.** For a description `d` of encoded length `D`,
an input `x` with largest symbol `M` and `t` steps given in binary, the universal function is
computable in time and space `O(N + (D + M + 2) ^ 6 * (t + 1) * (log₂ (t + 1) + 1))`, where `N` is
the length of the encoded input `(d, x, t)`. -/
public theorem computableInO_universal_nlogn :
    ComputableInOWithOutput universal eIn eOut
      (fun i => (eIn i).length +
        (descLen i.1 + listMax id i.2.1 + 2) ^ 6 * ((i.2.2 + 1) * (Nat.log 2 (i.2.2 + 1) + 1)))
      (fun i => (eIn i).length +
        (descLen i.1 + listMax id i.2.1 + 2) ^ 6 *
          ((i.2.2 + 1) * (Nat.log 2 (i.2.2 + 1) + 1))) := by
  have hdc := computableInO_sim_of_init initProb_inO
    (B := fun i : Desc × List ℕ × ℕ => descLen i.1 + listMax id i.2.1 + 1)
    (fun i => ((winv_initWin i.1 i.2.1).extract i.2.2).mono le_rfl (min_le_right _ _))
  refine (fun hb => ((post_inO.comp_linear hdc).of_enc_eq (g := universal) fun ⟨d, x, t⟩ =>
    congrArg eOut (universal_eq_sim d x t)).mono 128 hb hb) fun ⟨d, x, t⟩ => ?_
  set L := Nat.log 2 (t + 1) + 1
  set Y := (descLen d + listMax id x + 2) ^ 6
  have hlog : (encNat t).length ≤ L := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr
      (Nat.lt_trans (Nat.lt_succ_self t) (Nat.lt_pow_succ_log_self (by decide) _))
  have hD3 : (descLen d + 1) ^ 3 ≤ Y :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hY2 : (descLen d + (descLen d + listMax id x + 1) + 2) ^ 6 ≤ 64 * Y :=
    (Nat.pow_le_pow_left
      (show _ ≤ 2 * (descLen d + listMax id x + 2) by omega) 6).trans_eq (by grind)
  have := (Nat.mul_le_mul_left (t + 1) (show (encNat t).length + 1 ≤ 2 * L by omega)).trans_eq
    (Nat.mul_left_comm (t + 1) 2 L)
  have := (Nat.mul_le_mul_right ((t + 1) * L) hY2).trans_eq (Nat.mul_assoc 64 Y _)
  have := Nat.le_mul_of_pos_right Y (Nat.mul_pos (show 0 < t + 1 by omega) (show 0 < L by omega))
  have := Nat.le_mul_of_pos_left ((t + 1) * L)
    (Nat.one_le_pow 6 (descLen d + listMax id x + 2) (by omega))
  dsimp only [L, Y] at *
  omega

end Turing.MultiTapeTM.Universal
