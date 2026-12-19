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
# Soundness of the Bitonic-trace 3-CNF encoding

Extracts a valid `BitonicTraceWitness` and `InputSortValid` witness from any satisfying
assignment of `(LinTable.ofNTM ...).formula x` (`witness_of_satisfiable`).
-/

namespace Cslib.Complexity.TimeSpace.BitonicEquiv

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity
open Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-- Dispatch a nested `if` range hypothesis at a concrete offset `k + off`. -/
local macro "extract_branch" h:ident : tactic =>
  `(tactic|
    repeat first
      | with_reducible exact $h
      | (rw [Nat.add_sub_cancel_left] at $h:ident
         with_reducible exact $h)
      | rw [ite_eq_left (by omega)] at $h:ident
      | rw [ite_eq_right (by omega)] at $h:ident)

/-! ### Part 1: Extracting sub-block clauses from `(tbl.formula x).eval σ = true` -/

private theorem eval_indep_blocks (tbl : LinTable) (x : List Bool) (σ : ℕ → Bool)
    (hsat : (tbl.formula x).eval σ = true) :
    (∀ idx < tbl.blk0Size x.length, (tbl.blk0Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk1Size x.length, (tbl.blk1Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk2Size x.length, (tbl.blk2Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk3Size x.length, (tbl.blk3Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk4Size x.length, (tbl.blk4Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk5aSize x.length, (tbl.blk5aCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk5bSize x.length, (tbl.blk5bCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk6aSize x.length, (tbl.blk6aCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk6bSize x.length, (tbl.blk6bCl x.length idx).eval σ = true) := by
  have hmem (idx : ℕ) (hidx : idx < tbl.numIndepClauses x.length) :
      (tbl.indepClauseAt x.length idx).eval σ = true :=
    (CNF.eval_eq_true_iff σ (tbl.formula x)).1 hsat _ (by
      simp only [formula, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨idx, hidx, rfl⟩)
  let s0 := tbl.blk0Size x.length
  let s1 := s0 + tbl.blk1Size x.length
  let s2 := s1 + tbl.blk2Size x.length
  let s3 := s2 + tbl.blk3Size x.length
  let s4 := s3 + tbl.blk4Size x.length
  let s5a := s4 + tbl.blk5aSize x.length
  let s5b := s5a + tbl.blk5bSize x.length
  let s6a := s5b + tbl.blk6aSize x.length
  simp only [numIndepClauses, indepClauseAt, eval_ite_iff] at hmem
  rw [forall_lt_ite_lt (by omega : s0 ≤ s6a + tbl.blk6bSize x.length),
    forall_Ico_ite_lt (by omega : s0 ≤ s1) (by omega),
    forall_Ico_ite_lt (by omega : s1 ≤ s2) (by omega),
    forall_Ico_ite_lt (by omega : s2 ≤ s3) (by omega),
    forall_Ico_ite_lt (by omega : s3 ≤ s4) (by omega),
    forall_Ico_ite_lt (by omega : s4 ≤ s5a) (by omega),
    forall_Ico_ite_lt (by omega : s5a ≤ s5b) (by omega),
    forall_Ico_ite_lt (by omega : s5b ≤ s6a) (by omega),
    forall_Ico_shift] at hmem
  simpa only [s0, s1, s2, s3, s4, s5a, s5b, s6a, Nat.add_sub_cancel_left] using hmem

section Extract

variable (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool)

local notation "mN" => tbl.m n

private theorem eval_sort_work_of_blk5a
    (h5a : ∀ idx < tbl.blk5aSize n, (tbl.blk5aCl n idx).eval σ = true)
    {j : ℕ} (hj : j < tbl.k) (stage : ℕ) (hst : stage < mN) (h : ℕ) (hh : h < mN)
    (i : ℕ) (hi : i < 2 ^ mN) (sub : ℕ) (hsub : sub < 2 * mN + 5) (csel : ℕ) (hcs : csel < 24) :
    (tbl.sortCl n j mN stage h i sub csel).eval σ = true := by
  have h1 : j * mN + stage < tbl.k * mN := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hst
  have h2 : (j * mN + stage) * mN + h < tbl.k * mN * mN :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hh
  have h3 : ((j * mN + stage) * mN + h) * 2 ^ mN + i < tbl.k * mN * mN * 2 ^ mN :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h2 hi
  have h4 := Nat.mul_comm (2 * mN + 5) _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h3 hsub
  simpa only [blk5aCl, Nat.mul_add_mod_of_lt, Nat.mul_add_div_of_lt, ite_eq_left, hj, hst, hh, hi,
    hsub, hcs] using h5a
    (((((j * mN + stage) * mN + h) * 2 ^ mN + i) * (2 * mN + 5) + sub) * 24 + csel)
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h4 hcs)

private theorem eval_sort_in_of_blk5b
    (h5b : ∀ idx < tbl.blk5bSize n, (tbl.blk5bCl n idx).eval σ = true)
    (stage : ℕ) (hst : stage < mN + 1) (h : ℕ) (hh : h < mN + 1)
    (i : ℕ) (hi : i < 2 ^ (mN + 1)) (sub : ℕ) (hsub : sub < 2 * (mN + 1) + 5)
    (csel : ℕ) (hcs : csel < 24) :
    (tbl.sortCl n tbl.k (mN + 1) stage h i sub csel).eval σ = true := by
  have h1 := Nat.mul_comm (mN + 1) stage ▸ Nat.mul_add_lt_mul_of_lt_of_lt hst hh
  have h2 := Nat.mul_comm (2 ^ (mN + 1)) _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hi
  have h3 := Nat.mul_comm (2 * (mN + 1) + 5) _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h2 hsub
  simpa only [blk5bCl, Nat.mul_add_mod_of_lt, Nat.mul_add_div_of_lt, hst, hh, hi, hsub, hcs] using
    h5b ((((stage * (mN + 1) + h) * 2 ^ (mN + 1) + i) * (2 * (mN + 1) + 5) + sub) * 24 + csel)
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h3 hcs)

private theorem eval_adj_work_of_blk6a
    (h6a : ∀ idx < tbl.blk6aSize n, (tbl.blk6aCl n idx).eval σ = true)
    {j : ℕ} (hj : j < tbl.k) (u : ℕ) (hu : u < 2 ^ mN) (sub : ℕ) (hsub : sub < mN + 1)
    (csel : ℕ) (hcs : csel < 16) :
    (tbl.adjCl n j mN u sub csel).eval σ = true := by
  have h1 := Nat.mul_comm (2 ^ mN) j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hu
  have h2 := Nat.mul_comm (mN + 1) _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hsub
  simpa only [blk6aCl, Nat.mul_add_mod_of_lt, Nat.mul_add_div_of_lt, ite_eq_left, hj, hu, hsub,
    hcs] using h6a (((j * 2 ^ mN + u) * (mN + 1) + sub) * 16 + csel)
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h2 hcs)

private theorem eval_adj_in_of_blk6b
    (h6b : ∀ idx < tbl.blk6bSize n, (tbl.blk6bCl n idx).eval σ = true)
    (u : ℕ) (hu : u < 2 ^ (mN + 1)) (sub : ℕ) (hsub : sub < mN + 2) (csel : ℕ) (hcs : csel < 16) :
    (tbl.adjCl n tbl.k (mN + 1) u sub csel).eval σ = true := by
  have h1 := Nat.mul_comm (mN + 1 + 1) u ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hsub
  simpa only [blk6bCl, Nat.mul_add_mod_of_lt, Nat.mul_add_div_of_lt, ite_eq_left, hu, hsub,
    hcs] using h6b ((u * (mN + 1 + 1) + sub) * 16 + csel)
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hcs)

end Extract

private theorem eval_input_of_formula (tbl : LinTable) (x : List Bool) (σ : ℕ → Bool)
    (hsat : (tbl.formula x).eval σ = true) {p : ℕ} (hp : p < x.length) :
    σ (tbl.varIdx x.length p 8 tbl.k 0 (2 * (tbl.m x.length + 1) + 3)) = true ∧
    σ (tbl.varIdx x.length p 8 tbl.k 0 (2 * (tbl.m x.length + 1) + 4)) = x[p] := by
  have hnx := tbl.n_add_two_le_two_pow_m x.length
  have hpW : p < 2 ^ tbl.m x.length := by omega
  have hmem (sub : ℕ) (hsub : sub < 2) :
      (tbl.inputClauseAt x.length p (x.getD p false) sub).eval σ = true :=
    (CNF.eval_eq_true_iff σ (tbl.formula x)).1 hsat _ (by
      simp only [formula, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨2 * p + sub, by omega, by
        simp only [show (2 * p + sub) / 2 = p by omega, show (2 * p + sub) % 2 = sub by omega]⟩)
  refine ⟨?_, ?_⟩
  · simpa only [inputClauseAt, hpW, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] using
      hmem 0 (by omega)
  · simpa only [inputClauseAt, hpW, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      unitCl_eval_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      Option.getD_some] using hmem 1 (by omega)

/-! ### Part 2: Per-block soundness (`blk0`–`blk4`) -/

private theorem forbid_decide {tbl : LinTable} {n : ℕ} {σ : ℕ → Bool} {c b : Bool} {P : Prop}
    [Decidable P] {cl : Clause ℕ}
    (h : (if (c && !b) = true then cl else tbl.tautCl n).eval σ = true)
    (hb : b = decide P) (hc : c = true) (hfalse : cl.eval σ = true → False) : P :=
  of_decide_eq_true (hb ▸ match b, h with
    | true, _ => rfl
    | false, h =>
      absurd (by simpa only [hc, Bool.not_false, Bool.and_self, ↓reduceIte] using h) hfalse)

private theorem tr_div_mod {W S : ℕ} {t r : ℕ} (ht : t < W) (hr : r < S) :
    t * S + r < W * S ∧ (t * S + r) / S = t ∧ (t * S + r) % S = r := by
  rw [Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr]
  exact ⟨Nat.mul_comm S t ▸ Nat.mul_add_lt_mul_of_lt_of_lt ht hr, rfl, rfl⟩

private theorem jt_div_mod {K W S : ℕ} {j t r : ℕ} (hj : j < K) (ht : t < W) (hr : r < S) :
    ((j * W + t) * S + r) < K * W * S ∧
    ((j * W + t) * S + r) / S / W = j ∧
    ((j * W + t) * S + r) / S % W = t ∧
    ((j * W + t) * S + r) % S = r := by
  have h1 : j * W + t < K * W := Nat.mul_comm W j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ht
  rw [Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr,
    Nat.mul_add_div_of_lt _ ht, Nat.mul_add_mod_of_lt ht]
  exact ⟨Nat.mul_comm S _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hr, rfl, rfl, rfl⟩

section Soundness

variable {k : ℕ} {State : Type*} [DecidableEq State] (ctx : EquivCtx k State)

local notation "nC" => ctx.x.length
local notation "mC" => ctx.tbl.m ctx.x.length
local notation "vC" => ctx.tbl.varIdx ctx.x.length

private theorem blk0_sound (σ : ℕ → Bool)
    (hblk0 : ∀ idx < ctx.tbl.blk0Size nC, (ctx.tbl.blk0Cl nC idx).eval σ = true) :
    ∃ (trIdx : Fin (2 ^ mC) → Fin ctx.N) (outV : Fin (2 ^ mC) → Fin 3),
      (∀ (t : Fin (2 ^ mC)) (a : ℕ), a < ctx.N →
        σ (vC t.val 0 0 0 a) = decide (a = (trIdx t).val)) ∧
      (ctx.e.symm (trIdx ⟨0, Nat.two_pow_pos _⟩)).curState = some ctx.ntm.q₀ ∧
      (ctx.e.symm (trIdx ⟨2 ^ mC - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩)).curState =
        none ∧
      (∀ (t : ℕ) (ht : t + 1 < 2 ^ mC),
        (ctx.e.symm (trIdx ⟨t + 1, ht⟩)).curState =
          (ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.state) ∧
      outV ⟨0, Nat.two_pow_pos _⟩ = 0 ∧
      outV ⟨2 ^ mC - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ = 1 ∧
      ∀ (t : ℕ) (ht : t + 1 < 2 ^ mC),
        outV ⟨t + 1, ht⟩ =
          outViewStep (outV ⟨t, Nat.lt_of_succ_lt ht⟩)
            (ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.output := by
  have hper : ctx.tbl.blk0PerStep = 16 * ctx.N + ctx.N * ctx.N + 6 := by
    change ctx.N * (ctx.N + 16) + 6 = _
    ring
  have hstep (t : Fin (2 ^ mC)) (r : ℕ) (hr : r < ctx.tbl.blk0PerStep) := by
    have ⟨hlt, h1, h2⟩ := tr_div_mod t.isLt hr
    simpa only [blk0Cl, ofNTM_numTr, h1, h2, ite_eq_left t.isLt] using
      hblk0 (t.val * ctx.tbl.blk0PerStep + r) hlt
  choose trIdx htr using fun t : Fin (2 ^ mC) =>
    ((ctx.tbl.oneHotCl_eval_iff nC t.val 0 1 ctx.N ctx.one_le_N σ).1 fun idx hidx csel hcsel => by
      simpa only [ite_eq_left (show idx * 5 + csel < 5 * ctx.N by omega),
        Nat.mul_add_div_of_lt _ hcsel, Nat.mul_add_mod_of_lt hcsel] using
        hstep t (idx * 5 + csel) (by omega)).imp fun _ h => h.1
  choose outV hout hout0 houtL using fun t : Fin (2 ^ mC) =>
    (blk0OutVCl_eval_iff ctx.tbl nC t.val σ).1 fun c hc => by
      have h := hstep t (7 * ctx.N + ctx.N * ctx.N + c) (by omega)
      extract_branch h
  have htr_f (t : Fin (2 ^ mC)) (h : σ (vC t.val 0 0 0 (trIdx t).val) = false) : False :=
    Bool.noConfusion (((htr t _ (trIdx t).isLt).trans (decide_eq_true rfl)).symm.trans h)
  have hout_f (t : Fin (2 ^ mC)) (h : σ (vC t.val 2 0 0 (outV t).val) = false) : False :=
    Bool.noConfusion (((hout t _ (outV t).isLt).trans (decide_eq_true rfl)).symm.trans h)
  let tL : Fin (2 ^ mC) := ⟨2 ^ mC - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩
  have h2m_pos := Nat.two_pow_pos mC
  have htL_eq : tL.val + 1 = 2 ^ mC := Nat.sub_add_cancel h2m_pos
  refine ⟨trIdx, outV, htr, ?_, ?_, ?_, hout0 ⟨0, h2m_pos⟩ rfl, houtL tL htL_eq, ?_⟩
  · have hcl := hstep ⟨0, h2m_pos⟩ (5 * ctx.N + (trIdx ⟨0, h2m_pos⟩).val) (by omega)
    extract_branch hcl
    rw [Nat.add_sub_cancel_left] at hcl
    exact forbid_decide hcl (ctx.initOk_getD (trIdx ⟨0, h2m_pos⟩).isLt) rfl
      (htr_f ⟨0, h2m_pos⟩ ∘ (unitCl_eval_iff ..).1)
  · have hcl := hstep tL (6 * ctx.N + (trIdx tL).val) (by omega)
    extract_branch hcl
    rw [Nat.add_sub_cancel_left] at hcl
    exact forbid_decide hcl (ctx.acceptOk_getD (trIdx tL).isLt) (beq_iff_eq.2 htL_eq)
      (htr_f tL ∘ (unitCl_eval_iff ..).1)
  · intro t ht
    let tF : Fin (2 ^ mC) := ⟨t, Nat.lt_of_succ_lt ht⟩
    let t1 : Fin (2 ^ mC) := ⟨t + 1, ht⟩
    have hNN := (tr_div_mod (trIdx tF).isLt (trIdx t1).isLt).1
    have hcl := hstep tF (7 * ctx.N + ((trIdx tF).val * ctx.N + (trIdx t1).val)) (by omega)
    extract_branch hcl
    rw [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ (trIdx t1).isLt,
      Nat.mul_add_mod_of_lt (trIdx t1).isLt] at hcl
    exact forbid_decide hcl (ctx.stepStateOk_getD (trIdx tF).isLt (trIdx t1).isLt)
      (decide_eq_true ht) fun h => ((binCl_eval_iff ..).1 h).elim (htr_f tF) (htr_f t1)
  · intro t ht
    let tF : Fin (2 ^ mC) := ⟨t, Nat.lt_of_succ_lt ht⟩
    let t1 : Fin (2 ^ mC) := ⟨t + 1, ht⟩
    have h3N := (jt_div_mod (outV tF).isLt (trIdx tF).isLt (outV t1).isLt).1
    have hcl := hstep tF (7 * ctx.N + ctx.N * ctx.N + 6 +
      (((outV tF).val * ctx.N + (trIdx tF).val) * 3 + (outV t1).val)) (by omega)
    extract_branch hcl
    rw [Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt (outV t1).isLt,
      Nat.mul_add_div_of_lt _ (outV t1).isLt, Nat.mul_add_mod_of_lt (trIdx tF).isLt,
      Nat.mul_add_div_of_lt _ (trIdx tF).isLt] at hcl
    exact forbid_decide hcl (ctx.outStepOk_getD (outV tF).isLt (trIdx tF).isLt (outV t1).isLt)
      ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true ht, decide_eq_true (outV tF).isLt⟩)
      fun h => ((triCl_eval_iff ..).1 h).elim (hout_f tF) (·.elim (htr_f tF) (hout_f t1))

private theorem blk1_head_step (σ : ℕ → Bool) (trIdx : Fin (2 ^ mC) → Fin ctx.N)
    {t : ℕ} (ht : t + 1 < 2 ^ mC)
    (hdir : ∀ d < 3, σ (vC t 4 0 0 d) =
      decide (signCode (ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.inputTape = d))
    (hctrl : ∀ c < 24, (ctx.tbl.blk1CtrlCl (nC) t c).eval σ = true)
    (hbit : ∀ b < mC + 1, ∀ c < 28, (ctx.tbl.blk1BitCl (nC) t b c).eval σ = true) :
    let inPosNat u := Nat.ofBits fun b : Fin (mC + 1) => σ (vC u 3 0 0 b)
    let d := signCode (ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.inputTape
    inPosNat (t + 1) =
      if d = 0 then (if inPosNat t = 0 then 0 else inPosNat t - 1)
      else if d = 1 then inPosNat t
      else (if inPosNat t = nC + 1 then nC + 1 else inPosNat t + 1) := by
  intro inPosNat d
  have hnx : nC + 2 ≤ 2 ^ mC := ctx.tbl.n_add_two_le_two_pow_m (nC)
  have hpow1 : 2 ^ (mC + 1) = 2 ^ mC * 2 := pow_succ 2 (mC)
  have hbit_spec (b : ℕ) (hb : b < mC + 1) :=
    (blk1BitCl_eval_iff ctx.tbl (nC) t b hb σ).1 (hbit b hb)
  obtain ⟨hz0, hm0, hic0, hdc0, hnoI, hnoD, hd0Z, hd2M, hst1, hstF, hincF, hdecF⟩ :=
    (blk1CtrlCl_eval_iff ctx.tbl (nC) t σ).1 hctrl
  have hinZ : σ (vC t 5 0 0 (mC + 1)) = decide (inPosNat t = 0) :=
    prefixAndNot_val_eq (mC + 1) (fun b => σ (vC t 3 0 0 b))
      (fun b => σ (vC t 5 0 0 b)) hz0 fun b hb => (hbit_spec b hb).2.1
  have hinM : σ (vC t 5 0 1 (mC + 1)) = decide (inPosNat t = nC + 1) :=
    (prefixAndEq_val_eq (mC + 1) (fun b => σ (vC t 3 0 0 b))
      (nC + 1).testBit (fun b => σ (vC t 5 0 1 b)) hm0
      fun b hb => (hbit_spec b hb).2.2.1).trans
      (congrArg (fun u => decide (inPosNat t = u)) (ofBits_eq_of_testBit (by omega) fun _ => rfl))
  simp only [hst1, hd0Z, hd2M, hdir 0 (by omega), hdir 1 (by omega), hdir 2 (by omega),
    hinZ, hinM] at hstF hincF hdecF
  obtain ⟨hstay, hinc, hdec⟩ := headStep_clauses_sound ctx.tbl (nC) (mC + 1) σ
    (fun b => vC t 3 0 0 b) (fun b => vC (t + 1) 3 0 0 b)
    (fun b => vC t 5 0 2 b) (fun b => vC t 5 0 3 b)
    (fun b => vC t 5 0 4 b) (fun b => vC t 5 0 5 b)
    (vC t 5 0 6 0) (vC t 5 0 6 1) (vC t 5 0 6 2) hic0 hdc0 (hnoI ht) (hnoD ht)
    fun b hb c hc => (hbit_spec b hb).2.2.2 ht c hc
  have hd_lt : d < 3 := signCode_lt _
  split_ifs with hd0 h0 hd1 hm'
  · exact (hstay (hstF.trans (by simp [d, hd0, h0]))).trans h0
  · exact Nat.eq_sub_of_add_eq (hdec (hdecF.trans (by simp [d, hd0, h0])))
  · exact hstay (hstF.trans (by simp [d, hd1]))
  · exact (hstay (hstF.trans (by simp [d, show d = 2 by omega, hm']))).trans hm'
  · exact hinc (hincF.trans (by simp [d, show d = 2 by omega, hm']))

private theorem blk1_sound (σ : ℕ → Bool) (trIdx : Fin (2 ^ mC) → Fin ctx.N)
    (htr : ∀ (t : Fin (2 ^ mC)) (a : ℕ), a < ctx.N →
      σ (vC t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk1 : ∀ idx < ctx.tbl.blk1Size (nC), (ctx.tbl.blk1Cl (nC) idx).eval σ = true) :
    ∃ inPos : Fin (2 ^ mC) → Fin (nC + 2),
      (∀ (t : Fin (2 ^ mC)) (b : ℕ), b < mC + 1 →
        σ (vC t.val 3 0 0 b) = (inPos t).val.testBit b) ∧
      (∀ t : Fin (2 ^ mC),
        σ (vC t.val 4 0 0 3) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).1 ∧
        σ (vC t.val 4 0 0 4) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).2) ∧
      inPos ⟨0, Nat.two_pow_pos _⟩ = 1 ∧
      ∀ (t : ℕ) (ht : t + 1 < 2 ^ mC),
        inPos ⟨t + 1, ht⟩ =
          moveInputPos (inPos ⟨t, Nat.lt_of_succ_lt ht⟩)
            (ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.inputTape := by
  have hper : ctx.tbl.blk1PerStep nC = 5 * ctx.N + 28 * (mC + 1) + 24 := rfl
  have hstep (t : Fin (2 ^ mC)) (r : ℕ) (hr : r < ctx.tbl.blk1PerStep nC) := by
    have ⟨hlt, h1, h2⟩ := tr_div_mod t.isLt hr
    simpa only [blk1Cl, ofNTM_numTr, h1, h2, ite_eq_left t.isLt] using
      hblk1 (t.val * ctx.tbl.blk1PerStep nC + r) hlt
  have hdir (t : Fin (2 ^ mC)) (d : ℕ) (hd : d < 3) :
      σ (vC t.val 4 0 0 d) =
        decide (signCode (ctx.e.symm (trIdx t)).action.inputTape = d) := by
    have ha := (trIdx t).isLt
    have hcl := hstep t ((trIdx t).val * 3 + d) (by omega)
    rw [ite_eq_left (by omega), Nat.mul_add_div_of_lt _ hd, Nat.mul_add_mod_of_lt hd] at hcl
    exact (eq_of_binCl_tr_eval hcl (htr t _ ha)).trans
      (by simpa only [Fin.eta] using ctx.inDirOk_getD ha hd)
  have hinSym (t : Fin (2 ^ mC)) :
      σ (vC t.val 4 0 0 3) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).1 ∧
      σ (vC t.val 4 0 0 4) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).2 := by
    have ha := (trIdx t).isLt
    have h0 := hstep t (3 * ctx.N + (trIdx t).val) (by omega)
    have h1 := hstep t (4 * ctx.N + (trIdx t).val) (by omega)
    extract_branch h0
    extract_branch h1
    rw [Nat.add_sub_cancel_left] at h0 h1
    exact ⟨(eq_of_binCl_tr_eval h0 (htr t _ ha)).trans
        (by simpa only [Fin.eta] using (ctx.inRead_getD ha).1),
      (eq_of_binCl_tr_eval h1 (htr t _ ha)).trans
        (by simpa only [Fin.eta] using (ctx.inRead_getD ha).2)⟩
  have hbit (t : Fin (2 ^ mC)) (b : ℕ) (hb : b < mC + 1) (c : ℕ) (hc : c < 28) :
      (ctx.tbl.blk1BitCl (nC) t.val b c).eval σ = true := by
    have h := hstep t (5 * ctx.N + 24 + (b * 28 + c)) (by omega)
    extract_branch h
    rwa [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hc, Nat.mul_add_mod_of_lt hc] at h
  let inPosNat (t : ℕ) : ℕ := Nat.ofBits fun b : Fin (mC + 1) => σ (vC t 3 0 0 b)
  have hinit0 : inPosNat 0 = 1 :=
    ofBits_eq_of_testBit (Nat.one_lt_two_pow (Nat.succ_ne_zero (mC))) fun ⟨b, hb⟩ => by
      rw [((blk1BitCl_eval_iff ctx.tbl (nC) 0 b hb σ).1
        (hbit ⟨0, Nat.two_pow_pos _⟩ b hb)).1 rfl]
      cases b <;> simp [Nat.testBit_succ]
  have hstep_nat (t : ℕ) (ht : t + 1 < 2 ^ mC) :=
    blk1_head_step ctx σ trIdx ht (hdir ⟨t, Nat.lt_of_succ_lt ht⟩)
      (fun c hc => by
        have h := hstep ⟨t, Nat.lt_of_succ_lt ht⟩ (5 * ctx.N + c) (by omega)
        extract_branch h)
      (hbit ⟨t, Nat.lt_of_succ_lt ht⟩)
  have hinPos_lt : ∀ t < 2 ^ mC, inPosNat t < nC + 2 :=
    fun t => Nat.rec (fun _ => hinit0 ▸ by omega)
      (fun t ih ht => by
        have hih := ih (by omega)
        have hst := hstep_nat t ht
        dsimp only [inPosNat] at hih hst ⊢
        rw [hst]
        split_ifs <;> omega) t
  refine ⟨fun t => ⟨inPosNat t.val, hinPos_lt t.val t.isLt⟩,
    fun t b hb => (Nat.testBit_ofBits_lt
      (fun b : Fin (mC + 1) => σ (vC t.val 3 0 0 b)) b hb).symm,
    hinSym, Fin.ext hinit0, fun t ht => Fin.ext ((hstep_nat t ht).trans
      (moveInputPos_val_cases ⟨inPosNat t, hinPos_lt t (Nat.lt_of_succ_lt ht)⟩ _).symm)⟩

private theorem blk2_sound (σ : ℕ → Bool) (trIdx : Fin (2 ^ mC) → Fin ctx.N)
    (htr : ∀ (t : Fin (2 ^ mC)) (a : ℕ), a < ctx.N →
      σ (vC t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk2 : ∀ idx < ctx.tbl.blk2Size (nC), (ctx.tbl.blk2Cl (nC) idx).eval σ = true) :
    let workPos : Fin k → Fin (2 ^ mC) → Fin (2 ^ (mC + 1)) :=
      fun j t => ⟨Nat.ofBits fun b : Fin (mC + 1) => σ (vC t.val 6 j.val 0 b),
        Nat.ofBits_lt_two_pow _⟩
    (∀ j : Fin k, (workPos j ⟨0, Nat.two_pow_pos _⟩).val = 2 ^ mC) ∧
    ∀ (j : Fin k) (t : ℕ) (ht : t + 1 < 2 ^ mC),
      ((workPos j ⟨t + 1, ht⟩).val : ℤ) =
        ((workPos j ⟨t, Nat.lt_of_succ_lt ht⟩).val : ℤ) +
          ((ctx.e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.workTapes j).2 := by
  intro workPos
  have hper : ctx.tbl.blk2PerStep nC = 3 * ctx.N + 22 * (mC + 1) + 4 := rfl
  have hstep (j : Fin k) (t : Fin (2 ^ mC)) (r : ℕ) (hr : r < ctx.tbl.blk2PerStep (nC)) := by
    have ⟨hlt, h1, h2, h3⟩ := jt_div_mod j.isLt t.isLt hr
    simpa only [blk2Cl, ofNTM_numTr, ofNTM_k, h1, h2, h3, j.isLt, t.isLt, decide_true,
      Bool.and_self, ↓reduceIte] using
      hblk2 ((j.val * 2 ^ mC + t.val) * ctx.tbl.blk2PerStep (nC) + r) hlt
  have hwkDir (j : Fin k) (t : Fin (2 ^ mC)) (d : ℕ) (hd : d < 3) :
      σ (vC t.val 6 j.val 1 d) =
        decide (signCode ((ctx.e.symm (trIdx t)).action.workTapes j).2 = d) := by
    have ha := (trIdx t).isLt
    have hcl := hstep j t ((trIdx t).val * 3 + d) (by omega)
    rw [ite_eq_left (by omega), Nat.mul_add_div_of_lt _ hd, Nat.mul_add_mod_of_lt hd] at hcl
    exact (eq_of_binCl_tr_eval hcl (htr t _ ha)).trans
      (by simpa only [Fin.eta] using ctx.wkDirOk_getD j.isLt ha hd)
  have hbit_spec (j : Fin k) (t : Fin (2 ^ mC)) (b : ℕ) (hb : b < mC + 1) :=
    (blk2BitCl_eval_iff ctx.tbl (nC) j.val t.val b hb σ).1 fun c hc => by
      have h := hstep j t (3 * ctx.N + 4 + (b * 22 + c)) (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
        Nat.mul_add_div_of_lt _ hc, Nat.mul_add_mod_of_lt hc] at h
  constructor
  · intro j
    refine ofBits_eq_of_testBit (k := mC + 1)
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self (mC))) fun ⟨b, hb⟩ => ?_
    rw [(hbit_spec j ⟨0, Nat.two_pow_pos _⟩ b hb).1 rfl, Nat.testBit_two_pow]
    exact Bool.eq_iff_iff.2 (beq_iff_eq.trans (eq_comm.trans (Iff.of_eq decide_eq_true_eq).symm))
  · intro j t ht
    let tF : Fin (2 ^ mC) := ⟨t, Nat.lt_of_succ_lt ht⟩
    obtain ⟨hic0, hdc0, hnoI, hnoD⟩ :=
      (blk2CtrlCl_eval_iff ctx.tbl (nC) j.val t σ).1 fun c hc => by
        have h := hstep j tF (3 * ctx.N + c) (by omega)
        extract_branch h
    obtain ⟨hstay, hinc, hdec⟩ := headStep_clauses_sound ctx.tbl (nC) (mC + 1) σ
      (fun b => vC t 6 j.val 0 b) (fun b => vC (t + 1) 6 j.val 0 b)
      (fun b => vC t 7 j.val 0 b) (fun b => vC t 7 j.val 1 b)
      (fun b => vC t 7 j.val 2 b) (fun b => vC t 7 j.val 3 b)
      (vC t 6 j.val 1 1) (vC t 6 j.val 1 2) (vC t 6 j.val 1 0)
      hic0 hdc0 (hnoI ht) (hnoD ht) fun b hb c hc => (hbit_spec j tF b hb).2 ht c hc
    cases hsign : ((ctx.e.symm (trIdx tF)).action.workTapes j).2 with
    | zero =>
      simpa only [SignType.zero_eq_zero, SignType.coe_zero, add_zero, workPos, tF] using
        congrArg Nat.cast (hstay ((hwkDir j tF 1 (by omega)).trans (by simp [hsign, signCode])))
    | neg =>
      have := hdec ((hwkDir j tF 0 (by omega)).trans (by simp [hsign, signCode]))
      simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, workPos]
      omega
    | pos =>
      have := hinc ((hwkDir j tF 2 (by omega)).trans (by simp [hsign, signCode]))
      simp only [SignType.pos_eq_one, SignType.coe_one, workPos]
      omega

private theorem blk3_sound (σ : ℕ → Bool) (trIdx : Fin (2 ^ mC) → Fin ctx.N)
    (htr : ∀ (t : Fin (2 ^ mC)) (a : ℕ), a < ctx.N →
      σ (vC t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk3 : ∀ idx < ctx.tbl.blk3Size (nC), (ctx.tbl.blk3Cl (nC) idx).eval σ = true)
    (j : Fin k) (t : Fin (2 ^ mC)) :
    decodeTapeRec ctx.tbl (nC) j.val (mC) 0 t.val σ =
      ⟨⟨Nat.ofBits fun b : Fin (mC + 1) => σ (vC t.val 6 j.val 0 b),
        Nat.ofBits_lt_two_pow _⟩,
       t, (ctx.e.symm (trIdx t)).workSyms j, (ctx.e.symm (trIdx t)).writtenSym j⟩ := by
  have hper : ctx.tbl.blk3PerStep (nC) = 3 * (mC + 1) + 4 * ctx.N := rfl
  have hstep (r : ℕ) (hr : r < ctx.tbl.blk3PerStep (nC)) := by
    have ⟨hlt, h1, h2, h3⟩ := jt_div_mod j.isLt t.isLt hr
    simpa only [blk3Cl, ofNTM_numTr, ofNTM_k, h1, h2, h3, j.isLt, t.isLt, decide_true,
      Bool.and_self, ↓reduceIte] using
      hblk3 ((j.val * 2 ^ mC + t.val) * ctx.tbl.blk3PerStep (nC) + r) hlt
  have ha := (trIdx t).isLt
  have hsym (c : ℕ) (hc : c < 4) := by
    have hcl := hstep (3 * (mC + 1) + ((trIdx t).val * 4 + c)) (by omega)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hc,
      Nat.mul_add_mod_of_lt hc] at hcl
    exact hcl
  have hr0 := (eq_of_binCl_tr_eval
    (by simpa only [beq_self_eq_true, ↓reduceIte] using hsym 0 (by omega)) (htr t _ ha)).trans
      (by simpa only [Fin.eta] using (ctx.wkRead_getD j.isLt ha).1)
  have hr1 := (eq_of_binCl_tr_eval
    (by simpa only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] using
      hsym 1 (by omega)) (htr t _ ha)).trans
      (by simpa only [Fin.eta] using (ctx.wkRead_getD j.isLt ha).2)
  have hw0 := (eq_of_binCl_tr_eval
    (by simpa only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] using
      hsym 2 (by omega)) (htr t _ ha)).trans
      (by simpa only [Fin.eta] using (ctx.wkWrite_getD j.isLt ha).1)
  have hw1 := (eq_of_binCl_tr_eval
    (by simpa only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using
      hsym 3 (by omega)) (htr t _ ha)).trans
      (by simpa only [Fin.eta] using (ctx.wkWrite_getD j.isLt ha).2)
  refine TapeRec.ext (Fin.ext (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ =>
      (ctx.tbl.eqCl_eval_iff nC σ _ _).1 fun o ho => ?_)))
    (Fin.ext (ofBits_eq_of_testBit t.isLt fun ⟨b, hb⟩ => ?_))
    ((congrArg₂ decodeOptBoolBits hr0 hr1).trans (decodeOptBoolBits_optBoolBits _))
    ((congrArg₂ decodeOptBoolBits hw0 hw1).trans (decodeOptBoolBits_optBoolBits _))
  · have hcl := hstep (b * 3 + (1 + o)) (by omega)
    rwa [ite_eq_left (by omega), Nat.mul_add_div_of_lt _ (by omega : 1 + o < 3),
      Nat.mul_add_mod_of_lt (by omega : 1 + o < 3),
      ite_eq_right (by simp [beq_eq_false_iff_ne.2 (show 1 + o ≠ 0 by omega)]),
      Nat.add_sub_cancel_left] at hcl
  · have hcl := hstep (b * 3 + 0) (by omega)
    rw [ite_eq_left (by omega), Nat.mul_add_div_of_lt _ (by omega : 0 < 3),
      Nat.mul_add_mod_of_lt (by omega : 0 < 3)] at hcl
    simpa only [beq_self_eq_true, hb, ↓reduceIte, unitCl_eval_iff] using hcl

private theorem blk4_inRead_sound (σ : ℕ → Bool) (trIdx : Fin (2 ^ mC) → Fin ctx.N)
    (inPos : Fin (2 ^ mC) → Fin (nC + 2))
    (hinPos_bit : ∀ (t : Fin (2 ^ mC)) (b : ℕ), b < mC + 1 →
      σ (vC t.val 3 0 0 b) = (inPos t).val.testBit b)
    (hinSym : ∀ t : Fin (2 ^ mC),
      σ (vC t.val 4 0 0 3) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).1 ∧
      σ (vC t.val 4 0 0 4) = (optBoolBits (ctx.e.symm (trIdx t)).inSym).2)
    (hblk4 : ∀ idx < ctx.tbl.blk4Size (nC), (ctx.tbl.blk4Cl (nC) idx).eval σ = true)
    (h5b : ∀ idx < ctx.tbl.blk5bSize (nC), (ctx.tbl.blk5bCl (nC) idx).eval σ = true)
    (h6b : ∀ idx < ctx.tbl.blk6bSize (nC), (ctx.tbl.blk6bCl (nC) idx).eval σ = true)
    (hinp : ∀ p (_ : p < nC),
      σ (vC p 8 k 0 (2 * (mC + 1) + 3)) = true ∧
      σ (vC p 8 k 0 (2 * (mC + 1) + 4)) = ctx.x[p]) :
    ∀ t : Fin (2 ^ mC), (ctx.e.symm (trIdx t)).inSym = inputSymAt ctx.x (inPos t).val := by
  have hper : ctx.tbl.blk4PerStep nC = 5 * (mC + 2) + 14 := rfl
  have hnx : nC + 2 ≤ 2 ^ mC := ctx.tbl.n_add_two_le_two_pow_m nC
  have hp1 : 2 ^ (mC + 1) = 2 ^ mC * 2 := pow_succ 2 mC
  have hp2 : 2 ^ (mC + 2) = 2 ^ (mC + 1) * 2 := pow_succ 2 (mC + 1)
  have hstep (p : Fin (2 ^ mC)) (r : ℕ) (hr : r < ctx.tbl.blk4PerStep nC) := by
    have ⟨hlt, h1, h2⟩ := tr_div_mod p.isLt hr
    simpa only [blk4Cl, h1, h2, ite_eq_left p.isLt] using
      hblk4 (p.val * ctx.tbl.blk4PerStep nC + r) hlt
  have hbit (p : Fin (2 ^ mC)) (b : ℕ) (hb : b < mC + 2) :=
    (blk4BitCl_eval_iff ctx.tbl nC p.val b σ).1 fun c hc => by
      simpa only [ite_eq_left (by omega : b * 5 + c < 5 * (mC + 2)), Nat.mul_add_div_of_lt _ hc,
        Nat.mul_add_mod_of_lt hc] using hstep p (b * 5 + c) (by omega)
  have hsym (p : Fin (2 ^ mC)) :=
    (blk4SymCl_eval_iff ctx.tbl nC p.val σ).1 fun c hc => by
      simpa only [ite_eq_right (by omega : ¬5 * (mC + 2) + c < 5 * (mC + 2)),
        Nat.add_sub_cancel_left] using hstep p (5 * (mC + 2) + c) (by omega)
  simp only [ofNTM_k] at hbit hsym
  obtain ⟨hin_first, hin_adj⟩ := adjCl_sound ctx.tbl nC k (mC + 1) σ (Nat.lt_succ_self k)
    (eval_adj_in_of_blk6b ctx.tbl nC σ h6b)
  refine (inRead_iff_exists_inputSortValid ctx.x hnx inPos
    (fun t => (ctx.e.symm (trIdx t)).inSym)).2
    ⟨fun ℓ i => decodeTapeRec ctx.tbl nC k (mC + 1) ℓ.val i.val σ, ?_, ?_,
      sort_layers_sound ctx.tbl nC k (mC + 1) σ (Nat.lt_succ_self k)
        (eval_sort_in_of_blk5b ctx.tbl nC σ h5b), hin_first, hin_adj⟩
  · intro p
    have hp := p.isLt
    obtain ⟨hr0, hr1, hge, -⟩ := hsym p
    split_ifs with hpn <;>
      refine TapeRec.ext
        (Fin.ext (ofBits_eq_of_testBit (by omega) fun ⟨b, hb⟩ =>
          (hbit p b hb).2.1.trans (by simp [hpn])))
        (Fin.ext (ofBits_eq_of_testBit (Nat.two_pow_pos _) fun ⟨b, hb⟩ =>
          ((hbit p b (by omega)).1 hb).trans (Nat.zero_testBit b).symm))
        (congrArg₂ decodeOptBoolBits hr0 hr1) ?_
    · exact (congrArg₂ decodeOptBoolBits (hinp p.val hpn).1 (hinp p.val hpn).2).trans
        (by cases ctx.x[p.val] <;> rfl)
    · have h := hge (Nat.le_of_not_lt hpn)
      exact congrArg₂ decodeOptBoolBits h.1 h.2
  · intro t
    obtain ⟨_, _, _, hr0, hr1, hw0, hw1⟩ := hsym t
    have ⟨h1, ht⟩ : (inPos t).val < nC + 2 ∧ t.val < 2 ^ mC := ⟨(inPos t).isLt, t.isLt⟩
    let s := hinSym t
    have hd := decodeOptBoolBits_optBoolBits (ctx.e.symm (trIdx t)).inSym
    exact TapeRec.ext
      (Fin.ext (ofBits_eq_of_testBit (k := mC + 2) (v := (inPos t).val) (by omega) fun ⟨b, hb⟩ =>
        if hbl : b < mC + 1 then ((hbit t b hb).2.2.2.2 hbl).trans (hinPos_bit t b hbl)
        else (show b = mC + 1 by omega) ▸ ((hbit t (mC + 1) (by omega)).2.2.2.1 (lt_irrefl _)).trans
          (Nat.testBit_lt_two_pow (show (inPos t).val < 2 ^ (mC + 1) by omega)).symm))
      (Fin.ext (ofBits_eq_of_testBit (k := mC + 1) (by omega) fun ⟨b, hb⟩ =>
        (hbit t b (by omega)).2.2.1 hb))
      ((congrArg₂ decodeOptBoolBits (hr0.trans s.1) (hr1.trans s.2)).trans hd)
      ((congrArg₂ decodeOptBoolBits (hw0.trans s.1) (hw1.trans s.2)).trans hd)

end Soundness

/-- Soundness: any satisfying assignment of `ctx.tbl.formula ctx.x` yields a valid
`BitonicTraceWitness`. -/
public theorem witness_of_satisfiable {k : ℕ} {State : Type*} [DecidableEq State]
    (ctx : EquivCtx k State) (hsat : (ctx.tbl.formula ctx.x).Satisfiable) :
    ∃ w : BitonicTraceWitness ctx.ntm ctx.x (ctx.tbl.m ctx.x.length),
      w.Valid (ctx.tbl.one_le_m ctx.x.length) := by
  let n := ctx.x.length
  let m := ctx.tbl.m n
  obtain ⟨σ, hσ⟩ := hsat
  obtain ⟨h0, h1, h2, h3, h4, h5a, h5b, h6a, h6b⟩ := eval_indep_blocks ctx.tbl ctx.x σ hσ
  obtain ⟨trIdx, outV, htr, hinit_s, hacc_s, hstep_s, hinit_o, hacc_o, hstep_o⟩ :=
    blk0_sound ctx σ h0
  obtain ⟨inPos, hinPos_bit, hinSym, hinit_ip, hstep_ip⟩ := blk1_sound ctx σ trIdx htr h1
  obtain ⟨hinit_wp, hstep_wp⟩ := blk2_sound ctx σ trIdx htr h2
  have hwk_adj := fun j : Fin k => adjCl_sound ctx.tbl n j.val m σ (Nat.lt_succ_of_lt j.isLt)
    (eval_adj_work_of_blk6a ctx.tbl n σ h6a j.isLt)
  refine ⟨⟨fun t => ctx.e.symm (trIdx t), outV, inPos,
      fun j t => ⟨Nat.ofBits fun b : Fin (m + 1) => σ (ctx.tbl.varIdx n t.val 6 j.val 0 b),
        Nat.ofBits_lt_two_pow _⟩,
      fun j ℓ i => decodeTapeRec ctx.tbl n j.val m ℓ.val i.val σ⟩,
    ⟨hinit_s, hinit_o, hinit_ip, hinit_wp, hacc_s, hacc_o, hstep_s, hstep_o, hstep_ip, hstep_wp,
      blk4_inRead_sound ctx σ trIdx inPos hinPos_bit hinSym h4 h5b h6b
        (fun _ hp => eval_input_of_formula ctx.tbl ctx.x σ hσ hp),
      blk3_sound ctx σ trIdx htr h3,
      fun j ℓ => sort_layers_sound ctx.tbl n j.val m σ (Nat.lt_succ_of_lt j.isLt)
        (eval_sort_work_of_blk5a ctx.tbl n σ h5a j.isLt) ℓ,
      fun j => (hwk_adj j).1, fun j => (hwk_adj j).2⟩⟩

end Cslib.Complexity.TimeSpace.BitonicEquiv
