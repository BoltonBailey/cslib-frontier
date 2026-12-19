/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Randomized.Law
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformLoopExit
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Las Vegas Rejection-Sampling Loop on the Randomized Word RAM

Generic `ExecRandLaw` → `ExecCodeDist` wrapper (`execCodeDist_of_execRandLaw`) and conditional
uniformity theorem (`execCodeDist_rejectionLoop`) for `rejectionLoopCode flagReg oneReg trialCode`,
wrapping any single-trial uniform-sampling + deterministic-check `Code B r` into a geometric
Las Vegas rejection loop with expected cost `≤ 2 * T_trial + 8` and exit distribution
`PMF.uniformOfFinset E hE`.

## Main definitions

* `Cslib.WordRAM.rejectionLoopCode`: initializes `flagReg` to `0` and `oneReg` to `1`, then runs
  `Code.loop (.lt flagReg oneReg) trial`.

## Main results

* `Cslib.WordRAM.execCodeDist_of_execRandLaw`: lift `ExecRandLaw` to `ExecCodeDist`.
* `Cslib.WordRAM.execCodeDist_rejectionLoop`: `2 * T_trial + 8` expected time and exact
  conditional-uniform exit law `PMF.uniformOfFinset E hE`.

## Implementation notes

* `Cslib.WordRAM.rejectionLoopCode_not_readsWidth`: width-freedom preservation for
  `rejectionLoopCode`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal Randomized

/-- Lift any `ExecRandLaw w c x P T R f μ` to an `ExecCodeDist w c x ν (T : ℝ≥0∞)` whose support
is bounded by `P` and `Data.Bounded w`, and whose `f`-image equals `μ`. -/
theorem execCodeDist_of_execRandLaw {B : Basis} {r w T R : ℕ} {α : Type}
    {c : Code B r} {x : Data r} {P : Data r → Prop} {f : Data r → α} {μ : PMF α}
    (hx : x.Bounded w) (h : ExecRandLaw w c x P T R f μ) :
    ∃ ν : PMF (Data r),
      ExecCodeDist w c x ν (T : ℝ≥0∞) ∧
      (∀ y ∈ ν.support, P y ∧ y.Bounded w) ∧
      ν.map f = μ := by
  obtain ⟨m, hm, _, hsup, hlaw⟩ := h
  refine ⟨(Prod.fst <$> m).eval, (ExecCodeDist.of_execRand hm).mono ?_, ?_, ?_⟩
  · exact (ProbComp.expect_mono_on_support fun z hz => Nat.cast_le.mpr (hsup z hz).2).trans_eq
      (ProbComp.expect_const m (T : ℝ≥0∞))
  · intro y hy
    supp_cases hy with ⟨z, hz, rfl⟩
    rw [ProbComp.support_eval] at hz
    exact ⟨(hsup z hz).1, hm.bounded hx hz⟩
  · simpa only [pmf_norm] using hlaw

/-- Wrap a trial `Code B r` (writing a `{0, 1}` exit flag to `flagReg` while preserving constant
`oneReg = 1`) into a Las Vegas rejection loop initializing `flagReg := 0`, `oneReg := 1`, and
iterating `Code.loop (.lt flagReg oneReg) trialCode`. -/
@[expose] def rejectionLoopCode {B : Basis} {r : ℕ}
    (flagReg oneReg : Fin r) (trialCode : Code B r) : Code B r :=
  .seq (.seq (.op (.const flagReg 0)) (.op (.const oneReg 1)))
    (.loop (.lt flagReg oneReg) trialCode)

/-- `rejectionLoopCode` preserves width-freedom of the inner trial `Code`. -/
theorem rejectionLoopCode_not_readsWidth {B : Basis} {r : ℕ}
    {flagReg oneReg : Fin r} {trialCode : Code B r}
    (h : ¬ trialCode.ReadsWidth) :
    ¬ (rejectionLoopCode flagReg oneReg trialCode).ReadsWidth := by
  simpa only [rejectionLoopCode, Code.ReadsWidth, Op.ReadsWidth, false_or] using h

/-- Exact conditional-uniformity and `2 * T_trial + 8` expected-time theorem for
`rejectionLoopCode flagReg oneReg trialCode`: every trial updates `obs : Data r → α` with law
`PMF.uniformOfFintype α`, preserves exit probability `≥ 1 / 2`, and sets
`flagReg = 1 ↔ obs y ∈ E`. -/
theorem execCodeDist_rejectionLoop {B : Basis} {r w T_trial : ℕ} {α : Type*}
    [Fintype α] [Nonempty α]
    {flagReg oneReg : Fin r} (hne : flagReg ≠ oneReg)
    (hw_pos : 0 < w)
    {trialCode : Code B r}
    {I Q : Data r → Prop} {obs : Data r → α} {E : Finset α} (hE : E.Nonempty)
    (hstep : ∀ z : Data r, z.Bounded w → I z →
      z.regs flagReg = 0 → z.regs oneReg = 1 →
      ∃ ν : PMF (Data r),
        ExecCodeDist w trialCode z ν (T_trial : ℝ≥0∞) ∧
        ν.map obs = Probability.PMF.uniformOfFintype α ∧
        (∀ y ∈ ν.support, y.Bounded w ∧ y.regs oneReg = 1 ∧
          (y.regs flagReg = 0 ∨ y.regs flagReg = 1) ∧
          (y.regs flagReg = 1 ↔ obs y ∈ E) ∧
          (y.regs flagReg = 0 → I y) ∧
          (y.regs flagReg = 1 → Q y)))
    (hp_half : (1 : ℝ≥0∞) / 2 ≤
      (Probability.PMF.uniformOfFintype α).toOuterMeasure {a | a ∈ E})
    {x : Data r} (hx_b : x.Bounded w)
    (hx_I : I (((x.set flagReg 0).set oneReg 1))) :
    ∃ μ : PMF (Data r),
      ExecCodeDist w (rejectionLoopCode flagReg oneReg trialCode) x μ
        ((2 * T_trial + 8 : ℕ) : ℝ≥0∞) ∧
      μ.map obs = Probability.PMF.uniformOfFinset E hE ∧
      (∀ y ∈ μ.support, Q y ∧ y.Bounded w ∧ y.regs flagReg = 1 ∧ y.regs oneReg = 1) := by
  classical
  let x1 : Data r := (x.set flagReg 0).set oneReg 1
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw_pos.ne'
  have hseq_init : ExecWithin w (.seq (.op (.const flagReg 0)) (.op (.const oneReg 1)) :
      Code B r) x x1 2 :=
    ⟨2, le_rfl, (Exec.op (y := x.set flagReg 0) (by
        simp only [Op.eval, Data.put, Fits, Nat.two_pow_pos, ↓reduceIte])).seq
      (Exec.op (y := x1) (by simp only [Op.eval, Data.put, Fits, h1_lt, x1, ↓reduceIte]))⟩
  have hx1_f : x1.regs flagReg = 0 := by grind
  have hx1_o : x1.regs oneReg = 1 := by grind
  let I' : Data r → Prop := fun z => z.Bounded w ∧ I z ∧ z.regs flagReg = 0 ∧ z.regs oneReg = 1
  let Q' : Data r → Prop := fun z => Q z ∧ z.Bounded w ∧ z.regs flagReg = 1 ∧ z.regs oneReg = 1
  let cond : Cond r := .lt flagReg oneReg
  let μ_body : Data r → PMF (Data r) := fun z =>
    if hz : I' z then (hstep z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).choose else PMF.pure z
  have hbody_spec : ∀ z, I' z →
      ExecCodeDist w trialCode z (μ_body z) (T_trial : ℝ≥0∞) ∧
      (μ_body z).map obs = Probability.PMF.uniformOfFintype α ∧
      (∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv cond.Holds I' Q' y ∧ (¬ cond.Holds y ↔ obs y ∈ E)) ∧
      (1 : ℝ≥0∞) / 2 ≤ (μ_body z).toOuterMeasure {y | ¬ cond.Holds y} := by
    intro z hz
    simp only [μ_body, dite_eq_left hz]
    set ν := (hstep z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).choose
    obtain ⟨hex, hlaw, hsup⟩ := (hstep z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).choose_spec
    have hinv_y : ∀ y ∈ ν.support,
        Probability.PMF.LoopStateInv cond.Holds I' Q' y ∧ (¬ cond.Holds y ↔ obs y ∈ E) := by
      intro y hy
      obtain ⟨hyb, hyo, hyf, hyiff, hyI, hyQ⟩ := hsup y hy
      rcases hyf with hf0 | hf1
      · exact ⟨Or.inl ⟨by grind, hyb, hyI hf0, hf0, hyo⟩, by grind⟩
      · exact ⟨Or.inr ⟨by grind, hyQ hf1, hyb, hf1, hyo⟩, by grind⟩
    refine ⟨hex, hlaw, hinv_y, (hlaw ▸ hp_half).trans ?_⟩
    exact (PMF.toOuterMeasure_map_apply ..).trans_le
      (ν.toOuterMeasure_mono fun y ⟨hyE, hys⟩ => (hinv_y y hys).2.mpr hyE)
  have hx1_I' : I' x1 := ⟨(hx_b.set (Nat.two_pow_pos w)).set h1_lt, hx_I, hx1_f, hx1_o⟩
  have hx1_cond : cond.Holds x1 := by grind
  have hloop := ExecCodeDist.loop_geometric (w := w) (cond := cond) (body := trialCode)
    I' Q' (by norm_num) (by norm_num) (μ_body := μ_body) (T_body := fun _ => (T_trial : ℝ≥0∞))
    (B_body := (T_trial : ℝ≥0∞)) (x := x1) (fun z hz _ => (hbody_spec z hz).1) (fun _ _ _ => le_rfl)
    (fun z hz _ y hy => ((hbody_spec z hz).2.2.1 y hy).1) (fun z hz _ => (hbody_spec z hz).2.2.2)
    (Or.inl ⟨hx1_cond, hx1_I'⟩)
  have hdiv : ((T_trial : ℝ≥0∞) + 2) / (1 / 2) = 2 * ((T_trial : ℝ≥0∞) + 2) := by
    rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
  refine ⟨Probability.PMF.loopExit cond.Holds μ_body x1,
    ((ExecCodeDist.of_execWithin hseq_init).seq_pure hloop).mono (le_of_eq ?_),
    Probability.PMF.loopExit_map_eq_uniformOfFinset hE (fun z hz _ => (hbody_spec z hz).2.2.1)
      (fun z hz _ => (hbody_spec z hz).2.1) hx1_I' hx1_cond,
    fun y hy => (Probability.PMF.mem_support_loopExit (by norm_num)
      (fun z hz _ y hy => ((hbody_spec z hz).2.2.1 y hy).1) (fun z hz _ => (hbody_spec z hz).2.2.2)
      (Or.inl ⟨hx1_cond, hx1_I'⟩) hy).1.2⟩
  rw [hdiv]
  push_cast
  ring

private example : ∃ μ : PMF (Data 2),
    ExecCodeDist (B := .standard) 2 (rejectionLoopCode 0 1 (.rand 0 1))
      ⟨fun _ => 0, fun _ => 0⟩ μ 10 ∧
    μ.map (fun y => (⟨y.regs 0 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) =
      Probability.PMF.uniformOfFinset ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) := by
  let obs : Data 2 → Fin 2 := fun y => ⟨y.regs 0 % 2, Nat.mod_lt _ (by decide)⟩
  let x0 : Data 2 := ⟨fun _ => 0, fun _ => 0⟩
  have hhalf : (1 : ℝ≥0∞) / 2 ≤
      (Probability.PMF.uniformOfFintype (Fin 2)).toOuterMeasure
        {a : Fin 2 | a ∈ ({1} : Finset (Fin 2))} := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_singleton, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      Nat.cast_ofNat, zero_add]
    norm_num
  obtain ⟨μ, hex, hmap, _⟩ := execCodeDist_rejectionLoop (w := 2) (T_trial := 1)
    (flagReg := (0 : Fin 2)) (oneReg := (1 : Fin 2)) (by decide) (by decide)
    (trialCode := (.rand (B := .standard) 0 1)) (I := fun _ => True) (Q := fun _ => True)
    (obs := obs) (Finset.singleton_nonempty (1 : Fin 2)) (fun z hz _ _ hz1 => by
      have hfit : Fits 2 (z.regs 1) := by
        rw [hz1]
        decide
      refine ⟨_, by simpa only [Nat.cast_one] using ExecCodeDist.rand (dst := 0) (src := 1) hfit,
        ?_, fun y hy => ?_⟩
      · rw [ProbComp.eval_unifFin, PMF.map_comp]
        have heq2 : z.regs 1 + 1 = 2 := by omega
        have hcomp : (obs ∘ fun k : Fin (z.regs 1 + 1) => z.set 0 k.val) = ⇑(finCongr heq2) :=
          funext fun k => Fin.ext (by
            simp only [Function.comp_apply, obs, Data.set, Function.update_self,
              finCongr_apply, Fin.val_cast, Nat.mod_eq_of_lt (k.isLt.trans_eq heq2)])
        rw [hcomp, Probability.PMF.uniformOfFintype_map_equiv]
      · supp_cases hy with ⟨k, -, rfl⟩
        have hk2 : k.val < 2 := by grind
        exact ⟨hz.set (hk2.trans (by decide)), by grind, by grind, by grind,
          fun _ => trivial, fun _ => trivial⟩)
    hhalf (x := x0) ⟨fun _ => Nat.two_pow_pos 2, fun _ => Nat.two_pow_pos 2⟩ trivial
  exact ⟨μ, hex, hmap⟩

end Cslib.WordRAM
end
