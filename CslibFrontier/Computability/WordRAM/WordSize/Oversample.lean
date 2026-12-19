/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample.Dist
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Parameterized oversampling rejection sampler over the exact Word-RAM basis

First-try deterministic-clock halting lower bounds (`oversampleCode_rename_firstTry_halted_le`,
`oversampleCode_firstTry_halted_le`) and expected `rand`-call bound
(`oversampleCode_expectedRandCalls_le`), re-exporting `Oversample.Gadget`, `Oversample.Trial`,
and `Oversample.Dist`.

## Main results

* `exists_oversamplePost_with_val`, `oversampleCode_rename_firstTry_halted_le`,
  `oversampleCode_firstTry_halted_le`, `oversampleCode_expectedRandCalls_le`.
-/

public section

namespace Cslib.WordRAM.WordSize

open scoped ENNReal BigOperators
open Cslib (ProbComp)
open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 6: First-try halting lower bound and expected `rand` calls -/

private theorem uniform_le_accept_add_reject {N b : ℕ} (hN : 0 < N) (g : Fin (b + 1) → ℝ≥0∞)
    (hg : ∀ r, g r ≤ 1) :
    (∑' r : Fin (b + 1), (ProbComp.unifFin b).eval r * g r) ≤
      (∑' r : Fin (b + 1), (((N / (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * g r) +
        ((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
  have hb0 : ((b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  have hbt : ((b + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdm : ((N / (b + 1) * (b + 1) + N % (b + 1) : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
    exact_mod_cast (mul_comm (b + 1) _ ▸ Nat.div_add_mod N (b + 1))
  have hsplit : ((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) =
      ∑ _ : Fin (b + 1), ((N % (b + 1) : ℕ) : ℝ≥0∞) / ((N : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞)) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), mul_left_comm ((b + 1 : ℕ) : ℝ≥0∞),
      mul_left_comm ((b + 1 : ℕ) : ℝ≥0∞), ENNReal.mul_inv_cancel hb0 hbt, mul_one]
  simp_rw [tsum_fintype]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hcoeff : (ProbComp.unifFin b).eval r =
      ((N / (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) +
        ((N % (b + 1) : ℕ) : ℝ≥0∞) / ((N : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞)) := by
    rw [← ENNReal.mul_div_mul_right _ (N : ℝ≥0∞) hb0 hbt, ← ENNReal.add_div, ← Nat.cast_mul,
      ← Nat.cast_add, hdm, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt),
      mul_comm (N : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, mul_one,
      ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [hcoeff, add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (hg r))

/-- Every residue `r ≤ value (radix w₂) x (oversampleIn d a)` is witnessed by some state satisfying
`OversamplePost d a w₂ x`. -/
theorem exists_oversamplePost_with_val {d a w₂ : ℕ}
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (r : Fin (value (radix w₂) x (oversampleIn d a) + 1)) :
    ∃ y, OversamplePost d a w₂ x y ∧ value (radix w₂) y (oversampleOut d a) = r.val := by
  by_cases hw₂ : 2 ≤ w₂
  · obtain ⟨μ, _, hsup, hlaw⟩ := oversampleCode_execCodeDist hw₂ hxb hin
    let b := value (radix w₂) x (oversampleIn d a)
    have hmem : r ∈ (μ.map (oversampleOutFin d a w₂ b)).support := by
      rw [hlaw, ProbComp.support_eval]
      exact ProbComp.mem_support_unifFin _ r
    obtain ⟨y, hy, hyr⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hpy := hsup y hy
    exact ⟨y, hpy, by
      simpa [oversampleOutFin, b, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpy.2.2.2.2)] using
        congrArg Fin.val hyr⟩
  · have hr : radix w₂ = 1 := by simp [radix, show w₂ / 2 = 0 by omega]
    have hb0 : value (radix w₂) x (oversampleIn d a) = 0 := by
      have hlt : value (radix w₂) x (oversampleIn d a) < 1 := by
        simpa [hr] using value_oversampleIn_lt hin
      omega
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w₂) (oversampleOut d a) x
    refine ⟨y, ⟨hy.bounded hxb, hym, List.map_congr_left fun i hi => hyf i fun ho => ?_,
      fun i hi => by
        rw [hy0 i hi, hr]
        omega,
      by
        rw [value_eq_zero_of_forall hy0]
        omega⟩,
      by
        have := r.isLt
        rw [value_eq_zero_of_forall hy0]
        omega⟩
    have := (regSlice_bounds (oversampleIn_eq d a ▸ hi)).2
    have := (regSlice_bounds (oversampleOut_eq d a ▸ ho)).1
    omega

private theorem tsum_accepted_eq_sum {d a w₂ b : ℕ}
    {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hlt : ∀ u ∈ mt.support, value (radix w₂) u.1 (oversampleOut d a) < b + 1)
    (g : Fin (b + 1) → ℝ≥0∞) :
    (∑' u, mt.eval u *
        if u.1.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b u.1) else 0) =
      ∑ r : Fin (b + 1), (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} *
          g r := by
  let fn (y : Data (oversampleRegs d a)) : ℝ≥0∞ :=
    if y.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b y) else 0
  rw [← Cslib.Probability.PMF.tsum_map_mul mt.eval Prod.fst fn]
  simp_rw [← ProbComp.eval_map, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (Prod.fst <$> mt).eval.support
  · rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu' := hlt u hu
    rw [Finset.sum_eq_single ⟨value (radix w₂) u.1 (oversampleOut d a), hu'⟩]
    · by_cases hd1 : u.1.regs (oversampleDone d a) = 1 <;>
        simp [fn, hd1, oversampleOutFin, Nat.mod_eq_of_lt hu']
    · intro r _ hr
      simp [show value (radix w₂) u.1 (oversampleOut d a) ≠ r.val from fun h => hr (Fin.ext h.symm)]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [PMF.mem_support_iff, not_not] at hy
    rw [hy, zero_mul]
    rw [ProbComp.eval_map] at hy
    exact (Finset.sum_eq_zero fun r _ => by simp [hy]).symm


private theorem oversampleLoop_steps {d a w₂ n pc : ℕ}
    {f : Fin (oversampleRegs d a) → Fin n} {p : Program .exact n}
    (hp : p.Contains pc (((oversampleCode d a).rename f).assemble pc)) :
    let pcL := pc + (oversampleSetupCode d a).size
    let cond : Cond n := (Cond.eq (oversampleDone d a) (osZero d a)).rename f
    p.Contains (pcL + 2) (((oversampleTrialCode d a).rename f).assemble (pcL + 2)) ∧
    (∀ u, cond.Holds u → stepRand w₂ p (.running ⟨pcL, u⟩) = pure (.running ⟨pcL + 2, u⟩)) ∧
    (∀ u, stepRand w₂ p (.running ⟨pcL + 2 + (oversampleTrialCode d a).size, u⟩) =
      pure (.running ⟨pcL, u⟩)) ∧
    (∀ u, ¬cond.Holds u →
      stepRand w₂ p (.running ⟨pcL, u⟩) = pure (.running ⟨pcL + 1, u⟩) ∧
      stepRand w₂ p (.running ⟨pcL + 1, u⟩) =
        pure (.running ⟨pc + (oversampleCode d a).size, u⟩)) := by
  intro pcL cond
  have hpL : p.Contains pcL
      ((Code.loop cond ((oversampleTrialCode d a).rename f)).assemble pcL) := by
    have h := contains_seq_right (c₁ := (oversampleSetupCode d a).rename f)
      (c₂ := Code.loop cond ((oversampleTrialCode d a).rename f)) hp
    rwa [Code.size_rename] at h
  refine ⟨by simpa [Code.assemble, Nat.add_assoc] using hpL.cons_tail.cons_tail.append_left,
    fun u hc => by simp [stepRand_branch (s := ⟨pcL, u⟩) hpL.head, hc],
    fun u => stepRand_jump (s := ⟨_, u⟩) (by
      simpa [Cslib.Program.Code.length_assemble, Code.size_rename] using
        (hpL.cons_tail.cons_tail.append_right
          (q₁ := ((oversampleTrialCode d a).rename f).assemble (pcL + 2))).head),
    fun u hc => ⟨by simp [stepRand_branch (s := ⟨pcL, u⟩) hpL.head, hc], by
      simpa [pcL, oversampleCode, Code.size, Code.size_rename, Nat.add_assoc] using
        stepRand_jump (s := ⟨pcL + 1, u⟩) hpL.cons_tail.head⟩⟩

/-- First-try acceptance bound on the renamed looping gadget `(oversampleCode d a).rename f` inside
any containing flat program `p` for injective `f`: for any absorbing subset
`E ⊆ RandCfg.haltedSet`, the expected `t_rem`-step `E`-probability over a uniform draw in
`Fin (b + 1)` exceeds the `(oversampleFirstTrySteps d a + t_rem)`-step `E`-probability from entry
by at most `oversampleRejectProb (radix w₂) (d + 3 * a) (b + 1)`. -/
theorem oversampleCode_rename_firstTry_halted_le {d a w₂ n pc t_rem : ℕ}
    {f : Fin (oversampleRegs d a) → Fin n} (hf : f.Injective)
    {p : Program .exact n} (hw₂ : 2 ≤ w₂)
    (hp : p.Contains pc (((oversampleCode d a).rename f).assemble pc))
    {x : Data n} (hxb : (x.comap f).Bounded w₂)
    (hin : Bounded (radix w₂) (x.comap f) (oversampleIn d a))
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β (x.comap f) (oversampleIn d a)
    (∑' k : Fin (b + 1), (ProbComp.unifFin b).eval k *
        ⨅ (u : Data (oversampleRegs d a))
          (_ : OversamplePost d a w₂ (x.comap f) u ∧ value β u (oversampleOut d a) = k.val),
          (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, u.extend f x⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E +
        oversampleRejectProb β K (b + 1) := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β (x.comap f) (oversampleIn d a)
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨mt, hmt, -, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := 0) hw₂
    (value_oversampleIn_lt hin) hinv
  obtain ⟨hpB, henter, hback, hexit⟩ := oversampleLoop_steps (w₂ := w₂) hp
  let g (r : Fin (b + 1)) : ℝ≥0∞ := ⨅ (u : Data (oversampleRegs d a))
    (_ : OversamplePost d a w₂ (x.comap f) u ∧ value β u (oversampleOut d a) = r.val),
    (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, u.extend f x⟩).toOuterMeasure E
  have hacc_le (u) (hu : u ∈ mt.eval.support) :
      (if u.1.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b u.1) else 0) ≤
        (evalRand w₂ p (oversampleTrialSteps d a + (3 + t_rem) - u.2)
          ⟨pc + (oversampleSetupCode d a).size + 2 + (oversampleTrialCode d a).size,
            u.1.extend f x⟩).toOuterMeasure E := by
    split_ifs with hd1
    · rw [ProbComp.support_eval] at hu
      obtain ⟨hut, huinv, _, huob, huov, _, _⟩ := hsupt u hu
      obtain ⟨hex1, hex2⟩ := hexit (u.1.extend f x) (by
        simp [Cond.Holds, Cond.rename, Data.extend, hf.extend_apply, hd1, huinv.zero_eq])
      refine le_trans ?_ (evalRand_toOuterMeasure_mono w₂ p _ hE (a := t_rem + 1 + 1 + 1)
        (by omega))
      change _ ≤ (evalRand w₂ p (t_rem + 1 + 1 + 1) _).toOuterMeasure E
      rw [evalRand_of_step (hback _), evalRand_of_step hex1, evalRand_of_step hex2]
      have hlt_out := huov ▸ Nat.mod_lt (drawObs d a w₂ u.1) (Nat.succ_pos b)
      exact iInf₂_le u.1 ⟨⟨hmt.toExecRand.bounded (hxs.bounded hxb) hu, huinv.mem_eq,
        in_map_eq_of_val hw₂ hin huinv.in_bounded huinv.in_val, huob, Nat.le_of_lt_succ hlt_out⟩,
        (Nat.mod_eq_of_lt hlt_out).symm⟩
    · exact zero_le
  have hsum_acc : ∑' r : Fin (b + 1), (((β ^ K / (b + 1) : ℕ) : ℝ≥0∞) / (β ^ K : ℝ≥0∞)) * g r ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E := by
    refine le_trans ?_ (evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
      (a := ns + (oversampleTrialSteps d a + (3 + t_rem) + 1)) (by grind))
    have hrun := runRand_eq_pure_running_of_runs ((hxs.rename hf).runs hp.append_left)
    have hmt_run := (((Data.comap_extend hf z x).symm ▸ hmt.toExecRand).rename hf).runRand_assemble
      (T := oversampleTrialSteps d a + (3 + t_rem)) hpB fun v hv => by
        supp_cases hv with ⟨u, hu, rfl⟩
        exact Nat.le_trans (hsupt u hu).1 (Nat.le_add_right _ _)
    change _ ≤ (evalRand w₂ p (ns + (oversampleTrialSteps d a + (3 + t_rem) + 1))
      ⟨pc, x⟩).toOuterMeasure E
    rw [show evalRand w₂ p (ns + (oversampleTrialSteps d a + (3 + t_rem) + 1)) ⟨pc, x⟩ =
        evalRand w₂ p (oversampleTrialSteps d a + (3 + t_rem) + 1)
          ⟨pc + (oversampleSetupCode d a).size, z.extend f x⟩ by
        simp [evalRand, runRand_add, hrun, Code.size_rename],
      evalRand_of_step (henter (z.extend f x) (by
        simp [Cond.Holds, Cond.rename, Data.extend, hf.extend_apply, hdone0, hinv.zero_eq])),
      evalRand, hmt_run, ProbComp.eval_bind, ProbComp.eval_map, PMF.toOuterMeasure_bind_apply,
      Cslib.Probability.PMF.tsum_map_mul]
    simp only [Code.size_rename, Data.extend_extend hf]
    refine le_trans ?_ (Cslib.Probability.PMF.tsum_mul_mono_support mt.eval hacc_le)
    rw [tsum_accepted_eq_sum (fun u hu => (hsupt u hu).2.2.2.2.1 ▸ Nat.mod_lt _ (Nat.succ_pos b)),
      tsum_fintype]
    exact Finset.sum_le_sum fun r _ => le_of_eq (by
      rw [trial_accepted_measure (fun u hu => ⟨(hsupt u hu).2.2.2.2.1, (hsupt u hu).2.2.2.2.2.2⟩)
        hlawt r, Nat.cast_pow])
  refine (uniform_le_accept_add_reject (pow_pos (Nat.two_pow_pos _) K) g fun r => ?_).trans
    (add_le_add (by rwa [← Nat.cast_pow] at hsum_acc) le_rfl)
  obtain ⟨y, hy⟩ := exists_oversamplePost_with_val hxb hin r
  exact (iInf₂_le y hy).trans (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- First-try acceptance bound on the actual looping gadget `oversampleCode d a` inside any
containing flat program `p`: for any absorbing subset `E ⊆ RandCfg.haltedSet`, the expected
`t_rem`-step `E`-probability over a uniform draw in `Fin (b + 1)` exceeds the
`(oversampleFirstTrySteps d a + t_rem)`-step `E`-probability from entry by at most
`oversampleRejectProb (radix w₂) (d + 3 * a) (b + 1)`. -/
theorem oversampleCode_firstTry_halted_le {d a w₂ pc t_rem : ℕ}
    {p : Program .exact (oversampleRegs d a)} (hw₂ : 2 ≤ w₂)
    (hp : p.Contains pc ((oversampleCode d a).assemble pc))
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    {E : Set (RandCfg (oversampleRegs d a))} (hE : E ⊆ RandCfg.haltedSet (oversampleRegs d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    (∑' r : Fin (b + 1), (ProbComp.unifFin b).eval r *
        ⨅ (y : Data (oversampleRegs d a))
          (_ : OversamplePost d a w₂ x y ∧ value β y (oversampleOut d a) = r.val),
          (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, y⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E +
        oversampleRejectProb β K (b + 1) := by
  have hext (y : Data (oversampleRegs d a)) : y.extend id x = y := by
    cases y
    exact congrArg (Data.mk · _) (funext (Function.injective_id.extend_apply _ _))
  have h := oversampleCode_rename_firstTry_halted_le (t_rem := t_rem) Function.injective_id hw₂
    (by rwa [Code.rename_id]) hxb hin hE
  dsimp only [Data.comap, Function.comp_id] at h
  simpa only [hext] using h

private theorem expectedCallsWithin_le_of_step_zero {B : Basis} {n w N : ℕ} {p : Program B n}
    {s s' : State n} (hs : stepRand w p (.running s) = pure (.running s')) :
    expectedCallsWithin w p N (.running s) ≤ expectedCallsWithin w p N (.running s') := by
  cases N with
  | zero => simp [expectedCallsWithin]
  | succ N =>
    rw [expectedCallsWithin, runRand_succ, hs, pure_bind]
    exact expectedCallsWithin_mono w p (.running s') (Nat.le_succ N)

private theorem expectedCallsWithin_le_of_runs {B : Basis} {n w k N : ℕ} {p : Program B n}
    {s s' : State n} (hr : Runs w p s s' k) :
    expectedCallsWithin w p N (.running s) ≤ expectedCallsWithin w p N (.running s') := by
  induction hr using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rfl
  | hhead hs _ ih =>
    exact (expectedCallsWithin_le_of_step_zero (stepRand_of_step_eq_next hs)).trans ih

private theorem expectedCallsWithin_of_sampleDigits {n w pc N : ℕ} {p : Program .exact n}
    (boundReg : Fin n) (ds : List (Fin n)) (hnd : ds.Nodup) (hbnot : boundReg ∉ ds)
    (hp : p.Contains pc ((sampleDigitsCode boundReg ds).assemble pc)) {x : Data n}
    (hw : 2 ≤ w) (hbr : x.regs boundReg = radix w - 1) {m : ProbComp (Data n × ℕ)}
    (hm : ExecRandBounded (B := .exact) w 0 (sampleDigitsCode boundReg ds) x m) :
    expectedCallsWithin w p N (.running ⟨pc, x⟩) ≤
      (ds.length : ℝ≥0∞) + ∑' y, (Prod.fst <$> m).eval y *
        expectedCallsWithin w p N (.running ⟨pc + (sampleDigitsCode boundReg ds).size, y⟩) := by
  induction ds generalizing pc N x m with
  | nil =>
    obtain rfl := hm.toExecRand.unique Cslib.Program.ExecRand.skip
    simp [sampleDigitsCode, Code.size]
  | cons r rs ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : r ≠ boundReg := fun h => hbnot (h ▸ List.mem_cons_self)
    have hfit : Fits w (x.regs boundReg) := hbr ▸ (radix_fits hw).of_le (Nat.sub_le _ _)
    obtain ⟨_, m2, h1, h2, hmeq⟩ := Cslib.Program.ExecRand.seq_inv hm.toExecRand
    obtain rfl := h1.unique (ExecRand.rand hfit)
    cases N with
    | zero => simp [expectedCallsWithin]
    | succ N =>
      rw [expectedCallsWithin, runRand_succ, stepRand_rand_of_fits hp.append_left.head hfit,
        bind_assoc]
      simp only [pure_bind, OracleComp.expectedCost_bind, ProbComp.unifFin,
        OracleComp.expectedCost_query]
      have hk (k : Fin (x.regs boundReg + 1)) :
          expectedCallsWithin w p N (.running ⟨pc + 1, x.set r k.val⟩) ≤
            (rs.length : ℝ≥0∞) + ∑' y, (Prod.fst <$> m2 (x.set r k.val)).eval y *
              expectedCallsWithin w p (N + 1)
                (.running ⟨pc + 1 + (sampleDigitsCode boundReg rs).size, y⟩) := by
        obtain ⟨mt, hmt, _, _, _⟩ := sampleDigitsCode_spec (L := 0) hw boundReg rs hnd'
          (List.not_mem_of_not_mem_cons hbnot) (x := x.set r k.val) (by simp [hne.symm, hbr])
        obtain rfl := (h2 (x.set r k.val, 1) (OracleComp.mem_supportWith_bind_iff.mpr
          ⟨k, ProbComp.mem_support_unifFin _ k, by simp⟩)).unique hmt.toExecRand
        exact (ih hnd' (List.not_mem_of_not_mem_cons hbnot) (contains_seq_right hp)
          (by simp [hne.symm, hbr]) hmt).trans (add_le_add le_rfl (tsum_le_tsum fun y =>
            mul_le_mul_right (expectedCallsWithin_mono w p _ (Nat.le_succ N)) _))
      have hfst : (Prod.fst <$> m).eval = (ProbComp.unifFin (x.regs boundReg)).eval.bind
          fun k => (Prod.fst <$> m2 (x.set r k.val)).eval := by
        rw [hmeq]
        simp [map_bind, ProbComp.eval_bind, ProbComp.eval_map]
      refine (add_le_add le_rfl (tsum_le_tsum fun k => mul_le_mul_right (hk k) _)).trans_eq ?_
      simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hfst,
        Cslib.Probability.PMF.tsum_bind_mul, sampleDigitsCode, Code.size, Cslib.Program.Code.size,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
      rw [← add_assoc, add_comm (1 : ℝ≥0∞) (rs.length : ℝ≥0∞)]
      rfl

private theorem expectedCallsWithin_exit_zero {d a w₂ N : ℕ} (out : Fin (oversampleRegs d a))
    {u : Data (oversampleRegs d a)}
    (hc : ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds u) :
    expectedCallsWithin w₂ ((oversampleCode d a).program out) N
      (.running ⟨(oversampleSetupCode d a).size, u⟩) = 0 := by
  set p := (oversampleCode d a).program out
  obtain ⟨_, _, _, hexit⟩ := oversampleLoop_steps (w₂ := w₂) (f := id)
    (by simpa [Code.rename_id] using (Program.Contains.self p).append_left)
  obtain ⟨hex1, hex2⟩ := hexit u hc
  simp only [Nat.zero_add] at hex1 hex2
  refine nonpos_iff_eq_zero.mp <| (expectedCallsWithin_le_of_step_zero hex1).trans
    ((expectedCallsWithin_le_of_step_zero hex2).trans ?_)
  cases N with
  | zero => simp [expectedCallsWithin]
  | succ N =>
    have hh : p[(oversampleCode d a).size]? = some (.halt out) := by simp [p, Code.program]
    rw [expectedCallsWithin, runRand_succ, stepRand_halt (s := ⟨(oversampleCode d a).size, u⟩) hh]
    simp

/-- Explicit unconditional expected `rand`-call bound for the compiled standalone sampler: at most
`2 * (d + 3 * a)` native `Instr.rand` calls in expectation (width-uniform in `w₂` for fixed `d` and
`a`) whenever `2 ≤ w₂` and the input limbs are radix-bounded (valid for every `a : ℕ`). -/
theorem oversampleCode_expectedRandCalls_le {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hin : Bounded (radix w₂) x (oversampleIn d a))
    (out : Fin (oversampleRegs d a)) :
    expectedRandCalls w₂ ((oversampleCode d a).program out) ⟨0, x⟩ ≤
      (oversampleDigits d a : ℝ≥0∞) * 2 := by
  set p := (oversampleCode d a).program out
  set K := oversampleDigits d a
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨z, ⟨_, _, hxs⟩, hinv, _⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  have hp := (Program.Contains.self p).append_left
  obtain ⟨hpB, henter, hback, _⟩ := oversampleLoop_steps (w₂ := w₂) (f := id)
    (by simpa [Code.rename_id] using hp)
  simp only [Nat.zero_add, Code.rename_id] at hpB henter hback
  let pcL := (oversampleSetupCode d a).size
  have hnot_rp : osRadixPred d a ∉ osDraw d a := fun hm => by
    have := (regSlice_bounds hm).1
    grind
  have hloop : ∀ (N : ℕ) (u : Data (oversampleRegs d a)), OversampleInv d a w₂ b x.mem u →
      expectedCallsWithin w₂ p N (.running ⟨pcL, u⟩) ≤ (K : ℝ≥0∞) * 2 := by
    intro N
    induction N with
    | zero =>
      intro _ _
      simp [expectedCallsWithin]
    | succ N ih =>
      intro u hu
      by_cases hc : (Cond.eq (oversampleDone d a) (osZero d a)).Holds u
      · obtain ⟨mt, hmt, -, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := 0) hw₂
          (value_oversampleIn_lt hin) hu
        obtain ⟨ms, hms, _, hsups, _⟩ := sampleDigitsCode_spec (L := 0) hw₂ (osRadixPred d a)
          (osDraw d a) (regSlice_nodup _) hnot_rp hu.radixPred_eq
        obtain ⟨_, m2, h1, h2, hmeq⟩ := Cslib.Program.ExecRand.seq_inv hmt.toExecRand
        obtain rfl := hms.toExecRand.unique h1
        rw [expectedCallsWithin, runRand_succ, henter u hc, pure_bind]
        have htr := expectedCallsWithin_of_sampleDigits (w := w₂) (N := N) (osRadixPred d a)
          (osDraw d a) (regSlice_nodup _) hnot_rp hpB.append_left hw₂ hu.radixPred_eq hms
        have hcont (y) (hy : y ∈ (Prod.fst <$> ms).eval.support) :
            expectedCallsWithin w₂ p N (.running ⟨pcL + 2 +
              (sampleDigitsCode (osRadixPred d a) (osDraw d a)).size, y⟩) ≤
              ∑' v, (Prod.fst <$> m2 y).eval v *
                (if (Cond.eq (oversampleDone d a) (osZero d a)).Holds v then
                  (K : ℝ≥0∞) * 2 else 0) := by
          rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
          obtain ⟨w0, hw0, rfl⟩ := hy
          obtain ⟨_, hdb, hmem, hfr⟩ := hsups w0 hw0
          obtain ⟨v, ⟨_, _, hxv⟩, hvinv, _⟩ := oversampleCheckCode_exec hw₂
            (value_oversampleIn_lt hin) (oversampleInv_after_draw hu hmem hfr) hdb
          rw [(h2 w0 hw0).unique hxv.execRand]
          simp only [map_pure, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul]
          refine (expectedCallsWithin_le_of_runs (hxv.runs (contains_seq_right hpB))).trans ?_
          rw [show pcL + 2 + (sampleDigitsCode (osRadixPred d a) (osDraw d a)).size +
              (oversampleCheckCode d a).size = pcL + 2 + (oversampleTrialCode d a).size by
            simp [oversampleTrialCode, Code.size, Nat.add_assoc]]
          refine (expectedCallsWithin_le_of_step_zero (hback v)).trans ?_
          split_ifs with hcv
          · exact ih v hvinv
          · exact (expectedCallsWithin_exit_zero out hcv).le
        have hbind : (Prod.fst <$> mt).eval = (Prod.fst <$> ms).eval.bind fun y =>
            (Prod.fst <$> m2 y).eval := by
          simp [hmeq, map_bind, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
            Function.comp_def]
        have hpex := trial_half_le_exit (value_oversampleIn_lt hin)
          (fun v hv =>
            let ⟨_, hi, _, _, _, hd, hf⟩ := hsupt v hv
            ⟨hi, hd, hf⟩) hlawt
        refine htr.trans ((add_le_add (le_of_eq (by simp [K] : ((osDraw d a).length : ℝ≥0∞) = K))
          (Cslib.Probability.PMF.tsum_mul_mono_support _ hcont)).trans ?_)
        rw [← Cslib.Probability.PMF.tsum_bind_mul, ← hbind]
        have hdrift := Probability.PMF.loopStep_drift_bound (Prod.fst <$> mt).eval
          (Cond.eq (oversampleDone d a) (osZero d a)).Holds (C := (K : ℝ≥0∞)) (p_exit := 1 / 2)
          (by norm_num) hpex
        rwa [show (K : ℝ≥0∞) / (1 / 2) = (K : ℝ≥0∞) * 2 by
          rw [one_div, div_eq_mul_inv, inv_inv]] at hdrift
      · exact (expectedCallsWithin_exit_zero out hc).trans_le zero_le
  exact iSup_le fun N => (expectedCallsWithin_le_of_runs (by
    simpa [pcL] using hxs.runs hp.append_left)).trans (hloop N z hinv)

end Cslib.WordRAM.WordSize
