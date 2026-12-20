/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample.Trial
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformLoopExit
import CslibFrontier.Tactic.SuppCases

/-!
# Dyadic worst-case and Las Vegas distributional specs for `oversampleCode`

Postcondition predicate (`OversamplePost`), output decoder (`oversampleOutFin`), dyadic
worst-case execution (`oversampleCode_execRandBounded_two_pow`), and zero-bias Las Vegas
distributional executions (`oversampleCode_execCodeDistBounded`, `oversampleCode_execCodeDist`).

## Main definitions

* `Cslib.WordRAM.WordSize.OversamplePost`, `oversampleOutFin`.

## Main results

* `oversampleCode_execRandBounded_two_pow`, `oversampleCode_execCodeDistBounded`,
  `oversampleCode_execCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open scoped ENNReal BigOperators
open Cslib (ProbComp)
open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 5: One-attempt, dyadic worst-case, and full Las Vegas specifications -/

/-- Postcondition satisfied on every output state in the support of `oversampleCode d a`. -/
@[expose] def OversamplePost (d a w₂ : ℕ) (x y : Data (oversampleRegs d a)) : Prop :=
  y.Bounded w₂ ∧ y.mem = x.mem ∧
  (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs ∧
  Bounded (radix w₂) y (oversampleOut d a) ∧
  value (radix w₂) y (oversampleOut d a) ≤ value (radix w₂) x (oversampleIn d a)

/-- Output residue observation mapping `oversampleOut d a` into `Fin (b + 1)`. -/
@[expose] def oversampleOutFin (d a w₂ b : ℕ) (y : Data (oversampleRegs d a)) : Fin (b + 1) :=
  ⟨value (radix w₂) y (oversampleOut d a) % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩

/-- The accepted-trial probability measure equals `1 - oversampleRejectProb`. -/
theorem trial_accepted_measure {d a w₂ b : ℕ}
    {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support,
      value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a)))
    (r : Fin (b + 1)) :
    (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((radix w₂ ^ oversampleDigits d a / (b + 1) : ℕ) : ℝ≥0∞) /
        ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞) := by
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have hset : (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
        ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).filter fun t =>
          t.val % (b + 1) = r.val) := by
    rw [PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨hov, hiff⟩ := hsup u hu
    simp [hov, hiff]
  rw [hset, hlaw, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
    div_eq_mul_inv]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter,
    acceptSet_fiber_card (Nat.succ_pos b)]

/-- Zero-retry worst-case theorem: whenever `b + 1 = 2 ^ t` (with `b < radix w₂ ^ d`),
`oversampleCode d a` finishes on the very first attempt within `oversampleFirstTrySteps d a` steps
and `d + 3 * a` `rand` calls at any memory bound `L`, yielding the exact uniform distribution on
`Fin (b + 1)`. -/
theorem oversampleCode_execRandBounded_two_pow {d a w₂ t L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (hpow : value (radix w₂) x (oversampleIn d a) + 1 = 2 ^ t) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ m, ExecRandBounded w₂ L (oversampleCode d a) x m ∧
      m.IsQueryBounded (oversampleDigits d a) ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleFirstTrySteps d a ∧ OversamplePost d a w₂ x u.1) ∧
      (Prod.fst <$> m).eval.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have hβ : 0 < β := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : b + 1 ≤ β ^ K :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  have hmod0 : β ^ K % (b + 1) = 0 :=
    radix_oversample_mod_eq_zero_of_two_pow hpow (hpow ▸ hle)
  have hall_acc (v : Fin (β ^ K)) : v ∈ acceptSet β K (b + 1) := by
    simp only [acceptSet, Finset.mem_univ, Finset.mem_filter, true_and]
    refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr ?_
    have hdm := Nat.div_add_mod (β ^ K) (b + 1)
    rw [hmod0, add_zero, mul_comm] at hdm
    exact hdm.symm ▸ v.isLt
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨mt, hmt, hqt, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := L) hw₂ hb hinv
  have hloop := ExecRandBounded.loop_iter (cond := .eq (oversampleDone d a) (osZero d a))
    (by simp [Cond.Holds, hdone0, hinv.zero_eq]) hmt
    (m₂ := fun u => pure (u, 2)) fun u hu =>
      let ⟨_, hinvu, _, _, hrest⟩ := hsupt u hu
      let ⟨_, _, hiff⟩ := hrest
      ExecRandBounded.loop_exit (by simp [Cond.Holds, hiff.mpr (hall_acc _), hinvu.zero_eq])
  have hE : (acceptSet β K (b + 1)).Nonempty := ⟨⟨0, pow_pos hβ K⟩, hall_acc _⟩
  let mLoop : ProbComp (Data (oversampleRegs d a) × ℕ) := do
    let z₁ ← mt
    let z₂ ← pure (z₁.1, 2)
    pure (z₂.1, z₁.2 + (z₂.2 + 2))
  refine ⟨(fun u => (u.1, ns + u.2)) <$> mLoop,
    ExecRandBounded.seq_of_exec_regOnly (oversampleSetupCode_isRegOnly d a) hxs
      (by simpa only [mLoop, pure_bind, Nat.add_assoc] using hloop),
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.bind_on_support hqt (m := 0)
        fun _ _ => .pure _ 0).mono (by omega)),
    fun u hu => ?_, ?_⟩
  · supp_cases hu with ⟨w0, hw0, rfl⟩
    supp_cases hw0 [mLoop] with ⟨v, hv, rfl⟩
    obtain ⟨hst, hinvv, -, houtb, hrest⟩ := hsupt v hv
    exact ⟨by grind, (hmt.toExecRand.bounded (hxs.bounded hxb) hv : v.1.Bounded w₂),
      hinvv.mem_eq, in_map_eq_of_val hw₂ hin hinvv.in_bounded hinvv.in_val, houtb,
      Nat.le_of_lt_succ (hrest.1 ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩
  · have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
    have : NeZero (β ^ K) := ⟨(pow_pos hβ K).ne'⟩
    have hunif := uniform_acceptSet_mod (Nat.succ_pos b) hle hE
    rw [show Cslib.Probability.PMF.uniformOfFinset (acceptSet β K (b + 1)) hE =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ K)) by
      ext y
      simp [Cslib.Probability.PMF.uniformOfFinset_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply, Finset.eq_univ_of_forall hall_acc]] at hunif
    rw [ProbComp.eval_unifFin, ← hunif, ← hlawt, PMF.map_comp,
      show (Prod.fst <$> (fun u => (u.1, ns + u.2)) <$> mLoop).eval = (Prod.fst <$> mt).eval by
        simp [mLoop]]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨_, _, _, _, hrest⟩ := hsupt v hv
    exact Fin.ext (by
      dsimp only [oversampleOutFin, Function.comp_apply]
      rw [hrest.1, Nat.mod_mod])

private theorem loop_data_setup {d a w₂ : ℕ} {x : Data (oversampleRegs d a)}
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    b < β ^ d ∧ b + 1 ≤ β ^ K ∧ (acceptSet β K (b + 1)).Nonempty := by
  have hβ : 0 < radix w₂ := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : value (radix w₂) x (oversampleIn d a) + 1 ≤ radix w₂ ^ oversampleDigits d a :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  exact ⟨hb, hle, ⟨⟨0, pow_pos hβ _⟩, by simp [acceptSet, Nat.div_pos hle (Nat.succ_pos _)]⟩⟩

private theorem expectedSteps_le (d a : ℕ) :
    (oversampleSetupSteps d a : ℝ≥0∞) +
      ((oversampleTrialSteps d a + 2 : ℝ≥0∞) / (1 / 2) + 2) ≤ oversampleExpectedSteps d a := by
  rw [one_div, div_eq_mul_inv, inv_inv, mul_comm]
  simp only [oversampleExpectedSteps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc]
  exact le_rfl

/-- Every trial exits the rejection loop with probability at least `1 / 2`. -/
theorem trial_half_le_exit {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    (hb : b < radix w₂ ^ d) {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support, OversampleInv d a w₂ b baseMem u.1 ∧
      u.1.regs (oversampleDone d a) ≤ 1 ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a))) :
    (1 : ℝ≥0∞) / 2 ≤ (Prod.fst <$> mt).eval.toOuterMeasure
      {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y} := by
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have hset : (Prod.fst <$> mt).eval.toOuterMeasure
        {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y} =
      ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
        (acceptSet (radix w₂) (oversampleDigits d a) (b + 1) :
          Set (Fin (radix w₂ ^ oversampleDigits d a))) := by
    rw [PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨huinv, hudle, hudiff⟩ := hsup u hu
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, Cond.Holds, huinv.zero_eq,
      ← hudiff]
    omega
  rw [hset, hlaw, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
    ← div_eq_mul_inv]
  simpa using half_le_accept_prob (a := a) hb

private structure OversampleTrialFamily (d a w₂ : ℕ) (x : Data (oversampleRegs d a))
    (μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a)))
    (m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)) : Prop where
  exec : ∀ z, (z.Bounded w₂ ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z) →
    ExecRandBounded w₂ 0 (oversampleTrialCode d a) z (m_b z) ∧
      (m_b z).IsQueryBounded (oversampleDigits d a) ∧ (Prod.fst <$> m_b z).eval = μ_b z ∧
      ∀ u ∈ (m_b z).support, u.2 ≤ oversampleTrialSteps d a
  linv : ∀ z, (z.Bounded w₂ ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z) →
    (Cond.eq (oversampleDone d a) (osZero d a)).Holds z → ∀ y ∈ (μ_b z).support,
    Probability.PMF.LoopStateInv (Cond.eq (oversampleDone d a) (osZero d a)).Holds
      (fun v => v.Bounded w₂ ∧
        OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem v)
      (fun y => OversamplePost d a w₂ x y ∧ value (radix w₂) y (oversampleOut d a) =
        (drawObs d a w₂ y).val % (value (radix w₂) x (oversampleIn d a) + 1)) y ∧
    (¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y ↔
      drawObs d a w₂ y ∈ acceptSet (radix w₂) (oversampleDigits d a)
        (value (radix w₂) x (oversampleIn d a) + 1))
  pexit : ∀ z, (z.Bounded w₂ ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z) →
    (Cond.eq (oversampleDone d a) (osZero d a)).Holds z →
    (1 : ℝ≥0∞) / 2 ≤ (μ_b z).toOuterMeasure
      {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y}
  law : have : NeZero (radix w₂ ^ oversampleDigits d a) :=
      ⟨(pow_pos (show 0 < radix w₂ from Nat.two_pow_pos _) _).ne'⟩
    ∀ z, (z.Bounded w₂ ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z) →
    (Cond.eq (oversampleDone d a) (osZero d a)).Holds z →
    (μ_b z).map (drawObs d a w₂) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a))

private theorem oversampleTrial_family {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ (μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a)))
      (m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)),
      OversampleTrialFamily d a w₂ x μ_b m_b := by
  classical
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) K).ne'⟩
  have hb := value_oversampleIn_lt hin
  let m_b (z : Data (oversampleRegs d a)) : ProbComp (Data (oversampleRegs d a) × ℕ) :=
    if h : OversampleInv d a w₂ b x.mem z then (oversampleTrialCode_spec (L := 0) hw₂ hb h).choose
    else pure (z, 0)
  have hmb_eq (z : Data (oversampleRegs d a)) (hz : OversampleInv d a w₂ b x.mem z) :
      m_b z = (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose := by
    simp only [m_b, hz, ↓reduceDIte]
  refine ⟨fun z => (Prod.fst <$> m_b z).eval, m_b, fun z hz => ?_, fun z hz _ y hy => ?_,
    fun z hz _ => ?_, fun z hz _ => by
      rw [hmb_eq z hz.2]
      exact (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec.2.2.2⟩
  · obtain ⟨hex, hq, hsup, _⟩ := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    have hm_eq := hmb_eq z hz.2
    exact ⟨hm_eq.symm ▸ hex, hm_eq.symm ▸ hq, rfl, fun u hu => (hsup u (hm_eq ▸ hu)).1⟩
  · obtain ⟨hex, _, hsup, _⟩ := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    rw [hmb_eq z hz.2, ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨-, hinvu, -, houtb, hrest⟩ := hsup u hu
    obtain ⟨houtv, hdle, hiff⟩ := hrest
    have hub : u.1.Bounded w₂ := hex.toExecRand.bounded hz.1 hu
    have hnc : ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1 ↔
        u.1.regs (oversampleDone d a) = 1 := by
      simp [Cond.Holds, hinvu.zero_eq]
      omega
    refine ⟨?_, hnc.trans hiff⟩
    by_cases hc : (Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1
    · exact Or.inl ⟨hc, hub, hinvu⟩
    · exact Or.inr ⟨hc, ⟨hub, hinvu.mem_eq,
        in_map_eq_of_val hw₂ hin hinvu.in_bounded hinvu.in_val, houtb,
        Nat.le_of_lt_succ (houtv ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩, houtv⟩
  · obtain ⟨_, _, hsup, hlaw⟩ := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    rw [hmb_eq z hz.2]
    exact trial_half_le_exit hb (fun u hu =>
      let ⟨_, hinvu, _, _, hrest⟩ := hsup u hu
      let ⟨_, hdle, hiff⟩ := hrest
      ⟨hinvu, hdle, hiff⟩) hlaw

private theorem oversample_loopExit_map_eq {d a w₂ : ℕ} {x z : Data (oversampleRegs d a)}
    {μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a))}
    {m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (hinv : z.Bounded w₂ ∧ OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z)
    (hcz : (Cond.eq (oversampleDone d a) (osZero d a)).Holds z)
    (hfam : OversampleTrialFamily d a w₂ x μ_b m_b) :
    let b := value (radix w₂) x (oversampleIn d a)
    (Probability.PMF.loopExit (Cond.eq (oversampleDone d a) (osZero d a)).Holds μ_b z).map
        (oversampleOutFin d a w₂ b) =
      (ProbComp.unifFin b).eval := by
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨-, hle, hE⟩ := loop_data_setup hin
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
  dsimp only
  rw [ProbComp.eval_unifFin, ← uniform_acceptSet_mod (Nat.succ_pos b) hle hE,
    ← Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset hE hfam.linv hfam.law hinv hcz,
    PMF.map_comp]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => Fin.ext (by
    dsimp only [oversampleOutFin, Function.comp_apply]
    have hmod := (Probability.PMF.mem_support_loopExit (by norm_num)
      (fun u hu hc v hv => (hfam.linv u hu hc v hv).1)
      hfam.pexit (Or.inl ⟨hcz, hinv⟩) hy).1.2.2
    rw [hmod, Nat.mod_mod])

/-- Exact uniformity, zero-memory access boundedness at any frontier `L`, and width-uniform
expected target instruction bound `oversampleExpectedSteps d a` (constant in `w₂` for fixed `d` and
`a`, scaling with `divModSteps (d + 3 * a + 1) (d + 1)`) for `oversampleCode d a` whenever `2 ≤ w₂`
and the input bound limbs are radix-bounded (valid for every `a : ℕ`). -/
theorem oversampleCode_execCodeDistBounded {d a w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ μ, ExecCodeDistBounded w₂ L (oversampleCode d a) x μ (oversampleExpectedSteps d a) ∧
      (∀ y ∈ μ.support, OversamplePost d a w₂ x y) ∧
      μ.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  obtain ⟨z, hz, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨μ_b, m_b, hfam⟩ := oversampleTrial_family hw₂ hin
  have hiz : z.Bounded w₂ ∧ _ := ⟨hz.bounded hxb, hinv⟩
  have hcz : (Cond.eq (oversampleDone d a) (osZero d a)).Holds z := by
    simp [Cond.Holds, hdone0, hinv.zero_eq]
  have hinv' := fun u hu hc y hy => (hfam.linv u hu hc y hy).1
  have hsetup := ExecCodeDistBounded.of_execBounded
    (ExecBounded.of_execWithin_regOnly (L := L) (oversampleSetupCode_isRegOnly d a) hz)
  have hloop := ExecCodeDistBounded.loop_geometric (w := w₂) (L := L)
    (cond := .eq (oversampleDone d a) (osZero d a)) (body := oversampleTrialCode d a) _ _
    (by norm_num) (by norm_num)
    (fun u hu _ => by
      obtain ⟨hex, _, hev, _⟩ := hfam.exec u hu
      exact hev ▸ (ExecCodeDistBounded.of_execRandBounded hex).mono_bound (Nat.zero_le L))
    (fun u hu _ => by
      obtain ⟨_, _, _, hbd⟩ := hfam.exec u hu
      exact (ProbComp.expect_mono_on_support fun v hv =>
        Nat.cast_le.mpr (hbd v hv)).trans_eq (ProbComp.expect_const _ _))
    hinv' hfam.pexit (Or.inl ⟨hcz, hiz⟩)
  exact ⟨Probability.PMF.loopExit _ μ_b z,
    (hsetup.seq_pure hloop).mono (expectedSteps_le d a),
    fun y hy => (Probability.PMF.mem_support_loopExit (by norm_num)
      hinv' hfam.pexit (Or.inl ⟨hcz, hiz⟩) hy).1.2.1,
    oversample_loopExit_map_eq hin hiz hcz hfam⟩

/-- Exact uniformity and width-uniform expected target instruction bound
`oversampleExpectedSteps d a` (constant in `w₂` for fixed `d` and `a`, scaling with
`divModSteps (d + 3 * a + 1) (d + 1)`) for `oversampleCode d a` whenever `2 ≤ w₂` and the input
bound limbs are radix-bounded (valid for every `a : ℕ`). -/
theorem oversampleCode_execCodeDist {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ μ, ExecCodeDist w₂ (oversampleCode d a) x μ (oversampleExpectedSteps d a) ∧
      (∀ y ∈ μ.support, OversamplePost d a w₂ x y) ∧
      μ.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval :=
  let ⟨μ, hμ, hpost, hlaw⟩ := oversampleCode_execCodeDistBounded (L := 0) hw₂ hxb hin
  ⟨μ, hμ.toExecCodeDist, hpost, hlaw⟩

end Cslib.WordRAM.WordSize
