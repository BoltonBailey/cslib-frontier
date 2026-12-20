/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Zero-bias distributional lifting for fixed-memory `Code`

Multi-limb compositional `ExecCodeDistBounded` simulation (`multiDist_sim_core`, covering full
`Code` including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric` retry loops)
and top-level zero-bias expected-time lifting theorems (`compileCodeRand_execCodeDistBounded`,
`compileCodeRand_execCodeDist`).

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDistBounded`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open scoped ENNReal

/-! ## Section 4: Fixed-memory distributional lifting -/

section MultiDist

variable {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}

private def MultiDistOk (C a r base S w₁ w₂ : ℕ) (tailMem baseMem : ℕ → ℕ)
    (u : Data (multiRegs r (3 * oversampleCap C a))) : Prop :=
  let D := 3 * oversampleCap C a
  MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ tailMem u) u ∧
    ∀ j < base, u.mem j = baseMem j

private def MultiDistSim (C a r base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (code : Code .exact (multiRegs r (3 * oversampleCap C a)))
    (tgt : Data (multiRegs r (3 * oversampleCap C a))) (μ₀ : PMF (Data r)) (T : ℝ≥0∞) : Prop :=
  let D := 3 * oversampleCap C a
  ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) code tgt μ T ∧
    (∀ z ∈ μ.support, MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem z) ∧
    μ.map (decodeMultiData r D base S w₁ w₂ tailMem) = μ₀

private theorem decodeMulti_tail {d : ℕ} {tailMem : ℕ → ℕ} (u : Data (multiRegs r d))
    (k : ℕ) (hk : S ≤ k) :
    (decodeMultiData r d base S w₁ w₂ tailMem u).mem k = tailMem k := by
  simp [decodeMultiData, Nat.not_lt.mpr hk]

private theorem multiDist_branch (hw₂ : 2 ≤ w₂) (takePos : Bool) (cond : Cond r)
    (pos neg : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r} {μb : PMF (Data r)}
    {Tb : ℝ≥0∞} (hc : if takePos then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (ih : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      MultiDistSim C a r base S w₁ w₂ tailMem
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (if takePos then pos else neg))
        yc μb ((randMultiStepFactor C a maxBits : ℝ≥0∞) * Tb)) :
    let step : ℝ≥0∞ := if takePos then 1 else 2
    MultiDistSim C a r base S w₁ w₂ tailMem
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.branch cond pos neg))
      tgt μb ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (Tb + step)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  obtain ⟨μ, hμ, hsup, hmap⟩ := ih yc hryc
  let step : ℕ := if takePos then 1 else 2
  have hbr : ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
      (.branch (.eq (multiCondReg r D) (multiOneReg r D))
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)) yc μ
      ((F : ℝ≥0∞) * Tb + step) := by
    cases takePos with
    | true =>
      simp only [↓reduceIte, step, Nat.cast_one] at hc hμ ⊢
      exact ExecCodeDistBounded.branch_pos (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (by simp only [Cond.Holds, D, hone, hcond.mpr hc]) hμ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step, Nat.cast_ofNat] at hc hμ ⊢
      exact ExecCodeDistBounded.branch_neg (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (by
          simp only [Cond.Holds, D, hone]
          exact mt hcond.mp hc) hμ
  refine ⟨μ, ?_, fun z hz => ⟨(hsup z hz).1,
      fun j hj => (hsup z hz).2 j hj |>.trans (congrFun hmyc j)⟩, hmap⟩
  rw [compileCodeMultiWithRand_branch]
  refine ((ExecCodeDistBounded.of_execBounded hyc).seq_pure hbr).mono ?_
  have hsle : (sC : ℝ≥0∞) + step ≤ (F : ℝ≥0∞) * step := by
    have : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
    exact_mod_cast (show sC + step ≤ F * step by nlinarith)
  rw [← (show (step : ℝ≥0∞) = if takePos then 1 else 2 by cases takePos <;> simp [step]),
    mul_add (F : ℝ≥0∞), add_comm (sC : ℝ≥0∞), add_assoc]
  exact add_le_add le_rfl (by simpa [add_comm] using hsle)

private theorem multiDist_loopWrap (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r)
    (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    {μ₀ : PMF (Data r)} {T₀ : ℝ≥0∞}
    (hge : ((6 * (3 * oversampleCap C a) + 5 : ℕ) : ℝ≥0∞) ≤
      (randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)
    (hin : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      MultiLoopSynced r (3 * oversampleCap C a) cond x yc →
      MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) yc μ₀
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let c := if isU then Code.loopUntil cond body else Code.loop cond body
    (∀ tgt, MultiRel r D base S w₁ w₂ x tgt →
      MultiDistSim C a r base S w₁ w₂ tailMem
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c)
        tgt μ₀ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)) ∧
    (∀ u cond' body', c = (if u then .loopUntil cond' body' else .loop cond' body') →
      ∀ tgt, MultiRel r D base S w₁ w₂ x tgt → MultiLoopSynced r D cond' x tgt →
        MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a u cond' body') tgt μ₀
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  refine ⟨fun tgt hr => ?_, fun u _ _ heq => by cases isU <;> cases u <;> cases heq <;> exact hin⟩
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  obtain ⟨μ, hμ, hsup, hmap⟩ := hin yc hryc ⟨hone, hcond⟩
  have hcode : compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (compileCondMulti r D cond) (multiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileCodeMultiWithRand_loop, compileCodeMultiWithRand_loopUntil,
      multiLoopCode, D]
  rw [hcode]
  exact ⟨μ, ((ExecCodeDistBounded.of_execBounded hyc).seq_pure hμ).mono
      (le_of_eq (add_tsub_cancel_of_le hge)),
    fun z hz => ⟨(hsup z hz).1, fun j hj => (hsup z hz).2 j hj |>.trans (congrFun hmyc j)⟩, hmap⟩

private theorem multiDist_bodyCond (hw₂ : 2 ≤ w₂) (cond : Cond r)
    {tailMem : ℕ → ℕ} {body : Code (wordBasis isExact) r} {μ₁ : PMF (Data r)} {T₁ : ℝ≥0∞}
    {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    (hsim : MultiDistSim C a r base S w₁ w₂ tailMem
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      tgt μ₁ T₁) :
    let D := 3 * oversampleCap C a
    ∃ μbc, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          (compileCondMulti r D cond)) tgt μbc (T₁ + (6 * D + 5 : ℕ)) ∧
      (∀ u ∈ μbc.support, MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem u ∧
        MultiLoopSynced r D cond (decodeMultiData r D base S w₁ w₂ tailMem u) u) ∧
      μbc.map (decodeMultiData r D base S w₁ w₂ tailMem) = μ₁ := by
  classical
  let D := 3 * oversampleCap C a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  obtain ⟨μb, hμb, hsb, hmb⟩ := hsim
  let stepC (u : Data (multiRegs r D)) : Data (multiRegs r D) :=
    if hr : MultiRel r D base S w₁ w₂ (dec u) u then
      (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr).choose
    else u
  have hsc_sp {u} (hu : u ∈ μb.support) :
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCondMulti r D cond) u (stepC u)
          (6 * D + 5) ∧
        MultiRel r D base S w₁ w₂ (dec u) (stepC u) ∧ (stepC u).mem = u.mem ∧
        MultiLoopSynced r D cond (dec u) (stepC u) := by
    have hsp := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond
      (hsb u hu).1).choose_spec
    have heq : stepC u = (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂)
        (by omega) cond (hsb u hu).1).choose := dite_eq_left (hsb u hu).1
    obtain ⟨hy, hry, hrestC⟩ := heq.symm ▸ hsp
    obtain ⟨hmy, hone, _, hcond⟩ := hrestC
    exact ⟨hy, hry, hmy, hone, hcond⟩
  refine ⟨μb.map stepC, hμb.seq_const (μ₂ := fun u => PMF.pure (stepC u))
      (T₂ := fun _ => (6 * D + 5 : ℕ))
      (fun u hu => ExecCodeDistBounded.of_execBounded (hsc_sp hu).1) (fun _ _ => le_rfl),
    fun u hu => ?_, ?_⟩
  · supp_cases hu with ⟨v, hv, rfl⟩
    obtain ⟨_, hry, hmy, hsy⟩ := hsc_sp hv
    have hdeq : decodeMultiData r D base S w₁ w₂ tailMem (stepC v) = dec v :=
      decodeMulti_eq hry (decodeMulti_tail v)
    exact ⟨⟨hdeq.symm ▸ hry, fun j hj => (congrFun hmy j).trans ((hsb v hv).2 j hj)⟩,
      hdeq.symm ▸ hsy⟩
  · rw [PMF.map_comp, ← hmb]
    exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u hu =>
      decodeMulti_eq (hsc_sp hu).2.1 (decodeMulti_tail u)

private theorem multiDist_loopIter (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r)
    (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞}
    (hc : if isU then ¬cond.Holds x else cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt)
    (ihb : MultiDistSim C a r base S w₁ w₂ tailMem
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      tgt μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁))
    (ihl : ∀ y ∈ μ₁.support, (∀ k, S ≤ k → y.mem k = tailMem k) →
      ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ y u →
      MultiLoopSynced r (3 * oversampleCap C a) cond y u →
      MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) u (μ₂ y)
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y -
          (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) tgt (μ₁.bind μ₂)
      ((F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  obtain ⟨μbc, hμbc, hbc_sup, hbc_map⟩ := multiDist_bodyCond hw₂ cond ihb
  obtain ⟨pick, hcl, hsup, hmap, hsum_eq⟩ := ExecCodeDistBy.bind_pick_of_proj
    (leaf' := ExecRandBounded w₂ (base + packedWords S w₁ w₂))
    (T₂' := fun y => (F : ℝ≥0∞) * T₂ y - sC) dec
    (fun u => MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem u ∧ MultiLoopSynced r D cond (dec u) u)
    (MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem) hbc_sup hbc_map fun u hu hok => by
      obtain ⟨μ₂', hμ₂', hs₂, hm₂⟩ := ihl (dec u) hu (decodeMulti_tail u) u hok.1.1 hok.2
      exact ⟨μ₂', hμ₂', fun v hv =>
        ⟨(hs₂ v hv).1, fun j hj => (hs₂ v hv).2 j hj |>.trans (hok.1.2 j hj)⟩, hm₂⟩
  have hcost : ((F : ℝ≥0∞) * T₁ + sC) + 2 + ∑' u, μbc u * ((F : ℝ≥0∞) * T₂ (dec u) - sC) ≤
      (F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - sC := by
    refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
    have hfg := randMultiStepFactor_ge_cond C a maxBits
    have hsum : (∑' u, μbc u * ((F : ℝ≥0∞) * T₂ (dec u) - sC)) ≤
        (F : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
      rw [hsum_eq, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun y => (mul_le_mul_right tsub_le_self _).trans_eq (mul_left_comm _ _ _)
    rw [mul_add (F : ℝ≥0∞), mul_add (F : ℝ≥0∞), add_right_comm _ _ (sC : ℝ≥0∞),
      add_assoc ((F : ℝ≥0∞) * T₁), add_assoc ((F : ℝ≥0∞) * T₁)]
    exact add_le_add (add_le_add le_rfl (by exact_mod_cast (by omega : sC + 2 + sC ≤ F * 2))) hsum
  refine ⟨μbc.bind pick, ?_, hsup, hmap⟩
  cases isU
  · exact (ExecCodeDistBounded.loop_iter
      (by simp only [Cond.Holds, hsy.1, hsy.2.mpr hc]) hμbc hcl).mono hcost
  · exact (ExecCodeDistBounded.loopUntil_iter (by
      simp only [Cond.Holds, hsy.1]
      exact mt hsy.2.mp hc) hμbc hcl).mono hcost

private theorem multiDist_loopGeometric (hw₂ : 2 ≤ w₂) (cond : Cond r)
    (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {I Q : Data r → Prop}
    {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : Data r}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x)
    (ihb : ∀ z, I z → cond.Holds z → (∀ k, S ≤ k → z.mem k = tailMem k) →
      ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z u →
        MultiDistSim C a r base S w₁ w₂ tailMem
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          u (μ_body z) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z))
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a false cond body) tgt
      (Probability.PMF.loopExit cond.Holds μ_body x)
      ((F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) - (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set L := base + packedWords S w₁ w₂
  let dec := decodeMultiData r D base S w₁ w₂ tailMem
  let guard : Cond (multiRegs r D) := .eq (multiCondReg r D) (multiOneReg r D)
  let Ok (u : Data (multiRegs r D)) : Prop :=
    MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem u ∧ MultiLoopSynced r D cond (dec u) u
  have hdec_tgt : dec tgt = x := decodeMulti_eq hr htail
  obtain ⟨μ, hμ, hsup, hmap⟩ := ExecCodeDistBy.loop_geometric_of_proj
    (leaf' := ExecRandBounded w₂ L) (cond := cond.Holds) (cond' := guard)
    (body' := .seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      (compileCondMulti r D cond)) dec Ok
    (fun hu => ⟨fun he => hu.2.2.mp (he.trans hu.2.1), fun hc => (hu.2.2.mpr hc).trans hu.2.1.symm⟩)
    (T_body' := fun z => (F : ℝ≥0∞) * T_body z + sC) (B_body' := (F : ℝ≥0∞) * B_body + sC)
    hp_pos hp_top
    (fun u hu hIu hcu => by
      obtain ⟨μbc, hμbc, hsp, hm⟩ :=
        multiDist_bodyCond hw₂ cond (ihb (dec u) hIu hcu (decodeMulti_tail u) u hu.1.1)
      exact ⟨μbc, hμbc, fun v hv =>
        ⟨⟨(hsp v hv).1.1, fun j hj => (hsp v hv).1.2 j hj |>.trans (hu.1.2 j hj)⟩, (hsp v hv).2⟩,
        hm⟩)
    (fun z hIz hcz => add_le_add (mul_le_mul_right (hB z hIz hcz) _) le_rfl) hinv hp_exit
    ⟨⟨by rwa [show decodeMultiData r D base S w₁ w₂ tailMem tgt = x from hdec_tgt],
      fun _ _ => rfl⟩, hdec_tgt.symm ▸ hsy⟩ (hdec_tgt.symm ▸ hx)
  exact ⟨μ, hμ.mono (randMulti_loopGeometric_cost_le C a maxBits B_body p_exit),
    fun z hz => (hsup z hz).1, by rwa [hdec_tgt] at hmap⟩

private theorem multiDist_loopExit (isU : Bool) (cond : Cond r)
    (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let k : ℝ≥0∞ := if isU then 1 else 2
    MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) tgt (PMF.pure x)
      ((F : ℝ≥0∞) * k - (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  refine ⟨PMF.pure tgt, ?_, fun z hz => by
      supp_cases hz
      exact ⟨by rwa [decodeMulti_eq hr htail], fun _ _ => rfl⟩,
    by simp [decodeMulti_eq hr htail]⟩
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact (ExecCodeDistBounded.loop_exit (by
        simp only [Cond.Holds, hsy.1]
        exact mt hsy.2.mp hc)).mono
      (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
        exact_mod_cast (show 2 + sC ≤ F * 2 by omega)))
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact (ExecCodeDistBounded.loopUntil_exit
        (by simp only [Cond.Holds, hsy.1, hsy.2.mpr hc])).mono
      (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
        rw [mul_one]
        exact_mod_cast (show 1 + sC ≤ F by omega)))

private theorem multiDist_sim_core (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {tailMem : ℕ → ℕ}
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src : Data r} {μ_src : PMF (Data r)} {T_src : ℝ≥0∞}
    (htail : ∀ k, S ≤ k → src.mem k = tailMem k)
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiStepFactor C a maxBits
    (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
      MultiDistSim C a r base S w₁ w₂ tailMem
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt μ_src
        ((F : ℝ≥0∞) * T_src)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
        MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) tgt μ_src
          ((F : ℝ≥0∞) * T_src - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  let P : Code (wordBasis isExact) r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
    fun c src μ_src T_src =>
      maxConstBits c ≤ maxBits → (∀ k, S ≤ k → src.mem k = tailMem k) →
        (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
          MultiDistSim C a r base S w₁ w₂ tailMem
            (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c) tgt μ_src
            ((F : ℝ≥0∞) * T_src)) ∧
        (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
          ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
            MultiDistSim C a r base S w₁ w₂ tailMem (multiLoopCode C a isU cond body) tgt μ_src
              ((F : ℝ≥0∞) * T_src - (6 * D + 5 : ℕ)))
  have hloop_exit (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {x : Data r}
      (hc : if isU then cond.Holds x else ¬cond.Holds x) :
      P (if isU then .loopUntil cond body else .loop cond body) x (PMF.pure x)
        (if isU then 1 else 2) := fun _ htail =>
    multiDist_loopWrap hw₂ isU cond body (by cases isU <;> simp only [Bool.false_eq_true,
      ↓reduceIte, mul_one] <;> exact_mod_cast (by omega : sC ≤ _))
      (multiDist_loopExit (maxBits := maxBits) isU cond body htail hc)
  have hloop_step (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
      {x : Data r} {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
      {Tl : Data r → ℝ≥0∞} (hc : if isU then ¬cond.Holds x else cond.Holds x)
      (ihb : P body x μb Tb)
      (ihl : ∀ y ∈ μb.support, P (if isU then .loopUntil cond body else .loop cond body)
        y (μl y) (Tl y)) :
      P (if isU then .loopUntil cond body else .loop cond body) x (μb.bind μl)
        (Tb + 2 + ∑' y, μb y * Tl y) := by
    intro hbits htail
    have hbb : maxConstBits body ≤ maxBits := by cases isU <;> exact hbits
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      rw [mul_add, mul_add]
      exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans
        (le_add_self.trans le_self_add)
    exact multiDist_loopWrap hw₂ isU cond body hge fun tgt hr hsy =>
      multiDist_loopIter hw₂ isU cond body hc tgt hsy ((ihb hbb htail).1 tgt hr)
        fun y hy hty => (ihl y hy hbits hty).2 isU cond body rfl
  suffices P c src μ_src T_src from this hbits htail
  refine ExecCodeDistBy.elim_prim (P := P) (h := h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c x μ μ' T T' ih hμ hT hbits htail
    subst hμ
    obtain ⟨ih1, ih2⟩ := ih hbits htail
    exact ⟨fun tgt hr =>
        let ⟨ν, hν, hs, hm⟩ := ih1 tgt hr
        ⟨ν, hν.mono (mul_le_mul_right hT _), hs, hm⟩,
      fun isU cond body hc tgt hr hsy =>
        let ⟨ν, hν, hs, hm⟩ := ih2 isU cond body hc tgt hr hsy
        ⟨ν, hν.mono (tsub_le_tsub_right (mul_le_mul_right hT _) _), hs, hm⟩⟩
  · intro x _ htail
    refine ⟨fun tgt hr => ⟨PMF.pure tgt, by
        rw [compileCodeMultiWithRand_skip]
        exact (ExecCodeDistBounded.of_execBounded ⟨0, le_rfl, .skip⟩).mono (by simp),
      fun z hz => by
        supp_cases hz
        exact ⟨(decodeMulti_eq hr htail).symm ▸ hr, fun _ _ => rfl⟩,
      by rw [PMF.pure_map, decodeMulti_eq hr htail]⟩, fun u _ _ hc => by cases u <;> cases hc⟩
  · intro o x m ho hbits htail
    refine ⟨fun tgt hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    rcases o with o | ⟨d, s⟩
    · simp only [evalBoundedRandOp, Option.map_eq_some_iff] at ho
      obtain ⟨y, hy, rfl⟩ := ho
      obtain ⟨hb, ho⟩ := boundedInstructionSet_eval_eq_some.mp hy
      obtain ⟨yt, hyt, hry, hmy⟩ :=
        compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
      have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
        ((ExecCodeDistBounded.of_execRandBounded (.op hb ho)).mem_eq_of_ge y (by simp) k hk).trans
          (htail k hk)
      exact ⟨PMF.pure yt, by
          rw [compileCodeMultiWithRand_op]
          exact (ExecCodeDistBounded.of_execBounded hyt).mono
            (by simpa only [mul_one] using Nat.cast_le.mpr (le_max_left _ _)),
        fun z hz => by
          supp_cases hz
          exact ⟨(decodeMulti_eq hry hst).symm ▸ hry, hmy⟩,
        by rw [PMF.pure_map, decodeMulti_eq hry hst, ProbComp.eval_pure]⟩
    · simp only [evalBoundedRandOp, evalGenericOp, Option.ite_none_right_eq_some,
        Option.some.injEq] at ho
      obtain ⟨_, rfl⟩ := ho
      obtain ⟨μ, hμ, hsup, hmap⟩ := multiRandCode_execCodeDistBounded
        (L := base + packedWords S w₁ w₂) hw₂ hC d s hr
      refine ⟨μ, by
          rw [compileCodeMultiWithRand_rand]
          exact hμ.mono (by simpa only [mul_one] using Nat.cast_le.mpr (le_max_right _ _)),
        fun z hz => by
          obtain ⟨hzm, k, hrelk⟩ := hsup z hz
          exact ⟨(decodeMulti_eq hrelk htail).symm ▸ hrelk, fun j _ => congrFun hzm j⟩, ?_⟩
      rw [Cslib.Probability.PMF.map_congr_on_support _ _
          (decodeMultiData r D base S w₁ w₂ x.mem) fun z hz => by
        obtain ⟨-, k, hrelk⟩ := hsup z hz
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm,
        hmap, ProbComp.eval_map]
  · intro c₁ c₂ x μ₁ μ₂ T₁ T₂ ih₁ ih₂ hbits htail
    refine ⟨fun tgt hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨μ₁', hμ₁', hs₁, hm₁⟩ := (ih₁ (le_trans (le_max_left _ _) hbits) htail).1 tgt hr
    obtain ⟨pick, hc₂, hsup, hmap, hsum⟩ := ExecCodeDistBy.bind_pick_of_proj
      (leaf' := ExecRandBounded w₂ (base + packedWords S w₁ w₂))
      (T₂' := fun y => (F : ℝ≥0∞) * T₂ y) dec
      (MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem)
      (MultiDistOk C a r base S w₁ w₂ tailMem tgt.mem) hs₁ hm₁ fun u hu hok => by
        obtain ⟨μ₂', hμ₂', hs₂, hm₂⟩ :=
          (ih₂ (dec u) hu (le_trans (le_max_right _ _) hbits) (decodeMulti_tail u)).1 u hok.1
        exact ⟨μ₂', hμ₂', fun v hv =>
          ⟨(hs₂ v hv).1, fun j hj => (hs₂ v hv).2 j hj |>.trans (hok.2 j hj)⟩, hm₂⟩
    refine ⟨μ₁'.bind pick, ?_, hsup, hmap⟩
    rw [compileCodeMultiWithRand_seq]
    refine (hμ₁'.seq hc₂).mono (le_of_eq ?_)
    rw [mul_add (F : ℝ≥0∞), hsum, ← ENNReal.tsum_mul_left]
    exact congrArg _ (tsum_congr fun _ => by ac_rfl)
  · exact fun hc ih hbits htail => ⟨fun tgt hr => multiDist_branch hw₂ true _ _ _ hc tgt hr
        (ih (le_trans (le_max_left _ _) hbits) htail).1, fun u _ _ heq => by cases u <;> cases heq⟩
  · exact fun hc ih hbits htail => ⟨fun tgt hr => multiDist_branch hw₂ false _ _ _ hc tgt hr
        (ih (le_trans (le_max_right _ _) hbits) htail).1, fun u _ _ heq => by cases u <;> cases heq⟩
  · exact fun hc => hloop_exit false _ _ hc
  · exact fun hc => hloop_exit true _ _ hc
  · exact fun hc ihb ihl => hloop_step false _ _ hc ihb ihl
  · exact fun hc ihb ihl => hloop_step true _ _ hc ihb ihl
  · intro cond body I Q μ_body T_body B_body p_exit x hp_pos hp_top ihb hB hinv hp_exit hx
      hbits htail
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      rw [mul_add]
      exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans le_add_self
    exact multiDist_loopWrap hw₂ false cond body hge fun tgt hr hsy =>
      multiDist_loopGeometric hw₂ cond body hp_pos hp_top htail hB hinv hp_exit hx
        (fun z hIz hcz htz => (ihb z hIz hcz hbits htz).1) tgt hr hsy

end MultiDist

/-- Full-`Code` (including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric`)
tight frontier-bounded compositional `ExecCodeDistBounded` lifting for `compileCodeRand` at
address limit `L = base + packedWords S w₁ w₂`, preserving memory outside `[base, L)`. -/
theorem compileCodeRand_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        (∀ addr, L ≤ addr → z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        μ_src := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    exact single_bidir_execCodeDistBounded hw₂ hle hfit htb hrel h
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    obtain ⟨h1e, ht₁b, hrel₁, hwSlot, hrest⟩ := bidir_exactWidth_step (L := L) htb hrel
    have hw₁eq := hrest.1
    obtain ⟨μm, hμm, hsm, hmm⟩ :=
      (multiDist_sim_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h).1 (t₁.comap (Fin.castAdd r)) hrel₁
    have hcd : ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt
        (μm.map fun u => u.extend (Fin.castAdd r) t₁)
        (randMultiStepFactor C a (maxConstBits c) * T_src + 2) := by
      rw [compileCodeRand_def, compileCodeWithRand_def]
      refine ((ExecCodeDistBounded.of_execBoundedExact h1e).seq_pure (.branch_pos
        (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
        (by grind [Cond.Holds]) (hμm.rename hinj))).mono (le_of_eq ?_)
      rw [Nat.cast_one, ← one_add_one_eq_two]
      ac_rfl
    refine ⟨_, hcd, fun z hz => ?_, ?_⟩
    · have hhi := hcd.mem_eq_of_ge z hz
      supp_cases hz with ⟨u, hu, rfl⟩
      obtain ⟨hur, hum⟩ := hsm u hu
      exact ⟨Data.Bounded.extend hinj hur.tgt_bounded ht₁b, hum, hhi, by
        simpa only [Data.comap_extend hinj] using hur⟩
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ =>
        congrArg _ (Data.comap_extend hinj u t₁)

/-- Full-`Code` (including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric`)
compositional `ExecCodeDist` lifting for `compileCodeRand` across both growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁ ≤ C * w₂`) regimes. -/
theorem compileCodeRand_execCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2
    ∃ μ, ExecCodeDist w₂ (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧ (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        μ_src :=
  let ⟨μ, hcd, hs, hm⟩ := compileCodeRand_execCodeDistBounded hw₂ hC hfit htb hrel h
  ⟨μ, hcd.toExecCodeDist, fun z hz =>
    let ⟨h1, h2, _, h3⟩ := hs z hz
    ⟨h1, h2, h3⟩, hm⟩

end Cslib.WordRAM.WordSize
