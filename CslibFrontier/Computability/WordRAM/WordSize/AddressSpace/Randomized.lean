/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Multi
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.MultiRand
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRand
import CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRename
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Encode
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Single
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Randomized multi-limb word-size simulation for address-space word RAMs

This module instantiates the shared multi-limb `CodeMacro` (`multiMacro` and `multiMacroSound`) of
`WordSize.AddressSpace.Multi` at capacity `oversampleCap C a` with a port-free lift of
`multiRandCode C a` followed by `clearASMultiAll`, yielding a single `(c, q)` `SubprogSim`
certificate (`compileMultiRandSubprogSim`) for structured address-space programs over
`wordBasis isExact` whenever `2 ≤ w₂` and `w₁ ≤ C * w₂` (covering both `w₂ < w₁` and `w₁ ≤ w₂`,
including `w₁ = 0`, arbitrary `a : ℕ`, and universe-polymorphic, possibly empty `ι : Type*`; note
that `ASMultiRel` also entails `Fits w₂ w₁` and `Fits w₂` on every source port frontier via
`tgt_bounded`, `width_eq`, and `size_eq`).
For the growing regime `w₁ ≤ w₂` with `q = 0` and `StepSimCore.IsSingleRand`, use
`compileSingleSubprogSim` from `WordSize.AddressSpace.Single`.

The sampling gadget `asMultiRand` never accesses any address space, so it works under every
capability signature `σ` (including read-only and empty port sets). Lifting `multiRand_prepare`,
`oversampleSetupCode_exec`, `oversampleTrialCode_spec` (via `ReachTree.of_execRandBounded_zero`),
`multiRand_finish`, and `clearASMultiAll_execPeak` through `GeomExec.of_setup_teardown` and
`GeomExec.rename` establishes a `GeomExec` with single-round retry-probability bound
`oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b + 1)` and per-round step bound
`multiRandFirstTrySteps C a + (7 * (3 * oversampleCap C a) + 17)`. That single `GeomExec` yields:

* a uniform retry bound `asMultiRandRetryProb a w₂ = min (1 / 2) (1 / 2 ^ (a * w₂)) < 1` for all
  `a, w₂ : ℕ` (including `a = 0`), giving `compileMultiRandSubprogSim`, from which every
  randomized measure transfer (safety, peak frontiers, exact limiting output distribution, expected
  time, first-try union bound, and exponential tail bounds) follows via `StepSimRand`; and
* a strict `q = 0` simulation `compileMultiRandSubprogSimTwoPow` on runs satisfying `TwoPowRands`
  (every reachable non-faulting `Instr.rand` has `b + 1 = 2 ^ t`).

This module is original library infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRandStepFactor`: explicit per-step and per-retry-round
  instruction dilation upper bound of `compileMultiRand`.
* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRandRetryProb`: uniform per-round rejection
  probability bound `min (1 / 2) (1 / 2 ^ (a * w₂))` (with strict sub-unit bound
  `asMultiRandRetryProb_lt_one` for all `a, w₂ : ℕ`).
* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRand`, `compileMultiRand`: port-free multi-limb
  uniform sampling gadget and randomized multi-limb address-space compiler.
* `Cslib.WordRAM.WordSize.AddressSpace.TwoPowRands`: reachability predicate asserting that every
  reachable non-faulting `Instr.rand` has a power-of-two range `b + 1 = 2 ^ t`.
* `Cslib.WordRAM.WordSize.AddressSpace.compileMultiRandSubprogSim`,
  `compileMultiRandSubprogSimTwoPow`: `(c, q)` and strict dyadic (`q = 0`) `SubprogSim`
  certificates for `compileMultiRand` inside any enclosing flat program.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRand_geomExec`: `GeomExec` specification of
  `asMultiRand` with retry-probability bound `oversampleRejectProb`.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Program (Contains)
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword (radix value Bounded)

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Compiler, step factor, and retry-probability bound -/

/-- Per-step and per-retry-round target instruction bound of `compileMultiRand`, dominating both
`asMultiStepFactor (oversampleCap C a) maxBits` and one full `asMultiRand` attempt (setup, one
oversampling trial with loop control, output write-back, and `clearASMultiAll`). -/
@[expose] def asMultiRandStepFactor (C a maxBits : ℕ) : ℕ :=
  max (asMultiStepFactor (oversampleCap C a) maxBits)
    (multiRandFirstTrySteps C a + (7 * (3 * oversampleCap C a) + 17))

/-- Uniform upper bound on the per-round rejection probability of `asMultiRand` with oversampling
parameter `a` at target width `w₂`. Equals `1 / 2` when `a * w₂ = 0` and `1 / 2 ^ (a * w₂)`
whenever `1 ≤ a * w₂`. -/
@[expose] noncomputable def asMultiRandRetryProb (a w₂ : ℕ) : ℝ≥0∞ :=
  min (1 / 2) (1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞))

/-- `asMultiRandRetryProb a w₂` is strictly less than `1` for every `a, w₂ : ℕ` (including
`a = 0`). -/
theorem asMultiRandRetryProb_lt_one (a w₂ : ℕ) : asMultiRandRetryProb a w₂ < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

/-- Port-free multi-limb uniform sampling gadget: lifts `multiRandCode C a d s` into the embedded
`multiRegs r (3 * oversampleCap C a)` window and clears flags, base, and working scratch via
`clearASMultiAll`. -/
def asMultiRand {r k : ℕ} (C a : ℕ) (d s : Fin r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * oversampleCap C a) k) :=
  let D := 3 * oversampleCap C a
  .seq ((AddressSpace.Code.ofCodeRegOnly (multiRandCode C a d s)).rename (asMultiEmbed r D k))
    (clearASMultiAll r D k)

/-- Compile structured address-space code over `wordBasis isExact` onto the exact-basis multi-limb
layout (`3 * oversampleCap C a` limbs per source register) with width-ratio bound `C` and
oversampling parameter `a`, implementing `Atom.rand` via `asMultiRand C a`. -/
@[expose] def compileMultiRand (isExact : Bool) (C a : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * oversampleCap C a) k) :=
  compileMultiWithRand isExact (oversampleCap C a) portIdx baseOf (asMultiRand C a) c

/-! ## Lifting `oversampleCode` and `multiRandCode` to `GeomExec` -/

private theorem detReach_of_execBounded_zero [DecidableEq ι] {r w pc T : ℕ}
    {c : WordRAM.Code .exact r} {x : AddressSpace.Data ι r} {y : WordRAM.Data r}
    {mem : ℕ → ℕ} {pk : ι → ℕ} {p : AddressSpace.Program σ .exact r}
    (h : ExecBounded w 0 c ⟨x.regs, mem⟩ y T)
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ pk t)
    (hp : Contains p pc ((AddressSpace.Code.ofCodeRegOnly c).assemble pc)) :
    ∃ k, k ≤ T ∧ DetReach w p pk ⟨pc, x⟩
      ⟨pc + c.size, ⟨y.regs, x.addressSpaces⟩⟩ k := by
  obtain ⟨_, _, k, hk, hrest⟩ :=
    DetReach.of_codeExecPeak (CodeExecPeak.of_execBounded_zero (σ := σ) (x := x) h) hp
  obtain ⟨_, ⟨rfl, hpk⟩, hdr⟩ := hrest
  rw [AddressSpace.Code.size_ofCodeRegOnly] at hdr
  exact ⟨k, hk, hdr.mono_peak fun t => (hpk t).le.trans (hfr t)⟩

private theorem oversampleRejectProb_add_accept {β K b : ℕ} (hβ : 0 < β) :
    let N := β ^ K
    (((b + 1) * (N / (b + 1)) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) +
      oversampleRejectProb β K (b + 1) = 1 := by
  intro N
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hβ K).ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [oversampleRejectProb, ← ENNReal.add_div, ← Nat.cast_add,
    Nat.div_add_mod N (b + 1), ENNReal.div_self hN0 hNt]

private theorem oversampleRejectProb_le_retryProb {w₂ d a b : ℕ} (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) ≤
      asMultiRandRetryProb a w₂ := by
  refine le_min ?_ (oversampleRejectProb_lt_two_pow hb).le
  set β := radix w₂
  set K := oversampleDigits d a
  have hhalf : (1 : ℝ≥0∞) / 2 ≤
      (((b + 1) * (β ^ K / (b + 1)) : ℕ) : ℝ≥0∞) / ((β ^ K : ℕ) : ℝ≥0∞) := by
    rw [Nat.mul_comm, ← acceptSet_card (Nat.succ_pos b)]
    exact half_le_accept_prob (a := a) hb
  exact (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) / 2 ≠ ⊤)).mp
    ((add_le_add hhalf le_rfl).trans_eq
      ((oversampleRejectProb_add_accept (Nat.two_pow_pos _)).trans (ENNReal.add_halves 1).symm))

private theorem trial_tag_law {d a w₂ b : ℕ}
    {mt : ProbComp (WordRAM.Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support,
      value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a))) :
    let tagOf (y : WordRAM.Data (oversampleRegs d a)) : Option (Fin (b + 1)) :=
      if y.regs (oversampleDone d a) = 1 then some (oversampleOutFin d a w₂ b y) else none
    let q := oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1)
    let ν := (Prod.fst <$> mt).eval.map tagOf
    ν none = q ∧ ∀ j : Fin (b + 1), ν (some j) = (1 - q) * (ProbComp.unifFin b).eval j := by
  intro tagOf q ν
  set N := radix w₂ ^ oversampleDigits d a
  have hadd : (((b + 1) * (N / (b + 1)) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) + q = 1 :=
    oversampleRejectProb_add_accept (Nat.two_pow_pos _)
  have hq_le : q ≤ 1 := hadd ▸ le_add_self
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le
  have h1q : 1 - q = (((b + 1) * (N / (b + 1)) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) :=
    ENNReal.sub_eq_of_eq_add hq_top hadd.symm
  have hsome (j : Fin (b + 1)) : ν (some j) = (1 - q) * (ProbComp.unifFin b).eval j := by
    have hpre : ν (some j) = (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = j.val} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
      rw [ProbComp.eval_map] at hy
      supp_cases hy with ⟨u, hu, rfl⟩
      have hlt : value (radix w₂) u.1 (oversampleOut d a) < b + 1 :=
        (hsup u (ProbComp.support_eval mt ▸ hu)).1 ▸ Nat.mod_lt _ (Nat.succ_pos b)
      by_cases hd : u.1.regs (oversampleDone d a) = 1 <;>
        simp [tagOf, hd, oversampleOutFin, Fin.ext_iff, Nat.mod_eq_of_lt hlt]
    have hb0 : ((b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have hbt : ((b + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hpre, trial_accepted_measure hsup hlaw j, h1q, ProbComp.eval_unifFin,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_mul,
      div_eq_mul_inv, div_eq_mul_inv,
      mul_right_comm (((b + 1 : ℕ) : ℝ≥0∞) * ((N / (b + 1) : ℕ) : ℝ≥0∞)) (N : ℝ≥0∞)⁻¹,
      mul_comm ((b + 1 : ℕ) : ℝ≥0∞) ((N / (b + 1) : ℕ) : ℝ≥0∞),
      mul_assoc ((N / (b + 1) : ℕ) : ℝ≥0∞) ((b + 1 : ℕ) : ℝ≥0∞),
      ENNReal.mul_inv_cancel hb0 hbt, mul_one]
  refine ⟨?_, hsome⟩
  have htot : ν none + (1 - q) = q + (1 - q) := by
    have h1 := ν.tsum_coe
    rw [Cslib.Probability.tsum_option_eq] at h1
    simp_rw [hsome, ENNReal.tsum_mul_left, (ProbComp.unifFin b).eval.tsum_coe, mul_one] at h1
    exact h1.trans (add_tsub_cancel_of_le hq_le).symm
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp htot

private theorem oversampleTrial_reachTree [DecidableEq ι] {d a w₂ b pcL : ℕ}
    {st : AddressSpaceStore ι} {uregs : Fin (oversampleRegs d a) → ℕ} {pk : ι → ℕ}
    {p : AddressSpace.Program σ .exact (oversampleRegs d a)}
    {mt : ProbComp (WordRAM.Data (oversampleRegs d a) × ℕ)}
    (hfr : ∀ t, (st t).frontier ≤ pk t)
    (hpL : Contains p pcL ((AddressSpace.Code.loop (.eq (oversampleDone d a) (osZero d a))
      (AddressSpace.Code.ofCodeRegOnly (oversampleTrialCode d a))).assemble pcL))
    (hcd : uregs (oversampleDone d a) = uregs (osZero d a))
    (hmt : ExecRandBounded w₂ 0 (oversampleTrialCode d a) ⟨uregs, fun _ => 0⟩ mt)
    (hzero : ∀ v ∈ mt.support, v.1.regs (osZero d a) = 0) :
    let body : AddressSpace.Code σ .exact (oversampleRegs d a) :=
      AddressSpace.Code.ofCodeRegOnly (oversampleTrialCode d a)
    let exitOf (v : WordRAM.Data (oversampleRegs d a) × ℕ) :
        ReachExit ι (oversampleRegs d a) (Option (Fin (b + 1))) :=
      if v.1.regs (oversampleDone d a) = 1 then
        ⟨some (oversampleOutFin d a w₂ b v.1), ⟨pcL + body.size + 3, ⟨v.1.regs, st⟩⟩, 1 + v.2 + 3⟩
      else
        ⟨none, ⟨pcL, ⟨v.1.regs, st⟩⟩, 1 + v.2 + 1⟩
    ReachTree w₂ p pk ⟨pcL, ⟨uregs, st⟩⟩ (mt.eval.map exitOf) := by
  intro body exitOf
  have henter : DetReach w₂ p pk ⟨pcL, ⟨uregs, st⟩⟩ ⟨pcL + 2, ⟨uregs, st⟩⟩ 1 :=
    .step hfr (by simp [AddressSpace.step, hpL.head, Cond.Holds, hcd]) (.refl hfr)
  have htrial := ReachTree.of_execRandBounded_zero (x := ⟨uregs, st⟩) hmt rfl hfr
    (AddressSpace.contains_loop_body hpL)
  let κ (e : ReachExit ι (oversampleRegs d a) (WordRAM.Data (oversampleRegs d a))) :
      PMF (ReachExit ι (oversampleRegs d a) (Option (Fin (b + 1)))) :=
    if e.tag.regs (oversampleDone d a) = 1 then
      PMF.pure ⟨some (oversampleOutFin d a w₂ b e.tag),
        ⟨pcL + body.size + 3, ⟨e.tag.regs, st⟩⟩, 3⟩
    else
      PMF.pure ⟨none, ⟨pcL, ⟨e.tag.regs, st⟩⟩, 1⟩
  have hrt2 := (htrial.prepend_detReach henter).bind (κ := κ) fun e he => by
    supp_cases he with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hback : AddressSpace.step w₂ p ⟨pcL + 2 + body.size, ⟨v.1.regs, st⟩⟩ =
        .next ⟨pcL, ⟨v.1.regs, st⟩⟩ := by
      simp only [AddressSpace.step, body, AddressSpace.contains_loop_back hpL]
    dsimp only [κ]
    split_ifs with hd1
    · have hz0 := hzero v (ProbComp.support_eval mt ▸ hv)
      exact ReachTree.of_detReach _ (.step hfr hback
        (.step (s' := ⟨pcL + 1, ⟨v.1.regs, st⟩⟩) hfr
          (by simp [AddressSpace.step, hpL.head, Cond.Holds, hd1, hz0])
          (.step hfr (by simp [AddressSpace.step, body, hpL.cons_tail.head]) (.refl hfr))))
    · exact ReachTree.of_detReach _ (.step hfr hback (.refl hfr))
  refine Eq.mp (congrArg (ReachTree w₂ p pk ⟨pcL, ⟨uregs, st⟩⟩) ?_) hrt2
  simp only [pmf_norm]
  refine congrArg (PMF.bind mt.eval) (funext fun v => ?_)
  by_cases hd : v.1.regs (oversampleDone d a) = 1 <;> simp [exitOf, κ, hd, pmf_norm]

private theorem oversampleCode_geomExec [DecidableEq ι] {d a w₂ pc : ℕ}
    {x : AddressSpace.Data ι (oversampleRegs d a)} {pk : ι → ℕ}
    {p : AddressSpace.Program σ .exact (oversampleRegs d a)}
    (hw₂ : 2 ≤ w₂) (hxb : (⟨x.regs, fun _ => 0⟩ : WordRAM.Data (oversampleRegs d a)).Bounded w₂)
    (hin : Bounded (radix w₂) ⟨x.regs, fun _ => 0⟩ (oversampleIn d a))
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ pk t)
    (hp : Contains p pc ((AddressSpace.Code.ofCodeRegOnly (oversampleCode d a)).assemble pc)) :
    let b := value (radix w₂) ⟨x.regs, fun _ => 0⟩ (oversampleIn d a)
    GeomExec w₂ p ⟨pc, x⟩ pk (oversampleFirstTrySteps d a)
      (oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1))
      (ProbComp.unifFin b).eval
      (fun j s' => s'.pc = pc + (oversampleCode d a).size ∧
        s'.data.addressSpaces = x.addressSpaces ∧
        OversamplePost d a w₂ ⟨x.regs, fun _ => 0⟩ ⟨s'.data.regs, fun _ => 0⟩ ∧
        value (radix w₂) ⟨s'.data.regs, fun _ => 0⟩ (oversampleOut d a) = j.val) := by
  intro b
  set st := x.addressSpaces
  set pcL := pc + (oversampleSetupCode d a).size
  let body : AddressSpace.Code σ .exact (oversampleRegs d a) :=
    AddressSpace.Code.ofCodeRegOnly (oversampleTrialCode d a)
  have hpL : Contains p pcL
      ((AddressSpace.Code.loop (.eq (oversampleDone d a) (osZero d a)) body).assemble pcL) := by
    have h := AddressSpace.contains_seq_right
      (c₁ := AddressSpace.Code.ofCodeRegOnly (oversampleSetupCode d a))
      (c₂ := AddressSpace.Code.loop (.eq (oversampleDone d a) (osZero d a)) body) hp
    rwa [AddressSpace.Code.size_ofCodeRegOnly] at h
  have hexitPc : pcL + body.size + 3 = pc + (oversampleCode d a).size := by
    rw [show body.size = (oversampleTrialCode d a).size from
      AddressSpace.Code.size_ofCodeRegOnly _]
    exact (Nat.add_assoc _ _ _).trans (Nat.add_assoc _ _ _)
  obtain ⟨z₀, hz₀, hinv₀, hdone₀⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨kPre, hkPre, hdrPre⟩ := detReach_of_execBounded_zero
    (ExecBounded.of_execWithin_regOnly (oversampleSetupCode_isRegOnly d a) hz₀) hfr hp.append_left
  refine GeomExec.of_setup_teardown (c_try := oversampleTrialSteps d a + 4) (c_post := 0)
    hdrPre ?_ (fun _ v hv => ⟨v, 0, le_rfl, ?_, hv⟩)
    (by
      dsimp only [oversampleFirstTrySteps]
      omega)
  · have hz₀m : z₀.mem = fun _ => 0 := hinv₀.mem_eq
    refine ⟨fun u => u.pc = pcL ∧ u.data.addressSpaces = st ∧
        (⟨u.data.regs, fun _ => 0⟩ : WordRAM.Data _).Bounded w₂ ∧
        OversampleInv d a w₂ b (fun _ => 0) ⟨u.data.regs, fun _ => 0⟩ ∧
        u.data.regs (oversampleDone d a) = 0,
      ⟨rfl, rfl, hz₀m ▸ hz₀.bounded hxb, hz₀m ▸ hinv₀, hdone₀⟩, ?_⟩
    rintro ⟨_, uregs, _⟩ ⟨rfl, rfl, hub, huinv, hudone⟩
    obtain ⟨mt, hmt, -, hsupt, hlawt⟩ :=
      oversampleTrialCode_spec (L := 0) hw₂ (value_oversampleIn_lt hin) huinv
    have hrt := oversampleTrial_reachTree (b := b) hfr hpL
      (hudone.trans huinv.zero_eq.symm) hmt (fun v hv => (hsupt v hv).2.1.zero_eq)
    obtain ⟨hnone, hsome⟩ := trial_tag_law (b := b)
      (fun u hu =>
        let ⟨_, _, _, _, hrest⟩ := hsupt u hu
        let ⟨hvov, _, hacc⟩ := hrest
        ⟨hvov, hacc⟩) hlawt
    refine ⟨_, _, le_rfl, hrt, fun z hz => ?_,
      (congrFun (congrArg DFunLike.coe ?htag) none).trans hnone,
      fun j => (congrFun (congrArg DFunLike.coe ?htag) (some j)).trans (hsome j)⟩
    · supp_cases hz with ⟨v, hv, rfl⟩
      have hvs := ProbComp.support_eval mt ▸ hv
      obtain ⟨hvt, hvinv, _, hvob, hrest⟩ := hsupt v hvs
      obtain ⟨hvov, hvdle, _⟩ := hrest
      have hvb : v.1.Bounded w₂ := hmt.toExecRand.bounded hub hvs
      have hvm : v.1.mem = fun _ => 0 := hvinv.mem_eq
      split_ifs with hd1 <;> dsimp only
      · have hlt := hvov ▸ Nat.mod_lt (drawObs d a w₂ v.1).val (Nat.succ_pos b)
        exact ⟨by omega, by omega, hexitPc, rfl,
          ⟨hvm ▸ hvb, rfl, in_map_eq_of_val hw₂ hin hvinv.in_bounded hvinv.in_val, hvob,
            Nat.le_of_lt_succ hlt⟩, (Nat.mod_eq_of_lt hlt).symm⟩
      · exact ⟨by omega, by omega, rfl, rfl, hvm ▸ hvb, hvm ▸ hvinv, by omega⟩
    · simp only [ProbComp.eval_map, pmf_norm]
      refine congrArg (PMF.bind mt.eval) (funext fun v => ?_)
      by_cases hd : v.1.regs (oversampleDone d a) = 1 <;> simp [hd]
  · exact .refl fun t => (congrArg (fun s => (s t).frontier) hv.2.1).le.trans (hfr t)

private theorem multiRandCode_geomExec [DecidableEq ι] {r C a base w₁ w₂ pc : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r)
    {srcF : WordRAM.Data r}
    {x : AddressSpace.Data ι (multiRegs r (3 * oversampleCap C a))}
    {pk : ι → ℕ}
    {p : AddressSpace.Program σ .exact (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base 0 w₁ w₂ srcF ⟨x.regs, fun _ => 0⟩)
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ pk t)
    (hp : Contains p pc
      ((AddressSpace.Code.ofCodeRegOnly (multiRandCode C a d s)).assemble pc)) :
    let D := 3 * oversampleCap C a
    GeomExec w₂ p ⟨pc, x⟩ pk (multiRandFirstTrySteps C a)
      (oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (srcF.regs s + 1))
      (ProbComp.unifFin (srcF.regs s)).eval
      (fun j s' => s'.pc = pc + (multiRandCode C a d s).size ∧
        s'.data.addressSpaces = x.addressSpaces ∧
        MultiRel r D base 0 w₁ w₂ (srcF.set d j.val) ⟨s'.data.regs, fun _ => 0⟩) := by
  intro D
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let cPre := copyToScratch r D s (osInOff C a) (osInOff_le C a)
  let cOs := oversampleCode (3 * C) a
  let cPost : WordRAM.Code .exact (multiRegs r D) :=
    .seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
      (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)
  rw [multiRandCode_def] at hp
  have hpMid := AddressSpace.contains_seq_right (c₁ := AddressSpace.Code.ofCodeRegOnly cPre)
    (c₂ := AddressSpace.Code.ofCodeRegOnly (.seq (cOs.rename emb) cPost)) hp
  rw [AddressSpace.Code.size_ofCodeRegOnly] at hpMid
  have hpOs : Contains p (pc + cPre.size)
      (((AddressSpace.Code.ofCodeRegOnly cOs).rename emb).assemble (pc + cPre.size)) := by
    rw [AddressSpace.Code.rename_ofCodeRegOnly]
    exact hpMid.append_left
  have hpPost := AddressSpace.contains_seq_right
    (c₁ := AddressSpace.Code.ofCodeRegOnly (cOs.rename emb))
    (c₂ := AddressSpace.Code.ofCodeRegOnly cPost) hpMid
  rw [AddressSpace.Code.size_ofCodeRegOnly, WordRAM.Code.size_rename] at hpPost
  obtain ⟨y, hey, hym, hrel_y, hprep⟩ := multiRand_prepare (L := 0) hw₂ hC s hrel
  obtain ⟨hbd_in, hin_val⟩ := hprep
  obtain ⟨kPre, hkPre, hdrPre⟩ := detReach_of_execBounded_zero hey hfr hp.append_left
  obtain ⟨hpad, hemb⟩ := embed_replicate_halt_assemble hpOs
  have hyb : (⟨y.regs ∘ emb, fun _ => 0⟩ : WordRAM.Data _).Bounded w₂ :=
    ⟨fun i => hrel_y.tgt_bounded.1 (emb i), fun _ => fits_zero w₂⟩
  let yAS : AddressSpace.Data ι (multiRegs r D) := ⟨y.regs, x.addressSpaces⟩
  have hos := oversampleCode_geomExec (x := yAS.comap emb) hw₂ hyb hbd_in hfr hpad
  dsimp only at hos
  rw [show value (radix w₂) ⟨(yAS.comap emb).regs, fun _ => 0⟩ (oversampleIn (3 * C) a) =
      srcF.regs s from hin_val] at hos
  have hosR := hos.rename hinj hemb
  refine GeomExec.of_setup_teardown (c_post := osTailLen C a + (D + 1)) hdrPre hosR ?_ ?_
  · rintro j _ ⟨u, ⟨hupc, huas, hupost, huval⟩, rfl⟩
    have hupost' : OversamplePost (3 * C) a w₂ (y.comap emb) ⟨u.data.regs, fun _ => 0⟩ := by
      rw [WordRAM.Data.comap, hym]
      exact hupost
    obtain ⟨z, hez, hrel_z, hzm, _⟩ := multiRand_finish (L := 0) d s hrel_y hin_val hupost'
    obtain ⟨kPost, hkPost, hdrPost⟩ := detReach_of_execBounded_zero (c := cPost)
      (x := u.data.extend emb yAS) hez (fun t => by simpa [huas] using hfr t) hpPost
    have hsz : pc + cPre.size + cOs.size + cPost.size = pc + (multiRandCode C a d s).size := by
      simp only [multiRandCode_def, cPre, cOs, cPost, D, Cslib.Program.Code.size,
        WordRAM.Code.size_rename, Nat.add_assoc]
    have hzm0 : z.mem = fun _ => 0 := hzm.trans hym
    refine ⟨⟨pc + (multiRandCode C a d s).size, ⟨z.regs, x.addressSpaces⟩⟩, kPost, hkPost,
      hupc.symm ▸ hsz ▸ huas ▸ hdrPost, rfl, rfl, huval ▸ hzm0 ▸ hrel_z⟩
  · dsimp only [D, multiRandFirstTrySteps, osTailLen, oversampleCap] at hkPre ⊢
    omega

/-- `GeomExec` specification of `asMultiRand C a d s` for `2 ≤ w₂` and `w₁ ≤ C * w₂`: from any
`ASMultiRel`-related state, each round runs in at most
`multiRandFirstTrySteps C a + (7 * (3 * oversampleCap C a) + 17)` steps, retries with probability
at most `oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (src.regs s + 1)`, and on
acceptance writes a uniform draw from `Fin (src.regs s + 1)` into `d`, leaves all address spaces and
`asMultiSizeReg` slots unchanged, and zeroes all flag, base, and working scratch registers. -/
theorem asMultiRand_geomExec [DecidableEq ι] {r k C a w₁ w₂ pc : ℕ}
    {portIdx : ι → Fin k} {baseOf pk : ι → ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r)
    {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r (3 * oversampleCap C a) k)}
    {p : AddressSpace.Program σ .exact (asMultiRegs r (3 * oversampleCap C a) k)}
    (hrel : ASMultiRel r (3 * oversampleCap C a) k w₁ w₂ portIdx baseOf src x)
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ pk t)
    (hp : Contains p pc ((asMultiRand (σ := σ) C a d s).assemble pc)) :
    let D := 3 * oversampleCap C a
    GeomExec w₂ p ⟨pc, x⟩ pk (multiRandFirstTrySteps C a + (7 * D + 17))
      (oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (src.regs s + 1))
      (ProbComp.unifFin (src.regs s)).eval
      (fun j s' => s'.pc = pc + (asMultiRand (σ := σ) (k := k) C a d s).size ∧
        ASMultiRel r D k w₁ w₂ portIdx baseOf (src.set d j.val) s'.data ∧
        s'.data.addressSpaces = x.addressSpaces ∧
        ASMultiScratchZero r D k s'.data ∧
        ∀ q : Fin k, s'.data.regs (asMultiSizeReg r D k q) = x.regs (asMultiSizeReg r D k q)) := by
  intro D
  have hinj : Function.Injective (asMultiEmbed r D k) := Fin.castAdd_injective _ _
  have hpClr := AddressSpace.contains_seq_right
    (c₁ := (AddressSpace.Code.ofCodeRegOnly (multiRandCode C a d s)).rename (asMultiEmbed r D k))
    (c₂ := clearASMultiAll r D k) hp
  rw [AddressSpace.Code.size_rename, AddressSpace.Code.size_ofCodeRegOnly] at hpClr
  obtain ⟨hpad, hemb⟩ := embed_replicate_halt_assemble hp.append_left
  have hmr := (multiRandCode_geomExec (x := x.comap (asMultiEmbed r D k)) hw₂ hC d s
    (toMultiRelZero hrel) hfr hpad).rename hinj hemb
  refine GeomExec.of_setup_teardown (c_post := 7 * D + 17) (.refl hfr) hmr ?_ (by omega)
  rintro j _ ⟨u, ⟨hupc, huas, hru⟩, rfl⟩
  have hsz_u (q : Fin k) :
      (u.data.extend (asMultiEmbed r D k) x).regs (asMultiSizeReg r D k q) =
        x.regs (asMultiSizeReg r D k q) :=
    AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨i, hi⟩ => Fin.castAdd_ne_natAdd i q hi
  have hrel_u : ASMultiRel r D k w₁ w₂ portIdx baseOf (src.set d j.val)
      (u.data.extend (asMultiEmbed r D k) x) :=
    asMultiRel_of_regZero hrel hru huas
      (fun i => AddressSpace.Data.extend_regs_apply hinj _ _ i) hsz_u
  obtain ⟨z, hez, hrz, hzas, hzrest⟩ := clearASMultiAll_execPeak (σ := σ) hrel_u
  obtain ⟨_, _, kClr, hkClr, hrest⟩ := DetReach.of_codeExecPeak hez hpClr
  obtain ⟨_, ⟨hz', hpk⟩, hdrClr⟩ := hrest
  rw [hz'] at hdrClr
  have hsz : pc + (multiRandCode C a d s).size + (clearASMultiAll (σ := σ) r D k).size =
      pc + (asMultiRand (σ := σ) (k := k) C a d s).size := by
    simp only [asMultiRand, D, Cslib.Program.Code.size, AddressSpace.Code.size_rename,
      AddressSpace.Code.size_ofCodeRegOnly, Nat.add_assoc]
  have has : z.addressSpaces = x.addressSpaces := hzas.trans huas
  refine ⟨⟨pc + (asMultiRand (σ := σ) (k := k) C a d s).size, z⟩, kClr, hkClr, ?_,
    rfl, hrz, has, hzrest.1, fun q => (hzrest.2 q).trans (hsz_u q)⟩
  rw [hupc, ← hsz]
  exact hdrClr.mono_peak fun t => (hpk t).le.trans (by simpa [huas] using hfr t)

/-! ## `SubprogSim` certificates for `compileMultiRand` -/

/-- `(c, q)` `SubprogSim` certificate for `compileMultiRand` placed at any address `pc₂` of an
enclosing flat program `p₂`, with `c = asMultiRandStepFactor C a (asMaxConstBits code)`,
`q = asMultiRandRetryProb a w₂`, `cExit = 0`, and `ExitRel = ASMultiSimRel ...`. Valid for every
`2 ≤ w₂`, `w₁ ≤ C * w₂`, and `a : ℕ` (including `a = 0`; `ASMultiRel` in `ASMultiSimRel` also
entails `Fits w₂ w₁` and `Fits w₂` on every source port frontier via `tgt_bounded`, `width_eq`,
and `size_eq`). -/
@[expose] noncomputable def compileMultiRandSubprogSim {isExact : Bool} [DecidableEq ι]
    {C a r k w₁ w₂ pc₂ : ℕ} {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ) (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {p₂ : AddressSpace.Program σ .exact (asMultiRegs r (3 * oversampleCap C a) k)}
    (hp₂ : Contains p₂ pc₂ ((compileMultiRand isExact C a portIdx baseOf code).assemble pc₂)) :
    SubprogSim w₁ w₂ code.program p₂
      (pc₂ + (compileMultiRand isExact C a portIdx baseOf code).size) :=
  (multiMacroSound (C := oversampleCap C a) (maxBits := asMaxConstBits code)
    (c := asMultiRandStepFactor C a (asMaxConstBits code))
    hpInj baseOf hdrOf unusedOf hw₂ (cap_mul_le hC) (le_max_left _ _)
    (asMultiRand C a) True (asMultiRandRetryProb a w₂) (asMultiRandRetryProb_lt_one a w₂)
    (fun _ {dst src _ _ _ _} h hfit _ hp => by
      have hb : _ < radix w₂ ^ (3 * C) := lt_of_lt_of_le hfit (width_le_radix_three_mul hw₂ hC)
      refine (asMultiRand_geomExec hw₂ hC dst src h.rel (fun p => (h.rel.frontier_eq p).le) hp).mono
        (le_max_right _ _) (oversampleRejectProb_le_retryProb hb) ?_
      rintro _ _ ⟨hpc, hr, has, hscr, hsz⟩
      exact ⟨hpc, hr, hscr, fun q hq => (hsz q).trans (h.unused_eq q hq),
        fun p addr ha => has ▸ h.hdr_eq p addr ha⟩)).toSubprogSim
    hp₂ (fun _ => asMaxConstBits_op_le_of_mem) (fun _ _ _ => trivial)

/-- Every non-faulting `Instr.rand` reachable from `s` in `p` at CPU width `w` draws from a
power-of-two range `s'.data.regs src + 1 = 2 ^ t`. -/
@[expose] def TwoPowRands [DecidableEq ι] {B : Basis} {r : ℕ}
    (w : ℕ) (p : AddressSpace.Program σ B r) (s : AddressSpace.State ι r) : Prop :=
  ∀ (n : ℕ) (s' : AddressSpace.State ι r),
    AddressSpace.Outcome.next s' ∈ (AddressSpace.evalRand w p n s).support →
    ∀ dst src, p[s'.pc]? = some (.rand dst src) → Fits w (s'.data.regs src) →
      ∃ t, s'.data.regs src + 1 = 2 ^ t

private theorem twoPowRands_of_step [DecidableEq ι] {B : Basis} {r w : ℕ}
    {p : AddressSpace.Program σ B r} {s s' : AddressSpace.State ι r}
    (h : TwoPowRands w p s) (hs : AddressSpace.step w p s = .next s') :
    TwoPowRands w p s' := by
  intro n u hu
  have hdr : DetReach w p (frontierOf s ⊔ frontierOf s') s s' 1 :=
    .step le_sup_left hs (.refl le_sup_right)
  exact h (1 + n) u (by rwa [hdr.evalRand_add])

private theorem twoPowRands_of_rand [DecidableEq ι] {B : Basis} {r w : ℕ}
    {p : AddressSpace.Program σ B r} {s : AddressSpace.State ι r} {dst src : Fin r}
    (h : TwoPowRands w p s) (hpc : p[s.pc]? = some (.rand dst src))
    (hfit : Fits w (s.data.regs src)) (j : Fin (s.data.regs src + 1)) :
    TwoPowRands w p ⟨s.pc + 1, s.data.set dst j.val⟩ := by
  intro n u hu
  refine h (n + 1) u ?_
  simp only [AddressSpace.evalRand, AddressSpace.runRand, ProbComp.eval_bind]
  rw [eval_stepRand_rand (pc := s.pc) (x := s.data) hpc hfit]
  simp only [supp_norm]
  exact ⟨_, ⟨j, rfl⟩, hu⟩

/-- Strict (`q = 0`, `c = asMultiRandStepFactor C a (asMaxConstBits code)`, `cExit = 0`)
`SubprogSim` certificate for `compileMultiRand` on runs satisfying `TwoPowRands`, obtained by
intersecting `compileMultiRandSubprogSim`'s relation with `TwoPowRands` and discharging each
`Instr.rand` step via `CodeMacro.Sound.blockRel_at_rand` and `asMultiRand_geomExec` (whose
rejection probability vanishes on powers of two). -/
@[expose] def compileMultiRandSubprogSimTwoPow {isExact : Bool} [DecidableEq ι]
    {C a r k w₁ w₂ pc₂ : ℕ} {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ) (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {p₂ : AddressSpace.Program σ .exact (asMultiRegs r (3 * oversampleCap C a) k)}
    (hp₂ : Contains p₂ pc₂ ((compileMultiRand isExact C a portIdx baseOf code).assemble pc₂)) :
    SubprogSim w₁ w₂ code.program p₂
      (pc₂ + (compileMultiRand isExact C a portIdx baseOf code).size) where
  Rel s₁ s₂ :=
    (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).Rel s₁ s₂ ∧
      TwoPowRands w₁ code.program s₁
  peakOk pk := ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂)
  peakOk_anti := (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).peakOk_anti
  peakMap pk p := baseOf p + packedWords (pk p) w₁ w₂
  peakMap_mono _ _ h p := Nat.add_le_add_left (packedWords_mono (h p) le_rfl) _
  c := asMultiRandStepFactor C a (asMaxConstBits code)
  c_pos := (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).c_pos
  q := 0
  q_lt_one := zero_lt_one
  frontier_le h :=
    (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).frontier_le h.1
  det_step := fun ⟨hr, ht⟩ hs hok => by
    obtain ⟨s₂', k, hk1, hk2, hrest⟩ :=
      (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).det_step hr hs hok
    exact ⟨s₂', k, hk1, hk2, hrest.1, hrest.2, twoPowRands_of_step ht hs⟩
  rand_step := fun {s₁ _ dst src} ⟨hr, ht⟩ hpc hfit _ => by
    obtain ⟨hd, hc, _, hk⟩ := CodeMacro.Sound.blockRel_at_rand _ hp₂ hr hpc
    obtain ⟨t, hpow⟩ := ht 0 s₁ (by simp [AddressSpace.evalRand, AddressSpace.runRand])
      dst src hpc hfit
    have hb : _ < radix w₂ ^ (3 * C) := lt_of_lt_of_le hfit (width_le_radix_three_mul hw₂ hC)
    have hq0 : oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a)
        (s₁.data.regs src + 1) = 0 := by
      simp [oversampleRejectProb, radix_oversample_mod_eq_zero_of_two_pow hpow
        (hpow.ge.trans ((Nat.succ_le_of_lt hb).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_add_right _ _))))]
    refine (asMultiRand_geomExec hw₂ hC dst src hd.rel
      (fun p => (hd.rel.frontier_eq p).le) hc).mono (le_max_right _ _) hq0.le ?_
    rintro j s₂' ⟨hpe, hrel', has, hscr, hsz⟩
    rw [show s₂' = ⟨_, s₂'.data⟩ from AddressSpace.State.ext hpe rfl]
    exact ⟨hk _ _ ⟨hrel', hscr, fun q hq => (hsz q).trans (hd.unused_eq q hq),
        fun p addr ha => has ▸ hd.hdr_eq p addr ha⟩,
      twoPowRands_of_rand ht hpc hfit j⟩
  cExit := 0
  ExitRel := ASMultiSimRel r (3 * oversampleCap C a) k w₁ w₂ portIdx baseOf hdrOf unusedOf
  exit_step := fun ⟨hr, _⟩ hs hok =>
    (compileMultiRandSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hC hp₂).exit_step hr hs hok

/-! ## Boundary and non-vacuity witnesses -/

section Examples

open Cslib.Probability.PMF (RepInv)

private abbrev exSig : AddressSpaceSig Unit := fun _ => .readWrite .fixed

private abbrev exRandStore (b : ℕ) : AddressSpace.Code exSig (wordBasis true) 2 :=
  .seq (.op (.const 1 b)) (.seq (.rand 1 1) (.op (.store () rfl 0 1)))

private abbrev exSrc (w : ℕ) : AddressSpace.Data Unit 2 :=
  .init fun _ => .ofList w [0]

private abbrev exStoreOf (w v : ℕ) : AddressSpaceStore Unit :=
  fun _ => ⟨w, 1, Function.update (WordRAM.AddressSpace.ofList w [0]).mem 0 v⟩

private abbrev exDecode (w₁ w₂ : ℕ) (st : AddressSpaceStore Unit) : AddressSpaceStore Unit :=
  fun _ => unpackAddressSpace 1 w₁ w₂ 1 (st ())

private abbrev exExitRel (w₁ w₂ hdr : ℕ) (st₁ st₂ : AddressSpaceStore Unit) : Prop :=
  st₁.Bounded ∧ st₂.Bounded ∧ (st₁ ()).width = w₁ ∧
    PackedMem 1 (st₁ ()).frontier w₁ w₂ (st₁ ()).mem (st₂ ()).mem ∧ (st₂ ()).mem 0 = hdr

private noncomputable abbrev exNotHalted {B : Basis} {r : ℕ} (w : ℕ)
    (p : AddressSpace.Program exSig B r) (T : ℕ) (s : AddressSpace.State Unit r) : ℝ≥0∞ :=
  (AddressSpace.evalRand w p T s).toOuterMeasure (AddressSpace.Outcome.haltedIn Set.univ)ᶜ

private theorem exRandStore_exec {w b : ℕ} (hb : Fits w b) :
    ExecProgramDist w (exRandStore b).program ⟨0, exSrc w⟩ (fun _ => 1) (3 + 1)
      ((ProbComp.unifFin b).eval.map fun j => exStoreOf w j.val) := by
  let x₁ := (exSrc w).set 1 b
  have h1 : CodeExecDist (σ := exSig) (B := wordBasis true) w (.op (.const 1 b)) (exSrc w)
      (fun _ => 1) (1 : ℕ) (PMF.pure x₁) :=
    .of_codeExecPeak (.op (AddressSpace.Data.put_eq_some.mpr ⟨hb, rfl⟩)
      ⟨rfl, fun _ => le_rfl⟩)
  have hreg : x₁.regs 1 = b := by simp [x₁, AddressSpace.Data.set]
  have h2 : CodeExecDist (σ := exSig) (B := wordBasis true) w (.rand 1 1) x₁ (fun _ => 1) 1
      ((ProbComp.unifFin b).eval.map fun j => x₁.set 1 j.val) :=
    (CodeExecDist.rand (dst := 1) (src := 1) (fun _ => le_rfl)
      (hreg.symm ▸ hb)).congr_dist (by rw [hreg]) le_rfl
  let out (y : AddressSpace.Data Unit 2) : AddressSpace.Data Unit 2 :=
    y.setAddressSpace () (exStoreOf w (y.regs 1) ())
  have h3 : ∀ y ∈ ((ProbComp.unifFin b).eval.map fun j => x₁.set 1 j.val).support,
      CodeExecDist (σ := exSig) (B := wordBasis true) w (.op (.store () rfl 0 1)) y
        (fun _ => 1) (1 : ℕ) (PMF.pure (out y)) := by
    intro y hy
    supp_cases hy with ⟨j, _, rfl⟩
    have hj : Fits w j.val := by fits
    refine .of_codeExecPeak (.op ?_ ⟨rfl, fun _ => le_rfl⟩)
    simp [AddressSpace.Op.eval, WordRAM.AddressSpace.write?, out, exStoreOf, x₁, exSrc,
      AddressSpace.Data.set, AddressSpace.Data.init, WordRAM.AddressSpace.ofList, hj]
  have h23 := h2.seq_const (B₂ := (1 : ℕ)) h3 (fun _ _ => le_rfl)
  have hcd := (h1.seq_pure h23).mono (by norm_num : ((1 : ℕ) : ℝ≥0∞) + (1 + (1 : ℕ)) ≤ 3)
  refine Eq.mp (congrArg (ExecProgramDist w (exRandStore b).program ⟨0, exSrc w⟩ (fun _ => 1)
    (3 + 1)) ?_) hcd.toExecProgramDist
  simp only [pmf_norm, out, exStoreOf, x₁, AddressSpace.Data.set,
    AddressSpace.Data.setAddressSpace, Function.update_self]
  refine congrArg (PMF.bind _) (funext fun j => congrArg PMF.pure (funext fun () => by simp))

private theorem ex_decode_ok {w₁ w₂ hdr b : ℕ}
    {st₁ : AddressSpaceStore Unit}
    (hst₁ : st₁ ∈ ((ProbComp.unifFin b).eval.map fun j => exStoreOf w₁ j.val).support)
    {st₂ : AddressSpaceStore Unit} (hex : exExitRel w₁ w₂ hdr st₁ st₂) :
    exDecode w₁ w₂ st₂ = st₁ ∧ (st₂ ()).mem 0 = hdr ∧ st₂.Bounded := by
  supp_cases hst₁ with ⟨j, _, rfl⟩
  obtain ⟨hb₁, hb₂, hw, hpack, hhdr⟩ := hex
  exact ⟨funext fun () => unpackAddressSpace_of_packed (hb₁ ()).2 hw hpack, hhdr, hb₂⟩

private theorem ex_packed_one_zero {w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {mem : ℕ → ℕ}
    (hz : ∀ a, 1 ≤ a → a < 1 + packedWords 1 w₁ w₂ → mem a = 0) :
    PackedMem 1 1 w₁ w₂ (WordRAM.AddressSpace.ofList w₁ [0]).mem mem := by
  have hp := packedMem_zero (base := 1) (S := 1) (w₁ := w₁) (w₂ := w₂) hw₂ hz
  exact ⟨fun i hi => by
    rw [Nat.lt_one_iff.mp hi, hp.read_eq 0 Nat.zero_lt_one]
    rfl, hp.mem_lt, hp.trailing⟩

private def exToStepSim {r₂ w₁ w₂ hdr : ℕ}
    {c₁ : AddressSpace.Code exSig (wordBasis true) 2}
    {c₂ : AddressSpace.Code exSig .exact r₂}
    (S : SubprogSim w₁ w₂ c₁.program c₂.program (0 + c₂.size))
    (hex : ∀ {y₁ y₂}, S.ExitRel y₁ y₂ → exExitRel w₁ w₂ hdr y₁.addressSpaces y₂.addressSpaces) :
    StepSim w₁ w₂ c₁.program c₂.program :=
  S.toStepSim 1 (exExitRel w₁ w₂ hdr) fun h _ hfr =>
    ⟨_, .halt (by simp [AddressSpace.Code.program]) ⟨rfl, hfr⟩, hex h⟩

private def exMultiTgt (a : ℕ) :
    AddressSpace.Data Unit (asMultiRegs 2 (3 * oversampleCap 2 a) 1) :=
  ((AddressSpace.Data.init fun _ => .ofList 3 [7, 0, 0]).set
    (asMultiWidthReg 2 (3 * oversampleCap 2 a) 1) 5).set
    (asMultiSizeReg 2 (3 * oversampleCap 2 a) 1 0) 1

private theorem exMultiSimRel (a : ℕ) :
    ASMultiSimRel 2 (3 * oversampleCap 2 a) 1 5 3 (fun _ => 0) (fun _ => 1)
      (fun _ _ => 7) (fun _ => 0) (exSrc 5) (exMultiTgt a) := by
  let D := 3 * oversampleCap 2 a
  have hz {j : Fin (asMultiRegs 2 D 1)} (hj : j.val < multiRegs 2 D) (hw : j.val ≠ 2 * D + 1) :
      (exMultiTgt a).regs j = 0 := by
    have hs : j ≠ asMultiSizeReg 2 D 1 0 := Fin.ne_of_val_ne (by
      simp only [asMultiSizeReg, Fin.val_natAdd, Fin.val_zero]
      omega)
    have hwn : j ≠ asMultiWidthReg 2 D 1 := Fin.ne_of_val_ne hw
    exact (Function.update_of_ne hs _ _).trans (Function.update_of_ne hwn _ _)
  have hlimb (i : Fin 2) (l : Fin (3 * oversampleCap 2 a)) :
      (exMultiTgt a).regs (asMultiLimb 2 (3 * oversampleCap 2 a) 1 i l) = 0 :=
    hz (multiLimb 2 D i l).isLt (Nat.ne_of_lt ((multiLimb_lt 2 D i l).trans (Nat.lt_succ_self _)))
  refine ⟨⟨AddressSpace.Data.bounded_init 5 fun _ =>
      WordRAM.AddressSpace.bounded_ofList_iff.mpr (by decide),
    ((AddressSpace.Data.bounded_init 3 fun _ =>
      WordRAM.AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)).set (by decide),
    fun _ => rfl, fun _ => rfl,
    (Function.update_of_ne (Fin.castAdd_ne_natAdd _ 0) _ _).trans (Function.update_self _ _ _),
    fun i l => hlimb i l ▸ Nat.two_pow_pos _,
    fun i => by
      simp only [hlimb, List.ofFn_const, Nat.ofDigits_replicate_zero]
      rfl,
    fun () => rfl,
    fun () => Function.update_self _ _ _,
    fun () => ex_packed_one_zero (by decide) fun addr hlo hhi => by
      have hhi' : addr < 3 := hhi
      interval_cases addr <;> rfl⟩,
    ⟨hz (multiCondReg 2 D).isLt (show 2 * D + 2 ≠ 2 * D + 1 by omega),
      hz (multiOneReg 2 D).isLt (show 2 * D + 3 ≠ 2 * D + 1 by omega),
      hz (multiBaseReg 2 D).isLt (show 2 * D ≠ 2 * D + 1 by omega),
      fun m => hz (multiScratch 2 D m).isLt (show 2 * D + 4 + m.val ≠ 2 * D + 1 by omega)⟩,
    fun q hq => (hq ⟨(), (Fin.eq_zero q).symm⟩).elim,
    fun () addr ha => by
      rw [Nat.lt_one_iff.mp ha]
      rfl⟩

private theorem ex_unit_inj : Function.Injective (fun _ : Unit => (0 : Fin 1)) :=
  fun _ _ _ => rfl

-- Growing regime (`w₁ = 2 < w₂ = 4`, non-dyadic `b = 2`): `IsSingleRand` and
-- `StepSim.execProgramDist_of_decode` preserving header word `9`.
private example :
    let c := exRandStore 2
    let c₂ := compileSingle true (fun _ => 0) (fun _ => 1) c
    let tgt : AddressSpace.Data Unit (asSingleRegs 2 1) :=
      ((AddressSpace.Data.init fun _ => .ofList 4 [9, 0]).set (asSingleWidthReg 2 1) 2).set
        (asSingleSizeReg 2 1 0) 1
    let μ₁ := (ProbComp.unifFin 2).eval.map fun j => exStoreOf 2 j.val
    let hp₂ : Contains c₂.program 0 (c₂.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
    let sub := compileSingleSubprogSim (w₁ := 2) (w₂ := 4) ex_unit_inj (fun _ => 1)
      (fun _ _ => 9) (fun _ => 0) (by decide) (by decide) hp₂
    sub.IsSingleRand ∧ ∃ μ₂,
      ExecProgramDist 4 c₂.program ⟨0, tgt⟩ (fun _ => 2)
        ((asSingleStepFactor : ℝ≥0∞) * 3 + 1) μ₂ ∧
      RepInv μ₂ μ₁ (exDecode 2 4) (fun st => (st ()).mem 0 = 9 ∧ st.Bounded) := by
  intro c c₂ tgt μ₁ hp₂ sub
  have hdata : ASSingleSimRel 2 1 2 4 (fun _ => 0) (fun _ => 1) (fun _ _ => 9) (fun _ => 0)
      (exSrc 2) tgt :=
    ⟨⟨AddressSpace.Data.bounded_init 2 fun _ =>
        WordRAM.AddressSpace.bounded_ofList_iff.mpr (by decide),
      ((AddressSpace.Data.bounded_init 4 fun _ =>
        WordRAM.AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)).set (by decide),
      fun _ => rfl, fun _ => rfl, by decide, by decide, fun () => by decide, fun () => by decide,
      fun () => ex_packed_one_zero (by decide) fun addr hlo hhi => by
        have hhi' : addr < 2 := hhi
        have : addr = 1 := by omega
        subst this
        rfl⟩,
      ⟨by decide, fun m => by fin_cases m <;> decide⟩,
      fun q hq => (hq ⟨(), (Fin.eq_zero q).symm⟩).elim,
      fun () addr ha => by
        rw [Nat.lt_one_iff.mp ha]
        rfl⟩
  let S := exToStepSim (hdr := 9) sub fun h =>
    ⟨h.rel.src_bounded.2, h.rel.tgt_bounded.2, h.rel.src_width (), h.rel.packed (),
      h.hdr_eq () 0 Nat.zero_lt_one⟩
  obtain ⟨μ₂, hex, hrep⟩ := S.execProgramDist_of_decode
    (compileSingleSubprogSim_rel_entry ex_unit_inj _ _ _ (by decide) (by decide) hdata)
    (exRandStore_exec (by decide : Fits 2 2)) (fun () => by decide)
    (fun _ hs _ he => ex_decode_ok hs he)
  refine ⟨compileSingleSubprogSim_isSingleRand ex_unit_inj _ _ _ (by decide) (by decide) hp₂,
    μ₂, ?_, hrep⟩
  have hSexp : S.expFactor = asSingleStepFactor := by
    simp only [StepSimCore.expFactor, S, exToStepSim, SubprogSim.toStepSim, sub,
      compileSingleSubprogSim, tsub_zero, div_one]
  have hSh : S.cHalt = 1 := rfl
  have hSpk : S.peakMap (fun _ => 1) = fun _ => 2 := funext fun () => by decide
  rw [hSexp, hSh, hSpk, Nat.cast_one] at hex
  exact hex

private theorem ex_multi_common (a : ℕ) {q : ℝ≥0∞} (hq : asMultiRandRetryProb a 3 = q) :
    let c := exRandStore 10
    let c₂ := compileMultiRand true 2 a (fun _ => 0) (fun _ => 1) c
    let F := asMultiRandStepFactor 2 a (asMaxConstBits c)
    let μ₁ := (ProbComp.unifFin 10).eval.map fun j => exStoreOf 5 j.val
    (∃ μ₂, ExecProgramDist 3 c₂.program ⟨0, exMultiTgt a⟩ (fun _ => 3)
        ((F : ℝ≥0∞) / (1 - q) * 3 + 1) μ₂ ∧
      RepInv μ₂ μ₁ (exDecode 5 3) (fun st => (st ()).mem 0 = 7 ∧ st.Bounded)) ∧
    AddressSpace.expectedTime 3 c₂.program ⟨0, exMultiTgt a⟩ ≤ (F : ℝ≥0∞) / (1 - q) * 4 ∧
    exNotHalted 3 c₂.program (F * 3 + 1) ⟨0, exMultiTgt a⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ +
        q * expectedRandsWithin 5 c.program 3 ⟨0, exSrc 5⟩ ∧
    (∀ k, exNotHalted 3 c₂.program (F * (2 * 3 + k) + 1) ⟨0, exMultiTgt a⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ + (2 * q) ^ (k + 1)) ∧
    (∀ k, exNotHalted 3 c₂.program (F * (3 * 3 + k) + 1) ⟨0, exMultiTgt a⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ + (2 / 3 : ℝ≥0∞) ^ (k + 1)) := by
  intro c c₂ F μ₁
  have hp₂ : Contains c₂.program 0 (c₂.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  let sub := compileMultiRandSubprogSim (C := 2) (a := a) (w₁ := 5) (w₂ := 3) ex_unit_inj
    (fun _ => 1) (fun _ _ => 7) (fun _ => 0) (by decide) (by decide) hp₂
  let S := exToStepSim (hdr := 7) sub fun h =>
    ⟨h.rel.src_bounded.2, h.rel.tgt_bounded.2, h.rel.src_width (), h.rel.packed (),
      h.hdr_eq () 0 Nat.zero_lt_one⟩
  have hrel : sub.Rel _ _ := CodeMacro.Sound.blockRel_entry _ (exMultiSimRel a)
  have hsrc := exRandStore_exec (w := 5) (b := 10) (by decide)
  have hok : S.peakOk (fun _ => 1) := fun () => by decide
  have hpk : ∀ t ≤ 3, ∀ s',
      AddressSpace.Outcome.next s' ∈ (AddressSpace.evalRand 5 c.program t ⟨0, exSrc 5⟩).support →
      frontierOf s' ≤ fun _ => 1 := fun t _ s' hs => hsrc.peakLe t _ hs
  have hSq : S.q = q := hq
  have hSc : S.c = F := rfl
  have hSh : S.cHalt = 1 := rfl
  have hSpk : S.peakMap (fun _ => 1) = fun _ => 3 :=
    funext fun () => show 1 + packedWords 1 5 3 = 3 by decide
  have hSexp : S.expFactor = (F : ℝ≥0∞) / (1 - q) := by
    rw [StepSimCore.expFactor, hSc, hSq]
  refine ⟨?_, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨μ₂, hex, hrep⟩ := S.execProgramDist_of_decode hrel hsrc hok
      (fun _ hs _ he => ex_decode_ok hs he)
    exact ⟨μ₂, by simpa only [hSexp, hSh, hSpk, Nat.cast_one] using hex, hrep⟩
  · have het := S.expectedTime_le hrel (fun t s' hs => hsrc.peakLe t _ hs) hok
      (hsrc.expectedTime_le.trans (by norm_num : (3 : ℝ≥0∞) + 1 ≤ 4))
    simpa only [hSexp, hSh, Nat.sub_eq_zero_of_le S.c_pos, Nat.cast_zero, add_zero] using het
  · simpa only [hSc, hSh, hSq] using
      S.tail_firstTry 3 hrel hpk hok (E₁ := Set.univ) (E₂ := Set.univ) (fun _ _ _ _ => trivial)
  · simpa only [hSc, hSh, hSq] using
      S.tail_two_mul 3 k hrel hpk hok (E₁ := Set.univ) (E₂ := Set.univ) (fun _ _ _ _ => trivial)
  · simpa only [hSc, hSh] using
      S.tail_of_q_le_half (min_le_left _ _) 3 k hrel hpk hok (E₁ := Set.univ) (E₂ := Set.univ)
        (fun _ _ _ _ => trivial)

-- Shrinking regime at `a = 0` (`q = 1 / 2`, `w₁ = 5 > w₂ = 3`, `b = 10`): exercises
-- `execProgramDist_of_decode`, `expectedTime_le`, `tail_firstTry`, and `tail_of_q_le_half`.
private example (k : ℕ) :
    let c := exRandStore 10
    let c₂ := compileMultiRand true 2 0 (fun _ => 0) (fun _ => 1) c
    let F := asMultiRandStepFactor 2 0 (asMaxConstBits c)
    let μ₁ := (ProbComp.unifFin 10).eval.map fun j => exStoreOf 5 j.val
    asMultiRandRetryProb 0 3 = 1 / 2 ∧
    (∃ μ₂, ExecProgramDist 3 c₂.program ⟨0, exMultiTgt 0⟩ (fun _ => 3)
        ((F : ℝ≥0∞) / (1 - 1 / 2) * 3 + 1) μ₂ ∧
      RepInv μ₂ μ₁ (exDecode 5 3) (fun st => (st ()).mem 0 = 7 ∧ st.Bounded)) ∧
    AddressSpace.expectedTime 3 c₂.program ⟨0, exMultiTgt 0⟩ ≤ (F : ℝ≥0∞) / (1 - 1 / 2) * 4 ∧
    exNotHalted 3 c₂.program (F * 3 + 1) ⟨0, exMultiTgt 0⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ +
        (1 / 2 : ℝ≥0∞) * expectedRandsWithin 5 c.program 3 ⟨0, exSrc 5⟩ ∧
    exNotHalted 3 c₂.program (F * (3 * 3 + k) + 1) ⟨0, exMultiTgt 0⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ + (2 / 3 : ℝ≥0∞) ^ (k + 1) := by
  have hq : asMultiRandRetryProb 0 3 = 1 / 2 := by
    simp only [asMultiRandRetryProb, Nat.zero_mul, pow_zero, Nat.cast_one, div_one]
    exact min_eq_left (by norm_num)
  obtain ⟨h1, h2, h3, _, h5⟩ := ex_multi_common 0 hq
  exact ⟨hq, h1, h2, h3, h5 k⟩

-- Shrinking regime at `a = 1, w₂ = 3` (`q = 1 / 2 ^ (1 * 3) = 1 / 8`, `w₁ = 5`, `b = 10`):
-- exercises `execProgramDist_of_decode`, `expectedTime_le`, `tail_firstTry`, and `tail_two_mul`.
private example (k : ℕ) :
    let c := exRandStore 10
    let c₂ := compileMultiRand true 2 1 (fun _ => 0) (fun _ => 1) c
    let F := asMultiRandStepFactor 2 1 (asMaxConstBits c)
    let μ₁ := (ProbComp.unifFin 10).eval.map fun j => exStoreOf 5 j.val
    asMultiRandRetryProb 1 3 = 1 / ((2 ^ (1 * 3) : ℕ) : ℝ≥0∞) ∧
    (∃ μ₂, ExecProgramDist 3 c₂.program ⟨0, exMultiTgt 1⟩ (fun _ => 3)
        ((F : ℝ≥0∞) / (1 - 1 / 8) * 3 + 1) μ₂ ∧
      RepInv μ₂ μ₁ (exDecode 5 3) (fun st => (st ()).mem 0 = 7 ∧ st.Bounded)) ∧
    AddressSpace.expectedTime 3 c₂.program ⟨0, exMultiTgt 1⟩ ≤ (F : ℝ≥0∞) / (1 - 1 / 8) * 4 ∧
    exNotHalted 3 c₂.program (F * 3 + 1) ⟨0, exMultiTgt 1⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ +
        (1 / 8 : ℝ≥0∞) * expectedRandsWithin 5 c.program 3 ⟨0, exSrc 5⟩ ∧
    exNotHalted 3 c₂.program (F * (2 * 3 + k) + 1) ⟨0, exMultiTgt 1⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ + (2 * (1 / 8 : ℝ≥0∞)) ^ (k + 1) := by
  have hq : asMultiRandRetryProb 1 3 = 1 / ((2 ^ (1 * 3) : ℕ) : ℝ≥0∞) :=
    min_eq_right (ENNReal.div_le_div_left (by norm_num) 1)
  obtain ⟨h1, h2, h3, h4, _⟩ := ex_multi_common 1 (hq.trans (by norm_num : _ = (1 : ℝ≥0∞) / 8))
  exact ⟨hq, h1, h2, h3, h4 k⟩

-- Power-of-two shrinking regime (`w₁ = 5 > w₂ = 3`, `a = 0`, `b = 15`, `b + 1 = 2 ^ 4`):
-- `rand 1 1` overwrites its own bound register with arbitrary values in `0..15`, yet `q = 0` and
-- `StepSim.tail_firstTry` (with `q = 0`) transfers the halting tail with zero slack.
private example :
    let c := exRandStore 15
    let c₂ := compileMultiRand true 2 0 (fun _ => 0) (fun _ => 1) c
    let F := asMultiRandStepFactor 2 0 (asMaxConstBits c)
    exNotHalted 3 c₂.program (F * 3 + 1) ⟨0, exMultiTgt 0⟩ ≤
      exNotHalted 5 c.program 4 ⟨0, exSrc 5⟩ := by
  intro c c₂ F
  have htwo : TwoPowRands 5 c.program ⟨0, exSrc 5⟩ := by
    have hprog : c.program =
        [.op (.const 1 15), .rand 1 1, .op (.store () rfl 0 1), .halt] := rfl
    have hs0 : AddressSpace.stepRand 5 c.program (.next ⟨0, exSrc 5⟩) =
        pure (.next ⟨1, (exSrc 5).set 1 15⟩) := by
      simp [AddressSpace.stepRand, AddressSpace.step, hprog, AddressSpace.Op.eval,
        AddressSpace.Data.put, show Fits 5 15 by decide]
    intro n s' hs' dst src hpc _
    rcases n with _ | _ | n
    · simp only [AddressSpace.evalRand, AddressSpace.runRand, ProbComp.eval_pure, supp_norm,
        AddressSpace.Outcome.next.injEq] at hs'
      simp [hs', hprog] at hpc
    · simp only [AddressSpace.evalRand, AddressSpace.runRand, hs0, pure_bind, ProbComp.eval_pure,
        supp_norm, AddressSpace.Outcome.next.injEq] at hs'
      subst hs'
      simp only [hprog, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        AddressSpace.Instr.rand.injEq] at hpc
      exact ⟨4, by simp [← hpc.2, AddressSpace.Data.set]⟩
    · simp only [AddressSpace.evalRand, AddressSpace.runRand, hs0, pure_bind,
        ProbComp.eval_bind] at hs'
      rw [eval_stepRand_rand (by simp [hprog] : c.program[1]? = some (.rand 1 1))
        (by decide : Fits 5 (((exSrc 5).set 1 15).regs 1))] at hs'
      simp only [supp_norm] at hs'
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hs'
      rcases n with _ | _ | _
      · simp only [AddressSpace.runRand, ProbComp.eval_pure, supp_norm,
          AddressSpace.Outcome.next.injEq] at hj
        simp [hj, hprog] at hpc
      · simp only [AddressSpace.runRand, AddressSpace.stepRand, AddressSpace.step, hprog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind] at hj
        cases hev : (AddressSpace.Op.store (σ := exSig) (B := wordBasis true)
            () rfl 0 1).eval 5 (((exSrc 5).set 1 15).set 1 j.val) <;>
          simp [hev, supp_norm] at hj
        simp [hj, hprog] at hpc
      · simp only [AddressSpace.runRand, AddressSpace.stepRand, AddressSpace.step, hprog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind] at hj
        cases hev : (AddressSpace.Op.store (σ := exSig) (B := wordBasis true)
            () rfl 0 1).eval 5 (((exSrc 5).set 1 15).set 1 j.val) <;>
          simp [hev] at hj
  have hp₂ : Contains c₂.program 0 (c₂.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  let sub := compileMultiRandSubprogSimTwoPow (C := 2) (a := 0) (w₁ := 5) (w₂ := 3) ex_unit_inj
    (fun _ => 1) (fun _ _ => 7) (fun _ => 0) (by decide) (by decide) hp₂
  let S := exToStepSim (hdr := 7) sub fun h =>
    ⟨h.rel.src_bounded.2, h.rel.tgt_bounded.2, h.rel.src_width (), h.rel.packed (),
      h.hdr_eq () 0 Nat.zero_lt_one⟩
  have hrel : sub.Rel _ _ := ⟨CodeMacro.Sound.blockRel_entry _ (exMultiSimRel 0), htwo⟩
  have hsrc := exRandStore_exec (w := 5) (b := 15) (by decide)
  simpa only [show S.c = F from rfl, show S.cHalt = 1 from rfl, show S.q = 0 from rfl,
    zero_mul, add_zero] using S.tail_firstTry 3 hrel (fun t _ s' hs => hsrc.peakLe t _ hs)
      (fun () => by decide) (E₁ := Set.univ) (E₂ := Set.univ) (fun _ _ _ _ => trivial)

-- Port-free `w₁ = 0, C = 0, a = 0` boundary with `ι = PEmpty` and a non-surjective `portIdx`
-- framing a nonzero unused `asMultiSizeReg` slot (`3`).
private example :
    let σ₀ : AddressSpaceSig PEmpty := PEmpty.elim
    let D := 3 * oversampleCap 0 0
    let c : AddressSpace.Code σ₀ (wordBasis true) 1 := .rand 0 0
    let c₂ := compileMultiRand true 0 0 PEmpty.elim PEmpty.elim c
    let tgt : AddressSpace.Data PEmpty (asMultiRegs 1 D 1) :=
      (AddressSpace.Data.init PEmpty.elim).set (asMultiSizeReg 1 D 1 0) 3
    let hp₂ : Contains c₂.program 0 (c₂.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
    (compileMultiRandSubprogSim (C := 0) (a := 0) (w₁ := 0) (w₂ := 2)
      (fun p => p.elim) PEmpty.elim PEmpty.elim (fun _ => 3) (by decide) (by decide) hp₂).Rel
      ⟨0, .init PEmpty.elim⟩ ⟨0, tgt⟩ := by
  intro _ D _ _ tgt hp₂
  have hz (i : Fin (multiRegs 1 D)) : tgt.regs (asMultiEmbed 1 D 1 i) = 0 :=
    Function.update_of_ne (Fin.castAdd_ne_natAdd i 0) _ _
  refine CodeMacro.Sound.blockRel_entry _
    ⟨⟨AddressSpace.Data.bounded_init 0 (fun p => p.elim),
      (AddressSpace.Data.bounded_init 2 (fun p => p.elim)).set (by decide),
      fun p => p.elim, fun p => p.elim, hz _, fun _ _ => (hz _).symm ▸ Nat.two_pow_pos _,
      fun _ => by
        simp only [asMultiLimb, hz, List.ofFn_const, Nat.ofDigits_replicate_zero,
          AddressSpace.Data.init],
      fun p => p.elim, fun p => p.elim, fun p => p.elim⟩,
      ⟨hz _, hz _, hz _, fun _ => hz _⟩,
      fun q _ => by
        rw [Fin.eq_zero q]
        exact Function.update_self (asMultiSizeReg 1 D 1 0) (3 : ℕ) (fun _ => 0),
      fun p => p.elim⟩

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
