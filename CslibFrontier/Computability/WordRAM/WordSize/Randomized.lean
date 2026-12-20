/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.TwoPow
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Dist
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.FirstTryLoop
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SuppCases

/-!
# Bidirectional randomized Word-RAM word-size lifting

This original module lifts randomized fixed-memory structured Word-RAM programs over either
`Basis.standard` (`isExact = false`) or `Basis.exact` (`isExact = true`) onto `Code .exact`
running at any runtime target word width `2 ≤ w₂` obeying `w₁ ≤ C * w₂`, covering both word
growth (`w₁ ≤ w₂`) and word shrinkage (`w₂ < w₁`) uniformly in `w₂` while preserving tight packed
memory `packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` (zero slack words) and zero sampling bias.
Flat-program lifting `compileCodeRand_program` lives in
`CslibFrontier.Computability.WordRAM.WordSize.Randomized.FlatLift`, and randomized
multi-address-space simulation lives in
`CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Randomized`.

Choosing limb-capacity parameter `oversampleCap C a = 2 * C + a + 1` gives scratch width
`7 * (3 * oversampleCap C a) + 14 = 42 * C + 21 * a + 35`, accommodating
`oversampleCode (3 * C) a` (`39 * C + 18 * a + 23` registers) and both `copyToScratch` and
`copyFromScratch` windows directly inside `compileCodeWithRand` (and address-space
`compileMultiWithRand`).

* **Growing fast path (`w₁ ≤ w₂`):** `compileCodeRand_execRandBounded_two_pow` (whose dyadic
  hypothesis is guarded by `w₂ < w₁ →`) forwards each `rand` directly to a single native `rand`
  instruction for arbitrary (including non-dyadic) draws, with worst-case width-uniform time
  `singleStepFactor * T + randBidirOverhead r C a`, zero retries, exact distribution match, and
  at most `R` target `rand` calls whenever the source computation is `R`-query-bounded.
* **Shrinking path (`w₂ < w₁ ≤ C * w₂`):** wraps `oversampleCode (3 * C) a` as `multiRandCode`
  inside the multi-limb scratch bank, giving zero-bias width-uniform expected-time execution for
  every `a : ℕ`, deterministic-clock first-try probability deficit at most `R / 2 ^ (a * w₂)`
  (strictly below `R / M ^ a` when `1 ≤ R`, `0 < M`, and `M ≤ 2 ^ w₂`), and finite worst-case
  zero-retry execution for arbitrary `a` (including `a = 0`) whenever every executed source draw
  has dyadic cardinality `b + 1 = 2 ^ t`.
* **Fixed-memory `loopUntil` and retry-loop handling:** `compileCodeRand_execCodeDistBounded` and
  `compileCodeRand_execCodeDist` (and flat `compileCodeRand_program` in `Randomized.FlatLift`)
  lift full `ExecCodeDistBounded` derivations (including `Code.loopUntil` and unbounded
  `loop_geometric` retry loops) across both growing (`w₁ ≤ w₂`) and shrinking
  (`w₂ < w₁ ≤ C * w₂`) regimes. `compileCodeRand_firstTry_halted_le` and
  `compileCodeRand_execRandBounded_two_pow` lift full finite-depth `ExecRandBounded` derivations
  including `Code.loopUntil`.

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleCap`, `Cslib.WordRAM.WordSize.randBidirRegs`: capacity
  parameter and fixed-memory bidirectional register count.
* `Cslib.WordRAM.WordSize.multiRandFirstTrySteps`, `Cslib.WordRAM.WordSize.multiRandExpectedSteps`,
  `Cslib.WordRAM.WordSize.randMultiFirstTryFactor`, `Cslib.WordRAM.WordSize.randMultiStepFactor`,
  `Cslib.WordRAM.WordSize.randBidirOverhead`: width-uniform step bounds and dispatch overhead.
* `Cslib.WordRAM.WordSize.decodeMultiData`, `Cslib.WordRAM.WordSize.bidirHaltedFiber`: logical
  state decoder and disjoint fixed-memory halting fibers.
* `Cslib.WordRAM.WordSize.MultiLoopSynced`: synchronization invariant matching source `cond.Holds`
  to the compiled multi-limb condition registers at loop headers.
* `Cslib.WordRAM.WordSize.multiRandCode`: scratch-embedded multi-limb oversampling gadget.
* `Cslib.WordRAM.WordSize.compileCodeRand`: parameterized bidirectional randomized compiler for
  `Code`.
* `Cslib.WordRAM.WordSize.compileCodeRandExpected`, `Cslib.WordRAM.WordSize.compileCodeRandPow2`:
  transparent `abbrev` front doors fixing `a = 1` and `a = 0` on opaque `compileCodeRand`.

## Main results

* `Cslib.WordRAM.WordSize.multiRandCode_execRandBounded_two_pow`,
  `Cslib.WordRAM.WordSize.multiRandCode_execCodeDistBounded`,
  `Cslib.WordRAM.WordSize.multiRandCode_execCodeDist`: dyadic worst-case and fixed-memory
  distributional specifications of `multiRandCode`.
* `Cslib.WordRAM.WordSize.compileCodeRand_execRandBounded_two_pow`: zero-retry worst-case lifting
  (unrestricted draws for `w₁ ≤ w₂`; dyadic draws for `w₂ < w₁`).
* `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDistBounded`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDist`: zero-bias expected-time lifting for
  fixed-memory `Code` (valid for every `a : ℕ`).
* `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_le`,
  `Cslib.WordRAM.WordSize.compileCodeRand_firstTry_halted_lt`: deterministic-clock first-try
  halting-probability bounds.

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF p. 16 / printed p. 15: memory accesses restricted to the active word prefix).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Sections 2.1,
  2.3, and 2.4 (discrete expectation and geometric waiting times).
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Multiword.Exact (divModRegs)
open scoped ENNReal


private theorem multiFirstTry_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) {p : Program .exact n} {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) (d s : Fin r) {x₀ : Data r} (hwf : Fits w₁ (x₀.regs s)) :
    multiCodeFirstTry (isExact := isExact) C a r base S w₁ w₂ maxBits n f p E (.rand d s) x₀
      (ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)) := by
  intro x pc t_tot hxb hr _ hp ht
  set m : ProbComp (Data r × ℕ) :=
    ProbComp.unifFin (x₀.regs s) >>= fun k => pure (x₀.set d k.val, 1)
  set F := randMultiFirstTryFactor C a maxBits
  have hFrand : multiRandFirstTrySteps C a ≤ F := Nat.le_max_right _ _
  have hp' : p.Contains pc (((multiRandCode C a d s).rename f).assemble pc) := by
    rwa [compileCodeMultiWithRand_rand] at hp
  have hft := multiRandCode_rename_firstTry_halted_le (r := r) (C := C) (a := a) (base := base)
    (S := S) (w₁ := w₁) (w₂ := w₂) (t_rem := t_tot - F) hf hw₂ hC d s hxb hr hp' hE
  have hF_le : F ≤ t_tot := by
    have h1 := ht (x₀.set d 0, 1) (OracleComp.mem_supportWith_bind_iff.mpr
      ⟨⟨0, Nat.succ_pos _⟩, ProbComp.mem_support_unifFin _ _, rfl⟩)
    simpa only [mul_one, Nat.sub_zero] using h1
  have hmono := evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
    ((Nat.add_le_add_right hFrand _).trans_eq (Nat.add_sub_cancel' hF_le))
  have hqle : oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (x₀.regs s + 1) ≤
      maxRejectProb C a w₁ w₂ := by
    dsimp only [maxRejectProb]
    exact Finset.le_sup' (f := fun b : Fin (2 ^ w₁) =>
      oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1))
      (Finset.mem_univ ⟨x₀.regs s, hwf⟩)
  have hqeq : expectedQueries m = 1 := by simp [m, expectedQueries, ProbComp.unifFin]
  simp only [m, ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul, compileCodeMultiWithRand_rand, hqeq, mul_one, Nat.sub_zero]
  refine (tsum_le_tsum fun k => mul_le_mul_right (le_iInf₂ fun w ⟨hwb, hwr, hwm⟩ =>
    iInf₂_le w ⟨hwb, hwr, fun j _ => congrFun hwm j⟩) _).trans (hft.trans (add_le_add hmono hqle))

private theorem multi_firstTry_core {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w₁ S c src m) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c src m ∧
      ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body src m := by
  let cap := oversampleCap C a
  set F := randMultiFirstTryFactor C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  have mkLoop (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {x₀ : Data r}
      {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
      (hi : multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀ m) :
      multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E
        (if isU then .loopUntil cond body else .loop cond body) x₀ m ∧
        ∀ u cond' body',
          (if isU then Code.loopUntil cond body else Code.loop cond body) =
            (if u then .loopUntil cond' body' else .loop cond' body') →
          multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E u cond' body' x₀ m :=
    ⟨multiFirstTry_loopPre hf hw₂ hE isU cond body hmin hi, fun u _ _ heq => by
      cases isU <;> cases u <;> cases heq <;> exact hi⟩
  induction h with
  | @skip x₀ =>
    refine ⟨fun x pc t_tot hxb hr _ _ _ => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_zero, Nat.sub_zero,
      compileCodeMultiWithRand_skip, Code.size, Cslib.Program.Code.size, Nat.add_zero]
    exact (iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans le_self_add
  | @op o x₀ y₀ hb ho =>
    refine ⟨fun x pc t_tot hxb hr _ hp ht => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    have htb : F ≤ t_tot := by simpa only [Nat.mul_one, Nat.sub_zero] using ht (y₀, 1) rfl
    have hstep := execWithin_rename_evalRand_le hf hyt.toExecWithin rfl
      (by simpa [compileCodeMultiWithRand_op] using hp) hE (t_rem := t_tot - F)
    have hmono := evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE
      (show multiStepFactor cap maxBits + (t_tot - F) ≤ t_tot by omega)
    simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul, Nat.mul_one, Nat.sub_zero,
      compileCodeMultiWithRand_op]
    exact ((iInf₂_le (yt.extend f x) ⟨Data.Bounded.extend hf hry.tgt_bounded hxb, by
      simpa [Data.comap_extend hf] using hry, hmy⟩).trans (hstep.trans hmono)).trans le_self_add
  | @rand d s x₀ hwf =>
    exact ⟨multiFirstTry_rand hf hw₂ hC hE d s hwf, fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq c₁ c₂ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨multiFirstTry_seq c₁ c₂ (ih₁ (le_trans (le_max_left _ _) hbits)).1
      fun z₁ hz₁ => (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits)).1,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos cond pos neg _ _ hc _ ih | @branch_neg cond pos neg _ _ hc _ ih =>
    refine ⟨?_, fun u _ _ heq => by cases u <;> cases heq⟩
    first
      | exact multiFirstTry_branch hf hw₂ hE true cond pos neg hc
          (ih (le_trans (le_max_left _ _) hbits)).1
      | exact multiFirstTry_branch hf hw₂ hE false cond pos neg hc
          (ih (le_trans (le_max_right _ _) hbits)).1
  | @loop_exit cond body x₀ hc | @loopUntil_exit cond body x₀ hc =>
    have hstep {k : ℕ} (hk : 1 ≤ k) :
        ∀ z ∈ (pure (x₀, k) : ProbComp (Data r × ℕ)).support, 1 ≤ z.2 := fun _ hz => by
      supp_cases hz
      omega
    first
      | exact mkLoop false cond body (hstep (by omega))
          (multiFirstTry_loopExit (C := C) (a := a) (maxBits := maxBits) (f := f) (p := p)
            (w₁ := w₁) (w₂ := w₂) (base := base) (S := S) hE false cond body hc)
      | exact mkLoop true cond body (hstep (by omega))
          (multiFirstTry_loopExit (C := C) (a := a) (maxBits := maxBits) (f := f) (p := p)
            (w₁ := w₁) (w₂ := w₂) (base := base) (S := S) hE true cond body hc)
  | @loop_iter cond body x₀ m₁ m₂ hc _ _ ih₁ ih₂
  | @loopUntil_iter cond body x₀ m₁ m₂ hc _ _ ih₁ ih₂ =>
    have hstep : ∀ z ∈ (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2 + 2)).support, 1 ≤ z.2 := fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega
    first
      | exact mkLoop false cond body hstep (multiFirstTry_loopIter hf hw₂ hE false cond body hc
          (ih₁ hbits).1 fun z₁ hz₁ => (ih₂ z₁ hz₁ hbits).2 false cond body rfl)
      | exact mkLoop true cond body hstep (multiFirstTry_loopIter hf hw₂ hE true cond body hc
          (ih₁ hbits).1 fun z₁ hz₁ => (ih₂ z₁ hz₁ hbits).2 true cond body rfl)

private theorem compileCodeRand_firstTry_grow {isExact : Bool} {C a r base S w₁ w₂ T : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (E : Set (Data r)) :
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out)
        (singleStepFactor * T + randBidirOverhead r C a + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} := by
  classical
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  obtain ⟨m', hm', htr, hd, -⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
  have hr := hm'.toExecRand.runRand_program out
    (T := singleStepFactor * T + randBidirOverhead r C a + 1) fun z' hz' => by
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
      obtain ⟨z, _, hzt, -, hrest⟩ := htr z' q' hq'
      obtain ⟨_, _, _, hzs, _⟩ := hrest
      have := hT z hzt.mem_support
      nlinarith
  rw [← hd, ProbComp.eval_map, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    evalRand, hr, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  simp_rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun z' => ?_
  by_cases hz' : m'.eval z' = 0
  · simp only [Set.indicator, hz', ite_self, le_refl]
  · by_cases hmem : z' ∈ ((fun y => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂
        src.mem (y.comap (Fin.castAdd r))) ∘ Prod.fst) ⁻¹' E
    · have hz's : z' ∈ m'.support := ProbComp.support_eval _ ▸ (PMF.mem_support_iff _ _).mpr hz'
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz's
      obtain ⟨z, _, _, -, hrest⟩ := htr z' q' hq'
      obtain ⟨hzr, hztail, hzm, -⟩ := hrest
      have hmem' : z' ∈ (fun z : Data (randBidirRegs r C a) × ℕ =>
          RandCfg.halted (z.1.regs out) z.1) ⁻¹' Ef :=
        ⟨z.1, decodeMulti_eq hzr hztail ▸ hmem, z'.1.regs out, z'.1, rfl, hzr, hztail, hzm⟩
      simp only [Set.indicator, hmem, hmem', ↓reduceIte, le_refl]
    · simp only [Set.indicator, hmem, ↓reduceIte, zero_le]

private theorem compileCodeRand_firstTry_halt_lhs {isExact : Bool} {C a r base S w₁ w₂ T F pcE : ℕ}
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt t₁ : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a))
    (hm_eq : t₁.mem = tgt.mem) (hsz : pcE = (compileCodeRand isExact C a c).size)
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (E : Set (Data r)) :
    let Ef : Set (RandCfg (randBidirRegs r C a)) :=
      {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      ∑' z, m.eval z * ⨅ (u : Data (randBidirRegs r C a))
        (_ : u.Bounded w₂ ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 (u.comap (Fin.castAdd r)) ∧
          ∀ j < base, u.mem j = t₁.mem j),
        (evalRand w₂ ((compileCodeRand isExact C a c).program out) (F * T + 1 - F * z.2)
          ⟨pcE, u⟩).toOuterMeasure Ef := by
  classical
  set c' := compileCodeRand isExact C a c
  set p := c'.program out
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  have hEf : Ef ⊆ RandCfg.haltedSet _ := fun _ ⟨_, _, v, d, hcfg, _⟩ => ⟨v, d, hcfg⟩
  rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun z => ?_
  by_cases hzs : z ∈ m.support
  · by_cases hze : z.1 ∈ E
    · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' E from hze)]
      refine le_mul_of_one_le_right' (le_iInf₂ fun u ⟨_, hur, hum⟩ => ?_)
      have hh : p[c'.size]? = some (.halt out) := by simp [p, Code.program]
      have hhalt : evalRand w₂ p 1 ⟨c'.size, u⟩ = PMF.pure (.halted (u.regs out) u) := by
        simp [evalRand, runRand_succ, stepRand_halt (s := ⟨c'.size, u⟩) hh]
      have hmem : RandCfg.halted (u.regs out) u ∈ Ef :=
        ⟨z.1, hze, u.regs out, u, rfl, hur, execRandBounded_mem_tail h z hzs,
          fun j hj => (hum j hj).trans (congrFun hm_eq j)⟩
      rw [hsz]
      exact (le_of_eq (show (1 : ℝ≥0∞) = (evalRand w₂ p 1 ⟨c'.size, u⟩).toOuterMeasure Ef by
          simp [hhalt, PMF.toOuterMeasure_pure_apply, hmem])).trans
        (evalRand_toOuterMeasure_mono w₂ p _ hEf (Nat.le_sub_of_add_le (by
          have := Nat.mul_le_mul_left F (hT z hzs)
          omega)))
    · simp [Set.indicator_of_notMem (show z ∉ Prod.fst ⁻¹' E from hze)]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr (ProbComp.support_eval m ▸ hzs)]

private theorem compileCodeRand_firstTry_aux {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      if w₁ ≤ w₂ then 0 else (R : ℝ≥0∞) * maxRejectProb C a w₁ w₂ := by
  classical
  set D := 3 * oversampleCap C a
  set c' := compileCodeRand isExact C a c
  set p := c'.program out
  set Ef : Set (RandCfg (randBidirRegs r C a)) :=
    {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y}
  have hEf : Ef ⊆ RandCfg.haltedSet _ := fun _ ⟨_, _, v, d, hcfg, _⟩ => ⟨v, d, hcfg⟩
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte, add_zero]
    exact compileCodeRand_firstTry_grow hw₂ hle hC hfit out htb hrel h hT E
  · simp only [hle, ↓reduceIte]
    set F := randMultiFirstTryFactor C a (maxConstBits c)
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨-, ht₁b, hrel₁, hwSlot, hrest⟩ := bidir_exactWidth_step (L := 0) htb hrel
    have hw₁eq := hrest.1
    let negBr := (unpackAllRegsCode r D).seq
      (((compileCodeSingleWithRand isExact (singleRandCode r) c).rename
        (bidirSingleMap r (oversampleCap C a))).seq (packAllRegsCode r D))
    have hc_eq : c' = Code.seq (.op (.exactWidth wSlot))
        (.branch (.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
          ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
            (Fin.castAdd r)) negBr) :=
      (compileCodeRand_def ..).trans (compileCodeWithRand_def ..)
    have hp_unfold : p.Contains 0 ((Code.seq (.op (.exactWidth wSlot))
        (.branch (.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
          ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
            (Fin.castAdd r)) negBr)).assemble 0) :=
      hc_eq ▸ (Program.Contains.self p).append_left
    have hpbr := contains_seq_right hp_unfold
    have hpm : p.Contains (2 + (negBr.size + 1))
        (((compileCodeMultiWithRand isExact (oversampleCap C a)
          (multiRandCode C a) c).rename (Fin.castAdd r)).assemble (2 + (negBr.size + 1))) := by
      have h := hpbr.cons_tail.append_right.cons_tail
      rw [Program.Code.length_assemble] at h
      simpa only [Code.assemble, Code.size, Cslib.Program.Code.size,
        show 0 + 1 + 1 + negBr.size + 1 = 2 + (negBr.size + 1) by omega,
        show 0 + 1 + negBr.size + 2 = 2 + (negBr.size + 1) by omega] using h
    have hm_ft := (multi_firstTry_core (Fin.castAdd_injective (multiRegs r D) r) hw₂ hC hfit
      hEf le_rfl h).1 t₁ _ (F * T + 1) ht₁b hrel₁ trivial hpm fun z hz =>
        (Nat.mul_le_mul_left F (hT z hz)).trans (Nat.le_succ _)
    have hsz : 2 + (negBr.size + 1) +
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).size =
          c'.size := by
      rw [hc_eq]
      simp only [Code.size, Cslib.Program.Code.size, Code.size_rename]
      omega
    have hs1 : evalRand w₂ p (F * T + 2 + 1) ⟨0, tgt⟩ = evalRand w₂ p (F * T + 2) ⟨1, t₁⟩ :=
      evalRand_of_step (stepRand_op (s := ⟨0, tgt⟩) hp_unfold.append_left.head
        (by simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁]))
    have hs2 : evalRand w₂ p (F * T + 2) ⟨1, t₁⟩ =
        evalRand w₂ p (F * T + 1) ⟨2 + (negBr.size + 1), t₁⟩ := by
      have hst := stepRand_branch (w := w₂) (s := ⟨1, t₁⟩) hpbr.head
      simp only [show (Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))).Holds t₁ by
        grind [Cond.Holds], ↓reduceIte] at hst
      exact evalRand_of_step (by
        simpa only [Code.size, Cslib.Program.Code.size,
          show 0 + 1 + negBr.size + 2 = 2 + (negBr.size + 1) by omega] using hst)
    have hqR : expectedQueries m ≤ R := by
      simpa [expectedQueries] using OracleComp.expectedCost_le_of_isCostBounded ProbComp.unifOracle
        hR
    rw [hs1, hs2]
    exact (compileCodeRand_firstTry_halt_lhs (base := base) (w₂ := w₂) (F := F)
      (tgt := tgt) (t₁ := t₁) out rfl hsz h hT E).trans (hm_ft.trans (add_le_add le_rfl
      ((mul_le_mul_right hqR (maxRejectProb C a w₁ w₂)).trans_eq (mul_comm _ _))))

/-- Parameterized deterministic-clock first-try probability bound on
`(compileCodeRand isExact C a c).program out` for full `ExecRandBounded` derivations (every
`a : ℕ`, `w₁ ≤ C * w₂`): the probability deficit on any source event `E` is `0` when `w₁ ≤ w₂` and
at most `R / 2 ^ (a * w₂)` when `w₂ < w₁`. -/
theorem compileCodeRand_firstTry_halted_le {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      if w₁ ≤ w₂ then 0 else (R : ℝ≥0∞) / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  refine (compileCodeRand_firstTry_aux hw₂ hC hfit out htb hrel h hT hR E).trans
    (add_le_add le_rfl ?_)
  split_ifs
  · exact le_rfl
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_right (maxRejectProb_lt_two_pow hw₂ hC).le _

/-- Strict first-try bound against any positive modulus `0 < M` with `M ≤ 2 ^ w₂` on the shrinking
path (`w₂ < w₁`) when `1 ≤ R` (valid for every `a : ℕ`). -/
theorem compileCodeRand_firstTry_halted_lt {isExact : Bool} {C a r base S w₁ w₂ T R M : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hgt : w₂ < w₁) (hRpos : 1 ≤ R)
    (hMpos : 0 < M) (hM : M ≤ 2 ^ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R)
    (E : Set (Data r)) :
    let T_ft := randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    (Prod.fst <$> m).eval.toOuterMeasure E <
      (evalRand w₂ ((compileCodeRand isExact C a c).program out) (T_ft + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y} +
      (R : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
  have hle := compileCodeRand_firstTry_aux hw₂ hC hfit out htb hrel h hT hR E
  have hnot : ¬w₁ ≤ w₂ := not_le.mpr hgt
  simp only [hnot, ↓reduceIte] at hle
  obtain ⟨bmax, -, hbmax⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin (2 ^ w₁)))) ⟨⟨0, Nat.two_pow_pos w₁⟩, Finset.mem_univ _⟩
    fun b => oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1)
  have hlt : (R : ℝ≥0∞) * maxRejectProb C a w₁ w₂ < (R : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
    have hsum := sum_oversampleRejectProb_lt (w₂ := w₂) (d := 3 * C) (a := a) (k := R) (M := M)
      hRpos hMpos hM (bs := fun _ : Fin R => bmax.val)
      fun _ => lt_of_lt_of_le bmax.isLt (width_le_radix_three_mul hw₂ hC)
    simpa [maxRejectProb, hbmax] using hsum
  exact lt_of_le_of_lt hle (ENNReal.add_lt_add_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)) hlt)

end Cslib.WordRAM.WordSize

end
