/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhp.Internal
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Probability.PMF.Independence
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.WramOmega

/-!
# Native Execution Proofs for `SuccinctWhp` (`initSetupCode` and `opCode`)

Internal execution proofs bridging the emitted native Word-RAM sub-programs of
`SuccinctWhp.Internal` to the `Memory.Prog` specifications in `SuccinctWhpSeedCheckProg.InitFast`
and `SuccinctWhpTickHealProg`. This module is imported privately by `WordRAM.SuccinctWhp` and is
never re-exported publicly.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.Probability

attribute [local wram_arith] smallSpaceWhp offSmallPres offSmallKeys offSmallVals
  offQuotWhp offHashFp offHashBkt bktHashWords fpHashWords

/-! ## Section 1: Parameter Vector Loading -/

private theorem regs_comp_append {α β : Type} [WordEncoding α] [WordEncoding β]
    {x : Data (132 + scratchWhp)} {a : α} {b : β}
    {src₁ : Fin (WordEncoding.width α) → Fin (132 + scratchWhp)}
    {src₂ : Fin (WordEncoding.width β) → Fin (132 + scratchWhp)}
    (h₁ : x.regs ∘ src₁ = WordEncoding.encode a)
    (h₂ : x.regs ∘ src₂ = WordEncoding.encode b) :
    x.regs ∘ Fin.append src₁ src₂ = WordEncoding.encode (α := α × β) (a, b) := by
  change x.regs ∘ Fin.append src₁ src₂ = Fin.append (WordEncoding.encode a) (WordEncoding.encode b)
  funext i
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · simp only [Function.comp_apply, Fin.append_left]
    exact congrFun h₁ i₀
  · simp only [Function.comp_apply, Fin.append_right]
    exact congrFun h₂ i₁

private theorem regs_comp_singleton {x : Data (132 + scratchWhp)} (reg : Fin (132 + scratchWhp))
    (v : ℕ) (h : x.regs reg = v) :
    x.regs ∘ (![reg] : Fin (WordEncoding.width ℕ) → Fin (132 + scratchWhp)) =
      WordEncoding.encode (α := ℕ) v := by
  funext i
  fin_cases i
  exact h

private theorem fits_encode_mkWhpParams {base c U V w n_max : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    (i : Fin (WordEncoding.width WhpParams)) :
    Fits w (WordEncoding.encode (α := WhpParams) (mkWhpParams c U V w n_max) i) := by
  obtain ⟨hcore, hhash⟩ := fits_mkWhpParams hw hnU hU hV hfit
  have hwp1 := mkWhpParams_fst c U V w n_max
  change Fits w (Fin.append (WordEncoding.encode (mkWhpParams c U V w n_max).1)
    (WordEncoding.encode (mkWhpParams c U V w n_max).2) i)
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · rw [Fin.append_left, hwp1]
    exact hcore i₀
  · rw [Fin.append_right]
    change Fits w (Fin.append (WordEncoding.encode (wpHash1 (mkWhpParams c U V w n_max)))
      (WordEncoding.encode (wpHash2 (mkWhpParams c U V w n_max))) i₁)
    refine i₁.addCases (fun j₀ => ?_) (fun j₁ => ?_)
    · rw [Fin.append_left]
      exact (hhash j₀).1
    · rw [Fin.append_right]
      exact (hhash j₁).2

private theorem exec_loadVecUpTo {w m : ℕ} {reg : Fin m → Fin (132 + scratchWhp)} {vals : Fin m → ℕ}
    (hreg : ∀ i : Fin m, (reg i).val = 32 + i.val)
    (hfits : ∀ i : Fin m, Fits w (vals i))
    {x : Data (132 + scratchWhp)} (hx_bdd : x.Bounded w) (k : ℕ) (hk : k < m) :
    ∃ y : Data (132 + scratchWhp),
      ExecWithin w (loadVecUpTo reg vals k hk) x y (k + 1) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      (∀ j : Fin m, j.val ≤ k → y.regs (reg j) = vals j) ∧
      (∀ r : Fin (132 + scratchWhp), r.val < 32 → y.regs r = x.regs r) := by
  have hne : ∀ (r : Fin (132 + scratchWhp)) (n : ℕ) (hn : n < m),
      r.val ≠ 32 + n → r ≠ reg ⟨n, hn⟩ :=
    fun r n hn h heq => h (by subst heq; exact hreg _)
  induction k with
  | zero =>
    let y := x.set (reg ⟨0, hk⟩) (vals ⟨0, hk⟩)
    have hex : ExecWithin (B := .exact) w (.op (.const (reg ⟨0, hk⟩) (vals ⟨0, hk⟩))) x y 1 :=
      ExecWithin.const (hfits ⟨0, hk⟩)
    refine ⟨y, hex, hex.bounded hx_bdd, rfl, fun j hj => ?_, fun r hr => ?_⟩
    · obtain rfl : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hj)
      simp [y, Data.set_regs]
    · rw [Data.set_regs, Function.update_of_ne (hne r 0 hk (by omega))]
  | succ k ih =>
    obtain ⟨y₀, hex₀, hy₀_bdd, hmem₀, hparam₀, hlow₀⟩ := ih (by omega)
    let y := y₀.set (reg ⟨k + 1, hk⟩) (vals ⟨k + 1, hk⟩)
    have hex₁ : ExecWithin (B := .exact) w
        (.op (.const (reg ⟨k + 1, hk⟩) (vals ⟨k + 1, hk⟩))) y₀ y 1 :=
      ExecWithin.const (hfits ⟨k + 1, hk⟩)
    refine ⟨y, hex₀.seq hex₁, hex₁.bounded hy₀_bdd, hmem₀, fun j hj => ?_, fun r hr => ?_⟩
    · by_cases hjk : j.val = k + 1
      · obtain rfl : j = ⟨k + 1, hk⟩ := Fin.ext hjk
        simp [y, Data.set_regs]
      · rw [Data.set_regs, Function.update_of_ne (hne _ _ hk (by rw [hreg]; omega))]
        exact hparam₀ j (by omega)
    · rw [Data.set_regs, Function.update_of_ne (hne r _ hk (by omega))]
      exact hlow₀ r hr

/-! ## Section 2: Double-Tabulation Seed Resampling and `initSetupCode` Execution -/

private theorem exec_setResampleBaseCode {w base off : ℕ}
    (hfit : Fits w (base + off))
    {x : Data (132 + scratchWhp)} (hbase : x.regs baseReg = base) :
    Exec w (setResampleBaseCode off) x (x.set (sReg 0) (base + off)) 2 := by
  have hx_set : (x.set (sReg 0) off).set (sReg 0) (base + off) = x.set (sReg 0) (base + off) := by
    cases x
    simp [Data.set]
  refine WP.Exact.exec ?_
  wram_exec * [setResampleBaseCode, update_sReg]
  rw [hx_set]

/-- One seed-resampling stage of `initLargeCode`: point `sReg 0` at `base + off`, then resample
the double-tabulation seed stored there. -/
private noncomputable def resampleStage (w w₀ base off c_tab d b_char M : ℕ)
    (y : Data (132 + scratchWhp)) : ProbComp (Data (132 + scratchWhp) × ℕ) :=
  (fun z : Data 12 × ℕ => (z.1.extend resampleReg (y.set (sReg 0) (base + off)), 2 + z.2)) <$>
    BitPackedDoubleTabulation.resampleComp (base + off) w w₀ c_tab d b_char M
      ((y.set (sReg 0) (base + off)).comap resampleReg)

private theorem resampleStage_regs0 (y : Data (132 + scratchWhp)) (a : ℕ) :
    ((y.set (sReg 0) a).comap resampleReg).regs 0 = a := by
  change (y.set (sReg 0) a).regs (sReg 0) = a
  simp [Data.set_regs]

private theorem resampleStage_execRand {w w₀ base off c_tab d b_char M : ℕ} (hw : 0 < w)
    (hw₀ : w₀ ≤ w)
    (hfit : Fits w ((base + off) + BitPackedDoubleTabulation.space w c_tab d b_char M))
    {y : Data (132 + scratchWhp)} (hbase : y.regs baseReg = base) :
    ExecRand w (.seq (setResampleBaseCode off)
        ((BitPackedDoubleTabulation.resampleCode w w₀ c_tab d b_char M).rename resampleReg)) y
      (resampleStage w w₀ base off c_tab d b_char M y) := by
  have hr := (BitPackedDoubleTabulation.resampleCode_execRand hw hw₀
    (resampleStage_regs0 y (base + off)) hfit).rename resampleReg_injective
  simpa only [resampleStage, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    using (exec_setResampleBaseCode (by fits) hbase).seqRand hr

private theorem isQueryBounded_resampleStage {w w₀ base off c_tab d b_char M : ℕ}
    (y : Data (132 + scratchWhp)) :
    (resampleStage w w₀ base off c_tab d b_char M y).IsQueryBounded
      (1 + (BitPackedDoubleTabulation.topWords w c_tab d b_char +
        BitPackedDoubleTabulation.botWords w d b_char M)) := by
  rw [resampleStage, ← bind_pure_comp]
  simpa only [Nat.add_zero] using
    (BitPackedDoubleTabulation.isQueryBounded_resampleComp _ _ _ _ _ _ _ _).bind
      fun _ => .pure _ 0

/-- Pathwise postcondition of `resampleStage`: it keeps `Bounded w`, `baseReg` and `sReg 17`,
writes a seed representation into `[base + off, base + off + space)`, leaves other memory alone,
and takes `2 + resampleSteps` instructions. -/
private theorem mem_support_resampleStage {w w₀ base off c_tab d b_char M : ℕ} (hw : 0 < w)
    (hw₀ : w₀ ≤ w)
    (hfit : Fits w ((base + off) + BitPackedDoubleTabulation.space w c_tab d b_char M))
    {y : Data (132 + scratchWhp)} (hy : y.Bounded w) {z : Data (132 + scratchWhp) × ℕ}
    (hz : z ∈ (resampleStage w w₀ base off c_tab d b_char M y).support) :
    z.1.Bounded w ∧ z.1.regs baseReg = y.regs baseReg ∧
      z.1.regs (sReg 17) = y.regs (sReg 17) ∧
      BitPackedDoubleTabulation.SeedRep (base + off) w w₀ c_tab d b_char M
        (BitPackedDoubleTabulation.extractSeed (base + off) w w₀ c_tab d b_char M z.1.mem)
        z.1.mem ∧
      (∀ a, (a < base + off ∨ base + off + BitPackedDoubleTabulation.space w c_tab d b_char M ≤ a) →
        z.1.mem a = y.mem a) ∧
      z.2 = 2 + BitPackedDoubleTabulation.resampleSteps w c_tab d b_char M := by
  have hya := hy.set (i := sReg 0) (v := base + off) (by fits)
  rw [resampleStage, ← bind_pure_comp] at hz
  supp_cases hz with ⟨u, hu, rfl⟩
  obtain ⟨_, hsr, _, hmem, hu_bdd, hst⟩ := BitPackedDoubleTabulation.mem_support_resampleComp hw
    hw₀ (resampleStage_regs0 y (base + off)) hfit (hya.comap resampleReg) hu
  have hregs (i : Fin 132) (hi : 12 ≤ i.val) (h0 : i ≠ 0) :
      (u.1.extend resampleReg (y.set (sReg 0) (base + off))).regs (sReg i) = y.regs (sReg i) := by
    rw [Data.extend_regs_of_notMem _ _ (notMem_range_resampleReg hi), set_regs_sReg_ne _ h0]
  exact ⟨hu_bdd.extend resampleReg_injective hya, hregs 16 (by decide) (by decide),
    hregs 17 (by decide) (by decide), hsr, hmem, by rw [hst]⟩

private theorem exec_initFastTail {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    (henv : WhpLargeEnv c U V w n_max w base)
    {y₂ : Data (132 + scratchWhp)}
    (hy₂_bdd : y₂.Bounded w)
    (hy₂_base : y₂.regs baseReg = base)
    (hy₂_fr : y₂.regs (sReg 17) = base + whpSpace c U V w n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ y₂.mem)
    (hz_hdr : ∀ a, base ≤ a → a < base + 32 → y₂.mem a = 0)
    (hz_body : ∀ a, base + offQuotWhp c w n_max ≤ a →
      a < base + largeSpaceWhp c U V w n_max → y₂.mem a = 0) :
    ∃ z_det : Data (132 + scratchWhp) × ℕ,
      z_det.2 ≤ 68 + realizes_initFastGen.factor * (initFastCostWhp n_max + 1) ∧
      Exec w (.seq (loadCoreParamsCode c U V w n_max) initFastCode) y₂ z_det.1 z_det.2 ∧
      z_det.1.Bounded w ∧
      z_det.1.regs baseReg = base ∧
      z_det.1.regs (sReg 17) = base + whpSpace c U V w n_max ∧
      SeedWhpMemRep base c U w n_max θ z_det.1.mem ∧
      FastMemRep base c U V w n_max (emptyFastState n_max) z_det.1.mem ∧
      (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → z_det.1.mem a = y₂.mem a) := by
  have ⟨_, hw, _, hth, hnU, hU, hV, hfit⟩ := henv
  have hsp_eq : whpSpace c U V w n_max = largeSpaceWhp c U V w n_max :=
    ite_eq_right (Nat.not_lt.mpr hth)
  obtain ⟨hcore_fit, _⟩ := fits_mkWhpParams hw hnU hU hV hfit
  obtain ⟨y₃, ⟨n₁, hn₁, he₁⟩, hy₃_bdd, hy₃_mem, hparam₃, hlow₃⟩ :=
    exec_loadVecUpTo val_coreParamReg hcore_fit hy₂_bdd 67 (by decide)
  have hy₃_base : y₃.regs baseReg = base := (hlow₃ baseReg (by decide)).trans hy₂_base
  have hy₃_fr : y₃.regs (sReg 17) = base + whpSpace c U V w n_max :=
    (hlow₃ (sReg 17) (by decide)).trans hy₂_fr
  let cp := mkWhpCoreParams c U V w n_max
  have hin : y₃.regs ∘ srcInit = WordEncoding.encode (α := WhpCoreParams × ℕ) (cp, base) :=
    regs_comp_append (funext fun i => hparam₃ i (by omega))
      (regs_comp_singleton baseReg base hy₃_base)
  obtain ⟨hseed', hfast', hfr_st, hmc, hvp, hout⟩ :=
    initFastGenProg_spec (s := memoryState (sReg 17) y₃) henv
      (hy₃_mem.symm ▸ hseed)
      (fun a ha1 ha2 => (congrFun hy₃_mem a).trans (hz_hdr a ha1 ha2))
      (fun a ha1 ha2 => (congrFun hy₃_mem a).trans (hz_body a ha1 ha2))
  have hvh_mem := hvp.validHistory (wellFormed_memoryState hy₃_bdd)
    (by change _ ≤ y₃.regs (sReg 17); omega)
  have hsafe : WhpLargeEnvGen w cp base := ⟨c, U, V, w, n_max, henv, rfl⟩
  have hcode := (realizes_initFastGen.code_spec (sReg 17) srcInit tmpInit
    tmpInit_injective srcInit_ne_tmpInit tmpInit_ne_frontier srcInit_ne_frontier).2
  obtain ⟨y₄, ⟨n₂, hn₂, he₂⟩, hm₄, _, hframe₄⟩ :=
    hcode w (cp, base) y₃ hy₃_bdd hin hsafe hvh_mem
  rw [clientState_width w] at hm₄
  have hmem₄ : y₄.mem = ((Memory.spec 0).clientState (memoryState (sReg 17) y₃)
      (initFastGenProg (cp, base))).mem := congrArg Memory.State.mem hm₄
  have hfr₄ : y₄.regs (sReg 17) = base + whpSpace c U V w n_max :=
    (congrArg Memory.State.frontier hm₄).trans (hfr_st.trans hy₃_fr)
  have hbase₄ : y₄.regs baseReg = base :=
    (hframe₄ baseReg (sReg_ne (by decide))
      fun j hj => by
        have hv : (tmpInit j).val = 16 := congrArg Fin.val hj
        rw [val_tmpInit] at hv
        omega).trans hy₃_base
  have hy₄_bdd : y₄.Bounded w := he₂.bounded hy₃_bdd
  have hn₂' : n₂ ≤ realizes_initFastGen.factor * (initFastCostWhp n_max + 1) := by
    simpa only [cp, hmc, Nat.add_zero] using hn₂
  refine ⟨(y₄, n₁ + n₂), by omega, he₁.seq he₂, hy₄_bdd, hbase₄, hfr₄,
    hmem₄ ▸ hseed', hmem₄ ▸ hfast',
    fun a ha => (congrFun hmem₄ a).trans ((hout a ha).trans (congrFun hy₃_mem a))⟩

/-- Execution and seed-distribution specification for `initSetupCode` of `SuccinctWhp`. -/
theorem setup_exec_whp {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    {x₁ : Data (132 + scratchWhp)}
    (hx₁ : x₁.Bounded w)
    (hbase : x₁.regs baseReg = base)
    (hfr : x₁.regs (sReg 17) = base + whpSpace c U V w n_max)
    (hz : ∀ a ∈ (Block.mk base (whpSpace c U V w n_max)).footprint, x₁.mem a = 0) :
    ∃ (m₀ : ProbComp (Data (132 + scratchWhp) × ℕ))
      (ν₀ : PMF (SeedWhp c U n_max × Data (132 + scratchWhp))),
      ExecRand w
        (if n_max < whpThreshold c then .op (.const zeroReg 0) else initLargeCode c U V w n_max)
        x₁ m₀ ∧
      OracleComp.IsQueryBounded m₀
        (if n_max < whpThreshold c then 0
         else
           (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
                 BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (bWhp n_max))) +
           (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
                 BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max)
                   (fpBitsWhp n_max)))) ∧
      (∀ z ∈ m₀.support, z.2 ≤
        (if n_max < whpThreshold c then 1
         else
           2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                 (bCharWhp n_max) (bWhp n_max) +
           2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                 (bCharWhp n_max) (fpBitsWhp n_max) +
           68 + realizes_initFastGen.factor * (initFastCostWhp n_max + 1))) ∧
      ν₀.map Prod.snd = (Prod.fst <$> m₀).eval ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (seedLawWhp c U n_max) θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (sReg 17) = base + whpSpace c U V w n_max ∧
        (p.2.Bounded w ∧
          p.2.regs baseReg = base ∧
          p.2.regs (sReg 17) = base + whpSpace c U V w n_max ∧
          WhpMemRep base c U V w n_max p.1 (whpRunPure c U n_max p.1 []) p.2.mem ∧
          ValidWhpState c U V n_max p.1 (whpRunPure c U n_max p.1 []) (Dictionary.empty U) ∧
          Dictionary.empty U = ((Dynamic.spec U V n_max).run (Dictionary.empty U) []).1 ∧
          (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) []) ∧
        Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x₁.mem p.2.mem := by
  classical
  by_cases hsm : n_max < whpThreshold c
  · have hsp : whpSpace c U V w n_max = smallSpaceWhp U V w n_max := ite_eq_left hsm
    let x₁' := x₁.set zeroReg 0
    let m₀ : ProbComp (Data (132 + scratchWhp) × ℕ) := pure (x₁', 1)
    let ν₀ : PMF (SeedWhp c U n_max × Data (132 + scratchWhp)) :=
      (seedLawWhp c U n_max).map fun θ => (θ, x₁')
    have hex : ExecRand w (if n_max < whpThreshold c then .op (.const zeroReg 0)
        else initLargeCode c U V w n_max) x₁ m₀ := by
      simp only [hsm, ↓reduceIte]
      exact (Exec.const (Nat.two_pow_pos w)).execRand
    have hsnd : ν₀.map Prod.snd = (Prod.fst <$> m₀).eval := by
      rw [PMF.map_comp, map_pure, ProbComp.eval_pure]
      exact PMF.map_const _ x₁'
    have hfst : ∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (seedLawWhp c U n_max) θ := fun θ => by
      rw [PMF.map_comp, one_mul]
      exact (congrArg (· θ) (PMF.map_id _)).le
    refine ⟨m₀, ν₀, hex, ?_, ?_, hsnd, hfst, fun p hp => ?_⟩
    · simp only [hsm, ↓reduceIte]
      exact .pure _ 0
    · exact fun _ hz_mem => by simp [OracleComp.eq_of_mem_supportWith_pure hz_mem, hsm]
    obtain ⟨θ, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    have hz_in (a : ℕ) (ha1 : base ≤ a) (ha2 : a < base + smallSpaceWhp U V w n_max) :
        x₁'.mem a = 0 :=
      hz a (by simp [Block.mem_footprint, Block.Owns, hsp, ha1, ha2])
    have hsm_rep : SmallMemRep base U V w n_max emptySmallState x₁'.mem :=
      ⟨hz_in base le_rfl (by wram_omega), fun i hi =>
        ⟨readPacked_eq_zero_of_zero_range hw hi fun a _ _ => hz_in a (by omega) (by wram_omega),
         readPacked_eq_zero_of_zero_range hw hi fun a _ _ => hz_in a (by omega) (by wram_omega),
         readPacked_eq_zero_of_zero_range hw hi fun a _ _ => hz_in a (by omega) (by wram_omega)⟩⟩
    have hinit_eq : whpRunPure c U n_max θ [] = .small emptySmallState := ite_eq_left hsm
    have hx₁'_bdd : x₁'.Bounded w := hx₁.set (Nat.two_pow_pos w)
    have hx₁'_fr : x₁'.regs (sReg 17) = base + whpSpace c U V w n_max :=
      (set_regs_sReg_ne _ (by decide) _).trans hfr
    exact ⟨hx₁'_fr, ⟨hx₁'_bdd, (set_regs_sReg_ne _ (by decide) _).trans hbase, hx₁'_fr,
      hinit_eq.symm ▸ ⟨hsm, hsm_rep⟩, whpRunPure_spec hnU θ trivial, rfl, trivial⟩,
      Modifies.refl _ _⟩
  · have hth : whpThreshold c ≤ n_max := Nat.le_of_not_lt hsm
    have hsp : whpSpace c U V w n_max = largeSpaceWhp c U V w n_max := ite_eq_right hsm
    have henv : WhpLargeEnv c U V w n_max w base := ⟨hc, hw, rfl, hth, hnU, hU, hV, hfit⟩
    have hw0_le : w0Whp U ≤ w := w0Whp_le_w hw hU.le
    have hlog_w := log_n_max_lt_w hth hnU hU
    have hlog_ge := log_ge_mul_ell hth
    have hell := Dynamic.one_le_logLogFactor n_max
    have hbc_le : bCharWhp n_max ≤ w := ((Nat.div_le_self _ 4).trans_lt hlog_w).le
    have hb_le : bWhp n_max ≤ w := ((Nat.sub_le _ _).trans_lt hlog_w).le
    have hfp_le : fpBitsWhp n_max ≤ w := by wram_omega
    have hfit_bkt_end : Fits w ((base + offHashBkt) +
        BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max)
          (bWhp n_max)) := by
      wram_omega
    have hfit_fp_end : Fits w ((base + offHashFp c w n_max) +
        BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max)
          (fpBitsWhp n_max)) := by
      wram_omega
    let m₁ := resampleStage w (w0Whp U) base offHashBkt (cTabWhp c) (dTabWhp c) (bCharWhp n_max)
      (bWhp n_max) x₁
    let m₂_of := resampleStage w (w0Whp U) base (offHashFp c w n_max) (cTabWhp c) (dTabWhp c)
      (bCharWhp n_max) (fpBitsWhp n_max)
    let m₁₂ : ProbComp (Data (132 + scratchWhp) × ℕ) := do
      let z₁ ← m₁
      let z₂ ← m₂_of z₁.1
      pure (z₂.1, z₁.2 + z₂.2)
    let ext₁ (mem : ℕ → ℕ) : BktSeed c U n_max :=
      BitPackedDoubleTabulation.extractSeed (base + offHashBkt) w (w0Whp U)
        (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max) mem
    let ext₂ (mem : ℕ → ℕ) : FpSeed c U n_max :=
      BitPackedDoubleTabulation.extractSeed (base + offHashFp c w n_max) w (w0Whp U)
        (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max) mem
    let extPair (y : Data (132 + scratchWhp)) : SeedWhp c U n_max := ⟨ext₁ y.mem, ext₂ y.mem⟩
    have hex₁₂ : ExecRand w
        (.seq
          (.seq (setResampleBaseCode offHashBkt) (resampleBktCode c U w n_max))
          (.seq (setResampleBaseCode (offHashFp c w n_max)) (resampleFpCode c U w n_max)))
        x₁ m₁₂ :=
      (resampleStage_execRand hw hw0_le hfit_bkt_end hbase).seq (m₂ := m₂_of) fun _ hz₁ =>
        resampleStage_execRand hw hw0_le hfit_fp_end
          ((mem_support_resampleStage hw hw0_le hfit_bkt_end hx₁ hz₁).2.1.trans hbase)
    have hz_in (a : ℕ) (ha1 : base ≤ a) (ha2 : a < base + largeSpaceWhp c U V w n_max) :
        x₁.mem a = 0 :=
      hz a (by simp [Block.mem_footprint, Block.Owns, hsp, ha1, ha2])
    let hasInv (y₂ : Data (132 + scratchWhp)) : Prop :=
      y₂.Bounded w ∧
      y₂.regs baseReg = base ∧
      y₂.regs (sReg 17) = base + whpSpace c U V w n_max ∧
      SeedWhpMemRep base c U w n_max (extPair y₂) y₂.mem ∧
      (∀ a, base ≤ a → a < base + 32 → y₂.mem a = 0) ∧
      (∀ a, base + offQuotWhp c w n_max ≤ a →
        a < base + largeSpaceWhp c U V w n_max → y₂.mem a = 0)
    have hy₂_pair : ∀ z₁ ∈ m₁.support, ∀ z₂ ∈ (m₂_of z₁.1).support,
        extPair z₂.1 = ⟨ext₁ z₁.1.mem, ext₂ z₂.1.mem⟩ ∧ hasInv z₂.1 ∧
        (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → z₂.1.mem a = x₁.mem a) ∧
        z₁.2 + z₂.2 =
          2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                (bCharWhp n_max) (bWhp n_max) +
          2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                (bCharWhp n_max) (fpBitsWhp n_max) := by
      intro z₁ hz₁ z₂ hz₂
      obtain ⟨hb₁, hbase₁, hfr₁, hsr₁, hmem₁, hst₁⟩ :=
        mem_support_resampleStage hw hw0_le hfit_bkt_end hx₁ hz₁
      obtain ⟨hb₂, hbase₂, hfr₂, hsr₂, hmem₂, hst₂⟩ :=
        mem_support_resampleStage hw hw0_le hfit_fp_end hb₁ hz₂
      have hsr₁₂ := BitPackedDoubleTabulation.seedRep_congr_mem hw hsr₁
        (fun a _ ha2 => hmem₂ a (Or.inl (by wram_omega)))
      have hext₁ := BitPackedDoubleTabulation.extractSeed_eq_of_seedRep hsr₁₂
      rw [← hext₁] at hsr₁₂
      refine ⟨SeedWhp.ext hext₁ rfl, ⟨hb₂, hbase₂.trans (hbase₁.trans hbase),
        hfr₂.trans (hfr₁.trans hfr), ⟨hsr₁₂, hsr₂⟩, fun a ha1 ha2 => ?_, fun a ha1 ha2 => ?_⟩,
        fun a ha => ?_, by omega⟩
      · rw [hmem₂ a (Or.inl (by wram_omega)), hmem₁ a (Or.inl (by wram_omega))]
        exact hz_in a ha1 (by wram_omega)
      · rw [hmem₂ a (Or.inr (by wram_omega)), hmem₁ a (Or.inr (by wram_omega))]
        exact hz_in a (by omega) ha2
      · rw [hmem₂ a (by wram_omega), hmem₁ a (by wram_omega)]
    have hm₁₂_supp : ∀ z₁₂ ∈ m₁₂.support,
        hasInv z₁₂.1 ∧
        (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → z₁₂.1.mem a = x₁.mem a) ∧
        z₁₂.2 =
          2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                (bCharWhp n_max) (bWhp n_max) +
          2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
                (bCharWhp n_max) (fpBitsWhp n_max) := by
      intro z₁₂ hz₁₂
      dsimp only [m₁₂] at hz₁₂
      supp_cases hz₁₂ with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      exact (hy₂_pair z₁ hz₁ z₂ hz₂).2
    let tailEx (y₂ : Data (132 + scratchWhp)) (hi : hasInv y₂) :=
      exec_initFastTail henv hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
    let detOut (y₂ : Data (132 + scratchWhp)) : Data (132 + scratchWhp) × ℕ :=
      if hi : hasInv y₂ then Classical.choose (tailEx y₂ hi) else (y₂, 0)
    let m₀ : ProbComp (Data (132 + scratchWhp) × ℕ) :=
      (fun z => ((detOut z.1).1, z.2 + (detOut z.1).2)) <$> m₁₂
    let ν₀ : PMF (SeedWhp c U n_max × Data (132 + scratchWhp)) :=
      m₁₂.eval.map fun z₁₂ => (extPair z₁₂.1, (detOut z₁₂.1).1)
    have hex_all : ExecRand w (if n_max < whpThreshold c then .op (.const zeroReg 0)
        else initLargeCode c U V w n_max) x₁ m₀ := by
      simp only [hsm, ↓reduceIte]
      refine hex₁₂.seq_det (f := fun y => (detOut y).1) (n₂ := fun y => (detOut y).2)
        fun y n hz => ?_
      have hi := (hm₁₂_supp (y, n) hz).1
      simpa only [detOut, dite_eq_left hi] using (Classical.choose_spec (tailEx y hi)).2.1
    have hsnd : ν₀.map Prod.snd = (Prod.fst <$> m₀).eval := by
      simp only [ν₀, m₀, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    have hfst : ∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (seedLawWhp c U n_max) θ := by
      have hmap_fst : ν₀.map Prod.fst = seedLawWhp c U n_max := by
        have hunif {off M : ℕ} (hM : M ≤ w) (y : Data (132 + scratchWhp)) :
            (resampleStage w (w0Whp U) base off (cTabWhp c) (dTabWhp c)
              (bCharWhp n_max) M y).eval.map (fun z => BitPackedDoubleTabulation.extractSeed
                (base + off) w (w0Whp U) (cTabWhp c) (dTabWhp c) (bCharWhp n_max) M z.1.mem) =
            PMF.uniformOfFintype _ := by
          rw [resampleStage, ProbComp.eval_map, PMF.map_comp]
          exact BitPackedDoubleTabulation.map_extractSeed_eval_resampleComp hw hbc_le hM _
        rw [PMF.map_comp,
          show (Prod.fst ∘ fun z₁₂ : Data (132 + scratchWhp) × ℕ =>
                (extPair z₁₂.1, (detOut z₁₂.1).1)) =
              SeedWhp.equivProd.symm ∘ fun z₁₂ => (ext₁ z₁₂.1.mem, ext₂ z₁₂.1.mem) from rfl,
          ← PMF.map_comp, ProbComp.eval_bind,
          Cslib.Probability.PMF.map_bind_pair_eq_of_fixed_second _ _ _
            (fun z₁ : Data (132 + scratchWhp) × ℕ => ext₁ z₁.1.mem)
            (PMF.uniformOfFintype (FpSeed c U n_max)) ?_,
          hunif hb_le x₁, PMF.uniformOfFintype_prod,
          PMF.uniformOfFintype_map_equiv SeedWhp.equivProd.symm]
        intro z₁ hz₁
        rw [ProbComp.support_eval] at hz₁
        rw [bind_pure_comp, ProbComp.eval_map, PMF.map_comp, ← hunif hfp_le z₁.1, PMF.map_comp]
        exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun z₂ hz₂ =>
          congrArg SeedWhp.equivProd (hy₂_pair z₁ hz₁ z₂ (ProbComp.support_eval _ ▸ hz₂)).1
      exact fun θ => by rw [hmap_fst, one_mul]
    refine ⟨m₀, ν₀, hex_all, ?_, ?_, hsnd, hfst, fun p hp => ?_⟩
    · rw [ite_eq_right hsm]
      have hqb₁₂ : m₁₂.IsQueryBounded _ :=
        (isQueryBounded_resampleStage _).bind fun _ =>
          (isQueryBounded_resampleStage _).bind fun _ => .pure _ 0
      simpa only [m₀, OracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff, Nat.add_zero]
        using hqb₁₂
    · intro z hz_mem
      obtain ⟨z₁₂, hz₁₂, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz_mem
      obtain ⟨hi, _, hst₁₂⟩ := hm₁₂_supp z₁₂ hz₁₂
      have hle_t : (detOut z₁₂.1).2 ≤
          68 + realizes_initFastGen.factor * (initFastCostWhp n_max + 1) := by
        simpa only [detOut, hi, ↓reduceDIte] using (Classical.choose_spec (tailEx z₁₂.1 hi)).1
      simp only [hsm, ↓reduceIte]
      omega
    obtain ⟨z₁₂, hz₁₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    rw [ProbComp.support_eval] at hz₁₂
    obtain ⟨hi, hzo, _⟩ := hm₁₂_supp z₁₂ hz₁₂
    have hd_eq : detOut z₁₂.1 = Classical.choose (tailEx z₁₂.1 hi) := dite_eq_left hi
    obtain ⟨_, _, hy₄_bdd, hy₄_base, hy₄_fr, hy₄_seed, hy₄_fast, hy₄_out⟩ :=
      Classical.choose_spec (tailEx z₁₂.1 hi)
    rw [← hd_eq] at hy₄_bdd hy₄_base hy₄_fr hy₄_seed hy₄_fast hy₄_out
    have hinit_eq : whpRunPure c U n_max (extPair z₁₂.1) [] = .fast (emptyFastState n_max) :=
      ite_eq_right hsm
    have hmod : Modifies (Block.mk base (whpSpace c U V w n_max)).footprint
        x₁.mem (detOut z₁₂.1).1.mem := fun a ha => by
      simp only [Block.mem_footprint, Block.Owns, hsp, not_and_or, not_le, not_lt] at ha
      exact (hy₄_out a ha).trans (hzo a ha)
    exact ⟨hy₄_fr, ⟨hy₄_bdd, hy₄_base, hy₄_fr, hinit_eq.symm ▸ ⟨hth, hy₄_seed, hy₄_fast⟩,
      whpRunPure_spec hnU _ trivial, rfl, trivial⟩, hmod⟩

/-! ## Section 3: Per-Operation Deterministic Execution (`exec_opCode`) -/

private theorem whpRunPure_snoc (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (ops : List (Dynamic.Op U)) (o : Dynamic.Op U) :
    whpRunPure c U n_max θ (ops ++ [o]) =
      (whpStepPure c U n_max θ (whpRunPure c U n_max θ ops) o).1 := by
  suffices ∀ st l, whpRunFrom c U n_max θ st (l ++ [o]) =
      (whpStepPure c U n_max θ (whpRunFrom c U n_max θ st l) o).1 from this _ ops
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Deterministic per-operation execution specification for `opCode c U V w n_max`. -/
theorem exec_opCode {c U V w n_max base : ℕ}
    (hc : 0 < c) (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + whpSpace c U V w n_max))
    {ops : List (Dynamic.Op U)} {θ : SeedWhp c U n_max} {s_abs : Dictionary.State U}
    {x : Data (132 + scratchWhp)} {o : Dynamic.Op U}
    (hgrep : x.Bounded w ∧
      x.regs baseReg = base ∧
      x.regs (sReg 17) = base + whpSpace c U V w n_max ∧
      WhpMemRep base c U V w n_max θ (whpRunPure c U n_max θ ops) x.mem ∧
      ValidWhpState c U V n_max θ (whpRunPure c U n_max θ ops) s_abs ∧
      s_abs = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
      (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops)
    (hval_op : (Dynamic.spec U V n_max).valid s_abs o)
    (harg : encodeOpWhp o = (x.regs tagReg, (x.regs argUReg, x.regs argVReg))) :
    ∃ z_op : Data (132 + scratchWhp) × ℕ,
      Exec w (.seq (loadWhpParamsCode c U V w n_max) stepCode) x z_op.1 z_op.2 ∧
      (∀ u, o = .query u →
        (if z_op.1.regs (sReg 25) = 0 then none else some (z_op.1.regs (sReg 26))) = s_abs u) ∧
      (z_op.1.Bounded w ∧
        z_op.1.regs baseReg = base ∧
        z_op.1.regs (sReg 17) = base + whpSpace c U V w n_max ∧
        WhpMemRep base c U V w n_max θ (whpRunPure c U n_max θ (ops ++ [o])) z_op.1.mem ∧
        ValidWhpState c U V n_max θ (whpRunPure c U n_max θ (ops ++ [o]))
          ((Dynamic.spec U V n_max).stepFn s_abs o).1 ∧
        ((Dynamic.spec U V n_max).stepFn s_abs o).1 =
          ((Dynamic.spec U V n_max).run (Dictionary.empty U) (ops ++ [o])).1 ∧
        (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) (ops ++ [o])) ∧
      Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem z_op.1.mem ∧
      (IsFastStepHit c U n_max ops o θ →
        z_op.2 ≤ 100 + realizes_whpStepPureGen.factor * (whpFastBranchCost c + 1)) := by
  obtain ⟨hx_bdd, hbase, hfr, hrep_mem, hv_st, hs_eq, hvh⟩ := hgrep
  obtain ⟨x₀, ⟨n₁, hn₁, he₁⟩, hx₀_bdd, hx₀_mem, hparam₀, hlow₀⟩ :=
    exec_loadVecUpTo val_whpParamReg (fits_encode_mkWhpParams hw hnU hU hV hfit) hx_bdd 99
      (by change 99 < 68 + (16 + 16); decide)
  have hx₀_base : x₀.regs baseReg = base := (hlow₀ baseReg (by decide)).trans hbase
  have hx₀_fr : x₀.regs (sReg 17) = base + whpSpace c U V w n_max :=
    (hlow₀ (sReg 17) (by decide)).trans hfr
  let wp := mkWhpParams c U V w n_max
  let enc := encodeOpWhp o
  let d_in : ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) := (((wp, base), enc.1), enc.2)
  have henc_x₀ : (x₀.regs tagReg, (x₀.regs argUReg, x₀.regs argVReg)) = enc := by
    rw [hlow₀ tagReg (by decide), hlow₀ argUReg (by decide), hlow₀ argVReg (by decide)]
    exact harg.symm
  have hin : x₀.regs ∘ srcStep =
      WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)) d_in :=
    regs_comp_append
      (regs_comp_append
        (regs_comp_append
          (funext fun i => hparam₀ i (by have hk : i.val < 68 + (16 + 16) := i.isLt; omega))
          (regs_comp_singleton baseReg base hx₀_base))
        (regs_comp_singleton tagReg enc.1 (congrArg Prod.fst henc_x₀)))
      (regs_comp_append
        (regs_comp_singleton argUReg enc.2.1 (congrArg (·.2.1) henc_x₀))
        (regs_comp_singleton argVReg enc.2.2 (congrArg (·.2.2) henc_x₀)))
  have hrep₀ : WhpMemRep base c U V w n_max θ (whpRunPure c U n_max θ ops)
      (memoryState (sReg 17) x₀).mem := by simpa only [memoryState, hx₀_mem] using hrep_mem
  obtain ⟨hrep', hres', hfr_st, hvp, hout, hfast_mc⟩ :=
    whpStepPureGenProg_spec hc hw hnU hU hV hfit hrep₀ hv_st hval_op
  have hvh_mem := hvp.validHistory (wellFormed_memoryState hx₀_bdd) hx₀_fr.ge
  have hsafe : WhpStepPurePre w d_in (memoryState (sReg 17) x₀) :=
    ⟨c, U, V, w, n_max, θ, whpRunPure c U n_max θ ops, s_abs, o,
      hc, hw, rfl, hnU, hU, hV, hfit, rfl, hrep₀, hv_st, hval_op, Prod.mk.eta⟩
  have hcode := (realizes_whpStepPureGen.code_spec (sReg 17) srcStep tmpStep
    tmpStep_injective srcStep_ne_tmpStep tmpStep_ne_frontier srcStep_ne_frontier).2
  obtain ⟨y, ⟨n₂, hn₂, he₂⟩, hm_y, hout_y, hframe_y⟩ :=
    hcode w d_in x₀ hx₀_bdd hin hsafe hvh_mem
  rw [clientState_width w] at hm_y
  have hmem_y : y.mem = ((Memory.spec 0).clientState (memoryState (sReg 17) x₀)
      (whpStepPureGenProg d_in)).mem := congrArg Memory.State.mem hm_y
  have hfr_y : y.regs (sReg 17) = base + whpSpace c U V w n_max :=
    (congrArg Memory.State.frontier hm_y).trans (hfr_st.trans hx₀_fr)
  have hbase_y : y.regs baseReg = base :=
    (hframe_y baseReg (sReg_ne (by decide))
      fun j hj => by
        have hv : (tmpStep j).val = 16 := congrArg Fin.val hj
        rw [val_tmpStep] at hv
        split_ifs at hv <;> omega).trans hx₀_base
  have hy_bdd : y.Bounded w := he₂.bounded hx₀_bdd
  have hout0 : y.regs (sReg 25) = _ := (hout_y 0).trans (by rw [clientResult_width, hres'])
  have hout1 : y.regs (sReg 26) = _ := (hout_y 1).trans (by rw [clientResult_width, hres'])
  obtain ⟨hv_st', hres_opt⟩ := whpStepPure_spec hnU θ hv_st hval_op
  have hmod : Modifies (Block.mk base (whpSpace c U V w n_max)).footprint x.mem y.mem := by
    intro a ha
    simp only [Block.mem_footprint, Block.Owns, not_and_or, not_le, not_lt] at ha
    rw [hmem_y, hout a ha]
    exact congrFun hx₀_mem a
  have hvh_snoc : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) (ops ++ [o]) :=
    ((Dynamic.spec U V n_max).validHistory_append _ ops [o]).mpr ⟨hvh, hs_eq ▸ hval_op, trivial⟩
  refine ⟨(y, n₁ + n₂), he₁.seq he₂, ?_, ⟨hy_bdd, hbase_y, hfr_y, ?_, ?_,
    by rw [StateTransitionSpec.run_fst_append_singleton, ← hs_eq], hvh_snoc⟩, hmod,
    fun hhit => ?_⟩
  · rintro u rfl
    have hres_q : (whpStepPure c U n_max θ (whpRunPure c U n_max θ ops) (.query u)).2 =
        s_abs u := hres_opt
    dsimp only
    rw [hout0, hout1, hres_q]
    cases s_abs u <;> rfl
  · rwa [whpRunPure_snoc, hmem_y]
  · rwa [whpRunPure_snoc]
  have hmc_le := hfast_mc ops rfl hhit
  dsimp only [d_in, wp, enc] at hn₂
  stride_omega

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
