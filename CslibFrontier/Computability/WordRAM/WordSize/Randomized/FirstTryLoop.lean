/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Oversample
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-try halting-probability bounds for multi-limb control flow

Black-box first-try halting lower bound for `multiRandCode`
(`multiRandCode_rename_firstTry_halted_le`) and structural rules for loops, branches, and
sequencing (`multiFirstTry_*`).

## Main definitions

* `Cslib.WordRAM.WordSize.maxRejectProb`, `expectedQueries`, `multiFirstTryRel`,
  `MultiFirstTryBound`, `multiCodeFirstTry`, `multiLoopFirstTry`.

## Main results

* `multiRandCode_rename_firstTry_halted_le`, `multiFirstTry_loopPre`, `multiFirstTry_loopExit`,
  `multiFirstTry_loopIter`, `multiFirstTry_branch`, `multiFirstTry_seq`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open scoped ENNReal

/-! ### Black-box first-try lifting along injective register embeddings -/

theorem multiRandCode_rename_firstTry_halted_le {r C a base S w₁ w₂ n pc t_rem : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r} {z : Data n}
    (hzb : z.Bounded w₂) (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (z.comap f))
    {p : Program .exact n} (hp : p.Contains pc (((multiRandCode C a d s).rename f).assemble pc))
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    (∑' k : Fin (b + 1), (ProbComp.unifFin b).eval k *
        ⨅ (w : Data n) (_ : w.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (src.set d k.val) (w.comap f) ∧
            w.mem = z.mem),
          (evalRand w₂ p t_rem ⟨pc + (multiRandCode C a d s).size, w⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (multiRandFirstTrySteps C a + t_rem) ⟨pc, z⟩).toOuterMeasure E +
        oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b + 1) := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let f' := f ∘ emb
  have hf' : f'.Injective := hf.comp (scratchEmbed_injective r D _ (osRegs_le C a))
  obtain ⟨y, hy, hym, hrel_y, hprep⟩ := multiRand_prepare (L := 0) hw₂ hC s hrel
  have hbd_in := hprep.1
  have hin_val := hprep.2
  let z₁ := y.extend f z
  have hz₁b : z₁.Bounded w₂ := Data.Bounded.extend hf (ExecBounded.bounded hy hrel.tgt_bounded) hzb
  have hz₁c : z₁.comap f = y := Data.comap_extend hf y z
  have hrc : ((oversampleCode (3 * C) a).rename emb).rename f =
      (oversampleCode (3 * C) a).rename f' := Code.rename_comp emb f _
  have hp_unfold : p.Contains pc ((Code.seq
      ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f)
      (Code.seq ((oversampleCode (3 * C) a).rename f')
        ((Code.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)).rename f))).assemble pc) := by
    rw [← hrc]
    rwa [multiRandCode_def] at hp
  have hp2 := contains_seq_right hp_unfold
  have hp3 := contains_seq_right hp2
  set t_suf := osTailLen C a + (D + 1)
  have h1 := execWithin_rename_evalRand_le hf hy.toExecWithin rfl hp_unfold.append_left hE
    (t_rem := oversampleFirstTrySteps (3 * C) a + (t_suf + t_rem))
  have hcm_z : z₁.comap f' = y.comap emb :=
    Data.ext (funext fun i => congrFun (congrArg Data.regs hz₁c) (emb i)) rfl
  have h2 := oversampleCode_rename_firstTry_halted_le hf' hw₂ hp2.append_left (hz₁b.comap f')
    (hcm_z.symm ▸ hbd_in) hE (t_rem := t_suf + t_rem)
  have hin' : value (radix w₂) (z₁.comap f') (oversampleIn (3 * C) a) = src.regs s :=
    hcm_z.symm ▸ hin_val
  dsimp only at h2
  rw [hin'] at h2
  have hsz : pc + (multiRandCode C a d s).size =
      pc + (copyToScratch r D s (osInOff C a) (osInOff_le C a)).size +
        (oversampleCode (3 * C) a).size +
        (Code.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d)).size := by
    rw [multiRandCode_def]
    simp only [Code.size, Cslib.Program.Code.size, Code.size_rename, D]
    omega
  have h3 : (∑' k : Fin (src.regs s + 1), (ProbComp.unifFin (src.regs s)).eval k *
      ⨅ (w : Data n) (_ : w.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (src.set d k.val) (w.comap f) ∧
          w.mem = z.mem),
        (evalRand w₂ p t_rem ⟨pc + (multiRandCode C a d s).size, w⟩).toOuterMeasure E) ≤
      (∑' k : Fin (src.regs s + 1), (ProbComp.unifFin (src.regs s)).eval k *
        ⨅ (u : Data (oversampleRegs (3 * C) a))
          (_ : OversamplePost (3 * C) a w₂ (z₁.comap f') u ∧
            value (radix w₂) u (oversampleOut (3 * C) a) = k.val),
          (evalRand w₂ p (t_suf + t_rem)
            ⟨pc + ((copyToScratch r D s (osInOff C a) (osInOff_le C a)).rename f).size +
              (oversampleCode (3 * C) a).size, u.extend f' z₁⟩).toOuterMeasure E) := by
    refine tsum_le_tsum fun k => mul_le_mul_right (le_iInf₂ fun u ⟨hpu, hvu⟩ => ?_) _
    have hpu' : OversamplePost (3 * C) a w₂ (y.comap emb) u := hcm_z ▸ hpu
    obtain ⟨w₀, hw₀, hrel_w₀, hwm₀, -⟩ := multiRand_finish (L := 0) d s hrel_y hin_val hpu'
    have hcm : (u.extend f' z₁).comap f = u.extend emb y :=
      Data.ext (funext fun i => by
        by_cases hi : ∃ j, emb j = i
        · obtain ⟨j, rfl⟩ := hi
          exact (hf'.extend_apply u.regs z₁.regs j).trans
            ((scratchEmbed_injective r D _ (osRegs_le C a)).extend_apply u.regs y.regs j).symm
        · have hi' : ¬∃ j, f' j = f i := fun ⟨j, hj⟩ => hi ⟨j, hf hj⟩
          simp only [z₁, Data.comap, Data.extend, Function.comp, Function.extend_apply' _ _ _ hi,
            Function.extend_apply' _ _ _ hi', hf.extend_apply y.regs z.regs i]) rfl
    have hwb : (w₀.extend f (u.extend f' z₁)).Bounded w₂ :=
      Data.Bounded.extend hf (ExecBounded.bounded hw₀ (multiRel_extend_scratch' (osRegs_le C a)
        hrel_y hpu'.1 hpu'.2.1).tgt_bounded) (Data.Bounded.extend hf' hpu'.1 hz₁b)
    exact (iInf₂_le _ ⟨hwb, (Data.comap_extend hf ..).symm ▸ hvu ▸ hrel_w₀, hwm₀.trans hym⟩).trans
      (by simpa only [hsz, Code.size_rename] using
        execWithin_rename_evalRand_le hf hw₀.toExecWithin hcm hp3 hE (t_rem := t_rem))
  rw [Code.size_rename] at h2 h3
  rw [show D + 1 + (oversampleFirstTrySteps (3 * C) a + (t_suf + t_rem)) =
      multiRandFirstTrySteps C a + t_rem by
    dsimp only [D, t_suf, osTailLen, multiRandFirstTrySteps, oversampleCap]
    omega] at h1
  exact h3.trans (h2.trans (add_le_add h1 le_rfl))


/-! ## Section 5: Deterministic-clock first-try probability deficit bounds -/

/-- Worst-case single-draw oversampling rejection probability over all `w₁`-bit bounds. -/
@[expose] noncomputable def maxRejectProb (C a w₁ w₂ : ℕ) : ℝ≥0∞ :=
  Finset.univ.sup' ⟨⟨0, Nat.two_pow_pos w₁⟩, Finset.mem_univ _⟩ fun b : Fin (2 ^ w₁) =>
    oversampleRejectProb (radix w₂) (oversampleDigits (3 * C) a) (b.val + 1)

/-- Upper bound `maxRejectProb < 1 / 2 ^ (a * w₂)`. -/
theorem maxRejectProb_lt_two_pow {C a w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    maxRejectProb C a w₁ w₂ < 1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  refine (Finset.sup'_lt_iff _).mpr fun b _ =>
    oversampleRejectProb_lt_two_pow (lt_of_lt_of_le b.isLt (width_le_radix_three_mul hw₂ hC))

/-- Expected number of `unifOracle` queries issued by a `ProbComp`. -/
@[expose] noncomputable def expectedQueries {α : Type} (m : ProbComp α) : ℝ≥0∞ :=
  OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) m

/-- Target state relation preserved by first-try halting bounds. -/
abbrev multiFirstTryRel (r C a base S w₁ w₂ n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n) (mem₀ : ℕ → ℕ)
    (s : Data r) (u : Data n) : Prop :=
  u.Bounded w₂ ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂ s (u.comap f) ∧
    ∀ j < base, u.mem j = mem₀ j

/-- Deterministic-clock first-try halting-probability lower bound invariant. -/
@[expose] def MultiFirstTryBound (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (sync : Data (multiRegs r (3 * oversampleCap C a)) → Prop) (credit : ℕ)
    (tgtCode : Code .exact (multiRegs r (3 * oversampleCap C a)))
    (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  let F := randMultiFirstTryFactor C a maxBits
  ∀ x pc t_tot, x.Bounded w₂ →
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x₀ (x.comap f) →
    sync (x.comap f) →
    p.Contains pc ((tgtCode.rename f).assemble pc) →
    (∀ z ∈ m.support, F * z.2 - credit ≤ t_tot) →
    (∑' z, m.eval z * ⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z.1 u),
        (evalRand w₂ p (t_tot - (F * z.2 - credit)) ⟨pc + tgtCode.size, u⟩).toOuterMeasure E) ≤
      (evalRand w₂ p t_tot ⟨pc, x⟩).toOuterMeasure E + maxRejectProb C a w₁ w₂ * expectedQueries m

/-- First-try halting bound specialized to compiled code `c`. -/
abbrev multiCodeFirstTry {isExact : Bool} (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (c : Code (wordBasis isExact) r) (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  MultiFirstTryBound C a r base S w₁ w₂ maxBits n f p E (fun _ => True) 0
    (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c) x₀ m

/-- First-try halting bound specialized to a compiled loop header. -/
abbrev multiLoopFirstTry {isExact : Bool} (C a r base S w₁ w₂ maxBits n : ℕ)
    (f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n)
    (p : Program .exact n) (E : Set (RandCfg n))
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    (x₀ : Data r) (m : ProbComp (Data r × ℕ)) : Prop :=
  MultiFirstTryBound C a r base S w₁ w₂ maxBits n f p E
    (MultiLoopSynced r (3 * oversampleCap C a) cond x₀) (6 * (3 * oversampleCap C a) + 5)
    (multiLoopCode C a isU cond body) x₀ m

/-- Prepend initial condition evaluation to a first-try loop bound. -/
theorem multiFirstTry_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
    (hin : multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀ m) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E
      (if isU then .loopUntil cond body else .loop cond body) x₀ m := by
  intro x pc t_tot hxb hr _ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  have hc_eq : compileCodeMultiWithRand isExact cap (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      (compileCondMulti r D cond).seq (multiLoopCode C a isU cond body) := by
    cases isU
    · exact compileCodeMultiWithRand_loop ..
    · exact compileCodeMultiWithRand_loopUntil ..
  have hp' : p.Contains pc ((Code.seq ((compileCondMulti r D cond).rename f)
      ((multiLoopCode C a isU cond body).rename f)).assemble pc) := by rwa [hc_eq] at hp
  have hp2 := contains_seq_right hp'
  rw [Code.size_rename] at hp2
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty m
  have ht_ge : sC ≤ t_tot := by
    have := ht z₀ hz₀
    have := Nat.le_mul_of_pos_right F (hmin z₀ hz₀)
    dsimp only [F, sC, D, cap] at *
    omega
  have hc1 := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp'.append_left hE
    (t_rem := t_tot - sC)
  have hi := hin (yc.extend f x) (pc + (compileCondMulti r D cond).size) (t_tot - sC)
    (Data.Bounded.extend hf hryc.tgt_bounded hxb)
    ((Data.comap_extend hf ..).symm ▸ hryc)
    ((Data.comap_extend hf ..).symm ▸ (⟨hone, hcond⟩ : MultiLoopSynced r D cond x₀ yc)) hp2
    fun z hz => by
      have := ht z hz
      dsimp only [F, sC, D, cap] at *
      omega
  have hsz : pc + (compileCondMulti r D cond).size + (multiLoopCode C a isU cond body).size =
      pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (if isU then .loopUntil cond body else .loop cond body)).size := by
    rw [hc_eq]
    exact Nat.add_assoc pc _ _
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m.eval fun z hz =>
    le_iInf₂ fun u ⟨hub, hur, hum⟩ => iInf₂_le_of_le u
      ⟨hub, hur, fun j hj => (hum j hj).trans (congrFun hmyc j)⟩ (by
        have := ht z (ProbComp.support_eval m ▸ hz)
        have := Nat.mul_le_mul_left F (hmin z (ProbComp.support_eval m ▸ hz))
        rw [hsz]
        exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
          dsimp only [F, sC, D, cap] at *
          omega))).trans
    (hi.trans (add_le_add (hc1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at *
      omega))) le_rfl))

/-- First-try halting bound for the loop-exit case. -/
theorem multiFirstTry_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n}
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {x₀ : Data r}
    (hc : if isU then cond.Holds x₀ else ¬cond.Holds x₀) :
    multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀
      (pure (x₀, if isU then 1 else 2)) := by
  intro x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have htb := ht (x₀, if isU then 1 else 2) rfl
  simp only [ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul]
  cases isU
  · simp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hc hp htb
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hng : ¬(Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x :=
      fun h => mt hcond.mp hc (h.trans hone)
    dsimp only [D, cap] at hng
    have hs1 := stepRand_branch (w := w₂) (s := ⟨pc, x⟩) hp.head
    simp only [hng, ↓reduceIte] at hs1
    have hs2 := stepRand_jump (w := w₂) (s := ⟨pc + 1, x⟩) hp.cons_tail.head
    rw [show pc + (Program.Code.map (GenericOp.rename f) (Cond.rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) body).seq
        (compileCondMulti r D cond))).size + 3 = pc + (multiLoopCode C a false cond body).size by
      rw [Program.Code.size_map]
      rfl] at hs2
    refine ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans ?_).trans le_self_add
    rw [← evalRand_of_step hs2, ← evalRand_of_step hs1]
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hFs htb ⊢
      omega)
  · simp only [multiLoopCode, ↓reduceIte] at hc hp htb
    simp only [↓reduceIte]
    have hok : (Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x :=
      (hcond.mpr hc).trans hone.symm
    dsimp only [D, cap] at hok
    have hs1 := stepRand_branch (w := w₂) (s := ⟨pc, x⟩) hp.head
    simp only [hok, ↓reduceIte] at hs1
    rw [show pc + (Program.Code.map (GenericOp.rename f) (Cond.rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) body).seq
        (compileCondMulti r D cond))).size + 2 = pc + (multiLoopCode C a true cond body).size by
      rw [Program.Code.size_map]
      rfl] at hs1
    refine ((iInf₂_le x ⟨hxb, hr, fun _ _ => rfl⟩).trans ?_).trans le_self_add
    rw [← evalRand_of_step hs1]
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hFs htb ⊢
      omega)

private theorem multiFirstTry_lift_step {r C a base S w₁ w₂ n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n}
    {p : Program .exact n} {E : Set (RandCfg n)} {baseMem : ℕ → ℕ}
    {x₁ : Data r} {m₂ : ProbComp (Data r × ℕ)} {pc₁ t₁ pcOut : ℕ}
    {tOut : Data r × ℕ → ℕ} {rhs : ℝ≥0∞}
    (h : ∀ u, multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u →
      ∃ (mem' : ℕ → ℕ) (pc' : ℕ) (t' : Data r × ℕ → ℕ),
        (∀ j < base, mem' j = baseMem j) ∧
        (∀ z₂ ∈ m₂.support, ∀ v,
          (evalRand w₂ p (tOut z₂) ⟨pcOut, v⟩).toOuterMeasure E ≤
            (evalRand w₂ p (t' z₂) ⟨pc', v⟩).toOuterMeasure E) ∧
        (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n)
            (_ : multiFirstTryRel r C a base S w₁ w₂ n f mem' z₂.1 v),
            (evalRand w₂ p (t' z₂) ⟨pc', v⟩).toOuterMeasure E) ≤
          (evalRand w₂ p t₁ ⟨pc₁, u⟩).toOuterMeasure E + rhs) :
    (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n)
        (_ : multiFirstTryRel r C a base S w₁ w₂ n f baseMem z₂.1 v),
        (evalRand w₂ p (tOut z₂) ⟨pcOut, v⟩).toOuterMeasure E) ≤
      (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u),
        (evalRand w₂ p t₁ ⟨pc₁, u⟩).toOuterMeasure E) + rhs := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun u => ?_
  by_cases hu : multiFirstTryRel r C a base S w₁ w₂ n f baseMem x₁ u
  · rw [iInf_pos hu]
    obtain ⟨mem', pc', t', hmem, hrest⟩ := h u hu
    exact (Cslib.Probability.PMF.tsum_mul_mono_support m₂.eval fun z₂ hz₂ =>
      le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ => iInf₂_le_of_le v
        ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hmem j hj)⟩
        (hrest.1 z₂ (ProbComp.support_eval _ ▸ hz₂) v)).trans hrest.2
  · simp [hu]

private theorem multiFirstTry_bind_sum {r : ℕ} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} {combine : Data r × ℕ → Data r × ℕ → Data r × ℕ}
    {g h : Data r × ℕ → ℝ≥0∞} {q rhs : ℝ≥0∞}
    (hstep : ∀ z₁ ∈ m₁.support, g z₁ ≤ h z₁ + q * expectedQueries (m₂ z₁.1))
    (h₁ : (∑' z₁, m₁.eval z₁ * h z₁) ≤ rhs + q * expectedQueries m₁) :
    (∑' z₁, m₁.eval z₁ * g z₁) ≤ rhs + q * expectedQueries
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (combine z₁ z₂)) := by
  refine (Cslib.Probability.PMF.tsum_mul_mono_support m₁.eval fun z₁ hz₁ =>
    hstep z₁ (ProbComp.support_eval _ ▸ hz₁)).trans ?_
  simp_rw [mul_add, tsum_add, show ∀ z₁, m₁.eval z₁ * (q * expectedQueries (m₂ z₁.1)) =
    q * (m₁.eval z₁ * expectedQueries (m₂ z₁.1)) from fun _ => by ac_rfl, ENNReal.tsum_mul_left]
  refine (add_le_add h₁ le_rfl).trans_eq ?_
  rw [add_assoc, ← mul_add]
  congr 2
  simp only [expectedQueries, OracleComp.expectedCost_bind, OracleComp.expectedCost_pure,
    mul_zero, tsum_zero, add_zero]
  rfl

private theorem multiFirstTry_loopIter_step {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x : Data n} {pc t_tot : ℕ} {z₁ : Data r × ℕ} {m₂ : ProbComp (Data r × ℕ)}
    (hiter : RandLoopIteration w₂ p pc x (((compileCodeMultiWithRand isExact (oversampleCap C a)
      (multiRandCode C a) body).seq (compileCondMulti r (3 * oversampleCap C a) cond)).rename f))
    (hp : p.Contains pc (((multiLoopCode C a isU cond body).rename f).assemble pc))
    (hmem : ∀ z₂ ∈ m₂.support, randMultiFirstTryFactor C a maxBits * z₁.2 +
      randMultiFirstTryFactor C a maxBits * z₂.2 + randMultiFirstTryFactor C a maxBits * 2 -
      (6 * (3 * oversampleCap C a) + 5) ≤ t_tot)
    (ht₁ : randMultiFirstTryFactor C a maxBits * z₁.2 + (6 * (3 * oversampleCap C a) + 5) + 2 ≤
      t_tot)
    (htail : multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body z₁.1 m₂) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    (∑' z₂, m₂.eval z₂ * ⨅ (v : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₂.1 v),
        (evalRand w₂ p (t_tot - (F * (z₁.2 + z₂.2 + 2) - sC))
          ⟨pc + (multiLoopCode C a isU cond body).size, v⟩).toOuterMeasure E) ≤
      (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₁.1 u),
        (evalRand w₂ p (t_tot - 1 - F * z₁.2) ⟨hiter.start +
          (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size,
          u⟩).toOuterMeasure E) + maxRejectProb C a w₁ w₂ * expectedQueries m₂ := by
  intro cap D F sC
  have hp_c := hiter.contains.append_right
  rw [Program.Code.length_assemble, Program.Code.size_map] at hp_c
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  refine multiFirstTry_lift_step fun u ⟨hub, hur, hum⟩ => ?_
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hur
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  have h2' := htail (yc.extend f u) pc (t_tot - 1 - F * z₁.2 - sC - 1)
    (Data.Bounded.extend hf hryc.tgt_bounded hub)
    ((Data.comap_extend hf ..).symm ▸ hryc)
    ((Data.comap_extend hf ..).symm ▸ (⟨hone, hcond⟩ : MultiLoopSynced r D cond z₁.1 yc)) hp
    fun z₂ hz₂ => by
      have := hmem z₂ hz₂
      dsimp only [F, sC, D, cap] at *
      omega
  have hbk := evalRand_of_step (t := t_tot - 1 - F * z₁.2 - sC - 1) (hiter.back (yc.extend f u))
  have hcc := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp_c hE
    (t_rem := t_tot - 1 - F * z₁.2 - sC - 1 + 1)
  rw [show hiter.start + ((Code.seq (compileCodeMultiWithRand isExact cap
      (multiRandCode C a) body) (compileCondMulti r D cond)).rename f).size =
      hiter.start + (compileCodeMultiWithRand isExact cap (multiRandCode C a) body).size +
        (compileCondMulti r D cond).size by
    rw [Code.size_rename]
    exact (Nat.add_assoc ..).symm] at hbk
  refine ⟨(yc.extend f u).mem, _, _, fun j hj => (congrFun hmyc j).trans (hum j hj),
    fun z₂ hz₂ _ => evalRand_toOuterMeasure_mono w₂ p _ hE (by
      have := hmem z₂ hz₂
      have hmul : F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * z₂.2 + F * 2 := by ring
      dsimp only [F, sC, D, cap] at *
      omega),
    h2'.trans (add_le_add ?_ le_rfl)⟩
  rw [← hbk]
  exact hcc.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
    dsimp only [F, sC, D, cap] at *
    omega))

/-- First-try halting bound for one loop iteration. -/
theorem multiFirstTry_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {x₀ : Data r} {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hc : if isU then ¬cond.Holds x₀ else cond.Holds x₀)
    (hbody : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E body x₀ m₁)
    (htail : ∀ z₁ ∈ m₁.support,
      multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body z₁.1 (m₂ z₁.1)) :
    multiLoopFirstTry C a r base S w₁ w₂ maxBits n f p E isU cond body x₀
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)) := by
  intro x pc t_tot hxb hr ⟨hone, hcond⟩ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let sC := 6 * D + 5
  have hFs : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have hiter : RandLoopIteration w₂ p pc x (((compileCodeMultiWithRand isExact cap
      (multiRandCode C a) body).seq (compileCondMulti r D cond)).rename f) := by
    cases isU
    · exact RandLoopIteration.ofLoop
        (cond := Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D)))
        ((hcond.mpr hc).trans hone.symm)
        (by simpa [multiLoopCode, Code.rename, Program.Code.map] using hp)
    · exact RandLoopIteration.ofLoopUntil
        (cond := Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D)))
        (fun h => mt hcond.mp hc (h.trans hone))
        (by simpa [multiLoopCode, Code.rename, Program.Code.map] using hp)
  have hmem_mL {z₁ z₂ : Data r × ℕ} (hz₁ : z₁ ∈ m₁.support) (hz₂ : z₂ ∈ (m₂ z₁.1).support) :
      F * z₁.2 + F * z₂.2 + F * 2 - sC ≤ t_tot := by
    have h1' : F * (z₁.2 + z₂.2 + 2) - sC ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2 + 2)
      (OracleComp.mem_supportWith_bind_iff.mpr
        ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
    rwa [show F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * z₂.2 + F * 2 by ring] at h1'
  have ht₁ : ∀ z₁ ∈ m₁.support, F * z₁.2 + sC + 2 ≤ t_tot := fun z₁ hz₁ => by
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have := hmem_mL hz₁ hz₂
    dsimp only [F, sC, D, cap] at *
    omega
  have h1' := hbody x hiter.start (t_tot - 1) hxb hr trivial hiter.contains.append_left
    fun z₁ hz₁ => by
      have := ht₁ z₁ hz₁
      dsimp only [F, sC, D, cap] at *
      omega
  obtain ⟨z₁₀, hz₁₀⟩ := ProbComp.support_nonempty m₁
  have ht_pos : 1 ≤ t_tot := by
    have := ht₁ z₁₀ hz₁₀
    dsimp only [F, sC, D, cap] at *
    omega
  have hent : evalRand w₂ p t_tot ⟨pc, x⟩ = evalRand w₂ p (t_tot - 1) ⟨hiter.start, x⟩ :=
    Nat.sub_add_cancel ht_pos ▸ evalRand_of_step hiter.enter
  rw [hent]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  exact multiFirstTry_bind_sum (combine := fun z₁ z₂ => (z₂.1, z₁.2 + z₂.2 + 2))
    (fun z₁ hz₁ => multiFirstTry_loopIter_step hf hw₂ hE isU cond body hiter hp
      (fun z₂ hz₂ => hmem_mL hz₁ hz₂) (ht₁ z₁ hz₁) (htail z₁ hz₁)) h1'

private theorem multiFirstTry_branch_step {isExact : Bool} {C a r w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {x₀ : Data r}
    {yc : Data (multiRegs r (3 * oversampleCap C a))} {x : Data n} {pc t_tot : ℕ}
    {mb : ProbComp (Data r × ℕ)} (hc : if takePos then cond.Holds x₀ else ¬cond.Holds x₀)
    (hone : yc.regs (multiOneReg r (3 * oversampleCap C a)) = 1)
    (hcond : yc.regs (multiCondReg r (3 * oversampleCap C a)) = 1 ↔ cond.Holds x₀)
    (hpbr : p.Contains (pc + Program.Code.size ((compileCondMulti r (3 * oversampleCap C a)
      cond).rename f)) ((Code.rename f (.branch (.eq (multiCondReg r (3 * oversampleCap C a))
      (multiOneReg r (3 * oversampleCap C a)))
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg))).assemble
      (pc + Program.Code.size ((compileCondMulti r (3 * oversampleCap C a) cond).rename f))))
    (ht_z : ∀ z ∈ mb.support, randMultiFirstTryFactor C a maxBits * z.2 +
      randMultiFirstTryFactor C a maxBits * (if takePos then 1 else 2) ≤ t_tot) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiFirstTryFactor C a maxBits
    let sC := 6 * D + 5
    let step := if takePos then 1 else 2
    let cPos := compileCodeMultiWithRand isExact cap (multiRandCode C a) pos
    let cNeg := compileCodeMultiWithRand isExact cap (multiRandCode C a) neg
    let cond' := (compileCondMulti r D cond).rename f
    let x₁ := yc.extend f x
    ∃ pc_b, p.Contains pc_b (((if takePos then cPos else cNeg).rename f).assemble pc_b) ∧
      (evalRand w₂ p (t_tot - sC - 1) ⟨pc_b, x₁⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC) ⟨pc + cond'.size, x₁⟩).toOuterMeasure E ∧
      ∀ z ∈ mb.support, ∀ u, (evalRand w₂ p (t_tot - F * (z.2 + step))
        ⟨pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (.branch cond pos neg)).size,
          u⟩).toOuterMeasure E ≤
        (evalRand w₂ p (t_tot - sC - 1 - F * z.2)
          ⟨pc_b + (if takePos then cPos else cNeg).size, u⟩).toOuterMeasure E := by
  intro cap D F sC step cPos cNeg cond' x₁
  have hcsz : cond'.size = (compileCondMulti r D cond).size := Code.size_rename ..
  have hnsz : (cNeg.rename f).size = cNeg.size := Code.size_rename ..
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty mb
  have hsz_tot : (compileCodeMultiWithRand isExact cap (multiRandCode C a)
      (.branch cond pos neg)).size = cond'.size + cNeg.size + cPos.size + 2 := by
    rw [hcsz, compileCodeMultiWithRand_branch]
    simp only [Code.size, Cslib.Program.Code.size, cPos, cNeg, D]
    omega
  have hr_ext i : x₁.regs (f i) = yc.regs i :=
    congrFun (congrArg Data.regs (Data.comap_extend hf yc x)) i
  have hstep_b := stepRand_branch (w := w₂) (s := ⟨pc + cond'.size, x₁⟩) hpbr.head
  have hts0 := ht_z z₀ hz₀
  have hsf : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  cases takePos with
  | true =>
    simp only [↓reduceIte, step] at hc hts0 ⊢
    have hh : (Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x₁ := by
      simp only [Cond.Holds, Cond.rename, hr_ext, D, cap, hone, hcond.mpr hc]
    simp only [D] at hh
    rw [ite_eq_left_iff.mpr fun h => absurd hh h] at hstep_b
    simp only [Program.Code.size_map] at hstep_b
    refine ⟨pc + cond'.size + cNeg.size + 2, by
        have h := hpbr.cons_tail.append_right.cons_tail
        rwa [Program.Code.length_assemble, Program.Code.size_map, Nat.add_right_comm _ 1,
          Nat.add_assoc _ _ 1] at h,
      by
        rw [← evalRand_of_step hstep_b]
        exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
          dsimp only [F, sC, D, cap] at hts0 hsf ⊢
          omega),
      fun z hz u => ?_⟩
    have hz' := ht_z z hz
    simp only [↓reduceIte] at hz'
    have hmul : F * (z.2 + 1) = F * z.2 + F := by ring
    rw [show pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
        (.branch cond pos neg)).size = pc + cond'.size + cNeg.size + 2 + cPos.size by omega]
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hz' hsf hmul ⊢
      omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, step] at hc hts0 ⊢
    have hh : ¬(Cond.rename f (.eq (multiCondReg r D) (multiOneReg r D))).Holds x₁ := by
      simp only [Cond.Holds, Cond.rename, hr_ext, D, cap, hone]
      exact mt hcond.mp hc
    simp only [D] at hh
    rw [ite_eq_right_iff.mpr fun h => absurd h hh] at hstep_b
    refine ⟨pc + cond'.size + 1, hpbr.cons_tail.append_left, by
        rw [← evalRand_of_step hstep_b]
        exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
          dsimp only [F, sC, D, cap] at hts0 hsf ⊢
          omega),
      fun z hz u => ?_⟩
    have hst := stepRand_jump (w := w₂)
      (s := ⟨pc + cond'.size + 1 + (cNeg.rename f).size, u⟩)
      (Program.Code.length_assemble .. ▸ hpbr.cons_tail.append_right.head)
    rw [Program.Code.size_map, Program.Code.size_map,
      show pc + cond'.size + cNeg.size + cPos.size + 2 =
        pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (.branch cond pos neg)).size by omega, hnsz] at hst
    rw [← evalRand_of_step hst]
    have hz' := ht_z z hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hz'
    have hmul : F * (z.2 + 2) = F * z.2 + F * 2 := by ring
    exact evalRand_toOuterMeasure_mono w₂ p _ hE (by
      dsimp only [F, sC, D, cap] at hsf hz' hmul ⊢
      omega)

/-- First-try halting bound for conditional branches. -/
theorem multiFirstTry_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) {p : Program .exact n} {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {x₀ : Data r}
    {mb : ProbComp (Data r × ℕ)} (hc : if takePos then cond.Holds x₀ else ¬cond.Holds x₀)
    (ih : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E
      (if takePos then pos else neg) x₀ mb) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E (.branch cond pos neg) x₀
      ((fun z => (z.1, z.2 + if takePos then 1 else 2)) <$> mb) := by
  intro x pc t_tot hxb hr _ hp ht
  let cap := oversampleCap C a
  let D := 3 * cap
  let F := randMultiFirstTryFactor C a maxBits
  let step := if takePos then 1 else 2
  let sC := 6 * D + 5
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  let x₁ := yc.extend f x
  let cPos := compileCodeMultiWithRand isExact cap (multiRandCode C a) pos
  let cNeg := compileCodeMultiWithRand isExact cap (multiRandCode C a) neg
  let cond' := (compileCondMulti r D cond).rename f
  have hp' : p.Contains pc ((Code.seq cond' (Code.rename f (.branch (.eq (multiCondReg r D)
      (multiOneReg r D)) cPos cNeg))).assemble pc) := by rwa [compileCodeMultiWithRand_branch] at hp
  have hpbr := contains_seq_right hp'
  have hc1 := execWithin_rename_evalRand_le hf hyc.toExecWithin rfl hp'.append_left hE
    (t_rem := t_tot - sC)
  have ht_z (z : Data r × ℕ) (hz : z ∈ mb.support) : F * z.2 + F * step ≤ t_tot := by
    have h1 : F * (z.2 + step) ≤ t_tot :=
      ht (z.1, z.2 + step) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    rwa [show F * (z.2 + step) = F * z.2 + F * step by ring] at h1
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty mb
  obtain ⟨pc_b, hpb, hbr_le, hend_le⟩ :=
    multiFirstTry_branch_step (w₂ := w₂) (x := x)
      hf hE takePos cond pos neg hc hone hcond hpbr ht_z
  have hsf : sC + 2 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  have hst1 : F ≤ F * step := Nat.le_mul_of_pos_right F (by cases takePos <;> decide)
  have hbr_eq : (if takePos then cPos else cNeg) =
      compileCodeMultiWithRand isExact cap (multiRandCode C a) (if takePos then pos else neg) := by
    cases takePos <;> rfl
  have hib := ih x₁ pc_b (t_tot - sC - 1) (Data.Bounded.extend hf hryc.tgt_bounded hxb)
    ((Data.comap_extend hf ..).symm ▸ hryc) trivial (hbr_eq ▸ hpb) fun z hz => by
      have := ht_z z hz
      dsimp only [F, sC, D, cap] at *
      omega
  simp only [ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul, expectedQueries,
    OracleComp.expectedCost_map]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support mb.eval fun z hz =>
    le_iInf₂ fun u ⟨hub, hur, hum⟩ => iInf₂_le_of_le u
      ⟨hub, hur, fun j hj => (hum j hj).trans (congrFun hmyc j)⟩
      (hbr_eq ▸ hend_le z (ProbComp.support_eval mb ▸ hz) u)).trans
    (hib.trans (add_le_add (hbr_le.trans (by
      rw [Code.size_rename]
      have := ht_z z₀ hz₀
      exact hc1.trans (evalRand_toOuterMeasure_mono w₂ p _ hE (by
        dsimp only [F, sC, D, cap] at *
        omega)))) le_rfl))

/-- First-try halting bound for sequential composition. -/
theorem multiFirstTry_seq {isExact : Bool} {C a r base S w₁ w₂ maxBits n : ℕ}
    {f : Fin (multiRegs r (3 * oversampleCap C a)) → Fin n} {p : Program .exact n}
    {E : Set (RandCfg n)} (c₁ c₂ : Code (wordBasis isExact) r) {x₀ : Data r}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (ih₁ : multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c₁ x₀ m₁)
    (ih₂ : ∀ z₁ ∈ m₁.support,
      multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E c₂ z₁.1 (m₂ z₁.1)) :
    multiCodeFirstTry C a r base S w₁ w₂ maxBits n f p E (.seq c₁ c₂) x₀
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)) := by
  intro x pc t_tot hxb hr _ hp ht
  let cap := oversampleCap C a
  set F := randMultiFirstTryFactor C a maxBits
  set q := maxRejectProb C a w₁ w₂
  have hp' : p.Contains pc ((Code.seq
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₁).rename f)
      ((compileCodeMultiWithRand isExact cap (multiRandCode C a) c₂).rename f)).assemble pc) := by
    rwa [compileCodeMultiWithRand_seq, Code.rename] at hp
  have hp₂ := contains_seq_right hp'
  simp only [Nat.sub_zero] at ht ⊢
  have ht₁ : ∀ z₁ ∈ m₁.support, F * z₁.2 ≤ t_tot := fun z₁ hz₁ => by
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have h1 : F * (z₁.2 + z₂.2) ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2)
      (OracleComp.mem_supportWith_bind_iff.mpr
        ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
    nlinarith
  have hstep₂ z₁ (hz₁ : z₁ ∈ m₁.support) :
      (∑' z₂, (m₂ z₁.1).eval z₂ *
          ⨅ (v : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₂.1 v),
          (evalRand w₂ p (t_tot - F * (z₁.2 + z₂.2)) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) (.seq c₁ c₂)).size, v⟩).toOuterMeasure E) ≤
        (⨅ (u : Data n) (_ : multiFirstTryRel r C a base S w₁ w₂ n f x.mem z₁.1 u),
          (evalRand w₂ p (t_tot - F * z₁.2) ⟨pc + (compileCodeMultiWithRand isExact cap
            (multiRandCode C a) c₁).size, u⟩).toOuterMeasure E) +
          q * expectedQueries (m₂ z₁.1) := by
    refine multiFirstTry_lift_step fun u hu => ?_
    have h2' := ih₂ z₁ hz₁ u _ (t_tot - F * z₁.2) hu.1 hu.2.1 trivial hp₂ fun z₂ hz₂ => by
      have h1 : F * (z₁.2 + z₂.2) ≤ t_tot := ht (z₂.1, z₁.2 + z₂.2)
        (OracleComp.mem_supportWith_bind_iff.mpr
          ⟨z₁, hz₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩)
      rw [Nat.mul_add] at h1
      exact Nat.le_sub_of_add_le' h1
    simp only [Code.size_rename, Nat.sub_zero] at h2'
    refine ⟨u.mem, _, _, hu.2.2, fun z₂ _ _ => le_of_eq ?_, h2'⟩
    have hpc_eq : pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a) c₁).size +
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) c₂).size =
        pc + (compileCodeMultiWithRand isExact cap (multiRandCode C a) (c₁.seq c₂)).size := by
      rw [compileCodeMultiWithRand_seq]
      exact Nat.add_assoc pc _ _
    rw [hpc_eq, Nat.mul_add, ← Nat.sub_sub]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_bind_mul,
    Cslib.Probability.PMF.tsum_pure_mul]
  exact multiFirstTry_bind_sum (combine := fun z₁ z₂ => (z₂.1, z₁.2 + z₂.2))
    hstep₂ (ih₁ x pc t_tot hxb hr trivial hp'.append_left ht₁)


end Cslib.WordRAM.WordSize
