/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.PermEval
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Internal

/-!
# In-Place Cycle-Following `permuteByTargetProg`

This module implements and certifies `permuteByTargetProg`, the scratch-free in-place slot
permutation shared by `fastToCsr` and `csrToFast`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.permuteByTargetProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_permuteByTarget`,
  `permuteByTargetProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Step initializing `offPermAct[i] := act₀ i` (`d = (((prt, mode), i), ())`). -/
@[irreducible] private def permInitActBodyProg (d : ((PermRt × ℕ) × ℕ) × Unit) :
    Memory.Prog Unit := do
  let prt := d.1.1.1
  let i ← pure d.1.2
  let ad ← permEvalActDestProg d.1
  writePackedGenProg
    ((((prBase prt, prOffPermAct prt), (prPermActBits prt, prW prt)), i), ad.1)

private theorem memoryCost_permInitActBody_pos (d : ((PermRt × ℕ) × ℕ) × Unit)
    (s : Memory.State) : 1 ≤ memoryCost (permInitActBodyProg d) s := by
  unfold permInitActBodyProg
  simp only [pure_bind, memoryCost_bind', memoryCost_writePackedGen]; omega

private theorem realizes_permInitActBody :
    Realizes .exact permInitActBodyProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => match d with
        | (((prt, _), i), ()) =>
          ∃ c U V w₀ n_max,
            WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
            prt = mkPermRt c U V w₀ n_max (prBase prt) ∧
            i < n_max)
      (fun _ _ => 0) := by
  unfold permInitActBodyProg
  realize [realizes_permEvalActDest, realizes_writePackedGen] cases ⟨⟨⟨prt, mode⟩, i⟩, ⟨⟩⟩
  obtain ⟨c, U, V, w₀, n_max, henv, heq_prt, hi_lt⟩ := h
  obtain rfl := henv.2.2.1
  generalize prBase prt = base at henv heq_prt
  subst heq_prt
  dsimp only [mkPermRt, prBase, prW, prNMax, prPermActBits, prOffPermAct] at *
  exact pr_act_safe henv i hi_lt

/-- Single step of `permuteInnerLoop`: `st = ((running, curDest), (curQ, curV))`
(`d = ((prt, mode), st)`). -/
@[irreducible] private def permInnerStepProg
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let prt := d.1.1
  let running ← pure d.2.1.1
  let curDest ← pure d.2.1.2
  let curQ ← pure d.2.2.1
  let curV ← pure d.2.2.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  if running = zero_v then
    let _ ← Memory.read base
    pure d.2
  else
    let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), curDest)
    if actBit = one_v then
      let ad ← permEvalActDestProg (d.1, curDest)
      let nxtQ ← readPackedGenProg (((base, offQ), (qBits, w)), curDest)
      let nxtV ← readPackedGenProg (((base, offV), (vBits, w)), curDest)
      writePackedGenProg ((((base, offPA), (paBits, w)), curDest), zero_v)
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((one_v, ad.2), (nxtQ, nxtV))
    else
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((zero_v, curDest), (curQ, curV))

private theorem memoryCost_permInnerStep_pos
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    0 < memoryCost (permInnerStepProg d) s := by
  unfold permInnerStepProg
  simp only [pure_bind]
  split_ifs <;> simp only [memoryCost_bind', memoryCost_read, memoryCost_readPackedGen] <;> omega

/-- Precondition for `permInnerStepProg` (`curDest < prNMax prt`). -/
private def PermInnerStepPre (w : ℕ)
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (_s : Memory.State) : Prop :=
  PermRtEnvGen w d.1.1 ∧ d.2.1.2 < prNMax d.1.1

private theorem realizes_permInnerStep :
    Realizes .exact permInnerStepProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      PermInnerStepPre
      (fun _ _ => 0) := by
  unfold permInnerStepProg
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest]
    cases ⟨⟨prt, mode⟩, ⟨⟨running, curDest⟩, ⟨curQ, curV⟩⟩⟩
  all_goals
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hcd_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    first
    | exact henv.fits_const (by decide) | simpa using henv.fits_hdr_addr (off := 0) (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl, hcd_lt⟩ | exact pr_act_safe henv curDest hcd_lt
    | exact henv.quot_safe hcd_lt | exact henv.val_safe hcd_lt

/-- `iterate` wrapper for `permInnerStepProg` (`permuteInnerLoop`). -/
@[irreducible] private def permInnerLoopProg
    (p : ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  iterate permInnerStepProg p.1.1 p.2 p.1.2

private theorem realizes_permInnerLoop :
    Realizes .exact permInnerLoopProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s => iterationSafe permInnerStepProg PermInnerStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold permInnerLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := PermRt × ℕ))
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    realizes_permInnerStep memoryCost_permInnerStep_pos

/-- Single-pass `StepSpec` semantics of `permInnerStepProg` from any `curDest < n_max`. -/
private theorem permInnerStepProg_step {c U V w n_max base mode running curDest curQ curV : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base) (hcd : curDest < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actBit := readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest
    let ad := (Memory.spec 0).clientResult s (permEvalActDestProg ((prt, mode), curDest))
    let nxtQ := readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem curDest
    let nxtV := readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem curDest
    let writeQV (m : ℕ → ℕ) :=
      writePacked (base + offValWhp c U w n_max) (valBits V) w
        (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w m curDest curQ)
        curDest curV
    let m1 := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest 0
    let s' : Memory.State :=
      if running = 0 then s
      else if actBit = 1 then { mem := writeQV m1, frontier := s.frontier }
      else { mem := writeQV s.mem, frontier := s.frontier }
    let r : (ℕ × ℕ) × (ℕ × ℕ) :=
      if running = 0 then ((running, curDest), (curQ, curV))
      else if actBit = 1 then ((1, ad.2), (nxtQ, nxtV))
      else ((0, curDest), (curQ, curV))
    StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (permInnerStepProg ((prt, mode), ((running, curDest), (curQ, curV)))) s' r ∧
    r.1.2 < n_max := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, hqk_w, hvk_w, _⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  simp only [permInnerStepProg, mkPermRt, prBase, prW, prQuotBits, prValBits, prPermActBits,
    prOffQuot, prOffVal, prOffPermAct, pure_bind]
  by_cases hr : running = 0
  · simp only [hr, ↓reduceIte]
    exact ⟨(StepSpec.read (Nat.lt_add_of_pos_right
      (lt_of_lt_of_le (by decide) (headerWords_le_largeSpaceWhp c U V w n_max)))).bind (.pure s _),
      hcd⟩
  · simp only [hr, ↓reduceIte]
    by_cases ha : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
        s.mem curDest = 1
    · obtain ⟨_, _, hpe, hpe_lt⟩ := permEvalActDestProg_step (mode := mode) (x := curDest) henv
        (s := s)
      simp only [ha, ↓reduceIte]
      refine ⟨(StepSpec.readPackedGen_eq hw hcd (seg_add_le hseg.2.2.1) ha).bind ?_,
        hpe.clientResult_eq ▸ hpe_lt⟩
      simp only [↓reduceIte]
      exact StepSpec.bind ⟨hpe.clientState_eq, rfl, hpe.validProg⟩ <|
        (StepSpec.readPackedGen hw hcd (seg_add_le hseg.1)).bind <|
        (StepSpec.readPackedGen hw hcd (seg_add_le hseg.2.1)).bind <|
        (StepSpec.writePackedGen hw hpa_w hcd (seg_add_le hseg.2.2.1)).bind <|
        (StepSpec.writePackedGen hw hqk_w hcd (seg_add_le hseg.1)).bind <|
        (StepSpec.writePackedGen hw hvk_w hcd (seg_add_le hseg.2.1)).bind (.pure _ _)
    · simp only [ha, ↓reduceIte]
      refine ⟨(StepSpec.readPackedGen hw hcd (seg_add_le hseg.2.2.1)).bind ?_, hcd⟩
      simp only [ha, ↓reduceIte]
      exact (StepSpec.writePackedGen hw hqk_w hcd (seg_add_le hseg.1)).bind <|
        (StepSpec.writePackedGen hw hvk_w hcd (seg_add_le hseg.2.1)).bind (.pure _ _)

/-- Unconditional `iterationSafe` + `ValidProg` for `permInnerLoopProg` from any
`curDest < n_max`. -/
private theorem permInnerLoop_safe_and_valid {c U V w n_max base mode : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let prt := mkPermRt c U V w n_max base
    ∀ k st (s : Memory.State),
      st.1.2 < n_max →
      let prog := permInnerLoopProg (((prt, mode), st), k)
      iterationSafe permInnerStepProg PermInnerStepPre w (prt, mode) k st s ∧
      ((Memory.spec 0).clientResult s prog).1.2 < n_max ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro prt k st s hcd
  unfold permInnerLoopProg
  obtain ⟨hsafe, hvp, hcd'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := permInnerStepProg) (d := (prt, mode))
    (n := k) (safe := PermInnerStepPre) (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) _ => st.1.2 < n_max)
    (fun _ _ ⟨⟨running, curDest⟩, curQ, curV⟩ s hcd =>
      let ⟨hstep, hlt⟩ := permInnerStepProg_step (mode := mode) henv hcd (s := s)
      ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hcd⟩, hstep.valid, hstep.result_eq ▸ hlt⟩)
    hcd
  exact ⟨hsafe, hcd', hvp⟩

/-- Outer step of `permuteOuterLoop` at slot `idx` (`d = (((prt, mode), idx), ())`). -/
@[irreducible] private def permOuterBodyProg (d : ((PermRt × ℕ) × ℕ) × Unit) :
    Memory.Prog Unit := do
  let prt := d.1.1.1
  let idx ← pure d.1.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let nMax ← pure (prNMax prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), idx)
  if actBit = one_v then
    let ad ← permEvalActDestProg d.1
    let q0 ← readPackedGenProg (((base, offQ), (qBits, w)), idx)
    let v0 ← readPackedGenProg (((base, offV), (vBits, w)), idx)
    writePackedGenProg ((((base, offPA), (paBits, w)), idx), zero_v)
    let _ ← permInnerLoopProg (((d.1.1, ((one_v, ad.2), (q0, v0))), nMax))
    pure ()
  else
    pure ()

private theorem memoryCost_permOuterBody_pos (d : ((PermRt × ℕ) × ℕ) × Unit)
    (s : Memory.State) : 1 ≤ memoryCost (permOuterBodyProg d) s := by
  unfold permOuterBodyProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readPackedGen]; omega

private theorem realizes_permOuterBody :
    Realizes .exact permOuterBodyProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => match d with
        | (((prt, _), idx), ()) =>
          ∃ c U V w₀ n_max,
            WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
            prt = mkPermRt c U V w₀ n_max (prBase prt) ∧
            idx < n_max)
      (fun _ _ => 0) := by
  unfold permOuterBodyProg
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest,
      realizes_permInnerLoop] cases ⟨⟨⟨prt, mode⟩, idx⟩, ⟨⟩⟩
  all_goals
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt, hidx_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    try simp only [clientState_readPackedGen] at *
    first
    | exact henv.fits_const (by decide) | exact to_true_exists (pr_act_safe henv idx hidx_lt)
    | exact to_true_exists (henv.quot_safe hidx_lt) | exact to_true_exists (henv.val_safe hidx_lt)
    | (obtain ⟨_, _, hpe, hlt_pe⟩ :=
         permEvalActDestProg_step (mode := mode) (x := idx) henv (s := s)
       exact (permInnerLoop_safe_and_valid henv n_max _ _ (hpe.clientResult_eq ▸ hlt_pe)).1)

/-- Complete in-place `permuteByTarget` in `Memory.Prog` (`d = (prt, mode)`). -/
@[irreducible] def permuteByTargetProg (d : PermRt × ℕ) : Memory.Prog Unit := do
  let nMax ← pure (prNMax d.1)
  forRangeFoldProg permInitActBodyProg d nMax ()
  forRangeFoldProg permOuterBodyProg d nMax ()

theorem realizes_permuteByTarget :
    Realizes .exact permuteByTargetProg
      (WordEncoding.encode (α := PermRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PermRtEnvGen w d.1)
      (fun _ _ => 0) := by
  unfold permuteByTargetProg
  realize [realizes_forRangeFoldProg realizes_permInitActBody memoryCost_permInitActBody_pos,
    realizes_forRangeFoldProg realizes_permOuterBody memoryCost_permOuterBody_pos] cases ⟨prt, mode⟩
  all_goals
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt⟩ := h
    obtain rfl := henv.2.2.1
    rw [heq_prt]
    exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
      ⟨⟨c, U, V, w, n_max, henv, rfl, hk⟩, trivial⟩

section PermuteSpec

private def PermTripleMem (base c U V w n_max bound : ℕ) (act : ℕ → Bool) (qArr vArr : ℕ → ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  (∀ i < bound,
    readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem i =
      if act i then 1 else 0) ∧
  (∀ i < n_max,
    readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem i = qArr i ∧
    qArr i < 2 ^ quotBitsWhp U n_max) ∧
  (∀ i < n_max,
    readPacked (base + offValWhp c U w n_max) (valBits V) w mem i = vArr i ∧
    vArr i < 2 ^ valBits V) ∧
  (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
    mem a = mem₀ a)

private theorem PermTripleMem.writeAct {base c U V w n_max bound bound' idx : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max) (b : Bool)
    (hbd : ∀ i < bound', i < bound ∨ i = idx)
    (htm : PermTripleMem base c U V w n_max bound act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max bound' (Function.update act idx b) qArr vArr mem₀
      (writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem idx
        (if b then 1 else 0)) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  have hbv : (if b then 1 else 0) < 2 ^ (12 * logLogFactor n_max + 4) := by cases b <;> simp
  exact ⟨fun i hi => by
      rcases eq_or_ne i idx with rfl | hne
      · simpa only [Function.update_self] using readPacked_writePacked_self _ _ _ _ _ hbv
      · simpa only [Function.update_of_ne hne] using
          (readPacked_writePacked_of_ne hw _ hne _).trans (htm.1 i ((hbd i hi).resolve_right hne)),
    fun i hi => ⟨(readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))).trans
      (htm.2.1 i hi).1, (htm.2.1 i hi).2⟩,
    fun i hi => ⟨(readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))).trans
      (htm.2.2.1 i hi).1, (htm.2.2.1 i hi).2⟩,
    fun a ha => (writePacked_outside hw _ hidx _ (by omega)).trans (htm.2.2.2 a ha)⟩

private theorem PermTripleMem.writeQuot {base c U V w n_max bound idx qv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hqv : qv < 2 ^ quotBitsWhp U n_max)
    (htm : PermTripleMem base c U V w n_max bound act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max bound act (Function.update qArr idx qv) vArr mem₀
      (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem idx qv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  exact ⟨fun i hi =>
      (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans (htm.1 i hi),
    fun i hi => ⟨readPacked_writePacked_update hw hqv (htm.2.1 i hi).1,
      by rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.1 i hi).2]⟩,
    fun i hi => ⟨(readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans
      (htm.2.2.1 i hi).1, (htm.2.2.1 i hi).2⟩,
    fun a ha => (writePacked_outside hw _ hidx _ (by omega)).trans (htm.2.2.2 a ha)⟩

private theorem PermTripleMem.writeVal {base c U V w n_max bound idx vv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hvv : vv < 2 ^ valBits V)
    (htm : PermTripleMem base c U V w n_max bound act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max bound act qArr (Function.update vArr idx vv) mem₀
      (writePacked (base + offValWhp c U w n_max) (valBits V) w mem idx vv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  exact ⟨fun i hi =>
      (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans (htm.1 i hi),
    fun i hi => ⟨(readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))).trans
      (htm.2.1 i hi).1, (htm.2.1 i hi).2⟩,
    fun i hi => ⟨readPacked_writePacked_update hw hvv (htm.2.2.1 i hi).1,
      by rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.2.1 i hi).2]⟩,
    fun a ha => (writePacked_outside hw _ hidx _ (by omega)).trans (htm.2.2.2 a ha)⟩

private theorem permInitActLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₀.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s₀.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
        (if act₀ x then 1 else 0)) :
    let prog := forRangeFoldProg permInitActBodyProg (mkPermRt c U V w n_max base, mode) n_max ()
    let s' := (Memory.spec 0).clientState s₀ prog
    PermTripleMem base c U V w n_max n_max (fun i => decide (i < n_max) && act₀ i) qArr vArr s₀.mem
      s'.mem ∧
    s'.frontier = s₀.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s₀ prog := by
  have hw := henv.2.1
  have hpa_w := (perm_bounds henv).2.2.2.2.2.1
  have hpa_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1
  obtain ⟨-, hvp, htm, hfr⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := permInitActBodyProg) (env := (mkPermRt c U V w n_max base, mode))
    (n := n_max) (init := ()) (s := s₀)
    (fun k _ t => PermTripleMem base c U V w n_max k act₀ qArr vArr s₀.mem t.mem ∧
      t.frontier = s₀.frontier)
    ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), hq, hv, fun _ _ => rfl⟩, rfl⟩
    fun k hk _ t ⟨htm, hfr⟩ => by
      obtain ⟨r_pe, _, hpe, _⟩ := permEvalActDestProg_step (mode := mode) (x := k) henv (s := t)
      have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (permInitActBodyProg (((mkPermRt c U V w n_max base, mode), k), ()))
          ⟨writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
            t.mem k (if act₀ k then 1 else 0), t.frontier⟩ () := by
        simp only [permInitActBodyProg, mkPermRt, prBase, prOffPermAct, prPermActBits, prW,
          pure_bind]
        refine StepSpec.bind ⟨hpe.clientState_eq, hpe.clientResult_eq, hpe.validProg⟩ ?_
        rw [(congrArg Prod.fst hpe.clientResult_eq.symm).trans (heval k hk t htm.2.2.2)]
        exact StepSpec.writePackedGen hw hpa_w hk hpa_b
      rw [hstep.state_eq]
      exact ⟨trivial, hstep.valid, by
        simpa only [Function.update_eq_self] using
          htm.writeAct hw hk (act₀ k) (fun _ h => by omega), hfr⟩
  exact ⟨⟨fun i hi => by simpa [hi] using htm.1 i hi, htm.2.1, htm.2.2.1, htm.2.2.2⟩, hfr, hvp⟩

/-- The words `((running, curDest), (curQ, curV))` that `permInnerStepProg` carries for a chain
state. -/
private def permChainWord : PermChainState → (ℕ × ℕ) × (ℕ × ℕ)
  | (running, curDest, curQ, curV, _) => ((if running then 1 else 0, curDest), (curQ, curV))

/-- Invariant of the chain loop: the packed arrays hold the state's `(act, q, v)`, every active
slot is an initially active slot below `n_max`, and the carried slot and pair fit their fields. -/
private def PermChainInv (base c U V w n_max : ℕ) (act₀ : ℕ → Bool) (mem₀ mem : ℕ → ℕ)
    (st : PermChainState) : Prop :=
  let (_, curDest, curQ, curV, act, q, v) := st
  PermTripleMem base c U V w n_max n_max act q v mem₀ mem ∧
  (∀ i, act i = true → i < n_max ∧ act₀ i = true) ∧
  curDest < n_max ∧ curQ < 2 ^ quotBitsWhp U n_max ∧ curV < 2 ^ valBits V

/-- One step of `permInnerStepProg` performs `permuteInnerStep` on the packed arrays. -/
private theorem permInnerStep_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let p := permInnerStepProg ((mkPermRt c U V w n_max base, mode), permChainWord st)
    (Memory.spec 0).clientResult s p = permChainWord (permuteInnerStep dest st) ∧
    PermChainInv base c U V w n_max act₀ s₀.mem ((Memory.spec 0).clientState s p).mem
      (permuteInnerStep dest st) ∧
    ((Memory.spec 0).clientState s p).frontier = s.frontier := by
  intro p
  obtain ⟨running, curDest, curQ, curV, act, q, v⟩ := st
  obtain ⟨htm, hinv, hcd, hcq, hcv⟩ := hst
  have hw := henv.2.1
  obtain ⟨hstep, _⟩ := permInnerStepProg_step (mode := mode)
    (running := if running then 1 else 0) (curQ := curQ) (curV := curV) henv hcd (s := s)
  dsimp only [p, permChainWord]
  rw [hstep.state_eq, hstep.result_eq]
  cases running with
  | false => exact ⟨rfl, ⟨htm, hinv, hcd, hcq, hcv⟩, rfl⟩
  | true =>
    have hpa := htm.1 curDest hcd
    cases ha : act curDest with
    | true =>
      obtain ⟨had2_eq, hdest_lt⟩ := heval curDest hcd s htm.2.2.2 (hinv curDest ha).2
      simp only [Nat.one_ne_zero, hpa, ha, ↓reduceIte, had2_eq, (htm.2.1 curDest hcd).1,
        (htm.2.2.1 curDest hcd).1, permuteInnerStep, Bool.not_true, Bool.false_eq_true,
        true_and, and_true]
      exact ⟨((htm.writeAct hw hcd false fun _ h => Or.inl h).writeQuot hw hcd hcq).writeVal hw
          hcd hcv,
        fun i hi => by rcases eq_or_ne i curDest with rfl | hne <;> simp_all,
        hdest_lt, (htm.2.1 curDest hcd).2, (htm.2.2.1 curDest hcd).2⟩
    | false =>
      simp only [Nat.one_ne_zero, hpa, ha, Bool.false_eq_true, Nat.zero_ne_one, ↓reduceIte,
        permuteInnerStep, Bool.not_true, true_and, and_true]
      exact ⟨(htm.writeQuot hw hcd hcq).writeVal hw hcd hcv, hinv, hcd, hcq, hcv⟩

/-- `k` steps of `permInnerLoopProg` perform `permuteInnerLoop dest k` on the packed arrays. -/
private theorem permInnerLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (k : ℕ) (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let s' := (Memory.spec 0).clientState s
      (permInnerLoopProg (((mkPermRt c U V w n_max base, mode), permChainWord st), k))
    PermChainInv base c U V w n_max act₀ s₀.mem s'.mem (permuteInnerLoop dest k st) ∧
    s'.frontier = s.frontier := by
  unfold permInnerLoopProg
  induction k generalizing st s with
  | zero => exact ⟨hst, rfl⟩
  | succ k ih =>
    obtain ⟨hr, hinv', hfr'⟩ := permInnerStep_spec (mode := mode) henv heval st s hst
    dsimp only [iterate, permuteInnerLoop]
    simpa only [clientState_bind, hr, hfr'] using ih _ _ hinv'

private theorem permOuterLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
    ∀ s₁ : Memory.State,
      PermTripleMem base c U V w n_max n_max actInit qArr vArr s₀.mem s₁.mem →
      (∀ i, actInit i = true → i < n_max ∧ act₀ i = true) →
      let prog := forRangeFoldProg permOuterBodyProg (prt, mode) n_max ()
      let s' := (Memory.spec 0).clientState s₁ prog
      let fin := permuteOuterLoop n_max dest n_max (actInit, qArr, vArr)
      PermTripleMem base c U V w n_max n_max fin.1 fin.2.1 fin.2.2 s₀.mem s'.mem ∧
      (∀ i, fin.1 i = true → i < n_max ∧ act₀ i = true) ∧
      s'.frontier = s₁.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s₁ prog := by
  intro prt actInit s₁ htm₁ hinv₁
  have hw := henv.2.1
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  let F := base + largeSpaceWhp c U V w n_max
  obtain ⟨-, hvp, htm', hinv', hfr'⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := F)
    (body := permOuterBodyProg) (env := (prt, mode)) (n := n_max) (init := ()) (s := s₁)
    (fun k _ t => let cur := permuteOuterLoop n_max dest k (actInit, qArr, vArr)
      PermTripleMem base c U V w n_max n_max cur.1 cur.2.1 cur.2.2 s₀.mem t.mem ∧
      (∀ i, cur.1 i = true → i < n_max ∧ act₀ i = true) ∧ t.frontier = s₁.frontier)
    ⟨htm₁, hinv₁, rfl⟩ fun k₀ hk_lt _ s ⟨htm, hinv, hfr⟩ => by
      rcases hcur : permuteOuterLoop n_max dest k₀ (actInit, qArr, vArr) with ⟨act, q, v⟩
      rw [hcur] at htm hinv
      have hs_act := StepSpec.readPackedGen_eq (w := w) (F := F) (s := s) hw hk_lt
        (seg_add_le hseg.2.2.1) (htm.1 k₀ hk_lt)
      cases ha : act k₀ with
      | true =>
        obtain ⟨had2_eq, hdest_lt⟩ := heval k₀ hk_lt s htm.2.2.2 (hinv k₀ ha).2
        obtain ⟨r_pe, _, hpe, _⟩ := permEvalActDestProg_step (mode := mode) (x := k₀) henv (s := s)
        set s_clr : Memory.State := ⟨writePacked (base + offPermAct c U V w n_max)
          (12 * logLogFactor n_max + 4) w s.mem k₀ 0, s.frontier⟩
        obtain ⟨⟨htm_in, hinv_in, -⟩, hf_in⟩ := permInnerLoop_spec (mode := mode) henv heval n_max
          (true, dest k₀, q k₀, v k₀, Function.update act k₀ false, q, v) s_clr
          ⟨htm.writeAct hw hk_lt false fun _ h => Or.inl h,
            fun i hi => by rcases eq_or_ne i k₀ with rfl | hne <;> simp_all,
            hdest_lt, (htm.2.1 k₀ hk_lt).2, (htm.2.2.1 k₀ hk_lt).2⟩
        set inP := permInnerLoopProg (((prt, mode), ((1, dest k₀), (q k₀, v k₀))), n_max)
        have hstep : StepSpec w F s (permOuterBodyProg (((prt, mode), k₀), ()))
            ((Memory.spec 0).clientState s_clr inP) () := by
          simp only [permOuterBodyProg, prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits,
            prPermActBits, prOffQuot, prOffVal, prOffPermAct, pure_bind]
          refine hs_act.bind ?_
          simp only [ha, ↓reduceIte]
          refine StepSpec.bind ⟨hpe.clientState_eq, hpe.clientResult_eq, hpe.validProg⟩ <|
            (StepSpec.readPackedGen_eq hw hk_lt (seg_add_le hseg.1) (htm.2.1 k₀ hk_lt).1).bind <|
            (StepSpec.readPackedGen_eq hw hk_lt (seg_add_le hseg.2.1)
              (htm.2.2.1 k₀ hk_lt).1).bind <|
            (StepSpec.writePackedGen hw (perm_bounds henv).2.2.2.2.2.1 hk_lt
              (seg_add_le hseg.2.2.1)).bind ?_
          rw [(congrArg Prod.snd hpe.clientResult_eq.symm).trans had2_eq]
          exact StepSpec.bind ⟨rfl, rfl,
            (permInnerLoop_safe_and_valid (mode := mode) henv n_max _ s_clr hdest_lt).2.2⟩
            (.pure _ _)
        rw [hstep.state_eq]
        dsimp only [permuteOuterLoop]
        simpa only [permuteOuterStep, hcur, ha, ↓reduceIte] using
          ⟨trivial, hstep.valid, htm_in, hinv_in, hf_in.trans hfr⟩
      | false =>
        have hstep : StepSpec w F s (permOuterBodyProg (((prt, mode), k₀), ())) s () := by
          simp only [permOuterBodyProg, prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits,
            prPermActBits, prOffQuot, prOffVal, prOffPermAct, pure_bind]
          refine hs_act.bind ?_
          simpa only [ha, Bool.false_eq_true, Nat.zero_ne_one, ↓reduceIte] using StepSpec.pure s ()
        rw [hstep.state_eq]
        dsimp only [permuteOuterLoop]
        simpa only [permuteOuterStep, hcur, ha, Bool.false_eq_true, ↓reduceIte]
          using ⟨trivial, hstep.valid, htm, hinv, hfr⟩
  exact ⟨htm', hinv', hfr', hvp⟩

/-- Exact memory specification of `permuteByTargetProg`: rearranges `offQuotWhp` and `offValWhp`
according to `permuteByTarget n_max dest act₀ qArr vArr` while leaving all memory words outside
`[base + offQuotWhp c w n_max, base + offLocState c U V w n_max)` unchanged. -/
theorem permuteByTargetProg_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
          (if act₀ x then 1 else 0) ∧
      (act₀ x = true →
        ((Memory.spec 0).clientResult s'
          (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
        dest x < n_max)) :
    let prog := permuteByTargetProg (mkPermRt c U V w n_max base, mode)
    let s' := (Memory.spec 0).clientState s prog
    let pv := permuteByTarget n_max dest act₀ qArr vArr
    (∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = pv.1 i ∧
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = pv.2 i) ∧
    (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
      s'.mem a = s.mem a) ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨htm1, hia_f, hia_vp⟩ := permInitActLoop_spec (mode := mode) henv hq hv
    fun x hx s' hout => (heval x hx s' hout).1
  obtain ⟨hol_tm, _, hol_f, hol_vp⟩ := permOuterLoop_spec (mode := mode) (qArr := qArr)
    (vArr := vArr) henv (fun x hx s' hout ha0 => (heval x hx s' hout).2 ha0) _ htm1
    fun i hi => by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hi
  have hrun := StepSpec.bind ⟨rfl, rfl, hia_vp⟩ ⟨rfl, rfl, hol_vp⟩
  simp only [permuteByTargetProg, show prNMax (mkPermRt c U V w n_max base) = n_max from rfl,
    pure_bind, hrun.state_eq]
  exact ⟨fun i hi => ⟨(hol_tm.2.1 i hi).1, (hol_tm.2.2.1 i hi).1⟩, hol_tm.2.2.2,
    hol_f.trans hia_f, hrun.valid⟩

end PermuteSpec


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
