/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace

/-!
# Recursive Hopcroft–Paul–Valiant Word-RAM evaluator: soundness, completeness, and space budget

Constructive recursive `HPV-RAM` simulation on canonical `Cslib.WordRAM.Program B r` executions for
any basis `B : Cslib.WordRAM.Basis`. Lowering `evalHPV` to a native `Turing.MultiTapeTM` space
simulation (`RAMTIME B enc t ⊆ DSPACE enc t`) is formalized in `WordRAMHPV.Simulation`.

## Main definitions

* `Cslib.WordRAM.HPV.EvalRet`, `Cslib.WordRAM.HPV.OracleLayer`, `Cslib.WordRAM.HPV.ancFree`:
  return record, ancestor oracle stack, and committed stack budget.
* `Cslib.WordRAM.HPV.evalBase`, `Cslib.WordRAM.HPV.evalHPV`, `Cslib.WordRAM.HPV.oracleHPV`,
  `Cslib.WordRAM.HPV.OracleExact`: Base Mode, recursive evaluator, ancestor oracle, and exactness.

## Main results

* `Cslib.WordRAM.HPV.evalHPV_eq`, `Cslib.WordRAM.HPV.oracleHPV_c2`: fuel-free unfolding equations
  for `evalHPV` and Case 2 layers of `oracleHPV`.
* `Cslib.WordRAM.HPV.evalHPV_sound`, `Cslib.WordRAM.HPV.evalHPV_complete`: unconditional soundness
  with `targetA`-independence and completeness from `hpvPhi`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM

/-! ### Return record, oracle stack, and bounded search -/

/-- Return record of an interval evaluation `(ok, wroteTarget, valTarget, endCPU)`. -/
structure EvalRet (r : ℕ) where
  /-- Whether the interval evaluation succeeded. -/ ok : Bool
  /-- Whether `targetA` was written during the interval. -/ wrote : Bool
  /-- Last value written to `targetA` if `wrote = true`. -/ val : ℕ
  /-- CPU state at the end of the interval. -/ endCPU : CPUState r
  deriving Inhabited

/-- Canonical failing return value. -/
@[expose] def EvalRet.fail {r : ℕ} : EvalRet r := ⟨false, false, 0, .faulted⟩

/-- `EvalRet.fail` has `ok = false`. -/
@[simp]
theorem EvalRet.fail_ok {r : ℕ} : (EvalRet.fail (r := r)).ok = false := rfl

/-- `EvalRet.fail` has `wrote = false`. -/
@[simp]
theorem EvalRet.fail_wrote {r : ℕ} : (EvalRet.fail (r := r)).wrote = false := rfl

/-- `EvalRet.fail` has `val = 0`. -/
@[simp]
theorem EvalRet.fail_val {r : ℕ} : (EvalRet.fail (r := r)).val = 0 := rfl

/-- `EvalRet.fail` has `endCPU = .faulted`. -/
@[simp]
theorem EvalRet.fail_endCPU {r : ℕ} : (EvalRet.fail (r := r)).endCPU = .faulted := rfl

/-- An ancestor oracle layer stored on the call stack (`C1` table or `C2` split). -/
inductive OracleLayer (r : ℕ) where
  | c1 (hi V M code : ℕ) (midWrite : WriteInfo)
  | c2 (L tMid B1 : ℕ) (σL : CPUState r) (midWrite : WriteInfo)

/-- Total reserved `B₁` budget across all ancestor `C2` layers in `env`. -/
@[expose] def ancFree {r : ℕ} : List (OracleLayer r) → ℕ
  | [] => 0
  | .c1 _ _ _ _ _ :: rest => ancFree rest
  | .c2 _ _ B1 _ _ :: rest => B1 + ancFree rest

/-- `ancFree` on the empty oracle stack is `0`. -/
@[simp]
theorem ancFree_nil {r : ℕ} : ancFree ([] : List (OracleLayer r)) = 0 := rfl

/-- `ancFree` ignores a Case 1 cross-load table layer. -/
@[simp]
theorem ancFree_cons_c1 {r : ℕ} (hi V M code : ℕ) (mw : WriteInfo)
    (rest : List (OracleLayer r)) :
    ancFree (.c1 hi V M code mw :: rest) = ancFree rest := rfl

/-- `ancFree` adds `B1` for a Case 2 split layer. -/
@[simp]
theorem ancFree_cons_c2 {r : ℕ} (L tMid B1 : ℕ) (σL : CPUState r) (mw : WriteInfo)
    (rest : List (OracleLayer r)) :
    ancFree (.c2 L tMid B1 σL mw :: rest) = B1 + ancFree rest := rfl

/-- Signature of a recursive interval sub-evaluator over `r` registers. -/
abbrev EvalFn (r : ℕ) := List (OracleLayer r) → ℕ → ℕ → ℕ → ℕ → CPUState r → EvalRet r

/-- Bounded search returning the first `i < n` with `(f i).ok = true`, else `EvalRet.fail`. -/
@[expose] def firstOk {r : ℕ} : ℕ → (ℕ → EvalRet r) → EvalRet r
  | 0, _ => EvalRet.fail
  | n + 1, f => let res := firstOk n f; if res.ok then res else f n

/-- `firstOk 0 f` is `EvalRet.fail`. -/
@[simp]
theorem firstOk_zero {r : ℕ} (f : ℕ → EvalRet r) : firstOk 0 f = EvalRet.fail := rfl

private theorem firstOk_congr {r n : ℕ} {f g : ℕ → EvalRet r} (h : ∀ i < n, f i = g i) :
    firstOk n f = firstOk n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [firstOk, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

/-- If `firstOk n f` succeeds, it returns `f i` for some `i < n` with `(f i).ok = true`. -/
theorem firstOk_spec {r n : ℕ} {f : ℕ → EvalRet r} (h : (firstOk n f).ok = true) :
    ∃ i < n, firstOk n f = f i ∧ (f i).ok = true := by
  induction n with
  | zero => simp [firstOk, EvalRet.fail] at h
  | succ n ih =>
    simp only [firstOk] at h ⊢
    split_ifs at h ⊢ with hr
    · obtain ⟨i, hi, e, o⟩ := ih hr
      exact ⟨i, by omega, e, o⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl, h⟩

/-- If `(f i).ok = true` for some `i < n`, then `(firstOk n f).ok = true`. -/
theorem firstOk_ok_of_mem {r n i : ℕ} {f : ℕ → EvalRet r} (hi : i < n) (h : (f i).ok = true) :
    (firstOk n f).ok = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [firstOk]
    split_ifs with hr
    · exact hr
    · exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ h) (fun l => absurd (ih l) hr)

private lemma ok_ite_fail {r : ℕ} {P : Prop} [Decidable P] {e : EvalRet r}
    (h : (if P then EvalRet.fail else e).ok = true) :
    ¬ P ∧ (if P then EvalRet.fail else e) = e ∧ e.ok = true := by
  split_ifs at h with hP
  · simp [EvalRet.fail] at h
  · exact ⟨hP, ite_eq_right hP, h⟩

private lemma ok_split_search {r n m : ℕ} {α : Type*} {P : ℕ → Prop} [∀ i, Decidable (P i)]
    {o : ℕ → ℕ → Option α} {f : ℕ → ℕ → α → EvalRet r}
    (h : (firstOk n fun i => if P i then EvalRet.fail else
      firstOk m fun j => (o i j).elim EvalRet.fail (f i j)).ok = true) :
    ∃ i < n, ¬ P i ∧ ∃ j < m, ∃ a, o i j = some a ∧
      (firstOk n fun i => if P i then EvalRet.fail else
        firstOk m fun j => (o i j).elim EvalRet.fail (f i j)) = f i j a ∧ (f i j a).ok = true := by
  obtain ⟨i, hi, h1, hok⟩ := firstOk_spec h
  obtain ⟨hP, h2, hok⟩ := ok_ite_fail hok
  obtain ⟨j, hj, h3, hok⟩ := firstOk_spec hok
  cases ha : o i j with
  | none => simp [ha] at hok
  | some a =>
    exact ⟨i, hi, hP, j, hj, a, ha, h1.trans (h2.trans (h3.trans (by simp [ha]))),
      by simpa [ha] using hok⟩

/-- Bounded universal Boolean check over `i < n`. -/
@[expose] def allOk : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allOk n f && f n

/-- `allOk 0 f` is `true`. -/
@[simp]
theorem allOk_zero (f : ℕ → Bool) : allOk 0 f = true := rfl

/-- Step unfolding of `allOk (n + 1) f`. -/
@[simp]
theorem allOk_succ (n : ℕ) (f : ℕ → Bool) : allOk (n + 1) f = (allOk n f && f n) := rfl

private theorem allOk_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    allOk n f = allOk n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allOk, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

/-- `allOk n f = true` iff `f i = true` for every `i < n`. -/
theorem allOk_eq_true_iff {n : ℕ} {f : ℕ → Bool} : allOk n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allOk]
  | succ n ih =>
    simp only [allOk, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ i hi => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ h2) (h1 i),
      fun h => ⟨fun i hi => h i (by omega), h n (Nat.lt_succ_self n)⟩⟩

/-! ### Interval write summary and Base Mode -/

section Base
variable {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)

/-- Exact write summary `(wrote, lastVal)` to address `a` over `steps` steps from `(σ₀, mem₀)`. -/
def intervalWrite (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | n + 1 =>
    let wr := stepWriteAt p w (execTrace p w σ₀ mem₀) n
    if wr.hasWrite && decide (wr.addr = a) then (true, wr.val) else intervalWrite σ₀ mem₀ a n

/-- `intervalWrite` tracks whether address `a` was written in the first `n` steps and agrees with
the resulting memory value `(execTrace p w σ₀ mem₀ n).2 a`. -/
theorem intervalWrite_spec (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a n : ℕ) :
    let iw := intervalWrite p w σ₀ mem₀ a n
    (iw.1 = true ↔ ∃ j < n, writesTo p w (execTrace p w σ₀ mem₀) j a) ∧
    (execTrace p w σ₀ mem₀ n).2 a = if iw.1 then iw.2 else mem₀ a := by
  induction n with
  | zero => simp [intervalWrite, execTrace]
  | succ n ih =>
    obtain ⟨ih_iff, ih_mem⟩ := ih
    dsimp only [intervalWrite]
    set wr := stepWriteAt p w (execTrace p w σ₀ mem₀) n
    have hms := execTrace_mem_succ p w σ₀ mem₀ n a
    by_cases hw : wr.hasWrite = true ∧ wr.addr = a
    · simp only [hw.1, hw.2, decide_true, Bool.and_self, ↓reduceIte, hms, wr, Function.update_self]
      exact ⟨⟨fun _ => ⟨n, Nat.lt_succ_self n, hw⟩, fun _ => trivial⟩, trivial⟩
    · rw [ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hw)]
      refine ⟨⟨fun h => let ⟨j, hj, hjw⟩ := ih_iff.mp h; ⟨j, by omega, hjw⟩, fun ⟨j, hj, hjw⟩ =>
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt => ih_iff.mpr ⟨j, hlt, hjw⟩)
          (fun heq => absurd (by simpa only [writesTo, heq] using hjw) hw)⟩, ?_⟩
      rw [hms]
      by_cases h1 : wr.hasWrite = true
      · rw [ite_eq_left h1, Function.update_of_ne fun heq => hw ⟨h1, heq.symm⟩, ih_mem]
      · rw [ite_eq_right h1, ih_mem]

/-- Concatenation law for `intervalWrite` over `n₁ + n₂` steps. -/
theorem intervalWrite_add (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a n₁ n₂ : ℕ) :
    let mid := execTrace p w σ₀ mem₀ n₁
    let iw1 := intervalWrite p w σ₀ mem₀ a n₁
    let iw2 := intervalWrite p w mid.1 mid.2 a n₂
    intervalWrite p w σ₀ mem₀ a (n₁ + n₂) = if iw2.1 then iw2 else iw1 := by
  induction n₂ with
  | zero => simp [intervalWrite]
  | succ n₂ ih =>
    rw [← Nat.add_assoc]
    dsimp only [intervalWrite] at ih ⊢
    have hwr : stepWriteAt p w (execTrace p w σ₀ mem₀) (n₁ + n₂) =
        stepWriteAt p w (execTrace p w (execTrace p w σ₀ mem₀ n₁).1
          (execTrace p w σ₀ mem₀ n₁).2) n₂ := by simp only [stepWriteAt, execTrace_add]
    rw [hwr]
    split_ifs <;> simp_all

private lemma wrote_iff_of_intervalWrite {σ₀ : CPUState r} {mem₀ : ℕ → ℕ} {a n : ℕ}
    {res : EvalRet r} (h : (res.wrote, res.val) = intervalWrite p w σ₀ mem₀ a n) :
    res.wrote = true ↔ ∃ j < n, writesTo p w (execTrace p w σ₀ mem₀) j a := by
  rw [show res.wrote = (intervalWrite p w σ₀ mem₀ a n).1 from congrArg Prod.fst h]
  exact (intervalWrite_spec p w σ₀ mem₀ a n).1

private lemma not_writesTo_of_wrote_false {σ₀ : CPUState r} {mem₀ : ℕ → ℕ} {a n : ℕ}
    {res : EvalRet r} (h : (res.wrote, res.val) = intervalWrite p w σ₀ mem₀ a n)
    (hw : res.wrote = false) :
    ∀ j < n, ¬ writesTo p w (execTrace p w σ₀ mem₀) j a := fun j hj hwj =>
  Bool.false_ne_true (hw.symm.trans ((wrote_iff_of_intervalWrite p w h).mpr ⟨j, hj, hwj⟩))

/-- Direct `n`-step simulation starting at timestamp `L` using external oracle `ora`. -/
@[expose] def runWithOracle (ora : ℕ → ℕ → ℕ) (L targetA : ℕ) (σL : CPUState r) : ℕ → EvalRet r
  | 0 => if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
  | n + 1 =>
    let prev := runWithOracle ora L targetA σL n
    if !prev.ok then EvalRet.fail
    else
      let lv := match stepQuery p prev.endCPU with | some a => ora (L + n) a | none => 0
      let (σ', wr) := stepAdvance p w prev.endCPU lv
      if σ'.isFaulted then EvalRet.fail
      else if wr.hasWrite && decide (wr.addr = targetA) then ⟨true, true, wr.val, σ'⟩
      else ⟨true, prev.wrote, prev.val, σ'⟩

/-- Single-step no-internal-RAW check at offset `d` in Base Mode. -/
@[expose] def baseStepOk (ora : ℕ → ℕ → ℕ) (L : ℕ) (σL : CPUState r) (d : ℕ) : Bool :=
  let rcur := runWithOracle p w ora L 0 σL d
  rcur.ok && match stepQuery p rcur.endCPU with
    | some a => let rchk := runWithOracle p w ora L a σL d; rchk.ok && !rchk.wrote
    | none => true

/-- Base Mode on `[L, R)`: verifies zero internal RAW loads via `runWithOracle` re-scans. -/
@[expose] def evalBase (ora : ℕ → ℕ → ℕ) (L R targetA : ℕ) (σL : CPUState r) : EvalRet r :=
  if allOk (R - L) (baseStepOk p w ora L σL) then runWithOracle p w ora L targetA σL (R - L)
  else EvalRet.fail

private lemma hasInternalRaw_iff_of_query {tr : ℕ → CPUState r × (ℕ → ℕ)} {k a : ℕ}
    (hq : stepQuery p (tr k).1 = some a) :
    hasInternalRaw p w tr 0 k ↔ ∃ j < k, writesTo p w tr j a := by
  simp [hasInternalRaw, hq]

private lemma runWithOracle_spec (ora : ℕ → ℕ → ℕ) (L targetA : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) :
    ∀ n, (∀ j < n, ¬ hasInternalRaw p w (execTrace p w σL memL) 0 j) →
      (∀ j < n, ∀ a, stepQuery p (execTrace p w σL memL j).1 = some a →
        (∀ j' < j, ¬ writesTo p w (execTrace p w σL memL) j' a) → ora (L + j) a = memL a) →
      let tr := execTrace p w σL memL
      let res := runWithOracle p w ora L targetA σL n
      (res.ok = true ↔ ∀ j ≤ n, (tr j).1.isFaulted = false) ∧
      (res.ok = true →
        res.endCPU = (tr n).1 ∧ (res.wrote, res.val) = intervalWrite p w σL memL targetA n) := by
  set tr := execTrace p w σL memL
  intro n
  induction n with
  | zero =>
    intro _ _
    cases h : σL.isFaulted <;> simp [runWithOracle, intervalWrite, tr, execTrace, h]
  | succ n ih =>
    intro hraw hora
    obtain ⟨ih_ok, ih_eq⟩ := ih (fun j hj => hraw j (by omega)) (fun j hj => hora j (by omega))
    dsimp only [runWithOracle]
    cases hpok : (runWithOracle p w ora L targetA σL n).ok
    · simp only [Bool.not_false, ↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff,
        false_implies, and_true]
      exact fun hnf => Bool.false_ne_true (hpok ▸ ih_ok.mpr fun j hj => hnf j (by omega))
    obtain ⟨hend, hiw⟩ := ih_eq hpok
    have hnf_n := ih_ok.mp hpok
    have hlv : (match stepQuery p (runWithOracle p w ora L targetA σL n).endCPU with
        | some a => ora (L + n) a | none => 0) =
        (match stepQuery p (tr n).1 with | some a => (tr n).2 a | none => 0) := by
      rw [hend]
      cases hq : stepQuery p (tr n).1 with
      | none => rfl
      | some a =>
        dsimp only
        have hnw : ∀ j' < n, ¬ writesTo p w tr j' a := by
          simpa only [hasInternalRaw_iff_of_query p w hq, not_exists, not_and] using
            hraw n (Nat.lt_succ_self n)
        have ⟨hiff, hmem⟩ := intervalWrite_spec p w σL memL a n
        rw [hora n (Nat.lt_succ_self n) a hq hnw, hmem]
        simp [Bool.eq_false_iff.mpr fun h => let ⟨j', hj', hw'⟩ := hiff.mp h; hnw j' hj' hw']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hlv, hend]
    cases hres : stepAdvance p w (tr n).1
        (match stepQuery p (tr n).1 with | some a => (tr n).2 a | none => 0) with | mk σ' wr =>
    have hcpu : σ' = (tr (n + 1)).1 := (congrArg Prod.fst hres).symm
    have hwr : wr = stepWriteAt p w tr n := (congrArg Prod.snd hres).symm
    dsimp only
    cases hst : σ'.isFaulted
    · have hnf1 : ∀ j ≤ n + 1, (execTrace p w σL memL j).1.isFaulted = false := fun j hj =>
        (eq_or_lt_of_le hj).elim (fun h => h ▸ hcpu ▸ hst) (fun hlt => hnf_n j (by omega))
      simp only [Bool.false_eq_true, ↓reduceIte, intervalWrite, tr, ← hwr]
      split_ifs <;> simpa [hcpu, hiw, tr] using hnf1
    · simp only [↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff, false_implies, and_true]
      exact fun hnf => Bool.false_ne_true.symm (hst ▸ hcpu ▸ hnf (n + 1) le_rfl)

/-- Exact characterization of `evalBase` requiring oracle exactness only on external loads. -/
theorem evalBase_spec (ora : ℕ → ℕ → ℕ) (L R targetA : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : ∀ d < R - L, ∀ a, stepQuery p (execTrace p w σL memL d).1 = some a →
      (∀ j < d, ¬ writesTo p w (execTrace p w σL memL) j a) → ora (L + d) a = memL a) :
    let tr := execTrace p w σL memL
    let res := evalBase p w ora L R targetA σL
    (res.ok = true ↔
      (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ ∀ j < R - L, ¬ hasInternalRaw p w tr 0 j) ∧
    (res.ok = true →
      res.endCPU = (tr (R - L)).1 ∧
      (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L)) := by
  set tr := execTrace p w σL memL
  have hstep : ∀ D ≤ R - L, allOk D (baseStepOk p w ora L σL) = true ↔
      ∀ d < D, (tr d).1.isFaulted = false ∧ ¬ hasInternalRaw p w tr 0 d := by
    intro D
    induction D with
    | zero => exact fun _ => by simp
    | succ D ih =>
      intro hD
      simp only [allOk_succ, Bool.and_eq_true, ih (by omega), baseStepOk, Nat.forall_lt_succ_right]
      refine and_congr_right fun hprev => ?_
      have hrun a := runWithOracle_spec p w ora L a σL memL D
        (fun j hj => (hprev j hj).2) (fun j hj => hora j (by omega))
      have hok0_iff : (runWithOracle p w ora L 0 σL D).ok = true ↔ (tr D).1.isFaulted = false :=
        (hrun 0).1.trans ⟨fun h => h D le_rfl, fun hD' j hj =>
          (eq_or_lt_of_le hj).elim (· ▸ hD') fun hlt => (hprev j hlt).1⟩
      by_cases hok0 : (runWithOracle p w ora L 0 σL D).ok = true
      · simp only [hok0, true_and, hok0_iff.mp hok0, ((hrun 0).2 hok0).1]
        cases hq : stepQuery p (tr D).1 with
        | none => simp [hasInternalRaw, hq]
        | some a =>
          have hoka := (hrun a).1.mpr ((hrun 0).1.mp hok0)
          simp [hoka, hasInternalRaw_iff_of_query p w hq, tr,
            ← wrote_iff_of_intervalWrite p w ((hrun a).2 hoka).2]
      · simp [hok0, ← hok0_iff]
  unfold evalBase
  split_ifs with hnr
  · have hall := (hstep (R - L) le_rfl).mp hnr
    have hrun := runWithOracle_spec p w ora L targetA σL memL (R - L)
      (fun j hj => (hall j hj).2) hora
    exact ⟨⟨fun h => ⟨hrun.1.mp h, fun j hj => (hall j hj).2⟩, fun ⟨hnf, _⟩ => hrun.1.mpr hnf⟩,
      hrun.2⟩
  · simp only [EvalRet.fail, Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
    exact fun hnf hraw => hnr ((hstep (R - L) le_rfl).mpr fun d hd => ⟨hnf d hd.le, hraw d hd⟩)

end Base

/-! ### Recursive `HPV-RAM` evaluator (`tryC2`, `tryC1`, `evalHPV`, `oracleHPV`) -/

/-- Combine `S₂`'s result `r2` with `midWrite` and `S₁`'s result for `targetA`. -/
@[expose] def combineSplit {r : ℕ} (evalSub : EvalFn r) (env : List (OracleLayer r))
    (L tMid targetA Bleft : ℕ) (σL : CPUState r) (midWrite : WriteInfo) (r2 : EvalRet r) :
    EvalRet r :=
  if !r2.ok then EvalRet.fail else if r2.wrote then r2
  else if midWrite.hasWrite && decide (targetA = midWrite.addr) then
    ⟨true, true, midWrite.val, r2.endCPU⟩
  else let rt := evalSub env L tMid targetA Bleft σL; ⟨true, rt.wrote, rt.val, r2.endCPU⟩

private lemma combineSplit_ok_iff {r : ℕ} {evalSub : EvalFn r} {env : List (OracleLayer r)}
    {L tMid targetA Bleft : ℕ} {σL : CPUState r} {midWrite : WriteInfo} {r2 : EvalRet r} :
    (combineSplit evalSub env L tMid targetA Bleft σL midWrite r2).ok = true ↔ r2.ok = true := by
  unfold combineSplit
  cases hr : r2.ok
  · simp [EvalRet.fail]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp [hr]

/-- Internal fuel-indexed oracle resolver used to define `oracleHPV`. -/
private def oracleCore {r : ℕ} (x : List Bool) (evalFn : EvalFn r) :
    List (OracleLayer r) → ℕ → ℕ → ℕ
  | [], _, addr => initMem x addr
  | .c1 hi V M code midWrite :: rest, tau, addr =>
    match codeLookup hi V M code tau with
    | some v => v
    | none => if midWrite.hasWrite && decide (addr = midWrite.addr) then midWrite.val
      else oracleCore x evalFn rest tau addr
  | .c2 L tMid B1 σL midWrite :: rest, tau, addr =>
    if midWrite.hasWrite && decide (addr = midWrite.addr) then midWrite.val
    else let r1 := evalFn rest L tMid addr B1 σL
      if r1.wrote then r1.val else oracleCore x evalFn rest tau addr

section EvaluatorDefs
variable {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)

/-- Evaluate `S₁` and single midpoint step `tMid`, returning `some (σMid1, midWrite)` on success. -/
@[expose] def stepMidSplit (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L tMid Bleft : ℕ) (σL : CPUState r) : Option (CPUState r × WriteInfo) :=
  let r1 := evalSub env L tMid 0 Bleft σL
  if !r1.ok || r1.endCPU.isFaulted then none else
    let lv := match stepQuery p r1.endCPU with
      | some aM =>
        let rm := evalSub env L tMid aM Bleft σL; if rm.wrote then rm.val else ora tMid aM
      | none => 0
    let (σMid1, midWrite) := stepAdvance p w r1.endCPU lv
    if σMid1.isFaulted then none else some (σMid1, midWrite)

/-- Verify candidate `code` of `M` entries matches all cross-loads over `τ₂ = tMid + 1..R - 1`. -/
@[expose] def verifyCrossCode (evalSub : EvalFn r) (env : List (OracleLayer r))
    (L tMid R Bchild M code : ℕ) (σL σMid1 : CPUState r) (midWrite : WriteInfo) : Bool :=
  let V := 2 ^ w; let env1 := .c1 R V M code midWrite :: env
  codeStrictInc R V M code (tMid + 1) && allOk (R - (tMid + 1)) fun j =>
    let τ₂ := tMid + 1 + j; let rs := evalSub env1 (tMid + 1) τ₂ 0 Bchild σMid1
    if !rs.ok || rs.endCPU.isFaulted then false else match stepQuery p rs.endCPU with
      | none => (codeLookup R V M code τ₂).isNone
      | some a₂ =>
        let rl := evalSub env1 (tMid + 1) τ₂ a₂ Bchild σMid1
        if !rl.ok then false
        else if rl.wrote || (midWrite.hasWrite && decide (a₂ = midWrite.addr)) then
          (codeLookup R V M code τ₂).isNone
        else let r1a := evalSub env L tMid a₂ Bchild σL
          if !r1a.ok then false
          else decide (codeLookup R V M code τ₂ = if r1a.wrote then some r1a.val else none)

/-- Case 2 search over `(B₁, tMid)` with `budget = 2 + B₁ + B₂`. -/
@[expose] def tryC2 (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) : EvalRet r :=
  firstOk (budget - 3) fun i =>
    let B1 := i + 2; let B2 := budget - 2 - B1
    if B2 < 2 then EvalRet.fail else firstOk (R - L) fun j =>
      (stepMidSplit p w evalSub ora env L (L + j) B1 σL).elim EvalRet.fail fun sm =>
        combineSplit evalSub env L (L + j) targetA B1 σL sm.2
          (evalSub (.c2 L (L + j) B1 σL sm.2 :: env) (L + j + 1) R targetA B2 sm.1)

/-- Case 1 search over `(M, tMid, code)` with `budget = 2 + M + Bchild`. -/
@[expose] def tryC1 (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) : EvalRet r :=
  firstOk (budget - 3) fun M =>
    let Bchild := budget - 2 - M
    if Bchild < 2 then EvalRet.fail else firstOk (R - L) fun j =>
      (stepMidSplit p w evalSub ora env L (L + j) Bchild σL).elim EvalRet.fail fun sm =>
        firstOk ((R * 2 ^ w) ^ M) fun code =>
          if !verifyCrossCode p w evalSub env L (L + j) R Bchild M code σL sm.1 sm.2 then
            EvalRet.fail
          else combineSplit evalSub env L (L + j) targetA Bchild σL sm.2
            (evalSub (.c1 R (2 ^ w) M code sm.2 :: env) (L + j + 1) R targetA Bchild sm.1)

/-- Internal fuel-indexed recursive `HPV-RAM` evaluator (`cBase = 2, c0 = 1, c1 = 2`). -/
private def evalCore (x : List Bool) :
    ℕ → List (OracleLayer r) → ℕ → ℕ → ℕ → ℕ → CPUState r → EvalRet r
  | 0, _, _, _, _, _, _ => EvalRet.fail
  | k + 1, env, L, R, targetA, budget, σL =>
    if R ≤ L then if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
    else if budget < 2 then EvalRet.fail else
      let ev := evalCore x k; let ora := oracleCore x ev env
      let rB := evalBase p w ora L R targetA σL
      if rB.ok then rB else if L + 2 ≤ R then
        let r2 := tryC2 p w ev ora env L R targetA budget σL
        if r2.ok then r2 else tryC1 p w ev ora env L R targetA budget σL
      else EvalRet.fail

private lemma stepMidSplit_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L tMid Bleft : ℕ) (σL : CPUState r)
    (he : ∀ tA', e₁ env L tMid tA' Bleft σL = e₂ env L tMid tA' Bleft σL) :
    stepMidSplit p w e₁ ora env L tMid Bleft σL = stepMidSplit p w e₂ ora env L tMid Bleft σL := by
  simp only [stepMidSplit, he 0]
  by_cases hb :
      (!(e₂ env L tMid 0 Bleft σL).ok || (e₂ env L tMid 0 Bleft σL).endCPU.isFaulted) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases stepQuery p (e₂ env L tMid 0 Bleft σL).endCPU <;> simp only [he]

private lemma tryC2_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r)
    (he : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      e₁ env' L' R' tA' B' σ' = e₂ env' L' R' tA' B' σ') :
    tryC2 p w e₁ ora env L R targetA budget σL = tryC2 p w e₂ ora env L R targetA budget σL := by
  refine firstOk_congr fun i hi => ?_
  dsimp only
  split_ifs
  · rfl
  refine firstOk_congr fun j _ => ?_
  rw [stepMidSplit_congr p w ora env L (L + j) (i + 2) σL fun _ => he _ _ _ _ _ _ (by omega)]
  cases stepMidSplit p w e₂ ora env L (L + j) (i + 2) σL with
  | none => rfl
  | some sm =>
    simp only [Option.elim_some, combineSplit,
      he (.c2 L (L + j) (i + 2) σL sm.2 :: env) (L + j + 1) R targetA (budget - 2 - (i + 2)) sm.1
        (by simp only [ancFree]; omega),
      he env L (L + j) targetA (i + 2) σL (by omega)]

private lemma tryC1_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r)
    (he : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      e₁ env' L' R' tA' B' σ' = e₂ env' L' R' tA' B' σ') :
    tryC1 p w e₁ ora env L R targetA budget σL = tryC1 p w e₂ ora env L R targetA budget σL := by
  refine firstOk_congr fun M _ => ?_
  dsimp only
  split_ifs
  · rfl
  refine firstOk_congr fun j _ => ?_
  have he0 {tA'} : e₁ env L (L + j) tA' (budget - 2 - M) σL =
      e₂ env L (L + j) tA' (budget - 2 - M) σL := he _ _ _ _ _ _ (by omega)
  rw [stepMidSplit_congr p w ora env L (L + j) (budget - 2 - M) σL fun _ => he0]
  cases stepMidSplit p w e₂ ora env L (L + j) (budget - 2 - M) σL with
  | none => rfl
  | some sm =>
    refine firstOk_congr fun code _ => ?_
    have he1 {L' R' tA'} : e₁ (.c1 R (2 ^ w) M code sm.2 :: env) L' R' tA' (budget - 2 - M) sm.1 =
        e₂ (.c1 R (2 ^ w) M code sm.2 :: env) L' R' tA' (budget - 2 - M) sm.1 :=
      he _ _ _ _ _ _ (by simp only [ancFree]; omega)
    have hvc : verifyCrossCode p w e₁ env L (L + j) R (budget - 2 - M) M code σL sm.1 sm.2 =
        verifyCrossCode p w e₂ env L (L + j) R (budget - 2 - M) M code σL sm.1 sm.2 := by
      simp only [verifyCrossCode]
      congr 1
      refine allOk_congr fun t _ => ?_
      rw [he1]
      split_ifs
      · rfl
      · cases stepQuery p _ <;> simp only [he1, he0]
    rw [hvc]
    split_ifs
    · rfl
    · simp only [combineSplit, he1, he0]

private theorem evalCore_fuel_indep (x : List Bool) :
    ∀ k₁ k₂,
      (∀ env tau addr, ancFree env < k₁ → ancFree env < k₂ →
        oracleCore x (evalCore p w x k₁) env tau addr =
          oracleCore x (evalCore p w x k₂) env tau addr) ∧
      (∀ env L R targetA budget σL, budget + ancFree env < k₁ → budget + ancFree env < k₂ →
        evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL) := by
  intro k₁
  induction k₁ with
  | zero => exact fun _ => ⟨fun _ _ _ h => by omega, fun _ _ _ _ _ _ h => by omega⟩
  | succ k₁ ih =>
    intro k₂
    cases k₂ with
    | zero => exact ⟨fun _ _ _ _ h => by omega, fun _ _ _ _ _ _ _ h => by omega⟩
    | succ k₂ =>
      have hev_step : ∀ env L R tA budget σL, budget + ancFree env < k₁ + 1 →
          budget + ancFree env < k₂ + 1 →
          evalCore p w x (k₁ + 1) env L R tA budget σL =
            evalCore p w x (k₂ + 1) env L R tA budget σL := fun env L R tA budget σL h1 h2 => by
        simp only [evalCore]
        by_cases hRL : R ≤ L
        · simp [hRL]
        by_cases hB2 : budget < 2
        · simp [hRL, hB2]
        simp only [hRL, hB2, ↓reduceIte]
        have hora_eq : oracleCore x (evalCore p w x k₁) env =
            oracleCore x (evalCore p w x k₂) env :=
          funext fun _ => funext fun _ => (ih k₂).1 env _ _ (by omega) (by omega)
        have hev_sub : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
            evalCore p w x k₁ env' L' R' tA' B' σ' = evalCore p w x k₂ env' L' R' tA' B' σ' :=
          fun env' L' R' tA' B' σ' h' => (ih k₂).2 env' L' R' tA' B' σ' (by omega) (by omega)
        rw [hora_eq, tryC2_congr p w _ env L R tA budget σL hev_sub,
          tryC1_congr p w _ env L R tA budget σL hev_sub]
      refine ⟨fun env tau addr h1 h2 => ?_, hev_step⟩
      induction env with
      | nil => rfl
      | cons lay rest ihr =>
        cases lay with
        | c1 hi V M code midWrite =>
          simp only [oracleCore]
          cases codeLookup hi V M code tau <;> simp [ihr h1 h2]
        | c2 L tMid B1 σL midWrite =>
          simp only [ancFree] at h1 h2
          simp [oracleCore, hev_step rest L tMid addr B1 σL (by omega) (by omega),
            ihr (by omega) (by omega)]

/-- Canonical fuel-free `HPV-RAM` evaluator (unfolded via `evalHPV_eq`). -/
def evalHPV (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget : ℕ)
    (σL : CPUState r) : EvalRet r :=
  evalCore p w x (budget + ancFree env + 1) env L R targetA budget σL

/-- Canonical fuel-free `HPV-RAM` ancestor oracle (unfolded via `oracleHPV_nil`,
`oracleHPV_c1`, `oracleHPV_c2`). -/
def oracleHPV (x : List Bool) (env : List (OracleLayer r)) (tau addr : ℕ) : ℕ :=
  oracleCore x (evalCore p w x (ancFree env + 1)) env tau addr

/-- Exactness condition for ancestor oracle `env` on `[L, R)`: agrees with `memL` on every
external load (not written earlier inside `[L, R)`). -/
@[expose] def OracleExact (x : List Bool) (env : List (OracleLayer r)) (L R : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) : Prop :=
  ∀ d < R - L, ∀ a, stepQuery p (execTrace p w σL memL d).1 = some a →
    (∀ j < d, ¬ writesTo p w (execTrace p w σL memL) j a) → oracleHPV p w x env (L + d) a = memL a

end EvaluatorDefs

section MainProofs
variable {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ} {x : List Bool}

private def RetMatches (p : Program B r) (w : ℕ) (L R targetA : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) (res : EvalRet r) : Prop :=
  let tr := execTrace p w σL memL
  (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ res.endCPU = (tr (R - L)).1 ∧
  (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L)

private lemma evalCore_eq_evalHPV {k : ℕ} {env : List (OracleLayer r)} {L R targetA budget : ℕ}
    {σL : CPUState r} (hk : budget + ancFree env < k) :
    evalCore p w x k env L R targetA budget σL = evalHPV p w x env L R targetA budget σL :=
  (evalCore_fuel_indep p w x k (budget + ancFree env + 1)).2 env L R targetA budget σL hk (by omega)

private lemma oracleCore_eq_oracleHPV {k : ℕ} {env : List (OracleLayer r)} {tau addr : ℕ}
    (hk : ancFree env < k) :
    oracleCore x (evalCore p w x k) env tau addr = oracleHPV p w x env tau addr :=
  (evalCore_fuel_indep p w x k (ancFree env + 1)).1 env tau addr hk (by omega)

/-- Fuel-free unfolding equation for `evalHPV`. -/
theorem evalHPV_eq (p : Program B r) (w : ℕ) (x : List Bool) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) :
    evalHPV p w x env L R targetA budget σL =
      if R ≤ L then if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
      else if budget < 2 then EvalRet.fail
      else
        let ev := evalHPV p w x; let ora := oracleHPV p w x env
        let rB := evalBase p w ora L R targetA σL
        if rB.ok then rB
        else if L + 2 ≤ R then
          let r2 := tryC2 p w ev ora env L R targetA budget σL
          if r2.ok then r2 else tryC1 p w ev ora env L R targetA budget σL
        else EvalRet.fail := by
  unfold evalHPV
  simp only [evalCore]
  by_cases hRL : R ≤ L
  · simp [hRL]
  by_cases hB2 : budget < 2
  · simp [hRL, hB2]
  simp only [hRL, hB2, ↓reduceIte]
  have hora : oracleCore x (evalCore p w x (budget + ancFree env)) env = oracleHPV p w x env :=
    funext fun _ => funext fun _ => oracleCore_eq_oracleHPV (by omega)
  rw [hora,
    tryC2_congr p w _ env L R targetA budget σL fun _ _ _ _ _ _ h => evalCore_eq_evalHPV h,
    tryC1_congr p w _ env L R targetA budget σL fun _ _ _ _ _ _ h => evalCore_eq_evalHPV h]
  rfl

/-- Base unfolding equation for `oracleHPV` on the empty ancestor stack. -/
@[simp]
theorem oracleHPV_nil (p : Program B r) (w : ℕ) (x : List Bool) (tau addr : ℕ) :
    oracleHPV p w x [] tau addr = initMem x addr := by
  rfl

/-- Fuel-free unfolding equation for `oracleHPV` on a Case 1 cross-load table layer. -/
theorem oracleHPV_c1 (p : Program B r) (w : ℕ) (x : List Bool) (hi V M code : ℕ)
    (mw : WriteInfo) (env : List (OracleLayer r)) (tau addr : ℕ) :
    oracleHPV p w x (.c1 hi V M code mw :: env) tau addr =
      match codeLookup hi V M code tau with
      | some v => v
      | none => if mw.hasWrite && decide (addr = mw.addr) then mw.val
        else oracleHPV p w x env tau addr := by
  unfold oracleHPV
  simp only [oracleCore, ancFree]

/-- Fuel-free unfolding equation for `oracleHPV` on a Case 2 split layer. -/
theorem oracleHPV_c2 (p : Program B r) (w : ℕ) (x : List Bool) (L tMid B1 : ℕ)
    (σL : CPUState r) (mw : WriteInfo) (env : List (OracleLayer r)) (tau addr : ℕ) :
    oracleHPV p w x (.c2 L tMid B1 σL mw :: env) tau addr =
      if mw.hasWrite && decide (addr = mw.addr) then mw.val
      else let r1 := evalHPV p w x env L tMid addr B1 σL
        if r1.wrote then r1.val else oracleHPV p w x env tau addr := by
  conv_lhs => unfold oracleHPV
  dsimp only [oracleCore, ancFree]
  simp only [evalCore_eq_evalHPV (k := B1 + ancFree env + 1) (env := env) (budget := B1) (by omega),
    oracleCore_eq_oracleHPV (k := B1 + ancFree env + 1) (env := env) (by omega)]

private lemma oracleExact_prefix {env : List (OracleLayer r)} {L R R' : ℕ} {σL : CPUState r}
    {memL : ℕ → ℕ} (h : OracleExact p w x env L R σL memL) (hR' : R' ≤ R) :
    OracleExact p w x env L R' σL memL := fun d hd => h d (by omega)

private lemma writesTo_execTrace_add (σL : CPUState r) (memL : ℕ → ℕ) (k j a : ℕ) :
    writesTo p w (execTrace p w (execTrace p w σL memL k).1 (execTrace p w σL memL k).2) j a ↔
      writesTo p w (execTrace p w σL memL) (k + j) a := by
  simp [writesTo, stepWriteAt, execTrace_add]

private lemma execTrace_mid_add {σL : CPUState r} {memL : ℕ → ℕ} {L tMid d : ℕ} (hLt : L ≤ tMid) :
    execTrace p w σL memL ((tMid - L) + 1 + d) =
      execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
        (execTrace p w σL memL (tMid + 1 - L)).2 d := by
  rw [show (tMid - L) + 1 + d = (tMid + 1 - L) + d by omega, execTrace_add]

private lemma mw_flag_eq_false_iff {tr : ℕ → CPUState r × (ℕ → ℕ)} {k a : ℕ} :
    let mw := stepWriteAt p w tr k
    (mw.hasWrite && decide (a = mw.addr)) = false ↔ ¬ writesTo p w tr k a := by
  simp [writesTo, eq_comm (a := a)]

private lemma oracleExact_suffix_lift {env : List (OracleLayer r)} {L tMid R d a : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hora : OracleExact p w x env L R σL memL) (hLt : L ≤ tMid)
    (hd : d < R - (tMid + 1))
    (hq : stepQuery p (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 d).1 = some a)
    (hnw2 : ∀ j < d, ¬ writesTo p w (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2) j a)
    (hnwM : ¬ writesTo p w (execTrace p w σL memL) (tMid - L) a)
    (hnw1 : ∀ j < tMid - L, ¬ writesTo p w (execTrace p w σL memL) j a) :
    oracleHPV p w x env (tMid + 1 + d) a = memL a := by
  rw [show tMid + 1 + d = L + ((tMid + 1 - L) + d) by omega]
  refine hora ((tMid + 1 - L) + d) (by omega) a (by rw [execTrace_add]; exact hq) fun j hj => ?_
  rcases lt_or_ge j (tMid - L) with h1 | h1
  · exact hnw1 j h1
  rcases eq_or_lt_of_le h1 with rfl | h2
  · exact hnwM
  rw [show j = (tMid + 1 - L) + (j - (tMid + 1 - L)) by omega]
  exact fun hwr => hnw2 (j - (tMid + 1 - L)) (by omega) ((writesTo_execTrace_add ..).mpr hwr)

/-! ### Shared split helpers and Case 1 / Case 2 layer-exactness lemmas -/

private lemma tryC2_ok_of_witness {evalSub : EvalFn r} {ora : ℕ → ℕ → ℕ}
    {env : List (OracleLayer r)} {L R targetA budget B1 j : ℕ} {σL σM1 : CPUState r}
    {mw : WriteInfo} (hB1 : 2 ≤ B1) (hB2 : 2 ≤ budget - 2 - B1) (hj : j < R - L)
    (hsm : stepMidSplit p w evalSub ora env L (L + j) B1 σL = some (σM1, mw))
    (hok2 : (evalSub (.c2 L (L + j) B1 σL mw :: env) (L + j + 1) R targetA (budget - 2 - B1)
      σM1).ok = true) :
    (tryC2 p w evalSub ora env L R targetA budget σL).ok = true := by
  refine firstOk_ok_of_mem (i := B1 - 2) (by omega) ?_
  simp only [show B1 - 2 + 2 = B1 by omega, show ¬ budget - 2 - B1 < 2 by omega, ↓reduceIte]
  exact firstOk_ok_of_mem hj
    (by simpa only [hsm, Option.elim_some] using combineSplit_ok_iff.mpr hok2)

private lemma tryC1_ok_of_witness {evalSub : EvalFn r} {ora : ℕ → ℕ → ℕ}
    {env : List (OracleLayer r)} {L R targetA budget M j code : ℕ} {σL σM1 : CPUState r}
    {mw : WriteInfo} (hBc : 2 ≤ budget - 2 - M) (hj : j < R - L)
    (hsm : stepMidSplit p w evalSub ora env L (L + j) (budget - 2 - M) σL = some (σM1, mw))
    (hcode : code < (R * 2 ^ w) ^ M)
    (hvc : verifyCrossCode p w evalSub env L (L + j) R (budget - 2 - M) M code σL σM1 mw = true)
    (hok2 : (evalSub (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) R targetA (budget - 2 - M)
      σM1).ok = true) :
    (tryC1 p w evalSub ora env L R targetA budget σL).ok = true := by
  refine firstOk_ok_of_mem (i := M) (by omega) ?_
  simp only [show ¬ budget - 2 - M < 2 by omega, ↓reduceIte]
  refine firstOk_ok_of_mem hj ?_
  rw [hsm, Option.elim_some]
  exact firstOk_ok_of_mem hcode (by
    simpa only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
      combineSplit_ok_iff.mpr hok2)

private lemma execTrace_mem_mid {env : List (OracleLayer r)} {L tMid Bleft : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' Bleft σL).wrote,
      (evalHPV p w x env L tMid a' Bleft σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (a' : ℕ) :
    (execTrace p w σL memL (tMid + 1 - L)).2 a' =
      let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
      if mw.hasWrite && decide (a' = mw.addr) then mw.val
      else if (evalHPV p w x env L tMid a' Bleft σL).wrote then
        (evalHPV p w x env L tMid a' Bleft σL).val else memL a' := by
  have hmem := (intervalWrite_spec p w σL memL a' (tMid - L)).2
  rw [← hS1 a'] at hmem
  rw [show tMid + 1 - L = (tMid - L) + 1 by omega, execTrace_mem_succ]
  set mw0 := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
  cases h1 : mw0.hasWrite
  · simp [h1, hmem]
  · by_cases h2 : a' = mw0.addr <;> simp [h1, h2, hmem]

private lemma stepMidSplit_spec {env : List (OracleLayer r)} {L tMid R Bleft : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
      RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL)) :
    let tr := execTrace p w σL memL
    let mw := stepWriteAt p w tr (tMid - L)
    stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
      (if (tr (tMid + 1 - L)).1.isFaulted then none else some ((tr (tMid + 1 - L)).1, mw)) ∧
    ((tr (tMid + 1 - L)).1.isFaulted = false →
      ∀ j ≤ tMid + 1 - L, (tr j).1.isFaulted = false) := by
  set tr := execTrace p w σL memL
  obtain ⟨h0ok, hnf1, hend0, _⟩ := hS1 0
  have hlv : (match stepQuery p (tr (tMid - L)).1 with
      | some aM =>
        let rm := evalHPV p w x env L tMid aM Bleft σL
        if rm.wrote then rm.val else oracleHPV p w x env tMid aM
      | none => 0) =
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0) := by
    cases hq : stepQuery p (tr (tMid - L)).1 with
    | none => rfl
    | some aM =>
      dsimp only
      rw [(intervalWrite_spec p w σL memL aM (tMid - L)).2, ← (hS1 aM).2.2.2]
      cases hw : (evalHPV p w x env L tMid aM Bleft σL).wrote
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel' hLt] using
          hora (tMid - L) (by omega) aM hq (not_writesTo_of_wrote_false p w (hS1 aM).2.2.2 hw)
      · rfl
  refine ⟨?_, fun hst2 j hj => (eq_or_lt_of_le hj).elim (· ▸ hst2) (fun hlt => hnf1 j (by omega))⟩
  unfold stepMidSplit
  rw [ite_eq_right (by simp [h0ok, hend0, hnf1 (tMid - L) le_rfl]), hend0, hlv,
    show tMid + 1 - L = (tMid - L) + 1 by omega]
  rfl

private lemma oracleExact_c2_layer {env : List (OracleLayer r)} {L tMid R B1 : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' B1 σL).wrote,
      (evalHPV p w x env L tMid a' B1 σL).val) = intervalWrite p w σL memL a' (tMid - L)) :
    OracleExact p w x (.c2 L tMid B1 σL (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
      (tMid + 1) R (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 := fun d hd a hq hnw2 => by
  rw [execTrace_mem_mid hLt hS1 a, oracleHPV_c2]
  dsimp only
  split_ifs with hmw1 hw1
  · rfl
  · rfl
  · exact oracleExact_suffix_lift hora hLt hd hq hnw2
      ((mw_flag_eq_false_iff (p := p) (w := w)).mp (Bool.eq_false_iff.mpr hmw1))
      (fun j hj hwj => hw1 ((wrote_iff_of_intervalWrite p w (hS1 a)).mpr ⟨j, hj, hwj⟩))

private lemma combineSplit_spec {env env2 : List (OracleLayer r)} {L tMid R targetA Bleft B2 : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hnfM : ∀ j ≤ tMid + 1 - L, (execTrace p w σL memL j).1.isFaulted = false)
    (h1t : ((evalHPV p w x env L tMid targetA Bleft σL).wrote,
      (evalHPV p w x env L tMid targetA Bleft σL).val) =
        intervalWrite p w σL memL targetA (tMid - L))
    (hr2_ok : (evalHPV p w x env2 (tMid + 1) R targetA B2
      (execTrace p w σL memL (tMid + 1 - L)).1).ok = true)
    (h2s : RetMatches p w (tMid + 1) R targetA (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2
      (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) :
    let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
    RetMatches p w L R targetA σL memL
      (combineSplit (evalHPV p w x) env L tMid targetA Bleft σL mw
        (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) := by
  set tr := execTrace p w σL memL
  set mw := stepWriteAt p w tr (tMid - L)
  set r2 := evalHPV p w x env2 (tMid + 1) R targetA B2 (tr (tMid + 1 - L)).1
  have hsplit : R - L = (tMid + 1 - L) + (R - (tMid + 1)) := by omega
  obtain ⟨hnf2, hend2, hiw2⟩ := h2s
  refine ⟨fun j hj => (le_or_gt j (tMid + 1 - L)).elim (hnfM j) fun hgt => by
      rw [show j = (tMid + 1 - L) + (j - (tMid + 1 - L)) by omega, execTrace_add]
      exact hnf2 (j - (tMid + 1 - L)) (by omega),
    by simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
       rw [hsplit, execTrace_add]
       split_ifs <;> exact hend2,
    ?_⟩
  rw [hsplit, intervalWrite_add, ← hiw2]
  simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hr2w : r2.wrote
  · simp only [Bool.false_eq_true, ↓reduceIte, show tMid + 1 - L = (tMid - L) + 1 by omega,
      intervalWrite, ← h1t]
    cases mw.hasWrite <;> by_cases h2 : targetA = mw.addr <;> simp [mw, tr, h2, eq_comm]
  · simp [hr2w]

private lemma verifyCrossCode_oracleExact {env : List (OracleLayer r)} {L tMid R Bchild M code : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' Bchild σL).wrote,
      (evalHPV p w x env L tMid a' Bchild σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (hvc : verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL
      (execTrace p w σL memL (tMid + 1 - L)).1
      (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) = true)
    (hsub : let σM := (execTrace p w σL memL (tMid + 1 - L)).1
      let mM := (execTrace p w σL memL (tMid + 1 - L)).2
      let env1 := OracleLayer.c1 R (2 ^ w) M code
        (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env
      ∀ {L' R' tA' : ℕ}, OracleExact p w x env1 L' R' σM mM →
        (evalHPV p w x env1 L' R' tA' Bchild σM).ok = true →
        (evalHPV p w x env1 L' R' tA' Bchild σM).endCPU = (execTrace p w σM mM (R' - L')).1 ∧
        ((evalHPV p w x env1 L' R' tA' Bchild σM).wrote,
          (evalHPV p w x env1 L' R' tA' Bchild σM).val) =
            intervalWrite p w σM mM tA' (R' - L')) :
    OracleExact p w x (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L))
      :: env) (tMid + 1) R (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 := by
  have hmemM := execTrace_mem_mid hLt hS1
  set tr := execTrace p w σL memL
  set mw := stepWriteAt p w tr (tMid - L)
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  set env1 := OracleLayer.c1 R (2 ^ w) M code mw :: env
  simp only [verifyCrossCode, Bool.and_eq_true, allOk_eq_true_iff] at hvc
  have hguard : ∀ {c t : Bool}, (if c then false else t) = true → c = false ∧ t = true :=
    fun {c} h => by cases c <;> simp_all
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a hq hnw2
    have hprev : OracleExact p w x env1 (tMid + 1) (tMid + 1 + d) σM mM :=
      fun j hj => ih j (by omega) (by omega)
    obtain ⟨hbad, hdt⟩ := hguard (hvc.2 d hd)
    have hs := hsub hprev
      (by simpa only [Bool.not_eq_false'] using (Bool.or_eq_false_iff.mp hbad).1)
    rw [Nat.add_sub_cancel_left] at hs
    rw [hs.1, hq] at hdt
    obtain ⟨hrlf, hdt⟩ := hguard hdt
    have hrl := hsub hprev (by simpa only [Bool.not_eq_false'] using hrlf)
    rw [Nat.add_sub_cancel_left] at hrl
    have hrl_w : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) a Bchild σM).wrote = false :=
      Bool.eq_false_iff.mpr fun h =>
        let ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl.2).mp h; hnw2 j' hj' hw'
    rw [hmemM a, oracleHPV_c1]
    cases hmw_a : (mw.hasWrite && decide (a = mw.addr))
    · simp only [show OracleLayer.c1 R (2 ^ w) M code mw :: env = env1 from rfl,
        hrl_w, hmw_a, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hdt
      obtain ⟨_, hdt⟩ := hguard hdt
      rw [of_decide_eq_true hdt]
      cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
      · simp only [Bool.false_eq_true, ↓reduceIte, mw, hmw_a]
        exact oracleExact_suffix_lift hora hLt hd hq hnw2
          ((mw_flag_eq_false_iff (p := p) (w := w)).mp hmw_a)
          (not_writesTo_of_wrote_false p w (hS1 a) hw1)
      · simp [mw, hmw_a]
    · simp only [hmw_a, Bool.or_true, ↓reduceIte] at hdt
      simp [Option.isNone_iff_eq_none.mp hdt, mw, hmw_a]

/-! ### Unconditional Soundness, Target-Independence, and Completeness -/

/-- **Unconditional soundness & `targetA`-independence of `evalHPV`.** -/
theorem evalHPV_sound (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : OracleExact p w x env L R σL memL)
    (hok : (evalHPV p w x env L R targetA budget σL).ok = true) :
    let tr := execTrace p w σL memL
    let res := evalHPV p w x env L R targetA budget σL
    (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ res.endCPU = (tr (R - L)).1 ∧
    (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L) ∧
    ∀ targetA', (evalHPV p w x env L R targetA' budget σL).ok = true := by
  generalize hK : budget + ancFree env = K
  induction K using Nat.strong_induction_on generalizing env L R targetA budget σL memL with
  | ind K ih =>
  have hsub {env' L' R' tA' B' σL' memL'} (hlt : B' + ancFree env' < K)
      (ho : OracleExact p w x env' L' R' σL' memL')
      (hk : (evalHPV p w x env' L' R' tA' B' σL').ok = true) :
      RetMatches p w L' R' tA' σL' memL' (evalHPV p w x env' L' R' tA' B' σL') ∧
      ∀ tA'', (evalHPV p w x env' L' R' tA'' B' σL').ok = true :=
    let ⟨h1, h2, h3, h4⟩ := ih _ hlt _ _ _ _ _ _ _ ho hk rfl; ⟨⟨h1, h2, h3⟩, h4⟩
  rw [evalHPV_eq] at hok ⊢
  by_cases hRL : R ≤ L
  · simp only [hRL, ↓reduceIte, Nat.sub_eq_zero_of_le hRL, intervalWrite] at hok ⊢
    cases hst2 : σL.isFaulted
    · exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ hst2, rfl, rfl,
        fun _ => by simp [evalHPV_eq, hRL, hst2]⟩
    · simp [hst2] at hok
  by_cases hB2 : budget < 2
  · simp [hRL, hB2] at hok
  simp only [hRL, hB2, ↓reduceIte] at hok ⊢
  have hbs tA' := evalBase_spec p w (oracleHPV p w x env) L R tA' σL memL hora
  by_cases hbase : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = true
  · simp only [hbase, ↓reduceIte]
    have ⟨hnf, hraw⟩ := (hbs targetA).1.mp hbase
    have ⟨hend, hiw⟩ := (hbs targetA).2 hbase
    exact ⟨hnf, hend, hiw, fun tA' => by simp [evalHPV_eq, hRL, hB2, (hbs tA').1.mpr ⟨hnf, hraw⟩]⟩
  simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hL2 : ¬ L + 2 ≤ R
  · simp [hL2] at hok
  simp only [not_not.mp hL2, ↓reduceIte] at hok ⊢
  have hmid {tMid Bleft : ℕ} {σM1 : CPUState r} {mw : WriteInfo}
      (hLt : L ≤ tMid) (htR : tMid < R) (hBl : Bleft < budget)
      (hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
        some (σM1, mw)) := by
    have hr1 : (evalHPV p w x env L tMid 0 Bleft σL).ok = true := by
      unfold stepMidSplit at hsm
      cases h : (evalHPV p w x env L tMid 0 Bleft σL).ok <;> simp_all
    have hS1 a' :=
      let hta := (hsub (by omega) (oracleExact_prefix hora htR.le) hr1).2 a'
      And.intro hta (hsub (by omega) (oracleExact_prefix hora htR.le) hta).1
    have ⟨hsp, hnf⟩ := stepMidSplit_spec hLt htR hora hS1
    rw [hsp] at hsm
    split_ifs at hsm with hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hsm
    exact And.intro (fun a' => (hS1 a').2.2.2)
      (And.intro (hnf (Bool.eq_false_iff.mpr hf)) (And.intro hsm.1.symm hsm.2.symm))
  have hta_split {tA'}
      (hor : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true ∨
        (tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true) :
      (evalHPV p w x env L R tA' budget σL).ok = true := by
    rw [evalHPV_eq]
    simp only [hRL, hB2, not_not.mp hL2, ↓reduceIte]
    split_ifs <;> simp_all
  by_cases hC2 : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL).ok =
      true
  · rw [ite_eq_left hC2]
    obtain ⟨i, hi, hB2', j, hj, ⟨σM1, mw⟩, hsm, htr, hok2⟩ := ok_split_search hC2
    rw [tryC2, htr]
    obtain ⟨hS1, hnfM, rfl, rfl⟩ := hmid (by omega) (by omega) (by omega) hsm
    have h2s := hsub (by simp only [ancFree]; omega)
      (oracleExact_c2_layer (by omega) hora hS1) (combineSplit_ok_iff.mp hok2)
    let ⟨hnf, hend, hiw⟩ :=
      combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) (h2s.2 targetA) h2s.1
    exact ⟨hnf, hend, hiw, fun tA' => hta_split <| Or.inl <|
      tryC2_ok_of_witness (by omega) (by omega) hj hsm (h2s.2 tA')⟩
  · rw [ite_eq_right hC2] at hok ⊢
    obtain ⟨M, hM, hBc, j, hj, ⟨σM1, mw⟩, hsm, htr, hokj⟩ := ok_split_search hok
    obtain ⟨code, hcode, hfoc, hokc⟩ := firstOk_spec hokj
    obtain ⟨hvc', hitec, hokc⟩ := ok_ite_fail hokc
    have hvc : verifyCrossCode p w (evalHPV p w x) env L (L + j) R (budget - 2 - M) M code
        σL σM1 mw = true := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hvc'
    rw [tryC1, htr, hfoc, hitec]
    obtain ⟨hS1, hnfM, rfl, rfl⟩ := hmid (by omega) (by omega) (by omega) hsm
    have hora1 := verifyCrossCode_oracleExact (by omega) hora hS1 hvc fun ho' hk' =>
      let hs := (hsub (by simp only [ancFree]; omega) ho' hk').1; ⟨hs.2.1, hs.2.2⟩
    have h2s := hsub (by simp only [ancFree]; omega) hora1 (combineSplit_ok_iff.mp hokc)
    let ⟨hnf, hend, hiw⟩ :=
      combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) (h2s.2 targetA) h2s.1
    exact ⟨hnf, hend, hiw, fun tA' => hta_split <| Or.inr <|
      tryC1_ok_of_witness (by omega) hj hsm hcode hvc (h2s.2 tA')⟩

private lemma mem_crossLoads_iff_of_query {env : List (OracleLayer r)} {L tMid R Bchild d a : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (hd : d < R - (tMid + 1))
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' Bchild σL).wrote,
      (evalHPV p w x env L tMid a' Bchild σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (hq : stepQuery p (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 d).1 = some a) :
    let tr := execTrace p w σL memL
    let mw := stepWriteAt p w tr (tMid - L)
    (tMid - L) + 1 + d ∈ crossLoads p w tr 0 (tMid - L) (R - L) ↔
      (evalHPV p w x env L tMid a Bchild σL).wrote = true ∧
      (mw.hasWrite && decide (a = mw.addr)) = false ∧
      ∀ j < d, ¬ writesTo p w (execTrace p w (tr (tMid + 1 - L)).1 (tr (tMid + 1 - L)).2) j a := by
  have hk1 : tMid + 1 - L = (tMid - L) + 1 := by omega
  simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico, execTrace_mid_add hLt, hq,
    Nat.le_add_right, show (tMid - L) + 1 + d < R - L by omega, true_and, Nat.zero_le,
    wrote_iff_of_intervalWrite p w (hS1 a), mw_flag_eq_false_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj hwj =>
      h3 ⟨(tMid - L) + 1 + j, ⟨by omega, by omega⟩, hk1 ▸ (writesTo_execTrace_add ..).mp hwj⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ⟨τ'', hτ'', hw''⟩ =>
      h3 (τ'' - ((tMid - L) + 1)) (by omega) ((writesTo_execTrace_add ..).mpr
        ((show (tMid + 1 - L) + (τ'' - ((tMid - L) + 1)) = τ'' by omega).symm ▸ hw''))⟩⟩

private lemma exists_c1_code_oracleExact {env : List (OracleLayer r)} {L tMid R Bchild : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid)
    (hora : OracleExact p w x env L R σL memL)
    (hmemB : ∀ a, (execTrace p w σL memL (tMid + 1 - L)).2 a < 2 ^ w)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' Bchild σL).wrote,
      (evalHPV p w x env L tMid a' Bchild σL).val) = intervalWrite p w σL memL a' (tMid - L)) :
    let tr := execTrace p w σL memL
    let M := (crossLoads p w tr 0 (tMid - L) (R - L)).card
    let σM := (tr (tMid + 1 - L)).1
    let mM := (tr (tMid + 1 - L)).2
    let mw := stepWriteAt p w tr (tMid - L)
    ∃ code < (R * 2 ^ w) ^ M, codeStrictInc R (2 ^ w) M code (tMid + 1) = true ∧
      (∀ d < R - (tMid + 1), codeLookup R (2 ^ w) M code (tMid + 1 + d) =
        if (tMid - L) + 1 + d ∈ crossLoads p w tr 0 (tMid - L) (R - L) then
          some (mM ((stepQuery p (tr ((tMid - L) + 1 + d)).1).getD 0)) else none) ∧
      OracleExact p w x (.c1 R (2 ^ w) M code mw :: env) (tMid + 1) R σM mM := by
  have hmemM := execTrace_mem_mid hLt hS1
  set tr := execTrace p w σL memL
  set M := (crossLoads p w tr 0 (tMid - L) (R - L)).card
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  set mw := stepWriteAt p w tr (tMid - L)
  set crImg := (crossLoads p w tr 0 (tMid - L) (R - L)).image (L + ·)
  have hcrCard : crImg.card = M := Finset.card_image_of_injective _ fun _ _ => Nat.add_left_cancel
  obtain ⟨code, hcode_lt, hstrict, hlook_raw⟩ := exists_finset_code (lo := tMid + 1) (hi := R)
    crImg (fun τ => mM ((stepQuery p (tr (τ - L)).1).getD 0)) (fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hτ
      simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico] at hj
      exact ⟨by omega, by omega, hmemB _⟩)
  rw [hcrCard] at hcode_lt hstrict hlook_raw
  have hlookup : ∀ d < R - (tMid + 1), codeLookup R (2 ^ w) M code (tMid + 1 + d) =
      if (tMid - L) + 1 + d ∈ crossLoads p w tr 0 (tMid - L) (R - L) then
        some (mM ((stepQuery p (tr ((tMid - L) + 1 + d)).1).getD 0)) else none := fun d _ => by
    have hmi :
        tMid + 1 + d ∈ crImg ↔ (tMid - L) + 1 + d ∈ crossLoads p w tr 0 (tMid - L) (R - L) := by
      simp only [crImg, Finset.mem_image,
        show ∀ j, L + j = tMid + 1 + d ↔ j = (tMid - L) + 1 + d by omega,
        exists_eq_right]
    simpa [hmi, show tMid + 1 + d - L = (tMid - L) + 1 + d by omega] using hlook_raw (tMid + 1 + d)
  refine ⟨code, hcode_lt, hstrict, hlookup, fun d hd a hq hnw2 => ?_⟩
  have hcr := mem_crossLoads_iff_of_query hLt hd hS1 hq
  change _ = mM a
  rw [hmemM a, oracleHPV_c1, hlookup d hd]
  cases hmw_a : (mw.hasWrite && decide (a = mw.addr))
  · cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
    · simp only [tr, hcr, hw1, Bool.false_eq_true, false_and, ↓reduceIte, mw, hmw_a]
      exact oracleExact_suffix_lift hora hLt hd hq hnw2
        ((mw_flag_eq_false_iff (p := p) (w := w)).mp hmw_a)
        (not_writesTo_of_wrote_false p w (hS1 a) hw1)
    · simp [tr, hcr.mpr ⟨hw1, hmw_a, hnw2⟩, execTrace_mid_add hLt, mM, hq, hmemM a, mw, hmw_a, hw1]
  · simp [tr, hcr, hmw_a, mw]

private lemma verifyCrossCode_eq_true {env : List (OracleLayer r)} {L tMid R Bchild M code : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid)
    (hS1 : ∀ a', (evalHPV p w x env L tMid a' Bchild σL).ok = true ∧
      ((evalHPV p w x env L tMid a' Bchild σL).wrote,
        (evalHPV p w x env L tMid a' Bchild σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (hstrict : codeStrictInc R (2 ^ w) M code (tMid + 1) = true)
    (hlookup : ∀ d < R - (tMid + 1), codeLookup R (2 ^ w) M code (tMid + 1 + d) =
      if (tMid - L) + 1 + d ∈ crossLoads p w (execTrace p w σL memL) 0 (tMid - L) (R - L) then
        some ((execTrace p w σL memL (tMid + 1 - L)).2
          ((stepQuery p (execTrace p w σL memL ((tMid - L) + 1 + d)).1).getD 0)) else none)
    (hora1 : OracleExact p w x
      (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
      (tMid + 1) R (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2)
    (hS2 : ∀ d < R - (tMid + 1), ∀ tA',
      (evalHPV p w x
        (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
        (tMid + 1) (tMid + 1 + d) tA' Bchild (execTrace p w σL memL (tMid + 1 - L)).1).ok = true) :
    verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL
      (execTrace p w σL memL (tMid + 1 - L)).1
      (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) = true := by
  have hmemM := execTrace_mem_mid hLt (fun a' => (hS1 a').2)
  simp only [verifyCrossCode, hstrict, Bool.true_and, allOk_eq_true_iff]
  intro d hd
  have hS2_s tA' := evalHPV_sound p w x _ (tMid + 1) (tMid + 1 + d) tA' Bchild _ _
    (oracleExact_prefix hora1 (by omega)) (hS2 d hd tA')
  have hrs_end : (evalHPV p w x
      (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
      (tMid + 1) (tMid + 1 + d) 0 Bchild (execTrace p w σL memL (tMid + 1 - L)).1).endCPU =
      (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
        (execTrace p w σL memL (tMid + 1 - L)).2 d).1 := by
    simpa only [Nat.add_sub_cancel_left] using (hS2_s 0).2.1
  rw [ite_eq_right (by simp [hS2 d hd 0, hrs_end, (hS2_s 0).1 d (by omega)]), hrs_end]
  cases hq : stepQuery p (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 d).1 with
  | none =>
    rw [hlookup d hd]
    simp [show (tMid - L) + 1 + d ∉ crossLoads p w (execTrace p w σL memL) 0 (tMid - L) (R - L) by
      simp [crossLoads, execTrace_mid_add hLt, hq]]
  | some a₂ =>
    have hrl_iw : ((evalHPV p w x
          (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
          (tMid + 1) (tMid + 1 + d) a₂ Bchild (execTrace p w σL memL (tMid + 1 - L)).1).wrote,
        (evalHPV p w x
          (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
          (tMid + 1) (tMid + 1 + d) a₂ Bchild (execTrace p w σL memL (tMid + 1 - L)).1).val) =
        intervalWrite p w (execTrace p w σL memL (tMid + 1 - L)).1
          (execTrace p w σL memL (tMid + 1 - L)).2 a₂ d := by
      simpa only [Nat.add_sub_cancel_left] using (hS2_s a₂).2.2.1
    have hcr := mem_crossLoads_iff_of_query hLt hd (fun a' => (hS1 a').2) hq
    dsimp only
    rw [ite_eq_right (by simp [hS2 d hd a₂]), hlookup d hd]
    cases hmw_a : ((stepWriteAt p w (execTrace p w σL memL) (tMid - L)).hasWrite &&
        decide (a₂ = (stepWriteAt p w (execTrace p w σL memL) (tMid - L)).addr))
    · cases hrlw : (evalHPV p w x
          (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
          (tMid + 1) (tMid + 1 + d) a₂ Bchild (execTrace p w σL memL (tMid + 1 - L)).1).wrote
      · cases hw1 : (evalHPV p w x env L tMid a₂ Bchild σL).wrote
        · simp [hcr, hw1, (hS1 a₂).1]
        · simp [hcr.mpr ⟨hw1, hmw_a, not_writesTo_of_wrote_false p w hrl_iw hrlw⟩,
            hw1, hmw_a, (hS1 a₂).1, execTrace_mid_add hLt, hq, hmemM a₂]
      · obtain ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl_iw).mp hrlw
        simp [show (tMid - L) + 1 + d ∉ crossLoads p w (execTrace p w σL memL) 0 (tMid - L) (R - L)
          from fun hc => (hcr.mp hc).2.2 j' hj' hw']
    · simp [hcr, hmw_a]

private lemma internalLoads_execTrace_add_card_le (σL : CPUState r) (memL : ℕ → ℕ)
    {k D R : ℕ} (hD : k + D ≤ R) :
    (internalLoads p w (execTrace p w (execTrace p w σL memL k).1
      (execTrace p w σL memL k).2) 0 D).card ≤
      (internalLoads p w (execTrace p w σL memL) k R).card := by
  refine Finset.card_le_card_of_injOn (k + ·) (fun j hj => ?_)
    (fun _ _ _ _ hab => Nat.add_left_cancel hab)
  simp only [Finset.mem_coe, internalLoads, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
  unfold hasInternalRaw at hj ⊢
  rw [execTrace_add]
  cases hq : stepQuery p (execTrace p w (execTrace p w σL memL k).1
      (execTrace p w σL memL k).2 j).1 with
  | none => simp [hq] at hj
  | some a =>
    obtain ⟨j', hj', hw'⟩ := by simpa only [hq] using hj.2
    have := Finset.mem_Ico.mp hj'
    exact ⟨k + j', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (writesTo_execTrace_add ..).mp hw'⟩

/-- **Unconditional completeness of `evalHPV`.** Holds whenever `budget` is at least `hpvPhi` of
the internal-load count on `[L, R)`. -/
theorem evalHPV_complete (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : OracleExact p w x env L R σL memL)
    (hnf : ∀ j ≤ R - L, (execTrace p w σL memL j).1.isFaulted = false)
    (hmemB : ∀ j ≤ R - L, ∀ a, (execTrace p w σL memL j).2 a < 2 ^ w)
    (hB : hpvPhi (internalLoads p w (execTrace p w σL memL) 0 (R - L)).card ≤ budget) :
    (evalHPV p w x env L R targetA budget σL).ok = true := by
  generalize hE : (internalLoads p w (execTrace p w σL memL) 0 (R - L)).card = E at hB
  induction E using Nat.strong_induction_on generalizing env L R targetA budget σL memL with
  | ind E ih =>
  have hB2 : 2 ≤ budget := (hpvPhi_mono (Nat.zero_le E)).trans hB
  rw [evalHPV_eq]
  by_cases hRL : R ≤ L
  · simp [hRL, show σL.isFaulted = false from hnf 0 (Nat.zero_le _)]
  simp only [hRL, show ¬ budget < 2 by omega, ↓reduceIte]
  by_cases hbase : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = true
  · simp [hbase]
  simp only [hbase, Bool.false_eq_true, ↓reduceIte]
  set tr := execTrace p w σL memL
  have hE_pos : 1 ≤ E := Nat.pos_of_ne_zero fun h0 => hbase <|
    (evalBase_spec p w _ L R targetA σL memL hora).1.mpr ⟨hnf, fun j hj hr =>
      Finset.notMem_empty j ((Finset.card_eq_zero.mp (hE.trans h0)) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj⟩, hr⟩)⟩
  have hL2 := length_ge_two_of_internalLoads_pos p w tr (hE.symm ▸ hE_pos)
  simp only [show L + 2 ≤ R by omega, ↓reduceIte]
  obtain ⟨kMid, _, hkMidR, hE1, hE2, hEsum⟩ :=
    exists_balanced_three_way_split p w tr (hE.symm ▸ hE_pos)
  rw [hE] at hE1 hE2 hEsum
  set tMid := L + kMid
  have htR : tMid < R := by omega
  have hkMid_eq : tMid - L = kMid := by omega
  have hR_eq : tMid + 1 + (R - (tMid + 1)) = R := by omega
  set E1 := (internalLoads p w tr 0 kMid).card
  set E2 := (internalLoads p w tr (kMid + 1) (R - L)).card
  set M := (crossLoads p w tr 0 (tMid - L) (R - L)).card
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  have hmid_eval (Bleft : ℕ) (hB1 : hpvPhi E1 ≤ Bleft) :=
    have hS1 (a' : ℕ) : (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
        RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL) :=
      let hok1 := ih E1 (by omega) env L tMid a' Bleft σL memL (oracleExact_prefix hora htR.le)
        (fun j hj => hnf j (by omega)) (fun j hj => hmemB j (by omega)) (by rw [hkMid_eq]) hB1
      let ⟨h1, h2, h3, _⟩ := evalHPV_sound p w x env L tMid a' Bleft σL memL
        (oracleExact_prefix hora htR.le) hok1
      ⟨hok1, h1, h2, h3⟩
    have hnfM : (execTrace p w σL memL (L + kMid + 1 - L)).1.isFaulted = false := hnf _ (by omega)
    And.intro hS1 (by simpa only [hnfM, Bool.false_eq_true, ↓reduceIte] using
      (stepMidSplit_spec (Nat.le_add_right L kMid) htR hora hS1).1)
  have hS2_ih {env2 : List (OracleLayer r)} {B2 D tA' : ℕ} (hD : D ≤ R - (tMid + 1))
      (hB2' : hpvPhi E2 ≤ B2) (hora2 : OracleExact p w x env2 (tMid + 1) R σM mM) :
      (evalHPV p w x env2 (tMid + 1) (tMid + 1 + D) tA' B2 σM).ok = true := by
    have hle :
        (internalLoads p w (execTrace p w σM mM) 0 ((tMid + 1 + D) - (tMid + 1))).card ≤ E2 := by
      rw [Nat.add_sub_cancel_left]
      simpa only [σM, mM, tr, show tMid + 1 - L = kMid + 1 by omega] using
        internalLoads_execTrace_add_card_le (p := p) (w := w) σL memL (k := kMid + 1) (by omega)
    exact ih _ (by omega) env2 (tMid + 1) (tMid + 1 + D) tA' B2 σM mM
      (oracleExact_prefix hora2 (by omega))
      (fun j hj => execTrace_add p w σL memL (tMid + 1 - L) j ▸ hnf _ (by omega))
      (fun j hj => execTrace_add p w σL memL (tMid + 1 - L) j ▸ hmemB _ (by omega))
      rfl ((hpvPhi_mono hle).trans hB2')
  by_cases hC2_ok : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL).ok =
      true
  · simp [hC2_ok]
  rw [ite_eq_right hC2_ok]
  rcases hpvPhi_split hE_pos (hkMid_eq ▸ hEsum) with hphi1 | hphi2
  · set Bchild := budget - 2 - M
    have hhalf : hpvPhi (E / 2) ≤ Bchild := by omega
    obtain ⟨hS1, hsm⟩ := hmid_eval Bchild ((hpvPhi_mono hE1).trans hhalf)
    obtain ⟨code, hcode, hstrict, hlook, hora1⟩ := exists_c1_code_oracleExact
      (Nat.le_add_right L kMid) hora (hmemB _ (by omega)) (fun a' => (hS1 a').2.2.2)
    have hS2_ok (D : ℕ) (hD : D ≤ R - (tMid + 1)) (tA' : ℕ) :=
      hS2_ih (tA' := tA') hD ((hpvPhi_mono hE2).trans hhalf) hora1
    have hvc := verifyCrossCode_eq_true (Nat.le_add_right L kMid)
      (fun a' => ⟨(hS1 a').1, (hS1 a').2.2.2⟩) hstrict hlook hora1 (fun d hd => hS2_ok d hd.le)
    have hfin := hS2_ok (R - (tMid + 1)) le_rfl targetA
    rw [hR_eq] at hfin
    exact tryC1_ok_of_witness ((hpvPhi_mono (Nat.zero_le _)).trans hhalf) hkMidR hsm hcode hvc hfin
  · obtain ⟨hS1, hsm⟩ := hmid_eval (hpvPhi E1) le_rfl
    have hB2_ge : hpvPhi E2 ≤ budget - 2 - hpvPhi E1 := by omega
    exact absurd (tryC2_ok_of_witness (hpvPhi_mono (Nat.zero_le _))
      ((hpvPhi_mono (Nat.zero_le _)).trans hB2_ge) hkMidR hsm
      (hR_eq ▸ hS2_ih (D := R - (tMid + 1)) le_rfl hB2_ge
        (oracleExact_c2_layer (Nat.le_add_right L kMid) hora fun a' => (hS1 a').2.2.2))) hC2_ok

end MainProofs

end Cslib.WordRAM.HPV
