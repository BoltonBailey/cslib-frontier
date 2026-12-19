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
    by_cases hr : (firstOk n f).ok = true
    · obtain ⟨i, hi, e, o⟩ := ih hr
      exact ⟨i, by omega, by rw [ite_eq_left hr, e], o⟩
    · rw [ite_eq_right hr] at h ⊢
      exact ⟨n, Nat.lt_succ_self n, rfl, h⟩

/-- If `(f i).ok = true` for some `i < n`, then `(firstOk n f).ok = true`. -/
theorem firstOk_ok_of_mem {r n i : ℕ} {f : ℕ → EvalRet r} (hi : i < n) (h : (f i).ok = true) :
    (firstOk n f).ok = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [firstOk]
    by_cases hr : (firstOk n f).ok = true
    · rw [ite_eq_left hr]
      exact hr
    · rw [ite_eq_right hr]
      exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ h) (fun l => absurd (ih l) hr)

private lemma ok_ite_fail {r : ℕ} {P : Prop} [Decidable P] {e : EvalRet r}
    (h : (if P then EvalRet.fail else e).ok = true) :
    ¬ P ∧ (if P then EvalRet.fail else e) = e ∧ e.ok = true := by
  by_cases hP : P
  · simp [hP, EvalRet.fail] at h
  · exact ⟨hP, ite_eq_right hP, by simpa only [hP, ↓reduceIte] using h⟩

private lemma ok_option_elim_fail {r : ℕ} {α : Type*} {o : Option α} {f : α → EvalRet r}
    (h : (o.elim EvalRet.fail f).ok = true) :
    ∃ a, o = some a ∧ o.elim EvalRet.fail f = f a ∧ (f a).ok = true := by
  cases o with
  | none => simp [EvalRet.fail] at h
  | some a => exact ⟨a, rfl, rfl, h⟩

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
    · rw [ite_eq_left (by simp [hw.1, hw.2])]
      exact ⟨⟨fun _ => ⟨n, Nat.lt_succ_self n, hw⟩, fun _ => rfl⟩,
        by rw [hms, ite_eq_left hw.1, hw.2, Function.update_self]; rfl⟩
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hw)]
    refine ⟨⟨fun h => let ⟨j, hj, hjw⟩ := ih_iff.mp h; ⟨j, by omega, hjw⟩, fun ⟨j, hj, hjw⟩ => by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact absurd hjw hw
      exact ih_iff.mpr ⟨j, hlt, hjw⟩⟩, ?_⟩
    rw [hms]
    by_cases h1 : wr.hasWrite = true
    · rw [ite_eq_left h1, Function.update_of_ne (fun heq => hw ⟨h1, heq.symm⟩)]
      exact ih_mem
    rw [ite_eq_right h1]
    exact ih_mem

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
    cases h : σL.isFaulted
    · simp only [runWithOracle, h, Bool.false_eq_true, ↓reduceIte, true_iff, intervalWrite,
        forall_const]
      exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h, rfl, trivial⟩
    · simp only [runWithOracle, h, ↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff,
        false_implies, and_true]
      exact fun hnf => Bool.false_ne_true.symm (h ▸ hnf 0 le_rfl)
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
        have hnw : ∀ j' < n, ¬ writesTo p w tr j' a := fun j' hj' hw' =>
          hraw n (Nat.lt_succ_self n) (by
            unfold hasInternalRaw
            rw [hq]
            exact ⟨j', Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj'⟩, hw'⟩)
        have ⟨hiff, hmem⟩ := intervalWrite_spec p w σL memL a n
        have hf : (intervalWrite p w σL memL a n).1 = false :=
          Bool.eq_false_iff.mpr fun h => (hiff.mp h).elim fun j' ⟨hj', hw'⟩ => hnw j' hj' hw'
        exact (hora n (Nat.lt_succ_self n) a hq hnw).trans (by simp [tr, hmem, hf])
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hlv, hend]
    cases hres : stepAdvance p w (tr n).1
        (match stepQuery p (tr n).1 with | some a => (tr n).2 a | none => 0) with | mk σ' wr =>
    have hcpu : σ' = (tr (n + 1)).1 := (congrArg Prod.fst hres).symm
    have hwr : wr = stepWriteAt p w tr n := (congrArg Prod.snd hres).symm
    dsimp only
    cases hst : σ'.isFaulted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnf1 : ∀ j ≤ n + 1, (tr j).1.isFaulted = false := fun j hj =>
        (eq_or_lt_of_le hj).elim (fun h => h ▸ hcpu ▸ hst) (fun hlt => hnf_n j (by omega))
      by_cases hhit : (wr.hasWrite && decide (wr.addr = targetA)) = true
      · rw [ite_eq_left hhit]
        exact ⟨⟨fun _ => hnf1, fun _ => rfl⟩,
          fun _ => ⟨hcpu, by rw [intervalWrite, ← hwr, ite_eq_left hhit]⟩⟩
      · rw [ite_eq_right hhit]
        exact ⟨⟨fun _ => hnf1, fun _ => rfl⟩,
          fun _ => ⟨hcpu, by rw [intervalWrite, ← hwr, ite_eq_right hhit, hiw]⟩⟩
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
    | zero => intro _; simp [allOk]
    | succ D ih =>
      intro hD
      simp only [allOk, Bool.and_eq_true, ih (by omega), baseStepOk]
      constructor
      · rintro ⟨hprev, hok0, hload⟩
        have hrun := fun a => runWithOracle_spec p w ora L a σL memL D
          (fun j hj => (hprev j hj).2) (fun j hj => hora j (by omega))
        have hrawD : ¬ hasInternalRaw p w tr 0 D := by
          unfold hasInternalRaw
          rw [((hrun 0).2 hok0).1] at hload
          cases hq : stepQuery p (tr D).1 with
          | none => exact id
          | some a =>
            rw [hq] at hload
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hload
            rintro ⟨j', hj', hw'⟩
            exact not_writesTo_of_wrote_false p w ((hrun a).2 hload.1).2 hload.2 j'
              (Finset.mem_Ico.mp hj').2 hw'
        exact fun d hd => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hd)).elim
          (fun h => h ▸ ⟨(hrun 0).1.mp hok0 D le_rfl, hrawD⟩) (hprev d)
      · intro hall
        have hnfD : ∀ j ≤ D, (tr j).1.isFaulted = false := fun j hj => (hall j (by omega)).1
        have hrun := fun a => runWithOracle_spec p w ora L a σL memL D
          (fun j hj => (hall j (by omega)).2) (fun j hj => hora j (by omega))
        have hok0 := (hrun 0).1.mpr hnfD
        refine ⟨fun d hd => hall d (by omega), hok0, ?_⟩
        rw [((hrun 0).2 hok0).1]
        cases hq : stepQuery p (tr D).1 with
        | none => rfl
        | some a =>
          have hoka := (hrun a).1.mpr hnfD
          have hwf : (runWithOracle p w ora L a σL D).wrote = false :=
            Bool.eq_false_iff.mpr fun hw =>
              let ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w ((hrun a).2 hoka).2).mp hw
              (hall D (Nat.lt_succ_self D)).2 (by
                unfold hasInternalRaw
                rw [hq]
                exact ⟨j', Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj'⟩, hw'⟩)
          simp [hoka, hwf]
  unfold evalBase
  by_cases hnr : allOk (R - L) (baseStepOk p w ora L σL) = true
  · rw [ite_eq_left hnr]
    have hall := (hstep (R - L) le_rfl).mp hnr
    have hrun := runWithOracle_spec p w ora L targetA σL memL (R - L)
      (fun j hj => (hall j hj).2) hora
    exact ⟨⟨fun h => ⟨hrun.1.mp h, fun j hj => (hall j hj).2⟩, fun ⟨hnf, _⟩ => hrun.1.mpr hnf⟩,
      hrun.2⟩
  rw [ite_eq_right hnr]
  simp only [EvalRet.fail, Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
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
  by_cases hb : (!(e₂ env L tMid 0 Bleft σL).ok || (e₂ env L tMid 0 Bleft σL).endCPU.isFaulted) =
      true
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
  split_ifs with hB2
  · rfl
  refine firstOk_congr fun j _ => ?_
  rw [stepMidSplit_congr p w ora env L (L + j) (i + 2) σL
    (fun tA' => he env L (L + j) tA' (i + 2) σL (by omega))]
  cases stepMidSplit p w e₂ ora env L (L + j) (i + 2) σL with
  | none => rfl
  | some sm =>
    rcases sm with ⟨σM1, mw⟩
    simp only [Option.elim_some, combineSplit,
      he (.c2 L (L + j) (i + 2) σL mw :: env) (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1
        (by simp only [ancFree]; omega),
      he env L (L + j) targetA (i + 2) σL (by omega)]

private lemma tryC1_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r)
    (he : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      e₁ env' L' R' tA' B' σ' = e₂ env' L' R' tA' B' σ') :
    tryC1 p w e₁ ora env L R targetA budget σL = tryC1 p w e₂ ora env L R targetA budget σL := by
  refine firstOk_congr fun M hM => ?_
  dsimp only
  split_ifs with hBc
  · rfl
  refine firstOk_congr fun j _ => ?_
  rw [stepMidSplit_congr p w ora env L (L + j) (budget - 2 - M) σL
    (fun tA' => he env L (L + j) tA' (budget - 2 - M) σL (by omega))]
  cases stepMidSplit p w e₂ ora env L (L + j) (budget - 2 - M) σL with
  | none => rfl
  | some sm =>
    rcases sm with ⟨σM1, mw⟩
    refine firstOk_congr fun code _ => ?_
    have hvc : verifyCrossCode p w e₁ env L (L + j) R (budget - 2 - M) M code σL σM1 mw =
        verifyCrossCode p w e₂ env L (L + j) R (budget - 2 - M) M code σL σM1 mw := by
      simp only [verifyCrossCode]
      congr 1
      refine allOk_congr fun t _ => ?_
      rw [he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) (L + j + 1 + t) 0 (budget - 2 - M)
        σM1 (by simp only [ancFree]; omega)]
      split_ifs
      · rfl
      cases stepQuery p _ with
      | none => rfl
      | some a₂ =>
        dsimp only
        rw [he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) (L + j + 1 + t) a₂ (budget - 2 - M)
          σM1 (by simp only [ancFree]; omega), he env L (L + j) a₂ (budget - 2 - M) σL (by omega)]
    rw [hvc]
    cases verifyCrossCode p w e₂ env L (L + j) R (budget - 2 - M) M code σL σM1 mw
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, combineSplit,
      he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) R targetA (budget - 2 - M) σM1
        (by simp only [ancFree]; omega), he env L (L + j) targetA (budget - 2 - M) σL (by omega)]

private theorem evalCore_fuel_indep (x : List Bool) :
    ∀ k₁ k₂,
      (∀ env tau addr, ancFree env < k₁ → ancFree env < k₂ →
        oracleCore x (evalCore p w x k₁) env tau addr =
          oracleCore x (evalCore p w x k₂) env tau addr) ∧
      (∀ env L R targetA budget σL, budget + ancFree env < k₁ → budget + ancFree env < k₂ →
        evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL) := by
  suffices h : ∀ m k₁ k₂,
      (∀ env L R targetA budget σL, budget + ancFree env < m → m ≤ k₁ → m ≤ k₂ →
        evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL) ∧
      (∀ env tau addr, ancFree env < m → m ≤ k₁ → m ≤ k₂ →
        oracleCore x (evalCore p w x k₁) env tau addr =
          oracleCore x (evalCore p w x k₂) env tau addr) from
    fun k₁ k₂ => ⟨fun env tau addr h1 h2 =>
        (h (min k₁ k₂) k₁ k₂).2 env tau addr (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _),
      fun env L R targetA budget σL h1 h2 => (h (min k₁ k₂) k₁ k₂).1 env L R targetA budget σL
        (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _)⟩
  intro m
  induction m with
  | zero => intro _ _; exact ⟨fun _ _ _ _ _ _ h => by omega, fun _ _ _ h => by omega⟩
  | succ m ih =>
    intro k₁ k₂
    have hev_step : ∀ env L R targetA budget σL, budget + ancFree env < m + 1 → m + 1 ≤ k₁ →
        m + 1 ≤ k₂ → evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL := fun env L R tA budget σL hlt hk1 hk2 => by
      rcases k₁ with _ | k₁
      · omega
      rcases k₂ with _ | k₂
      · omega
      simp only [evalCore]
      by_cases hRL : R ≤ L
      · simp [hRL]
      by_cases hB2 : budget < 2
      · simp [hRL, hB2]
      simp only [hRL, hB2, ↓reduceIte]
      have hora_eq : oracleCore x (evalCore p w x k₁) env = oracleCore x (evalCore p w x k₂) env :=
        funext fun _ => funext fun _ => (ih k₁ k₂).2 env _ _ (by omega) (by omega) (by omega)
      have hev_sub : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
          evalCore p w x k₁ env' L' R' tA' B' σ' = evalCore p w x k₂ env' L' R' tA' B' σ' :=
        fun env' L' R' tA' B' σ' h' =>
          (ih k₁ k₂).1 env' L' R' tA' B' σ' (by omega) (by omega) (by omega)
      rw [hora_eq, tryC2_congr p w _ env L R tA budget σL hev_sub,
        tryC1_congr p w _ env L R tA budget σL hev_sub]
    refine ⟨hev_step, fun env tau addr hlt hk1 hk2 => ?_⟩
    induction env with
    | nil => rfl
    | cons lay rest ihr =>
      cases lay with
      | c1 hi V M code midWrite =>
        simp only [oracleCore]
        cases codeLookup hi V M code tau with
        | some _ => rfl
        | none =>
          dsimp only
          split_ifs
          · rfl
          · exact ihr hlt
      | c2 L tMid B1 σL midWrite =>
        simp only [ancFree] at hlt
        simp only [oracleCore, hev_step rest L tMid addr B1 σL (by omega) hk1 hk2]
        split_ifs <;> first | rfl | exact ihr (by omega)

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
  have hora_eq : oracleCore x (evalCore p w x (budget + ancFree env)) env = oracleHPV p w x env :=
    funext fun _ => funext fun _ => oracleCore_eq_oracleHPV (by omega)
  have hev : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      evalCore p w x (budget + ancFree env) env' L' R' tA' B' σ' =
        evalHPV p w x env' L' R' tA' B' σ' := fun _ _ _ _ _ _ h => evalCore_eq_evalHPV h
  rw [hora_eq, tryC2_congr p w _ env L R targetA budget σL hev,
    tryC1_congr p w _ env L R targetA budget σL hev]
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
  unfold oracleHPV
  simp only [oracleCore, ancFree]
  by_cases hm : (mw.hasWrite && decide (addr = mw.addr)) = true
  · rw [ite_eq_left hm, ite_eq_left hm]
  rw [ite_eq_right hm, ite_eq_right hm]
  set k := B1 + ancFree env + 1
  have h1 := evalCore_eq_evalHPV (p := p) (w := w) (x := x) (k := k)
    (env := env) (L := L) (R := tMid) (targetA := addr) (budget := B1) (σL := σL) (by omega)
  have h2 := oracleCore_eq_oracleHPV (p := p) (w := w) (x := x) (k := k)
    (env := env) (tau := tau) (addr := addr) (by omega)
  change (if (evalCore p w x k env L tMid addr B1 σL).wrote = true then
      (evalCore p w x k env L tMid addr B1 σL).val
      else oracleCore x (evalCore p w x k) env tau addr) =
    if (evalHPV p w x env L tMid addr B1 σL).wrote = true then
      (evalHPV p w x env L tMid addr B1 σL).val else oracleHPV p w x env tau addr
  rw [h1, h2]

private lemma oracleExact_prefix {env : List (OracleLayer r)} {L R R' : ℕ} {σL : CPUState r}
    {memL : ℕ → ℕ} (h : OracleExact p w x env L R σL memL) (hR' : R' ≤ R) :
    OracleExact p w x env L R' σL memL := fun d hd => h d (by omega)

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
  exact fun hwr => hnw2 (j - (tMid + 1 - L)) (by omega)
    (by simpa only [writesTo, stepWriteAt, execTrace_add] using hwr)

/-! ### Shared split helpers and Case 1 / Case 2 layer-exactness lemmas -/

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
  by_cases h1 : mw0.hasWrite = true
  · by_cases h2 : a' = mw0.addr <;> simp [h1, h2, hmem]
  simp [h1, hmem]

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
  have hstep_eq : tMid + 1 - L = (tMid - L) + 1 := by omega
  obtain ⟨h0ok, hnf1, hend0, _⟩ := hS1 0
  have h0st : (evalHPV p w x env L tMid 0 Bleft σL).endCPU.isFaulted = false :=
    hend0 ▸ hnf1 (tMid - L) le_rfl
  have hlv_eq : (match stepQuery p (tr (tMid - L)).1 with
      | some aM =>
        let rm := evalHPV p w x env L tMid aM Bleft σL
        if rm.wrote then rm.val else oracleHPV p w x env tMid aM
      | none => 0) =
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0) := by
    cases hq : stepQuery p (tr (tMid - L)).1 with
    | none => rfl
    | some aM =>
      dsimp only
      have hmem := (intervalWrite_spec p w σL memL aM (tMid - L)).2
      rw [← (hS1 aM).2.2.2] at hmem
      rw [hmem]
      cases hw : (evalHPV p w x env L tMid aM Bleft σL).wrote
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnw := not_writesTo_of_wrote_false p w (hS1 aM).2.2.2 hw
        simpa only [Nat.add_sub_cancel' hLt] using hora (tMid - L) (by omega) aM hq hnw
      · rfl
  have hsm_unfold : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
      let res := stepAdvance p w (tr (tMid - L)).1
        (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)
      if res.1.isFaulted then none else some (res.1, res.2) := by
    unfold stepMidSplit
    rw [ite_eq_right (by simp [h0ok, h0st]), hend0, hlv_eq]
  have hcpu_eq : (stepAdvance p w (tr (tMid - L)).1
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)).1 =
      (tr (tMid + 1 - L)).1 := by rw [hstep_eq]; rfl
  have hwr_eq : (stepAdvance p w (tr (tMid - L)).1
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)).2 =
      stepWriteAt p w tr (tMid - L) := rfl
  exact ⟨by rw [hsm_unfold]; simp only [hcpu_eq, hwr_eq], fun hst2 j hj =>
    (eq_or_lt_of_le hj).elim (· ▸ hst2) (fun hlt => hnf1 j (by omega))⟩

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
  by_cases hmw1 : ((stepWriteAt p w (execTrace p w σL memL) (tMid - L)).hasWrite &&
      decide (a = (stepWriteAt p w (execTrace p w σL memL) (tMid - L)).addr)) = true
  · rw [ite_eq_left hmw1, ite_eq_left hmw1]
  rw [ite_eq_right hmw1, ite_eq_right hmw1]
  by_cases hw1 : (evalHPV p w x env L tMid a B1 σL).wrote = true
  · rw [ite_eq_left hw1, ite_eq_left hw1]
  rw [ite_eq_right hw1, ite_eq_right hw1]
  have hiff1 := wrote_iff_of_intervalWrite p w (hS1 a)
  exact oracleExact_suffix_lift hora hLt hd hq hnw2
    (fun ⟨h1, h2⟩ => hmw1 (by simp [h1, h2]))
    (fun j hj hwj => hw1 (hiff1.mpr ⟨j, hj, hwj⟩))

private lemma combineSplit_spec {env env2 : List (OracleLayer r)} {L tMid R targetA Bleft B2 : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hnfM : ∀ j ≤ tMid + 1 - L, (execTrace p w σL memL j).1.isFaulted = false)
    (h1t : ((evalHPV p w x env L tMid targetA Bleft σL).wrote,
      (evalHPV p w x env L tMid targetA Bleft σL).val) =
        intervalWrite p w σL memL targetA (tMid - L))
    (h2 : ∀ tA',
      (evalHPV p w x env2 (tMid + 1) R tA' B2 (execTrace p w σL memL (tMid + 1 - L)).1).ok = true)
    (h2s : RetMatches p w (tMid + 1) R targetA (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2
      (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) :
    let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
    RetMatches p w L R targetA σL memL
      (combineSplit (evalHPV p w x) env L tMid targetA Bleft σL mw
        (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) ∧
    ∀ tA', (combineSplit (evalHPV p w x) env L tMid tA' Bleft σL mw
      (evalHPV p w x env2 (tMid + 1) R tA' B2 (execTrace p w σL memL (tMid + 1 - L)).1)).ok =
        true := by
  set tr := execTrace p w σL memL
  set mw := stepWriteAt p w tr (tMid - L)
  set r2 := evalHPV p w x env2 (tMid + 1) R targetA B2 (tr (tMid + 1 - L)).1
  have hsplit : R - L = (tMid + 1 - L) + (R - (tMid + 1)) := by omega
  obtain ⟨hnf2, hend2, hiw2⟩ := h2s
  have hr2_ok : r2.ok = true := h2 targetA
  have hiw_all : intervalWrite p w σL memL targetA (R - L) =
      if r2.wrote then (r2.wrote, r2.val)
      else if mw.hasWrite && decide (targetA = mw.addr) then (true, mw.val)
      else ((evalHPV p w x env L tMid targetA Bleft σL).wrote,
        (evalHPV p w x env L tMid targetA Bleft σL).val) := by
    rw [hsplit, intervalWrite_add, ← hiw2]
    cases r2.wrote
    · simp only [Bool.false_eq_true, ↓reduceIte, show tMid + 1 - L = (tMid - L) + 1 by omega,
        intervalWrite, ← h1t]
      by_cases h1 : mw.hasWrite = true <;> by_cases h2 : targetA = mw.addr <;>
        simp [mw, tr, h1, h2, eq_comm]
    · simp
  refine ⟨⟨fun j hj => (le_or_gt j (tMid + 1 - L)).elim (hnfM j) fun hgt => by
      rw [show j = (tMid + 1 - L) + (j - (tMid + 1 - L)) by omega, execTrace_add]
      exact hnf2 (j - (tMid + 1 - L)) (by omega),
    by simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
       rw [hsplit, execTrace_add]
       split_ifs <;> exact hend2,
    by simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hiw_all]
       split_ifs <;> rfl⟩, fun tA' => combineSplit_ok_iff.mpr (h2 tA')⟩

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
  have hind : ∀ D ≤ R - (tMid + 1), OracleExact p w x env1 (tMid + 1) (tMid + 1 + D) σM mM := by
    intro D
    induction D with
    | zero => intro _ d hd; omega
    | succ D ihD =>
      intro hD d hd a hq hnw2
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (show d < D + 1 by omega)) with hlt | rfl
      · exact ihD (by omega) d (by omega) a hq hnw2
      have hprev := ihD (by omega)
      obtain ⟨hbad, hdt⟩ := hguard (hvc.2 d (by omega))
      have hs := hsub hprev (by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
        exact hbad.1)
      rw [Nat.add_sub_cancel_left] at hs
      rw [hs.1, hq] at hdt
      dsimp only at hdt
      obtain ⟨hrlf, hdt⟩ := hguard hdt
      have hrl := hsub hprev (by simpa only [Bool.not_eq_false'] using hrlf)
      rw [Nat.add_sub_cancel_left] at hrl
      have hrl_w : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) a Bchild σM).wrote = false :=
        Bool.eq_false_iff.mpr fun h =>
          let ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl.2).mp h; hnw2 j' hj' hw'
      rw [hmemM a, oracleHPV_c1]
      by_cases hmw_a : (mw.hasWrite && decide (a = mw.addr)) = true
      · rw [ite_eq_left (by simp [hmw_a])] at hdt
        simp [Option.isNone_iff_eq_none.mp hdt, hmw_a]
      rw [ite_eq_right (by rw [hrl_w]; simp [hmw_a])] at hdt
      obtain ⟨_, hdt⟩ := hguard hdt
      rw [of_decide_eq_true hdt]
      cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
      · simp only [Bool.false_eq_true, ↓reduceIte, hmw_a]
        exact oracleExact_suffix_lift hora hLt (by omega) hq hnw2
          (fun ⟨h1, h2⟩ => hmw_a (by simp [mw, tr, h1, h2]))
          (not_writesTo_of_wrote_false p w (hS1 a) hw1)
      · simp [hmw_a]
  exact fun d hd => hind (R - (tMid + 1)) le_rfl d (by omega)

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
  set tr := execTrace p w σL memL
  have hsub : ∀ {env' L' R' tA' B' σL'} {memL' : ℕ → ℕ},
      B' + ancFree env' < K → OracleExact p w x env' L' R' σL' memL' →
      (evalHPV p w x env' L' R' tA' B' σL').ok = true →
      RetMatches p w L' R' tA' σL' memL' (evalHPV p w x env' L' R' tA' B' σL') ∧
      ∀ tA'', (evalHPV p w x env' L' R' tA'' B' σL').ok = true := fun hlt ho hk =>
    let ⟨h1, h2, h3, h4⟩ := ih _ hlt _ _ _ _ _ _ _ ho hk rfl
    ⟨⟨h1, h2, h3⟩, h4⟩
  rw [evalHPV_eq] at hok ⊢
  by_cases hRL : R ≤ L
  · simp only [hRL, ↓reduceIte, Nat.sub_eq_zero_of_le hRL, intervalWrite] at hok ⊢
    cases hst2 : σL.isFaulted
    · exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ hst2, rfl, rfl,
        fun _ => by rw [evalHPV_eq]; simp [hRL, hst2]⟩
    · simp [hst2, EvalRet.fail] at hok
  by_cases hB2 : budget < 2
  · simp [hRL, hB2, EvalRet.fail] at hok
  simp only [hRL, hB2, ↓reduceIte] at hok ⊢
  have hbs := fun tA' => evalBase_spec p w (oracleHPV p w x env) L R tA' σL memL hora
  by_cases hbase : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = true
  · simp only [hbase, ↓reduceIte]
    have ⟨hnf, hraw⟩ := (hbs targetA).1.mp hbase
    have ⟨hend, hiw⟩ := (hbs targetA).2 hbase
    exact ⟨hnf, hend, hiw, fun tA' => by
      rw [evalHPV_eq]
      simp [hRL, hB2, (hbs tA').1.mpr ⟨hnf, hraw⟩]⟩
  simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hL2 : L + 2 ≤ R
  swap
  · simp [hL2, EvalRet.fail] at hok
  simp only [hL2, ↓reduceIte] at hok ⊢
  have hmid := fun {tMid Bleft : ℕ} {σM1 : CPUState r} {mw : WriteInfo}
      (hLt : L ≤ tMid) (htR : tMid < R) (hBl : Bleft < budget)
      (hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
        some (σM1, mw)) => by
    have hr1 : (evalHPV p w x env L tMid 0 Bleft σL).ok = true := by
      unfold stepMidSplit at hsm
      cases h : (evalHPV p w x env L tMid 0 Bleft σL).ok <;> simp_all
    have hS1 : ∀ a', (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
        RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL) := fun a' =>
      let hta := (hsub (by omega) (oracleExact_prefix hora htR.le) hr1).2 a'
      ⟨hta, (hsub (by omega) (oracleExact_prefix hora htR.le) hta).1⟩
    have hsp := stepMidSplit_spec hLt htR hora hS1
    rw [hsp.1] at hsm
    cases hf : (execTrace p w σL memL (tMid + 1 - L)).1.isFaulted
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsm
      exact And.intro (fun a' => (hS1 a').2.2.2)
        (And.intro (hsp.2 hf) (And.intro hsm.1.symm hsm.2.symm))
    · simp [hf] at hsm
  have hta_split : ∀ {tA'},
      ((tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true ∨
       (tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true) →
      (evalHPV p w x env L R tA' budget σL).ok = true := fun hor => by
    rw [evalHPV_eq]
    simp only [hRL, hB2, hL2, ↓reduceIte]
    split_ifs <;> simp_all
  by_cases hC2 : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL).ok =
      true
  · rw [ite_eq_left hC2]
    obtain ⟨i, hi, hfo1, hok1⟩ := firstOk_spec hC2
    obtain ⟨hB2', hite1, hok1⟩ := ok_ite_fail hok1
    obtain ⟨j, hj, hfo2, hok2⟩ := firstOk_spec hok1
    obtain ⟨⟨σM1, mw⟩, hsm, hmat, hok2⟩ := ok_option_elim_fail hok2
    rw [tryC2, hfo1, hite1, hfo2, hmat]
    obtain ⟨hS1, hnfM, rfl, rfl⟩ := hmid (by omega) (by omega) (by omega) hsm
    have h2s := hsub (by simp only [ancFree]; omega)
      (oracleExact_c2_layer (by omega) hora hS1) (combineSplit_ok_iff.mp hok2)
    obtain ⟨⟨hnf, hend, hiw⟩, hta'⟩ :=
      combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) h2s.2 h2s.1
    refine ⟨hnf, hend, hiw, fun tA' => hta_split (Or.inl (firstOk_ok_of_mem hi ?_))⟩
    simpa only [hB2', ↓reduceIte] using firstOk_ok_of_mem hj (by
      simpa only [hsm, Option.elim_some] using hta' tA')
  · rw [ite_eq_right hC2] at hok ⊢
    obtain ⟨M, hM, hfoM, hokM⟩ := firstOk_spec hok
    obtain ⟨hBc, hiteM, hokM⟩ := ok_ite_fail hokM
    obtain ⟨j, hj, hfoj, hokj⟩ := firstOk_spec hokM
    obtain ⟨⟨σM1, mw⟩, hsm, hmat, hokj⟩ := ok_option_elim_fail hokj
    obtain ⟨code, hcode, hfoc, hokc⟩ := firstOk_spec hokj
    obtain ⟨hvc', hitec, hokc⟩ := ok_ite_fail hokc
    have hvc : verifyCrossCode p w (evalHPV p w x) env L (L + j) R (budget - 2 - M) M code
        σL σM1 mw = true := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hvc'
    rw [tryC1, hfoM, hiteM, hfoj, hmat]
    dsimp only
    rw [hfoc, hitec]
    obtain ⟨hS1, hnfM, rfl, rfl⟩ := hmid (by omega) (by omega) (by omega) hsm
    have hora1 := verifyCrossCode_oracleExact (by omega) hora hS1 hvc
      (fun ho' hk' =>
        let hs := (hsub (by simp only [ancFree]; omega) ho' hk').1
        ⟨hs.2.1, hs.2.2⟩)
    have h2s := hsub (by simp only [ancFree]; omega) hora1 (combineSplit_ok_iff.mp hokc)
    obtain ⟨⟨hnf, hend, hiw⟩, hta'⟩ :=
      combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) h2s.2 h2s.1
    refine ⟨hnf, hend, hiw, fun tA' => hta_split (Or.inr (firstOk_ok_of_mem hM ?_))⟩
    simpa only [hBc, ↓reduceIte] using firstOk_ok_of_mem hj (by
      simpa only [hsm, Option.elim_some] using firstOk_ok_of_mem hcode (by
        simpa only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hta' tA'))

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
  set tr := execTrace p w σL memL
  set kMid := tMid - L
  have hk1 : tMid + 1 - L = kMid + 1 := by omega
  have htr_d : tr (kMid + 1 + d) = execTrace p w (tr (tMid + 1 - L)).1 (tr (tMid + 1 - L)).2 d := by
    rw [← hk1]; exact execTrace_add p w σL memL (tMid + 1 - L) d
  have hwr : ∀ j, stepWriteAt p w tr (kMid + 1 + j) =
      stepWriteAt p w (execTrace p w (tr (tMid + 1 - L)).1 (tr (tMid + 1 - L)).2) j := fun j => by
    simp only [stepWriteAt, tr, ← hk1, execTrace_add]
  have hmw : ((stepWriteAt p w tr kMid).hasWrite && decide (a = (stepWriteAt p w tr kMid).addr)) =
      false ↔ ¬ writesTo p w tr kMid a := by
    simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, writesTo,
      eq_comm (a := a)]
  simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico, htr_d, hq, Nat.le_add_right,
    show kMid + 1 + d < R - L by omega, true_and, Nat.zero_le,
    wrote_iff_of_intervalWrite p w (hS1 a), hmw]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj hwj =>
      h3 ⟨kMid + 1 + j, ⟨by omega, by omega⟩, by simpa only [writesTo, hwr] using hwj⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ⟨τ'', hτ'', hw''⟩ =>
      h3 (τ'' - (kMid + 1)) (by omega) (by
        rw [show τ'' = (kMid + 1) + (τ'' - (kMid + 1)) by omega] at hw''
        simpa only [writesTo, hwr] using hw'')⟩⟩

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
  set kMid := tMid - L
  set M := (crossLoads p w tr 0 kMid (R - L)).card
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  set mw := stepWriteAt p w tr kMid
  set crImg := (crossLoads p w tr 0 kMid (R - L)).image (L + ·)
  have hcrCard : crImg.card = M :=
    Finset.card_image_of_injective _ fun _ _ => Nat.add_left_cancel
  obtain ⟨code, hcode_lt, hstrict, hlook_raw⟩ := exists_finset_code (lo := tMid + 1) (hi := R)
    crImg (fun τ => mM ((stepQuery p (tr (τ - L)).1).getD 0)) (fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hτ
      simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico] at hj
      exact ⟨by omega, by omega, hmemB _⟩)
  rw [hcrCard] at hcode_lt hstrict hlook_raw
  have hlookup : ∀ d < R - (tMid + 1), codeLookup R (2 ^ w) M code (tMid + 1 + d) =
      if kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) then
        some (mM ((stepQuery p (tr (kMid + 1 + d)).1).getD 0)) else none := fun d _ => by
    rw [hlook_raw (tMid + 1 + d)]
    have hmi : tMid + 1 + d ∈ crImg ↔ kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) :=
      ⟨fun h => let ⟨j, hj, e⟩ := Finset.mem_image.mp h; show kMid + 1 + d = j by omega ▸ hj,
       fun h => Finset.mem_image.mpr ⟨kMid + 1 + d, h, by omega⟩⟩
    by_cases h : kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L)
    · simp [h, hmi.mpr h, show tMid + 1 + d - L = kMid + 1 + d by omega]
    simp [h, mt hmi.mp h]
  refine ⟨code, hcode_lt, hstrict, hlookup, fun d hd a hq hnw2 => ?_⟩
  have hcr := mem_crossLoads_iff_of_query hLt hd hS1 hq
  dsimp only [tr, mw, kMid] at hcr
  change _ = mM a
  rw [hmemM a, oracleHPV_c1, hlookup d hd]
  by_cases hmw_a : ((stepWriteAt p w tr kMid).hasWrite &&
      decide (a = (stepWriteAt p w tr kMid).addr)) = true
  · have hnc : kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) := fun hc =>
      Bool.false_ne_true ((hcr.mp hc).2.1.symm.trans hmw_a)
    simp only [hnc, ↓reduceIte, mw, hmw_a]
  cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
  · have hnc : kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) := fun hc =>
      Bool.false_ne_true (hw1.symm.trans (hcr.mp hc).1)
    simp only [hnc, ↓reduceIte, mw, hmw_a, Bool.false_eq_true]
    exact oracleExact_suffix_lift hora hLt hd hq hnw2
      (fun ⟨h1, h2⟩ => hmw_a (by simp only [tr, kMid, h1, h2, decide_true, Bool.and_self]))
      (not_writesTo_of_wrote_false p w (hS1 a) hw1)
  · have hic : kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) :=
      hcr.mpr ⟨hw1, Bool.eq_false_iff.mpr hmw_a, hnw2⟩
    have htr_d : tr (kMid + 1 + d) =
        execTrace p w (tr (tMid + 1 - L)).1 (tr (tMid + 1 - L)).2 d := by
      rw [show kMid + 1 = tMid + 1 - L by omega]
      exact execTrace_add p w σL memL (tMid + 1 - L) d
    simp only [hic, ↓reduceIte, htr_d, hq, Option.getD_some, hmemM a, mw, hmw_a, hw1,
      Bool.false_eq_true]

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
  set tr := execTrace p w σL memL
  set kMid := tMid - L
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  set mw := stepWriteAt p w tr kMid
  set env1 := OracleLayer.c1 R (2 ^ w) M code mw :: env
  simp only [verifyCrossCode, hstrict, Bool.true_and, allOk_eq_true_iff]
  intro d hd
  have htr_d : tr (kMid + 1 + d) = execTrace p w σM mM d := by
    rw [show kMid + 1 = tMid + 1 - L by omega]
    exact execTrace_add p w σL memL (tMid + 1 - L) d
  have hS2_s := fun tA' => evalHPV_sound p w x env1 (tMid + 1) (tMid + 1 + d) tA' Bchild σM mM
    (oracleExact_prefix hora1 (by omega)) (hS2 d hd tA')
  have hrs_end : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) 0 Bchild σM).endCPU =
      (execTrace p w σM mM d).1 := by simpa only [Nat.add_sub_cancel_left] using (hS2_s 0).2.1
  have hrs_st : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) 0 Bchild σM).endCPU.isFaulted =
      false := hrs_end ▸ (hS2_s 0).1 d (by omega)
  rw [ite_eq_right (by rw [hS2 d hd 0, hrs_st]; decide), hrs_end]
  cases hq : stepQuery p (execTrace p w σM mM d).1 with
  | none =>
    rw [hlookup d hd]
    simp [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by simp [crossLoads, htr_d, hq]]
  | some a₂ =>
    have hrl_iw := Nat.add_sub_cancel_left (tMid + 1) d ▸ (hS2_s a₂).2.2.1
    have hcr := mem_crossLoads_iff_of_query hLt hd (fun a' => (hS1 a').2) hq
    dsimp only [tr, mw, kMid] at hcr
    dsimp only
    rw [ite_eq_right (by rw [hS2 d hd a₂]; decide), hlookup d hd]
    cases hmw_a : (mw.hasWrite && decide (a₂ = mw.addr))
    · cases hrlw : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) a₂ Bchild σM).wrote
      · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, (hS1 a₂).1, Bool.not_true]
        have hnw2 := not_writesTo_of_wrote_false p w hrl_iw hrlw
        cases hw1 : (evalHPV p w x env L tMid a₂ Bchild σL).wrote
        · have hnc : kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) := fun hc =>
            Bool.false_ne_true (hw1.symm.trans (hcr.mp hc).1)
          simp only [hnc, Bool.false_eq_true, ↓reduceIte, decide_true]
        · have hic : kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) := hcr.mpr ⟨hw1, hmw_a, hnw2⟩
          simp [hic, htr_d, hq, hmemM a₂, hmw_a, hw1]
      · obtain ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl_iw).mp hrlw
        have hnc : kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) := fun hc =>
          (hcr.mp hc).2.2 j' hj' hw'
        simp only [Bool.true_or, ↓reduceIte, hnc, Option.isNone_none]
    · have hnc : kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) := fun hc =>
        Bool.false_ne_true ((hcr.mp hc).2.1.symm.trans hmw_a)
      simp only [Bool.or_true, ↓reduceIte, hnc, Option.isNone_none]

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
    exact ⟨k + j', Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by simpa only [writesTo, stepWriteAt, execTrace_add] using hw'⟩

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
      let hs1 := evalHPV_sound p w x env L tMid a' Bleft σL memL
        (oracleExact_prefix hora htR.le) hok1
      ⟨hok1, hs1.1, hs1.2.1, hs1.2.2.1⟩
    let hsp := stepMidSplit_spec (Nat.le_add_right L kMid) htR hora hS1
    let hnfM : (execTrace p w σL memL (L + kMid + 1 - L)).1.isFaulted = false := hnf _ (by omega)
    And.intro hS1 (by simpa only [hnfM, Bool.false_eq_true, ↓reduceIte] using hsp.1)
  have hS2_ih : ∀ {env2 : List (OracleLayer r)} {B2 D tA' : ℕ}, D ≤ R - (tMid + 1) →
      hpvPhi E2 ≤ B2 → OracleExact p w x env2 (tMid + 1) R σM mM →
      (evalHPV p w x env2 (tMid + 1) (tMid + 1 + D) tA' B2 σM).ok = true :=
    fun {env2 B2 D tA'} hD hB2' hora2 => by
      have hle : (internalLoads p w (execTrace p w σM mM) 0 ((tMid + 1 + D) - (tMid + 1))).card ≤
          E2 := by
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
    have hhalf_le : hpvPhi (E / 2) ≤ Bchild := by omega
    have hBc2 : 2 ≤ Bchild := (hpvPhi_mono (Nat.zero_le _)).trans hhalf_le
    obtain ⟨hS1, hsm_eq⟩ := hmid_eval Bchild ((hpvPhi_mono hE1).trans hhalf_le)
    obtain ⟨code, hcode_lt, hstrict, hlookup, hora1⟩ := exists_c1_code_oracleExact
      (Nat.le_add_right L kMid) hora (hmemB _ (by omega)) (fun a' => (hS1 a').2.2.2)
    have hS2_ok (D : ℕ) (hD : D ≤ R - (tMid + 1)) (tA' : ℕ) :=
      hS2_ih (tA' := tA') hD ((hpvPhi_mono hE2).trans hhalf_le) hora1
    have hvc_true := verifyCrossCode_eq_true (Nat.le_add_right L kMid)
      (fun a' => ⟨(hS1 a').1, (hS1 a').2.2.2⟩) hstrict hlookup
      hora1 (fun d hd tA' => hS2_ok d hd.le tA')
    refine firstOk_ok_of_mem (i := M) (by omega) ?_
    simp only [show ¬ budget - 2 - M < 2 by omega, ↓reduceIte]
    refine firstOk_ok_of_mem (i := kMid) hkMidR ?_
    rw [hsm_eq, Option.elim_some]
    refine firstOk_ok_of_mem (i := code) hcode_lt ?_
    dsimp only [Bchild, M, tr, tMid] at hvc_true ⊢
    simp only [hvc_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfin := hS2_ok (R - (tMid + 1)) le_rfl targetA
    rw [hR_eq] at hfin
    exact combineSplit_ok_iff.mpr hfin
  · refine absurd ?_ hC2_ok
    set B1 := hpvPhi E1
    have hB1_ge2 : 2 ≤ B1 := hpvPhi_mono (Nat.zero_le E1)
    have hB2_ge : hpvPhi E2 ≤ budget - 2 - B1 := by omega
    have hB2_ge2 : 2 ≤ budget - 2 - B1 := (hpvPhi_mono (Nat.zero_le E2)).trans hB2_ge
    obtain ⟨hS1, hsm_eq⟩ := hmid_eval B1 le_rfl
    have hora2 := oracleExact_c2_layer (Nat.le_add_right L kMid) hora (fun a' => (hS1 a').2.2.2)
    refine firstOk_ok_of_mem (i := B1 - 2) (by omega) ?_
    simp only [show B1 - 2 + 2 = B1 by omega, show ¬ budget - 2 - B1 < 2 by omega, ↓reduceIte]
    refine firstOk_ok_of_mem (i := kMid) hkMidR ?_
    rw [hsm_eq, Option.elim_some]
    exact combineSplit_ok_iff.mpr (hR_eq ▸ hS2_ih (D := R - (tMid + 1)) le_rfl hB2_ge hora2)

end MainProofs

end Cslib.WordRAM.HPV
