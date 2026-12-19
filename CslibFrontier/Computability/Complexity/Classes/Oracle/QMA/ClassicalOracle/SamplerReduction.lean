/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.CircuitCompile
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.StrongYes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Cumulative `U`-Only Sampler (Section 6.2)

This module constructs the coherent `v`-round `U`-only cumulative sampler `CumulativeSampler` of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026], Section 6,
compiling a classical-witness `(S, U)` verifier (via `CircuitCompile`) into a `(v * T + 1)`-query
`u`-only quantum algorithm that outputs `v` distinct elements of `s` with probability at least
`2 ^ (-q) * (1 / (36 * T ^ 2)) ^ v`.

## Main results

* `Cslib.Complexity.ClassicalOracleQMA.norm_cumInitState` and
  `Cslib.Complexity.ClassicalOracleQMA.normBound_cumStepU`: unit-norm initial state and unitary
  step operators of the coherent sampler.
* `Cslib.Complexity.ClassicalOracleQMA.cumulative_sampler_lower_bound`: coherent `v`-round
  `U`-only cumulative sampler making `v * T + 1` phase queries to `u` and outputting `v` distinct
  elements of `s` with probability at least `2 ^ (-q) * (1 / (36 * T ^ 2)) ^ v`
  ([BostanciHaferkampNirkheZhandry2026], Theorem 6.2 / `thm:formal-removal-of-S`).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 6
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Matrix Cslib.BitString Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Quantum.CompressedOracle.SecondQuantization
open scoped BigOperators ComplexOrder InnerProductSpace

section CumulativeSampler

/-- Non-query workspace of the coherent `v`-round cumulative sampler holding the active circuit
register, classical witness, stop-query schedule, recorded guesses, and stashed round states. -/
structure CumWork (n m q T v : ℕ) where
  /-- Active `m`-qubit circuit register. -/
  circuit : Fin m → Bool
  /-- Classical witness register (`q` bits). -/
  witness : Fin q → Bool
  /-- Per-round stop-query schedule `J : Fin v → Fin T`. -/
  stopTimes : Fin v → Fin T
  /-- Recorded `n`-bit guesses `g : Fin v → BitString n`. -/
  guesses : Fin v → BitString n
  /-- Stashed active `SUState` registers from completed rounds. -/
  trash : Fin v → SUState n m
  deriving DecidableEq

/-- Canonical `Fintype` instance on `CumWork` transported from the underlying 5-tuple. -/
instance instFintypeCumWork (n m q T v : ℕ) : Fintype (CumWork n m q T v) :=
  Fintype.ofEquiv
    ((Fin m → Bool) × (Fin q → Bool) × (Fin v → Fin T) ×
      (Fin v → BitString n) × (Fin v → SUState n m))
    { toFun := fun ⟨z, w, J, g, tr⟩ => ⟨z, w, J, g, tr⟩
      invFun := fun ⟨z, w, J, g, tr⟩ => (z, w, J, g, tr)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Full Hilbert-space basis of the coherent cumulative sampler (`(Bool × BitString n) × W`). -/
abbrev CumState (n m q T v : ℕ) := (Bool × BitString n) × CumWork n m q T v

/-- History record `(witness, stopTimes, guesses, trash)` held alongside the active `SUState`. -/
private structure CumHist (n m q T v : ℕ) where
  witness : Fin q → Bool
  stopTimes : Fin v → Fin T
  guesses : Fin v → BitString n
  trash : Fin v → SUState n m
  deriving DecidableEq

private def cumHistEquiv (n m q T v : ℕ) :
    CumHist n m q T v ≃
      (Fin q → Bool) × (Fin v → Fin T) × (Fin v → BitString n) × (Fin v → SUState n m) where
  toFun := fun ⟨w, J, g, tr⟩ => (w, J, g, tr)
  invFun := fun ⟨w, J, g, tr⟩ => ⟨w, J, g, tr⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeCumHist (n m q T v : ℕ) : Fintype (CumHist n m q T v) :=
  Fintype.ofEquiv _ (cumHistEquiv n m q T v).symm

/-- Reassociate `CumState n m q T v` into `SUState n m × CumHist n m q T v`. -/
private def cumEquiv (n m q T v : ℕ) :
    CumState n m q T v ≃ SUState n m × CumHist n m q T v where
  toFun s := ((s.1, s.2.circuit), ⟨s.2.witness, s.2.stopTimes, s.2.guesses, s.2.trash⟩)
  invFun p := (p.1.1, ⟨p.1.2, p.2.witness, p.2.stopTimes, p.2.guesses, p.2.trash⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extract the `v` recorded guesses from a `CumState`. -/
@[expose] def cumGuesses {n m q T v : ℕ} : CumState n m q T v → Fin v → BitString n :=
  fun s => s.2.guesses

/-- The set `Δ_r(g) = {g 0, …, g (r - 1)}` of strings guessed prior to round `r`. -/
private def prevSet {n v : ℕ} (r : ℕ) (g : Fin v → BitString n) : BitString n → Bool :=
  fun x => decide (∃ k : Fin v, k.val < r ∧ g k = x)

private theorem prevSet_subset_of_mem {n v : ℕ} {r : ℕ} {g : Fin v → BitString n}
    {S : BitString n → Bool} (hg : ∀ k : Fin v, k.val < r → S (g k) = true) :
    ∀ x, prevSet r g x = true → S x = true := by
  intro x hx
  simp only [prevSet, decide_eq_true_eq] at hx
  obtain ⟨k, hkr, rfl⟩ := hx
  exact hg k hkr

private theorem card_prevSet_le {n v : ℕ} (r : ℕ) (hr : r ≤ v) (g : Fin v → BitString n) :
    (univ.filter fun x => prevSet r g x = true).card ≤ r := by
  have hsub : (univ.filter fun x => prevSet r g x = true) ⊆
      (univ.filter fun k : Fin v => k.val < r).image g := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, prevSet, decide_eq_true_eq] at hx
    obtain ⟨k, hkr, rfl⟩ := hx
    exact Finset.mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hkr⟩, rfl⟩
  have hcard_lt : (univ.filter fun k : Fin v => k.val < r).card = r := by
    have hbij : (univ.filter fun k : Fin v => k.val < r).card = (univ : Finset (Fin r)).card := by
      refine Finset.card_bij
        (fun k hk => (⟨k.val, (mem_filter.mp hk).2⟩ : Fin r))
        (fun _ _ => mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (congrArg (Fin.val (n := r)) h)) ?_
      intro i _
      exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    simpa using hbij
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hcard_lt.le)

private theorem prevSet_snoc_castSucc {n r : ℕ} (g : Fin r → BitString n) (x : BitString n)
    (k : Fin r) :
    prevSet k.castSucc.val (Fin.snoc g x) = prevSet k.val g := by
  funext y
  simp only [prevSet, Fin.val_castSucc, decide_eq_decide]
  refine ⟨fun ⟨i, hi, heq⟩ => ?_, fun ⟨i, hi, heq⟩ => ?_⟩
  · have hilt : i.val < r := lt_trans hi k.isLt
    have hi_eq : (⟨i.val, hilt⟩ : Fin r).castSucc = i := Fin.ext rfl
    rw [← hi_eq, Fin.snoc_castSucc] at heq
    exact ⟨⟨i.val, hilt⟩, hi, heq⟩
  · exact ⟨i.castSucc, hi, by simpa using heq⟩

private theorem prevSet_snoc_last {n r : ℕ} (g : Fin r → BitString n) (x : BitString n) :
    prevSet (Fin.last r).val (Fin.snoc g x) = prevSet r g := by
  funext y
  simp only [prevSet, Fin.val_last, decide_eq_decide]
  refine ⟨fun ⟨i, hi, heq⟩ => ?_, fun ⟨i, hi, heq⟩ => ?_⟩
  · have hi_eq : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
    rw [← hi_eq, Fin.snoc_castSucc] at heq
    exact ⟨⟨i.val, hi⟩, hi, heq⟩
  · exact ⟨i.castSucc, i.isLt, by simpa using heq⟩

/-- Lift a history-controlled family of matrices on `SUState n m` to `CumState n m q T v`. -/
private def cumBlockOp {n m q T v : ℕ}
    (B : CumHist n m q T v → Matrix (SUState n m) (SUState n m) ℂ) :
    Matrix (CumState n m q T v) (CumState n m q T v) ℂ :=
  fun s' s =>
    let p' := cumEquiv n m q T v s'
    let p := cumEquiv n m q T v s
    if p'.2 = p.2 then B p.2 p'.1 p.1 else 0

private theorem cumBlockOp_mul {n m q T v : ℕ}
    (B₁ B₂ : CumHist n m q T v → Matrix (SUState n m) (SUState n m) ℂ) :
    cumBlockOp B₁ * cumBlockOp B₂ = cumBlockOp fun h => B₁ h * B₂ h := by
  ext s' s
  simp only [Matrix.mul_apply, cumBlockOp]
  rw [← (cumEquiv n m q T v).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (cumEquiv n m q T v s).2]
  · by_cases hh : (cumEquiv n m q T v s').2 = (cumEquiv n m q T v s).2 <;>
      simp [hh]
  · intro h _ hh
    exact Finset.sum_eq_zero fun a _ => by simp [hh]
  · simp

private theorem cumBlockOp_conjTranspose {n m q T v : ℕ}
    (B : CumHist n m q T v → Matrix (SUState n m) (SUState n m) ℂ) :
    (cumBlockOp B)ᴴ = cumBlockOp fun h => (B h)ᴴ := by
  ext s' s
  simp only [conjTranspose_apply, cumBlockOp]
  by_cases hh : (cumEquiv n m q T v s').2 = (cumEquiv n m q T v s).2
  · simp [hh]
  · simp [hh, Ne.symm hh]

private theorem cumBlockOp_one {n m q T v : ℕ} :
    cumBlockOp (n := n) (m := m) (q := q) (T := T) (v := v) (fun _ => 1) = 1 := by
  ext s' s
  simp only [cumBlockOp, Matrix.one_apply]
  by_cases hs : s' = s
  · subst hs; simp
  · by_cases hh : (cumEquiv n m q T v s').2 = (cumEquiv n m q T v s).2
    · have ha : (cumEquiv n m q T v s').1 ≠ (cumEquiv n m q T v s).1 := fun h =>
        hs ((cumEquiv n m q T v).injective (Prod.ext h hh))
      simp [hs, hh, ha]
    · simp [hs, hh]

private theorem cumBlockOp_mem_unitaryGroup {n m q T v : ℕ}
    {B : CumHist n m q T v → Matrix (SUState n m) (SUState n m) ℂ}
    (hB : ∀ h, B h ∈ unitaryGroup (SUState n m) ℂ) :
    cumBlockOp B ∈ unitaryGroup (CumState n m q T v) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, cumBlockOp_conjTranspose, cumBlockOp_mul]
  have h1 : (fun h => B h * (B h)ᴴ) = fun _ => 1 :=
    funext fun h => mem_unitaryGroup_iff.mp (hB h)
  rw [h1, cumBlockOp_one]

private theorem cumBlockOp_toEuclideanLin_apply {n m q T v : ℕ}
    (B : CumHist n m q T v → Matrix (SUState n m) (SUState n m) ℂ)
    (ψ : EuclideanSpace ℂ (CumState n m q T v)) (s : CumState n m q T v) :
    ((cumBlockOp B).toEuclideanLin ψ).ofLp s =
      ∑ a : SUState n m,
        B (cumEquiv n m q T v s).2 (cumEquiv n m q T v s).1 a *
          ψ.ofLp ((cumEquiv n m q T v).symm (a, (cumEquiv n m q T v s).2)) := by
  simp only [Matrix.toLpLin_apply, mulVec, dotProduct, cumBlockOp]
  rw [← (cumEquiv n m q T v).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (cumEquiv n m q T v s).2]
  · simp
  · intro h _ hh
    exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hh]
  · simp

/-- Pure involution XORing the active query string `s.1.2` into `guesses r`. -/
private def copyActiveToGuess {n m q T v : ℕ} (r : Fin v) :
    Equiv.Perm (CumState n m q T v) :=
  let step : CumState n m q T v → CumState n m q T v :=
    fun ⟨qreg, cw⟩ =>
      (qreg, { cw with guesses := Function.update cw.guesses r (cw.guesses r + qreg.2) })
  have hinv : Function.Involutive step := fun ⟨qreg, cw⟩ => by
    refine Prod.ext rfl ?_
    cases cw with | mk z w J g tr =>
    simp only [step, CumWork.mk.injEq, true_and, and_true]
    funext k
    by_cases hk : k = r
    · subst hk; simp only [Function.update_self]; exact BitString.add_cancel_right _ _
    · simp [Function.update_of_ne hk]
  ⟨step, step, hinv, hinv⟩

/-- Pure involution swapping the active `SUState n m` with `trash r`. -/
private def swapActiveTrash {n m q T v : ℕ} (r : Fin v) :
    Equiv.Perm (CumState n m q T v) :=
  let step : CumState n m q T v → CumState n m q T v :=
    fun ⟨qreg, cw⟩ =>
      ((cw.trash r).1,
        { cw with circuit := (cw.trash r).2
                  trash := Function.update cw.trash r (qreg, cw.circuit) })
  have hinv : Function.Involutive step := fun ⟨qreg, cw⟩ => by
    refine Prod.ext (by simp [step]) ?_
    cases cw with | mk z w J g tr =>
    simp only [step, Function.update_self, CumWork.mk.injEq, true_and]
    funext k
    by_cases hk : k = r
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  ⟨step, step, hinv, hinv⟩

/-- Pure involution XORing the classical basis string `initZ w` into the active circuit register. -/
private def prepInitPerm {n m q T v : ℕ} (initZ : (Fin q → Bool) → Fin m → Bool) :
    Equiv.Perm (CumState n m q T v) :=
  let step : CumState n m q T v → CumState n m q T v :=
    fun ⟨qreg, cw⟩ => (qreg, { cw with circuit := fun i => cw.circuit i ^^ initZ cw.witness i })
  have hinv : Function.Involutive step := fun ⟨qreg, cw⟩ => by
    refine Prod.ext rfl ?_
    cases cw with | mk z w J g tr =>
    simp only [step, CumWork.mk.injEq, and_true]
    funext i; cases z i <;> cases initZ w i <;> rfl
  ⟨step, step, hinv, hinv⟩

/-- Active-step branch unitary of `cumRoundStep` (used when `t < J r`). -/
private noncomputable def cumRunOp {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) :
    Matrix (CumState n m q T v) (CumState n m q T v) ℂ :=
  let tc : Fin C.queries := t.cast hTq.symm
  cumBlockOp fun h =>
    (C.mid tc).val * classicalPhaseOracle (prevSet r.val h.guesses) * (C.preS tc).val

/-- Capture-step branch unitary of `cumRoundStep` (used when `t = J r`). -/
private noncomputable def cumCapOp {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) :
    Matrix (CumState n m q T v) (CumState n m q T v) ℂ :=
  let tc : Fin C.queries := t.cast hTq.symm
  (swapActiveTrash r).permMatrix ℂ * (copyActiveToGuess r).permMatrix ℂ *
    cumBlockOp fun _ => (C.preS tc).val

private theorem cumRunOp_zero_of_ne_J {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T)
    {s' s : CumState n m q T v} (h : s'.2.stopTimes r ≠ s.2.stopTimes r) :
    cumRunOp (q := q) C hTq r t s' s = 0 := by
  have hne : (cumEquiv n m q T v s').2 ≠ (cumEquiv n m q T v s).2 := fun heq =>
    h (congrFun (congrArg CumHist.stopTimes heq) r)
  simp [cumRunOp, cumBlockOp, hne]

private theorem cumCapOp_zero_of_ne_J {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T)
    {s' s : CumState n m q T v} (h : s'.2.stopTimes r ≠ s.2.stopTimes r) :
    cumCapOp (q := q) C hTq r t s' s = 0 := by
  have hmul : cumCapOp (q := q) C hTq r t s' s =
      (cumBlockOp (n := n) (m := m) (q := q) (T := T) (v := v)
        fun _ => (C.preS (t.cast hTq.symm)).val)
        (copyActiveToGuess r (swapActiveTrash r s')) s := by
    simp only [cumCapOp, Matrix.mul_assoc, Matrix.mul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (swapActiveTrash r s')]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (copyActiveToGuess r (swapActiveTrash r s'))]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · intro d _ hd; simp [Ne.symm hd]
    · simp
  rw [hmul]
  have hne : (cumEquiv n m q T v (copyActiveToGuess r (swapActiveTrash r s'))).2 ≠
      (cumEquiv n m q T v s).2 := fun heq =>
    h (congrFun (congrArg CumHist.stopTimes heq) r)
  simp [cumBlockOp, hne]

/-- Controlled round-`r`, sub-step-`t` unitary of `CumulativeSampler`. -/
private noncomputable def cumRoundStep {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) :
    Matrix (CumState n m q T v) (CumState n m q T v) ℂ :=
  fun s' s =>
    if s'.2.stopTimes r = s.2.stopTimes r then
      if t.val < (s.2.stopTimes r).val then cumRunOp (q := q) C hTq r t s' s
      else if t.val = (s.2.stopTimes r).val then cumCapOp (q := q) C hTq r t s' s
      else (1 : Matrix _ _ ℂ) s' s
    else 0

private theorem cumRoundStep_eq_branch {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) (s' s : CumState n m q T v) :
    cumRoundStep (q := q) C hTq r t s' s =
      if t.val < (s.2.stopTimes r).val then cumRunOp (q := q) C hTq r t s' s
      else if t.val = (s.2.stopTimes r).val then cumCapOp (q := q) C hTq r t s' s
      else (1 : Matrix _ _ ℂ) s' s := by
  unfold cumRoundStep
  by_cases hJ : s'.2.stopTimes r = s.2.stopTimes r
  · simp [hJ]
  · simp only [hJ, ↓reduceIte]
    split_ifs
    · exact (cumRunOp_zero_of_ne_J C hTq r t hJ).symm
    · exact (cumCapOp_zero_of_ne_J C hTq r t hJ).symm
    · simp [show s' ≠ s from fun h => hJ (congrArg (fun x => x.2.stopTimes r) h)]

private theorem cumRoundStep_conjTranspose {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) (s' s : CumState n m q T v) :
    (cumRoundStep (q := q) C hTq r t)ᴴ s' s =
      if s'.2.stopTimes r = s.2.stopTimes r then
        if t.val < (s.2.stopTimes r).val then (cumRunOp (q := q) C hTq r t)ᴴ s' s
        else if t.val = (s.2.stopTimes r).val then (cumCapOp (q := q) C hTq r t)ᴴ s' s
        else (1 : Matrix _ _ ℂ) s' s
      else 0 := by
  simp only [conjTranspose_apply, cumRoundStep]
  by_cases hJ : s'.2.stopTimes r = s.2.stopTimes r
  · rw [ite_eq_left hJ.symm, ite_eq_left hJ, hJ]
    by_cases h1 : t.val < (s.2.stopTimes r).val
    · simp [h1]
    · by_cases h2 : t.val = (s.2.stopTimes r).val
      · simp [h2]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h : s' = s
        · subst h; simp
        · simp [h, Ne.symm h]
  · simp [hJ, Ne.symm hJ]

private theorem cumRoundStep_apply_lt {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) (χ : EuclideanSpace ℂ (CumState n m q T v))
    (s : CumState n m q T v) (hlt : t.val < (s.2.stopTimes r).val) :
    ((cumRoundStep (q := q) C hTq r t).toEuclideanLin χ).ofLp s =
      ((cumRunOp (q := q) C hTq r t).toEuclideanLin χ).ofLp s := by
  simp only [Matrix.toLpLin_apply, mulVec, dotProduct, cumRoundStep]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hJx : s.2.stopTimes r = x.2.stopTimes r
  · rw [ite_eq_left hJx, ← hJx, ite_eq_left hlt]
  · simp [hJx, cumRunOp_zero_of_ne_J C hTq r t hJx]

private theorem cumRoundStep_apply_eq {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) (χ : EuclideanSpace ℂ (CumState n m q T v))
    (s : CumState n m q T v) (heq : t.val = (s.2.stopTimes r).val) :
    ((cumRoundStep (q := q) C hTq r t).toEuclideanLin χ).ofLp s =
      ((cumCapOp (q := q) C hTq r t).toEuclideanLin χ).ofLp s := by
  simp only [Matrix.toLpLin_apply, mulVec, dotProduct, cumRoundStep]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hJx : s.2.stopTimes r = x.2.stopTimes r
  · rw [ite_eq_left hJx, ← hJx, ite_eq_right (by omega), ite_eq_left heq]
  · simp [hJx, cumCapOp_zero_of_ne_J C hTq r t hJx]

private theorem cumRoundStep_apply_gt {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) (χ : EuclideanSpace ℂ (CumState n m q T v))
    (s : CumState n m q T v) (hgt : (s.2.stopTimes r).val < t.val) :
    ((cumRoundStep (q := q) C hTq r t).toEuclideanLin χ).ofLp s = χ.ofLp s := by
  simp only [Matrix.toLpLin_apply, mulVec, dotProduct, cumRoundStep]
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
      Matrix.one_apply_eq, one_mul]
  · intro x _ hx
    by_cases hJx : s.2.stopTimes r = x.2.stopTimes r
    · rw [ite_eq_left hJx, ← hJx, ite_eq_right (by omega), ite_eq_right (by omega),
        Matrix.one_apply_ne (Ne.symm hx), zero_mul]
    · simp [hJx]
  · simp

private theorem cumRoundStep_mem_unitaryGroup {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (r : Fin v) (t : Fin T) :
    cumRoundStep (q := q) C hTq r t ∈ unitaryGroup (CumState n m q T v) ℂ := by
  let tc : Fin C.queries := t.cast hTq.symm
  have hpermU (σ : Equiv.Perm (CumState n m q T v)) :
      σ.permMatrix ℂ ∈ unitaryGroup (CumState n m q T v) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hUrun : cumRunOp (q := q) C hTq r t ∈ unitaryGroup (CumState n m q T v) ℂ :=
    cumBlockOp_mem_unitaryGroup fun h =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (C.mid tc).property (classicalPhaseOracle_mem_unitaryGroup _))
        (C.preS tc).property
  have hUcap : cumCapOp (q := q) C hTq r t ∈ unitaryGroup (CumState n m q T v) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (hpermU _) (hpermU _))
      (cumBlockOp_mem_unitaryGroup fun _ => (C.preS tc).property)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext s' s
  simp only [Matrix.mul_apply]
  by_cases hJ : s'.2.stopTimes r = s.2.stopTimes r
  · have hterm (x : CumState n m q T v) :
        cumRoundStep (q := q) C hTq r t s' x * (cumRoundStep (q := q) C hTq r t)ᴴ x s =
          if t.val < (s.2.stopTimes r).val then
            cumRunOp (q := q) C hTq r t s' x * (cumRunOp (q := q) C hTq r t)ᴴ x s
          else if t.val = (s.2.stopTimes r).val then
            cumCapOp (q := q) C hTq r t s' x * (cumCapOp (q := q) C hTq r t)ᴴ x s
          else (1 : Matrix _ _ ℂ) s' x * (1 : Matrix _ _ ℂ) x s := by
      by_cases hJx : x.2.stopTimes r = s.2.stopTimes r
      · rw [cumRoundStep_eq_branch, cumRoundStep_conjTranspose, ite_eq_left hJx, hJx]
        split_ifs <;> simp
      · have hne1 : s'.2.stopTimes r ≠ x.2.stopTimes r := fun h => hJx (h.symm.trans hJ)
        rw [cumRoundStep_eq_branch, cumRoundStep_conjTranspose, ite_eq_right hJx, mul_zero]
        have h5 : (1 : Matrix _ _ ℂ) s' x = 0 :=
          Matrix.one_apply_ne fun h =>
            hne1 (congrArg (fun a : CumState n m q T v => a.2.stopTimes r) h)
        split_ifs <;>
          simp [cumRunOp_zero_of_ne_J C hTq r t hne1, cumCapOp_zero_of_ne_J C hTq r t hne1, h5]
    simp_rw [hterm]
    by_cases h1 : t.val < (s.2.stopTimes r).val
    · simpa only [h1, ↓reduceIte, Matrix.mul_apply, star_eq_conjTranspose] using
        congrFun (congrFun (mem_unitaryGroup_iff.mp hUrun) s') s
    · by_cases h2 : t.val = (s.2.stopTimes r).val
      · simp_rw [ite_eq_right h1, ite_eq_left h2]
        simpa only [Matrix.mul_apply, star_eq_conjTranspose] using
          congrFun (congrFun (mem_unitaryGroup_iff.mp hUcap) s') s
      · simp_rw [ite_eq_right h1, ite_eq_right h2]
        exact congrFun (congrFun (Matrix.one_mul (1 : Matrix (CumState n m q T v) _ ℂ)) s') s
  · have hne : s' ≠ s := fun h => hJ (congrArg (fun a : CumState n m q T v => a.2.stopTimes r) h)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hJx : x.2.stopTimes r = s.2.stopTimes r
    · have hne1 : s'.2.stopTimes r ≠ x.2.stopTimes r := fun h => hJ (h.trans hJx)
      rw [cumRoundStep, ite_eq_right hne1, zero_mul]
    · rw [cumRoundStep_conjTranspose, ite_eq_right hJx, mul_zero]

/-- Step unitary `k : Fin (v * T + 1)` of the coherent `CumulativeSampler`. -/
noncomputable def cumStepU {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (k : Fin (v * T + 1)) :
    Matrix (CumState n m q T v) (CumState n m q T v) ℂ :=
  if hk : k.val < v * T then
    let r : Fin v := ⟨k.val / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hk (Nat.mul_comm v T))⟩
    let t : Fin T := ⟨k.val % T, Nat.mod_lt _ (by omega)⟩
    if t.val = 0 then
      cumRoundStep (q := q) C hTq r t * (prepInitPerm initZ).permMatrix ℂ
    else
      cumRoundStep (q := q) C hTq r t
  else 1

/-- Every step operator `cumStepU` of the cumulative sampler has operator norm at most `1`. -/
theorem normBound_cumStepU {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (k : Fin (v * T + 1)) :
    NormBound (cumStepU C hTq hT initZ k) 1 := by
  have hprepU : (prepInitPerm (n := n) (T := T) (v := v) initZ).permMatrix ℂ ∈
      unitaryGroup (CumState n m q T v) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  by_cases hk : k.val < v * T
  · rw [cumStepU, dite_eq_left hk]
    dsimp only
    by_cases ht : k.val % T = 0
    · rw [ite_eq_left ht]
      exact normBound_of_mem_unitaryGroup
        (Submonoid.mul_mem _ (cumRoundStep_mem_unitaryGroup C hTq _ _) hprepU)
    · rw [ite_eq_right ht]
      exact normBound_of_mem_unitaryGroup (cumRoundStep_mem_unitaryGroup C hTq _ _)
  · rw [cumStepU, dite_eq_right hk]
    exact normBound_of_mem_unitaryGroup (Submonoid.one_mem _)

/-- Initial uniform superposition over `(w : Fin q → Bool, J : Fin v → Fin T)` with active,
guess, and trash registers initialized to zero. -/
noncomputable def cumInitState (n m q T v : ℕ) :
    EuclideanSpace ℂ (CumState n m q T v) :=
  WithLp.toLp 2 fun ⟨qreg, cw⟩ =>
    if qreg = (false, (0 : BitString n)) ∧ cw.circuit = 0 ∧
        cw.guesses = 0 ∧ cw.trash = fun _ => ((false, 0), 0) then
      (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ)
    else 0

/-- The initial state `cumInitState` of the cumulative sampler has Euclidean norm `1`. -/
theorem norm_cumInitState (n m q T v : ℕ) (hT : 1 ≤ T) :
    ‖cumInitState n m q T v‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ q * (T : ℝ) ^ v := by positivity
  have hsq : ‖cumInitState n m q T v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let f : (Fin q → Bool) × (Fin v → Fin T) → CumState n m q T v :=
      fun ⟨w, J⟩ => ((false, 0), ⟨0, w, J, 0, fun _ => ((false, 0), 0)⟩)
    have hinj : Function.Injective f := fun ⟨w₁, J₁⟩ ⟨w₂, J₂⟩ h => by
      simp only [f, Prod.mk.injEq, CumWork.mk.injEq, true_and, and_true] at h
      exact Prod.ext h.1 h.2
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image f)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [f, cumInitState, WithLp.ofLp_toLp, and_self, ↓reduceIte, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hpos.ne'
    · intro ⟨qreg, ⟨z, w, J, g, tr⟩⟩ _ hs
      have hcond : ¬(qreg = (false, (0 : BitString n)) ∧ z = 0 ∧
          g = 0 ∧ tr = fun _ => ((false, 0), 0)) := fun h => by
        apply hs
        refine Finset.mem_image.mpr ⟨(w, J), mem_univ _, ?_⟩
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      simp [cumInitState, hcond]
  nlinarith [norm_nonneg (cumInitState n m q T v)]

/-- Single-round amplitude factor contributed by round `k : Fin v`. -/
private noncomputable def roundAmp {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (w : Fin q → Bool) (J : Fin v → Fin T)
    (g : Fin v → BitString n) (tr : Fin v → SUState n m) (k : Fin v) : ℂ :=
  if (tr k).1.2 = g k then
    (preSState C.preS C.mid (prevSet k.val g) U (liftVec n (ket (initZ w)))
      ((J k).cast hTq.symm)).ofLp (tr k)
  else 0

private theorem roundAmp_congr_lt {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (w : Fin q → Bool) (J : Fin v → Fin T)
    {g₁ g₂ : Fin v → BitString n} {tr₁ tr₂ : Fin v → SUState n m} {k : Fin v}
    (hg : ∀ i : Fin v, i.val ≤ k.val → g₁ i = g₂ i) (htr : tr₁ k = tr₂ k) :
    roundAmp C hTq initZ U w J g₁ tr₁ k = roundAmp C hTq initZ U w J g₂ tr₂ k := by
  have hprev : prevSet k.val g₁ = prevSet k.val g₂ := by
    funext x; simp only [prevSet, decide_eq_decide]
    exact exists_congr fun i => and_congr_right fun hi => by rw [hg i hi.le]
  simp only [roundAmp, htr, hg k le_rfl, hprev]

/-- Expected amplitude of `CumulativeSampler` at sub-step `t ≤ T` inside round `r < v`. -/
private noncomputable def cumSubstepAmp {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (r : Fin v) (t : ℕ) (ht : t ≤ T)
    (s : CumState n m q T v) : ℂ :=
  let w := s.2.witness; let J := s.2.stopTimes; let g := s.2.guesses; let tr := s.2.trash
  let pref : ℂ := (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
    ∏ k : Fin v with k.val < r.val, roundAmp C hTq initZ U w J g tr k
  if t = 0 then
    if s.1 = (false, (0 : BitString n)) ∧ s.2.circuit = 0 ∧
        (∀ k : Fin v, r.val ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0)) then pref else 0
  else if hlt : t ≤ (J r).val then
    if ∀ k : Fin v, r.val ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0) then
      pref *
        (((C.mid ⟨t - 1, by omega⟩).val * classicalPhaseOracle (prevSet r.val g) *
          (C.preS ⟨t - 1, by omega⟩).val).toEuclideanLin
          (runSUBody (t - 1)
            (fun i => C.preS (Fin.castLE (by omega) i))
            (fun i => C.mid (Fin.castLE (by omega) i))
            (prevSet r.val g) U (liftVec n (ket (initZ w))))).ofLp (s.1, s.2.circuit)
    else 0
  else
    if s.1 = (false, (0 : BitString n)) ∧ s.2.circuit = 0 ∧
        (∀ k : Fin v, r.val + 1 ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0)) then
      pref * roundAmp C hTq initZ U w J g tr r
    else 0

/-- Pre-`cumRoundStep` state evaluation at step `t ≤ (J r).val` inside round `r`. -/
private theorem cumSampler_preState_eq {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (r : Fin v) (t : ℕ) (ht : t < T)
    (ψt : EuclideanSpace ℂ (CumState n m q T v))
    (hψ : ∀ x, ψt.ofLp x = cumSubstepAmp C hTq initZ U r t (by omega) x)
    (x : CumState n m q T v) (htle : t ≤ (x.2.stopTimes r).val) :
    ((if t = 0 then (prepInitPerm initZ).permMatrix ℂ else 1).toEuclideanLin
      ((classicalPhaseOracle U).toEuclideanLin ψt)).ofLp x =
      if ∀ k : Fin v, r.val ≤ k.val →
          x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0) then
        (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
          (∏ k : Fin v with k.val < r.val,
            roundAmp C hTq initZ U x.2.witness x.2.stopTimes x.2.guesses x.2.trash k) *
          (runSUBody t (fun i => C.preS (Fin.castLE (by omega) i))
            (fun i => C.mid (Fin.castLE (by omega) i))
            (prevSet r.val x.2.guesses) U (liftVec n (ket (initZ x.2.witness)))).ofLp
            (x.1, x.2.circuit)
      else 0 := by
  cases t with
  | zero =>
    rw [ite_eq_left rfl]
    simp only [Matrix.toLpLin_apply, Matrix.permMatrix_mulVec, Function.comp_apply,
      classicalPhaseOracle, mulVec_diagonal, prepInitPerm, Equiv.coe_fn_mk, hψ, cumSubstepAmp,
      ↓reduceIte, runSUBody, liftVec, ket_apply, WithLp.ofLp_toLp]
    by_cases htail : ∀ k : Fin v, r.val ≤ k.val →
        x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0)
    · rw [ite_eq_left htail]
      have hxor : (fun i => x.2.circuit i ^^ initZ x.2.witness i) = 0 ↔
          x.2.circuit = initZ x.2.witness := by
        constructor <;> intro h <;> funext i
        · have hi := congrFun h i; simp only [Pi.zero_apply] at hi
          cases h1 : x.2.circuit i <;> cases h2 : initZ x.2.witness i <;> simp [h1, h2] at hi ⊢
        · simp only [h, Bool.xor_self]; rfl
      by_cases hq0 : x.1 = (false, (0 : BitString n))
      · have hfst : x.1.1 = false := by rw [hq0]
        have hcond_iff : (x.1 = (false, (0 : BitString n)) ∧
            (fun i => x.2.circuit i ^^ initZ x.2.witness i) = 0 ∧
            ∀ k : Fin v, r.val ≤ k.val →
              x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0)) ↔
            x.2.circuit = initZ x.2.witness := by
          simp only [hq0, hxor, true_and, and_iff_left htail]
        rw [if_congr hcond_iff rfl rfl, ite_eq_left hq0]
        simp only [hfst, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
        split_ifs <;> simp
      · have hnot : ¬(x.1 = (false, (0 : BitString n)) ∧
            (fun i => x.2.circuit i ^^ initZ x.2.witness i) = 0 ∧
            ∀ k : Fin v, r.val ≤ k.val →
              x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0)) := fun h => hq0 h.1
        rw [ite_eq_right hnot, ite_eq_right hq0, mul_zero, mul_zero]
    · have hnot : ¬(x.1 = (false, (0 : BitString n)) ∧
          (fun i => x.2.circuit i ^^ initZ x.2.witness i) = 0 ∧
          ∀ k : Fin v, r.val ≤ k.val →
            x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0)) := fun h => htail h.2.2
      rw [ite_eq_right hnot, ite_eq_right htail, mul_zero]
  | succ t' =>
    rw [ite_eq_right (Nat.succ_ne_zero t'), Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, classicalPhaseOracle, mulVec_diagonal, hψ]
    unfold cumSubstepAmp
    have hlt_step : t' + 1 ≤ (x.2.stopTimes r).val := htle
    rw [ite_eq_right (Nat.succ_ne_zero t'), dite_eq_left hlt_step]
    by_cases htail : ∀ k : Fin v, r.val ≤ k.val →
        x.2.guesses k = 0 ∧ x.2.trash k = ((false, 0), 0)
    · rw [ite_eq_left htail, ite_eq_left htail]
      have hO : (if x.1.1 && U x.1.2 then (-1 : ℂ) else 1) *
          (((C.mid ⟨t' + 1 - 1, by omega⟩).val * classicalPhaseOracle (prevSet r.val x.2.guesses) *
            (C.preS ⟨t' + 1 - 1, by omega⟩).val).toEuclideanLin
            (runSUBody (t' + 1 - 1) (fun i => C.preS (Fin.castLE (by omega) i))
              (fun i => C.mid (Fin.castLE (by omega) i))
              (prevSet r.val x.2.guesses) U (liftVec n (ket (initZ x.2.witness))))).ofLp
            (x.1, x.2.circuit) =
          (runSUBody (t' + 1) (fun i => C.preS (Fin.castLE (by omega) i))
            (fun i => C.mid (Fin.castLE (by omega) i))
            (prevSet r.val x.2.guesses) U (liftVec n (ket (initZ x.2.witness)))).ofLp
            (x.1, x.2.circuit) := by
        have hlast : (Fin.castLE (by omega : t' + 1 ≤ C.queries) (Fin.last t')) =
            ⟨t' + 1 - 1, by omega⟩ := Fin.ext (by simp)
        have hgen : ∀ (k : ℕ) (hk : k = t') (hle : k ≤ C.queries),
            runSUBody k (fun i => C.preS (Fin.castLE hle i))
              (fun i => C.mid (Fin.castLE hle i))
              (prevSet r.val x.2.guesses) U (liftVec n (ket (initZ x.2.witness))) =
            runSUBody t'
              (fun i : Fin t' => C.preS (Fin.castLE (by omega : t' + 1 ≤ C.queries) i.castSucc))
              (fun i : Fin t' => C.mid (Fin.castLE (by omega : t' + 1 ≤ C.queries) i.castSucc))
              (prevSet r.val x.2.guesses) U (liftVec n (ket (initZ x.2.witness))) := by
          rintro _ rfl hle
          rfl
        have hassoc : classicalPhaseOracle U * (C.mid ⟨t' + 1 - 1, by omega⟩).val *
            classicalPhaseOracle (prevSet r.val x.2.guesses) *
              (C.preS ⟨t' + 1 - 1, by omega⟩).val =
            classicalPhaseOracle U * ((C.mid ⟨t' + 1 - 1, by omega⟩).val *
              classicalPhaseOracle (prevSet r.val x.2.guesses) *
              (C.preS ⟨t' + 1 - 1, by omega⟩).val) := by
          simp only [Matrix.mul_assoc]
        rw [hgen (t' + 1 - 1) (Nat.add_sub_cancel t' 1)]
        simp only [runSUBody, hlast, hassoc, toEuclideanLin_mul_apply]
        simp only [Matrix.toLpLin_apply, classicalPhaseOracle, mulVec_diagonal]
      rw [← hO]; ring
    · rw [ite_eq_right htail, ite_eq_right htail, mul_zero]

/-- Evaluation of the capture operator `cumCapOp` when `t = (J r).val`. -/
private theorem cumCapOp_apply_capture {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (r : Fin v) (t : ℕ) (ht : t < T)
    (χ : EuclideanSpace ℂ (CumState n m q T v)) (s : CumState n m q T v)
    (heqJ : t = (s.2.stopTimes r).val)
    (hpre : ∀ (a : SUState n m) (g' : Fin v → BitString n) (tr' : Fin v → SUState n m),
      χ.ofLp (a.1, ⟨a.2, s.2.witness, s.2.stopTimes, g', tr'⟩) =
        if ∀ k : Fin v, r.val ≤ k.val → g' k = 0 ∧ tr' k = ((false, 0), 0) then
          (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
            (∏ k : Fin v with k.val < r.val,
              roundAmp C hTq initZ U s.2.witness s.2.stopTimes g' tr' k) *
            (runSUBody t (fun i => C.preS (Fin.castLE (by omega) i))
              (fun i => C.mid (Fin.castLE (by omega) i))
              (prevSet r.val g') U (liftVec n (ket (initZ s.2.witness)))).ofLp a
        else 0) :
    ((cumCapOp (q := q) C hTq r ⟨t, ht⟩).toEuclideanLin χ).ofLp s =
      if s.1 = (false, (0 : BitString n)) ∧ s.2.circuit = 0 ∧
          (∀ k : Fin v, r.val + 1 ≤ k.val →
            s.2.guesses k = 0 ∧ s.2.trash k = ((false, 0), 0)) then
        (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
          (∏ k : Fin v with k.val < r.val,
            roundAmp C hTq initZ U s.2.witness s.2.stopTimes s.2.guesses s.2.trash k) *
          roundAmp C hTq initZ U s.2.witness s.2.stopTimes s.2.guesses s.2.trash r
      else 0 := by
  rcases s with ⟨qreg, ⟨z, w, J, g, tr⟩⟩
  rw [cumCapOp, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  simp only [Matrix.toLpLin_apply, Matrix.permMatrix_mulVec, Function.comp_apply,
    WithLp.ofLp_toLp, swapActiveTrash, copyActiveToGuess, Equiv.coe_fn_mk]
  change ((cumBlockOp fun _ => (C.preS ((⟨t, ht⟩ : Fin T).cast hTq.symm)).val).toEuclideanLin
      χ).ofLp
      ((tr r).1, ⟨(tr r).2, w, J, Function.update g r (g r + (tr r).1.2),
        Function.update tr r (qreg, z)⟩) = _
  rw [cumBlockOp_toEuclideanLin_apply]
  simp only [cumEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  let g' := Function.update g r (g r + (tr r).1.2)
  let tr' := Function.update tr r (qreg, z)
  by_cases hcond : qreg = (false, (0 : BitString n)) ∧ z = 0 ∧
      (∀ k : Fin v, r.val + 1 ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0))
  · rw [ite_eq_left hcond]
    by_cases hmatch : (tr r).1.2 = g r
    · have hg'_zero : g' r = 0 := by simp [g', hmatch]
      have htail' : ∀ k : Fin v, r.val ≤ k.val → g' k = 0 ∧ tr' k = ((false, 0), 0) := by
        intro k hk
        by_cases hkr : k = r
        · subst hkr
          exact ⟨hg'_zero, by simp [tr', hcond.1, hcond.2.1]⟩
        · have hkgt : r.val + 1 ≤ k.val :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk (Fin.val_ne_of_ne hkr).symm)
          simpa [g', tr', Function.update_of_ne hkr] using hcond.2.2 k hkgt
      have hprod_eq :
          ∏ k : Fin v with k.val < r.val, roundAmp C hTq initZ U w J g' tr' k =
          ∏ k : Fin v with k.val < r.val, roundAmp C hTq initZ U w J g tr k := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkl : k.val < r.val := (mem_filter.mp hk).2
        exact roundAmp_congr_lt C hTq initZ U w J
          (fun i hi =>
            Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_le_of_lt hi hkl))) _ _)
          (Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hkl)) _ _)
      have hprev_eq : prevSet r.val g' = prevSet r.val g := by
        funext x
        simp only [prevSet, decide_eq_decide]
        exact exists_congr fun k => and_congr_right fun hk => by
          rw [show g' k = g k from
            Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hk)) _ _]
      have hsum_eq :
          ∑ a : SUState n m, (C.preS ⟨t, by omega⟩).val (tr r) a *
            χ.ofLp (a.1, ⟨a.2, w, J, g', tr'⟩) =
          (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
            (∏ k : Fin v with k.val < r.val, roundAmp C hTq initZ U w J g tr k) *
            ((C.preS ⟨t, by omega⟩).val.toEuclideanLin
              (runSUBody t (fun i => C.preS (Fin.castLE (by omega) i))
                (fun i => C.mid (Fin.castLE (by omega) i))
                (prevSet r.val g) U (liftVec n (ket (initZ w))))).ofLp (tr r) := by
        simp only [Matrix.toLpLin_apply, mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpre a g' tr', ite_eq_left htail', hprod_eq, hprev_eq]
        ring
      have hcast_t : (⟨t, ht⟩ : Fin T).cast hTq.symm = ⟨t, by omega⟩ := Fin.ext rfl
      simp only [hcast_t, Prod.mk.eta]
      rw [hsum_eq]
      have hramp : roundAmp C hTq initZ U w J g tr r =
          ((C.preS ⟨t, by omega⟩).val.toEuclideanLin
            (runSUBody t (fun i => C.preS (Fin.castLE (by omega) i))
              (fun i => C.mid (Fin.castLE (by omega) i))
              (prevSet r.val g) U (liftVec n (ket (initZ w))))).ofLp (tr r) := by
        simp only [roundAmp, hmatch, ↓reduceIte, preSState]
        have heq_idx : ((J r).cast hTq.symm : Fin C.queries) = ⟨t, by omega⟩ :=
          Fin.ext heqJ.symm
        rw [heq_idx]
      rw [hramp]
    · have hg'_ne : g' r ≠ 0 := fun h0 => hmatch (by
        simp only [g', Function.update_self] at h0
        simpa using congrArg (g r + ·) h0)
      have hntail : ¬(∀ k : Fin v, r.val ≤ k.val → g' k = 0 ∧ tr' k = ((false, 0), 0)) :=
        fun hall => hg'_ne (hall r le_rfl).1
      simp only [roundAmp, hmatch, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hpre a g' tr', ite_eq_right hntail, mul_zero]
  · rw [ite_eq_right hcond]
    have hntail : ¬(∀ k : Fin v, r.val ≤ k.val → g' k = 0 ∧ tr' k = ((false, 0), 0)) := by
      intro hall
      apply hcond
      have hr0 := (hall r le_rfl).2
      simp only [tr', Function.update_self, Prod.mk.injEq] at hr0
      refine ⟨hr0.1, hr0.2, fun k hk => ?_⟩
      have hne : k ≠ r := Fin.ne_of_val_ne (by omega)
      simpa [g', tr', Function.update_of_ne hne] using hall k (by omega)
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hpre a g' tr', ite_eq_right hntail, mul_zero]

/-- Exact statevector of `CumulativeSampler` at sub-step `t ≤ T` inside round `r < v`. -/
private theorem cumSampler_substep_eq {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) (r : Fin v)
    (φ : EuclideanSpace ℂ (CumState n m q T v))
    (hφ : ∀ s : CumState n m q T v, φ.ofLp s = cumSubstepAmp C hTq initZ U r 0 (Nat.zero_le T) s) :
    ∀ t (ht : t ≤ T) (s : CumState n m q T v),
      (runQueryAlg t (fun i : Fin t => cumStepU C hTq hT initZ
          ⟨r.val * T + i.val, by
            have : (r.val + 1) * T ≤ v * T := Nat.mul_le_mul_right T r.isLt
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
        (classicalPhaseOracle U) φ).ofLp s =
      cumSubstepAmp C hTq initZ U r t ht s := by
  intro t ht
  induction t with
  | zero => intro s; simpa [runQueryAlg] using hφ s
  | succ t ih =>
    intro s
    have hlt_tot : r.val * T + t < v * T := by
      have : (r.val + 1) * T ≤ v * T := Nat.mul_le_mul_right T r.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hstep_eq :
        cumStepU C hTq hT initZ ⟨r.val * T + t, by omega⟩ =
          if t = 0 then
            cumRoundStep (q := q) C hTq r ⟨t, by omega⟩ * (prepInitPerm initZ).permMatrix ℂ
          else
            cumRoundStep (q := q) C hTq r ⟨t, by omega⟩ := by
      unfold cumStepU
      rw [dite_eq_left hlt_tot]
      have hr_eq : (⟨(r.val * T + t) / T,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt_tot (Nat.mul_comm v T))⟩ : Fin v) = r :=
        Fin.ext (by
          dsimp only
          rw [Nat.mul_comm r.val T, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            Nat.add_zero])
      have ht_mod : (r.val * T + t) % T = t := by
        rw [Nat.mul_comm r.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hr_eq, ht_mod]
    set ψt := runQueryAlg t (fun i : Fin t => cumStepU C hTq hT initZ
      ⟨r.val * T + i.val, by
        have : (r.val + 1) * T ≤ v * T := Nat.mul_le_mul_right T r.isLt
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩) (classicalPhaseOracle U) φ
    have hih : ∀ x, ψt.ofLp x = cumSubstepAmp C hTq initZ U r t (by omega) x := ih (by omega)
    have hrun : (runQueryAlg (t + 1)
          (fun i : Fin (t + 1) => cumStepU C hTq hT initZ ⟨r.val * T + i.val, by omega⟩)
        (classicalPhaseOracle U) φ).ofLp s =
        ((cumStepU C hTq hT initZ ⟨r.val * T + t, by omega⟩).toEuclideanLin
          ((classicalPhaseOracle U).toEuclideanLin ψt)).ofLp s := by
      simp only [runQueryAlg, Fin.val_last, toEuclideanLin_mul_apply]; rfl
    rw [hrun, hstep_eq]
    set χ := (if t = 0 then (prepInitPerm initZ).permMatrix ℂ else 1).toEuclideanLin
      ((classicalPhaseOracle U).toEuclideanLin ψt)
    have hstep_split :
        ((if t = 0 then
            cumRoundStep (q := q) C hTq r ⟨t, by omega⟩ * (prepInitPerm initZ).permMatrix ℂ
          else cumRoundStep (q := q) C hTq r ⟨t, by omega⟩).toEuclideanLin
          ((classicalPhaseOracle U).toEuclideanLin ψt)).ofLp s =
        ((cumRoundStep (q := q) C hTq r ⟨t, by omega⟩).toEuclideanLin χ).ofLp s := by
      by_cases ht0 : t = 0
      · simp only [χ, ht0, ↓reduceIte, toEuclideanLin_mul_apply]
      · simp only [χ, ht0, ↓reduceIte, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hstep_split]
    unfold cumSubstepAmp
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hltJ : t < (s.2.stopTimes r).val
    · rw [dite_eq_left (by omega : t + 1 ≤ (s.2.stopTimes r).val),
        cumRoundStep_apply_lt C hTq r ⟨t, by omega⟩ χ s hltJ, cumRunOp,
        cumBlockOp_toEuclideanLin_apply]
      rcases s with ⟨qreg, ⟨z, w, J, g, tr⟩⟩
      dsimp only at hltJ ⊢
      simp only [cumEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Nat.add_sub_cancel]
      by_cases htail : ∀ k : Fin v, r.val ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0)
      · rw [ite_eq_left htail]
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [cumSampler_preState_eq C hTq initZ U r t (by omega) ψt hih
          (a.1, ⟨a.2, w, J, g, tr⟩) (le_of_lt hltJ), ite_eq_left htail]
        exact mul_left_comm _ _ _
      · rw [ite_eq_right htail]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [cumSampler_preState_eq C hTq initZ U r t (by omega) ψt hih
          (a.1, ⟨a.2, w, J, g, tr⟩) (le_of_lt hltJ), ite_eq_right htail, mul_zero]
    · rw [dite_eq_right (by omega : ¬(t + 1 ≤ (s.2.stopTimes r).val))]
      by_cases heqJ : t = (s.2.stopTimes r).val
      · rw [cumRoundStep_apply_eq C hTq r ⟨t, by omega⟩ χ s heqJ]
        exact cumCapOp_apply_capture C hTq initZ U r t (by omega) χ s heqJ fun a g' tr' =>
          cumSampler_preState_eq C hTq initZ U r t (by omega) ψt hih
            (a.1, ⟨a.2, s.2.witness, s.2.stopTimes, g', tr'⟩) (le_of_eq heqJ)
      · have hgtJ : (s.2.stopTimes r).val < t := by omega
        have ht_ne0 : t ≠ 0 := by omega
        have hnot_le : ¬t ≤ (s.2.stopTimes r).val := by omega
        rw [cumRoundStep_apply_gt C hTq r ⟨t, by omega⟩ χ s hgtJ]
        dsimp only [χ]
        rw [ite_eq_right ht_ne0, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, classicalPhaseOracle, mulVec_diagonal, hih]
        unfold cumSubstepAmp
        rw [ite_eq_right ht_ne0, dite_eq_right hnot_le]
        by_cases hcond : s.1 = (false, (0 : BitString n)) ∧ s.2.circuit = 0 ∧
            (∀ k : Fin v, r.val + 1 ≤ k.val →
              s.2.guesses k = 0 ∧ s.2.trash k = ((false, 0), 0))
        · have hfst : s.1.1 = false := by rw [hcond.1]
          rw [ite_eq_left hcond]
          simp [hfst]
        · rw [ite_eq_right hcond, mul_zero]

private theorem runQueryAlg_add {α : Type*} [Fintype α] [DecidableEq α] (a : ℕ) :
    ∀ (b : ℕ) (f : Fin (a + b) → Matrix α α ℂ) (O : Matrix α α ℂ) (φ₀ : EuclideanSpace ℂ α),
      runQueryAlg (a + b) f O φ₀ =
        runQueryAlg b (fun i => f ⟨a + i.val, by omega⟩) O
          (runQueryAlg a (fun i => f (Fin.castLE (by omega) i)) O φ₀)
  | 0, _, _, _ => rfl
  | b + 1, f, O, φ₀ => by
    change ((f (Fin.last (a + b)) * O).toEuclideanLin
      (runQueryAlg (a + b) (fun i => f i.castSucc) O φ₀)) = _
    rw [runQueryAlg_add a b (fun i => f i.castSucc) O φ₀]
    rfl

/-- Exact closed-form statevector of `CumulativeSampler` after `r` full rounds (`r * T` queries). -/
private theorem cumSampler_round_eq {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (U : BitString n → Bool) :
    ∀ r (hr : r ≤ v) (s : CumState n m q T v),
      (runQueryAlg (r * T) (fun i : Fin (r * T) => cumStepU C hTq hT initZ
          (Fin.castLE (Nat.le_succ_of_le (Nat.mul_le_mul_right T hr)) i))
        (classicalPhaseOracle U) (cumInitState n m q T v)).ofLp s =
      if s.1 = (false, (0 : BitString n)) ∧ s.2.circuit = 0 ∧
          (∀ k : Fin v, r ≤ k.val → s.2.guesses k = 0 ∧ s.2.trash k = ((false, 0), 0)) then
        (((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ) *
          ∏ k : Fin v with k.val < r,
            roundAmp C hTq initZ U s.2.witness s.2.stopTimes s.2.guesses s.2.trash k
      else 0 := by
  intro r hr
  induction r with
  | zero =>
    intro s
    have hrun0 : ∀ (N : ℕ) (hN : N = 0) (f : Fin N → Matrix _ _ ℂ),
        runQueryAlg N f (classicalPhaseOracle U) (cumInitState n m q T v) =
          cumInitState n m q T v := by rintro _ rfl _; rfl
    rw [hrun0 (0 * T) (Nat.zero_mul T)]
    simp only [cumInitState, WithLp.ofLp_toLp, Nat.zero_le, true_imp_iff,
      Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, mul_one]
    have hiff : (s.2.guesses = 0 ∧ s.2.trash = fun _ => ((false, 0), 0)) ↔
        (∀ k : Fin v, s.2.guesses k = 0 ∧ s.2.trash k = ((false, 0), 0)) := by
      constructor
      · intro ⟨hg, htr⟩ k; exact ⟨by rw [hg]; rfl, by rw [htr]⟩
      · intro h; exact ⟨funext fun k => (h k).1, funext fun k => (h k).2⟩
    exact if_congr (and_congr_right fun _ => and_congr_right fun _ => hiff) rfl rfl
  | succ r ih =>
    intro s
    have heq_mul : (r + 1) * T = r * T + T := by rw [Nat.add_mul, Nat.one_mul]
    have hcast_run :
        runQueryAlg ((r + 1) * T)
          (fun i => cumStepU C hTq hT initZ
            (Fin.castLE (Nat.le_succ_of_le (Nat.mul_le_mul_right T hr)) i))
          (classicalPhaseOracle U) (cumInitState n m q T v) =
        runQueryAlg T
          (fun i : Fin T => cumStepU C hTq hT initZ
            ⟨r * T + i.val, by
              have : (r + 1) * T ≤ v * T := Nat.mul_le_mul_right T hr
              rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
          (classicalPhaseOracle U)
          (runQueryAlg (r * T)
            (fun i => cumStepU C hTq hT initZ
              (Fin.castLE (Nat.le_succ_of_le (Nat.mul_le_mul_right T (by omega))) i))
            (classicalPhaseOracle U) (cumInitState n m q T v)) := by
      have hgen : ∀ (N : ℕ) (hN : N = r * T + T) (hNle : N ≤ v * T + 1),
          runQueryAlg N (fun i => cumStepU C hTq hT initZ (Fin.castLE hNle i))
            (classicalPhaseOracle U) (cumInitState n m q T v) =
          runQueryAlg T
            (fun i : Fin T => cumStepU C hTq hT initZ ⟨r * T + i.val, by omega⟩)
            (classicalPhaseOracle U)
            (runQueryAlg (r * T)
              (fun i => cumStepU C hTq hT initZ
                (Fin.castLE (Nat.le_succ_of_le (Nat.mul_le_mul_right T (by omega))) i))
              (classicalPhaseOracle U) (cumInitState n m q T v)) := by
        rintro _ rfl hNle
        rw [runQueryAlg_add (r * T) T]
        rfl
      exact hgen ((r + 1) * T) heq_mul _
    rw [hcast_run]
    have hsub := cumSampler_substep_eq C hTq hT initZ U ⟨r, hr⟩
      (runQueryAlg (r * T)
        (fun i => cumStepU C hTq hT initZ
          (Fin.castLE (Nat.le_succ_of_le (Nat.mul_le_mul_right T (by omega))) i))
        (classicalPhaseOracle U) (cumInitState n m q T v))
      (fun x => by simpa [cumSubstepAmp] using ih (by omega) x) T le_rfl s
    rw [hsub]
    unfold cumSubstepAmp
    have hTne : T ≠ 0 := by omega
    have hnotle : ¬(T ≤ (s.2.stopTimes ⟨r, hr⟩).val) := not_le.mpr (s.2.stopTimes ⟨r, hr⟩).isLt
    simp only [hTne, ↓reduceIte, hnotle, ↓reduceDIte]
    have hfilt : (univ.filter fun k : Fin v => k.val < r + 1) =
        insert ⟨r, hr⟩ (univ.filter fun k : Fin v => k.val < r) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnotmem : (⟨r, hr⟩ : Fin v) ∉ univ.filter fun k : Fin v => k.val < r := by
      simp [mem_filter]
    rw [hfilt, Finset.prod_insert hnotmem]
    split_ifs <;> ring

/-- Control-qubit phase-flip diagonal operator `Z_b = diag((-1)^b)` converting
`classicalPhaseOracle (strongUSet u)` into `classicalPhaseOracle u * Z_b`. -/
def flipControlPhase {n : ℕ} {W : Type*} [DecidableEq W] :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun ⟨⟨b, _⟩, _⟩ => if b then (-1 : ℂ) else 1

/-- Right-multiplying a contraction by `flipControlPhase` preserves the operator norm bound `1`. -/
theorem normBound_mul_flipControlPhase {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {U : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ}
    (hU : NormBound U 1) :
    NormBound (U * flipControlPhase) 1 := by
  have hZ : flipControlPhase (n := n) (W := W) ∈ unitaryGroup ((Bool × BitString n) × W) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hconj : (flipControlPhase (n := n) (W := W))ᴴ = flipControlPhase := by
      ext a b; simp only [conjTranspose_apply, flipControlPhase, diagonal_apply]
      by_cases h : a = b
      · subst h; split_ifs <;> simp
      · simp [h, Ne.symm h]
    have hsq : (flipControlPhase (n := n) (W := W)) * flipControlPhase = 1 := by
      ext a b; simp only [flipControlPhase, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
      by_cases h : a = b
      · subst h; split_ifs <;> simp
      · simp [h]
    rw [hconj, hsq]
  intro ψ
  rw [toEuclideanLin_mul_apply]
  exact (hU _).trans (by rw [norm_toEuclideanLin_of_mem_unitaryGroup hZ])

private theorem runQueryAlg_classicalPhaseOracle_not {n : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] :
    ∀ (T : ℕ) (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (u : BitString n → Bool) (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)),
      runQueryAlg T stepU (classicalPhaseOracle (strongUSet u)) ψ₀ =
        runQueryAlg T (fun k => stepU k * flipControlPhase) (classicalPhaseOracle u) ψ₀
  | 0, _, _, _ => rfl
  | t + 1, stepU, u, ψ₀ => by
    have hstep : classicalPhaseOracle (W := W) (strongUSet u) =
        flipControlPhase * classicalPhaseOracle u := by
      ext ⟨⟨b₁, x₁⟩, w₁⟩ ⟨⟨b₂, x₂⟩, w₂⟩
      simp only [classicalPhaseOracle, flipControlPhase, diagonal_mul_diagonal, diagonal_apply,
        strongUSet]
      by_cases heq : ((b₁, x₁), w₁) = ((b₂, x₂), w₂)
      · rw [ite_eq_left heq, ite_eq_left heq]
        clear heq
        by_cases hu : u x₁ = true <;> cases b₁ <;> simp [hu]
      · simp [heq]
    simp only [runQueryAlg]
    rw [runQueryAlg_classicalPhaseOracle_not t (fun k => stepU k.castSucc) u ψ₀, hstep,
      Matrix.mul_assoc]

/-- Single-round fresh-query squared-norm sum lower bound obtained from Lemma 6.1
(`repeated_sampler_lower_bound`). -/
private theorem repeated_sampler_fresh_sum_ge {n m q T v r : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (hr : r < v)
    (initZ : (Fin q → Bool) → Fin m → Bool)
    (S U : BitString n → Bool) (w₀ : Fin q → Bool)
    (hyes : 2 / 3 ≤ ‖(liftAccProj n m).toEuclideanLin
      (runSU C S U (liftVec n (ket (initZ w₀))))‖ ^ 2)
    (hno : ∀ Δ : BitString n → Bool, (∀ x, Δ x = true → S x = true) →
      (univ.filter fun x => Δ x = true).card ≤ v →
      ‖(liftAccProj n m).toEuclideanLin (runSU C Δ U (liftVec n (ket (initZ w₀))))‖ ^ 2 ≤ 1 / 3)
    (g : Fin r → BitString n) (hg : ∀ k : Fin r, S (g k) = true) :
    1 / (36 * (T : ℝ) ^ 2) ≤
      (T : ℝ)⁻¹ * ∑ j : Fin T, ∑ x : BitString n, ∑ a : SUState n m,
        if (S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x then
          ‖(preSState C.preS C.mid (prevSet r g) U
            (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
        else 0 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let Δ := prevSet r g
  have hsub : ∀ x, Δ x = true → S x = true := prevSet_subset_of_mem fun k _ => hg k
  have hcard : (univ.filter fun x => Δ x = true).card ≤ v :=
    (card_prevSet_le r le_rfl g).trans (by omega)
  have hunit : ‖liftVec n (ket (initZ w₀))‖ = 1 := by rw [norm_liftVec, norm_ket]
  have hlem := repeated_sampler_lower_bound C (by omega) hsub U hunit hyes (hno Δ hsub hcard)
  have hq_cast : (C.queries : ℝ) = (T : ℝ) := congrArg Nat.cast hTq
  rw [hq_cast, one_div (T : ℝ)] at hlem
  refine hlem.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hTpos.le))
  rw [← (Fin.castOrderIso hTq.symm).toEquiv.sum_comp]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hcollapse :
      ∑ x : BitString n, ∑ a : SUState n m,
        (if (S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x then
          ‖(preSState C.preS C.mid Δ U
            (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
        else 0) =
      ∑ a : SUState n m,
        if S a.1.2 = true ∧ ∀ k : Fin r, g k ≠ a.1.2 then
          ‖(preSState C.preS C.mid Δ U
            (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a.1.2]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [hcollapse]
  refine Finset.sum_le_sum fun ⟨⟨b, x⟩, z⟩ _ => ?_
  simp only [Matrix.toLpLin_apply, sDiffProj, mulVec_diagonal]
  by_cases hcond : (b && S x && !Δ x) = true
  · simp only [hcond, ↓reduceIte, one_mul]
    have hS : S x = true := by
      cases b <;> cases hSx : S x <;> simp [hSx] at hcond ⊢
    have hnotΔ : Δ x = false := by
      cases b <;> cases hSx : S x <;> cases hΔx : Δ x <;> simp [hSx, hΔx] at hcond ⊢
    have hfresh : ∀ k : Fin r, g k ≠ x := fun k hk => by
      have : Δ x = true := by
        simp only [Δ, prevSet, decide_eq_true_eq]; exact ⟨k, k.isLt, hk⟩
      rw [hnotΔ] at this; exact Bool.false_ne_true this
    simp [hS, hfresh]
  · rw [ite_eq_right hcond, zero_mul, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> positivity

private theorem sum_snoc_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (r : ℕ)
    (F : (Fin (r + 1) → α) → (Fin (r + 1) → β) → (Fin (r + 1) → γ) → ℝ) :
    (∑ J : Fin (r + 1) → α, ∑ g : Fin (r + 1) → β, ∑ tr : Fin (r + 1) → γ, F J g tr) =
    ∑ J : Fin r → α, ∑ g : Fin r → β, ∑ tr : Fin r → γ,
      ∑ j : α, ∑ x : β, ∑ a : γ,
        F (Fin.snoc (α := fun _ => α) J j) (Fin.snoc (α := fun _ => β) g x)
          (Fin.snoc (α := fun _ => γ) tr a) := by
  let e : ((Fin r → α) × (Fin r → β) × (Fin r → γ)) × (α × β × γ) ≃
      (Fin (r + 1) → α) × (Fin (r + 1) → β) × (Fin (r + 1) → γ) :=
    { toFun := fun ⟨⟨J, g, tr⟩, ⟨j, x, a⟩⟩ =>
        (Fin.snoc (α := fun _ => α) J j, Fin.snoc (α := fun _ => β) g x,
         Fin.snoc (α := fun _ => γ) tr a)
      invFun := fun ⟨J, g, tr⟩ =>
        ((Fin.init J, Fin.init g, Fin.init tr), (J (Fin.last r), g (Fin.last r), tr (Fin.last r)))
      left_inv := fun ⟨⟨J, g, tr⟩, ⟨j, x, a⟩⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ⟨J, g, tr⟩ => by simp [Fin.snoc_init_self] }
  have h := Fintype.sum_equiv e
    (fun p => F (Fin.snoc (α := fun _ => α) p.1.1 p.2.1)
      (Fin.snoc (α := fun _ => β) p.1.2.1 p.2.2.1)
      (Fin.snoc (α := fun _ => γ) p.1.2.2 p.2.2.2))
    (fun q => F q.1 q.2.1 q.2.2) (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at h
  exact h.symm

/-- Peeling identity factoring the `(r + 1)`-round distinct-target sum into the `r`-round sum
multiplied by the `(r + 1)`-st fresh-query mass. -/
private theorem sum_roundAmp_prod_sq_snoc {n m q T r : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (S U : BitString n → Bool) (w₀ : Fin q → Bool) :
    (∑ J : Fin (r + 1) → Fin T, ∑ g : Fin (r + 1) → BitString n,
        ∑ tr : Fin (r + 1) → SUState n m,
          if Function.Injective g ∧ ∀ k : Fin (r + 1), S (g k) = true then
            ∏ k : Fin (r + 1),
              if (tr k).1.2 = g k then
                ‖(preSState C.preS C.mid (prevSet k.val g) U
                  (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
              else 0
          else 0) =
      ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
        if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
          (∏ k : Fin r,
            if (tr k).1.2 = g k then
              ‖(preSState C.preS C.mid (prevSet k.val g) U
                (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
            else 0) *
          ∑ j : Fin T, ∑ x : BitString n, ∑ a : SUState n m,
            if (S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x then
              ‖(preSState C.preS C.mid (prevSet r g) U
                (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
            else 0
        else 0 := by
  refine (sum_snoc_triple r _).trans ?_
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun tr _ => ?_
  by_cases hg : Function.Injective g ∧ ∀ k : Fin r, S (g k) = true
  · rw [ite_eq_left hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    let gx : Fin (r + 1) → BitString n := Fin.snoc g x
    have hinj_iff :
        (Function.Injective gx ∧ ∀ k : Fin (r + 1), S (gx k) = true) ↔
          (S x = true ∧ ∀ k : Fin r, g k ≠ x) := by
      constructor
      · rintro ⟨hinj, hS⟩
        refine ⟨by simpa [gx] using hS (Fin.last r), fun k hk => ?_⟩
        exact Fin.castSucc_ne_last k (hinj (by simp [gx, hk]))
      · rintro ⟨hSx, hfresh⟩
        refine ⟨fun i₁ i₂ hEq => ?_, fun k => ?_⟩
        · cases i₁ using Fin.lastCases with
          | last =>
            cases i₂ using Fin.lastCases with
            | last => rfl
            | cast j₂ =>
              simp only [gx, Fin.snoc_last, Fin.snoc_castSucc] at hEq
              exact absurd hEq.symm (hfresh j₂)
          | cast j₁ =>
            cases i₂ using Fin.lastCases with
            | last =>
              simp only [gx, Fin.snoc_last, Fin.snoc_castSucc] at hEq
              exact absurd hEq (hfresh j₁)
            | cast j₂ =>
              simp only [gx, Fin.snoc_castSucc] at hEq
              exact congrArg Fin.castSucc (hg.1 hEq)
        · cases k using Fin.lastCases with
          | last => simpa [gx] using hSx
          | cast j => simpa [gx] using hg.2 j
    rw [if_congr hinj_iff rfl rfl]
    by_cases hx : S x = true ∧ ∀ k : Fin r, g k ≠ x
    · rw [ite_eq_left hx, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, prevSet_snoc_castSucc, prevSet_snoc_last]
      have hcond_eq : ((S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x) ↔ a.1.2 = x :=
        ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [if_congr hcond_eq rfl rfl]
    · simp [hx]
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun a _ => ?_
    let gx : Fin (r + 1) → BitString n := Fin.snoc g x
    have hnot : ¬(Function.Injective gx ∧
        ∀ k : Fin (r + 1), S (gx k) = true) := fun ⟨hinj, hS⟩ => hg ⟨fun i₁ i₂ h =>
      Fin.castSucc_injective r (hinj (by simpa [gx] using h)),
      fun k => by simpa [gx] using hS k.castSucc⟩
    simp [gx, hnot]

/-- Peeling induction bounding the squared-norm sum of `∏_{k < r} ‖roundAmp k‖^2` over distinct
elements of `S` for a fixed winning classical witness `w₀`. -/
private theorem sum_roundAmp_prod_sq_ge {n m q T v : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (S U : BitString n → Bool) (w₀ : Fin q → Bool)
    (hyes : 2 / 3 ≤ ‖(liftAccProj n m).toEuclideanLin
      (runSU C S U (liftVec n (ket (initZ w₀))))‖ ^ 2)
    (hno : ∀ Δ : BitString n → Bool, (∀ x, Δ x = true → S x = true) →
      (univ.filter fun x => Δ x = true).card ≤ v →
      ‖(liftAccProj n m).toEuclideanLin (runSU C Δ U (liftVec n (ket (initZ w₀))))‖ ^ 2 ≤ 1 / 3) :
    ∀ r, r ≤ v →
      (1 / (36 * (T : ℝ) ^ 2)) ^ r ≤
        ((T : ℝ) ^ r)⁻¹ *
          ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
            if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
              ∏ k : Fin r,
                if (tr k).1.2 = g k then
                  ‖(preSState C.preS C.mid (prevSet k.val g) U
                    (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
                else 0
            else 0 := by
  intro r hr
  induction r with
  | zero =>
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique, Finset.univ_eq_empty,
      Finset.prod_empty, IsEmpty.forall_iff, and_true]
    rw [ite_eq_left (Function.injective_of_subsingleton _)]
  | succ r ih =>
    rw [sum_roundAmp_prod_sq_snoc C hTq initZ S U w₀, pow_succ _ r, pow_succ (T : ℝ) r, mul_inv]
    calc (1 / (36 * (T : ℝ) ^ 2)) ^ r * (1 / (36 * (T : ℝ) ^ 2))
        ≤ (((T : ℝ) ^ r)⁻¹ *
            ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
              if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
                ∏ k : Fin r,
                  if (tr k).1.2 = g k then
                    ‖(preSState C.preS C.mid (prevSet k.val g) U
                      (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
                  else 0
              else 0) * (1 / (36 * (T : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = ((T : ℝ) ^ r)⁻¹ *
            ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
              if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
                (∏ k : Fin r,
                  if (tr k).1.2 = g k then
                    ‖(preSState C.preS C.mid (prevSet k.val g) U
                      (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
                  else 0) * (1 / (36 * (T : ℝ) ^ 2))
              else 0 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun tr _ => ?_
          split_ifs <;> ring
      _ ≤ ((T : ℝ) ^ r)⁻¹ *
            ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
              if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
                (∏ k : Fin r,
                  if (tr k).1.2 = g k then
                    ‖(preSState C.preS C.mid (prevSet k.val g) U
                      (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
                  else 0) *
                ((T : ℝ)⁻¹ * ∑ j : Fin T, ∑ x : BitString n, ∑ a : SUState n m,
                  if (S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x then
                    ‖(preSState C.preS C.mid (prevSet r g) U
                      (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
                  else 0)
              else 0 := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun g _ =>
              Finset.sum_le_sum fun tr _ => ?_) (by positivity)
          split_ifs with hg
          · exact mul_le_mul_of_nonneg_left
              (repeated_sampler_fresh_sum_ge C hTq hT (by omega) initZ S U w₀ hyes hno g hg.2)
              (Finset.prod_nonneg fun k _ => by split_ifs <;> positivity)
          · exact le_rfl
      _ = ((T : ℝ) ^ r)⁻¹ * (T : ℝ)⁻¹ *
            ∑ J : Fin r → Fin T, ∑ g : Fin r → BitString n, ∑ tr : Fin r → SUState n m,
              if Function.Injective g ∧ ∀ k : Fin r, S (g k) = true then
                (∏ k : Fin r,
                  if (tr k).1.2 = g k then
                    ‖(preSState C.preS C.mid (prevSet k.val g) U
                      (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
                  else 0) *
                ∑ j : Fin T, ∑ x : BitString n, ∑ a : SUState n m,
                  if (S x = true ∧ ∀ k : Fin r, g k ≠ x) ∧ a.1.2 = x then
                    ‖(preSState C.preS C.mid (prevSet r g) U
                      (liftVec n (ket (initZ w₀))) (j.cast hTq.symm)).ofLp a‖ ^ 2
                  else 0
              else 0 := by
          rw [mul_assoc]; congr 1
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun tr _ => ?_
          split_ifs <;> ring

/-- **Theorem 6.2 (`thm:formal-removal-of-S`)**: given a compiled `T`-query (`T ≥ 1`) verifier
with classical witness strings `initZ : (Fin q → Bool) → Fin m → Bool`, the coherent `(v * T + 1)`-
query `u`-only sampler achieves success probability at least
`((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v` on every `(s, u)` where `(symIndicator s,
strongUSet u)` has a winning classical witness `w₀` while every subset `Δ ⊆ symIndicator s` of
size `≤ v` is rejected ([BostanciHaferkampNirkheZhandry2026], Theorem 6.2). -/
theorem cumulative_sampler_lower_bound {n m q T v ℓ : ℕ} (C : CompiledSU n m)
    (hTq : C.queries = T) (hT : 1 ≤ T) (initZ : (Fin q → Bool) → Fin m → Bool)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool)
    (hyes : ∃ w₀ : Fin q → Bool,
      2 / 3 ≤ ‖(liftAccProj n m).toEuclideanLin
        (runSU C (symIndicator s) (strongUSet u) (liftVec n (ket (initZ w₀))))‖ ^ 2)
    (hno : ∀ Δ : BitString n → Bool, (∀ x, Δ x = true → symIndicator s x = true) →
      (univ.filter fun x => Δ x = true).card ≤ v →
      ∀ w : Fin q → Bool,
        ‖(liftAccProj n m).toEuclideanLin
          (runSU C Δ (strongUSet u) (liftVec n (ket (initZ w))))‖ ^ 2 ≤ 1 / 3) :
    ((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v ≤
      ‖(succProjAt s cumGuesses).toEuclideanLin
        (runQueryAlg (v * T + 1)
          (fun k => cumStepU C hTq hT initZ k * flipControlPhase)
          (classicalPhaseOracle u) (cumInitState n m q T v))‖ ^ 2 := by
  obtain ⟨w₀, hw₀⟩ := hyes
  rw [← runQueryAlg_classicalPhaseOracle_not (v * T + 1) (cumStepU C hTq hT initZ) u]
  let ψv := runQueryAlg (v * T)
    (fun i : Fin (v * T) => cumStepU C hTq hT initZ (Fin.castLE (by omega) i))
    (classicalPhaseOracle (strongUSet u)) (cumInitState n m q T v)
  have hfinal_eq :
      runQueryAlg (v * T + 1) (cumStepU C hTq hT initZ)
        (classicalPhaseOracle (strongUSet u)) (cumInitState n m q T v) = ψv := by
    ext st
    have hstep_last : cumStepU C hTq hT initZ (Fin.last (v * T)) = 1 := by
      unfold cumStepU; simp [Fin.val_last]
    simp only [runQueryAlg, hstep_last, Matrix.one_mul, Matrix.toLpLin_apply, classicalPhaseOracle,
      mulVec_diagonal]
    change (if st.1.1 && strongUSet u st.1.2 then (-1 : ℂ) else 1) * ψv.ofLp st = ψv.ofLp st
    by_cases hst : st.1 = (false, (0 : BitString n))
    · have hfst : st.1.1 = false := by rw [hst]
      simp [hfst]
    · rw [show ψv.ofLp st = _ from cumSampler_round_eq C hTq hT initZ (strongUSet u) v le_rfl st]
      simp [hst]
  rw [hfinal_eq, EuclideanSpace.norm_sq_eq]
  let emb : (Fin v → Fin T) × (Fin v → BitString n) × (Fin v → SUState n m) →
      CumState n m q T v := fun ⟨J, g, tr⟩ => ((false, 0), ⟨0, w₀, J, g, tr⟩)
  have hinj_emb : Function.Injective emb := fun ⟨J₁, g₁, tr₁⟩ ⟨J₂, g₂, tr₂⟩ h => by
    simp only [emb, Prod.mk.injEq, CumWork.mk.injEq, true_and] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hge_sub :
      ∑ p : (Fin v → Fin T) × (Fin v → BitString n) × (Fin v → SUState n m),
        ‖((succProjAt s cumGuesses).toEuclideanLin ψv).ofLp (emb p)‖ ^ 2 ≤
      ∑ st : CumState n m q T v, ‖((succProjAt s cumGuesses).toEuclideanLin ψv).ofLp st‖ ^ 2 := by
    rw [← Finset.sum_image
      (f := fun st => ‖((succProjAt s cumGuesses).toEuclideanLin ψv).ofLp st‖ ^ 2)
      (fun a _ b _ h => hinj_emb h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  refine (le_trans ?_ hge_sub)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ q * (T : ℝ) ^ v := by positivity
  have hnorm_inv :
      ‖(((Real.sqrt ((2 : ℝ) ^ q * (T : ℝ) ^ v))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
        ((2 : ℝ) ^ q)⁻¹ * ((T : ℝ) ^ v)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hpos.le, mul_inv]
  have hterm_eq (J : Fin v → Fin T) (g : Fin v → BitString n) (tr : Fin v → SUState n m) :
      ‖((succProjAt s cumGuesses).toEuclideanLin ψv).ofLp (emb (J, g, tr))‖ ^ 2 =
      ((2 : ℝ) ^ q)⁻¹ * ((T : ℝ) ^ v)⁻¹ *
        if Function.Injective g ∧ ∀ k : Fin v, symIndicator s (g k) = true then
          ∏ k : Fin v,
            if (tr k).1.2 = g k then
              ‖(preSState C.preS C.mid (prevSet k.val g) (strongUSet u)
                (liftVec n (ket (initZ w₀))) ((J k).cast hTq.symm)).ofLp (tr k)‖ ^ 2
            else 0
        else 0 := by
    simp only [Matrix.toLpLin_apply, succProjAt, mulVec_diagonal]
    rw [show ψv.ofLp (emb (J, g, tr)) = _ from
      cumSampler_round_eq C hTq hT initZ (strongUSet u) v le_rfl (emb (J, g, tr))]
    have hvac : ∀ k : Fin v, v ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0) :=
      fun k hk => absurd hk (not_le.mpr k.isLt)
    have hfilt_univ : (univ.filter fun k : Fin v => k.val < v) = univ := by ext k; simp
    have hsym_iff : (∀ k : Fin v, g k ∈ s) ↔ (∀ k : Fin v, symIndicator s (g k) = true) :=
      forall_congr' fun k => by classical simp [symIndicator]
    have hcg : cumGuesses (emb (J, g, tr)) = g := rfl
    have hif_succ :
        (if IsDistinctSample s (cumGuesses (emb (J, g, tr))) then (1 : ℂ) else 0) =
        if Function.Injective g ∧ ∀ k : Fin v, symIndicator s (g k) = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [IsDistinctSample, hcg]; exact and_congr_right fun _ => hsym_iff
    rw [hif_succ]
    dsimp only [emb]
    have hvac_cond : (false, (0 : BitString n)) = (false, 0) ∧ (0 : Fin m → Bool) = 0 ∧
        ∀ k : Fin v, v ≤ k.val → g k = 0 ∧ tr k = ((false, 0), 0) := ⟨rfl, rfl, hvac⟩
    rw [ite_eq_left hvac_cond, hfilt_univ]
    split_ifs with hgood
    · rw [one_mul, norm_mul, mul_pow, hnorm_inv, norm_prod, ← Finset.prod_pow]
      congr 1; refine Finset.prod_congr rfl fun k _ => ?_
      simp only [roundAmp]; split_ifs <;> simp
    · rw [zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun J _ => Fintype.sum_prod_type _]
  simp_rw [hterm_eq, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sum_roundAmp_prod_sq_ge C hTq hT initZ (symIndicator s) (strongUSet u) w₀ hw₀
      (fun Δ hsub hcard => hno Δ hsub hcard w₀) v le_rfl)
    (by positivity)

/-- Non-vacuity check: `cumInitState` has unit norm and `cumStepU` has operator norm bound `1`. -/
private example (C : CompiledSU 1 1) (hTq : C.queries = 1) (initZ : (Fin 1 → Bool) → Fin 1 → Bool) :
    ‖cumInitState 1 1 1 1 1‖ = 1 ∧
      ∀ k : Fin 2, NormBound (cumStepU (v := 1) C hTq le_rfl initZ k) 1 :=
  ⟨norm_cumInitState 1 1 1 1 1 le_rfl, fun k => normBound_cumStepU (v := 1) C hTq le_rfl initZ k⟩

end CumulativeSampler

end Cslib.Complexity.ClassicalOracleQMA
