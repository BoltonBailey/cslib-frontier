/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Probability.PMF.Subsingleton

/-!
# Fixed-Count Randomized `Code.loop` Combinator

Bounded-iteration induction principles (`execCodeDistBy_loop_for_law`, `execCodeDist_loop_for_law`,
`execCodeDistBy_loop_for`, `execCodeDist_loop_for`) for `Code.loop cond body` matching a
step-indexed Markov chain `foldStepPMF stepLaw`, plus the product-distribution evaluation formula
`foldStepPMF_updateRange_apply` for sequential independent coordinate updates over a contiguous
index range.

## Main definitions

* `Cslib.WordRAM.foldStepPMF`: sequential composition (`bind` fold) of a step-indexed Markov
  kernel `stepLaw : ℕ → α → PMF α`.

## Main results

* `Cslib.WordRAM.execCodeDistBy_loop_for_law`, `Cslib.WordRAM.execCodeDist_loop_for_law`:
  fixed-count `ExecCodeDistBy` / `ExecCodeDist` induction tracking an observable Markov chain
  `foldStepPMF stepLaw`.
* `Cslib.WordRAM.execCodeDistBy_loop_for`, `Cslib.WordRAM.execCodeDist_loop_for`: law-free
  specializations.
* `Cslib.WordRAM.foldStepPMF_updateRange_apply`: exact product-distribution formula for
  sequential independent coordinate updates on `[base, base + k)`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- Sequential composition (`bind` fold) of a step-indexed Markov kernel `stepLaw : ℕ → α → PMF α`
for `m` steps starting at index `i`. -/
@[expose] noncomputable def foldStepPMF {α : Type*} (stepLaw : ℕ → α → PMF α) :
    ℕ → ℕ → α → PMF α
  | _, 0, a => PMF.pure a
  | i, m + 1, a => (stepLaw i a).bind fun a' => foldStepPMF stepLaw (i + 1) m a'

/-- Zero steps of `foldStepPMF` return the point distribution `PMF.pure a`. -/
@[simp] theorem foldStepPMF_zero {α : Type*} (stepLaw : ℕ → α → PMF α) (i : ℕ) (a : α) :
    foldStepPMF stepLaw i 0 a = PMF.pure a := rfl

/-- One step of `foldStepPMF` samples from `stepLaw i a` and continues with `m` steps from
`i + 1`. -/
@[simp] theorem foldStepPMF_succ {α : Type*} (stepLaw : ℕ → α → PMF α) (i m : ℕ) (a : α) :
    foldStepPMF stepLaw i (m + 1) a =
      (stepLaw i a).bind fun a' => foldStepPMF stepLaw (i + 1) m a' := rfl

/-- Parametric bounded-iteration `ExecCodeDistBy` induction for any fixed-count randomized
`Code.loop cond body` matching an abstract Markov chain `stepLaw : ℕ → α → PMF α` on the
observable `obs : Data r → α`. Uses `ExecCodeDistBy.loop_iter` and an exit witness `hexit`
directly, keeping `code` size `O(1)` with exact additive expected time
`2 + ∑ t ∈ Finset.range m, (T_step (i + t) + 2)`. -/
theorem execCodeDistBy_loop_for_law {B : Basis} {r : ℕ} {α : Type*}
    {leaf : Code B r → Data r → ProbComp (Data r × ℕ) → Prop}
    {cond : Cond r} {body : Code B r} {I : ℕ → Data r → Prop}
    {obs : Data r → α} {stepLaw : ℕ → α → PMF α}
    {T_step : ℕ → ℝ≥0∞} {n : ℕ}
    (hexit : ∀ x, ¬ cond.Holds x →
      ExecCodeDistBy leaf (.loop cond body) x (PMF.pure x) 2)
    (hstep : ∀ i < n, ∀ x, I i x →
      cond.Holds x ∧
      ∃ μ : PMF (Data r),
        ExecCodeDistBy leaf body x μ (T_step i) ∧
        μ.map obs = stepLaw i (obs x) ∧
        ∀ y ∈ μ.support, I (i + 1) y)
    (hdone : ∀ x, I n x → ¬ cond.Holds x) :
    ∀ m i, i + m = n → ∀ x, I i x →
      ∃ μ : PMF (Data r),
        ExecCodeDistBy leaf (.loop cond body) x μ
          (2 + ∑ t ∈ Finset.range m, (T_step (i + t) + 2)) ∧
        μ.map obs = foldStepPMF stepLaw i m (obs x) ∧
        ∀ y ∈ μ.support, I n y := by
  intro m
  induction m with
  | zero =>
    intro i him x hx
    have hin : i = n := by omega
    subst hin
    refine ⟨PMF.pure x, ?_, by simp only [PMF.pure_map, foldStepPMF_zero], ?_⟩
    · simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hexit x (hdone x hx)
    · intro y hy
      rw [PMF.mem_support_pure_iff] at hy
      rwa [hy]
  | succ m ih =>
    classical
    intro i him x hx
    obtain ⟨hc, μ₁, hbd₁, hmap₁, hsup₁⟩ := hstep i (by omega) x hx
    let T_rem : ℝ≥0∞ := 2 + ∑ t ∈ Finset.range m, (T_step (i + 1 + t) + 2)
    let μ₂ : Data r → PMF (Data r) := fun y =>
      if hy : I (i + 1) y then (ih (i + 1) (by omega) y hy).choose else PMF.pure y
    have hμ₂_spec : ∀ y ∈ μ₁.support,
        ExecCodeDistBy leaf (.loop cond body) y (μ₂ y) T_rem ∧
        (μ₂ y).map obs = foldStepPMF stepLaw (i + 1) m (obs y) ∧
        ∀ z ∈ (μ₂ y).support, I n z := fun y hy => by
      have hI : I (i + 1) y := hsup₁ y hy
      dsimp only [μ₂]
      rw [dite_eq_left hI]
      exact (ih (i + 1) (by omega) y hI).choose_spec
    have hcost : T_step i + 2 + ∑' y, μ₁ y * T_rem =
        2 + ∑ t ∈ Finset.range (m + 1), (T_step (i + t) + 2) := by
      rw [ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul, Finset.sum_range_succ']
      dsimp only [T_rem]
      simp only [Nat.add_zero]
      have hsum_eq : ∑ t ∈ Finset.range m, (T_step (i + 1 + t) + 2) =
          ∑ t ∈ Finset.range m, (T_step (i + (t + 1)) + 2) :=
        Finset.sum_congr rfl fun t _ => by rw [show i + 1 + t = i + (t + 1) by omega]
      rw [hsum_eq]
      ac_rfl
    refine ⟨μ₁.bind μ₂, ?_, ?_, ?_⟩
    · exact hcost ▸ ExecCodeDistBy.loop_iter hc hbd₁ (fun y hy => (hμ₂_spec y hy).1)
    · rw [PMF.map_bind,
        Cslib.Probability.PMF.bind_congr_on_support μ₁ _ _ fun y hy => (hμ₂_spec y hy).2.1]
      exact (PMF.bind_map μ₁ obs _).symm.trans (by rw [hmap₁, foldStepPMF_succ])
    · intro z hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨y, hy, hzy⟩ := hz
      exact (hμ₂_spec y hy).2.2 z hzy

/-- Bounded-iteration `ExecCodeDist` induction for any fixed-count randomized `Code.loop cond body`
matching an abstract Markov chain `stepLaw : ℕ → α → PMF α` on the observable `obs : Data r → α`,
with exact additive expected time `2 + ∑ t ∈ Finset.range m, (T_step (i + t) + 2)`. -/
theorem execCodeDist_loop_for_law {B : Basis} {r w : ℕ} {α : Type*}
    {cond : Cond r} {body : Code B r} {I : ℕ → Data r → Prop}
    {obs : Data r → α} {stepLaw : ℕ → α → PMF α}
    {T_step : ℕ → ℝ≥0∞} {n : ℕ}
    (hstep : ∀ i < n, ∀ x, I i x →
      cond.Holds x ∧
      ∃ μ : PMF (Data r),
        ExecCodeDist w body x μ (T_step i) ∧
        μ.map obs = stepLaw i (obs x) ∧
        ∀ y ∈ μ.support, I (i + 1) y)
    (hdone : ∀ x, I n x → ¬ cond.Holds x) :
    ∀ m i, i + m = n → ∀ x, I i x →
      ∃ μ : PMF (Data r),
        ExecCodeDist w (.loop cond body) x μ
          (2 + ∑ t ∈ Finset.range m, (T_step (i + t) + 2)) ∧
        μ.map obs = foldStepPMF stepLaw i m (obs x) ∧
        ∀ y ∈ μ.support, I n y :=
  execCodeDistBy_loop_for_law (fun _ => ExecCodeDist.loop_exit) hstep hdone

/-- Law-free specialization of `execCodeDistBy_loop_for_law`. -/
theorem execCodeDistBy_loop_for {B : Basis} {r : ℕ}
    {leaf : Code B r → Data r → ProbComp (Data r × ℕ) → Prop}
    {cond : Cond r} {body : Code B r} {I : ℕ → Data r → Prop}
    {T_step : ℕ → ℝ≥0∞} {n : ℕ}
    (hexit : ∀ x, ¬ cond.Holds x →
      ExecCodeDistBy leaf (.loop cond body) x (PMF.pure x) 2)
    (hstep : ∀ i < n, ∀ x, I i x →
      cond.Holds x ∧
      ∃ μ : PMF (Data r),
        ExecCodeDistBy leaf body x μ (T_step i) ∧
        ∀ y ∈ μ.support, I (i + 1) y)
    (hdone : ∀ x, I n x → ¬ cond.Holds x)
    {x : Data r} (hx : I 0 x) :
    ∃ μ : PMF (Data r),
      ExecCodeDistBy leaf (.loop cond body) x μ
        (2 + ∑ t ∈ Finset.range n, (T_step t + 2)) ∧
      ∀ y ∈ μ.support, I n y := by
  obtain ⟨μ, hbd, _, hsup⟩ := execCodeDistBy_loop_for_law (obs := fun _ => ())
    (stepLaw := fun _ _ => PMF.pure ()) (n := n) hexit
    (fun i hi y hy => by
      obtain ⟨hc, μ, hbd, hsup⟩ := hstep i hi y hy
      exact ⟨hc, μ, hbd, Cslib.Probability.PMF.eq_of_subsingleton _ _, hsup⟩)
    hdone n 0 (Nat.zero_add n) x hx
  exact ⟨μ, by simpa only [Nat.zero_add] using hbd, hsup⟩

/-- Law-free specialization of `execCodeDist_loop_for_law`. -/
theorem execCodeDist_loop_for {B : Basis} {r w : ℕ}
    {cond : Cond r} {body : Code B r} {I : ℕ → Data r → Prop}
    {T_step : ℕ → ℝ≥0∞} {n : ℕ}
    (hstep : ∀ i < n, ∀ x, I i x →
      cond.Holds x ∧
      ∃ μ : PMF (Data r),
        ExecCodeDist w body x μ (T_step i) ∧
        ∀ y ∈ μ.support, I (i + 1) y)
    (hdone : ∀ x, I n x → ¬ cond.Holds x)
    {x : Data r} (hx : I 0 x) :
    ∃ μ : PMF (Data r),
      ExecCodeDist w (.loop cond body) x μ
        (2 + ∑ t ∈ Finset.range n, (T_step t + 2)) ∧
      ∀ y ∈ μ.support, I n y :=
  execCodeDistBy_loop_for (fun _ => ExecCodeDist.loop_exit) hstep hdone hx

open Classical in
private theorem foldStepPMF_updateRange_apply_aux {N : ℕ} {α : Type*}
    (p : Fin N → PMF α) (base : ℕ) (g : Fin N → α) :
    ∀ (m i : ℕ) (_ : base + i + m ≤ N) (f : Fin N → α),
      foldStepPMF (fun r (h : Fin N → α) =>
        if hr : base + r < N then
          (p ⟨base + r, hr⟩).map fun a => Function.update h ⟨base + r, hr⟩ a
        else PMF.pure h) i m f g =
        if ∀ j : Fin N, (j.val < base + i ∨ base + i + m ≤ j.val) → g j = f j then
          ∏ r : Fin m, p ⟨base + i + r.val, by omega⟩ (g ⟨base + i + r.val, by omega⟩)
        else 0 := by
  intro m
  induction m with
  | zero =>
    intro i him f
    simp only [foldStepPMF_zero, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty,
      add_zero]
    by_cases hfg : g = f
    · subst hfg
      rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl)]
    · have hne : ¬ ∀ j : Fin N, (j.val < base + i ∨ base + i ≤ j.val) → g j = f j := fun h =>
        hfg (funext fun j => h j (by omega))
      rw [ite_eq_right hfg, ite_eq_right hne]
  | succ m ih =>
    intro i him f
    rw [foldStepPMF_succ, dite_eq_left (by omega : base + i < N), PMF.bind_map, PMF.bind_apply]
    simp only [Function.comp_apply]
    simp_rw [ih (i + 1) (by omega)]
    set idx : Fin N := ⟨base + i, by omega⟩
    by_cases hout : ∀ j : Fin N, (j.val < base + i ∨ base + i + (m + 1) ≤ j.val) → g j = f j
    · rw [ite_eq_left hout, Fin.prod_univ_succ]
      have honly : ∀ a : α, a ≠ g idx → p idx a *
          (if ∀ j : Fin N, (j.val < base + (i + 1) ∨ base + (i + 1) + m ≤ j.val) →
              g j = Function.update f idx a j then
            ∏ r : Fin m, p ⟨base + (i + 1) + r.val, by omega⟩ (g ⟨base + (i + 1) + r.val, by omega⟩)
          else 0) = 0 := fun a ha => by
        have hno : ¬ ∀ j : Fin N, (j.val < base + (i + 1) ∨ base + (i + 1) + m ≤ j.val) →
            g j = Function.update f idx a j := fun h => by
          have hidx := h idx (Or.inl (Nat.lt_succ_self (base + i)))
          rw [Function.update_self] at hidx
          exact ha hidx.symm
        rw [ite_eq_right hno, mul_zero]
      rw [tsum_eq_single (g idx) honly]
      have hyes : ∀ j : Fin N, (j.val < base + (i + 1) ∨ base + (i + 1) + m ≤ j.val) →
          g j = Function.update f idx (g idx) j := fun j hj => by
        by_cases hje : j = idx
        · subst hje
          rw [Function.update_self]
        · rw [Function.update_of_ne hje]
          have hne : j.val ≠ base + i := fun h => hje (Fin.ext h)
          exact hout j (by omega)
      rw [ite_eq_left hyes]
      congr 1
      exact Finset.prod_congr rfl fun r _ => by
        rw [show (⟨base + (i + 1) + r.val, by omega⟩ : Fin N) =
          ⟨base + i + r.succ.val, by omega⟩ from Fin.ext (by
            dsimp only [Fin.val_succ]
            omega)]
    · rw [ite_eq_right hout]
      refine (tsum_congr fun a => ?_).trans tsum_zero
      have hno : ¬ ∀ j : Fin N, (j.val < base + (i + 1) ∨ base + (i + 1) + m ≤ j.val) →
          g j = Function.update f idx a j := fun h => hout fun j hj => by
        have hne : j ≠ idx := fun heq => by
          have := congrArg Fin.val heq
          dsimp only [idx] at this
          omega
        simpa only [Function.update_of_ne hne] using h j (by omega)
      rw [ite_eq_right hno, mul_zero]

open Classical in
/-- Sequential update of entries `base + 0, ..., base + k - 1` of a function `f₀ : Fin N → α`
by independent coordinate draws `p : Fin N → PMF α` gives the exact product distribution on
`[base, base + k)` with coordinates outside `[base, base + k)` frozen to `f₀`. -/
theorem foldStepPMF_updateRange_apply {N : ℕ} {α : Type*}
    (p : Fin N → PMF α) (base k : ℕ) (hbk : base + k ≤ N) (f₀ g : Fin N → α) :
    foldStepPMF (fun r (f : Fin N → α) =>
      if h : base + r < N then
        (p ⟨base + r, h⟩).map fun a => Function.update f ⟨base + r, h⟩ a
      else PMF.pure f) 0 k f₀ g =
      if ∀ j : Fin N, (j.val < base ∨ base + k ≤ j.val) → g j = f₀ j then
        ∏ r : Fin k, p ⟨base + r.val, by omega⟩ (g ⟨base + r.val, by omega⟩)
      else 0 := by
  simpa only [add_zero] using foldStepPMF_updateRange_apply_aux p base g k 0 (by omega) f₀

private example {w : ℕ} :
    (∃ μ : PMF (Data 1),
      ExecCodeDist (B := Basis.standard) w (.loop (.lt 0 0) .skip)
        ⟨fun _ => 0, fun _ => 0⟩ μ 2 ∧
      ∀ y ∈ μ.support, True) ∧
    foldStepPMF (fun r (f : Fin 1 → ℕ) =>
      if h : 0 + r < 1 then (PMF.pure 7).map fun a => Function.update f ⟨0 + r, h⟩ a
      else PMF.pure f) 0 1 (fun _ => 0) (fun _ => 7) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using
      execCodeDist_loop_for (B := Basis.standard) (w := w) (cond := .lt 0 0) (body := .skip)
        (I := fun _ _ => True) (T_step := fun _ => 0) (n := 0)
        (fun i hi => by omega) (fun _ _ => Nat.lt_irrefl _) trivial
  · rw [foldStepPMF_updateRange_apply (fun _ => PMF.pure 7) 0 1 le_rfl,
      ite_eq_left (fun _ hj => by omega)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
      PMF.pure_apply, ite_true]

end Cslib.WordRAM
