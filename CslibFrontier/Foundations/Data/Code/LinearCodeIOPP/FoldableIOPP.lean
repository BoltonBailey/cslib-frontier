/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import Mathlib.Tactic.Positivity

/-!
# Multi-Round Soundness for Abstract Foldable-Code IOPPs

Establishes unconditional multi-round soundness (`foldable_iopp_multiround_soundness`, Theorem 11)
for any `k`-round `s`-foldable linear code family over any finite field `F` up to the
weighted-curve Mutual Correlated Agreement proximity radius `(1 - e / N)^(s + 1) > 1 - δ`.

For each adaptive folding round `r ∈ {0, …, k - 1}`, the consistent-leaf counts below each node
form a bounded integer weight function capped by `s^(r + 1)` with total capacity
`s^(r + 1) * |Dom (r + 1)| = N`. Applying `weighted_mca_curve_linear` per round bounds the bad
challenge transitions from an `e`-far state to an `e`-close state by `foldMcaBound N δ e s / |F|`,
yielding the final acceptance bound
`(1 - (e + 1) / N)^t + k * foldMcaBound N δ e s / |F|`.

## Main results

* `Cslib.Code.LinearCodeIOPP.foldable_iopp_multiround_soundness`: `t`-query adaptive multi-round
  soundness for any `k`-round `s`-foldable linear code family up to `(1 - e / N)^(s + 1) > 1 - δ`.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Slicing cardinality identity for `S ⊆ (Fin k → F)` along a single coordinate `r : Fin k`. -/
private lemma card_eq_sum_patch_coord {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (r : Fin k) (S : Finset (Fin k → F)) :
    S.card = ∑ ρ : {j : Fin k // j ≠ r} → F,
      (Finset.univ.filter (fun β : F =>
        (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ S)).card :=
  let e : (({j : Fin k // j ≠ r} → F) × F) ≃ (Fin k → F) :=
    { toFun := fun p j => if h : j = r then p.2 else p.1 ⟨j, h⟩
      invFun := fun α => (fun j => α j.val, α r)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp [j.property]) (by simp)
      right_inv := fun α => funext fun j => by dsimp only; split_ifs <;> simp_all }
  card_eq_sum_equiv_slice e S

/-- Decreasing monotonicity of `curveMcaBound` with respect to relative minimum distance `δ' ≥ δ`
when total weight capacity `B * n = N` and threshold `A_thr = N - e` are held fixed. -/
private lemma curveMcaBound_le_foldMcaBound {n d r B N e s : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hr : r = s - 1) (hBN : B * n = N) (hN : 0 < N) (he : e < N)
    (hδ_le : δ ≤ (d : ℝ) / n)
    (hη : 0 < (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ)) :
    curveMcaBound n d r B (N - e) ≤ foldMcaBound N δ e s := by
  subst hr
  unfold curveMcaBound foldMcaBound
  have hBN_real : (B : ℝ) * n = N := by exact_mod_cast hBN
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  rw [show s - 1 + 2 = s + 1 by omega, show B * n - (N - e) + 1 = e + 1 by omega,
    hBN_real, ← one_sub_natDiv_eq_sub_div hN he.le,
    show ((s - 1 : ℕ) : ℝ) + 1 = s by linarith,
    show ((s - 1 : ℕ) : ℝ) + 2 = (s : ℝ) + 1 by linarith]
  refine add_le_add_right ?_ _
  rw [div_le_div_iff₀ (by linarith) hη]
  have hα_le1 : (1 - (e : ℝ) / N) ^ (s + 1) ≤ 1 := by
    refine pow_le_one₀ ?_
      (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) e) (Nat.cast_nonneg N)])
    have : (e : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast he.le)
    linarith
  have hnn : 0 ≤ ((d : ℝ) / n - δ) *
      (2 * ((s - 1 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) * (1 - (1 - (e : ℝ) / N) ^ (s + 1)) +
        2 * (s : ℝ) * ((s : ℝ) + 1)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
  linarith

/-- Domain cardinality scaling across levels of an `s`-foldable family:
`Fintype.card (fam.Dom 0) = s ^ r * Fintype.card (fam.Dom ⟨r, hr⟩)`. -/
private lemma card_dom_eq_pow_mul {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) :
    ∀ (r : ℕ) (hr : r ≤ k),
      Fintype.card (fam.Dom 0) = s ^ r * Fintype.card (fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩)
  | 0, _ => by simp only [pow_zero, one_mul]; rfl
  | r + 1, hr => by
    have hstep : Fintype.card (fam.Dom ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) =
        Fintype.card (fam.Dom ⟨r + 1, Nat.lt_succ_of_le hr⟩) * s := by
      have heq := Fintype.card_congr (fam.fiberEquiv ⟨r, hr⟩)
      rwa [Fintype.card_prod, Fintype.card_fin] at heq
    rw [card_dom_eq_pow_mul fam r (Nat.le_of_succ_le hr), hstep, pow_succ]
    ring

/-- Every node `y : fam.Dom ⟨r, _⟩` has exactly `s ^ r` descendant leaves in `fam.Dom 0`. -/
private lemma card_descendants_eq_pow {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) :
    ∀ (r : ℕ) (hr : r ≤ k) (y : fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩),
      (Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨r, Nat.lt_succ_of_le hr⟩ x = y)).card = s ^ r
  | 0, _, y => by
    let y0 : fam.Dom 0 := y
    have h : Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ x = y0) = {y0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ancestorNode]
      rfl
    change (Finset.univ.filter (fun x : fam.Dom 0 =>
      ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ x = y0)).card = s ^ 0
    rw [h, Finset.card_singleton, pow_zero]
  | r + 1, hr, y => by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (fam.fiberEquiv ⟨r, hr⟩
        (ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x)).2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine (Finset.sum_congr (g := fun _ => s ^ r) rfl fun a _ => ?_).trans (by simp [pow_succ'])
    rw [← card_descendants_eq_pow fam r (Nat.le_of_succ_le hr)
      ((fam.fiberEquiv ⟨r, hr⟩).symm (y, a))]
    congr 1
    ext x
    simp [ancestorNode, parentNode, Equiv.eq_symm_apply, Prod.ext_iff]

/-- `foldOracleAt` at level `r` depends only on challenges at rounds `< r`. -/
private lemma foldOracleAt_eq_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} :
    ∀ (r : Fin (k + 1)), (∀ j : Fin k, j.val < r.val → α₁ j = α₂ j) →
      foldOracleAt fam f₀ prover α₁ r = foldOracleAt fam f₀ prover α₂ r
  | ⟨0, _⟩, _ => rfl
  | ⟨r + 1, hr⟩, hpre => by
    simp only [foldOracleAt]
    exact congrArg (prover ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
      (funext fun j => hpre ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_of_succ_lt_succ hr)⟩ j.isLt)

/-- Leaf path consistency through the first `r` folding rounds. -/
private def leafConsistent {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : ℕ) (x : fam.Dom 0) : Prop :=
  ∀ j : Fin k, j.val < r →
    foldOracleAt fam f₀ prover α j.succ (ancestorNode fam j.succ x) =
      foldWord fam j (foldOracleAt fam f₀ prover α j.castSucc) (α j)
        (ancestorNode fam j.succ x)

private lemma leafConsistent_imp_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} {r : ℕ} (hpre : ∀ j : Fin k, j.val < r → α₁ j = α₂ j) (x : fam.Dom 0)
    (h : leafConsistent fam f₀ prover α₁ r x) :
    leafConsistent fam f₀ prover α₂ r x := fun j hj => by
  rw [← foldOracleAt_eq_of_prefix fam f₀ prover j.succ
      (fun i hi => hpre i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hj))),
    ← foldOracleAt_eq_of_prefix fam f₀ prover j.castSucc (fun i hi => hpre i (lt_trans hi hj)),
    ← hpre j hj]
  exact h j hj

private lemma leafConsistent_iff_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} {r : ℕ} (hpre : ∀ j : Fin k, j.val < r → α₁ j = α₂ j) (x : fam.Dom 0) :
    leafConsistent fam f₀ prover α₁ r x ↔ leafConsistent fam f₀ prover α₂ r x :=
  ⟨leafConsistent_imp_of_prefix fam f₀ prover hpre x,
   leafConsistent_imp_of_prefix fam f₀ prover (fun j hj => (hpre j hj).symm) x⟩

/-- Integer weight at node `y : fam.Dom ⟨r, _⟩`: number of leaves `x` under `y` consistent through
the first `r` rounds. -/
private noncomputable def nodeWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : ℕ) (hr : r ≤ k) (y : fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun x : fam.Dom 0 =>
    ancestorNode fam ⟨r, Nat.lt_succ_of_le hr⟩ x = y ∧ leafConsistent fam f₀ prover α r x)).card

/-- Good-state predicate at folding level `r ≤ k`: the level-`r` prover oracle agrees with some
level-`r` codeword on consistent-leaf weight at least `|Dom 0| - e`. -/
private def goodFoldState {F : Type*} [Field F] [DecidableEq F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (e r : ℕ) (hr : r ≤ k) (α : Fin k → F) : Prop :=
  ∃ c ∈ fam.code ⟨r, Nat.lt_succ_of_le hr⟩,
    Fintype.card (fam.Dom 0) - e ≤
      wtAgree (nodeWeight fam f₀ prover α r hr)
        (foldOracleAt fam f₀ prover α ⟨r, Nat.lt_succ_of_le hr⟩) c

/-- Aggregated parent weight at level `r + 1`, summing `nodeWeight` over the `s` children in the
fiber of `y`. -/
private noncomputable def parentWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : Fin k) (y : fam.Dom r.succ) : ℕ :=
  ∑ a : Fin s, nodeWeight fam f₀ prover α r.val (le_of_lt r.isLt) ((fam.fiberEquiv r).symm (y, a))

private lemma nodeWeight_zero {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) :
    nodeWeight fam f₀ prover α 0 (Nat.zero_le k) = fun _ => 1 := by
  classical
  ext x
  let x0 : fam.Dom 0 := x
  have h : Finset.univ.filter (fun z : fam.Dom 0 =>
      ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧
        leafConsistent fam f₀ prover α 0 z) = {x0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ancestorNode]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  change (Finset.univ.filter (fun z : fam.Dom 0 =>
    ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧ leafConsistent fam f₀ prover α 0 z)).card = 1
  rw [h, Finset.card_singleton]

private lemma not_goodFoldState_zero {F : Type*} [Field F] [DecidableEq F] {s k e : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (hfar : ∀ c ∈ fam.code 0, e < hammingDist f₀ c) (α : Fin k → F) :
    ¬ goodFoldState fam f₀ prover e 0 (Nat.zero_le k) α := by
  rintro ⟨c, hcC, hagr⟩
  rw [nodeWeight_zero] at hagr
  have := wtAgree_one_add_hammingDist f₀ c
  have := hfar c hcC
  change _ ≤ wtAgree (fun _ => 1) f₀ c at hagr
  omega

private lemma parentWeight_le_pow {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : Fin k) (y : fam.Dom r.succ) :
    parentWeight fam f₀ prover α r y ≤ s ^ (r.val + 1) := by
  classical
  calc parentWeight fam f₀ prover α r y
      ≤ ∑ _a : Fin s, s ^ r.val := Finset.sum_le_sum fun a _ => by
        rw [← card_descendants_eq_pow fam r.val r.isLt.le ((fam.fiberEquiv r).symm (y, a))]
        exact Finset.card_le_card fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
    _ = s ^ (r.val + 1) := by simp [pow_succ']

/-- Unfolding a level-`(r + 1)` correlated-agreement codeword tuple contradicts
`¬ goodFoldState r`. -/
private lemma not_corrAgree_of_not_goodFoldState {F : Type*} [Field F] [DecidableEq F]
    {s k e : ℕ} (hs : 2 ≤ s) (fam : FoldableCodeFamily F s k)
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) (α₀ : Fin k → F) (r : Fin k)
    (hnotG0 : ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α₀)
    (v : Fin ((s - 1) + 1) → fam.Dom r.succ → F) :
    let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
    let f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
    ¬ IsCorrAgreeWt (fam.code r.succ) (parentWeight fam f₀ prover α₀ r)
      (Fintype.card (fam.Dom 0) - e) (fun a => fiberDecomp fam r f_r (e_s a)) v := by
  classical
  intro e_s f_r hv
  apply hnotG0
  let v_s : Fin s → fam.Dom r.succ → F := fun a => v (e_s.symm a)
  let c_unfold : fam.Dom r.castSucc → F := fun x =>
    (fam.butterfly r (fam.fiberEquiv r x).fst).symm
      (fun a => v_s a (fam.fiberEquiv r x).fst) (fam.fiberEquiv r x).snd
  refine ⟨c_unfold, fam.unfold_mem r v_s (fun a => hv.1 (e_s.symm a)), hv.2.trans ?_⟩
  rw [wtAgree, Finset.sum_filter, Finset.sum_filter]
  let g : fam.Dom r.castSucc → ℕ := fun x =>
    if f_r x = c_unfold x then nodeWeight fam f₀ prover α₀ r.val r.isLt.le x else 0
  have hsum : ∑ x : fam.Dom r.castSucc, g x =
      ∑ y : fam.Dom r.succ, ∑ b : Fin s, g ((fam.fiberEquiv r).symm (y, b)) :=
    (Fintype.sum_equiv (fam.fiberEquiv r) g (fun p => g ((fam.fiberEquiv r).symm p))
      (fun x => by simp)).trans (Fintype.sum_prod_type _)
  refine le_trans ?_ hsum.ge
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · refine Finset.sum_le_sum fun b _ => ?_
    have hbfly : fam.butterfly r y (fun b' => f_r ((fam.fiberEquiv r).symm (y, b'))) =
        fun a => v_s a y := funext fun a => by
      simpa only [v_s, fiberDecomp, Equiv.apply_symm_apply] using hy (e_s.symm a)
    have hchild :
        f_r ((fam.fiberEquiv r).symm (y, b)) = c_unfold ((fam.fiberEquiv r).symm (y, b)) := by
      simpa only [c_unfold, Equiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using
        congr_fun (congr_arg (fam.butterfly r y).symm hbfly) b
    simp [g, hchild]
  · exact Nat.zero_le _

/-- Level-`(r + 1)` consistent-leaf agreement with `c` is bounded above by the aggregated
`parentWeight` agreement of `foldWord fam r f_r β` with `c`. -/
private lemma wtAgree_nodeWeight_succ_le {F : Type*} [Field F] [DecidableEq F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α₀ α : Fin k → F) (r : Fin k)
    (hpre : ∀ j : Fin k, j.val < r.val → α j = α₀ j) (c : fam.Dom r.succ → F) :
    wtAgree (nodeWeight fam f₀ prover α (r.val + 1) r.isLt)
      (foldOracleAt fam f₀ prover α r.succ) c ≤
      wtAgree (parentWeight fam f₀ prover α₀ r)
        (foldWord fam r (foldOracleAt fam f₀ prover α₀ r.castSucc) (α r)) c := by
  classical
  set f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
  unfold wtAgree
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h1 h2 <;> try exact Nat.zero_le _
  · unfold parentWeight nodeWeight
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (fam.fiberEquiv r (ancestorNode fam r.castSucc x)).2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun a _ => Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, (leafConsistent_iff_of_prefix fam f₀ prover hpre x).mp
      (fun j hj => hx.1.2 j (Nat.lt_succ_of_lt hj))⟩
    rw [Equiv.eq_symm_apply]
    refine Prod.ext ?_ hx.2
    simpa only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, ancestorNode, parentNode]
      using hx.1.1
  · suffices nodeWeight fam f₀ prover α (r.val + 1) r.isLt y = 0 by omega
    rw [nodeWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hanc, hcons⟩
    have hstep := hcons r (Nat.lt_succ_self r.val)
    have hanc' : ancestorNode fam r.succ x = y := hanc
    rw [hanc', foldOracleAt_eq_of_prefix fam f₀ prover r.castSucc hpre, h1] at hstep
    exact h2 hstep.symm

/-- Per-fiber MCA bound: fixing all challenges outside round `r`, at most `foldMcaBound N δ e s`
values of `α r` trigger a bad jump from `¬ goodFoldState r` to `goodFoldState (r + 1)`. -/
private lemma card_jump_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k e d_r : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hδ0 : 0 < δ) (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0)) (he : e < Fintype.card (fam.Dom 0))
    (r : Fin k) (hd_r_pos : 0 < d_r) (hd_r_le : d_r ≤ Fintype.card (fam.Dom r.succ))
    (hmin_r : (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)))
    (hδ_r : δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) (ρ : {j : Fin k // j ≠ r} → F) :
    open scoped Classical in
    ((Finset.univ.filter (fun β : F =>
      let α : Fin k → F := fun j => if h : j = r then β else ρ ⟨j, h⟩
      ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)).card : ℝ) ≤
      foldMcaBound (Fintype.card (fam.Dom 0)) δ e s := by
  classical
  set N := Fintype.card (fam.Dom 0)
  let patch : F → (Fin k → F) := fun β j => if h : j = r then β else ρ ⟨j, h⟩
  set Sρ := Finset.univ.filter (fun β : F =>
    ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) (patch β) ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt (patch β))
  rcases Sρ.eq_empty_or_nonempty with hSρ_emp | ⟨β₀, hβ₀⟩
  · rw [hSρ_emp, Finset.card_empty, Nat.cast_zero]
    unfold foldMcaBound
    positivity
  let α₀ := patch β₀
  have hpre_eq : ∀ β (j : Fin k), j.val < r.val → patch β j = α₀ j := fun β j hj => by
    simp [patch, α₀, Fin.ne_of_val_ne (by omega : j.val ≠ r.val)]
  have hBN : s ^ (r.val + 1) * Fintype.card (fam.Dom r.succ) = N :=
    (card_dom_eq_pow_mul fam (r.val + 1) r.isLt).symm
  have hn_r_pos : 0 < Fintype.card (fam.Dom r.succ) :=
    Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hBN
      omega
  let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
  let f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
  let u_fold : Fin ((s - 1) + 1) → fam.Dom r.succ → F := fun a => fiberDecomp fam r f_r (e_s a)
  have hSρ_prop : ∀ β ∈ Sρ, ∃ c ∈ fam.code r.succ,
      N - e ≤ wtAgree (parentWeight fam f₀ prover α₀ r) (curveEval u_fold β) c ∧
      ∀ v : Fin ((s - 1) + 1) → fam.Dom r.succ → F,
        IsCorrAgreeWt (fam.code r.succ) (parentWeight fam f₀ prover α₀ r) (N - e) u_fold v →
          c ≠ curveEval v β := fun β hβ => by
    rcases (Finset.mem_filter.mp hβ).2.2 with ⟨c, hcC, hagr⟩
    refine ⟨c, hcC, ?_, fun v hv =>
      absurd hv (not_corrAgree_of_not_goodFoldState hs fam f₀ prover α₀ r
        (Finset.mem_filter.mp hβ₀).2.1 v)⟩
    rw [show curveEval u_fold β = foldWord fam r f_r β from
      funext fun _ => Fintype.sum_equiv e_s _ _ (fun _ => rfl)]
    simpa only [patch, ↓reduceDIte] using
      hagr.trans (wtAgree_nodeWeight_succ_le fam f₀ prover α₀ (patch β) r (hpre_eq β) c)
  have hη_r : 0 < (((N - e : ℕ) : ℝ) / ((s ^ (r.val + 1) : ℕ) * Fintype.card (fam.Dom r.succ))) ^
      ((s - 1) + 2) - (1 - (d_r : ℝ) / Fintype.card (fam.Dom r.succ)) := by
    rw [show ((s ^ (r.val + 1) : ℕ) : ℝ) * Fintype.card (fam.Dom r.succ) = N by exact_mod_cast hBN,
      ← one_sub_natDiv_eq_sub_div hN he.le, show s - 1 + 2 = s + 1 by omega]
    linarith
  exact (weighted_mca_curve_linear hn_r_pos hd_r_pos hd_r_le (by omega : 1 ≤ s - 1)
    (pow_pos (by omega : 0 < s) (r.val + 1)) (by omega) hmin_r
    (parentWeight fam f₀ prover α₀ r) (parentWeight_le_pow fam f₀ prover α₀ r) hη_r u_fold
    Sρ hSρ_prop).trans (curveMcaBound_le_foldMcaBound hs rfl hBN hN he hδ_r hη)

/-- Total jump-set cardinality bound at round `r`: summing `card_jump_fiber_le` over the `k - 1`
remaining challenges yields `|Jump r| ≤ foldMcaBound N δ e s * |F|^(k - 1)`. -/
private lemma card_jump_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k e d_r : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hδ0 : 0 < δ) (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0)) (he : e < Fintype.card (fam.Dom 0))
    (r : Fin k) (hd_r_pos : 0 < d_r) (hd_r_le : d_r ≤ Fintype.card (fam.Dom r.succ))
    (hmin_r : (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)))
    (hδ_r : δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) :
    open scoped Classical in
    ((Finset.univ.filter (fun α : Fin k → F =>
      ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)).card : ℝ) ≤
      foldMcaBound (Fintype.card (fam.Dom 0)) δ e s * (Fintype.card F : ℝ) ^ (k - 1) := by
  classical
  set JumpR := Finset.univ.filter (fun α : Fin k → F =>
    ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)
  calc (JumpR.card : ℝ)
      = ∑ ρ : {j : Fin k // j ≠ r} → F,
          ((Finset.univ.filter (fun β : F =>
            (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ JumpR)).card : ℝ) := by
        exact_mod_cast card_eq_sum_patch_coord r JumpR
    _ ≤ ∑ _ρ : {j : Fin k // j ≠ r} → F, foldMcaBound (Fintype.card (fam.Dom 0)) δ e s :=
        Finset.sum_le_sum fun ρ _ => by
          simpa only [JumpR, Finset.mem_filter, Finset.mem_univ, true_and] using
            card_jump_fiber_le hs hδ0 fam hN he r hd_r_pos hd_r_le hmin_r hδ_r hη f₀ prover ρ
    _ = foldMcaBound (Fintype.card (fam.Dom 0)) δ e s * (Fintype.card F : ℝ) ^ (k - 1) := by
        simp [Fintype.card_subtype_compl, Fintype.card_unique, mul_comm]

private lemma badAlpha_subset_biUnion_jump {F : Type*} [Field F] [DecidableEq F]
    {s k e : ℕ} (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F)
    (prover : AdaptiveFoldProver fam)
    (hnotG0 : ∀ α, ¬ goodFoldState fam f₀ prover e 0 (Nat.zero_le k) α)
    (α : Fin k → F) (hGk : goodFoldState fam f₀ prover e k le_rfl α) :
    ∃ r : Fin k, ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt α := by
  suffices ∀ (m : ℕ) (hm : m ≤ k), goodFoldState fam f₀ prover e m hm α →
      ∃ r : Fin k, ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α from this k le_rfl hGk
  intro m
  induction m with
  | zero => exact fun _ hG0 => absurd hG0 (hnotG0 α)
  | succ m ih =>
    intro hm hGm1
    by_cases hGm : goodFoldState fam f₀ prover e m (Nat.le_of_succ_le hm) α
    · exact ih (Nat.le_of_succ_le hm) hGm
    · exact ⟨⟨m, hm⟩, hGm, hGm1⟩

private lemma card_consistentLeaves_eq_sum_nodeWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) :
    open scoped Classical in
    (Finset.univ.filter (fun x : fam.Dom 0 => leafConsistent fam f₀ prover α k x)).card =
      ∑ y : fam.Dom ⟨k, Nat.lt_succ_self k⟩, nodeWeight fam f₀ prover α k le_rfl y := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := ancestorNode fam ⟨k, Nat.lt_succ_self k⟩) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
  ext x
  simp [and_comm]

/-- **Theorem 11 (Unconditional Multi-Round Soundness for Abstract Foldable-Code IOPPs).**
For any `k`-round `s`-foldable linear code family over a finite field `F` whose levels `1, …, k`
have relative minimum distance at least `δ > 0`, any proximity parameter `e < |Dom 0|` satisfying
`(1 - e / |Dom 0|)^(s + 1) > 1 - δ`, any word `f₀` at Hamming distance `> e` from `fam.code 0`,
and any adaptive prover, the fraction of challenge-query pairs `(α, q)` accepted by the `t`-query
foldable IOPP verifier is at most
`(1 - (e + 1) / |Dom 0|)^t + k * foldMcaBound |Dom 0| δ e s / |F|`. -/
theorem foldable_iopp_multiround_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k t e : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0))
    (he : e < Fintype.card (fam.Dom 0))
    (hdist : ∀ r : Fin k, ∃ d_r : ℕ, 0 < d_r ∧ d_r ≤ Fintype.card (fam.Dom r.succ) ∧
      (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)) ∧
      δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (hfar : ∀ c ∈ fam.code 0, e < hammingDist f₀ c)
    (prover : AdaptiveFoldProver fam)
    (Acc : Finset ((Fin k → F) × (Fin t → fam.Dom 0)))
    (hAcc : ∀ p ∈ Acc, foldableVerifierAccepts fam f₀ prover p.fst p.snd) :
    (Acc.card : ℝ) /
        ((Fintype.card F : ℝ) ^ k * (Fintype.card (fam.Dom 0) : ℝ) ^ t) ≤
      (1 - ((e + 1 : ℕ) : ℝ) / Fintype.card (fam.Dom 0)) ^ t +
        (k : ℝ) * foldMcaBound (Fintype.card (fam.Dom 0)) δ e s / (Fintype.card F : ℝ) := by
  classical
  have _ := ht
  have _ := hδ1
  set N := Fintype.card (fam.Dom 0)
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let BadAlpha : Finset (Fin k → F) := Finset.univ.filter (goodFoldState fam f₀ prover e k le_rfl)
  have hBadAlpha_le : (BadAlpha.card : ℝ) ≤ (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) :=
    calc (BadAlpha.card : ℝ)
        ≤ ∑ r : Fin k, ((Finset.univ.filter fun α : Fin k → F =>
            ¬ goodFoldState fam f₀ prover e r.val r.isLt.le α ∧
              goodFoldState fam f₀ prover e (r.val + 1) r.isLt α).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card fun α hα => by
            obtain ⟨r, h1, h2⟩ := badAlpha_subset_biUnion_jump fam f₀ prover
              (not_goodFoldState_zero fam f₀ prover hfar) α (Finset.mem_filter.mp hα).2
            exact Finset.mem_biUnion.mpr
              ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).trans
            Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, (foldMcaBound N δ e s * (q : ℝ) ^ (k - 1)) :=
          Finset.sum_le_sum fun r _ => by
          rcases hdist r with ⟨d_r, hd_r_pos, hd_r_le, hmin_r, hδ_r⟩
          exact card_jump_le hs hδ0 fam hN he r hd_r_pos hd_r_le hmin_r hδ_r hη f₀ prover
      _ = (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by simp [mul_assoc]
  have hAcc_le_nat : Acc.card ≤ BadAlpha.card * N ^ t + q ^ k * (N - (e + 1)) ^ t := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      card_acc_le_bad_add_good_pow (M := N - (e + 1)) Acc BadAlpha fun α hα => by
        by_cases hfk : foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩ ∈
            fam.code ⟨k, Nat.lt_succ_self k⟩
        · refine card_filter_pi_le_pow _
            (Finset.univ.filter (fun x : fam.Dom 0 => leafConsistent fam f₀ prover α k x)) ?_
            fun qs hqs ℓ =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j _ => (hAcc (α, qs) hqs).2 ℓ j⟩
          by_contra hgt
          refine hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hfk, ?_⟩)
          simp only [wtAgree, Finset.filter_true]
          rw [← card_consistentLeaves_eq_sum_nodeWeight]
          omega
        · simp [Finset.filter_eq_empty_iff.mpr fun qs _ hqs => hfk (hAcc (α, qs) hqs).1]
  calc (Acc.card : ℝ) / ((q : ℝ) ^ k * (N : ℝ) ^ t)
      ≤ ((BadAlpha.card : ℝ) * (N : ℝ) ^ t + (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t) /
          ((q : ℝ) ^ k * (N : ℝ) ^ t) := by
        gcongr
        exact_mod_cast hAcc_le_nat
    _ = (1 - ((e + 1 : ℕ) : ℝ) / N) ^ t + (BadAlpha.card : ℝ) / (q : ℝ) ^ k := by
        rw [one_sub_natDiv_eq_sub_div hN (by omega), div_pow]
        field_simp
        ring
    _ ≤ (1 - ((e + 1 : ℕ) : ℝ) / N) ^ t + (k : ℝ) * foldMcaBound N δ e s / q := by
        refine add_le_add le_rfl ?_
        rw [div_le_div_iff₀ (by positivity) hq_pos,
          show (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * q by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]]
        nlinarith [hBadAlpha_le]

end Cslib.Code.LinearCodeIOPP
