/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Probability.StatisticalDistance.XOR

import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instance-Dependent Commitment Security Amplification

This module formalizes security amplification for non-interactive instance-dependent bit-commitment
schemes over finite probability mass functions (`PMF`):

* The honest-sender binding probability `bindingProb p₀ p₁ = Pr[p₀ ∈ supp(p₁)]`, its lower bound
  against statistical distance (`one_sub_bindingProb_le_dist`), and its exact transformation laws
  under `k`-fold independent repetition (`dist_iid_le_one_sub`, `bindingProb_iid`) and `k`-fold
  XOR secret sharing (`bindingProb_xorMix_le`).
* The two-fold operation algebra `ComOp` (`rep` / `share`), its action `applyComOps` on finite-PMF
  instance-dependent commitment schemes, and the security preservation theorem
  `applyComOps_security`.
* A scalar schedule existence lemma (`amplifyCommitment_exists`) constructing a two-phase greedy
  doubling schedule (`greedyPhase1` followed by `phase2Ops`) that maps any pair of hiding and
  honest-sender binding errors `(p, q)` with gap `p + q ≤ 1 - g` (`0 < g ≤ 1`) to `(η, η)` in
  `O(log(1/g) + log log(1/η))` doubling steps (combining with `applyComOps_security` to amplify a
  `PMFIDCommitment`).

## Main definitions

* `Cslib.Probability.PMFIDCommitment`: non-interactive
  instance-dependent bit-commitment scheme over finite PMFs.
* `Cslib.Probability.bindingProb`: honest-sender binding error
  `Pr[p₀ ∈ supp(p₁)]`.
* `Cslib.Probability.ComOp`, `comOpStep`, `comOpStepList`,
  `applyComOps`: two-fold repetition and XOR-sharing amplification combinators.

## Main results

* `Cslib.Probability.one_sub_bindingProb_le_dist`:
  `1 - bindingProb p₀ p₁ ≤ dist p₀ p₁`.
* `Cslib.Probability.dist_iid_le_one_sub`,
  `Cslib.Probability.bindingProb_iid`: exact repetition bounds.
* `Cslib.Probability.bindingProb_xorMix_le`: XOR-sharing binding bound.
* `Cslib.Probability.applyComOps_security`: soundness of iterated
  two-fold repetition and sharing schedules.
* `Cslib.Probability.amplifyCommitment_exists`: scalar schedule existence lemma amplifying
  hiding/binding error bounds `(p, q)` to arbitrary error `η > 0` in
  `O(log(1/g) + log log(1/η))` doubling steps.
-/

public section

noncomputable section

open Cslib Cslib.Probability Cslib.Complexity
open scoped BigOperators Cslib.Probability.PMF ENNReal

namespace Cslib.Probability

/-! ### 1. Finite-PMF Instance-Dependent Commitments and Binding Probability -/

section BasicOperations

variable {α C : Type*}

/-- A non-interactive instance-dependent bit-commitment scheme over a commitment type `C`,
assigning to each instance `x : α` and bit `b : Bool` a probability mass function `commit x b`. -/
@[ext]
structure PMFIDCommitment (α C : Type*) where
  /-- Commitment distribution on instance `x` and bit `b`. -/
  commit : α → Bool → _root_.PMF C

/-- Binding probability `Pr[p₀ ∈ supp(p₁)]` for probability mass functions. -/
def bindingProb (p₀ p₁ : _root_.PMF C) : ℝ :=
  (p₀.toOuterMeasure p₁.support).toReal

theorem bindingProb_eq_toOuterMeasure (p₀ p₁ : _root_.PMF C) :
    bindingProb p₀ p₁ = (p₀.toOuterMeasure p₁.support).toReal := by
  rfl

theorem bindingProb_nonneg (p₀ p₁ : _root_.PMF C) : 0 ≤ bindingProb p₀ p₁ :=
  ENNReal.toReal_nonneg

theorem bindingProb_le_one (p₀ p₁ : _root_.PMF C) : bindingProb p₀ p₁ ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one p₀ p₁.support

namespace PMFIDCommitment

/-- Statistical honest-sender `q`-binding on YES instances of `P`:
for every `x ∈ P.yes` and `b : Bool`, `Pr[Com_x(b) ∈ supp(Com_x(!b))] ≤ q x`. -/
def IsHonestSenderBinding (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (q : α → ℝ) : Prop :=
  ∀ x ∈ P.yes, ∀ b : Bool,
    ((com.commit x b).toOuterMeasure (com.commit x (!b)).support).toReal ≤ q x

theorem isHonestSenderBinding_iff (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (q : α → ℝ) :
    com.IsHonestSenderBinding P q ↔
      ∀ x ∈ P.yes, ∀ b : Bool,
        ((com.commit x b).toOuterMeasure (com.commit x (!b)).support).toReal ≤ q x := by
  rfl

/-- Statistical `p`-hiding on NO instances of `P`:
for every `x ∈ P.no`, `dist (Com_x false) (Com_x true) ≤ p x`. -/
def IsStatisticallyHiding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) : Prop :=
  ∀ x ∈ P.no, dist (com.commit x false) (com.commit x true) ≤ p x

theorem isStatisticallyHiding_iff [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) :
    com.IsStatisticallyHiding P p ↔
      ∀ x ∈ P.no, dist (com.commit x false) (com.commit x true) ≤ p x := by
  rfl

end PMFIDCommitment

open Classical in
private theorem one_sub_bindingProb_eq_sum [Fintype C] (p q : _root_.PMF C) :
    1 - bindingProb p q = ∑ a : C, if a ∉ q.support then (p a).toReal else 0 := by
  have hcompl := PMF.toOuterMeasure_toReal_add_compl p q.support
  rw [← bindingProb_eq_toOuterMeasure, PMF.toOuterMeasure_apply_toReal] at hcompl
  simpa only [Set.mem_compl_iff] using (eq_sub_of_add_eq' hcompl).symm

/-- Honest-sender `q`-binding implies statistical distance at least `1 - q`:
`1 - Pr[p₀ ∈ supp(p₁)] ≤ dist p₀ p₁`. -/
theorem one_sub_bindingProb_le_dist [Fintype C] (p₀ p₁ : _root_.PMF C) :
    1 - bindingProb p₀ p₁ ≤ dist p₀ p₁ := by
  classical
  have hsum_min := PMF.sum_min_toReal p₀ p₁
  have hle : ∑ c : C, min (p₀ c).toReal (p₁ c).toReal ≤ bindingProb p₀ p₁ := by
    rw [bindingProb, PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : c ∈ p₁.support
    · simp only [hc, ↓reduceIte]
      exact min_le_left _ _
    · simp only [hc, ↓reduceIte]
      have h0 : p₁ c = 0 := by simpa [_root_.PMF.mem_support_iff] using hc
      rw [h0, ENNReal.toReal_zero, min_eq_right ENNReal.toReal_nonneg]
  linarith

/-- Repetition (`PMF.iid`) degrades statistical distance at most to `1 - (1 - dist p₀ p₁)^k`. -/
theorem dist_iid_le_one_sub [Fintype C] (p₀ p₁ : _root_.PMF C) (k : ℕ) :
    dist (PMF.iid p₀ k) (PMF.iid p₁ k) ≤ 1 - (1 - dist p₀ p₁) ^ k := by
  have hmin_k := PMF.sum_min_toReal (PMF.iid p₀ k) (PMF.iid p₁ k)
  have hmin_1 := PMF.sum_min_toReal p₀ p₁
  have hprod_le : (∑ c : C, min (p₀ c).toReal (p₁ c).toReal) ^ k ≤
      ∑ v : Fin k → C, min ((PMF.iid p₀ k) v).toReal ((PMF.iid p₁ k) v).toReal := by
    have hpow : (∑ c : C, min (p₀ c).toReal (p₁ c).toReal) ^ k =
        ∑ v : Fin k → C, ∏ i : Fin k, min (p₀ (v i)).toReal (p₁ (v i)).toReal := by
      have h1 : (∑ c : C, min (p₀ c).toReal (p₁ c).toReal) ^ k =
          ∏ _i : Fin k, ∑ c : C, min (p₀ c).toReal (p₁ c).toReal := by simp
      rw [h1, Fintype.prod_sum]
    rw [hpow]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [PMF.iid_apply, PMF.iid_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
    exact le_min
      (Finset.prod_le_prod₀ (fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        fun _ _ => min_le_left _ _)
      (Finset.prod_le_prod₀ (fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        fun _ _ => min_le_right _ _)
  rw [hmin_1, hmin_k] at hprod_le
  linarith

/-- Repetition (`PMF.iid`) amplifies honest-sender binding exponentially:
`Pr[p₀^⊗k ∈ supp(p₁^⊗k)] = (Pr[p₀ ∈ supp(p₁)])^k`. -/
theorem bindingProb_iid [Finite C] (p₀ p₁ : _root_.PMF C) (k : ℕ) :
    bindingProb (PMF.iid p₀ k) (PMF.iid p₁ k) = bindingProb p₀ p₁ ^ k := by
  cases nonempty_fintype C
  classical
  rw [bindingProb, bindingProb, PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  have hpow : (∑ c : C, if c ∈ p₁.support then (p₀ c).toReal else 0) ^ k =
      ∑ v : Fin k → C, ∏ i : Fin k, if v i ∈ p₁.support then (p₀ (v i)).toReal else 0 := by
    have h1 : (∑ c : C, if c ∈ p₁.support then (p₀ c).toReal else 0) ^ k =
        ∏ _i : Fin k, ∑ c : C, if c ∈ p₁.support then (p₀ c).toReal else 0 := by simp
    rw [h1, Fintype.prod_sum]
  rw [hpow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PMF.mem_support_iid_iff, PMF.iid_apply, ENNReal.toReal_prod]
  by_cases hv : ∀ i : Fin k, v i ∈ p₁.support
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    push Not at hv
    obtain ⟨i₀, hi₀⟩ := hv
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Sharing (`PMF.xorMix`) degrades honest-sender binding at most to `1 - (1 - q)^k`:
if `Pr[p₀ ∈ supp(p₁)] ≤ q`, `Pr[p₁ ∈ supp(p₀)] ≤ q`, and `q ≤ 1`, then for both `c : Bool`,
`Pr[xorMix p₀ p₁ k c ∈ supp(xorMix p₀ p₁ k (!c))] ≤ 1 - (1 - q)^k`. -/
theorem bindingProb_xorMix_le [Fintype C] (p₀ p₁ : _root_.PMF C) {k : ℕ} (hk : k ≠ 0)
    {q : ℝ} (hq0 : bindingProb p₀ p₁ ≤ q) (hq1 : bindingProb p₁ p₀ ≤ q) (hq_le : q ≤ 1)
    (c : Bool) :
    bindingProb (PMF.xorMix p₀ p₁ k c) (PMF.xorMix p₀ p₁ k (!c)) ≤ 1 - (1 - q) ^ k := by
  classical
  let μ := PMF.xorMix p₀ p₁ k c
  let ν := PMF.xorMix p₀ p₁ k (!c)
  have hcompl : 1 - bindingProb μ ν =
      ∑ v : Fin k → C, if v ∉ ν.support then (μ v).toReal else 0 :=
    one_sub_bindingProb_eq_sum μ ν
  have hnot_supp (b : BitString k) (hb : parity k b = c) (v : Fin k → C)
      (hv : ∀ i : Fin k, v i ∉ (bif !(b i) then p₁ else p₀).support) :
      v ∉ ν.support := by
    intro hmem
    have hpos : 0 < (ν v).toReal :=
      ENNReal.toReal_pos ((_root_.PMF.mem_support_iff ν v).mp hmem) (_root_.PMF.apply_ne_top ν v)
    rw [show (ν v).toReal = _ from PMF.toReal_xorMix p₀ p₁ hk (!c) v] at hpos
    have hnum_pos : 0 < ∑ b' : BitString k,
        if parity k b' = !c then
          ∏ i, ((bif b' i then p₁ else p₀) (v i)).toReal
        else 0 := (div_pos_iff_of_pos_right (by positivity)).mp hpos
    have hex_b' : ∃ b' : BitString k,
        0 < (if parity k b' = !c then
          ∏ i, ((bif b' i then p₁ else p₀) (v i)).toReal
        else 0) := by
      by_contra hall
      push Not at hall
      have hle0 : (∑ b' : BitString k,
          if parity k b' = !c then
            ∏ i, ((bif b' i then p₁ else p₀) (v i)).toReal
          else 0) ≤ 0 := Finset.sum_nonpos fun b' _ => hall b'
      linarith
    obtain ⟨b', hb'_pos⟩ := hex_b'
    split_ifs at hb'_pos with hpar
    · have hne : b ≠ b' := by
        intro heq
        subst heq
        rw [hb] at hpar
        cases c <;> simp at hpar
      have hex : ∃ i₀ : Fin k, b' i₀ = !(b i₀) := by
        by_contra hall
        push Not at hall
        apply hne
        funext i
        have hi := hall i
        cases hb1 : b i <;> cases hb2 : b' i <;> simp_all
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ((bif b' i₀ then p₁ else p₀) (v i₀)).toReal = 0 := by
        have hns := hv i₀
        rw [← hi₀, _root_.PMF.mem_support_iff, not_not] at hns
        rw [hns]
        simp
      have hprod0 : ∏ i, ((bif b' i then p₁ else p₀) (v i)).toReal = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
      linarith
    · linarith
  have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hterm_b (b : BitString k) (hb : parity k b = c) :
      (1 - q) ^ k ≤ ∑ v : Fin k → C,
        if v ∉ ν.support then ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal else 0 := by
    have hcoord (i : Fin k) : 1 - q ≤
        ∑ a : C, if a ∉ (bif !(b i) then p₁ else p₀).support then
          ((bif b i then p₁ else p₀) a).toReal
        else 0 := by
      rw [← one_sub_bindingProb_eq_sum]
      cases b i
      · simp only [Bool.not_false, Bool.cond_false, Bool.cond_true]; linarith
      · simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]; linarith
    have hprod_ge : (1 - q) ^ k ≤
        ∏ i : Fin k, ∑ a : C,
          if a ∉ (bif !(b i) then p₁ else p₀).support then
            ((bif b i then p₁ else p₀) a).toReal
          else 0 := by
      have hconst : (1 - q) ^ k = ∏ _i : Fin k, (1 - q) := by simp
      rw [hconst]
      exact Finset.prod_le_prod₀ (fun _ _ => h1q_nonneg) fun i _ => hcoord i
    rw [Fintype.prod_sum] at hprod_ge
    refine hprod_ge.trans (Finset.sum_le_sum fun v _ => ?_)
    by_cases hv : ∀ i : Fin k, v i ∉ (bif !(b i) then p₁ else p₀).support
    · have hnot := hnot_supp b hb v hv
      rw [ite_eq_left hnot]
      refine le_of_eq (Finset.prod_congr rfl fun i _ => ite_eq_left (hv i))
    · push Not at hv
      obtain ⟨i₀, hi₀⟩ := hv
      have hzero : ∏ i : Fin k,
          (if v i ∉ (bif !(b i) then p₁ else p₀).support then
            ((bif b i then p₁ else p₀) (v i)).toReal
          else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_not.mpr hi₀))
      rw [hzero]
      by_cases hnot : v ∉ ν.support
      · rw [ite_eq_left hnot]
        exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
      · rw [ite_eq_right hnot]
  have hcard_par : ((Finset.univ.filter fun b : BitString k =>
      parity k b = c).card : ℝ) = (2 : ℝ) ^ (k - 1) := by
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    cases c
    · exact_mod_cast card_filter_parity_eq_false hk1
    · exact_mod_cast card_filter_parity_eq_true hk1
  have hge : (1 - q) ^ k ≤ ∑ v : Fin k → C, if v ∉ ν.support then (μ v).toReal else 0 := by
    have hrew : (∑ v : Fin k → C, if v ∉ ν.support then (μ v).toReal else 0) =
        (∑ b : BitString k, if parity k b = c then
          ∑ v : Fin k → C, if v ∉ ν.support then
            ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal
          else 0
        else 0) / (2 : ℝ) ^ (k - 1) := by
      trans ∑ v : Fin k → C,
          (∑ b : BitString k, if parity k b = c then
            if v ∉ ν.support then ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal else 0
          else 0) / (2 : ℝ) ^ (k - 1)
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∉ ν.support
        · rw [ite_eq_left hv]
          have hcond : ∀ b : BitString k,
              (if parity k b = c then
                if v ∉ ν.support then ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal else 0
              else 0) =
              if parity k b = c then ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal else 0 :=
            fun b => by rw [ite_eq_left hv]
          simp_rw [hcond]
          exact PMF.toReal_xorMix p₀ p₁ hk c v
        · rw [ite_eq_right hv]
          have hcond : ∀ b : BitString k,
              (if parity k b = c then
                if v ∉ ν.support then ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal else 0
              else 0) = 0 := fun b => by rw [ite_eq_right hv]; split_ifs <;> rfl
          simp_rw [hcond]
          simp
      · rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : parity k b = c <;> simp [hb]
    rw [hrew, le_div_iff₀ (by positivity)]
    calc
      (1 - q) ^ k * (2 : ℝ) ^ (k - 1)
        = ∑ _b ∈ Finset.univ.filter (fun b : BitString k => parity k b = c),
            (1 - q) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_par, mul_comm]
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : BitString k => parity k b = c),
            ∑ v : Fin k → C, if v ∉ ν.support then
              ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal
            else 0 :=
          Finset.sum_le_sum fun b hb => hterm_b b (Finset.mem_filter.mp hb).2
      _ = ∑ b : BitString k, if parity k b = c then
            ∑ v : Fin k → C, if v ∉ ν.support then
              ∏ i, ((bif b i then p₁ else p₀) (v i)).toReal
            else 0
          else 0 := by
          rw [Finset.sum_filter]
  linarith

/-- `k`-fold independent repetition of a finite-PMF instance-dependent commitment scheme. -/
def PMFIDCommitment.repeatCom (com : PMFIDCommitment α C) (k : ℕ) :
    PMFIDCommitment α (Fin k → C) where
  commit x b := PMF.iid (com.commit x b) k

/-- `k`-fold XOR-sharing of a finite-PMF instance-dependent commitment scheme. -/
def PMFIDCommitment.shareCom [Fintype C] (com : PMFIDCommitment α C) (k : ℕ) :
    PMFIDCommitment α (Fin k → C) where
  commit x b := PMF.xorMix (com.commit x false) (com.commit x true) k b

theorem PMFIDCommitment.repeatCom_binding [Finite C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (q : α → ℝ) (k : ℕ)
    (hbind : com.IsHonestSenderBinding P q) :
    (com.repeatCom k).IsHonestSenderBinding P (fun x => (q x) ^ k) := by
  rw [PMFIDCommitment.isHonestSenderBinding_iff] at hbind ⊢
  intro x hx b
  dsimp only [repeatCom]
  change bindingProb (PMF.iid (com.commit x b) k) (PMF.iid (com.commit x (!b)) k) ≤ (q x) ^ k
  rw [bindingProb_iid]
  exact pow_le_pow_left₀ (bindingProb_nonneg _ _) (hbind x hx b) k

theorem PMFIDCommitment.repeatCom_hiding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) (hp1 : ∀ x ∈ P.no, p x ≤ 1) (k : ℕ)
    (hhid : com.IsStatisticallyHiding P p) :
    (com.repeatCom k).IsStatisticallyHiding P (fun x => 1 - (1 - p x) ^ k) := by
  rw [PMFIDCommitment.isStatisticallyHiding_iff] at hhid ⊢
  intro x hx
  dsimp only [repeatCom]
  have h1 := dist_iid_le_one_sub (com.commit x false) (com.commit x true) k
  have hd : dist (com.commit x false) (com.commit x true) ≤ p x := hhid x hx
  have hpow : (1 - p x) ^ k ≤ (1 - dist (com.commit x false) (com.commit x true)) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hp1 x hx)) (sub_le_sub_left hd 1) k
  exact h1.trans (sub_le_sub_left hpow 1)

theorem PMFIDCommitment.shareCom_hiding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) {k : ℕ} (hk : k ≠ 0)
    (hhid : com.IsStatisticallyHiding P p) :
    (com.shareCom k).IsStatisticallyHiding P (fun x => (p x) ^ k) := by
  rw [PMFIDCommitment.isStatisticallyHiding_iff] at hhid ⊢
  intro x hx
  dsimp only [shareCom]
  rw [PMF.dist_xorMix _ _ hk]
  exact pow_le_pow_left₀ dist_nonneg (hhid x hx) k

theorem PMFIDCommitment.shareCom_binding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (q : α → ℝ) (hq1 : ∀ x ∈ P.yes, q x ≤ 1) {k : ℕ} (hk : k ≠ 0)
    (hbind : com.IsHonestSenderBinding P q) :
    (com.shareCom k).IsHonestSenderBinding P (fun x => 1 - (1 - q x) ^ k) := by
  rw [PMFIDCommitment.isHonestSenderBinding_iff] at hbind ⊢
  intro x hx b
  dsimp only [shareCom]
  exact bindingProb_xorMix_le (com.commit x false) (com.commit x true) hk
    (hbind x hx false) (hbind x hx true) (hq1 x hx) b

end BasicOperations

/-! ### 2. Two-Phase Greedy Doubling Security Amplification -/

section GreedyAmplification

/-- Elementary 2-fold commitment amplification operation: repetition or XOR-sharing. -/
inductive ComOp : Type
  | rep : ComOp
  | share : ComOp
  deriving DecidableEq, Repr

/-- Action of a single `ComOp` on hiding/binding upper bounds `(p, q)`. -/
def comOpStep (op : ComOp) (pq : ℝ × ℝ) : ℝ × ℝ :=
  match op with
  | .rep => (2 * pq.1 - pq.1 ^ 2, pq.2 ^ 2)
  | .share => (pq.1 ^ 2, 2 * pq.2 - pq.2 ^ 2)

/-- Action of a list of `ComOp`s (applied left-to-right) on `(p, q)`. -/
def comOpStepList : List ComOp → ℝ × ℝ → ℝ × ℝ
  | [], pq => pq
  | op :: ops, pq => comOpStepList ops (comOpStep op pq)

theorem comOpStepList_append (ops₁ ops₂ : List ComOp) (pq : ℝ × ℝ) :
    comOpStepList (ops₁ ++ ops₂) pq = comOpStepList ops₂ (comOpStepList ops₁ pq) := by
  induction ops₁ generalizing pq with
  | nil => rfl
  | cons op ops ih => exact ih (comOpStep op pq)

/-- Target commitment type after applying a list of `2`-fold operations. -/
@[expose] def ComSpace (C : Type*) : List ComOp → Type _
  | [] => C
  | _ :: ops => ComSpace (Fin 2 → C) ops

/-- `Fintype` instance on `ComSpace C ops`. -/
@[instance_reducible]
def fintypeComSpace {C : Type*} [Fintype C] : (ops : List ComOp) → Fintype (ComSpace C ops)
  | [] => inferInstanceAs (Fintype C)
  | _ :: ops => @fintypeComSpace (Fin 2 → C) inferInstance ops

/-- Apply a list of `2`-fold repetition/sharing operations to a finite-PMF commitment scheme. -/
def applyComOps {α C : Type*} [Fintype C] :
    (ops : List ComOp) → PMFIDCommitment α C → PMFIDCommitment α (ComSpace C ops)
  | [], com => com
  | .rep :: ops, com => applyComOps ops (com.repeatCom 2)
  | .share :: ops, com => applyComOps ops (com.shareCom 2)

private theorem comOpStep_mem_unit (op : ComOp) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (comOpStep op (p, q)).1 ∧ (comOpStep op (p, q)).1 ≤ 1 ∧
      0 ≤ (comOpStep op (p, q)).2 ∧ (comOpStep op (p, q)).2 ≤ 1 := by
  cases op <;> simp only [comOpStep] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem applyComOps_security {α C : Type*} [Fintype C] (ops : List ComOp)
    (com : PMFIDCommitment α C) (P : PromiseProblem α) (p q : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (hbind : com.IsHonestSenderBinding P q) (hhid : com.IsStatisticallyHiding P p) :
    let _ := fintypeComSpace (C := C) ops
    (applyComOps ops com).IsHonestSenderBinding P (fun x => (comOpStepList ops (p x, q x)).2) ∧
      (applyComOps ops com).IsStatisticallyHiding P (fun x => (comOpStepList ops (p x,
        q x)).1) := by
  induction ops generalizing C p q with
  | nil =>
    exact ⟨hbind, hhid⟩
  | cons op ops ih =>
    cases op
    · have hbind' : (com.repeatCom 2).IsHonestSenderBinding P (fun x => (q x) ^ 2) :=
        com.repeatCom_binding P q 2 hbind
      have hhid' : (com.repeatCom 2).IsStatisticallyHiding P (fun x => 2 * p x - (p x) ^ 2) := by
        have h := com.repeatCom_hiding P p (fun x _ => hp1 x) 2 hhid
        have hfun : (fun x => 1 - (1 - p x) ^ 2) = fun x => 2 * p x - (p x) ^ 2 := by
          funext x; ring
        rwa [hfun] at h
      exact ih (com.repeatCom 2) (fun x => 2 * p x - (p x) ^ 2) (fun x => (q x) ^ 2)
        (fun x => by nlinarith [hp0 x, hp1 x]) (fun x => by nlinarith [hp0 x, hp1 x])
        (fun x => sq_nonneg (q x)) (fun x => by nlinarith [hq0 x, hq1 x]) hbind' hhid'
    · have hbind' : (com.shareCom 2).IsHonestSenderBinding P (fun x => 2 * q x - (q x) ^ 2) := by
        have h := com.shareCom_binding P q (fun x _ => hq1 x) two_ne_zero hbind
        have hfun : (fun x => 1 - (1 - q x) ^ 2) = fun x => 2 * q x - (q x) ^ 2 := by
          funext x; ring
        rwa [hfun] at h
      have hhid' : (com.shareCom 2).IsStatisticallyHiding P (fun x => (p x) ^ 2) :=
        com.shareCom_hiding P p two_ne_zero hhid
      exact ih (com.shareCom 2) (fun x => (p x) ^ 2) (fun x => 2 * q x - (q x) ^ 2)
        (fun x => sq_nonneg (p x)) (fun x => by nlinarith [hp0 x, hp1 x])
        (fun x => by nlinarith [hq0 x, hq1 x]) (fun x => by nlinarith [hq0 x, hq1 x]) hbind' hhid'

/-- Greedy choice of `ComOp`: apply `share` when `q ≤ p` and `rep` when `p < q`. -/
def greedyOp (pq : ℝ × ℝ) : ComOp :=
  if pq.2 ≤ pq.1 then .share else .rep

/-- Exact gap identity for a single greedy step: `g' = (1 + |p - q|) * g`. -/
private theorem greedyOp_gap_eq (pq : ℝ × ℝ) :
    1 - (comOpStep (greedyOp pq) pq).1 - (comOpStep (greedyOp pq) pq).2 =
      (1 + |pq.1 - pq.2|) * (1 - pq.1 - pq.2) := by
  dsimp only [greedyOp]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [comOpStep]
    ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    simp only [comOpStep]
    ring

/-- Two greedy steps starting from `(p, q)` with `p + q < 1` and `max p q > 1/5`
multiply the gap `1 - p - q` by at least `13 / 12`. -/
private theorem greedy_two_steps_gap_growth {p q : ℝ}
    (hsum : p + q < 1) (hmax : 1 / 5 < max p q) :
    let op₁ := greedyOp (p, q)
    let pq₁ := comOpStep op₁ (p, q)
    let op₂ := greedyOp pq₁
    let pq₂ := comOpStep op₂ pq₁
    (13 / 12 : ℝ) * (1 - p - q) ≤ 1 - pq₂.1 - pq₂.2 := by
  dsimp only
  set op₁ := greedyOp (p, q)
  set pq₁ := comOpStep op₁ (p, q)
  set op₂ := greedyOp pq₁
  set pq₂ := comOpStep op₂ pq₁
  have hg : 0 < 1 - p - q := by linarith
  have h1 := greedyOp_gap_eq (p, q)
  have h2 := greedyOp_gap_eq pq₁
  change 1 - pq₁.1 - pq₁.2 = (1 + |p - q|) * (1 - p - q) at h1
  change 1 - pq₂.1 - pq₂.2 = (1 + |pq₁.1 - pq₁.2|) * (1 - pq₁.1 - pq₁.2) at h2
  have hg1 : 0 < 1 - pq₁.1 - pq₁.2 := by rw [h1]; positivity
  by_cases hdiff : 1 / 12 ≤ |p - q|
  · have hstep1 : (13 / 12 : ℝ) * (1 - p - q) ≤ 1 - pq₁.1 - pq₁.2 := by
      rw [h1]; nlinarith
    have hstep2 : 1 - pq₁.1 - pq₁.2 ≤ 1 - pq₂.1 - pq₂.2 := by
      rw [h2]; nlinarith [abs_nonneg (pq₁.1 - pq₁.2)]
    linarith
  · push Not at hdiff
    have hstep1_ge : 1 - p - q ≤ 1 - pq₁.1 - pq₁.2 := by
      rw [h1]; nlinarith [abs_nonneg (p - q)]
    have hpos_of_le {x y : ℝ} (hxy : y ≤ x) (hxy_sum : x + y < 1) (hx_gt : 1 / 5 < x)
        (hd : x - y < 1 / 12) : 1 / 12 ≤ (2 * y - y ^ 2) - x ^ 2 := by
      have hx_hi : x ≤ 13 / 24 := by linarith
      have hconc : 8 / 25 ≤ 2 * x * (1 - x) := by
        have h1 : 0 ≤ (x - 1 / 5) * (4 / 5 - x) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hd0 : 0 ≤ x - y := sub_nonneg.mpr hxy
      have hd_bound : 2 * (x - y) * (1 - x) + (x - y) ^ 2 ≤
          2 * (1 / 12) * (4 / 5) + (1 / 12) ^ 2 := by
        have h1 : 2 * (x - y) * (1 - x) ≤ 2 * (1 / 12) * (4 / 5) := by nlinarith
        have h2 : (x - y) ^ 2 ≤ (1 / 12) ^ 2 := by nlinarith
        linarith
      have hid : (2 * y - y ^ 2) - x ^ 2 =
          2 * x * (1 - x) - (2 * (x - y) * (1 - x) + (x - y) ^ 2) := by ring
      linarith
    have hdiff2 : 1 / 12 ≤ |pq₁.1 - pq₁.2| := by
      dsimp only [pq₁, op₁, greedyOp]
      split_ifs with hqp
      · have hp_gt : 1 / 5 < p := by rwa [max_eq_left hqp] at hmax
        have hd1 : p - q < 1 / 12 := by rwa [abs_of_nonneg (sub_nonneg.mpr hqp)] at hdiff
        simp only [comOpStep]
        calc
          (1 / 12 : ℝ) ≤ (2 * q - q ^ 2) - p ^ 2 := hpos_of_le hqp hsum hp_gt hd1
          _ ≤ |(2 * q - q ^ 2) - p ^ 2| := le_abs_self _
          _ = |p ^ 2 - (2 * q - q ^ 2)| := abs_sub_comm _ _
      · have hlt : p < q := lt_of_not_ge hqp
        have hq_gt : 1 / 5 < q := by rwa [max_eq_right hlt.le] at hmax
        have hd1 : q - p < 1 / 12 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hdiff
          exact hdiff
        simp only [comOpStep]
        exact (hpos_of_le hlt.le (by linarith) hq_gt hd1).trans (le_abs_self _)
    rw [h2]
    nlinarith

/-- Greedy Phase-1 schedule of length `≤ 2 * m` stopping as soon as `max p q ≤ 1/5`. -/
def greedyPhase1 : ℕ → ℝ × ℝ → List ComOp
  | 0, _ => []
  | m + 1, pq =>
    if max pq.1 pq.2 ≤ 1 / 5 then []
    else
      let op₁ := greedyOp pq
      let pq₁ := comOpStep op₁ pq
      let op₂ := greedyOp pq₁
      let pq₂ := comOpStep op₂ pq₁
      op₁ :: op₂ :: greedyPhase1 m pq₂

theorem length_greedyPhase1_le (m : ℕ) (pq : ℝ × ℝ) :
    (greedyPhase1 m pq).length ≤ 2 * m := by
  induction m generalizing pq with
  | zero => simp [greedyPhase1]
  | succ m ih =>
    unfold greedyPhase1
    split_ifs
    · simp
    · simp only [List.length_cons]
      have h := ih (comOpStep (greedyOp (comOpStep (greedyOp pq) pq)) (comOpStep (greedyOp pq) pq))
      omega

/-- Phase-1 invariant: after `m` pairs of greedy steps, either `max p' q' ≤ 1/5` or the gap has
grown by `(13/12)^m`. -/
theorem greedyPhase1_spec (m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hsum : p + q < 1) :
    let pq' := comOpStepList (greedyPhase1 m (p, q)) (p, q)
    0 ≤ pq'.1 ∧ 0 ≤ pq'.2 ∧ pq'.1 + pq'.2 < 1 ∧
      (max pq'.1 pq'.2 ≤ 1 / 5 ∨ (13 / 12 : ℝ) ^ m * (1 - p - q) ≤ 1 - pq'.1 - pq'.2) := by
  induction m generalizing p q with
  | zero =>
    refine ⟨hp0, hq0, hsum, Or.inr (by simp [greedyPhase1, comOpStepList])⟩
  | succ m ih =>
    by_cases hle : max p q ≤ 1 / 5
    · have hnil : greedyPhase1 (m + 1) (p, q) = [] := by
        simp only [greedyPhase1, hle, ↓reduceIte]
      rw [hnil]
      exact ⟨hp0, hq0, hsum, Or.inl hle⟩
    · have hgt : 1 / 5 < max p q := lt_of_not_ge hle
      let op₁ := greedyOp (p, q)
      let pq₁ := comOpStep op₁ (p, q)
      let op₂ := greedyOp pq₁
      let pq₂ := comOpStep op₂ pq₁
      have hp1 : p ≤ 1 := by linarith
      have hq1 : q ≤ 1 := by linarith
      have hm1 := comOpStep_mem_unit op₁ hp0 hp1 hq0 hq1
      have hm2 := comOpStep_mem_unit op₂ hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2
      have hgrow : (13 / 12 : ℝ) * (1 - p - q) ≤ 1 - pq₂.1 - pq₂.2 :=
        greedy_two_steps_gap_growth hsum hgt
      have hsum2 : pq₂.1 + pq₂.2 < 1 := by linarith
      have hrec := ih hm2.1 hm2.2.2.1 hsum2
      have hlist : greedyPhase1 (m + 1) (p, q) = op₁ :: op₂ :: greedyPhase1 m pq₂ := by
        simp only [greedyPhase1, hle, ↓reduceIte, op₁, pq₁, op₂, pq₂]
      rw [hlist]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      rcases hrec.2.2.2 with hsmall | hgap
      · exact Or.inl hsmall
      · refine Or.inr ?_
        calc
          (13 / 12 : ℝ) ^ (m + 1) * (1 - p - q)
            = (13 / 12 : ℝ) ^ m * ((13 / 12 : ℝ) * (1 - p - q)) := by ring
          _ ≤ (13 / 12 : ℝ) ^ m * (1 - pq₂.1 - pq₂.2) := by gcongr
          _ ≤ _ := hgap

/-- Phase-2 schedule: `r` repetitions of the pair `[.share, .rep]` for doubly-exponential decay. -/
def phase2Ops : ℕ → List ComOp
  | 0 => []
  | r + 1 => .share :: .rep :: phase2Ops r

theorem length_phase2Ops (r : ℕ) : (phase2Ops r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [phase2Ops, ih]; omega

private theorem phase2_pair_bound {p q t : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpt : p ≤ t) (hqt : q ≤ t) (ht : t ≤ 1 / 5) :
    let pq' := comOpStepList [.share, .rep] (p, q)
    0 ≤ pq'.1 ∧ pq'.1 ≤ 4 * t ^ 2 ∧ 0 ≤ pq'.2 ∧ pq'.2 ≤ 4 * t ^ 2 := by
  simp only [comOpStepList, comOpStep]
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hq2 : 0 ≤ 2 * q - q ^ 2 := by nlinarith
  have hq2le : 2 * q - q ^ 2 ≤ 2 * t := by nlinarith
  refine ⟨by nlinarith, by nlinarith, sq_nonneg _, by nlinarith⟩

private theorem phase2Ops_succ_eq_append (r : ℕ) :
    phase2Ops (r + 1) = phase2Ops r ++ [.share, .rep] := by
  induction r with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [phase2Ops, ih]
    simp [phase2Ops]

theorem phase2Ops_bound (r : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp : p ≤ 1 / 5) (hq : q ≤ 1 / 5) :
    let pq' := comOpStepList (phase2Ops r) (p, q)
    0 ≤ pq'.1 ∧ pq'.1 ≤ (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) ∧
      0 ≤ pq'.2 ∧ pq'.2 ≤ (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) := by
  induction r generalizing p q with
  | zero =>
    simp only [phase2Ops, comOpStepList, pow_zero, pow_one]
    exact ⟨hp0, by linarith, hq0, by linarith⟩
  | succ r ih =>
    rw [phase2Ops_succ_eq_append, comOpStepList_append]
    have hr := ih hp0 hq0 hp hq
    set t : ℝ := (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r)
    have ht15 : t ≤ 1 / 5 := by
      have hpow : (4 / 5 : ℝ) ^ (2 ^ r) ≤ (4 / 5 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
      dsimp only [t]
      linarith
    have hfin := phase2_pair_bound hr.1 hr.2.2.1 hr.2.1 hr.2.2.2 ht15
    have h4t : 4 * t ^ 2 = (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ (r + 1)) := by
      dsimp only [t]
      rw [mul_pow, ← pow_mul, pow_succ]
      ring
    rwa [h4t] at hfin

/-- Scalar schedule existence lemma for hiding and honest-sender binding error bounds `(p, q)`:
for any `p, q ≥ 0` with `p + q ≤ 1 - g` (`0 < g`) and any target error `η > 0`, there exists a
concrete sequence `ops : List ComOp` of length
`ops.length ≤ 2 * (⌈13 log(1/g)⌉ + 1) + 2 * ⌈log₂(⌈5 log(1/(4η))⌉ + 1)⌉`
mapping `(p, q)` under `comOpStepList ops` into `[0, min η (1/5)]²` (which combines with
`applyComOps_security` to amplify a `PMFIDCommitment`). -/
theorem amplifyCommitment_exists {p q g η : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hg : 0 < g)
    (hpq : p + q ≤ 1 - g) (hη : 0 < η) :
    ∃ ops : List ComOp,
      ops.length ≤ 2 * (Nat.ceil (13 * Real.log (1 / g)) + 1) +
        2 * Nat.clog 2 (Nat.ceil (5 * Real.log (1 / (4 * η))) + 1) ∧
      (comOpStepList ops (p, q)).1 ≤ η ∧
      (comOpStepList ops (p, q)).2 ≤ η ∧
      (comOpStepList ops (p, q)).1 ≤ 1 / 5 ∧
      (comOpStepList ops (p, q)).2 ≤ 1 / 5 := by
  let m : ℕ := Nat.ceil (13 * Real.log (1 / g)) + 1
  let r : ℕ := Nat.clog 2 (Nat.ceil (5 * Real.log (1 / (4 * η))) + 1)
  have hsum : p + q < 1 := by linarith
  have hphase1 := greedyPhase1_spec m hp0 hq0 hsum
  have hsmall : max (comOpStepList (greedyPhase1 m (p, q)) (p, q)).1
      (comOpStepList (greedyPhase1 m (p, q)) (p, q)).2 ≤ 1 / 5 := by
    rcases hphase1.2.2.2 with h | hgap
    · exact h
    · exfalso
      have hlog13 : (1 / 13 : ℝ) ≤ Real.log (13 / 12) := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 12)
        norm_num at h
        exact h
      have hm_gt : 13 * Real.log (1 / g) < (m : ℝ) := by
        dsimp only [m]
        push_cast
        linarith [Nat.le_ceil (13 * Real.log (1 / g))]
      have hlog_pow : Real.log (1 / g) < (m : ℝ) * Real.log (13 / 12) := by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
        nlinarith
      have hpow_gt : 1 / g < (13 / 12 : ℝ) ^ m := by
        rw [← Real.exp_log (div_pos one_pos hg),
          ← Real.exp_log (by positivity : (0 : ℝ) < (13 / 12) ^ m), Real.log_pow]
        exact Real.exp_lt_exp.mpr hlog_pow
      have hmul : 1 < (13 / 12 : ℝ) ^ m * g := by
        have := (div_lt_iff₀ hg).mp hpow_gt
        linarith
      have h1lt : 1 < (13 / 12 : ℝ) ^ m * (1 - p - q) := by
        calc
          (1 : ℝ) < (13 / 12 : ℝ) ^ m * g := hmul
          _ ≤ (13 / 12 : ℝ) ^ m * (1 - p - q) := by gcongr; linarith
      linarith [hphase1.1, hphase1.2.1]
  let ops₁ := greedyPhase1 m (p, q)
  let pq₁ := comOpStepList ops₁ (p, q)
  have hp₁ : pq₁.1 ≤ 1 / 5 := (le_max_left _ _).trans hsmall
  have hq₁ : pq₁.2 ≤ 1 / 5 := (le_max_right _ _).trans hsmall
  let ops := ops₁ ++ phase2Ops r
  have hphase2 := phase2Ops_bound r hphase1.1 hphase1.2.1 hp₁ hq₁
  have hdecay : (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) ≤ η := by
    have hr_ge : Nat.ceil (5 * Real.log (1 / (4 * η))) + 1 ≤ 2 ^ r :=
      Nat.le_pow_clog one_lt_two _
    have hr_real : 5 * Real.log (1 / (4 * η)) ≤ (2 ^ r : ℕ) := by
      have h1 : 5 * Real.log (1 / (4 * η)) ≤ (Nat.ceil (5 * Real.log (1 / (4 * η))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (5 * Real.log (1 / (4 * η))) : ℝ) ≤ (2 ^ r : ℕ) := by
        exact_mod_cast (by omega)
      linarith
    have hexp_le : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have hpow_le : (4 / 5 : ℝ) ^ (2 ^ r) ≤ Real.exp (-((2 ^ r : ℕ) : ℝ) / 5) := by
      calc
        (4 / 5 : ℝ) ^ (2 ^ r) ≤ (Real.exp (-(1 / 5 : ℝ))) ^ (2 ^ r) :=
          pow_le_pow_left₀ (by norm_num) hexp_le _
        _ = Real.exp (-((2 ^ r : ℕ) : ℝ) / 5) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
    have hexp2 : Real.exp (-((2 ^ r : ℕ) : ℝ) / 5) ≤ 4 * η := by
      have hlog : -((2 ^ r : ℕ) : ℝ) / 5 ≤ Real.log (4 * η) := by
        rw [one_div, Real.log_inv] at hr_real
        linarith
      calc
        Real.exp (-((2 ^ r : ℕ) : ℝ) / 5) ≤ Real.exp (Real.log (4 * η)) :=
          Real.exp_le_exp.mpr hlog
        _ = 4 * η := Real.exp_log (by positivity)
    linarith
  have hdecay15 : (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) ≤ 1 / 5 := by
    have hpow : (4 / 5 : ℝ) ^ (2 ^ r) ≤ (4 / 5 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
    linarith
  refine ⟨ops, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, length_phase2Ops]
    exact Nat.add_le_add_right (length_greedyPhase1_le m (p, q)) _
  · rw [comOpStepList_append]
    exact hphase2.2.1.trans hdecay
  · rw [comOpStepList_append]
    exact hphase2.2.2.2.trans hdecay
  · rw [comOpStepList_append]
    exact hphase2.2.1.trans hdecay15
  · rw [comOpStepList_append]
    exact hphase2.2.2.2.trans hdecay15

end GreedyAmplification

end Cslib.Probability

end
