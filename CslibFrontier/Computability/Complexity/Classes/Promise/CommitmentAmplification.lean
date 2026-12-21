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

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Parity.Complete
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.GCongr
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

/-- Honest-sender `q`-binding implies statistical distance at least `1 - q`:
`1 - Pr[p₀ ∈ supp(p₁)] ≤ dist p₀ p₁`. -/
theorem one_sub_bindingProb_le_dist [Fintype C] (p₀ p₁ : _root_.PMF C) :
    1 - bindingProb p₀ p₁ ≤ dist p₀ p₁ := by
  have h1 : (p₁.toOuterMeasure p₁.support).toReal = 1 := by
    rw [(p₁.toOuterMeasure_apply_eq_one_iff _).2 subset_rfl, ENNReal.toReal_one]
  have h := (le_abs_self _).trans (PMF.abs_toOuterMeasure_toReal_sub_le_dist p₁ p₀ p₁.support)
  rw [h1, dist_comm] at h
  exact h

/-- Repetition (`PMF.iid`) degrades statistical distance at most to `1 - (1 - dist p₀ p₁)^k`. -/
theorem dist_iid_le_one_sub [Fintype C] (p₀ p₁ : _root_.PMF C) (k : ℕ) :
    dist (PMF.iid p₀ k) (PMF.iid p₁ k) ≤ 1 - (1 - dist p₀ p₁) ^ k := by
  have hprod_le : (∑ c : C, min (p₀ c).toReal (p₁ c).toReal) ^ k ≤
      ∑ v : Fin k → C, min ((PMF.iid p₀ k) v).toReal ((PMF.iid p₁ k) v).toReal := by
    rw [show (∑ c : C, min (p₀ c).toReal (p₁ c).toReal) ^ k =
        ∑ v : Fin k → C, ∏ i : Fin k, min (p₀ (v i)).toReal (p₁ (v i)).toReal by
      rw [← Fintype.prod_sum (fun (_ : Fin k) c => min (p₀ c).toReal (p₁ c).toReal),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [PMF.iid_apply, PMF.iid_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
    exact le_min
      (Finset.prod_le_prod₀ (fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        fun _ _ => min_le_left _ _)
      (Finset.prod_le_prod₀ (fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        fun _ _ => min_le_right _ _)
  rw [PMF.sum_min_toReal, PMF.sum_min_toReal] at hprod_le
  linarith

/-- Repetition (`PMF.iid`) amplifies honest-sender binding exponentially:
`Pr[p₀^⊗k ∈ supp(p₁^⊗k)] = (Pr[p₀ ∈ supp(p₁)])^k`. -/
theorem bindingProb_iid [Finite C] (p₀ p₁ : _root_.PMF C) (k : ℕ) :
    bindingProb (PMF.iid p₀ k) (PMF.iid p₁ k) = bindingProb p₀ p₁ ^ k := by
  rw [bindingProb, bindingProb, PMF.iid_eq_pi,
    show (PMF.iid p₁ k).support = {u | ∀ i, u i ∈ p₁.support} from
      Set.ext fun u => PMF.mem_support_iid_iff p₁ u,
    PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Sharing (`PMF.xorMix`) degrades honest-sender binding at most to `1 - (1 - q)^k`:
if `Pr[p₀ ∈ supp(p₁)] ≤ q`, `Pr[p₁ ∈ supp(p₀)] ≤ q`, and `q ≤ 1`, then for both `c : Bool`,
`Pr[xorMix p₀ p₁ k c ∈ supp(xorMix p₀ p₁ k (!c))] ≤ 1 - (1 - q)^k`. -/
theorem bindingProb_xorMix_le [Fintype C] (p₀ p₁ : _root_.PMF C) {k : ℕ} (hk : k ≠ 0)
    {q : ℝ} (hq0 : bindingProb p₀ p₁ ≤ q) (hq1 : bindingProb p₁ p₀ ≤ q) (hq_le : q ≤ 1)
    (c : Bool) :
    bindingProb (PMF.xorMix p₀ p₁ k c) (PMF.xorMix p₀ p₁ k (!c)) ≤ 1 - (1 - q) ^ k := by
  classical
  have hne : ({b : BitString k | parity k b = c} : Finset (BitString k)).Nonempty :=
    BitString.parity_fiber_nonempty (Nat.pos_of_ne_zero hk) c
  let μ := PMF.xorMix p₀ p₁ k c
  let ν := PMF.xorMix p₀ p₁ k (!c)
  have hsub (b : BitString k) (hb : parity k b = c) :
      {v : Fin k → C | ∀ i, v i ∈ (bif !(b i) then p₁ else p₀).supportᶜ} ⊆ ν.supportᶜ := by
    intro v hv hmem
    obtain ⟨b', hb', hv'⟩ := (PMF.mem_support_xorMix_iff p₀ p₁ hk (!c) v).mp hmem
    have hne_b : b ≠ b' := fun h => by subst h; cases c <;> simp_all
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne_b
    have hbi : b' i = !(b i) := by cases hb1 : b i <;> cases hb2 : b' i <;> simp_all
    exact hv i (hbi ▸ hv' i)
  suffices hcompl : (1 - q) ^ k ≤ (μ.toOuterMeasure ν.supportᶜ).toReal by
    linarith [PMF.toOuterMeasure_toReal_add_compl μ ν.support, bindingProb_eq_toOuterMeasure μ ν]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hbind := PMF.toOuterMeasure_bind_ge_mul (PMF.uniformOfFinset _ hne)
    (fun b => PMF.pi fun i => bif b i then p₁ else p₀) Set.univ ν.supportᶜ (s₁ := 1)
    (pow_nonneg h1q k)
    (by rw [(_root_.PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _),
      ENNReal.toReal_one])
    fun b hb _ => by
      simp only [PMF.mem_support_uniformOfFinset_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hb
      refine (le_trans ?_ (PMF.toOuterMeasure_toReal_mono _ (hsub b hb)))
      rw [PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod,
        show (1 - q) ^ k = ∏ _i : Fin k, (1 - q) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ => h1q) fun i _ => ?_
      rw [PMF.toOuterMeasure_toReal_compl]
      cases b i
      · simpa only [Bool.not_false, Bool.cond_false, Bool.cond_true, bindingProb] using
          sub_le_sub_left hq0 1
      · simpa only [Bool.not_true, Bool.cond_false, Bool.cond_true, bindingProb] using
          sub_le_sub_left hq1 1
  simpa only [one_mul, μ, PMF.xorMix, dite_eq_left hne] using hbind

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
    (com.repeatCom k).IsHonestSenderBinding P (fun x => (q x) ^ k) :=
  fun x hx b => (bindingProb_iid (com.commit x b) (com.commit x (!b)) k).trans_le
    (pow_le_pow_left₀ (bindingProb_nonneg _ _) (hbind x hx b) k)

theorem PMFIDCommitment.repeatCom_hiding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) (hp1 : ∀ x ∈ P.no, p x ≤ 1) (k : ℕ)
    (hhid : com.IsStatisticallyHiding P p) :
    (com.repeatCom k).IsStatisticallyHiding P (fun x => 1 - (1 - p x) ^ k) :=
  fun x hx => (dist_iid_le_one_sub (com.commit x false) (com.commit x true) k).trans <|
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (hp1 x hx))
      (sub_le_sub_left (hhid x hx) 1) k) 1

theorem PMFIDCommitment.shareCom_hiding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (p : α → ℝ) {k : ℕ} (hk : k ≠ 0)
    (hhid : com.IsStatisticallyHiding P p) :
    (com.shareCom k).IsStatisticallyHiding P (fun x => (p x) ^ k) :=
  fun x hx => (PMF.dist_xorMix _ _ hk).trans_le (pow_le_pow_left₀ dist_nonneg (hhid x hx) k)

theorem PMFIDCommitment.shareCom_binding [Fintype C] (com : PMFIDCommitment α C)
    (P : PromiseProblem α) (q : α → ℝ) (hq1 : ∀ x ∈ P.yes, q x ≤ 1) {k : ℕ} (hk : k ≠ 0)
    (hbind : com.IsHonestSenderBinding P q) :
    (com.shareCom k).IsHonestSenderBinding P (fun x => 1 - (1 - q x) ^ k) :=
  fun x hx b => bindingProb_xorMix_le (com.commit x false) (com.commit x true) hk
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
  | nil => exact ⟨hbind, hhid⟩
  | cons op ops ih =>
    have hm (x : α) := comOpStep_mem_unit op (hp0 x) (hp1 x) (hq0 x) (hq1 x)
    have hquad (f : α → ℝ) : (fun x => 1 - (1 - f x) ^ 2) = fun x => 2 * f x - f x ^ 2 :=
      funext fun x => by ring
    cases op
    · exact ih (com.repeatCom 2) _ _ (fun x => (hm x).1) (fun x => (hm x).2.1)
        (fun x => (hm x).2.2.1) (fun x => (hm x).2.2.2) (com.repeatCom_binding P q 2 hbind)
        (hquad p ▸ com.repeatCom_hiding P p (fun x _ => hp1 x) 2 hhid)
    · exact ih (com.shareCom 2) _ _ (fun x => (hm x).1) (fun x => (hm x).2.1)
        (fun x => (hm x).2.2.1) (fun x => (hm x).2.2.2)
        (hquad q ▸ com.shareCom_binding P q (fun x _ => hq1 x) two_ne_zero hbind)
        (com.shareCom_hiding P p two_ne_zero hhid)

/-- Greedy choice of `ComOp`: apply `share` when `q ≤ p` and `rep` when `p < q`. -/
def greedyOp (pq : ℝ × ℝ) : ComOp :=
  if pq.2 ≤ pq.1 then .share else .rep

/-- Exact gap identity for a single greedy step: `g' = (1 + |p - q|) * g`. -/
private theorem greedyOp_gap_eq (pq : ℝ × ℝ) :
    1 - (comOpStep (greedyOp pq) pq).1 - (comOpStep (greedyOp pq) pq).2 =
      (1 + |pq.1 - pq.2|) * (1 - pq.1 - pq.2) := by
  dsimp only [greedyOp]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; simp only [comOpStep]; ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; simp only [comOpStep]; ring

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
  have h1 : 1 - pq₁.1 - pq₁.2 = (1 + |p - q|) * (1 - p - q) := greedyOp_gap_eq (p, q)
  have h2 : 1 - pq₂.1 - pq₂.2 = (1 + |pq₁.1 - pq₁.2|) * (1 - pq₁.1 - pq₁.2) := greedyOp_gap_eq pq₁
  have hg : 0 < 1 - p - q := by linarith
  have hg1 : 0 < 1 - pq₁.1 - pq₁.2 := by rw [h1]; positivity
  by_cases hdiff : 1 / 12 ≤ |p - q|
  · nlinarith [abs_nonneg (pq₁.1 - pq₁.2)]
  · push Not at hdiff
    have hpos {x y : ℝ} (hxy : y ≤ x) (hxy_sum : x + y < 1) (hx_gt : 1 / 5 < x)
        (hd : x - y < 1 / 12) : 1 / 12 ≤ (2 * y - y ^ 2) - x ^ 2 := by
      have h1 : 0 ≤ (x - 1 / 5) * (4 / 5 - x) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (1 / 12 - (x - y)) * (4 / 5) := by linarith
      have h3 : 0 ≤ (x - y) * (x - 1 / 5) := mul_nonneg (by linarith) (by linarith)
      have h4 : (x - y) ^ 2 ≤ (1 / 12) ^ 2 := by nlinarith
      nlinarith
    have hdiff2 : 1 / 12 ≤ |pq₁.1 - pq₁.2| := by
      dsimp only [pq₁, op₁, greedyOp]
      split_ifs with hqp
      · simp only [comOpStep]
        rw [abs_sub_comm]
        exact (hpos hqp hsum (by rwa [max_eq_left hqp] at hmax)
          (by rwa [abs_of_nonneg (sub_nonneg.mpr hqp)] at hdiff)).trans (le_abs_self _)
      · have hlt : p < q := lt_of_not_ge hqp
        simp only [comOpStep]
        exact (hpos hlt.le (by linarith) (by rwa [max_eq_right hlt.le] at hmax)
          (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hdiff)).trans
            (le_abs_self _)
    nlinarith [abs_nonneg (p - q)]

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
      exact Nat.succ_le_succ (Nat.succ_le_succ (ih _))

/-- Phase-1 invariant: after `m` pairs of greedy steps, either `max p' q' ≤ 1/5` or the gap has
grown by `(13/12)^m`. -/
theorem greedyPhase1_spec (m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hsum : p + q < 1) :
    let pq' := comOpStepList (greedyPhase1 m (p, q)) (p, q)
    0 ≤ pq'.1 ∧ 0 ≤ pq'.2 ∧ pq'.1 + pq'.2 < 1 ∧
      (max pq'.1 pq'.2 ≤ 1 / 5 ∨ (13 / 12 : ℝ) ^ m * (1 - p - q) ≤ 1 - pq'.1 - pq'.2) := by
  induction m generalizing p q with
  | zero => exact ⟨hp0, hq0, hsum, Or.inr (by simp [greedyPhase1, comOpStepList])⟩
  | succ m ih =>
    by_cases hle : max p q ≤ 1 / 5
    · rw [greedyPhase1, ite_eq_left hle]
      exact ⟨hp0, hq0, hsum, Or.inl hle⟩
    · let op₁ := greedyOp (p, q)
      let pq₁ := comOpStep op₁ (p, q)
      let op₂ := greedyOp pq₁
      let pq₂ := comOpStep op₂ pq₁
      have hm1 := comOpStep_mem_unit op₁ hp0 (by linarith) hq0 (by linarith)
      have hm2 := comOpStep_mem_unit op₂ hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2
      have hgrow := greedy_two_steps_gap_growth hsum (lt_of_not_ge hle)
      have hrec := ih hm2.1 hm2.2.2.1 (by linarith)
      simp only [greedyPhase1, hle, ↓reduceIte, comOpStepList]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.imp_right fun hgap => ?_⟩
      calc (13 / 12 : ℝ) ^ (m + 1) * (1 - p - q)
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
  | succ r ih => simp only [phase2Ops, List.length_cons, ih]; omega

private theorem phase2_pair_bound {p q t : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpt : p ≤ t) (hqt : q ≤ t) (ht : t ≤ 1 / 5) :
    let pq' := comOpStepList [.share, .rep] (p, q)
    0 ≤ pq'.1 ∧ pq'.1 ≤ 4 * t ^ 2 ∧ 0 ≤ pq'.2 ∧ pq'.2 ≤ 4 * t ^ 2 := by
  simp only [comOpStepList, comOpStep]
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hq2 : 0 ≤ 2 * q - q ^ 2 ∧ 2 * q - q ^ 2 ≤ 2 * t := ⟨by nlinarith, by nlinarith⟩
  exact ⟨by nlinarith, by nlinarith, sq_nonneg _, by nlinarith⟩

private theorem phase2Ops_succ_eq_append (r : ℕ) :
    phase2Ops (r + 1) = phase2Ops r ++ [.share, .rep] := by
  induction r with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [phase2Ops, ih]
    rfl

private theorem phase2_bound_le (r : ℕ) : (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) ≤ 1 / 5 := by
  have hpow : (4 / 5 : ℝ) ^ (2 ^ r) ≤ (4 / 5 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
  linarith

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
    have h4t : 4 * ((1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r)) ^ 2 =
        (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ (r + 1)) := by
      rw [mul_pow, ← pow_mul, pow_succ]; ring
    simpa only [h4t] using phase2_pair_bound hr.1 hr.2.2.1 hr.2.1 hr.2.2.2 (phase2_bound_le r)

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
  have hphase1 := greedyPhase1_spec m hp0 hq0 (by linarith)
  have hsmall : max (comOpStepList (greedyPhase1 m (p, q)) (p, q)).1
      (comOpStepList (greedyPhase1 m (p, q)) (p, q)).2 ≤ 1 / 5 := by
    rcases hphase1.2.2.2 with h | hgap
    · exact h
    · exfalso
      have hlog13 : (1 / 13 : ℝ) ≤ Real.log (13 / 12) := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 12)]
      have hm_gt : 13 * Real.log (1 / g) < (m : ℝ) := by
        dsimp only [m]
        cast_linarith [Nat.le_ceil (13 * Real.log (1 / g))]
      have hlog_pow : Real.log (1 / g) < (m : ℝ) * Real.log (13 / 12) := by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
        nlinarith
      have h1lt : 1 < (13 / 12 : ℝ) ^ m * (1 - p - q) := by
        real_log [hlog_pow, show g ≤ 1 - p - q by linarith]
      linarith [hphase1.1, hphase1.2.1]
  have hphase2 := phase2Ops_bound r hphase1.1 hphase1.2.1 ((le_max_left _ _).trans hsmall)
    ((le_max_right _ _).trans hsmall)
  have hdecay : (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 ^ r) ≤ η := by
    have hr_real : 5 * Real.log (1 / (4 * η)) ≤ (2 ^ r : ℕ) := by
      have hceil := Nat.le_ceil (5 * Real.log (1 / (4 * η)))
      have hpow : Nat.ceil (5 * Real.log (1 / (4 * η))) + 1 ≤ 2 ^ r := Nat.le_pow_clog one_lt_two _
      cast_linarith
    have hpow_le : (4 / 5 : ℝ) ^ (2 ^ r) ≤ 4 * η := by
      rw [show (4 / 5 : ℝ) = 1 - 1 / 5 by norm_num]
      exact (Real.one_sub_pow_le_exp (by norm_num) (c := Real.log (1 / (4 * η)))
        (by linarith)).trans (by
          simpa only [div_one] using Real.exp_neg_le_div_of_log one_pos (by positivity) le_rfl)
    linarith
  refine ⟨greedyPhase1 m (p, q) ++ phase2Ops r,
    by simpa only [List.length_append, length_phase2Ops] using
      Nat.add_le_add_right (length_greedyPhase1_le m (p, q)) _, ?_⟩
  simp only [comOpStepList_append]
  exact ⟨hphase2.2.1.trans hdecay, hphase2.2.2.2.trans hdecay,
    hphase2.2.1.trans (phase2_bound_le r), hphase2.2.2.2.trans (phase2_bound_le r)⟩

end GreedyAmplification

end Cslib.Probability

end
