/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Shearer
import CslibFrontier.Probability.UniformOrder
import CslibFrontier.Tactic.SuppCases

/-!
# Non-Adaptive Space–Time Lower Bound for Preprocessing PIR

This module proves an **original standalone information-theoretic lower bound** on
`Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme` (the client-preprocessing single-server PIR model
following [ZhouParkZhengShi2024]), restricted to **non-adaptive** server probing
(`NonAdaptiveProbing`) and **exact index-hiding single-query privacy** (`IsSingleQueryPrivate`). It
is motivated by the offline/online PIR space–time tradeoff problem of [CorriganGibbsKogan2020]
(which treats general adaptive probing) and earlier server-side preprocessing bounds of
[BeimelIshaiMalkin2000], and is **not** a formalization of a cited theorem from either paper.

For databases `x : ι → Bool` with `n = |ι|`, hint space `H` (`S = log₂ |H|` bits), and server
probing at most `T` database positions non-adaptively per online query, exact index-hiding
single-query privacy forces `∑ i, (1 - h₂(δᵢ)) ≤ S * (T + 1) + T`, where `δᵢ` is the single-query
error probability at index `i` and `h₂(e) = Real.binEntropy e / Real.log 2` is the binary entropy
in bits. When every single-query error probability is zero, `n ≤ ⌈log₂ |H|⌉ * (T + 1) + T`.

The proof is elementary and has no slack. Let `X` be a uniform database and `H` the hint. For a
uniformly random ordering `σ` of `ι`, the chain rule (`entropy_map_restrict_eq_sum` from
`CslibFrontier.Probability.Shearer`) gives `∑ i, (1 - H(Xᵢ | H, X_{<σ i})) = n - H(X | H) ≤ S` for
every `σ`. If the query for index `i` probes a set `P ∌ i`, then with probability
`1 / (|P| + 1) ≥ 1 / (T + 1)` over `σ` every probed position precedes `i`; on that event,
conditioning reduces entropy (`conditionalEntropy_map_restrict_le`) and Fano's inequality bounds
`H(Xᵢ | H, X_{<σ i})` by `h₂` of the decoding error. Averaging, applying Jensen's inequality to
`h₂`, and using index-hiding single-query privacy to equate each index's marginal probe law with a
fixed reference index `i₀` (giving `∑ i, Pr[i ∈ probes] = E[|probes|] ≤ T`) yields the bound.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Preprocessing.NonAdaptiveProbing`: a bound `T` on the database
  positions probed by the server per query.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb`: the error probability of a
  single online query on a uniformly random database.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.IsSingleQueryPrivate`: for every database `x`, the
  first online query message has the same distribution for all queried indices `i, j`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb_eq_zero_of_isCorrect`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.isSingleQueryPrivate_of_isPerfectlyPrivate`:
  multi-query correctness and adaptive perfect privacy specialize to the single-query notions.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_avg`:
  `∑ i, (1 - h₂(δᵢ)) ≤ log₂ |H| * (T + 1) + T`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound`:
  `n * (1 - h₂(δ)) ≤ log₂ |H| * (T + 1) + T` for errors at most `δ ≤ 1 / 2`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_perfect`:
  `n ≤ Nat.clog 2 |H| * (T + 1) + T` under zero single-query error at every index.

## References

* [H. Corrigan-Gibbs and D. Kogan, *Private Information Retrieval with Sublinear Online
  Time*][CorriganGibbsKogan2020] (motivation: general adaptive-probing offline/online PIR).
* [A. Beimel, Y. Ishai, and T. Malkin, *Reducing the Servers Computation in Private Information
  Retrieval: PIR with Preprocessing*][BeimelIshaiMalkin2000] (historical context: server-side
  preprocessing bounds).
* [M. Zhou, A. Park, W. Zheng, and E. Shi, *Piano: Extremely Simple, Single-Server PIR with
  Sublinear Server Computation*][ZhouParkZhengShi2024].
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing

open _root_.Finset Cslib Cslib.Probability.PMF

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates strictly before `i` in the ordering `σ`. -/
private def before (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  univ.filter fun j => σ j < σ i

/-- The conditional entropy of the bit `x i` given the restriction of `x` to `s`, under `μ`. -/
private noncomputable def condBit (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) : ℝ :=
  conditionalEntropy (μ.map fun x => (s.restrict x, x i))

/-- Among the orderings of `ι`, a `1 / (|P| + 1)` fraction place every element of `P` before
`i ∉ P`, directly specializing `Cslib.Probability.card_filter_greatest_mul_card`. -/
private theorem card_le_mul_card_good (P : Finset ι) (i : ι) (hi : i ∉ P) :
    Fintype.card (ι ≃ Fin (Fintype.card ι)) ≤
      (P.card + 1) * (univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => P ⊆ before σ i).card := by
  have h := Cslib.Probability.card_filter_greatest_mul_card (β := Fin (Fintype.card ι))
    (S := insert i P) (mem_insert_self i P)
  rw [card_insert_of_notMem hi, mul_comm] at h
  refine h.ge.trans (Nat.mul_le_mul_left _ (card_le_card fun σ hσ => ?_))
  simp only [mem_filter, mem_univ, true_and, mem_insert, subset_iff, before] at hσ ⊢
  exact fun w hw => hσ w (Or.inr hw) fun hwi => hi (hwi ▸ hw)

/-- Binary entropy in bits. -/
private noncomputable def h2 (e : ℝ) : ℝ := Real.binEntropy e / Real.log 2

/-- The probability under `μ` that the decoder `φ.1` misreads the bit `x i`. -/
private noncomputable def errProb (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : ℝ :=
  (μ.toOuterMeasure {x | φ.1 x ≠ x i}).toReal

omit [DecidableEq ι] in
/-- Conditioning on more coordinates and Fano's inequality: if every coordinate probed by the
decoder `φ.1` lies in `B`, then `H(Xᵢ | X_B) ≤ h₂(Pr[φ.1 X ≠ Xᵢ])`. -/
private theorem condBit_le_h2 (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) {B : Finset ι} (hPB : φ.2 ⊆ B)
    (hdep : ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    condBit μ B i ≤ h2 (errProb μ φ i) := by
  classical
  let dec : (↥φ.2 → Bool) → Bool :=
    fun y => φ.1 fun j => if hj : j ∈ φ.2 then y ⟨j, hj⟩ else false
  have h2' := conditionalEntropy_map_le_binEntropy_add_mul_logb μ (fun x => x i) φ.2.restrict dec
  simp only [show ∀ ω, dec (φ.2.restrict ω) = φ.1 ω from fun ω => hdep _ ω fun j hj => by simp [hj],
    show Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 by norm_num, mul_zero, add_zero] at h2'
  exact (conditionalEntropy_map_restrict_le μ hPB i).trans h2'

/-- Per-hint inequality: summing `1 - H(Xᵢ | X_{before σ i})` over all orderings `σ` of `ι` gives
at least `|S_ι| / (T + 1)` times the expected decoding advantage `1 - h₂(err) - 1_{i ∈ probes}` of
a `T`-probe decoder distribution `ν`. -/
private theorem perHint_bound (μ : PMF (ι → Bool)) (ν : PMF (((ι → Bool) → Bool) × Finset ι))
    (T : ℕ) (i : ι)
    (hν : ∀ φ ∈ ν.support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ) *
        ∑ φ, (ν φ).toReal * ((1 - h2 (errProb μ φ i)) - if i ∈ φ.2 then 1 else 0) ≤
      ((T : ℝ) + 1) * ∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i) := by
  have hnonneg (σ : ι ≃ Fin (Fintype.card ι)) : 0 ≤ 1 - condBit μ (before σ i) i :=
    sub_nonneg.mpr (conditionalEntropy_bool_le_one _)
  rw [mul_sum]
  simp_rw [mul_left_comm (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ)]
  refine (sum_toReal_mul_mono_support ν fun φ hφ => ?_).trans_eq
    (by rw [← sum_mul, sum_toReal ν, one_mul])
  obtain ⟨hcard, hdep⟩ := hν φ hφ
  by_cases hiφ : i ∈ φ.2
  · have hh0 : 0 ≤ h2 (errProb μ φ i) := div_nonneg (Real.binEntropy_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one μ _)))
      (Real.log_nonneg one_le_two)
    rw [ite_eq_left hiφ]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
      (mul_nonneg (by positivity) (sum_nonneg fun σ _ => hnonneg σ))
  · rw [ite_eq_right hiφ, sub_zero]
    set G := univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => φ.2 ⊆ before σ i
    have hgood : (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ) ≤ ((T : ℝ) + 1) * G.card := by
      exact_mod_cast (card_le_mul_card_good φ.2 i hiφ).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1))
    refine ((mul_le_mul_of_nonneg_right hgood
        (sub_nonneg.mpr ((div_le_one (Real.log_pos one_lt_two)).2
          Real.binEntropy_le_log_two))).trans_eq
        (by rw [mul_assoc, ← nsmul_eq_mul, ← sum_const (s := G), ← h2])).trans
      (mul_le_mul_of_nonneg_left ((sum_le_sum (s := G) fun σ hσ =>
          sub_le_sub_left (condBit_le_h2 μ φ i (mem_filter.mp hσ).2 hdep) 1).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => hnonneg σ)) (by positivity))

end Core

/-- A **non-adaptive `T`-probe** structure on a client-preprocessing PIR scheme: each online query
`q` determines a set `probes q` of at most `T` database positions, and the server's answer to `q`
depends only on the database bits at those positions. -/
structure NonAdaptiveProbing {ι H R Q A : Type} (scheme : Scheme ι H R Q A) (T : ℕ) where
  /-- The database positions read by the server on query `q`. -/
  probes : Q → Finset ι
  /-- Every query probes at most `T` positions. -/
  card_probes_le : ∀ q, (probes q).card ≤ T
  /-- The answer to `q` depends only on the database bits at `probes q`. -/
  answer_depends_on_probes : ∀ (x x' : ι → Bool) (q : Q), (∀ i ∈ probes q, x i = x' i) →
    scheme.answer x q = scheme.answer x' q

variable {ι H R Q A : Type}

/-- The **single-query error probability** at index `i`: for a uniformly random database
`X ← U(ι → Bool)`, hint `h ← preprocess X` and query `(r, q) ← query h i`, the probability that
`reconstruct r (answer X q) ≠ X i`. -/
@[expose] noncomputable def singleQueryErrorProb [Fintype ι] [DecidableEq ι]
    (scheme : Scheme ι H R Q A) (i : ι) : ℝ :=
  (((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).bind fun h =>
      (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
        decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) true).toReal

/-- **Index-hiding single-query privacy**: for every database `x`, the distribution of the first
online query message (after `preprocess x`) does not depend on the queried index `i`. -/
@[expose] def IsSingleQueryPrivate (scheme : Scheme ι H R Q A) : Prop :=
  ∀ (x : ι → Bool) (i j : ι),
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h i
      pure q) =
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h j
      pure q)

/-- A perfectly correct scheme has zero single-query error at every index. -/
theorem singleQueryErrorProb_eq_zero_of_isCorrect [Fintype ι] [DecidableEq ι]
    {scheme : Scheme ι H R Q A} (hc : scheme.IsCorrect) (i : ι) :
    singleQueryErrorProb scheme i = 0 := by
  rw [singleQueryErrorProb, ENNReal.toReal_eq_zero_iff]
  refine Or.inl <| (PMF.apply_eq_zero_iff _ _).mpr fun hmem => ?_
  supp_cases hmem with ⟨x, h, hh, ⟨r, q⟩, hrq, herr⟩
  obtain ⟨h', hh'⟩ := (ProbComp.eval
    (scheme.refresh h i r (scheme.reconstruct r (scheme.answer x q)))).support_nonempty
  exact of_decide_eq_true herr (List.cons.inj ((Scheme.isCorrect_iff scheme).mp hc x [i]
    [scheme.reconstruct r (scheme.answer x q)] <| by
      simp only [Scheme.runQueries, Scheme.runQueriesFrom, Scheme.step, pmf_norm,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
      exact ⟨h, hh, (r, q), hrq, h', hh', rfl⟩)).1

/-- Adaptive perfect privacy (`Scheme.IsPerfectlyPrivate`, hence also
`Scheme.IsPerfectlyPrivateWith` via `IsPerfectlyPrivateWith.isPerfectlyPrivate`) implies
index-hiding single-query privacy. -/
theorem isSingleQueryPrivate_of_isPerfectlyPrivate {scheme : Scheme ι H R Q A}
    (hpriv : scheme.IsPerfectlyPrivate) : IsSingleQueryPrivate scheme := by
  obtain ⟨sim, hsim⟩ := hpriv
  have heq (x : ι → Bool) (i : ι) : ProbComp.eval (scheme.preprocess x >>= fun h =>
      scheme.query h i >>= fun rq => pure rq.2) = ProbComp.eval sim :=
    map_injective (Option.some_injective Q) <| by
      convert hsim (Option Q) ⟨fun st => pure (st, i),
        fun _ q => pure (some q, scheme.answer x q)⟩ x 1 none using 1
      · simp [Scheme.realAdaptiveView, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep,
          pmf_norm, PMF.map]
      · simp [idealAdaptiveView, idealAdaptiveStep]
  exact fun x i j => (heq x i).trans (heq x j).symm

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- The joint law of the hint and a uniformly random database. -/
private noncomputable def hintJoint (scheme : Scheme ι H R Q A) : PMF (H × (ι → Bool)) :=
  ((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).map (x, ·)).map Prod.swap

/-- The finite law of the decoder and probe set used by the online query at index `i`. -/
private noncomputable def probeKernel (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    PMF (((ι → Bool) → Bool) × Finset ι) :=
  (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
    (fun x => scheme.reconstruct r (scheme.answer x q), probing.probes q)

/-- Disintegration of the hint/database joint law. -/
private theorem sum_hintJoint (scheme : Scheme ι H R Q A) (G : H → (ι → Bool) → ℝ) :
    ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * G h x =
      ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * G h x := by
  have h := congrArg (fun j : PMF (H × (ι → Bool)) => ∑ p, (j p).toReal * G p.1 p.2)
    (bind_conditionalSnd (hintJoint scheme))
  simpa only [hintJoint, sum_bind_mul, sum_map_mul, Prod.fst_swap, Prod.snd_swap] using h

/-- The single-query error probability as an average of per-hint decoding errors. -/
private theorem singleQueryErrorProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) :
    singleQueryErrorProb scheme i =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          errProb (conditionalSnd (hintJoint scheme) h) φ i := by
  classical
  have hmap (x : ι → Bool) (h : H) : ((ProbComp.eval (scheme.query h i)).map fun (r, q) =>
      decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) =
      (probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i)) := by
    simp [probeKernel, PMF.map_comp, Function.comp_def]
  rw [singleQueryErrorProb, (by simp : ∀ μ : PMF Bool,
    (μ true).toReal = ∑ b, (μ b).toReal * if b then 1 else 0)]
  conv_lhs => simp only [hmap, sum_bind_mul, sum_map_mul, decide_eq_true_eq]
  rw [← sum_hintJoint]
  refine sum_congr rfl fun h _ => congrArg _ ?_
  simp only [errProb, toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq, mul_sum,
    mul_left_comm ((conditionalSnd (hintJoint scheme) h _).toReal)]
  exact sum_comm

/-- Marginal first-query distribution at a reference index `i₀` over a uniform database. -/
private noncomputable def refQueryLaw (scheme : Scheme ι H R Q A) (i₀ : ι) : PMF Q :=
  (uniformOfFintype (ι → Bool)).bind fun x =>
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h i₀
      pure q)

/-- Under index-hiding privacy, the probability that the reference query probes `i` equals the
hint-averaged probability that querying `i` probes `i`. -/
private theorem refProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) (i₀ i : ι) :
    ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
        (if i ∈ s then (1 : ℝ) else 0) =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) := by
  rw [show (refQueryLaw scheme i₀).map probing.probes =
      (uniformOfFintype (ι → Bool)).bind fun x =>
        (ProbComp.eval (scheme.preprocess x)).bind fun h =>
          (probeKernel scheme probing i h).map Prod.snd from
    (PMF.map_bind ..).trans <| congrArg _ <| funext fun x => by
      rw [hpriv x i₀ i]
      simp only [probeKernel, pmf_norm, PMF.map]]
  conv_lhs => simp only [sum_bind_mul, sum_map_mul]
  rw [← sum_hintJoint]
  simp only [← sum_mul, sum_toReal, one_mul]

/-- Per-index decoding advantage minus probing probability, bounded by the hint-averaged
ordering entropy budget via Jensen's inequality and `perHint_bound`. -/
private theorem index_advantage_sub_probe_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) (i₀ i : ι) :
    (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ) *
        ((1 - h2 (singleQueryErrorProb scheme i)) -
          ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
            (if i ∈ s then (1 : ℝ) else 0)) ≤
      ((T : ℝ) + 1) * ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ σ : ι ≃ Fin (Fintype.card ι),
          (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i) := by
  set p := (hintJoint scheme).map Prod.fst
  set μ := conditionalSnd (hintJoint scheme)
  set K := probeKernel scheme probing i
  refine (mul_le_mul_of_nonneg_left (c := ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal *
      ((1 - h2 (errProb (μ h) φ i)) - if i ∈ φ.2 then 1 else 0)) ?_ (Nat.cast_nonneg _)).trans ?_
  · have hj := div_le_div_of_nonneg_right
      (Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := univ)
        (w := fun a : H × (((ι → Bool) → Bool) × Finset ι) => (p a.1).toReal * (K a.1 a.2).toReal)
        (p := fun a => errProb (μ a.1) a.2 i) (fun _ _ => by positivity)
        ((Fintype.sum_prod_type _).trans (by simp [← mul_sum, sum_toReal]))
        (fun _ _ => ⟨ENNReal.toReal_nonneg,
          ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)⟩))
      (Real.log_pos one_lt_two).le
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hj
    simp only [smul_eq_mul, sum_div, mul_assoc, ← mul_sum, mul_div_assoc, p, μ, K,
      ← singleQueryErrorProb_eq scheme probing i] at hj
    rw [refProb_eq scheme probing hpriv i₀ i]
    simp only [mul_sub, sum_sub_distrib, mul_one, sum_toReal, h2, p, K]
    linarith
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun h _ => ?_
    rw [mul_left_comm (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ), mul_left_comm ((T : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (perHint_bound (μ h) (K h) T i fun φ hφ => by
      obtain ⟨⟨r, q⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hφ
      exact ⟨probing.card_probes_le q, fun x x' hxx' =>
        congrArg (scheme.reconstruct r) (probing.answer_depends_on_probes x x' q hxx')⟩)
      ENNReal.toReal_nonneg

/-- Total hint information budget summed over all orderings `σ` of `ι`. -/
private theorem sum_condBit_budget_le (scheme : Scheme ι H R Q A) :
    ∑ i, ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
      ∑ σ : ι ≃ Fin (Fintype.card ι),
        (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i) ≤
      Fintype.card (ι ≃ Fin (Fintype.card ι)) * Real.logb 2 (Fintype.card H) := by
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
  simp only [← mul_sum]
  refine (sum_le_sum fun σ _ => ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  let _ : LinearOrder ι := LinearOrder.lift' σ σ.injective
  have hent (h : H) : entropy (conditionalSnd (hintJoint scheme) h) =
      ∑ i, condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i :=
    (entropy_map_restrict_univ _).symm.trans (entropy_map_restrict_eq_sum _ univ)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hent,
    mul_sub, ← sum_mul, sum_toReal, one_mul, ← conditionalEntropy_eq_sum, conditionalEntropy]
  have h1 : (Fintype.card ι : ℝ) ≤ entropy (hintJoint scheme) := by
    simpa [hintJoint, PMF.map_comp, show Prod.snd ∘ Prod.swap = Prod.fst from rfl,
      entropy_uniform, Real.logb_pow] using entropy_map_le (hintJoint scheme) Prod.snd
  linarith [entropy_le_log_card ((hintJoint scheme).map Prod.fst)]

end Assembly

section LowerBound

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- Original standalone average-error space–time lower bound for client-preprocessing single-server
PIR with non-adaptive probing and exact index-hiding single-query privacy (motivated by
[CorriganGibbsKogan2020] and [BeimelIshaiMalkin2000], and not a formalization of a cited theorem
from either paper): if a scheme with `S = log₂ |H|` bits of hint satisfies `IsSingleQueryPrivate`
and its online server probes at most `T` database positions non-adaptively per query, then
`∑ i, (1 - h₂(δᵢ)) ≤ S * (T + 1) + T`, where `δᵢ` is the single-query error probability at index
`i` and `h₂ = Real.binEntropy / Real.log 2` is the binary entropy in bits. -/
theorem preprocessingPIR_lowerBound_avg (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) :
    ∑ i : ι, (1 - Real.binEntropy (singleQueryErrorProb scheme i) / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · obtain ⟨h₀, _⟩ := (ProbComp.eval (scheme.preprocess isEmptyElim)).support_nonempty
    have := Real.logb_nonneg one_lt_two
      (Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos_iff.mpr ⟨h₀⟩))
    simp only [univ_eq_empty, sum_empty]
    positivity
  set ν := (refQueryLaw scheme i₀).map probing.probes
  have h1 : ∑ i, ((1 - h2 (singleQueryErrorProb scheme i)) -
      ∑ s, (ν s).toReal * if i ∈ s then 1 else 0) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) := by
    refine le_of_mul_le_mul_left ?_
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩))
    rw [mul_sum, mul_comm (Real.logb 2 _), mul_left_comm]
    exact (sum_le_sum fun i _ => index_advantage_sub_probe_le scheme probing hpriv i₀ i).trans
      ((mul_le_mul_of_nonneg_left (sum_condBit_budget_le scheme) (by positivity)).trans_eq'
        (mul_sum univ _ ((T : ℝ) + 1)))
  have h2' : ∑ i, ∑ s, (ν s).toReal * (if i ∈ s then (1 : ℝ) else 0) ≤ T := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (sum_toReal_mul_mono_support ν (g := fun _ => (T : ℝ)) fun s hs => by
      obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      simpa using Nat.cast_le (α := ℝ).mpr (probing.card_probes_le q)).trans_eq
      (by rw [← sum_mul, sum_toReal ν, one_mul])
  change ∑ i, (1 - h2 (singleQueryErrorProb scheme i)) ≤ _
  rw [sum_sub_distrib] at h1
  linarith

/-- Uniform-error space–time lower bound for client-preprocessing single-server PIR: if every
single-query error probability is at most `δ ≤ 1 / 2`, then `n * (1 - h₂(δ)) ≤ S * (T + 1) + T`
with `S = log₂ |H|` and `n = |ι|`. Nonnegativity `0 ≤ δ` is derived when `ι` is nonempty and
irrelevant when `ι` is empty. -/
theorem preprocessingPIR_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (herr : ∀ i, singleQueryErrorProb scheme i ≤ δ) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  refine le_trans ?_ (preprocessingPIR_lowerBound_avg scheme probing hpriv)
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun i _ => sub_le_sub_left (div_le_div_of_nonneg_right
      (Real.binEntropy_strictMonoOn.monotoneOn ⟨ENNReal.toReal_nonneg, (herr i).trans (by linarith)⟩
        ⟨ENNReal.toReal_nonneg.trans (herr i₀), by linarith⟩ (herr i))
      (Real.log_pos one_lt_two).le) 1

/-- Integer zero-error space–time lower bound for preprocessing PIR: if every index has zero
single-query error (`singleQueryErrorProb scheme i = 0`, implied by `scheme.IsCorrect` via
`singleQueryErrorProb_eq_zero_of_isCorrect`), then with `S = ⌈log₂ |H|⌉` hint bits,
`n ≤ S * (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme)
    (herr : ∀ i, singleQueryErrorProb scheme i = 0) :
    Fintype.card ι ≤ Nat.clog 2 (Fintype.card H) * (T + 1) + T := by
  suffices (Fintype.card ι : ℝ) ≤ (Nat.clog 2 (Fintype.card H) : ℝ) * ((T : ℝ) + 1) + T by
    exact_mod_cast this
  obtain ⟨h₀, _⟩ := (ProbComp.eval (scheme.preprocess fun _ => false)).support_nonempty
  refine (show (Fintype.card ι : ℝ) ≤ Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T by
    simpa using preprocessingPIR_lowerBound scheme probing hpriv (δ := 0) (by norm_num)
      fun i => (herr i).le).trans ?_
  gcongr
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨h₀⟩)),
    Real.rpow_natCast]
  exact_mod_cast Nat.le_pow_clog one_lt_two _

end LowerBound

end Cslib.Crypto.Protocols.PIR.Preprocessing
