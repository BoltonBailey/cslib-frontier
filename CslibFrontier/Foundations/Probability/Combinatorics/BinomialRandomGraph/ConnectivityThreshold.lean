/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/`)

public import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.IsolatedVertices
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Probability.Bonferroni
import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.EdgePattern
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.Monoid

/-!
# Connectivity threshold limit for binomial random graphs

At the Erdős–Rényi connectivity threshold `n p(n) - log n → c` (`c : ℝ`), the number `X_n` of
isolated vertices in Mathlib's binomial random graph `G(Fin n, p n)` (`SimpleGraph.binomialRandom`)
converges in distribution to `Poisson(exp (-c))`, and the connectivity probability converges to
`exp (-exp (-c))`. This completes the constant-`c` case of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016] in `G(n, p)` (whose `c_n → ∞` and
`c_n → -∞` halves are in `BinomialRandomGraph.Connectivity` and
`BinomialRandomGraph.IsolatedVertices`).

* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_isIsolated`: any fixed `r`-subset `S`
  of vertices is all isolated with probability `(1 - p) ^ (|S| |V| - |S| (|S| + 1) / 2)`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_mul_one_sub_pow_sub_one`: the expected number of isolated
  vertices satisfies `n (1 - p(n)) ^ (n - 1) → exp (-c)` when `n p(n) - log n → c`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_natCard_isIsolated_eq`: by Brun's sieve
  (`ProbabilityTheory.tendsto_measureReal_natCard_eq_poisson_of_factorialMoments`),
  `P(X_n = k) → exp (-exp (-c)) * (exp (-c) ^ k / k!)` for every `k : ℕ`, with `k = 0`
  specialized to
  `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_forall_not_isIsolated_nhds`.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_not_isIsolated_and_not_connected_le`
  and
  `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_forall_not_isIsolated_and_not_connected`
  show that a graph with no isolated vertex that is still disconnected contains a connected
  component of size `2 ≤ k ≤ n/2` with a spanning tree of `k - 1` internal edges and an empty cut
  of `k (n - k)` edges; the resulting union bound vanishes when `n p(n) - log n → c`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_connected_nhds`: combining `k = 0` with
  the component gap gives `P(G(n, p(n)) is connected) → exp (-exp (-c))`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_isIsolated`
* `Cslib.ForMathlib.SimpleGraph.tendsto_mul_one_sub_pow_sub_one`
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_natCard_isIsolated_eq`
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_forall_not_isIsolated_nhds`
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_not_isIsolated_and_not_connected_le`
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_forall_not_isIsolated_and_not_connected`
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_connected_nhds`

## References

* [A. Frieze, M. Karoński, *Introduction to Random Graphs*, Sections 3.1 and
  4.1][FriezeKaronski2016]
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset Filter SimpleGraph
open scoped Finset Topology

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-! ### Exact probability of an isolated vertex subset -/

section IsolatedMoments

private theorem biUnion_incident_eq [Fintype V] [DecidableEq V] (S : Finset V) :
    (S.biUnion fun v => (Finset.univ.erase v).image (Sym2.mk v)) =
      offDiagPairs S ∪ bipartitePairs S Sᶜ := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_union, mk_mem_offDiagPairs, bipartitePairs_eq, Finset.mem_product,
    Finset.mem_compl, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
  constructor
  · rintro ⟨v, hv, w, hne, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · by_cases hw : w ∈ S
      · exact Or.inl ⟨hv, hw, hne.symm⟩
      · exact Or.inr ⟨v, w, ⟨hv, hw⟩, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hw : w ∈ S
      · exact Or.inl ⟨hw, hv, hne⟩
      · exact Or.inr ⟨v, w, ⟨hv, hw⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨ha, hb, hab⟩ | ⟨u, v, ⟨hu, hv⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨a, ha, b, hab.symm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, fun h => hv (h ▸ hu), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, fun h => hv (h ▸ hu), Or.inr ⟨rfl, rfl⟩⟩

private theorem card_biUnion_incident [Fintype V] [DecidableEq V] (S : Finset V) :
    #(S.biUnion fun v => (Finset.univ.erase v).image (Sym2.mk v)) =
      #S * Fintype.card V - #S * (#S + 1) / 2 := by
  rw [biUnion_incident_eq, Finset.card_union_of_disjoint
    (disjoint_offDiagPairs_bipartitePairs disjoint_compl_right), card_offDiagPairs,
    card_bipartitePairs disjoint_compl_right, Finset.card_compl, Nat.choose_two_right,
    Nat.mul_sub #S (Fintype.card V) #S]
  have hle : #S * #S ≤ #S * Fintype.card V := Nat.mul_le_mul_left #S (Finset.card_le_univ S)
  have htri : #S * (#S - 1) / 2 + #S * (#S + 1) / 2 = #S * #S := by
    cases h : #S with
    | zero => simp
    | succ k =>
      obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [Nat.add_sub_cancel] at hm ⊢
      have h1 : (k + 1) * (k + 2) = 2 * (m + k + 1) := by linarith
      rw [hm, h1, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      linarith
  omega

/-- In `G(V, p)`, every vertex in a finite subset `S` is isolated with probability
`(1 - p) ^ (|S| |V| - |S| (|S| + 1) / 2)`. -/
theorem binomialRandom_real_forall_isIsolated [Fintype V] (p : I) (S : Finset V) :
    G(V, p).real {G | ∀ v ∈ S, G.IsIsolated v} =
      (1 - p : ℝ) ^ (#S * Fintype.card V - #S * (#S + 1) / 2) := by
  classical
  let t : Finset (Sym2 V) := S.biUnion fun v => (Finset.univ.erase v).image (Sym2.mk v)
  have hdiag : ∀ e ∈ t, ¬e.IsDiag := fun e he => by
    rw [show t = offDiagPairs S ∪ bipartitePairs S Sᶜ from biUnion_incident_eq S,
      Finset.mem_union] at he
    exact he.elim not_isDiag_of_mem_offDiagPairs
      (not_isDiag_of_mem_bipartitePairs disjoint_compl_right)
  have hset : {G : SimpleGraph V | ∀ v ∈ S, G.IsIsolated v} =
      {G | Disjoint (t : Set (Sym2 V)) G.edgeSet} := Set.ext fun G => by
    simp only [Set.mem_ofPred_eq, t, Finset.coe_biUnion, Finset.mem_coe, Set.disjoint_iUnion_left]
    exact forall₂_congr fun v _ => isIsolated_iff_disjoint_incident G v
  rw [hset, binomialRandom_real_disjoint_edgeSet p t hdiag, card_biUnion_incident]

end IsolatedMoments

/-! ### Threshold asymptotics and Poisson limit for isolated vertices -/

section ThresholdAsymptotics

private theorem tendsto_mul_pow_div_self_of_tendsto_mul_sub_log {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) (m : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * (p n : ℝ)) ^ m / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero'
    (Eventually.of_forall fun n => div_nonneg (pow_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg _)) _) (Nat.cast_nonneg n))
    ?_ (by
      simpa only [mul_zero] using
        (Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast m).const_mul ((2 : ℝ) ^ m))
  filter_upwards [hp.eventually (Metric.ball_mem_nhds c zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|c| + 1),
    eventually_ge_atTop 1] with n hbn hln _
  rw [Real.dist_eq] at hbn
  have hnp0 : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg _)
  have hle_log : (n : ℝ) * (p n : ℝ) ≤ 2 * Real.log n := by
    simp only [Function.comp_apply] at hln
    linarith [(abs_lt.mp hbn).2, le_abs_self c]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnp0 hle_log m) (Nat.cast_nonneg n)).trans_eq
    (by rw [mul_pow, mul_div_assoc])

private theorem tendsto_coe_atTop_zero {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (p n : ℝ)) atTop (𝓝 0) :=
  (tendsto_mul_pow_div_self_of_tendsto_mul_sub_log hp 1).congr' <|
    (eventually_ge_atTop 1).mono fun n hn => by simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

private theorem tendsto_one_sub_atTop_one {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1 - (p n : ℝ))) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_coe_atTop_zero hp)

private theorem tendsto_mul_exp_neg_mul {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-((n : ℝ) * (p n : ℝ))))
      atTop (𝓝 (Real.exp (-c))) :=
  Cslib.ForMathlib.Real.tendsto_mul_exp_neg_mul_of_exp
    (((Real.continuous_exp.comp continuous_neg).tendsto c).comp hp)

/-- When `n p(n) - log n → c`, the expected number of isolated vertices satisfies
`n (1 - p(n)) ^ (n - 1) → exp (-c)`. -/
theorem tendsto_mul_one_sub_pow_sub_one {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1))
      atTop (𝓝 (Real.exp (-c))) := by
  have h1sub := tendsto_one_sub_atTop_one hp
  have hq_ev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < 1 - (p n : ℝ) :=
    h1sub.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0) :=
    (tendsto_mul_pow_div_self_of_tendsto_mul_sub_log hp 2).congr' <|
      (eventually_ge_atTop 1).mono fun n hn => by
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hlog_err : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - (p n : ℝ)) +
      (n : ℝ) * (p n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [div_one, neg_zero] using (hsq.div h1sub one_ne_zero).neg)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hq_ev] with n hq
      have hq0 : 0 < 1 - (p n : ℝ) := by linarith
      have hlog := Real.one_sub_inv_le_log_of_pos hq0
      have hsub : 1 - (1 - (p n : ℝ))⁻¹ + (p n : ℝ) = -((p n : ℝ) ^ 2 / (1 - (p n : ℝ))) := by
        field_simp [hq0.ne']
        ring
      dsimp only [Pi.div_apply]
      cast_nlinarith [show -((n : ℝ) * (p n : ℝ) ^ 2 / (1 - (p n : ℝ))) =
        (n : ℝ) * -((p n : ℝ) ^ 2 / (1 - (p n : ℝ))) by ring]
    · filter_upwards [hq_ev] with n hq
      have hlog_ub := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (p n : ℝ))
      cast_nlinarith
  have hlog_q : Tendsto (fun n : ℕ => Real.log (1 - (p n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1sub
  have hexp_arg := (hlog_err.sub hp).sub hlog_q
  rw [zero_sub, sub_zero] at hexp_arg
  refine ((Real.continuous_exp.tendsto (-c)).comp hexp_arg).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hq_ev] with n hn hq
  have hq0 : 0 < 1 - (p n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  rw [show (n : ℝ) * Real.log (1 - (p n : ℝ)) + (n : ℝ) * (p n : ℝ) -
        ((n : ℝ) * (p n : ℝ) - Real.log n) - Real.log (1 - (p n : ℝ)) =
      Real.log n + ((n - 1 : ℕ) : ℝ) * Real.log (1 - (p n : ℝ)) by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring, Real.exp_add, Real.exp_log hn0, Real.exp_natCast_mul, Real.exp_log hq0]

private theorem tendsto_choose_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ => (n.choose r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 ((r.factorial : ℝ)⁻¹)) := by
  have hprod_lim : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have hterm (i : ℕ) : Tendsto (fun n : ℕ => 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range r) fun i _ => hterm i
  refine Filter.Tendsto.congr' ?_
    (by simpa only [one_div] using hprod_lim.div_const (r.factorial : ℝ))
  filter_upwards [eventually_ge_atTop (max r 1)] with n hn
  have hnr : r ≤ n := (le_max_left r 1).trans hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right r 1).trans hn; omega)
  have hdesc : ((n.choose r : ℝ) * r.factorial) = ∏ i ∈ Finset.range r, ((n : ℝ) - i) := by
    rw [show ((n.choose r : ℝ) * r.factorial) = (n.descFactorial r : ℝ) by
      exact_mod_cast (mul_comm r.factorial _ ▸ Nat.descFactorial_eq_factorial_mul_choose n r).symm,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hnr)
  have hprod : (∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))) =
      (∏ i ∈ Finset.range r, ((n : ℝ) - i)) / (n : ℝ) ^ r := by
    rw [show (n : ℝ) ^ r = ∏ _ ∈ Finset.range r, (n : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by field_simp [hn0]
  rw [hprod, ← hdesc, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- At the connectivity threshold `n p(n) - log n → c`, the number of isolated vertices in
`G(Fin n, p n)` converges in distribution to `Poisson(exp (-c))`. -/
theorem tendsto_binomialRandom_real_natCard_isIsolated_eq {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | Nat.card {v // G.IsIsolated v} = k})
      atTop (𝓝 (Real.exp (-Real.exp (-c)) * (Real.exp (-c) ^ k / k.factorial))) := by
  have h1sub := tendsto_one_sub_atTop_one hp
  refine ProbabilityTheory.tendsto_measureReal_natCard_eq_poisson_of_factorialMoments
    (fun n => G(Fin n, p n)) (fun n v => {G : SimpleGraph (Fin n) | G.IsIsolated v})
    (fun n _ => MeasurableSet.of_discrete) (fun r => ?_) k
  have hlim : Tendsto (fun n : ℕ => ((n.choose r : ℝ) / (n : ℝ) ^ r) *
      ((n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1)) ^ r / (1 - (p n : ℝ)) ^ (r * (r - 1) / 2))
      atTop (𝓝 (Real.exp (-c) ^ r / r.factorial)) := by
    rw [show Real.exp (-c) ^ r / r.factorial =
      ((r.factorial : ℝ)⁻¹ * Real.exp (-c) ^ r) / (1 : ℝ) ^ (r * (r - 1) / 2) by
      simp [div_eq_mul_inv, mul_comm]]
    exact ((tendsto_choose_div_pow r).mul ((tendsto_mul_one_sub_pow_sub_one hp).pow r)).div
      (h1sub.pow (r * (r - 1) / 2)) (by simp)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1),
    h1sub.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hq
  have hnr : r ≤ n := (le_max_left r 1).trans hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right r 1).trans hn; omega)
  have hsum_eq : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        G(Fin n, p n).real (⋂ v ∈ S, {G : SimpleGraph (Fin n) | G.IsIsolated v}) =
      (n.choose r : ℝ) * (1 - (p n : ℝ)) ^ (r * n - r * (r + 1) / 2) := by
    rw [Finset.sum_congr rfl fun S hS => by
        rw [show (⋂ v ∈ S, {G : SimpleGraph (Fin n) | G.IsIsolated v}) =
            {G | ∀ v ∈ S, G.IsIsolated v} from Set.ext fun _ => by simp,
          binomialRandom_real_forall_isIsolated, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_eq : r * n - r * (r + 1) / 2 + r * (r - 1) / 2 = r * (n - 1) := by
    rcases r with _ | r
    · simp
    · have hdiv_diff : (r + 1) * (r + 2) / 2 = (r + 1) * r / 2 + (r + 1) := by
        rw [show (r + 1) * (r + 2) = (r + 1) * r + 2 * (r + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos]
      have hle2 : (r + 1) * (r + 2) / 2 ≤ (r + 1) * n := Nat.div_le_of_le_mul <|
        (Nat.mul_le_mul_left (r + 1) (by omega : r + 2 ≤ 2 * n)).trans_eq (by ring)
      simp only [Nat.add_sub_cancel] at hle2 ⊢
      rw [hdiv_diff, Nat.mul_sub_one]
      omega
  rw [hsum_eq, div_eq_iff (pow_ne_zero _ (by linarith : 1 - (p n : ℝ) ≠ 0)), mul_pow, ← pow_mul,
    mul_comm (n - 1) r, ← hexp_eq, pow_add]
  field_simp [hn0]

/-- Specialization of `tendsto_binomialRandom_real_natCard_isIsolated_eq` to `k = 0`:
when `n p(n) - log n → c`, `G(Fin n, p n)` has no isolated vertex with probability tending to
`exp (-exp (-c))`. -/
theorem tendsto_binomialRandom_real_forall_not_isIsolated_nhds {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | ∀ v, ¬G.IsIsolated v})
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hset (n : ℕ) : {G : SimpleGraph (Fin n) | Nat.card {v // G.IsIsolated v} = 0} =
      {G | ∀ v, ¬G.IsIsolated v} := Set.ext fun G => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.card_eq_zero,
      or_iff_left (Subtype.finite.not_infinite), isEmpty_subtype]
  simpa only [hset, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
    tendsto_binomialRandom_real_natCard_isIsolated_eq hp 0

end ThresholdAsymptotics

/-! ### Component gap between no isolated vertices and connectivity -/

section ComponentGap

private theorem binomialRandom_real_edgeSet_and_cut [Fintype V] [DecidableEq V] (p : I)
    (S : Finset V) {t : Finset (Sym2 V)} (ht : t ⊆ offDiagPairs S) :
    G(V, p).real {G | (∀ e ∈ t, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} =
      (p : ℝ) ^ #t * (1 - p : ℝ) ^ (#S * (Fintype.card V - #S)) := by
  let b : Sym2 V → Bool := fun e => decide (e ∈ t)
  let cP : Finset (Sym2 V) := bipartitePairs S Sᶜ
  have hdisj : Disjoint t cP :=
    (disjoint_offDiagPairs_bipartitePairs disjoint_compl_right).mono_left ht
  have hdiag : ∀ e ∈ t ∪ cP, ¬e.IsDiag := fun e he =>
    (Finset.mem_union.mp he).elim (fun het => not_isDiag_of_mem_offDiagPairs (ht het))
      (not_isDiag_of_mem_bipartitePairs disjoint_compl_right)
  have hset : {G : SimpleGraph V | (∀ e ∈ t, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} =
      {G | ∀ e ∈ t ∪ cP, e ∈ G.edgeSet ↔ b e = true} := Set.ext fun G => by
    have hcut_iff : (∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v) ↔ Disjoint (cP : Set (Sym2 V)) G.edgeSet := by
      simpa only [Finset.mem_compl] using
        (disjoint_bipartitePairs_edgeSet_iff (A := S) (B := Sᶜ)).symm
    simp only [Set.mem_ofPred_eq, hcut_iff, Set.disjoint_left, Finset.mem_coe, Finset.mem_union,
      b, decide_eq_true_eq]
    exact ⟨fun ⟨htE, hc⟩ e he => ⟨fun hG => he.elim id fun hec => absurd hG (hc hec), htE e⟩,
      fun h => ⟨fun e he => (h e (Or.inl he)).2 he,
        fun {e} hec hG => Finset.disjoint_left.mp hdisj ((h e (Or.inr hec)).1 hG) hec⟩⟩
  rw [hset, binomialRandom_real_edgePattern p (t ∪ cP) hdiag b, Finset.prod_union hdisj,
    Finset.prod_congr (s₁ := t) (g := fun _ => (p : ℝ)) rfl fun e he => by simp [b, he],
    Finset.prod_congr (s₁ := cP) (g := fun _ => (1 - p : ℝ)) rfl fun e he => by
      simp [b, Finset.disjoint_right.mp hdisj he],
    Finset.prod_const, Finset.prod_const, card_bipartitePairs disjoint_compl_right,
    Finset.card_compl]

/-- Explicit union bound for the event that `G(V, p)` has no isolated vertex yet fails to be
connected. -/
theorem binomialRandom_real_forall_not_isIsolated_and_not_connected_le [Fintype V] [Nonempty V]
    (p : I) :
    G(V, p).real {G | (∀ v, ¬G.IsIsolated v) ∧ ¬G.Connected} ≤
      ∑ k ∈ Icc 2 (Fintype.card V / 2),
        ((Fintype.card V).choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
          (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (Fintype.card V - k)) := by
  classical
  set n := Fintype.card V
  have hsub : {G : SimpleGraph V | (∀ v, ¬G.IsIsolated v) ∧ ¬G.Connected} ⊆
      ⋃ k ∈ Icc 2 (n / 2), ⋃ S ∈ powersetCard k (univ : Finset V),
        ⋃ t ∈ powersetCard (k - 1) (offDiagPairs S),
          {G | (∀ e ∈ t, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} := by
    intro G ⟨hni, hnc⟩
    obtain ⟨S, hS2, hShalf, hSconn, hScut⟩ :=
      exists_connected_induce_forall_not_adj_of_not_connected hnc hni
    obtain ⟨tS, htScard, htSedge⟩ := exists_card_sub_one_subset_edgeSet_of_connected hSconn
    let t : Finset (Sym2 V) := tS.image (Sym2.map Subtype.val)
    have ht_in : t ⊆ offDiagPairs S := fun e he => by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with | _ a b =>
      exact mk_mem_offDiagPairs.2 ⟨a.property, b.property,
        Subtype.coe_ne_coe.mpr (htSedge _ he').2⟩
    have ht_card : #t = #S - 1 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), htScard]
      simp
    have ht_edges : ∀ e ∈ t, e ∈ G.edgeSet := fun e he => by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with | _ a b => exact (htSedge _ he').1
    exact Set.mem_biUnion (mem_Icc.2 ⟨hS2, by omega⟩) <|
      Set.mem_biUnion (mem_powersetCard.2 ⟨subset_univ S, rfl⟩) <|
      Set.mem_biUnion (mem_powersetCard.2 ⟨ht_in, ht_card⟩) ⟨ht_edges, hScut⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun k _ => ?_
  refine (measureReal_le_card_mul G(V, p) ((univ : Finset V).powersetCard k)
    (fun S => ⋃ t ∈ powersetCard (k - 1) (offDiagPairs S),
      {G | (∀ e ∈ t, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v})
    (c := ((k.choose 2).choose (k - 1) : ℝ) * (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (n - k)))
    (fun _ hG => by simpa only [Set.mem_iUnion, exists_prop] using hG) fun S hS => ?_).trans_eq ?_
  · have hSk := (Finset.mem_powersetCard.mp hS).2
    refine (measureReal_le_card_mul G(V, p) ((offDiagPairs S).powersetCard (k - 1))
      (fun t => {G | (∀ e ∈ t, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v})
      (c := (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (n - k)))
      (fun _ hG => by simpa only [Set.mem_iUnion, exists_prop] using hG) fun t ht => ?_).trans_eq ?_
    · obtain ⟨ht_in, ht_card⟩ := Finset.mem_powersetCard.mp ht
      rw [binomialRandom_real_edgeSet_and_cut p S ht_in, ht_card, hSk]
    · rw [Finset.card_powersetCard, card_offDiagPairs, hSk, mul_assoc]
  · rw [Finset.card_powersetCard, Finset.card_univ]
    ring

private theorem tendsto_zero_of_nonneg_of_sq_tendsto_zero {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsq : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  simpa [Real.sqrt_sq (hf _)] using Filter.Tendsto.sqrt hsq

private noncomputable def componentGapTerm (p : ℕ → I) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
    (p n : ℝ) ^ (k - 1) * (1 - (p n : ℝ)) ^ (k * (n - k))

private theorem componentGapTerm_nonneg (p : ℕ → I) (n k : ℕ) :
    0 ≤ componentGapTerm p n k := by
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
  have hq_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (unitInterval.le_one (p n))
  dsimp only [componentGapTerm]
  positivity

private theorem tendsto_componentGap_pair {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => componentGapTerm p n 2) atTop (𝓝 0) := by
  have hp0 := tendsto_coe_atTop_zero hp
  have hexp4 : Tendsto (fun n : ℕ => Real.exp (4 * (p n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (4 * 0)).comp (hp0.const_mul 4)
  refine squeeze_zero' (Eventually.of_forall fun n => componentGapTerm_nonneg p n 2) ?_
    (by simpa only [zero_div, zero_mul] using
      ((hp0.div_const 2).mul ((tendsto_mul_exp_neg_mul hp).pow 2)).mul hexp4)
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hq_exp : (1 - (p n : ℝ)) ^ (2 * (n - 2)) ≤ Real.exp (-(2 * ((n : ℝ) - 2) * (p n : ℝ))) :=
    Real.one_sub_pow_le_exp (unitInterval.le_one _) <| by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn2, Nat.cast_ofNat]
  have hch2 : ((n.choose 2 : ℝ) * ((2 : ℕ).choose 2 |>.choose 1 : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two, show ((2 : ℕ).choose 2).choose 1 = 1 by decide, Nat.cast_one, mul_one]
    cast_nlinarith
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
  have hq_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (unitInterval.le_one (p n))
  dsimp only [componentGapTerm]
  rw [pow_one]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hch2 hp_nn) hq_exp (by positivity)
    (by positivity)).trans_eq ?_
  have hexp : Real.exp (-(2 * ((n : ℝ) - 2) * (p n : ℝ))) =
      Real.exp (-((n : ℝ) * (p n : ℝ))) ^ 2 * Real.exp (4 * (p n : ℝ)) := by real_log
  rw [hexp]
  ring

private theorem componentGapTerm_le {p : ℕ → I} {n k : ℕ} (hk3 : 3 ≤ k) (hkn2 : k ≤ n / 2) :
    componentGapTerm p n k ≤
      ((n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * (p n : ℝ) / 2))) *
        (((n : ℝ) * Real.exp 1 ^ 2 * (p n : ℝ) / 2) *
          Real.exp (-((n : ℝ) * (p n : ℝ) / 2))) ^ (k - 1) := by
  have hkn : k ≤ n := by omega
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
  have hq_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (unitInterval.le_one (p n))
  have hch1 : (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / k) ^ k := by
    simpa only [mul_comm (n : ℝ)] using Nat.choose_le_exp_mul_div_pow n k
  have hch2 : ((k.choose 2).choose (k - 1) : ℝ) ≤ ((k : ℝ) * Real.exp 1 / 2) ^ (k - 1) := by
    have hck : ((k.choose 2 : ℝ) * Real.exp 1 / ((k - 1 : ℕ) : ℝ)) = (k : ℝ) * Real.exp 1 / 2 := by
      rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
      field_simp [hk1]
    simpa only [mul_comm (Real.exp 1), hck] using Nat.choose_le_exp_mul_div_pow (k.choose 2) (k - 1)
  have hq_exp : (1 - (p n : ℝ)) ^ (k * (n - k)) ≤
      Real.exp (-(k * ((n : ℝ) / 2) * (p n : ℝ))) :=
    Real.one_sub_pow_le_exp (unitInterval.le_one _) <| by
      rw [Nat.cast_mul, Nat.cast_sub hkn]
      cast_nlinarith [show 2 * k ≤ n by omega, show (0 : ℝ) ≤ k * (p n : ℝ) by positivity]
  dsimp only [componentGapTerm]
  rcases hp_nn.eq_or_lt with h0 | hp_pos
  · rw [← h0, zero_pow (by omega), mul_zero, zero_mul]
    positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hch1 hch2 (Nat.cast_nonneg _)
    (by positivity)) (by positivity)) hq_exp (by positivity) (by positivity)).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  push_cast
  real_log [show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) m]]

private theorem tendsto_componentGap_tail {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc 3 (n / 2), componentGapTerm p n k) atTop (𝓝 0) := by
  have hne := tendsto_mul_exp_neg_mul hp
  let r : ℕ → ℝ := fun n =>
    ((n : ℝ) * Real.exp 1 ^ 2 * (p n : ℝ) / 2) * Real.exp (-((n : ℝ) * (p n : ℝ) / 2))
  let A : ℕ → ℝ := fun n => (n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * (p n : ℝ) / 2))
  have hexp2 (n : ℕ) : Real.exp (-((n : ℝ) * (p n : ℝ) / 2)) ^ 2 =
      Real.exp (-((n : ℝ) * (p n : ℝ))) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hr0 : Tendsto r atTop (𝓝 0) := by
    refine tendsto_zero_of_nonneg_of_sq_tendsto_zero (fun n => by
      have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
      dsimp only [r]
      positivity) ?_
    refine Filter.Tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
      (by simpa only [zero_mul, mul_zero] using
        ((tendsto_mul_pow_div_self_of_tendsto_mul_sub_log hp 2).const_mul
          (Real.exp 1 ^ 4 / 4)).mul hne)
    dsimp only [r]
    rw [mul_pow, mul_pow, hexp2]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    ring
  have htail : Tendsto (fun n : ℕ => 2 * A n * r n ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_nonneg_of_sq_tendsto_zero (fun n => by
      have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
      dsimp only [A, r]
      positivity) ?_
    refine Filter.Tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
      (by simpa only [zero_mul, mul_zero] using
        ((tendsto_mul_pow_div_self_of_tendsto_mul_sub_log hp 4).const_mul
          (Real.exp 1 ^ 10 / 4)).mul (hne.pow 3))
    dsimp only [A, r]
    simp only [mul_pow, hexp2]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    ring
  refine squeeze_zero'
    (Eventually.of_forall fun n => Finset.sum_nonneg fun k _ => componentGapTerm_nonneg p n k)
    ?_ htail
  filter_upwards [hr0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hr_half
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg _
  have hr_nn : 0 ≤ r n := by dsimp only [r]; positivity
  have hA_nn : 0 ≤ A n := by dsimp only [A]; positivity
  have hsum_half : ∑ k ∈ Icc 3 (n / 2), (1 / 2 : ℝ) ^ (k - 3) ≤ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_sub_cancel_left] using sum_geometric_two_le _
  calc ∑ k ∈ Icc 3 (n / 2), componentGapTerm p n k
      ≤ ∑ k ∈ Icc 3 (n / 2), A n * r n ^ (k - 1) :=
        Finset.sum_le_sum fun k hk =>
          componentGapTerm_le (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    _ ≤ (A n * r n ^ 2) * ∑ k ∈ Icc 3 (n / 2), (1 / 2 : ℝ) ^ (k - 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show r n ^ (k - 1) = r n ^ 2 * r n ^ (k - 3) by
          rw [← pow_add, show 2 + (k - 3) = k - 1 by omega], ← mul_assoc]
        gcongr
    _ ≤ 2 * A n * r n ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hsum_half (mul_nonneg hA_nn (sq_nonneg (r n)))]

/-- At the connectivity threshold `n p(n) - log n → c`, the probability that `G(Fin n, p n)` has
no isolated vertices yet is disconnected tends to `0`. -/
theorem tendsto_binomialRandom_real_forall_not_isIsolated_and_not_connected {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
        G(Fin n, p n).real {G | (∀ v, ¬G.IsIsolated v) ∧ ¬G.Connected})
      atTop (𝓝 0) := by
  have hsum_all :
      Tendsto (fun n : ℕ => ∑ k ∈ Icc 2 (n / 2), componentGapTerm p n k) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ((eventually_ge_atTop 4).mono fun n hn4 => ?_)
      (by simpa only [add_zero] using
        (tendsto_componentGap_pair hp).add (tendsto_componentGap_tail hp))
    dsimp only
    rw [show Icc 2 (n / 2) = insert 2 (Icc 3 (n / 2)) from by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega, Finset.sum_insert (by simp : (2 : ℕ) ∉ Icc 3 (n / 2))]
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum_all
  filter_upwards [eventually_ge_atTop 1] with n hn1
  dsimp only [componentGapTerm]
  simpa only [Fintype.card_fin] using
    @binomialRandom_real_forall_not_isIsolated_and_not_connected_le (Fin n) _
      (Fin.pos_iff_nonempty.mp hn1) (p n)

/-- **Erdős–Rényi connectivity threshold (constant case)**: if `n p(n) - log n → c`, then
`G(Fin n, p n)` is connected with probability tending to `exp (-exp (-c))`. -/
theorem tendsto_binomialRandom_real_connected_nhds {p : ℕ → I} {c : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hsub_lim : Tendsto (fun n : ℕ =>
      G(Fin n, p n).real {G | ∀ v, ¬G.IsIsolated v} -
        G(Fin n, p n).real {G | (∀ v, ¬G.IsIsolated v) ∧ ¬G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
    simpa only [sub_zero] using
      (tendsto_binomialRandom_real_forall_not_isIsolated_nhds hp).sub
        (tendsto_binomialRandom_real_forall_not_isIsolated_and_not_connected hp)
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  rw [show {G : SimpleGraph (Fin n) | (∀ v, ¬G.IsIsolated v) ∧ ¬G.Connected} =
      {G | ∀ v, ¬G.IsIsolated v} \ {G | G.Connected} from rfl,
    measureReal_sdiff (@setOf_connected_subset (Fin n) (Fin.nontrivial_iff_two_le.mpr hn2))
      MeasurableSet.of_discrete]
  ring

end ComponentGap

end Cslib.ForMathlib.SimpleGraph
