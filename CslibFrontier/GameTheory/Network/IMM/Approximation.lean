/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Parameters
public import CslibFrontier.GameTheory.Network.IMM.Concentration
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation on the prefix chosen by IMM

[Chen2018IMM], §2.4, p. 5 explains why a fixed-length guarantee need not hold
conditional on the length chosen from the same samples. We control exceptional
prefixes on the original tape before evaluating the stopping rule.
Our proof of the approximation part of
[TangShiXiao2015], Theorem 4, p. 1545 uses the finite greedy factor to keep the
multiplicative confidence adjustment of Algorithm 3 for every positive ℓ.

`measure_failure` spends a quarter of the error budget on an overestimate in any probe,
half on too few hits for the optimum and a quarter on too many hits for a bad output.
The last two events concern all sufficiently long prefixes. Only after bounding them
do we substitute the actual sample count. The same finite union bound over size-`k`
sets applies to both the probe winner and the final competitor.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Finset Real MeasureTheory Cslib.Algorithms.Lean.Submodular

variable {V : Type*} [DecidableEq V] {N k : ℕ} {xs : List V}

private theorem select_mem (hx : k ≤ xs.toFinset.card) (ω : Fin N → Finset V) :
    submodularGreedy (rrCoverage ω) xs k ∈ xs.toFinset.powersetCard k :=
  mem_powersetCard.mpr ⟨submodularGreedy_subset_toFinset _ _ _,
    (card_submodularGreedy_eq_min _ _ _).trans (min_eq_left hx)⟩

variable [Fintype V]

private theorem probe_hits {P : Schedule} {ω : Fin N → Finset V} {q : ℝ}
    (hd : 0 < P.d) (hq : 1 / (Fintype.card V : ℝ) ≤ q)
    (h : q < P.lower xs k ω) :
    let i := P.stop xs k ω
    let t := P.probe i
    let u := max q (1 / (2 : ℝ) ^ rounds (Fintype.card V))
    ∃ ht : t ≤ N, 0 < rounds (Fintype.card V) ∧
      (1 + P.d) * max (t * u) P.pilot ≤
        rrCoverage (Fin.take t ht ω) (submodularGreedy (rrCoverage (Fin.take t ht ω)) xs k) := by
  intro i t u
  simp only [Schedule.lower] at h
  split at h
  case isFalse => exact (h.not_ge hq).elim
  rename_i pass
  obtain ⟨hi, hp⟩ := pass
  have ht : t ≤ N := by
    by_contra hshort
    rw [Schedule.estimate, dite_eq_right hshort] at hp
    exact (by positivity : 0 < 1 / (2 : ℝ) ^ i).not_ge hp
  have hj := P.stop_le xs k ω
  have ht0 : 0 < t := P.probe_pos hi
  have hb : P.pilot ≤ t * (1 / (2 : ℝ) ^ i) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact (P.lt_probe hi).le
  have hu : u ≤ P.estimate xs k ω i :=
    max_le h.le ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)).trans hp)
  have hm := max_le (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg t))
    (hb.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t)))
  refine ⟨ht, hi.trans_le hj, (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_⟩
  rw [← mul_assoc, Schedule.estimate, dite_eq_left ht]
  exact mul_div_cancel₀ _ (by positivity : (1 + P.d) * (t : ℝ) ≠ 0)

variable [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {μ : PMF (Finset V)}

omit [DecidableEq V] [MeasurableSingletonClass (Finset V)] in
private theorem any_competitor {C : Finset V} {E : Finset V → Set (Fin N → Finset V)}
    {a : ℝ} (hkn : k ≤ Fintype.card V)
    (h : ∀ S ∈ C.powersetCard k,
      (Measure.pi (fun _ : Fin N => μ.toMeasure)).real (E S) ≤
        exp (-(log (4 * (Fintype.card V).choose k) + a))) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      (⋃ S ∈ C.powersetCard k, E S) ≤ exp (-a) / 4 := by
  have hc : 0 < (Fintype.card V).choose k := Nat.choose_pos hkn
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powersetCard]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.choose_le_choose k (card_le_univ C))) (exp_pos _).le).trans ?_
  rw [neg_add, exp_add, exp_neg, exp_log (by positivity)]
  exact le_of_eq (by field_simp)

-- A bound on the *first* passing test, without conditioning on earlier failures.
private theorem measure_overestimate {P : Schedule} {a q : ℝ}
    (hx : k ≤ xs.toFinset.card) (hk : 0 < k)
    (hkn : k < Fintype.card V) (ha : 0 ≤ a)
    (hq : 1 / (Fintype.card V : ℝ) ≤ q)
    (hp : ∀ S ∈ xs.toFinset.powersetCard k, hit μ S ≤ q)
    (hd : 0 < P.d) (hd' : P.d ≤ 3)
    (hprobe : P.pilot = probeScale
      (log (((Fintype.card V).choose k : ℝ) * logb 2 (Fintype.card V)) + a) P.d) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | q < P.lower xs k ω} ≤ exp (-a) / 4 := by
  let n := Fintype.card V
  let h := logb 2 n
  let L : ℝ := n.choose k
  let u := max q (1 / (2 : ℝ) ^ rounds n)
  have hu : 0 < u := lt_max_of_lt_right (by positivity)
  let E := fun (S : Finset V) => {ω : Fin N → Finset V | ∃ (t : ℕ) (ht : t ≤ N),
    log (4 * L) + a ≤ log (1 + P.d) * rrCoverage (Fin.take t ht ω) S -
      t * log (1 + u * (exp (log (1 + P.d)) - 1))}
  have hexp : exp (log (1 + P.d)) - 1 = P.d := by rw [exp_log (by positivity), add_sub_cancel_left]
  have hE := any_competitor (C := xs.toFinset) (μ := μ) (E := E) (a := a) hkn.le fun S hS =>
    measure_rrCoverage_ville μ S (v := u) (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((hp S hS).trans (le_max_left _ _))) (hexp.ge.trans' hd.le))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hE
  intro ω hω
  obtain ⟨ht, hj, hc⟩ := probe_hits hd hq hω
  obtain ⟨hh, h8, h3, h4⟩ := probe_lower hk hkn (h := h) rfl hj
  have h8' : log 8 ≤ log (L * h) + a := h8.trans (le_add_of_nonneg_right ha)
  rw [hprobe] at hc
  refine Set.mem_iUnion₂.mpr ⟨_, select_mem hx (Fin.take _ ht ω), _, ht, ?_⟩
  rw [hexp]
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hh
  rw [show log (4 * L) + a = log (L * h) + a + log (4 / h) by
    rw [log_mul (by norm_num) hL.ne', log_mul hL.ne' hh0.ne', log_div (by norm_num) hh0.ne']
    ring]
  exact probe_exponent hh hu hd hd' ((log_nonneg (by norm_num)).trans h8')
    (fun H => ⟨(h3 H).trans (le_max_right _ _), h8'⟩)
    (fun H => ⟨(h4 H).trans (le_max_right _ _), h8'⟩) hc

-- A fixed optimum and every suboptimal candidate are compared at all eligible times.
private theorem measure_bad_prefix {a ε q A B : ℝ} {O : Finset V}
    (hxs : O ⊆ xs.toFinset) (hk : 0 < k) (hO : O.card = k) (hp : hit μ O = q)
    (he : 0 < ε) (hr : ε < 1 - exp (-1))
    (hA : A = log 2 + a) (hB : B = log (2 * (Fintype.card V).choose k) + a)
    (hA0 : 0 < A)
    (hL : (k : ℝ) * log (1 / (1 - exp (-1) - ε)) ≤ B) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ (t : ℕ) (ht : t ≤ N), finalScale A B ε ≤ t * q ∧
        hit μ (submodularGreedy (rrCoverage (Fin.take t ht ω)) xs k) < (1 - exp (-1) - ε) * q} ≤
      exp (-a) / 2 + exp (-a) / 4 := by
  have hkn := hO.symm.le.trans (card_le_univ O)
  obtain ⟨η, he₁, he₂, hlo, hy, hhi⟩ := final_exponents hk hA0 he hr hL
  let r := 1 - exp (-1) - ε
  let g := 1 - (1 - 1 / (k : ℝ)) ^ k
  let Y := g * (1 - η)
  have hr0 : 0 < r := sub_pos.mpr hr
  have hY : 0 < Y := hr0.trans hy
  have hg : 0 ≤ g := (pos_of_mul_pos_left hY (sub_nonneg.mpr he₂.le)).le
  let E := fun (S : Finset V) => {ω : Fin N → Finset V | hit μ S < r * q ∧
    ∃ (t : ℕ) (ht : t ≤ N), finalScale A B ε ≤ t * q ∧
      Y * (t * q) ≤ rrCoverage (Fin.take t ht ω) S}
  have hu := any_competitor (C := xs.toFinset) (E := E) (a := a) (μ := μ) hkn
  have hL' : 0 < ((Fintype.card V).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hlog : log (4 * (Fintype.card V).choose k) + a = B + log 2 := by
    rw [hB, log_mul (by norm_num : (4 : ℝ) ≠ 0) hL'.ne',
      log_mul (by norm_num : (2 : ℝ) ≠ 0) hL'.ne',
      show log 4 = log 2 + log 2 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
    ring
  have hU := hu (by
    intro S _
    rw [hlog]
    by_cases hS : hit μ S < r * q
    · refine le_trans (measureReal_mono ?_) (measure_high (μ := μ) (S := S) hS.le hr0 hy.le)
      rintro ω ⟨_, t, ht, hT, hω⟩
      exact ⟨t, ht, hhi.trans (mul_le_mul_of_nonneg_right hT
        (by change 0 ≤ (Y - r) ^ 2 / (2 * Y); positivity)), hω⟩
    · have hempty : E S = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hS h.1
      rw [hempty, measureReal_empty]
      exact (exp_pos _).le)
  have hlow := measure_low (μ := μ) (S := O) (N := N) (a := A) hp he₁.le
  rw [show exp (-A) = exp (-a) / 2 by
    rw [hA, add_comm, neg_add, exp_add, exp_neg (log 2), exp_log (by norm_num), div_eq_mul_inv]]
    at hlow
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hlow hU))
  rintro ω ⟨t, ht, hT, hbad⟩
  let samples := Fin.take t ht ω
  rcases le_total (rrCoverage samples O) ((1 - η) * (t * q)) with h | h
  · exact .inl ⟨t, ht, hlo.trans (mul_le_mul_of_nonneg_right hT (by positivity)), h⟩
  · have hmem := select_mem (hO.symm.le.trans (card_le_card hxs)) samples
    refine .inr (Set.mem_iUnion₂.mpr ⟨_, hmem, hbad, t, ht, hT, ?_⟩)
    change g * (1 - η) * _ ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hg).trans
      (one_sub_pow_mul_le_greedy_rrCoverage samples hxs hO.le)

-- In the only nontrivial case k < r n. This pays for the extra log 2 in
-- the union bound, even if the optimum is almost the entire graph.
private theorem entropy_le {n k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hkn : k ≤ n) (h : (k : ℝ) < r * n) :
    (k : ℝ) * log (1 / r) ≤ log (2 * n.choose k) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hratio : 1 / r ≤ (n : ℝ) / k := by
    rw [div_le_div_iff₀ hr hk0, one_mul, mul_comm]
    exact h.le
  rw [← log_pow]
  exact log_le_log (by positivity) ((pow_le_pow_left₀ (by positivity) hratio _).trans
    ((Cslib.div_pow_le_choose hkn).trans (le_mul_of_one_le_left
      (Nat.cast_nonneg _) (by norm_num))))

omit [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)] in
private theorem enough_samples [Nonempty V] {P : Schedule} {q : ℝ} {ω : Fin N → Finset V}
    (hN : P.target ≤ N * q) (hl : P.lower xs k ω ≤ q) :
    P.target ≤ (min (P.length xs k ω) N : ℕ) * q := by
  by_cases h : N ≤ P.length xs k ω
  · rwa [min_eq_right h]
  rw [min_eq_left (le_of_not_ge h)]
  have hl0 : 0 < P.lower xs k ω := lt_of_lt_of_le (by positivity) (P.lower_ge xs k ω)
  exact (P.target_lt_required_mul _ hl0).le.trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

/-- Failure probability relative to any size-`k` comparator in the candidate list.
Assume `k ≤ n * hit μ S` for every size-`k` set `S`, as for RR sets with a uniform root,
and that the tape can supply the final target at the comparator's hit probability.
The bound covers the sample count chosen by IMM, including all records reused from the tests. -/
theorem measure_failure {O : Finset V} {ε ℓ : ℝ}
    (hxs : O ⊆ xs.toFinset) (he : 0 < ε) (hl : 0 ≤ ℓ)
    (hO : O.card = k)
    (hcard : ∀ S : Finset V, S.card = k → (k : ℝ) ≤ Fintype.card V * hit μ S) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    P.target ≤ N * hit μ O →
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | hit μ (P.seeds xs k ω) < (1 - exp (-1) - ε) * hit μ O} ≤
      exp (-(ℓ * log (2 * n))) := by
  intro n P hN
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : hit μ O = 0 := by simp [card_eq_zero.mp hO, hit]
    have hnonneg (S : Finset V) : 0 ≤ hit μ S := ENNReal.toReal_nonneg
    simp [hzero, not_lt.mpr (hnonneg _), (exp_pos _).le]
  have hx := hO.symm.le.trans (card_le_card hxs)
  have hkn := hO.symm.le.trans (card_le_univ O)
  let : Nonempty V := Fintype.card_pos_iff.mp (hk.trans_le hkn)
  let r := 1 - exp (-1) - ε
  let q := hit μ O
  let a := ℓ * log (2 * n)
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hq1 : q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [exp_pos (-1)]
  have hq : 1 / (n : ℝ) ≤ q := (div_le_iff₀' hn0).mpr
    ((show (1 : ℝ) ≤ k by exact_mod_cast hk).trans (hcard O hO))
  by_cases hsmall : (k : ℝ) < n * (r * q)
  · have hr := pos_of_mul_pos_left (pos_of_mul_pos_right (hk0.trans hsmall) hn0.le)
      (show 0 ≤ q from ENNReal.toReal_nonneg)
    have h : (k : ℝ) < r * n := by
      rw [mul_comm r]
      exact hsmall.trans_le (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hq1) hn0.le)
    have hlt : k < n := by
      exact_mod_cast h.trans_le (mul_le_of_le_one_left hn0.le hr1)
    have ha : 0 ≤ a := mul_nonneg hl (log_nonneg
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hk.trans_le hkn)))
    have hA := add_pos_of_pos_of_nonneg (log_pos (by norm_num : (1 : ℝ) < 2)) ha
    have hB := (entropy_le hk hr hkn h).trans (le_add_of_nonneg_right ha)
    have he' : ε ≤ 1 := by unfold r at hr; linarith [exp_pos (-1)]
    obtain ⟨hd, hd'⟩ := schedule_slack n k ℓ he he'
    -- A global maximizer need not be available to greedy on this candidate list.
    have hmem : O ∈ xs.toFinset.powersetCard k := mem_powersetCard.mpr ⟨hxs, hO⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image _ (hit μ) ⟨O, hmem⟩
    have hqS := hmax O hmem
    obtain ⟨hsub, hcardS⟩ := mem_powersetCard.mp hS
    have h₁ := measure_overestimate (N := N) (P := P) hx hk hlt ha (hq.trans hqS) hmax hd
      (hd'.trans (by norm_num)) rfl
    have h₂ := measure_bad_prefix (N := N) (μ := μ) (a := a)
      hsub hk hcardS rfl he (sub_pos.mp hr) rfl rfl hA hB
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans (le_of_eq (by change _ = exp (-a); ring))))
    intro ω hω
    rcases lt_or_ge (hit μ S) (P.lower xs k ω) with hbad | hgood
    · exact .inl hbad
    · have htarget := hN.trans (mul_le_mul_of_nonneg_left hqS (Nat.cast_nonneg N))
      exact .inr ⟨_, min_le_right _ _, enough_samples htarget hgood,
        lt_of_lt_of_le hω (mul_le_mul_of_nonneg_left hqS hr.le)⟩
  · have hempty : {ω : Fin N → Finset V | hit μ (P.seeds xs k ω) < r * q} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      exact hsmall ((hcard _ ((P.card_seeds xs k ω).trans (min_eq_left hx))).trans_lt
        (mul_lt_mul_of_pos_left (show hit μ (P.seeds xs k ω) < r * q from hω) hn0))
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le

end Cslib.GameTheory.Network.IMM
