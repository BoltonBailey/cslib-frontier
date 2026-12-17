/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseReachability
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogRatio
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import CslibFrontier.Probability.Freedman
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous prefix bounds for reverse reachable samples

We apply Ville's maximal inequality to the hit count of a fixed seed set. Keeping the
exact one-step Bernoulli exponential moment permits both upper and lower boundaries.
`measure_rrCoverage_ville` only requires that the chosen normalizer dominate this moment.
`measure_low` and `measure_high` specialize the tilt for the two tails.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Cslib.Probability.PMF Finset MeasureTheory Real
open scoped ENNReal

/-- Probability that one RR draw from `μ` meets the seed set `S`. -/
@[expose] noncomputable def hit {V : Type*} [DecidableEq V] (μ : PMF (Finset V))
    (S : Finset V) : ℝ :=
  (μ.toOuterMeasure {R | (S ∩ R).Nonempty}).toReal

private theorem normalizer_pos {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (s : ℝ) :
    0 < 1 + v * (exp s - 1) := by
  rcases hv.eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_pos h (exp_pos s)]

/-- A single boundary crossing bound for all prefixes of the same independent RR draws.
For positive `s`, `v` bounds the hit probability above. For negative `s` it bounds it below. -/
theorem measure_rrCoverage_ville {V : Type*} [Finite V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (μ : PMF (Finset V)) (S : Finset V) {N : ℕ} {s v a : ℝ}
    (hp : (hit μ S - v) * (exp s - 1) ≤ 0) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ (t : ℕ) (ht : t ≤ N), a ≤ s * rrCoverage (Fin.take t ht ω) S -
        t * log (1 + v * (exp s - 1))} ≤ exp (-a) := by
  let := Fintype.ofFinite V
  let z := 1 + v * (exp s - 1)
  have hz : 0 < z := by
    have h := normalizer_pos (v := hit μ S)
      ENNReal.toReal_nonneg (toOuterMeasure_toReal_le_one μ _) s
    unfold z
    linarith only [h, hp]
  let X := fun (t : ℕ) (ω : Fin t → Finset V) => s * rrCoverage ω S - t * log z
  let Z := fun (t : ℕ) (ω : Fin t → Finset V) => ENNReal.ofReal (exp (X t ω))
  let step := fun (t : ℕ) (_ : Fin t → Finset V) => μ
  have hsuper (t : ℕ) (_ : t < N) (ω : Fin t → Finset V)
      (_ : ω ∈ (seqProcess step t).support) :
      ∑' R, μ R * Z (t + 1) (Fin.snoc ω R) ≤ Z t ω := by
    have hits (R : Finset V) :
        rrCoverage (Fin.snoc (α := fun _ => Finset V) ω R) S =
          rrCoverage ω S + if (S ∩ R).Nonempty then 1 else 0 := by
      simp only [rrCoverage_eq_card_filter, natCast_card_filter, Fin.sum_univ_castSucc,
        Fin.snoc_last, Fin.snoc_castSucc]
    rw [tsum_fintype]
    dsimp only [Z]
    ennreal_to_real
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [sum_mul]
    calc
      _ = ∑ R, ((μ R).toReal + ((μ R).toReal * if (S ∩ R).Nonempty then 1 else 0) *
          (exp s - 1)) * exp (X t ω) := by
        refine sum_congr rfl fun R _ => ?_
        have hx : X (t + 1) (Fin.snoc ω R) + log z =
            X t ω + s * (if (S ∩ R).Nonempty then 1 else 0) := by
          dsimp only [X]
          rw [hits, Nat.cast_add, Nat.cast_one]
          ring
        rw [mul_assoc, ← exp_log hz, ← exp_add, hx, exp_add]
        split_ifs <;> simp only [mul_one, mul_zero, exp_zero] <;> ring
      _ ≤ exp (X t ω) * z := by
        rw [← sum_mul, sum_add_distrib, sum_toReal, ← sum_mul, mul_comm _ z]
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        rw [hit, toOuterMeasure_toReal_eq_sum_ite] at hp
        simp only [Set.mem_ofPred_eq] at hp
        dsimp only [z]
        linarith only [hp]
  have hville := seqProcess_ville_le step Z N hsuper (ENNReal.ofReal (exp a))
  have hseq : seqProcess step N = pi (fun _ : Fin N => μ) := by
    ext ω
    rw [seqProcess_apply, pi_apply]
  have hzero : Z 0 Fin.elim0 = 1 := by simp [Z, X, rrCoverage_eq_card_filter]
  rw [hseq, hzero] at hville
  have hiff (t : ℕ) (ω : Fin t → Finset V) :
      ENNReal.ofReal (exp a) ≤ Z t ω ↔ a ≤ X t ω :=
    (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).trans exp_le_exp
  simp only [hiff] at hville
  ennreal_to_real at hville
  rw [← le_div_iff₀ (exp_pos _), one_div, ← exp_neg] at hville
  rw [measureReal_def, ← toMeasure_pi,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet]
  exact hville

variable {V : Type*} [Finite V] [DecidableEq V]
  [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {μ : PMF (Finset V)} {S : Finset V} {N : ℕ}

/-- A fixed comparator with hit probability `q` rarely falls below its prescribed fraction
at any sufficiently long prefix. -/
theorem measure_low {q η a : ℝ}
    (hq : hit μ S = q) (he : 0 ≤ η) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ (t : ℕ) (ht : t ≤ N), a ≤ t * q * (η ^ 2 / 2) ∧
        rrCoverage (Fin.take t ht ω) S ≤ (1 - η) * (t * q)} ≤ exp (-a) := by
  have hq0 : 0 ≤ q := hq ▸ ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := hq ▸ toOuterMeasure_toReal_le_one μ _
  refine le_trans (measureReal_mono ?_)
    (measure_rrCoverage_ville μ S (s := -η) (v := q) (by rw [hq, sub_self, zero_mul]))
  rintro ω ⟨t, ht, ha, hω⟩
  have hl : log (1 + q * (exp (-η) - 1)) ≤ q * (-η + η ^ 2 / 2) := by
    refine (log_le_sub_one_of_pos (normalizer_pos hq0 hq1 _)).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (by linarith [exp_neg_le_one_sub_add_sq_div_two he]) hq0
  refine ⟨t, ht, ha.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left hω he]

/-- A fixed competitor with hit probability at most `r * q` rarely reaches the larger
fraction `Y * q` at any sufficiently long prefix. -/
theorem measure_high {q r Y a : ℝ}
    (hp : hit μ S ≤ r * q)
    (hr : 0 < r) (hy : r ≤ Y) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ (t : ℕ) (ht : t ≤ N), a ≤ t * q * ((Y - r) ^ 2 / (2 * Y)) ∧
        Y * (t * q) ≤ rrCoverage (Fin.take t ht ω) S} ≤ exp (-a) := by
  have hY := hr.trans_le hy
  have hs : 0 ≤ log (Y / r) := log_nonneg ((one_le_div hr).mpr hy)
  have hm : 0 ≤ r * q := ENNReal.toReal_nonneg.trans hp
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right hm hr
  have hs' := sub_nonneg.mpr (one_le_exp hs)
  refine le_trans (measureReal_mono ?_)
    (measure_rrCoverage_ville μ S (s := log (Y / r)) (v := r * q)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hs'))
  rintro ω ⟨t, ht, ha, hω⟩
  have hl : log (1 + r * q * (exp (log (Y / r)) - 1)) ≤ q * (Y - r) := by
    have hz := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hm hs')
    refine (log_le_sub_one_of_pos hz).trans_eq ?_
    rw [exp_log (by positivity : 0 < Y / r)]
    field_simp
    ring
  have hkl : (Y - r) ^ 2 / (2 * Y) ≤ Y * log (Y / r) - (Y - r) := by
    calc
      _ ≤ (Y - r) ^ 2 / (Y + r) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left
          (ForMathlib.Real.two_mul_sub_le_mul_log_div hr hy) hY.le]
  refine ⟨t, ht, ha.trans ((mul_le_mul_of_nonneg_left hkl (by positivity)).trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left hω hs]

end Cslib.GameTheory.Network.IMM
