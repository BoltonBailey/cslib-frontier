/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Analysis.Convex.SecantSlope
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete finite-support virtual valuations and constructive discrete ironing

Discrete finite-support priors `DiscretePrior m`, summation-by-parts discrete virtual valuations
([HartlineKarlin2007], Exercise 13.3, p. 360), constructive discrete Myerson ironing via the
upper concave envelope of the quantile revenue curve ([Myerson1981]), uniqueness, top-point
invariance (`IsDiscreteIronedVirtualValue.last_eq_and_lt`), and `DiscretePrior.ironedVirtualBid`.

## Main definitions

* `SingleParameter.DiscretePrior`, `SingleParameter.DiscretePrior.virtualValue`,
  `SingleParameter.DiscretePrior.envelopePayment`, `SingleParameter.DiscretePrior.IsDiscreteDSIC`,
  `SingleParameter.DiscretePrior.IsDiscreteIR`: discrete priors, virtual valuations, and discrete
  envelope payments.
* `SingleParameter.IsDiscreteIronedVirtualValue`,
  `SingleParameter.DiscretePrior.ironedVirtualValue`,
  `SingleParameter.DiscretePrior.ironedVirtualBid`: constructive discrete ironing and real-bid
  extension.

## Main results

* `SingleParameter.DiscretePrior.envelopePayment_isDiscreteDSIC_iff`,
  `SingleParameter.DiscretePrior.expectedEnvelopePayment_eq_expectedVirtualSurplus`,
  `SingleParameter.DiscretePrior.expectedPayment_le_expectedVirtualSurplus`: discrete revenue
  identity ([HartlineKarlin2007], Exercise 13.3).
* `SingleParameter.DiscretePrior.not_monotone_virtualWelfareMaximizer_of_gt`: discrete Lemma 13.12.
* `SingleParameter.DiscretePrior.isDiscreteIronedVirtualValue_ironedVirtualValue`,
  `SingleParameter.IsDiscreteIronedVirtualValue.eq_ironedVirtualValue`,
  `SingleParameter.IsDiscreteIronedVirtualValue.last_eq_and_lt`,
  `SingleParameter.IsDiscreteIronedVirtualValue.sum_virtualValue_mul_le`,
  `SingleParameter.IsDiscreteIronedVirtualValue.sum_virtualValue_mul_eq`: constructive discrete
  ironing, uniqueness, top-point invariance, ironing inequality, and pooling equality.
* `SingleParameter.DiscretePrior.ironedVirtualBid_neg_of_lt_val_zero`,
  `SingleParameter.DiscretePrior.monotone_ironedVirtualBid`: below-support bids are strictly
  negative and `ironedVirtualBid` is monotone on `ℝ`.

## References

* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
-/

open Set

public section

namespace Cslib.GameTheory.SingleParameter

/-- A finite-support discrete single-parameter prior on `m + 1` strictly ordered nonnegative
valuations `v₀ < v₁ < ⋯ < vₘ` with positive probabilities `fₖ > 0` summing to `1`
([HartlineKarlin2007], Exercise 13.3, p. 360). -/
structure DiscretePrior (m : ℕ) where
  /-- Ordered valuation grid `v₀ < v₁ < ⋯ < vₘ`. -/
  val : Fin (m + 1) → ℝ
  /-- Probability mass `fₖ = Pr[V = vₖ]` at each grid index. -/
  prob : Fin (m + 1) → ℝ
  /-- Grid valuations are strictly increasing. -/
  strictMono : StrictMono val
  /-- Every grid valuation is nonnegative (`0 ≤ v₀`). -/
  val_zero_nonneg : 0 ≤ val 0
  /-- Every grid valuation has positive probability. -/
  prob_pos : ∀ k, 0 < prob k
  /-- Total probability mass equals `1`. -/
  sum_prob : ∑ k, prob k = 1

namespace DiscretePrior

variable {m : ℕ} (D : DiscretePrior m)

theorem val_nonneg (k : Fin (m + 1)) : 0 ≤ D.val k :=
  D.val_zero_nonneg.trans (D.strictMono.monotone (Fin.zero_le k))

/-- **Discrete virtual valuation** ([HartlineKarlin2007], Exercise 13.3, p. 360):
`φ(vₖ) = vₖ − (vₖ₊₁ − vₖ) · (∑_{j > k} fⱼ) / fₖ` for `k < m`, and `φ(vₘ) = vₘ`. -/
@[expose] noncomputable def virtualValue (k : Fin (m + 1)) : ℝ :=
  if hk : k.val < m then
    D.val k - (D.val ⟨k.val + 1, Nat.succ_lt_succ hk⟩ - D.val k) *
      (∑ j with k < j, D.prob j) / D.prob k
  else
    D.val k

@[simp]
theorem virtualValue_castSucc (i : Fin m) :
    D.virtualValue i.castSucc =
      D.val i.castSucc - (D.val i.succ - D.val i.castSucc) *
        (∑ j with i.castSucc < j, D.prob j) / D.prob i.castSucc := by
  simp only [virtualValue, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rfl

@[simp]
theorem virtualValue_last : D.virtualValue (Fin.last m) = D.val (Fin.last m) := by
  simp only [virtualValue, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- Discrete envelope payment `pₖ = vₖ xₖ − ∑_{i < k} (v_{i+1} − v_i) x_i`. -/
@[expose] def envelopePayment (x : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  D.val k * x k -
    ∑ i : Fin m with i.succ ≤ k, (D.val i.succ - D.val i.castSucc) * x i.castSucc

/-- Dominant-strategy incentive compatibility on the discrete valuation grid `D.val`. -/
@[expose] def IsDiscreteDSIC (x p : Fin (m + 1) → ℝ) : Prop :=
  ∀ k l : Fin (m + 1), D.val k * x l - p l ≤ D.val k * x k - p k

/-- Individual rationality on the discrete valuation grid `D.val`. -/
@[expose] def IsDiscreteIR (x p : Fin (m + 1) → ℝ) : Prop :=
  ∀ k : Fin (m + 1), 0 ≤ D.val k * x k - p k

theorem IsDiscreteDSIC.monotone {x p : Fin (m + 1) → ℝ} (hdsic : D.IsDiscreteDSIC x p) :
    Monotone x := fun k l hkl => hkl.eq_or_lt.elim (· ▸ le_rfl) fun hlt => by
  by_contra hcon
  nlinarith [lt_of_not_ge hcon, hdsic k l, hdsic l k, D.strictMono hlt]

private theorem sum_filter_succ_le_succ {n : ℕ} (g : Fin n → ℝ) (r : Fin n) :
    (∑ j : Fin n with j.succ ≤ r.succ, g j) =
      g r + ∑ j : Fin n with j.succ ≤ r.castSucc, g j := by
  simp_rw [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff, Finset.filter_ge_eq_Iic,
    Finset.filter_gt_eq_Iio, ← Finset.insert_Iio]
  exact Finset.sum_insert Finset.notMem_Iio_self

private theorem filter_succ_le_zero {n : ℕ} :
    (Finset.univ.filter fun i : Fin n => i.succ ≤ (0 : Fin (n + 1))) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun i _ => not_le.2 i.succ_pos

private theorem envelopePayment_succ_sub (x : Fin (m + 1) → ℝ) (i : Fin m) :
    D.envelopePayment x i.succ - D.envelopePayment x i.castSucc =
      D.val i.succ * (x i.succ - x i.castSucc) := by
  simp only [envelopePayment, sum_filter_succ_le_succ]
  ring

/-- Every discrete DSIC, IR mechanism charges at most the discrete envelope payment. -/
theorem payment_le_envelopePayment {x p : Fin (m + 1) → ℝ} (hdsic : D.IsDiscreteDSIC x p)
    (hir : D.IsDiscreteIR x p) (k : Fin (m + 1)) :
    p k ≤ D.envelopePayment x k := by
  induction k using Fin.induction with
  | zero =>
    simp only [envelopePayment, filter_succ_le_zero, Finset.sum_empty, sub_zero]
    linarith [hir 0]
  | succ i ih => linarith [hdsic i.succ i.castSucc, D.envelopePayment_succ_sub x i]

private theorem le_of_step_le {n : ℕ} {f : Fin (n + 1) → ℝ} {a b : Fin (n + 1)} (hab : a ≤ b)
    (hstep : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → f i.castSucc ≤ f i.succ) :
    f a ≤ f b := by
  induction b using Fin.induction with
  | zero => exact (le_antisymm hab (Fin.zero_le a)) ▸ le_rfl
  | succ i ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have ha : a ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
      exact (ih ha fun j hj1 hj2 => hstep j hj1 (hj2.trans i.castSucc_le_succ)).trans
        (hstep i ha le_rfl)

/-- Pairing a grid allocation rule `x` with `D.envelopePayment x` is DSIC iff `x` is monotone. -/
theorem envelopePayment_isDiscreteDSIC_iff {x : Fin (m + 1) → ℝ} :
    D.IsDiscreteDSIC x (D.envelopePayment x) ↔ Monotone x := by
  refine ⟨IsDiscreteDSIC.monotone D, fun hx k l => ?_⟩
  set u : Fin (m + 1) → ℝ := fun j => D.val k * x j - D.envelopePayment x j
  have hstep : ∀ i : Fin m, u i.succ - u i.castSucc =
      (D.val k - D.val i.succ) * (x i.succ - x i.castSucc) := fun i => by
    have := D.envelopePayment_succ_sub x i
    dsimp only [u]
    linarith
  rcases le_total l k with hlk | hkl
  · refine le_of_step_le (f := u) hlk fun i _ hi => ?_
    linarith [hstep i, mul_nonneg (sub_nonneg.2 (D.strictMono.monotone hi))
      (sub_nonneg.2 (hx i.castSucc_le_succ))]
  · refine neg_le_neg_iff.1 (le_of_step_le (f := fun j => -u j) hkl fun i hi _ => ?_)
    linarith [hstep i, mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (D.strictMono (hi.trans_lt i.castSucc_lt_succ)).le)
      (sub_nonneg.2 (hx i.castSucc_le_succ))]

/-- With nonnegative allocations, the discrete envelope payment rule is individually rational. -/
theorem envelopePayment_isDiscreteIR {x : Fin (m + 1) → ℝ} (hx : ∀ k, 0 ≤ x k) :
    D.IsDiscreteIR x (D.envelopePayment x) := fun k => by
  simp only [envelopePayment]
  have hsum : 0 ≤ ∑ i : Fin m with i.succ ≤ k, (D.val i.succ - D.val i.castSucc) * x i.castSucc :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.2 (D.strictMono i.castSucc_lt_succ).le) (hx i.castSucc)
  linarith

/-- **Discrete revenue equals expected discrete virtual surplus** ([HartlineKarlin2007],
Exercise 13.3, p. 360). -/
theorem expectedEnvelopePayment_eq_expectedVirtualSurplus (x : Fin (m + 1) → ℝ) :
    ∑ k, D.prob k * D.envelopePayment x k = ∑ k, D.prob k * D.virtualValue k * x k := by
  have hsub : ∑ k, D.prob k * D.envelopePayment x k =
      (∑ k, D.prob k * D.val k * x k) -
        ∑ k : Fin (m + 1), ∑ i : Fin m with i.succ ≤ k,
          D.prob k * ((D.val i.succ - D.val i.castSucc) * x i.castSucc) := by
    sum_ring [envelopePayment]
  have hswap : (∑ k : Fin (m + 1), ∑ i : Fin m with i.succ ≤ k,
        D.prob k * ((D.val i.succ - D.val i.castSucc) * x i.castSucc)) =
      ∑ i : Fin m, (D.val i.succ - D.val i.castSucc) *
        (∑ k : Fin (m + 1) with i.castSucc < k, D.prob k) * x i.castSucc := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [show ∀ k : Fin (m + 1), i.succ ≤ k ↔ i.castSucc < k from fun _ => by fin_index,
      ← Finset.sum_filter, ← Finset.sum_mul]
    ring
  have hterm (i : Fin m) :
      D.prob i.castSucc * D.val i.castSucc * x i.castSucc -
        (D.val i.succ - D.val i.castSucc) * (∑ k with i.castSucc < k, D.prob k) * x i.castSucc =
      D.prob i.castSucc * D.virtualValue i.castSucc * x i.castSucc := by
    rw [virtualValue_castSucc]
    have := (D.prob_pos i.castSucc).ne'
    field_simp
  rw [hsub, hswap, Fin.sum_univ_castSucc (f := fun k => D.prob k * D.val k * x k),
    Fin.sum_univ_castSucc (f := fun k => D.prob k * D.virtualValue k * x k), virtualValue_last]
  simp_rw [← hterm]
  sum_ring

/-- Every discrete DSIC, IR mechanism has expected payment at most its expected discrete virtual
surplus. -/
theorem expectedPayment_le_expectedVirtualSurplus {x p : Fin (m + 1) → ℝ}
    (hdsic : D.IsDiscreteDSIC x p) (hir : D.IsDiscreteIR x p) :
    ∑ k, D.prob k * p k ≤ ∑ k, D.prob k * D.virtualValue k * x k := by
  rw [← D.expectedEnvelopePayment_eq_expectedVirtualSurplus x]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (D.payment_le_envelopePayment hdsic hir k) (D.prob_pos k).le

/-- **Discrete converse of Lemma 13.12** ([HartlineKarlin2007], p. 337): if `j < k` with
`φ(vₖ) < c₀ < φ(vⱼ)`, no `[0, 1]`-valued virtual-surplus maximizer is monotone. -/
theorem not_monotone_virtualWelfareMaximizer_of_gt {j k : Fin (m + 1)} (hjk : j < k)
    {c₀ : ℝ} (hk : D.virtualValue k < c₀) (hj : c₀ < D.virtualValue j)
    {x : Fin (m + 1) → ℝ}
    (hx01 : ∀ r, 0 ≤ x r ∧ x r ≤ 1)
    (hmax : ∀ r y, 0 ≤ y → y ≤ 1 →
      (D.virtualValue r - c₀) * y ≤ (D.virtualValue r - c₀) * x r) :
    ¬ Monotone x := by
  intro hmono
  have hxj : x j = 1 := by nlinarith [hmax j 1 zero_le_one le_rfl, (hx01 j).2]
  have hxk : x k = 0 := by nlinarith [hmax k 0 le_rfl zero_le_one, (hx01 k).1]
  linarith [hmono hjk.le]

private theorem sum_filter_last_le {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ j with Fin.last n ≤ j, g j) = g (Fin.last n) := by
  simpa only [Finset.filter_le_eq_Ici, show Fin.last n = ⊤ from rfl, Finset.Ici_top] using
    Finset.sum_singleton g (⊤ : Fin (n + 1))

private theorem sum_virtualValue_Ici (t : Fin (m + 1)) :
    (∑ j with t ≤ j, D.prob j * D.virtualValue j) =
      (∑ j with t ≤ j, D.prob j) * D.val t := by
  induction t using Fin.reverseInduction with
  | last => rw [sum_filter_last_le, sum_filter_last_le, D.virtualValue_last]
  | cast i ih =>
    have hIoi : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_Ici]
      fin_index
    simp_rw [Finset.filter_le_eq_Ici, ← Finset.insert_Ioi,
      Finset.sum_insert Finset.notMem_Ioi_self, hIoi, ← Finset.filter_le_eq_Ici, ih,
      virtualValue_castSucc, Finset.filter_lt_eq_Ioi, hIoi, ← Finset.filter_le_eq_Ici]
    have := (D.prob_pos i.castSucc).ne'
    field_simp
    ring

/-- Cumulative sum of `g` over the top `s` discrete types (`0 ≤ s ≤ m + 1`). -/
private def upperTail {m : ℕ} (g : Fin (m + 1) → ℝ) (s : Fin (m + 2)) : ℝ :=
  ∑ i : Fin s.val, g (Fin.rev ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ s.isLt)⟩)

private noncomputable abbrev upperTailRev (D : DiscretePrior m) : Fin (m + 2) → ℝ :=
  upperTail fun j => D.prob j * D.virtualValue j

@[local simp]
private theorem upperTail_zero {m : ℕ} (g : Fin (m + 1) → ℝ) : upperTail g 0 = 0 :=
  Finset.sum_empty

private theorem upperTail_last {m : ℕ} (g : Fin (m + 1) → ℝ) :
    upperTail g (Fin.last (m + 1)) = ∑ j, g j :=
  Equiv.sum_comp Fin.revPerm g

private theorem upperTail_succ {m : ℕ} (g : Fin (m + 1) → ℝ) (s : Fin (m + 1)) :
    upperTail g s.succ = upperTail g s.castSucc + g (Fin.rev s) :=
  Fin.sum_univ_castSucc _

private theorem upperTail_rev_succ {m : ℕ} (g : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    upperTail g (Fin.rev k).succ = ∑ j with k ≤ j, g j :=
  Finset.sum_nbij (fun i => Fin.rev ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have hi := i.isLt
      fin_index⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val (Fin.rev_injective h)))
    (fun j hj => ⟨⟨(Fin.rev j).val, by
      have hkj := (Finset.mem_filter.1 hj).2
      fin_index⟩, Finset.mem_univ _, by fin_index⟩)
    (fun _ _ => rfl)

private theorem upperTail_prob_strictMono : StrictMono (upperTail D.prob) :=
  Fin.strictMono_iff_lt_succ.2 fun s => by
    rw [upperTail_succ]
    linarith [D.prob_pos (Fin.rev s)]

/-- Affine majorants `(slope, intercept)` of the discrete quantile revenue curve. -/
private structure DiscreteAffineMajorant (D : DiscretePrior m) where
  slope : ℝ
  intercept : ℝ
  le : ∀ s : Fin (m + 2), D.upperTailRev s ≤ slope * upperTail D.prob s + intercept

/-- Upper concave envelope of the discrete quantile revenue curve on `Fin (m + 2)`. -/
private noncomputable def discreteRevenueEnvelope (s : Fin (m + 2)) : ℝ :=
  ⨅ p : DiscreteAffineMajorant D, p.slope * upperTail D.prob s + p.intercept

private theorem discreteAffineMajorant_nonempty : Nonempty (DiscreteAffineMajorant D) :=
  ⟨⟨0, Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ D.upperTailRev, fun s => by
    simpa only [zero_mul, zero_add] using Finset.le_sup' D.upperTailRev (Finset.mem_univ s)⟩⟩

private theorem discreteRevenueEnvelope_bddBelow (s : Fin (m + 2)) :
    BddBelow (range fun p : DiscreteAffineMajorant D =>
      p.slope * upperTail D.prob s + p.intercept) :=
  ⟨D.upperTailRev s, by
    rintro _ ⟨p, rfl⟩
    exact p.le s⟩

private theorem upperTail_le_envelope (s : Fin (m + 2)) :
    D.upperTailRev s ≤ D.discreteRevenueEnvelope s := by
  have : Nonempty (DiscreteAffineMajorant D) := D.discreteAffineMajorant_nonempty
  exact le_ciInf fun p => p.le s

private theorem discreteRevenueEnvelope_le (s : Fin (m + 2)) {a b : ℝ}
    (hL : ∀ r : Fin (m + 2), D.upperTailRev r ≤ a * upperTail D.prob r + b) :
    D.discreteRevenueEnvelope s ≤ a * upperTail D.prob s + b :=
  ciInf_le (D.discreteRevenueEnvelope_bddBelow s) ⟨a, b, hL⟩

private theorem discreteRevenueEnvelope_zero : D.discreteRevenueEnvelope 0 = 0 := by
  refine le_antisymm ?_ (by simpa [upperTailRev] using D.upperTail_le_envelope 0)
  set a : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun r : Fin (m + 1) =>
    D.upperTailRev r.succ / upperTail D.prob r.succ
  have hmaj : ∀ s : Fin (m + 2), D.upperTailRev s ≤ a * upperTail D.prob s + 0 :=
    Fin.cases (by simp [upperTailRev]) fun r => by
      have hpos : 0 < upperTail D.prob r.succ := by
        simpa using D.upperTail_prob_strictMono (Fin.succ_pos r)
      linarith [(div_le_iff₀ hpos).1 (Finset.le_sup' (f := fun j : Fin (m + 1) =>
        D.upperTailRev j.succ / upperTail D.prob j.succ) (Finset.mem_univ r))]
  simpa using D.discreteRevenueEnvelope_le 0 hmaj

private theorem discreteRevenueEnvelope_last :
    D.discreteRevenueEnvelope (Fin.last (m + 1)) = D.upperTailRev (Fin.last (m + 1)) := by
  refine le_antisymm ?_ (D.upperTail_le_envelope _)
  let q := upperTail D.prob
  let top := Fin.last (m + 1)
  set a : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun r : Fin (m + 1) =>
    (D.upperTailRev top - D.upperTailRev r.castSucc) / (q top - q r.castSucc)
  have hmaj : ∀ s : Fin (m + 2),
      D.upperTailRev s ≤ a * q s + (D.upperTailRev top - a * q top) :=
    Fin.lastCases (by linarith) fun r => by
      have hpos : 0 < q top - q r.castSucc :=
        sub_pos.2 (D.upperTail_prob_strictMono (Fin.castSucc_lt_last r))
      linarith [(le_div_iff₀ hpos).1 (Finset.inf'_le (f := fun j : Fin (m + 1) =>
        (D.upperTailRev top - D.upperTailRev j.castSucc) / (q top - q j.castSucc))
        (Finset.mem_univ r))]
  linarith [D.discreteRevenueEnvelope_le top hmaj]

private theorem discreteRevenueEnvelope_slope_anti {r₁ r₂ r₃ : Fin (m + 2)}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    (D.discreteRevenueEnvelope r₃ - D.discreteRevenueEnvelope r₂) /
        (upperTail D.prob r₃ - upperTail D.prob r₂) ≤
      (D.discreteRevenueEnvelope r₂ - D.discreteRevenueEnvelope r₁) /
        (upperTail D.prob r₂ - upperTail D.prob r₁) := by
  have : Nonempty (DiscreteAffineMajorant D) := D.discreteAffineMajorant_nonempty
  let q := upperTail D.prob
  let E := D.discreteRevenueEnvelope
  have hq12 : 0 < q r₂ - q r₁ := sub_pos.2 (D.upperTail_prob_strictMono h12)
  have hq23 : 0 < q r₃ - q r₂ := sub_pos.2 (D.upperTail_prob_strictMono h23)
  have hq13 : 0 < q r₃ - q r₁ := by linarith
  have hconc : (q r₃ - q r₂) * E r₁ + (q r₂ - q r₁) * E r₃ ≤ E r₂ * (q r₃ - q r₁) :=
    (div_le_iff₀ hq13).1 (le_ciInf fun p => (div_le_iff₀ hq13).2 (by
      have h1 : E r₁ ≤ p.slope * q r₁ + p.intercept :=
        ciInf_le (D.discreteRevenueEnvelope_bddBelow r₁) p
      have h3 : E r₃ ≤ p.slope * q r₃ + p.intercept :=
        ciInf_le (D.discreteRevenueEnvelope_bddBelow r₃) p
      nlinarith))
  rw [div_le_div_iff₀ hq23 hq12]
  nlinarith

private theorem discreteRevenueEnvelope_eq_chord_of_lt (s : Fin m)
    (hlt : D.upperTailRev s.succ.castSucc < D.discreteRevenueEnvelope s.succ.castSucc) :
    (D.discreteRevenueEnvelope s.succ.succ - D.discreteRevenueEnvelope s.succ.castSucc) /
        (upperTail D.prob s.succ.succ - upperTail D.prob s.succ.castSucc) =
      (D.discreteRevenueEnvelope s.succ.castSucc - D.discreteRevenueEnvelope s.castSucc.castSucc) /
        (upperTail D.prob s.succ.castSucc - upperTail D.prob s.castSucc.castSucc) := by
  let q := upperTail D.prob
  let E := D.discreteRevenueEnvelope
  set a : Fin (m + 2) := s.castSucc.castSucc
  set mid : Fin (m + 2) := s.succ.castSucc
  set b : Fin (m + 2) := s.succ.succ
  have ham : a < mid := by fin_index [a, mid]
  have hmb : mid < b := by fin_index [mid, b]
  have hqab : 0 < q b - q a := sub_pos.2 (D.upperTail_prob_strictMono (ham.trans hmb))
  have hqam : 0 < q mid - q a := sub_pos.2 (D.upperTail_prob_strictMono ham)
  have hqmb : 0 < q b - q mid := sub_pos.2 (D.upperTail_prob_strictMono hmb)
  set sl : ℝ := (E b - E a) / (q b - q a)
  set d : ℝ := max 0 (D.upperTailRev mid - (E a + sl * (q mid - q a)))
  have hlin (r : Fin (m + 2)) :
      sl * q r + (E a - sl * q a + d) = E a + sl * (q r - q a) + d := by ring
  have hmaj : ∀ r : Fin (m + 2), D.upperTailRev r ≤ sl * q r + (E a - sl * q a + d) := fun r => by
    rw [hlin]
    by_cases hrmid : r = mid
    · rw [hrmid]
      linarith [le_max_right 0 (D.upperTailRev mid - (E a + sl * (q mid - q a)))]
    · have hout : r ≤ a ∨ b ≤ r := by fin_index [a, mid, b]
      have hsec := le_secant_outside_of_slope_anti (D.upperTail_prob_strictMono.strictMonoOn univ)
        (fun _ _ _ _ _ _ huv hvw => D.discreteRevenueEnvelope_slope_anti huv hvw)
        trivial trivial trivial (ham.trans hmb) hout
      linarith [D.upperTail_le_envelope r,
        le_max_left 0 (D.upperTailRev mid - (E a + sl * (q mid - q a)))]
  have hmid_le : E mid ≤ E a + sl * (q mid - q a) + d :=
    (D.discreteRevenueEnvelope_le mid hmaj).trans_eq (hlin mid)
  have hmid_eq : E mid ≤ E a + sl * (q mid - q a) := by
    rcases max_choice 0 (D.upperTailRev mid - (E a + sl * (q mid - q a))) with hd | hd <;> linarith
  refine le_antisymm (D.discreteRevenueEnvelope_slope_anti ham hmb) ?_
  have hba : sl * (q b - q a) = E b - E a := div_mul_cancel₀ _ hqab.ne'
  have h1 : (E mid - E a) / (q mid - q a) ≤ sl := (div_le_iff₀ hqam).2 (by linarith)
  have h2 : sl ≤ (E b - E mid) / (q b - q mid) := (le_div_iff₀ hqmb).2 (by nlinarith)
  exact h1.trans h2

/-- **Constructive discrete Myerson ironed virtual valuation** ([Myerson1981];
[HartlineKarlin2007], Exercise 13.3, p. 360). -/
noncomputable def ironedVirtualValue (k : Fin (m + 1)) : ℝ :=
  (D.discreteRevenueEnvelope (Fin.rev k).succ -
    D.discreteRevenueEnvelope (Fin.rev k).castSucc) / D.prob k

private theorem sum_ironedVirtualValue_upperTail (s : Fin (m + 2)) :
    upperTail (fun j => D.prob j * D.ironedVirtualValue j) s = D.discreteRevenueEnvelope s := by
  induction s using Fin.inductionOn with
  | zero => rw [upperTail_zero, D.discreteRevenueEnvelope_zero]
  | succ s ih =>
    rw [upperTail_succ, ih, ironedVirtualValue, Fin.rev_rev,
      mul_div_cancel₀ _ (D.prob_pos (Fin.rev s)).ne']
    ring

private theorem ironedVirtualValue_eq_slope (k : Fin (m + 1)) :
    D.ironedVirtualValue k =
      (D.discreteRevenueEnvelope (Fin.rev k).succ -
        D.discreteRevenueEnvelope (Fin.rev k).castSucc) /
      (upperTail D.prob (Fin.rev k).succ - upperTail D.prob (Fin.rev k).castSucc) := by
  rw [ironedVirtualValue, upperTail_succ, add_sub_cancel_left, Fin.rev_rev]

end DiscretePrior

/-- `φBar` is a **discrete ironed virtual valuation** for `D : DiscretePrior m`: monotone,
dominating upper-tail virtual surplus sums with equal full sum, and flat across adjacent pooled
types whenever tail slack is strict. -/
structure IsDiscreteIronedVirtualValue {m : ℕ} (D : DiscretePrior m)
    (φBar : Fin (m + 1) → ℝ) : Prop where
  /-- Monotonicity of the ironed virtual valuation across the grid. -/
  monotone : Monotone φBar
  /-- Upper-tail dominance at every grid point. -/
  tail_le : ∀ k : Fin (m + 1),
    ∑ j with k ≤ j, D.prob j * D.virtualValue j ≤ ∑ j with k ≤ j, D.prob j * φBar j
  /-- Total expectation preservation across `Fin (m + 1)`. -/
  sum_eq : ∑ j, D.prob j * D.virtualValue j = ∑ j, D.prob j * φBar j
  /-- Pooling flatness across adjacent types whenever cumulative tail slack is positive. -/
  eq_of_lt : ∀ i : Fin m,
    ∑ j with i.succ ≤ j, D.prob j * D.virtualValue j <
      ∑ j with i.succ ≤ j, D.prob j * φBar j →
        φBar i.castSucc = φBar i.succ

namespace IsDiscreteIronedVirtualValue

variable {m : ℕ} {D : DiscretePrior m} {φBar : Fin (m + 1) → ℝ}

private theorem sum_ironed_sub_virtualValue_mul (hφ : IsDiscreteIronedVirtualValue D φBar)
    (x : Fin (m + 1) → ℝ) :
    (∑ j, D.prob j * φBar j * x j) - (∑ j, D.prob j * D.virtualValue j * x j) =
      ∑ i : Fin m, (x i.succ - x i.castSucc) *
        ((∑ j with i.succ ≤ j, D.prob j * φBar j) -
          ∑ j with i.succ ≤ j, D.prob j * D.virtualValue j) := by
  have hrew : (∑ j, D.prob j * φBar j * x j) - (∑ j, D.prob j * D.virtualValue j * x j) =
      ∑ j, (D.prob j * φBar j - D.prob j * D.virtualValue j) * x j := by
    sum_ring
  have hab := Fin.sum_univ_smul_by_parts_tail
    (fun j => D.prob j * φBar j - D.prob j * D.virtualValue j) x
  simp only [smul_eq_mul] at hab
  rw [hrew, hab, Finset.sum_sub_distrib, hφ.sum_eq, sub_self, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [← Finset.filter_le_eq_Ici, Finset.sum_sub_distrib, mul_comm]

/-- **Discrete Myerson ironing inequality.** -/
theorem sum_virtualValue_mul_le (hφ : IsDiscreteIronedVirtualValue D φBar)
    {x : Fin (m + 1) → ℝ} (hx : Monotone x) :
    ∑ j, D.prob j * D.virtualValue j * x j ≤ ∑ j, D.prob j * φBar j * x j := by
  rw [← sub_nonneg, hφ.sum_ironed_sub_virtualValue_mul]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.2 (hx i.castSucc_le_succ)) (sub_nonneg.2 (hφ.tail_le i.succ))

/-- **Discrete pooling equality.** -/
theorem sum_virtualValue_mul_eq (hφ : IsDiscreteIronedVirtualValue D φBar)
    {x : Fin (m + 1) → ℝ}
    (hpool : ∀ i : Fin m, φBar i.castSucc = φBar i.succ → x i.castSucc = x i.succ) :
    ∑ j, D.prob j * D.virtualValue j * x j = ∑ j, D.prob j * φBar j * x j := by
  symm
  rw [← sub_eq_zero, hφ.sum_ironed_sub_virtualValue_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (hφ.tail_le i.succ).eq_or_lt with heq | hlt
  · rw [heq, sub_self, mul_zero]
  · rw [hpool i (hφ.eq_of_lt i hlt), sub_self, zero_mul]

end IsDiscreteIronedVirtualValue

/-- **Constructive discrete Myerson ironing theorem** ([Myerson1981]; [HartlineKarlin2007],
Exercise 13.3, p. 360). -/
theorem DiscretePrior.isDiscreteIronedVirtualValue_ironedVirtualValue {m : ℕ}
    (D : DiscretePrior m) : IsDiscreteIronedVirtualValue D D.ironedVirtualValue where
  monotone := Fin.monotone_iff_le_succ.2 fun i => by
    have hmid : (Fin.rev i).castSucc.succ = (Fin.rev i).succ.castSucc := by fin_index
    rw [D.ironedVirtualValue_eq_slope i.castSucc, D.ironedVirtualValue_eq_slope i.succ,
      Fin.rev_castSucc, Fin.rev_succ, hmid]
    exact D.discreteRevenueEnvelope_slope_anti (by fin_index) (by fin_index)
  tail_le k := by
    rw [← upperTail_rev_succ, ← upperTail_rev_succ, D.sum_ironedVirtualValue_upperTail]
    exact D.upperTail_le_envelope _
  sum_eq := (upperTail_last _).symm.trans <| D.discreteRevenueEnvelope_last.symm.trans <|
    (D.sum_ironedVirtualValue_upperTail _).symm.trans (upperTail_last _)
  eq_of_lt i hlt := by
    have hmid : (Fin.rev i).castSucc.succ = (Fin.rev i).succ.castSucc := by fin_index
    rw [← upperTail_rev_succ, ← upperTail_rev_succ, D.sum_ironedVirtualValue_upperTail,
      Fin.rev_succ, hmid] at hlt
    rw [D.ironedVirtualValue_eq_slope i.castSucc, D.ironedVirtualValue_eq_slope i.succ,
      Fin.rev_castSucc, Fin.rev_succ, hmid]
    exact D.discreteRevenueEnvelope_eq_chord_of_lt (Fin.rev i) hlt

/-- **Uniqueness of discrete ironed virtual valuations.** -/
theorem IsDiscreteIronedVirtualValue.eq_ironedVirtualValue {m : ℕ} {D : DiscretePrior m}
    {φBar : Fin (m + 1) → ℝ} (hφ : IsDiscreteIronedVirtualValue D φBar) :
    φBar = D.ironedVirtualValue := by
  set φ₀ := D.ironedVirtualValue
  have h₀ := D.isDiscreteIronedVirtualValue_ironedVirtualValue
  have h1 := (hφ.sum_virtualValue_mul_eq fun _ h => h) ▸ h₀.sum_virtualValue_mul_le hφ.monotone
  have h2 := (h₀.sum_virtualValue_mul_eq fun _ h => h) ▸ hφ.sum_virtualValue_mul_le h₀.monotone
  have hsum0 : ∑ j, D.prob j * (φBar j - φ₀ j) ^ 2 = 0 :=
    le_antisymm (by
      linarith [show ∑ j, D.prob j * (φBar j - φ₀ j) ^ 2 =
          (∑ j, D.prob j * φBar j * φBar j - ∑ j, D.prob j * φ₀ j * φBar j) +
            (∑ j, D.prob j * φ₀ j * φ₀ j - ∑ j, D.prob j * φBar j * φ₀ j) by sum_ring])
      (Finset.sum_nonneg fun j _ => mul_nonneg (D.prob_pos j).le (sq_nonneg _))
  ext k
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (D.prob_pos j).le (sq_nonneg (φBar j - φ₀ j))).1 hsum0 k (Finset.mem_univ k)
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hterm).resolve_left (D.prob_pos k).ne'))

/-- **Top support point invariance under discrete ironing** ([HartlineKarlin2007],
Exercise 13.4, p. 360): `φBar (Fin.last m) = D.val (Fin.last m)` and `φBar k < D.val (Fin.last m)`
for all `k < Fin.last m`. -/
theorem IsDiscreteIronedVirtualValue.last_eq_and_lt {m : ℕ} {D : DiscretePrior m}
    {φBar : Fin (m + 1) → ℝ} (hφ : IsDiscreteIronedVirtualValue D φBar) :
    φBar (Fin.last m) = D.val (Fin.last m) ∧ ∀ k < Fin.last m, φBar k < D.val (Fin.last m) := by
  have htail := hφ.tail_le (Fin.last m)
  rw [DiscretePrior.sum_filter_last_le, DiscretePrior.sum_filter_last_le,
    D.virtualValue_last] at htail
  have hlast_ge : D.val (Fin.last m) ≤ φBar (Fin.last m) :=
    le_of_mul_le_mul_left htail (D.prob_pos _)
  set S : Finset (Fin (m + 1)) := Finset.univ.filter fun k => φBar k = φBar (Fin.last m)
  have hSne : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  set t : Fin (m + 1) := S.min' hSne
  have ht_eq : φBar t = φBar (Fin.last m) := (Finset.mem_filter.1 (S.min'_mem hSne)).2
  have htail_eq : ∑ j with t ≤ j, D.prob j * D.virtualValue j =
      ∑ j with t ≤ j, D.prob j * φBar j := by
    refine le_antisymm (hφ.tail_le t) (le_of_not_gt fun hlt => ?_)
    by_cases ht0 : t = 0
    · rw [ht0, Finset.filter_true_of_mem fun j _ => Fin.zero_le j] at hlt
      linarith [hφ.sum_eq]
    · set i : Fin m := t.pred ht0
      have hi_succ : i.succ = t := Fin.succ_pred t ht0
      have hpool : φBar i.castSucc = φBar (Fin.last m) :=
        (hφ.eq_of_lt i (hi_succ ▸ hlt)).trans (hi_succ ▸ ht_eq)
      exact not_lt.2 (S.min'_le i.castSucc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpool⟩))
        (show i.castSucc < t from hi_succ ▸ i.castSucc_lt_succ)
  have hsum_phi : ∑ j with t ≤ j, D.prob j * φBar j =
      (∑ j with t ≤ j, D.prob j) * φBar (Fin.last m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by
      rw [le_antisymm (hφ.monotone (Fin.le_last j))
        (ht_eq ▸ hφ.monotone (Finset.mem_filter.1 hj).2)]
  have hprob_pos : 0 < ∑ j with t ≤ j, D.prob j :=
    Finset.sum_pos (fun j _ => D.prob_pos j) ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  rw [D.sum_virtualValue_Ici, hsum_phi] at htail_eq
  have hphi_val_t : φBar (Fin.last m) = D.val t := (mul_left_cancel₀ hprob_pos.ne' htail_eq).symm
  have ht_last : t = Fin.last m :=
    le_antisymm (Fin.le_last t) (D.strictMono.le_iff_le.1 (hlast_ge.trans_eq hphi_val_t))
  refine ⟨hphi_val_t.trans (congrArg D.val ht_last), fun k hk => ?_⟩
  rw [← ht_last, ← hphi_val_t]
  exact lt_of_le_of_ne (hφ.monotone hk.le) fun heq =>
    not_lt.2 (S.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩))
      (show k < t from ht_last ▸ hk)

namespace DiscretePrior

variable {m : ℕ} (D : DiscretePrior m)

/-- Real-bid extension of `D.ironedVirtualValue` to all `z : ℝ`:
* above support (`D.val (Fin.last m) < z`): returns `z` (matching the `ε → 0⁺` top-point limit);
* inside support (`D.val 0 ≤ z ≤ D.val (Fin.last m)`): right-continuous step function returning
  `D.ironedVirtualValue k` for the largest support index `k` with `D.val k ≤ z`;
* below support (`z < D.val 0`): returns `min (D.ironedVirtualValue 0 - 1) (z - D.val 0)`, which
  is monotone on `ℝ`, strictly below `D.ironedVirtualValue 0`, and strictly negative for all
  `z < D.val 0` (rejecting below-support bids at a `0` reserve). -/
@[expose] noncomputable def ironedVirtualBid (z : ℝ) : ℝ :=
  if D.val (Fin.last m) < z then z
  else if h0 : D.val 0 ≤ z then
    let idx := Finset.univ.filter fun k : Fin (m + 1) => D.val k ≤ z
    D.ironedVirtualValue (idx.max' ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩)
  else min (D.ironedVirtualValue 0 - 1) (z - D.val 0)

/-- At each discrete support value `D.val k`, `D.ironedVirtualBid` agrees with
`D.ironedVirtualValue k`. -/
theorem ironedVirtualBid_val (k : Fin (m + 1)) :
    D.ironedVirtualBid (D.val k) = D.ironedVirtualValue k := by
  simp only [ironedVirtualBid, not_lt.2 (D.strictMono.monotone (Fin.le_last k)), ↓reduceIte,
    D.strictMono.monotone (Fin.zero_le k), ↓reduceDIte]
  let idx := Finset.univ.filter fun j : Fin (m + 1) => D.val j ≤ D.val k
  exact congrArg D.ironedVirtualValue (le_antisymm
    (Finset.max'_le idx _ _ fun j hj => D.strictMono.le_iff_le.1 (Finset.mem_filter.1 hj).2)
    (Finset.le_max' idx k (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩)))

/-- At the top support value `D.val (Fin.last m)`, `D.ironedVirtualBid` is the identity. -/
theorem ironedVirtualBid_last : D.ironedVirtualBid (D.val (Fin.last m)) = D.val (Fin.last m) :=
  (D.ironedVirtualBid_val _).trans
    (D.isDiscreteIronedVirtualValue_ironedVirtualValue).last_eq_and_lt.1

/-- Any bid strictly below `D.val (Fin.last m)` has ironed virtual bid strictly below
`D.val (Fin.last m)`. -/
theorem ironedVirtualBid_lt_last_of_lt {z : ℝ} (hz : z < D.val (Fin.last m)) :
    D.ironedVirtualBid z < D.val (Fin.last m) := by
  have his := D.isDiscreteIronedVirtualValue_ironedVirtualValue
  have htop := his.last_eq_and_lt
  simp only [ironedVirtualBid, not_lt.2 hz.le, ↓reduceIte]
  split_ifs with h0
  · set idx := Finset.univ.filter fun k : Fin (m + 1) => D.val k ≤ z
    set k := idx.max' ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
    exact htop.2 k (lt_of_le_of_ne (Fin.le_last k) fun heq =>
      not_lt.2 (heq ▸ (Finset.mem_filter.1 (Finset.max'_mem idx _)).2) hz)
  · linarith [htop.1 ▸ his.monotone (Fin.zero_le _),
      min_le_left (D.ironedVirtualValue 0 - 1) (z - D.val 0)]

/-- A bid reaches `D.val (Fin.last m)` iff its ironed virtual bid reaches `D.val (Fin.last m)`. -/
theorem ironedVirtualBid_ge_last_iff {z : ℝ} :
    D.val (Fin.last m) ≤ D.ironedVirtualBid z ↔ D.val (Fin.last m) ≤ z :=
  ⟨fun h => by_contra fun hlt => not_le.2 (D.ironedVirtualBid_lt_last_of_lt (not_le.1 hlt)) h,
    fun h => h.eq_or_lt.elim (fun heq => by rw [← heq, D.ironedVirtualBid_last])
      fun hlt => by simp [ironedVirtualBid, hlt, hlt.le]⟩

/-- A bid strictly exceeds `D.val (Fin.last m)` iff its ironed virtual bid does. -/
theorem ironedVirtualBid_gt_last_iff {z : ℝ} :
    D.val (Fin.last m) < D.ironedVirtualBid z ↔ D.val (Fin.last m) < z :=
  ⟨fun h => by_contra fun hnot => not_le.2 h ((not_lt.1 hnot).eq_or_lt.elim
      (fun heq => by rw [heq, D.ironedVirtualBid_last]) fun hlt =>
      (D.ironedVirtualBid_lt_last_of_lt hlt).le),
    fun h => by simp [ironedVirtualBid, h]⟩

/-- Every bid strictly below the minimum support value `D.val 0` has strictly negative ironed
virtual bid, so below-support bids never clear a `0` reserve. -/
theorem ironedVirtualBid_neg_of_lt_val_zero {z : ℝ} (hz : z < D.val 0) :
    D.ironedVirtualBid z < 0 := by
  have hlast : ¬ D.val (Fin.last m) < z :=
    not_lt.2 (hz.le.trans (D.strictMono.monotone (Fin.zero_le _)))
  simp only [ironedVirtualBid, hlast, ↓reduceIte, not_le.2 hz, ↓reduceDIte]
  exact (min_le_right _ _).trans_lt (sub_neg.2 hz)

/-- `D.ironedVirtualBid` is monotone on all real bids `ℝ`. -/
theorem monotone_ironedVirtualBid : Monotone D.ironedVirtualBid := by
  intro z₁ z₂ hle
  have his := D.isDiscreteIronedVirtualValue_ironedVirtualValue
  by_cases h1 : D.val (Fin.last m) < z₁
  · have h2 : D.val (Fin.last m) < z₂ := h1.trans_le hle
    simp only [ironedVirtualBid, h1, h2, ↓reduceIte]
    exact hle
  · by_cases h2 : D.val (Fin.last m) < z₂
    · have hle1 : D.ironedVirtualBid z₁ ≤ D.val (Fin.last m) :=
        (not_lt.1 h1).eq_or_lt.elim (fun heq => by rw [heq, D.ironedVirtualBid_last])
          fun hlt => (D.ironedVirtualBid_lt_last_of_lt hlt).le
      simp only [ironedVirtualBid, h2, ↓reduceIte]
      exact hle1.trans h2.le
    · simp only [ironedVirtualBid, h1, h2, ↓reduceIte]
      split_ifs with hz₁ hz₂
      · refine his.monotone (Finset.max'_subset _ fun k hk =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans hle⟩)
      · exact absurd (hz₁.trans hle) hz₂
      · exact ((min_le_left _ _).trans (by linarith)).trans (his.monotone (Fin.zero_le _))
      · exact min_le_min_left _ (sub_le_sub_right hle _)

end DiscretePrior

end Cslib.GameTheory.SingleParameter
