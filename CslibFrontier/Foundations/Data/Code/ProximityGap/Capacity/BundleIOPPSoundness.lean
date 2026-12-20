/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity-Regime Round-by-Round Soundness for Bundle-Preserving FRI, STIR, and WHIR

Unconditional algebraic pullback, out-of-domain unique list-collapse, multipoint quotient, degree
correction, and zero-overhead multi-constraint multilinear sumcheck theorems for capacity-regime
Folded Reed–Solomon IOPPs, building directly on
`CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity` and
`CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding`
[BenSassonBentovHoreshRiabzev2018], [BenSassonChiesaSpooner2016],
[BenSassonCarmonIshaiKoppartySaraf2020].

## Main definitions

* `Cslib.Code.Capacity.bundleLift`: `m`-ary polynomial lift
  `∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)`.
* `Cslib.Code.Capacity.friTreeWeight`: inductive fold-consistency weight `μ^{(r)}` along an
  `r`-round `m`-ary FRI transcript.
* `Cslib.Code.Capacity.mleEval`, `Cslib.Code.Capacity.mleEvalLinear`: multilinear extension
  evaluation functional on univariate polynomials `F[X]`.

## Main results

* `Cslib.Code.Capacity.bundleLift_mem_degreeLT`,
  `Cslib.Code.Capacity.bundleFRI_pullback_weightedAgree`, `Cslib.Code.Capacity.bundleFRI_rbr_step`:
  `m`-ary bundle-preserving FRI degree preservation, exact weight-averaging pullback, and zero-loss
  RBR soundness step.
* `Cslib.Code.Capacity.friTreeWeight_avg_eq_pass_fraction`,
  `Cslib.Code.Capacity.bundleFRI_query_soundness`,
  `Cslib.Code.Capacity.bundleFRI_zeroDrift_sum_lt`,
  `Cslib.Code.Capacity.bundleFRI_quasilinear_sum_lt`: exact query consistency-tree probability
  identity and telescoping zero-drift / quasilinear-drift commit RBR error sums.
* `Cslib.Code.Capacity.stir_ood_unique_collapse_bound`,
  `Cslib.Code.Capacity.stir_quotient_pullback`, `Cslib.Code.Capacity.stir_shift_query_bound`,
  `Cslib.Code.Capacity.stir_degree_correction_pullback`: full 4-stage STIR iteration soundness
  components (capacity list-size OOD collapse, multipoint quotient pullback, shift query bound, and
  degree-correction correlated-agreement pullback).
* `Cslib.Code.Capacity.mleEval_fold_decomp`, `Cslib.Code.Capacity.whir_constraint_badSet_card_le`,
  `Cslib.Code.Capacity.whir_constrained_sumcheck_rbr_step`: WHIR exact multilinear fold
  decomposition and `p`-independent (`|B_con| ≤ |Lfin|`) multi-constraint sumcheck RBR lifting.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, A. Chiesa, N. Spooner,
  *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Polynomial Finset Cslib.Code Cslib.Code.FoldedRSProximityGaps

/-! ### Section 1: Bundle-Preserving `m`-ary FRI Pullback, RBR Step, and Telescoping Sums -/

section BundleFRI

variable {F : Type*} [Field F]

/-- `m`-ary polynomial lift `v ↦ ∑ c : Fin m, X ^ c * (v c)(X ^ m)`. -/
noncomputable def bundleLift (m : ℕ) (v : Fin m → F[X]) : F[X] :=
  ∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)

/-- Evaluation of `bundleLift m v` at `x` with `x ^ m = y`. -/
theorem bundleLift_eval {m : ℕ} (v : Fin m → F[X]) {x y : F} (hxy : x ^ m = y) :
    (bundleLift m v).eval x = ∑ c : Fin m, x ^ c.val * (v c).eval y := by
  simp only [bundleLift, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, hxy]

/-- `bundleLift m` maps tuples in `(degreeLT F k₁)^m` into `degreeLT F (m * k₁)`. -/
theorem bundleLift_mem_degreeLT {m k₁ : ℕ} (v : Fin m → F[X])
    (hv : ∀ c : Fin m, v c ∈ Polynomial.degreeLT F k₁) :
    bundleLift m v ∈ Polynomial.degreeLT F (m * k₁) := by
  refine Submodule.sum_mem _ fun c _ => Polynomial.mem_degreeLT.2 ?_
  rcases eq_or_ne (v c) 0 with h0 | h0
  · simp only [h0, Polynomial.zero_comp, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hvc_lt : (v c).natDegree < k₁ :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 (hv c))
    have hmul : (X ^ c.val * (v c).comp (X ^ m)).natDegree ≤ c.val + (v c).natDegree * m :=
      Polynomial.natDegree_mul_le.trans <| by
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have : (v c).natDegree * m + m ≤ m * k₁ := by nlinarith
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.2 (by omega : (X ^ c.val * (v c).comp (X ^ m)).natDegree < m * k₁))

/-- **Exact Weight-Averaging Pullback Identity:**
for arity `m = p + 1`, if `f_c` is the local `m`-ary bundle decomposition of oracle `g` along an
injective sibling map `sib : P₁.D × Fin (p + 1) → P₀.D` with `(γ₀^j * sib u c)^(p+1) = γ₁^j * u`,
then any tuple `v` lifts to `bundleLift (p + 1) v` whose `μ₀`-weight of agreement with `g` is at
least `(p + 1)` times the averaged `μ₁`-weight of `corrAgreeSet P₁ f_c v`. -/
theorem bundleFRI_pullback_weightedAgree [DecidableEq F] {p : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀ : ∀ α, 0 ≤ μ₀ α)
    (v : Fin (p + 1) → F[X]) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
    ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u ≤
      ∑ α ∈ frsAgreeSet P₀ g (bundleLift (p + 1) v), μ₀ α := by
  intro μ₁
  let img : Finset P₀.D := (corrAgreeSet P₁ f_c v ×ˢ (univ : Finset (Fin (p + 1)))).image
    fun q => sib q.1 q.2
  have himg_sub : img ⊆ frsAgreeSet P₀ g (bundleLift (p + 1) v) := fun α hα => by
    obtain ⟨⟨u, c⟩, huc, rfl⟩ := mem_image.1 hα
    refine mem_filter.2 ⟨mem_univ _, funext fun j₀ => ?_⟩
    have hdec := hdecomp u c (j₀.cast hs)
    rw [show (j₀.cast hs).cast hs.symm = j₀ from Fin.ext rfl] at hdec
    rw [frsEval, show j₀.val = (j₀.cast hs).val from rfl,
      bundleLift_eval v (hsib_pow u c (j₀.cast hs)), hdec]
    exact Finset.sum_congr rfl fun c' _ => by
      rw [← congrFun ((mem_filter.1 (mem_product.1 huc).1).2 c') (j₀.cast hs), frsEval]
  have hmul : ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u = ∑ α ∈ img, μ₀ α := by
    rw [Finset.sum_image (fun _ _ _ _ h => hsib_inj h), Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ (by positivity)
  exact hmul ▸ Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun α _ _ => hμ₀ α

omit [Field F] in
/-- Averaging weights bounded by `1` across `m ≥ 1` siblings remains bounded by `1`. -/
private theorem avg_sib_le_one {α β : Type*} {m : ℕ} (hm : 0 < m)
    (sib : α → Fin m → β) {μ : β → ℝ} (hμ : ∀ b, μ b ≤ 1) (u : α) :
    (∑ c : Fin m, μ (sib u c)) / (m : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.2 hm)]
  exact (Finset.sum_le_sum fun _ _ => hμ _).trans (by simp)

/-- **Zero-Loss Bundle-Preserving FRI RBR Soundness Step:**
whenever `State_i = 0` (`∀ V ∈ degreeLT F ((p + 1) * P₁.k), ∑_{Agree} μ₀ < (p + 1) * τ`) and `z`
lies in the mutual-bijection good set for `(P₁, Φ, f_c, Lfin)` at `t = ⌈τ⌉`, no degree-`< P₁.k`
polynomial `w` achieves weighted agreement `≥ τ` with the folded word
`evalWordFamily P₁ Φ f_c z`. -/
theorem bundleFRI_rbr_step [DecidableEq F] {ℓ p Δ t : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F ℓ p Δ)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F ((p + 1) * P₁.k),
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < ((p + 1 : ℕ) : ℝ) * τ)
    (z : Fin ℓ → F) (Lfin : Finset (Fin (p + 1) → F[X]))
    (hLdeg : ∀ v ∈ Lfin, ∀ b, v b ∈ Polynomial.degreeLT F P₁.k)
    (hbij : Set.BijOn (fun v => evalPolyTuple Φ v z) (Lfin : Set _)
      (frsList P₁ (evalWordFamily P₁ Φ f_c z) t))
    (hagr : ∀ v ∈ Lfin,
      frsAgreeSet P₁ (evalWordFamily P₁ Φ f_c z) (evalPolyTuple Φ v z) = corrAgreeSet P₁ f_c v) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
    ∀ w ∈ Polynomial.degreeLT F P₁.k,
      frsWeightedAgr P₁ μ₁ (evalWordFamily P₁ Φ f_c z) w < τ := by
  intro μ₁ w hw
  by_contra! hnot
  obtain ⟨v, ⟨hvL, _, hv_agr⟩, _⟩ :=
    frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c z Lfin hbij hagr μ₁
      (avg_sib_le_one (Nat.succ_pos p) sib hμ₀_le) hτ w hw hnot
  have hpull := bundleFRI_pullback_weightedAgree P₀ P₁ hs sib hsib_inj hsib_pow g f_c hdecomp
    μ₀ hμ₀_nn v
  have hlt := hstate0 (bundleLift (p + 1) v) (bundleLift_mem_degreeLT v (hLdeg v hvL))
  nlinarith [show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity]

/-- Inductive fold-consistency weight `μ^{(r)}` on a regular `m`-ary folding tree of depth `r`
with output domain size `K`, where `pass i` checks consistency at coarseness `m ^ i * K`. -/
noncomputable def friTreeWeight (m : ℕ) :
    ∀ (r K : ℕ), (∀ i : Fin r, Fin (m ^ i.val * K) → Bool) → Fin K → ℝ
  | 0, _, _, _ => 1
  | r + 1, K, pass, u =>
    if pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) then
      (∑ c : Fin m, friTreeWeight m r (m * K)
        (fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc])))
        ⟨u.val + c.val * K, by
          have hu := u.isLt; have hc := c.isLt
          have h1 : c.val * K + K ≤ m * K := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
          omega⟩) / (m : ℝ)
    else 0

/-- Helper: `u + c * K < m * K` for `u < K` and `c < m`. -/
private theorem add_mul_lt_mul {u c K m : ℕ} (hu : u < K) (hc : c < m) : u + c * K < m * K := by
  have h1 : c * K + K ≤ m * K := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
  omega

/-- Helper: splitting a sum over `Fin (m * K)` into remainder `u : Fin K` and quotient `c : Fin m`.
-/
private theorem sum_fin_mul_split {m K : ℕ} (f : Fin (m * K) → ℝ) :
    ∑ x : Fin (m * K), f x =
      ∑ u : Fin K, ∑ c : Fin m, f ⟨u.val + c.val * K, add_mul_lt_mul u.isLt c.isLt⟩ := by
  rw [← Fintype.sum_equiv ((Equiv.prodComm (Fin K) (Fin m)).trans finProdFinEquiv)
    (fun p => f ⟨p.1.val + p.2.val * K, add_mul_lt_mul p.1.isLt p.2.isLt⟩) f
    (fun ⟨u, c⟩ => congrArg f (Fin.ext (by simp [finProdFinEquiv, mul_comm]))),
    Fintype.sum_prod_type]

/-- Helper: pointwise conditional-probability identity
`m ^ r * friTreeWeight m r K pass u = #{q < m^r | all checks pass on u + q * K}`. -/
private theorem friTreeWeight_eq_leaf_count (m : ℕ) (hm : 1 ≤ m) :
    ∀ (r K : ℕ) (pass : ∀ i : Fin r, Fin (m ^ i.val * K) → Bool) (u : Fin K),
      (m : ℝ) ^ r * friTreeWeight m r K pass u =
        ∑ q : Fin (m ^ r),
          if ∀ i : Fin r,
            pass i ⟨(u.val + q.val * K) % (m ^ i.val * K),
              Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) (Nat.zero_lt_of_lt u.isLt))⟩ = true
          then (1 : ℝ) else 0 := by
  intro r
  induction r with
  | zero =>
    intro K pass u
    simp only [friTreeWeight, pow_zero, mul_one, IsEmpty.forall_iff, ite_true, Finset.sum_const,
      card_univ, Fintype.card_fin, one_smul]
  | succ r ih =>
    intro K pass u
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hmod0 (t : ℕ) : (u.val + t * K) % (m ^ 0 * K) = u.val := by
      rw [pow_zero, one_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    simp only [friTreeWeight]
    by_cases htop : pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) = true
    · rw [ite_eq_left htop, pow_succ, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hm_ne,
        Finset.mul_sum, Finset.sum_congr rfl fun c _ => ih (m * K)
          (fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc]))) _]
      conv_rhs =>
        rw [← Equiv.sum_comp (finCongr (pow_succ m r).symm), sum_fin_mul_split]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q' _ =>
        ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [Fin.forall_fin_succ]
      simp only [finCongr_apply, Fin.val_cast]
      rw [iff_true_intro ((congrArg (pass 0) (Fin.ext (hmod0 _))).trans htop), true_and]
      exact forall_congr' fun i => iff_of_eq <| congrArg (· = true) <| congrArg (pass i.succ) <|
        Fin.ext <| by
          simp only [Fin.val_cast, Fin.val_succ, pow_succ, mul_assoc]
          exact congrArg (· % _) (by ring)
    · rw [ite_eq_right htop, mul_zero]
      exact (Finset.sum_eq_zero fun q _ => ite_eq_right fun hall =>
        htop ((congrArg (pass 0) (Fin.ext (hmod0 q.val).symm)).trans (hall 0))).symm

/-- **Exact FRI Query Consistency-Tree Probability Identity:**
the average of `friTreeWeight m R nR pass` over the `nR` roots equals the exact fraction of leaves
`x : Fin (m ^ R * nR)` whose ancestral path passes all `R` fold-consistency checks. -/
theorem friTreeWeight_avg_eq_pass_fraction (m nR R : ℕ) (hm : 1 ≤ m) (hnR : 1 ≤ nR)
    (pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hnR)
        pass i ⟨x.val % (m ^ i.val * nR), hi⟩ = true
    (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) =
      (∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) / ((m ^ R * nR : ℕ) : ℝ) := by
  intro allPass
  have hsum : (m : ℝ) ^ R * ∑ u : Fin nR, friTreeWeight m R nR pass u =
      ∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun u _ => friTreeWeight_eq_leaf_count m hm R nR pass u,
      sum_fin_mul_split (f := fun x => if allPass x then (1 : ℝ) else 0)]
  have hmR_ne : ((m : ℝ) ^ R) ≠ 0 := pow_ne_zero R (Nat.cast_ne_zero.2 (by omega))
  have hnR_ne : (nR : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_mul, Nat.cast_pow, div_eq_div_iff hnR_ne (mul_ne_zero hmR_ne hnR_ne)]
  linear_combination (nR : ℝ) * hsum

/-- **FRI Multi-Query Soundness Bound:**
if the average final consistency weight `(∑ u, μ^{(R)}(u)) / nR` is strictly less than `α`, then
the `q_qry`-query independent acceptance probability is strictly less than `α ^ q_qry`. -/
theorem bundleFRI_query_soundness (m nR R q_qry : ℕ) (hm : 1 ≤ m) (hnR : 1 ≤ nR)
    (hq : 1 ≤ q_qry) (pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool)
    {α : ℝ} (hlt : (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) < α) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hnR)
        pass i ⟨x.val % (m ^ i.val * nR), hi⟩ = true
    ((∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) /
        ((m ^ R * nR : ℕ) : ℝ)) ^ q_qry < α ^ q_qry := by
  intro allPass
  rw [friTreeWeight_avg_eq_pass_fraction m nR R hm hnR pass] at hlt
  exact pow_lt_pow_left₀ hlt
    (div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    (by omega)

/-- Helper: folding-schedule power identity `m^(i+1) * (m^(R-(i+1)) * c) = m^R * c`. -/
private theorem pow_mul_pow_sub_mul {m R i c : ℕ} (hi : i < R) :
    m ^ (i + 1) * (m ^ (R - (i + 1)) * c) = m ^ R * c := by
  rw [← mul_assoc, ← pow_add, show i + 1 + (R - (i + 1)) = R by omega]

/-- Helper: strict telescoping geometric sum bound for per-round FRI commit errors. -/
private theorem sum_div_lt_of_geo_bound {m R : ℕ} (hm : 2 ≤ m) {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    {f : ℕ → ℝ} (hf : ∀ i ∈ Finset.range R, f i ≤ A * ((m : ℝ) - 1) / (m : ℝ) ^ (i + 1)) :
    ∑ i ∈ Finset.range R, f i / D < A / D := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by cast_linarith
  have hgeo (t : ℕ) :
      ((m : ℝ) - 1) * ∑ i ∈ Finset.range t, ((m : ℝ) ^ (i + 1))⁻¹ = 1 - ((m : ℝ) ^ t)⁻¹ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ, mul_inv]
      field_simp [hm_pos.ne']
      ring
  have hsum_lt : ∑ i ∈ Finset.range R, ((m : ℝ) ^ (i + 1))⁻¹ < ((m : ℝ) - 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hm_sub, mul_comm, hgeo R]
    linarith [show (0 : ℝ) < ((m : ℝ) ^ R)⁻¹ by positivity]
  rw [← Finset.sum_div]
  refine div_lt_div_of_pos_right ((Finset.sum_le_sum fun i hi => by
    simpa only [div_eq_mul_inv] using hf i hi).trans_lt ?_) hD
  rw [← Finset.mul_sum]
  exact (mul_lt_mul_of_pos_left hsum_lt (by positivity)).trans_eq
    (mul_inv_cancel_right₀ hm_sub.ne' A)

/-- **Telescoping Zero-Drift Commit RBR Sum Bound:**
for folding arity `m ≥ 2`, `R ≥ 1` rounds, `nR, kR ≥ 1`, `n_i = m^{R-i} nR`, `k_i = m^{R-i} kR`,
the sum of per-round zero-drift errors over `i = 0, …, R - 1` is strictly less than
`5 * n₀ * k₀ / (C * Q)` (cancelling `m - 1`). -/
theorem bundleFRI_zeroDrift_sum_lt {m R nR kR : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R)
    (hnR : 1 ≤ nR) (hkR : 1 ≤ kR) {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q) :
    let n : ℕ → ℕ := fun i => m ^ (R - i) * nR
    let k : ℕ → ℕ := fun i => m ^ (R - i) * kR
    ∑ i ∈ Finset.range R,
      (((2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ) / (C * Q)) <
      (5 * (n 0 * k 0 : ℕ) : ℝ) / (C * Q) := by
  intro n k
  have hnk : (0 : ℝ) < (n 0 * k 0 : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) hnR)
      (Nat.mul_pos (pow_pos (by omega) _) hkR))
  refine sum_div_lt_of_geo_bound hm (by positivity) (mul_pos hC hQ) fun i hi => ?_
  have hiR : i < R := mem_range.1 hi
  have hmn : m ^ (i + 1) * n (i + 1) = n 0 := by simpa [n] using pow_mul_pow_sub_mul (c := nR) hiR
  have hmkR : (m : ℝ) ^ (i + 1) * (k (i + 1) : ℝ) = (k 0 : ℝ) := by
    exact_mod_cast (by simpa [k] using pow_mul_pow_sub_mul (c := kR) hiR :
      m ^ (i + 1) * k (i + 1) = k 0)
  have h2n : 2 ≤ n 0 :=
    (hm.trans (Nat.le_self_pow (by omega) m)).trans (Nat.le_mul_of_pos_right _ hnR)
  have hk_pos : 1 ≤ k (i + 1) := Nat.mul_pos (pow_pos (by omega) _) hkR
  have hnatR : ((2 * (m - 1) * k (i + 1) +
      m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ) ≤
      5 * ((m : ℝ) - 1) * (n 0 : ℝ) * (k (i + 1) : ℝ) := by
    have hnat : 2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) ≤
        5 * (m - 1) * n 0 * k (i + 1) := by
      rw [hmn]
      nlinarith [Nat.mul_le_mul_right ((m - 1) * k (i + 1)) h2n,
        Nat.mul_le_mul_left (n 0) (Nat.le_mul_of_pos_right (m - 1) hk_pos)]
    simpa [Nat.cast_sub (by omega : 1 ≤ m)] using Nat.cast_le (α := ℝ).2 hnat
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ (i + 1))]
  exact (mul_le_mul_of_nonneg_right hnatR (by positivity)).trans_eq <| by
    rw [Nat.cast_mul (n 0), ← hmkR]
    ring

/-- **Telescoping Quasilinear-Drift Commit RBR Sum Bound:**
for folding arity `m ≥ 2`, `R ≥ 1`, `kR ≥ 1`, `0 < ε < 1`, the sum of per-round quasilinear-drift
errors over `i = 0, …, R - 1` is strictly less than `8 * R * k₀ / (ε * C * Q)`. -/
theorem bundleFRI_quasilinear_sum_lt {m R kR : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) (hkR : 1 ≤ kR)
    {ε C Q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (hQ : 0 < Q) :
    let k : ℕ → ℕ := fun i => m ^ (R - i) * kR
    ∑ i ∈ Finset.range R,
      ((2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) +
        (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε)) / (C * Q)) <
      (8 * (R : ℝ) * (k 0 : ℝ)) / (ε * C * Q) := by
  intro k
  have hk0_pos : (0 : ℝ) < k 0 := Nat.cast_pos.2 (Nat.mul_pos (pow_pos (by omega) _) hkR)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.2 hR
  rw [show (8 * (R : ℝ) * (k 0 : ℝ)) / (ε * C * Q) = ((8 * (R : ℝ) * (k 0 : ℝ)) / ε) / (C * Q) by
    ring]
  refine sum_div_lt_of_geo_bound hm (by positivity) (mul_pos hC hQ) fun i hi => ?_
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by cast_linarith
  have hk_ge1 : (1 : ℝ) ≤ k (i + 1) := by
    exact_mod_cast (Nat.mul_pos (pow_pos (by omega) _) hkR : 1 ≤ k (i + 1))
  have hmkR : (m : ℝ) ^ (i + 1) * (k (i + 1) : ℝ) = (k 0 : ℝ) := by
    exact_mod_cast (by simpa [k] using pow_mul_pow_sub_mul (c := kR) (mem_range.1 hi) :
      m ^ (i + 1) * k (i + 1) = k 0)
  have h2 : (2 : ℝ) < 2 * (R : ℝ) / ε := (lt_div_iff₀ hε0).2 (by cast_nlinarith)
  have hbound : 2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) +
      (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε) ≤
      (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) := by
    nlinarith [le_mul_of_one_le_right hm_sub.le hk_ge1,
      show (0 : ℝ) < ((m : ℝ) - 1) * (k (i + 1) : ℝ) by positivity,
      show (0 : ℝ) < 2 * (R : ℝ) / ε by positivity,
      show 8 * (R : ℝ) / ε = 4 * (2 * (R : ℝ) / ε) by ring]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ (i + 1))]
  exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq <| by
    rw [← hmkR]
    ring

end BundleFRI

/-! ### Section 2: STIR 4-Stage Iteration (OOD Collapse, Quotient, Shift, Degree Correction) -/

section STIRIteration

variable {F : Type*} [Field F]

/-- **STIR Capacity-Regime OOD Unique List-Collapse Bound:**
combining our `O(1/ε²)` Folded-RS list-size bound (`card_weightedList_foldedRS_le`) with
`frs_ood_unique_collapse` bounds the number of out-of-domain collision points `ζ ∈ U` by
`C(1 + ⌊4/ε²⌋, 2) * (k - 1)` unconditionally for all `s` above the Guruswami–Wang threshold. -/
theorem stir_ood_unique_collapse_bound [DecidableEq F] (P : FRSParams F)
    (g : P.D → Fin P.s → F) {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s)
    (Lcw : Finset F[X])
    (hLcw : ∀ f ∈ Lcw, f ∈ Polynomial.degreeLT F P.k ∧
      ((P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε) * (P.D.card : ℝ) ≤
        ((frsAgreeSet P g f).card : ℝ))
    (U : Finset F) :
    (U.filter fun ζ => ∃ f ∈ Lcw, ∃ h ∈ Lcw, f ≠ h ∧ f.eval ζ = h.eval ζ).card ≤
      (1 + ⌊4 / ε ^ 2⌋₊).choose 2 * (P.k - 1) := by
  let gSub (f : {f : F[X] // f ∈ Lcw}) : Polynomial.degreeLT F P.k :=
    ⟨f.val, (hLcw f.val f.property).1⟩
  have hLcard : Lcw.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ := by
    rw [← Finset.card_attach (s := Lcw), ← Finset.card_image_of_injective Lcw.attach (f := gSub)
      fun _ _ h => Subtype.ext (congrArg (fun x : Polynomial.degreeLT F P.k => x.val) h)]
    refine card_weightedList_foldedRS_le P hksn hε0 hρε hs g
      (fun _ => zero_le_one) (fun _ => le_rfl) _ fun f hf => ?_
    obtain ⟨⟨fp, hfp⟩, _, rfl⟩ := mem_image.1 hf
    simp only [weightedAgree, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe]
    exact (le_div_iff₀ (Nat.cast_pos.2 P.hD.card_pos)).2 (hLcw fp hfp).2
  exact (frs_ood_unique_collapse Lcw (fun f hf => (hLcw f hf).1) U).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hLcard))

/-- **STIR Multipoint Quotient Pullback:**
if `S_chk` is disjoint from the folded evaluation points of `P₁`, `I` has degree `< |S_chk|`,
`Z = ∏_{a ∈ S_chk} (X - a)`, and `q(x) = (g(x) - I(x)) / Z(x)` is the virtual quotient oracle, then
every `q_f ∈ degreeLT F (P₁.k - |S_chk|)` lifts to `f := Z * q_f + I ∈ degreeLT F P₁.k` agreeing
with `I` on `S_chk` and having exact agreement set `frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f`. -/
theorem stir_quotient_pullback [DecidableEq F] (P₁ : FRSParams F) (S_chk : Finset F)
    (hc : S_chk.card ≤ P₁.k)
    (hdisj : ∀ (α : P₁.D) (j : Fin P₁.s), P₁.γ ^ j.val * (α : F) ∉ S_chk)
    (I : F[X]) (hIdeg : I ∈ Polynomial.degreeLT F S_chk.card)
    (g : P₁.D → Fin P₁.s → F)
    (q_f : F[X]) (hqf : q_f ∈ Polynomial.degreeLT F (P₁.k - S_chk.card)) :
    let Z : F[X] := ∏ a ∈ S_chk, (X - C a)
    let q : P₁.D → Fin P₁.s → F := fun α j =>
      (g α j - I.eval (P₁.γ ^ j.val * (α : F))) / Z.eval (P₁.γ ^ j.val * (α : F))
    let f : F[X] := Z * q_f + I
    f ∈ Polynomial.degreeLT F P₁.k ∧
    (∀ a ∈ S_chk, f.eval a = I.eval a) ∧
    frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f := by
  intro Z q f
  have hZdeg : Z.natDegree = S_chk.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hZ_ne (α : P₁.D) (j : Fin P₁.s) : Z.eval (P₁.γ ^ j.val * (α : F)) ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => hdisj α j (heq ▸ ha)
  refine ⟨?_, fun a ha => by simp [f, Z, Polynomial.eval_prod, Finset.prod_eq_zero ha], ?_⟩
  · refine (Polynomial.degreeLT F P₁.k).add_mem (Polynomial.mem_degreeLT.2 ?_)
      (Polynomial.mem_degreeLT.2
        ((Polynomial.mem_degreeLT.1 hIdeg).trans_le (by exact_mod_cast hc)))
    rcases eq_or_ne q_f 0 with rfl | h0
    · simp
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 hqf)
      have : (Z * q_f).natDegree ≤ Z.natDegree + q_f.natDegree := Polynomial.natDegree_mul_le
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.2 (by omega : (Z * q_f).natDegree < P₁.k))
  · refine Finset.filter_congr fun α _ => ?_
    simp only [funext_iff, frsEval, q, f, Polynomial.eval_add, Polynomial.eval_mul]
    exact forall_congr' fun j => by
      rw [eq_div_iff (hZ_ne α j)]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- **STIR Shift Query Soundness Bound:**
if a unique candidate `f*` agrees with `u_λ` on strictly fewer than `α * |D'₀|` blocks, then
strictly fewer than `(α * |D'₀|)^τ` query tuples `i : Fin τ → D'₀` pass all `τ` shift checks. -/
theorem stir_shift_query_bound [DecidableEq F] (P : FRSParams F) (u_lam : P.D → Fin P.s → F)
    (f_star : F[X]) {α : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hfar : ((frsAgreeSet P u_lam f_star).card : ℝ) < α * (P.D.card : ℝ)) :
    (#{i : Fin τ → P.D | ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star} : ℝ) <
      (α * (P.D.card : ℝ)) ^ τ := by
  have heq : (univ.filter fun i : Fin τ → P.D => ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star) =
      Fintype.piFinset fun _ : Fin τ => frsAgreeSet P u_lam f_star := by
    ext i
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  exact pow_lt_pow_left₀ hfar (Nat.cast_nonneg _) (by omega)

/-- **STIR Degree-Correction Correlated-Agreement Pullback:**
if the shifted quotient family `j ↦ X^j * q` (`0 ≤ j ≤ c`) has correlated agreement with polynomials
`v : Fin (c + 1) → degreeLT F P₁.k` on a bundle set `T ⊆ P₁.D` with `P₁.k + 1 ≤ P₁.s * T.card`,
then `v (j + 1) = X * v j` identically for every `j < c`, hence `v c = X^c * v 0` and
`v 0 ∈ degreeLT F (P₁.k - c)`. -/
theorem stir_degree_correction_pullback (P₁ : FRSParams F) {c : ℕ} (hc : c ≤ P₁.k)
    (q : P₁.D → Fin P₁.s → F) (v : Fin (c + 1) → F[X])
    (hvdeg : ∀ j : Fin (c + 1), v j ∈ Polynomial.degreeLT F P₁.k)
    (T : Finset P₁.D) (hTcard : P₁.k + 1 ≤ P₁.s * T.card)
    (hagree : ∀ α ∈ T, ∀ (j : Fin (c + 1)) (l : Fin P₁.s),
      (v j).eval (P₁.γ ^ l.val * (α : F)) = (P₁.γ ^ l.val * (α : F)) ^ j.val * q α l) :
    (∀ j : Fin c, v j.succ = X * v j.castSucc) ∧
    v (Fin.last c) = X ^ c * v 0 ∧
    v 0 ∈ Polynomial.degreeLT F (P₁.k - c) := by
  classical
  have hstep (j : Fin c) : v j.succ = X * v j.castSucc := by
    by_contra hne
    have hdeg_le : (X * v j.castSucc - v j.succ).natDegree ≤ P₁.k := by
      have := Polynomial.mem_degreeLT.1 (hvdeg j.castSucc)
      have := Polynomial.mem_degreeLT.1 (hvdeg j.succ)
      have := P₁.hk
      nat_degree
    have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (sub_ne_zero.2 (Ne.symm hne))
      P₁.horb.injOn (s := T ×ˢ (univ : Finset (Fin P₁.s))) fun ⟨α, l⟩ hαl => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          hagree α (mem_product.1 hαl).1 j.castSucc l, hagree α (mem_product.1 hαl).1 j.succ l,
          Fin.val_castSucc, Fin.val_succ, pow_succ']
        ring
    rw [Finset.card_product, card_univ, Fintype.card_fin, mul_comm] at hle
    omega
  have hpow (r : ℕ) (hr : r ≤ c) : v ⟨r, by omega⟩ = X ^ r * v 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show v ⟨r + 1, by omega⟩ = X * v ⟨r, by omega⟩ from hstep ⟨r, by omega⟩,
        ih (by omega), pow_succ', mul_assoc]
  have hlast : v (Fin.last c) = X ^ c * v 0 := hpow c le_rfl
  refine ⟨hstep, hlast, Polynomial.mem_degreeLT.2 ?_⟩
  by_cases h0 : v 0 = 0
  · simp [h0]
  · have hXc_ne : (X ^ c : F[X]) ≠ 0 := pow_ne_zero c Polynomial.X_ne_zero
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt (hlast ▸ mul_ne_zero hXc_ne h0)).2
      (Polynomial.mem_degreeLT.1 (hvdeg (Fin.last c)))
    rw [hlast, Polynomial.natDegree_mul hXc_ne h0, Polynomial.natDegree_X_pow] at hlt
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.2 (by omega : (v 0).natDegree < P₁.k - c))

end STIRIteration

/-! ### Section 3: WHIR Constrained Multilinear Sumcheck-Folded IOPP -/

section WHIRSumcheck

variable {F : Type*} [Field F]

/-- Multilinear extension evaluation functional on `F[X]` at `w : Fin d → F`:
`MLE_f(w) = ∑_{b ∈ {0,1}^d} f_{∑_j b_j 2^j} ∏_j ((1 - b_j)(1 - w_j) + b_j w_j)`. -/
def mleEval (d : ℕ) (f : F[X]) (w : Fin d → F) : F :=
  ∑ b : Fin d → Bool,
    f.coeff (∑ j : Fin d, if b j then 2 ^ j.val else 0) *
      ∏ j : Fin d, if b j then w j else 1 - w j

/-- Bundled `F`-linear map `f ↦ mleEval d f w`. -/
def mleEvalLinear (d : ℕ) (w : Fin d → F) : F[X] →ₗ[F] F where
  toFun f := mleEval d f w
  map_add' f g := by
    simp only [mleEval, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [mleEval, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Helper: even and odd coefficients of `f₀(X^2) + X * f₁(X^2)`. -/
private theorem coeff_even_odd_decomp (f₀ f₁ : F[X]) (e : ℕ) (b : Bool) :
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e + if b then 1 else 0) =
      if b then f₁.coeff e else f₀.coeff e := by
  have hcomp (g : F[X]) (k : ℕ) :
      (g.comp (X ^ 2)).coeff k = if k % 2 = 0 then g.coeff (k / 2) else 0 := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single (k / 2) (fun m _ hne => by rw [ite_eq_right (by omega), mul_zero])
        (fun h => by simp [Polynomial.notMem_support_iff.1 h]), ite_eq_left (by omega), mul_one]
    · exact Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), mul_zero]
  cases b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, add_zero,
      Polynomial.coeff_add, hcomp, ite_eq_left (by omega), Nat.mul_div_cancel_left _ two_pos]
    cases e with
    | zero => simp
    | succ e' =>
      rw [show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega, Polynomial.coeff_X_mul, hcomp,
        ite_eq_right (by omega), add_zero]
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, Polynomial.coeff_add, hcomp, ite_eq_right (by omega),
      zero_add, Polynomial.coeff_X_mul, hcomp, ite_eq_left (by omega),
      Nat.mul_div_cancel_left _ two_pos]

/-- **WHIR Exact Multilinear Sumcheck Fold Decomposition:**
for any `d`, `f₀ f₁ : F[X]`, and `w : Fin (d + 1) → F`,
`MLE_{f₀(X^2) + X f₁(X^2)}(w₀, w') = (1 - w₀) MLE_{f₀}(w') + w₀ MLE_{f₁}(w')`. -/
theorem mleEval_fold_decomp (d : ℕ) (f₀ f₁ : F[X]) (w : Fin (d + 1) → F) :
    mleEval (d + 1) (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) w =
      (1 - w 0) * mleEval d f₀ (w ∘ Fin.succ) + w 0 * mleEval d f₁ (w ∘ Fin.succ) := by
  unfold mleEval
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Bool)
    (fun p => (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff
        (∑ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) p.1 p.2 j then 2 ^ j.val else 0) *
      ∏ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) p.1 p.2 j then w j else 1 - w j)
    _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hidx (b0 : Bool) (b' : Fin d → Bool) :
      (∑ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) b0 b' j then 2 ^ j.val else 0) =
        2 * (∑ j : Fin d, if b' j then 2 ^ j.val else 0) + (if b0 then 1 else 0) := by
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by
      simp only [Fin.cons_succ, Fin.val_succ, pow_succ']
      split_ifs <;> ring)
  congr 1 <;>
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hidx _ b', Fin.prod_univ_succ, coeff_even_odd_decomp]
    simp [mul_left_comm]

/-- **Zero-Overhead Multi-Constraint Bad-Set Bound (independent of `p`):**
for ANY number `p ≥ 1` of linear constraints `(Λ_t, a_{t,0}, a_{t,1})` and any finite canonical list
`Lfin` of polynomial pairs `(g₀, g₁)`, the number of folding challenges `z ∈ U` on which SOME
constraint-violating pair `g ∈ Lfin` accidentally satisfies ALL `p` folded constraints
`Λ_t(g₀ + z g₁) = a_{t,0} + z a_{t,1}` is at most `Lfin.card` — completely independent of `p`. -/
theorem whir_constraint_badSet_card_le [DecidableEq F] {p : ℕ}
    (Λ : Fin p → (F[X] →ₗ[F] F)) (a₀ a₁ : Fin p → F)
    (Lfin : Finset (Fin 2 → F[X])) (U : Finset F) :
    (U.filter fun z => ∃ g ∈ Lfin,
      (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
      (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)).card ≤
      Lfin.card := by
  classical
  let BadOf (g : Fin 2 → F[X]) : Finset F := U.filter fun z =>
    (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
    (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)
  refine (Finset.card_le_card (t := Lfin.biUnion BadOf) fun z hz => by
    obtain ⟨hzU, g, hgL, hfail, hhold⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨g, hgL, mem_filter.2 ⟨hzU, hfail, hhold⟩⟩).trans <|
    (Finset.card_biUnion_le_card_mul Lfin BadOf 1 fun g _ =>
      Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ => ?_).trans_eq (mul_one _)
  obtain ⟨_, ⟨t, ht⟩, h1⟩ := mem_filter.1 hz₁
  have heq1 := h1 t
  have heq2 := (mem_filter.1 hz₂).2.2 t
  rw [map_add, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at heq1 heq2
  rcases mul_eq_zero.1 (show (z₁ - z₂) * (Λ t (g 1) - a₁ t) = 0 by linear_combination heq1 - heq2)
    with hzz | h1eq
  · exact sub_eq_zero.1 hzz
  · have h1' := sub_eq_zero.1 h1eq
    exact absurd ⟨by linear_combination heq1 - z₁ * h1', h1'⟩ (not_and_or.2 ht)

/-- **WHIR Constrained Multi-Sumcheck RBR Soundness Step:**
combining `bundleFRI_pullback_weightedAgree`, `frs_adaptive_zero_loss_weighted_mca`,
`mleEval_fold_decomp`, and `whir_constraint_badSet_card_le`: if all `p` round sumcheck checks pass
(`(1 - w_t 0) * a₀ t + w_t 0 * a₁ t = σ t`), no constrained codeword `V ∈ degreeLT F (2 * P₁.k)`
with `∀ t, mleEval (d + 1) V (w_t) = σ t` achieves `μ₀`-agreement `≥ 2 * τ`, and `z` avoids both
the mutual-bijection bad set and the `≤ |Lfin|` constraint-bad set, then NO `f ∈ degreeLT F P₁.k`
satisfying all `p` folded constraints `mleEval d f (w_t ∘ succ) = a₀ t + z * a₁ t` can achieve
`μ₁`-agreement `≥ τ` with the folded word. -/
theorem whir_constrained_sumcheck_rbr_step [DecidableEq F] {p d t : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F 1 1 1)
    (hΦ : ∀ (z : F) (v : Fin 2 → F[X]), evalPolyTuple Φ v (fun _ => z) = v 0 + C z * v 1)
    (sib : P₁.D → Fin 2 → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin 2 => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ 2 = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin 2 → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin 2, (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (wPt : Fin p → Fin (d + 1) → F) (a₀ a₁ σ : Fin p → F)
    (hsumchk : ∀ i : Fin p, (1 - wPt i 0) * a₀ i + wPt i 0 * a₁ i = σ i)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F (2 * P₁.k),
      (∀ i : Fin p, mleEval (d + 1) V (wPt i) = σ i) →
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < 2 * τ)
    (z : F) (Lfin : Finset (Fin 2 → F[X]))
    (hLdeg : ∀ v ∈ Lfin, ∀ b, v b ∈ Polynomial.degreeLT F P₁.k)
    (hbij : Set.BijOn (fun v => evalPolyTuple Φ v (fun _ => z)) (Lfin : Set _)
      (frsList P₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) t))
    (hagr : ∀ v ∈ Lfin,
      frsAgreeSet P₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) (evalPolyTuple Φ v (fun _ => z)) =
        corrAgreeSet P₁ f_c v)
    (hz_con : ¬∃ v ∈ Lfin,
      (∃ i : Fin p, mleEval d (v 0) (wPt i ∘ Fin.succ) ≠ a₀ i ∨
        mleEval d (v 1) (wPt i ∘ Fin.succ) ≠ a₁ i) ∧
      (∀ i : Fin p, mleEval d (v 0 + C z * v 1) (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i)) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin 2, μ₀ (sib u c)) / 2
    ∀ f ∈ Polynomial.degreeLT F P₁.k,
      (∀ i : Fin p, mleEval d f (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i) →
      frsWeightedAgr P₁ μ₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) f < τ := by
  intro μ₁ f hf hcon
  by_contra! hnot
  obtain ⟨v, ⟨hvL, hvf, hv_agr⟩, _⟩ :=
    frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c (fun _ => z) Lfin hbij hagr μ₁
      (fun u => by simpa only [Nat.cast_ofNat] using avg_sib_le_one two_pos sib hμ₀_le u)
      hτ f hf hnot
  rw [hΦ z v] at hvf
  have hvc (i : Fin p) : mleEval d (v 0) (wPt i ∘ Fin.succ) = a₀ i ∧
      mleEval d (v 1) (wPt i ∘ Fin.succ) = a₁ i := by
    by_contra! hfail
    exact hz_con ⟨v, hvL, ⟨i, or_iff_not_imp_left.2 fun h => hfail (not_ne_iff.1 h)⟩,
      fun j => hvf.symm ▸ hcon j⟩
  have hlt := hstate0 (bundleLift 2 v) (bundleLift_mem_degreeLT v (hLdeg v hvL)) fun i => by
    rw [show bundleLift 2 v = (v 0).comp (X ^ 2) + X * (v 1).comp (X ^ 2) by
      simp [bundleLift, Fin.sum_univ_two], mleEval_fold_decomp, (hvc i).1, (hvc i).2, hsumchk i]
  have hpull := bundleFRI_pullback_weightedAgree (p := 1) P₀ P₁ hs sib hsib_inj hsib_pow
    g f_c hdecomp μ₀ hμ₀_nn v
  norm_num at hpull
  linarith

end WHIRSumcheck

end Cslib.Code.Capacity
