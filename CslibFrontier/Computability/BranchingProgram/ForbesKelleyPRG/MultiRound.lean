/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Internal.MatrixTruncation
import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Internal.SingleRound
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.SmallBias.Perm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-round Forbes–Kelley restriction composition and distribution-level fooling

Defines the single-round restriction `fkStep`, iterated composition `fkCompose`, multi-round
distribution `fkDist`, seeded composition `fkGenOf`, and polynomial-hash `k`-wise generator
`polyKWiseGen`, and proves the distribution-level order-invariant fooling theorem
`fkDist_fools_evalPerm` together with `isKWiseIndependent_polyKWiseGen` and
`map_fkGenOf_eq_fkDist`.

## Main definitions

* `Cslib.BranchingPrograms.fkStep`: single restriction step `(t ∧ u) ⊕ x`.
* `Cslib.BranchingPrograms.fkCompose`: `t`-round iterated restriction composition.
* `Cslib.BranchingPrograms.fkDist`: multi-round Forbes–Kelley distribution.
* `Cslib.BranchingPrograms.polyKWiseGen`: polynomial-hash `k`-wise independent bit-string
  generator.
* `Cslib.BranchingPrograms.fkGenOf`: seeded multi-round composition of base/mask and shift
  generators.

## Main results

* `Cslib.BranchingPrograms.fkDist_zero`, `Cslib.BranchingPrograms.fkDist_succ`: recurrence
  equations for `fkDist`.
* `Cslib.BranchingPrograms.isKWiseIndependent_polyKWiseGen`: `polyKWiseGen` is `k`-wise
  independent whenever `L ≤ 2 ^ b`.
* `Cslib.BranchingPrograms.fkDist_fools_evalPerm`: distribution-level order-invariant fooling
  bound for `fkDist`.
* `Cslib.BranchingPrograms.map_fkGenOf_eq_fkDist`: pushing uniform seeds through `fkGenOf` yields
  `fkDist`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Cslib.Probability ForbesKelleyPRG.Internal
open scoped BigOperators

/-! ### Multi-round Forbes–Kelley restriction definitions -/

/-- Single Forbes–Kelley restriction step: coordinatewise `(t ∧ u) ⊕ x`. -/
@[expose] def fkStep {L : ℕ} (t x u : Fin L → Bool) : Fin L → Bool :=
  fun i => (t i && u i) + x i

/-- Iterated `t`-round Forbes–Kelley restriction composition applied to base string `g0`. -/
@[expose] def fkCompose {L : ℕ} :
    ∀ t : ℕ, (Fin t → Fin L → Bool) → (Fin t → Fin L → Bool) → (Fin L → Bool) → (Fin L → Bool)
  | 0, _, _, g0 => g0
  | r + 1, T, X, g0 => fkStep (T (Fin.last r)) (X (Fin.last r))
      (fkCompose r (Fin.init T) (Fin.init X) g0)

/-- Multi-round Forbes–Kelley distribution obtained by applying `t` independent restriction
rounds `(T_r ∧ ·) ⊕ X_r` to a base distribution `G0`. -/
noncomputable def fkDist {L : ℕ} :
    ∀ t : ℕ, (Fin t → PMF (Fin L → Bool)) → (Fin t → PMF (Fin L → Bool)) →
      PMF (Fin L → Bool) → PMF (Fin L → Bool)
  | 0, _, _, G0 => G0
  | r + 1, T, X, G0 =>
      (T (Fin.last r)).bind fun tr =>
        (X (Fin.last r)).bind fun xr =>
          (fkDist r (Fin.init T) (Fin.init X) G0).map (fkStep tr xr)

/-- Zero rounds of `fkDist` return the base distribution `G0`. -/
@[simp] theorem fkDist_zero {L : ℕ} (T X : Fin 0 → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) : fkDist 0 T X G0 = G0 := by rfl

/-- Step recurrence for `fkDist`. -/
theorem fkDist_succ {L r : ℕ} (T X : Fin (r + 1) → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) :
    fkDist (r + 1) T X G0 =
      (T (Fin.last r)).bind fun tr =>
        (X (Fin.last r)).bind fun xr =>
          (fkDist r (Fin.init T) (Fin.init X) G0).map (fkStep tr xr) := by rfl

/-! ### Product-round representation and surviving-coordinate tail bound -/

private def maskROBP {L : ℕ} {S X Y : Type*} (P : ReadOnceProgram L S X) (f : Fin L → Y → X) :
    ReadOnceProgram L S Y where
  start := P.start
  step i s y := P.step i s (f i y)
  accept := P.accept

private noncomputable def goodMask {L t : ℕ} (T : Fin t → Fin L → Bool) : Finset (Fin L) :=
  Finset.univ.filter fun i => ∀ r, T r i = true

private theorem fkCompose_eq_piecewise {L : ℕ} (t : ℕ) (T X : Fin t → Fin L → Bool) :
    ∃ (maskShift fixedVal : Fin L → Bool),
      ∀ g0 : Fin L → Bool,
        fkCompose t T X g0 =
          (goodMask T).piecewise (fun i => g0 i + maskShift i) fixedVal := by
  induction t with
  | zero =>
    exact ⟨fun _ => false, fun _ => false, fun g0 => funext fun i => by
      simp [fkCompose, goodMask, Finset.piecewise, Bool.add_eq_xor]⟩
  | succ r ih =>
    obtain ⟨m0, f0, hm⟩ := ih (Fin.init T) (Fin.init X)
    refine ⟨fun i => m0 i + X (Fin.last r) i, fkStep (T (Fin.last r)) (X (Fin.last r)) f0,
      fun g0 => funext fun i => ?_⟩
    rw [fkCompose, hm g0]
    simp only [Finset.piecewise, goodMask, mem_filter, mem_univ, true_and, fkStep]
    by_cases hall : ∀ s : Fin (r + 1), T s i = true
    · have hinit : ∀ s : Fin r, Fin.init T s i = true := fun s => hall s.castSucc
      simp [hall, hinit, add_assoc]
    · simp only [hall, ↓reduceIte]
      by_cases htr : T (Fin.last r) i = true
      · have hinit : ¬ ∀ s : Fin r, Fin.init T s i = true := fun h =>
          hall (Fin.lastCases htr fun j => by simpa [Fin.init] using h j)
        simp [htr, hinit]
      · simp [Bool.eq_false_iff.2 htr]

private noncomputable def piPMF {α : Type*} :
    ∀ t : ℕ, (Fin t → PMF α) → PMF (Fin t → α)
  | 0, _ => PMF.pure finZeroElim
  | r + 1, μ => (piPMF r (Fin.init μ)).bind fun x =>
      (μ (Fin.last r)).map fun y => Fin.snoc x y

private theorem fkDist_eq_piPMF {L : ℕ} (t : ℕ) (T X : Fin t → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) :
    fkDist t T X G0 =
      (piPMF t T).bind fun ts =>
        (piPMF t X).bind fun xs =>
          G0.map (fkCompose t ts xs) := by
  induction t generalizing G0 with
  | zero =>
    rw [fkDist, piPMF, piPMF, PMF.pure_bind, PMF.pure_bind]
    exact (PMF.map_id G0).symm
  | succ r ih =>
    rw [fkDist, ih (Fin.init T) (Fin.init X) G0]
    simp only [piPMF, pmf_norm]
    pmf_swap
    simp [fkCompose, Fin.init_snoc, Fin.snoc_last]

private theorem mem_lowDegree_eval_piecewise_shift {L w k : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {J : Finset (Fin L)} (hJk : #J < k) (maskShift fixedVal : Fin L → Bool) :
    (fun g0 : Fin L → Bool =>
      bitVal ℝ (P.eval (J.piecewise (fun i => g0 i + maskShift i) fixedVal))) ∈
      lowDegree ℝ (Fin L) k := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro S hSk
  let f : (Fin L → Bool) → ℝ := fun g0 => bitVal ℝ (P.eval (J.piecewise g0 fixedVal))
  have hEmpty : (Finset.univ.filter fun U : Finset (Fin L) => U ∩ J = S) = ∅ :=
    filter_eq_empty_iff.2 fun U _ hUJ =>
      absurd (card_le_card (hUJ ▸ inter_subset_right)) (by omega)
  rw [show (fun g0 : Fin L → Bool =>
      bitVal ℝ (P.eval (J.piecewise (fun i => g0 i + maskShift i) fixedVal))) =
      fun g0 => f (g0 + maskShift) from rfl,
    fourierCoeff_comp_add, fourierCoeff_piecewise (fun x => bitVal ℝ (P.eval x)) J fixedVal S]
  simp [hEmpty]

private theorem expect_piPMF_prod_true {L k : ℕ} (S : Finset (Fin L)) (hS : #S = k) :
    ∀ t : ℕ, ∀ T : Fin t → PMF (Fin L → Bool), (∀ r, IsKWiseIndependent k (T r)) →
      ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal *
          ∏ i ∈ S, ∏ r : Fin t, (if ts r i = true then (1 : ℝ) else 0) =
        ((2 : ℝ)⁻¹ ^ k) ^ t
  | 0, T, _ => by
      have h0 : piPMF 0 T = PMF.pure default := congrArg PMF.pure (Subsingleton.elim _ _)
      rw [h0, Fintype.sum_eq_single (default : Fin 0 → Fin L → Bool)
        (fun ts hts => absurd (Subsingleton.elim ts default) hts)]
      simp [PMF.pure_apply]
  | r + 1, T, hT => by
    rw [piPMF, Probability.PMF.sum_bind_mul]
    have hinner (ts : Fin r → Fin L → Bool) :
        ∑ xs : Fin (r + 1) → Fin L → Bool,
            (((T (Fin.last r)).map (Fin.snoc (α := fun _ => Fin L → Bool) ts)) xs).toReal *
            ∏ i ∈ S, ∏ q : Fin (r + 1), (if xs q i = true then (1 : ℝ) else 0) =
          (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) * (2 : ℝ)⁻¹ ^ k := by
      rw [Probability.PMF.sum_map_mul]
      have hfact (tr : Fin L → Bool) :
          ∏ i ∈ S, ∏ q : Fin (r + 1),
              (if Fin.snoc (α := fun _ => Fin L → Bool) ts tr q i = true then (1 : ℝ) else 0) =
            (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) *
              (∏ i ∈ S, if tr i = true then (1 : ℝ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        exact prod_congr rfl fun i _ => by
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
      calc _ = (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) *
              ∑ tr : Fin L → Bool, ((T (Fin.last r)) tr).toReal *
                ∏ i ∈ S, if tr i = true then (1 : ℝ) else 0 := by sum_ring [hfact]
        _ = _ := by
            rw [expect_prod_bit_eq_inv_two_pow (hT (Fin.last r)) hS.le true, hS]
    calc _ = (∑ ts : Fin r → Fin L → Bool, ((piPMF r (Fin.init T)) ts).toReal *
            ∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) * (2 : ℝ)⁻¹ ^ k := by
          sum_ring [hinner]
      _ = ((2 : ℝ)⁻¹ ^ k) ^ (r + 1) := by
          rw [expect_piPMF_prod_true S hS r (Fin.init T) (fun q => hT q.castSucc), pow_succ]

private theorem prob_badMask_le {L k t : ℕ} (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T : Fin t → PMF (Fin L → Bool)) (hT : ∀ r, IsKWiseIndependent k (T r)) :
    ∑ ts : Fin t → Fin L → Bool,
        ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) ≤
      (2 : ℝ)⁻¹ ^ k := by
  let termFn : (Fin t → Fin L → Bool) → Finset (Fin L) → ℝ := fun ts S =>
    ∏ i ∈ S, ∏ r : Fin t, (if ts r i = true then (1 : ℝ) else 0)
  have hterm_nn (ts : Fin t → Fin L → Bool) (S : Finset (Fin L)) : 0 ≤ termFn ts S :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> norm_num
  have hpoint (ts : Fin t → Fin L → Bool) :
      (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k, termFn ts S := by
    by_cases hk : k ≤ #(goodMask ts)
    · rw [ite_eq_left hk]
      obtain ⟨S, hSG, hScard⟩ := exists_subset_card_eq hk
      exact (prod_eq_one fun i hi => prod_eq_one fun r _ =>
        ite_eq_left ((mem_filter.1 (hSG hi)).2 r)).symm.trans_le
        (Finset.single_le_sum (fun A _ => hterm_nn ts A)
          (mem_powersetCard.2 ⟨subset_univ _, hScard⟩))
    · rw [ite_eq_right hk]
      exact sum_nonneg fun S _ => hterm_nn ts S
  have hcardS : (#((Finset.univ : Finset (Fin L)).powersetCard k) : ℝ) ≤ (L + 1 : ℝ) ^ k := by
    have hnat : #((Finset.univ : Finset (Fin L)).powersetCard k) ≤ (L + 1) ^ k := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow L k).trans (Nat.pow_le_pow_left (Nat.le_succ L) k)
    exact_mod_cast hnat
  have hpow_le : (L + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ t) ≤ (2 : ℝ)⁻¹ := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity)]
    calc (L + 1 : ℝ) = (2 : ℝ)⁻¹ * (2 * (L + 1 : ℝ)) := by ring
      _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
  calc ∑ ts : Fin t → Fin L → Bool,
        ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0)
      ≤ ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal *
          ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k, termFn ts S :=
        sum_le_sum fun ts _ => mul_le_mul_of_nonneg_left (hpoint ts) ENNReal.toReal_nonneg
    _ = ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
          ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal * termFn ts S := by sum_ring
    _ = (#((Finset.univ : Finset (Fin L)).powersetCard k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ t := by
        rw [sum_congr rfl fun S hS => expect_piPMF_prod_true S (mem_powersetCard.1 hS).2 t T hT]
        simp
    _ ≤ (L + 1 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ t := mul_le_mul_of_nonneg_right hcardS (by positivity)
    _ = ((L + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ t)) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k t]
    _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ (by positivity) hpow_le k

/-! ### Multi-round hybrid and distribution-level fooling -/

private theorem fkDist_uniform_fools {L w k : ℕ} (hk : 1 ≤ k)
    (t : ℕ) (T X : Fin t → PMF (Fin L → Bool)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ r, IsKWiseIndependent k (T r)) (hX : ∀ r, IsSmallBias δ (X r))
    (P : ReadOnceProgram L (Fin w) Bool) :
    Fools (fkDist t T X (PMF.uniformOfFintype (Fin L → Bool)))
      (t * (w * (L + 1 : ℝ) ^ k * δ +
        L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))))
      (fun x => bitVal ℝ (P.eval x)) := by
  let err : ℝ := w * (L + 1 : ℝ) ^ k * δ +
    L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))
  induction t generalizing P with
  | zero =>
    simpa [fkDist, err] using fools_uniformOfFintype (fun x => bitVal ℝ (P.eval x))
  | succ r ih =>
    let Dr := fkDist r (Fin.init T) (Fin.init X) (PMF.uniformOfFintype (Fin L → Bool))
    let Pmask (t' x' : Fin L → Bool) : ReadOnceProgram L (Fin w) Bool :=
      maskROBP P fun i u => (t' i && u) + x' i
    have hsplit : ∑ y : Fin L → Bool,
          ((fkDist (r + 1) T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
            bitVal ℝ (P.eval y) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u) =
        (∑ t', ((T (Fin.last r)) t').toReal * ∑ x', ((X (Fin.last r)) x').toReal *
            (∑ y, (Dr y).toReal * bitVal ℝ ((Pmask t' x').eval y) -
              𝔼 u, bitVal ℝ ((Pmask t' x').eval u))) +
        (∑ t', ((T (Fin.last r)) t').toReal * ∑ x', ((X (Fin.last r)) x').toReal *
            (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i))) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) := by
      simp_rw [fkDist, Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul]
      dsimp only [Dr]
      have heval (t' x' y : Fin L → Bool) :
          bitVal ℝ ((Pmask t' x').eval y) = bitVal ℝ (P.eval (fkStep t' x' y)) := rfl
      have hmask_unif (t' x' : Fin L → Bool) :
          𝔼 u : Fin L → Bool, bitVal ℝ ((Pmask t' x').eval u) =
            𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fkStep t' x' u)) := rfl
      change _ = _ + ((∑ t', ((T (Fin.last r)) t').toReal * ∑ x', ((X (Fin.last r)) x').toReal *
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fkStep t' x' u))) -
        𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u))
      sum_ring [heval, hmask_unif, mul_sub]
    have hfirst : |∑ t', ((T (Fin.last r)) t').toReal * ∑ x', ((X (Fin.last r)) x').toReal *
          (∑ y, (Dr y).toReal * bitVal ℝ ((Pmask t' x').eval y) -
            𝔼 u, bitVal ℝ ((Pmask t' x').eval u))| ≤ r * err :=
      (abs_sum_prod_pmf_le (T (Fin.last r)) (X (Fin.last r)) fun t' x' =>
        ih (Fin.init T) (Fin.init X) (fun q => hT q.castSucc) (fun q => hX q.castSucc)
          (Pmask t' x')).trans_eq (by simp only [Probability.PMF.sum_toReal_mul_const, err])
    rw [Fools, hsplit]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (r : ℝ) * err + err :=
          add_le_add hfirst (roundError_le hk P hδ (hT (Fin.last r)) (hX (Fin.last r)))
      _ = ((r + 1 : ℕ) : ℝ) * err := by
          push_cast
          ring

private theorem abs_sum_pmf_sub_expect_bitVal_le_one {α : Type*} [Fintype α] [Nonempty α]
    (G : PMF α) (f : α → Bool) :
    |∑ a, (G a).toReal * bitVal ℝ (f a) - 𝔼 a, bitVal ℝ (f a)| ≤ 1 := by
  have h1 : 0 ≤ ∑ a, (G a).toReal * bitVal ℝ (f a) :=
    sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (by cases f a <;> norm_num)
  have h1' := Probability.PMF.sum_mul_le G (fun a => bitVal ℝ (f a)) 1
    fun a => by cases f a <;> norm_num
  have h2 : 0 ≤ 𝔼 a, bitVal ℝ (f a) := expect_nonneg fun a _ => by cases f a <;> norm_num
  have h2' : (𝔼 a, bitVal ℝ (f a)) ≤ 1 :=
    expect_le univ_nonempty fun a _ => by cases f a <;> norm_num
  rw [abs_le]
  constructor <;> linarith

private theorem fkDist_fools_eval {L w k t : ℕ} (hk : 1 ≤ k) (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool))
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ r, IsKWiseIndependent k (T r)) (hX : ∀ r, IsSmallBias δ (X r))
    (hG0 : IsKWiseIndependent k G0) (P : ReadOnceProgram L (Fin w) Bool) :
    Fools (fkDist t T X G0)
      (t * (w * (L + 1 : ℝ) ^ k * δ +
          L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))) +
        (2 : ℝ)⁻¹ ^ k)
      (fun x => bitVal ℝ (P.eval x)) := by
  have hcomp :
      |∑ y : Fin L → Bool, ((fkDist t T X G0) y).toReal * bitVal ℝ (P.eval y) -
        ∑ y : Fin L → Bool,
          ((fkDist t T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
            bitVal ℝ (P.eval y)| ≤ (2 : ℝ)⁻¹ ^ k := by
    rw [fkDist_eq_piPMF t T X G0, fkDist_eq_piPMF t T X (PMF.uniformOfFintype (Fin L → Bool))]
    simp_rw [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul, sum_uniformOfFintype_mul]
    rw [show (∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
            ∑ g0, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0))) -
          (∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
            𝔼 g0, bitVal ℝ (P.eval (fkCompose t ts xs g0))) =
          ∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
            (∑ g0, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
              𝔼 g0, bitVal ℝ (P.eval (fkCompose t ts xs g0))) by sum_ring [mul_sub]]
    have hbound (ts xs : Fin t → Fin L → Bool) :
        |∑ g0 : Fin L → Bool, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
          𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0))| ≤
          if k ≤ #(goodMask ts) then 1 else 0 := by
      by_cases hbad : k ≤ #(goodMask ts)
      · rw [ite_eq_left hbad]
        exact abs_sum_pmf_sub_expect_bitVal_le_one G0 _
      · rw [ite_eq_right hbad]
        obtain ⟨mS, fV, hpw⟩ := fkCompose_eq_piecewise t ts xs
        simp_rw [hpw]
        rw [hG0.sum_mul_eq_expect_of_mem_lowDegree
          (mem_lowDegree_eval_piecewise_shift P (Nat.lt_of_not_le hbad) mS fV), sub_self, abs_zero]
    calc _ ≤ ∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
            (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) :=
          abs_sum_prod_pmf_le (piPMF t T) (piPMF t X) hbound
      _ = ∑ ts, ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) := by
          simp only [Probability.PMF.sum_toReal_mul_const]
      _ ≤ (2 : ℝ)⁻¹ ^ k := prob_badMask_le ht T hT
  rw [Fools]
  exact (abs_sub_le _ _ _).trans <| by
    rw [add_comm _ ((2 : ℝ)⁻¹ ^ k)]
    exact add_le_add hcomp (fkDist_uniform_fools hk t T X hδ hT hX P)

private theorem IsKWiseIndependent.map_perm {L k : ℕ} {T : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) (π : Equiv.Perm (Fin L)) :
    IsKWiseIndependent k (T.map (fun x i => x (π i))) := fun S hSne hSk => by
  rw [bias_map_perm]
  exact hT _ hSne.map (by rwa [Finset.card_map])

private theorem map_fkDist_perm {L t : ℕ} (π : Equiv.Perm (Fin L))
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool)) :
    (fkDist t T X G0).map (fun y i => y (π i)) =
      fkDist t (fun r => (T r).map (fun x i => x (π i)))
        (fun r => (X r).map (fun x i => x (π i))) (G0.map (fun x i => x (π i))) := by
  induction t generalizing G0 with
  | zero => rfl
  | succ r ih =>
    simp only [fkDist, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tr => congrArg (PMF.bind _) (funext fun xr => ?_))
    have hinitT : (Fin.init fun q => (T q).map (fun x i => x (π i))) =
        fun q => (Fin.init T q).map (fun x i => x (π i)) := rfl
    have hinitX : (Fin.init fun q => (X q).map (fun x i => x (π i))) =
        fun q => (Fin.init X q).map (fun x i => x (π i)) := rfl
    rw [PMF.map_comp, hinitT, hinitX, ← ih (Fin.init T) (Fin.init X) G0]
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    rfl

/-- **Forbes–Kelley distribution-level order-invariant fooling theorem** (cf. [ForbesKelley2018]):
for `k ≥ 1`, `2 * (L + 1) ≤ 2 ^ t`, `t` independent `k`-wise independent mask
distributions `T`, `t` independent `δ`-biased shift distributions `X` (`0 ≤ δ`), and a `k`-wise
independent base distribution `G0`, `fkDist t T X G0` fools every width-`≤ w` read-once branching
program `P` under every coordinate permutation `π` within
`t * (w * (L + 1) ^ k * δ + L * √(w * (2⁻¹ ^ k + w * (L + 1) ^ (2 * k) * δ))) + 2⁻¹ ^ k`. -/
theorem fkDist_fools_evalPerm {L w k t : ℕ} (hk : 1 ≤ k) (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool))
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ r, IsKWiseIndependent k (T r))
    (hX : ∀ r, IsSmallBias δ (X r)) (hG0 : IsKWiseIndependent k G0)
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ w)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools (fkDist t T X G0)
      (t * (w * (L + 1 : ℝ) ^ k * δ +
          L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))) +
        (2 : ℝ)⁻¹ ^ k)
      (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let Q : ReadOnceProgram L (Fin w) Bool := toFinWidth hState P
  let Tπ : Fin t → PMF (Fin L → Bool) := fun r => (T r).map (fun x i => x (π i))
  let Xπ : Fin t → PMF (Fin L → Bool) := fun r => (X r).map (fun x i => x (π i))
  let G0π : PMF (Fin L → Bool) := G0.map (fun x i => x (π i))
  have hfoolsQ := fkDist_fools_eval hk ht Tπ Xπ G0π hδ
    (fun r => IsKWiseIndependent.map_perm (hT r) π)
    (fun r => IsSmallBias.map_perm (hX r) π)
    (IsKWiseIndependent.map_perm hG0 π) Q
  rw [Fools] at hfoolsQ ⊢
  have hlhs : ∑ x : Fin L → Bool, ((fkDist t T X G0) x).toReal * bitVal ℝ (P.evalPerm π x) =
      ∑ y : Fin L → Bool, ((fkDist t Tπ Xπ G0π) y).toReal * bitVal ℝ (Q.eval y) := by
    rw [← map_fkDist_perm π T X G0, Probability.PMF.sum_map_mul]
    exact sum_congr rfl fun x _ => congrArg _ (by rw [eval_toFinWidth, ReadOnceProgram.evalPerm])
  have havg : 𝔼 x : Fin L → Bool, bitVal ℝ (P.evalPerm π x) =
      𝔼 y : Fin L → Bool, bitVal ℝ (Q.eval y) := by
    rw [← Fintype.expect_equiv (Equiv.arrowCongr π.symm (Equiv.refl Bool))
      (fun x => bitVal ℝ (P.evalPerm π x)) (fun y => bitVal ℝ (Q.eval y))]
    intro x
    rw [ReadOnceProgram.evalPerm, eval_toFinWidth]
    rfl
  rwa [hlhs, havg]

/-! ### Seeded `k`-wise independent generator and `fkGenOf` distribution correspondence -/

/-- Concrete `k`-wise independent bit-string generator backed by `polynomialHash` over a finite
field `F` with additive bit-string encoding `bits : F ≃+ BitString b` (`0 < b`): unpacks `k`
field coefficients from `BitString (k * b)`, evaluates the degree-`< k` polynomial at the
binary-encoded coordinate `i : Fin L` (mapped via `bits.symm`), and projects to bit `0`. -/
@[expose] def polyKWiseGen {F : Type*} [Field F] {b : ℕ} (hb : 0 < b)
    (bits : F ≃+ BitString b) (k L : ℕ) (s : BitString (k * b)) : BitString L :=
  fun i =>
    bits (polynomialHash
      (fun j : Fin k => bits.symm fun r : Fin b =>
        s ⟨j.val * b + r.val, by nlinarith [j.isLt, r.isLt]⟩)
      (bits.symm fun r : Fin b => i.val.testBit r.val)) ⟨0, hb⟩

/-- `polyKWiseGen` produces a `k`-wise independent distribution on `BitString L` whenever
`L ≤ 2 ^ b`. -/
theorem isKWiseIndependent_polyKWiseGen {F : Type*} [Field F] {b : ℕ}
    (hb : 0 < b) (bits : F ≃+ BitString b) (k : ℕ) {L : ℕ} (hL : L ≤ 2 ^ b) :
    IsKWiseIndependent k ((PMF.uniformOfFintype _).map (polyKWiseGen hb bits k L)) := by
  let : Fintype F := Fintype.ofEquiv (BitString b) bits.toEquiv.symm
  classical
  let eSeed : BitString (k * b) ≃ (Fin k → F) :=
    blocksEquiv.trans (Equiv.piCongrRight fun _ => bits.toEquiv.symm)
  have hemb : Function.Injective
      (fun i : Fin L => bits.symm fun r : Fin b => i.val.testBit r.val) := by
    intro i₁ i₂ h
    have hbits := bits.symm.injective h
    refine Fin.ext (Nat.eq_of_testBit_eq fun r => ?_)
    by_cases hr : r < b
    · exact congrFun hbits ⟨r, hr⟩
    · have hpow : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i₁.isLt (hL.trans hpow)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le i₂.isLt (hL.trans hpow))]
  let proj : F →+ Bool :=
    (Pi.evalAddMonoidHom (fun _ : Fin b => Bool) ⟨0, hb⟩).comp bits.toAddMonoidHom
  have hfun : polyKWiseGen hb bits k L =
      fun s i => proj (polynomialHash (eSeed s) (bits.symm fun r : Fin b => i.val.testBit r.val)) :=
    funext fun s => funext fun i => by
      simp only [polyKWiseGen, proj, eSeed, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        AddEquiv.coe_toAddMonoidHom, Equiv.trans_apply, blocksEquiv_apply, AddEquiv.toEquiv_eq_coe]
      refine congrArg (fun c => bits (polynomialHash c _) ⟨0, hb⟩)
        (funext fun j => congrArg bits.symm (funext fun r => congrArg s (Fin.ext ?_)))
      simp only [finProdFinEquiv_apply_val]
      ring
  rw [hfun]
  have hkey := ((isKWiseIndependentHash_polynomialHash k).comp_seedEquiv eSeed).comp hemb
  exact (hkey.comp_surjective_addMonoidHom proj
    fun y => ⟨bits.symm fun _ => y, by simp [proj]⟩).isKWiseIndependent_map

private theorem piPMF_eq_uniformOfFintype_map {α β : Type*} [Fintype α] [Nonempty α]
    (t : ℕ) (g : α → β) :
    (PMF.uniformOfFintype (Fin t → α)).map (fun s r => g (s r)) =
      piPMF t (fun _ => (PMF.uniformOfFintype α).map g) := by
  induction t with
  | zero =>
    rw [piPMF]
    ext y
    obtain rfl : y = finZeroElim := Subsingleton.elim _ _
    rw [PMF.pure_apply, ite_eq_left rfl, PMF.map_apply]
    let x₀ : Fin 0 → α := fun i => i.elim0
    rw [tsum_eq_single x₀ fun x hx => absurd (Subsingleton.elim x x₀) hx]
    have hfun : finZeroElim = fun r : Fin 0 => g (x₀ r) := Subsingleton.elim _ _
    simp [hfun, Probability.PMF.uniformOfFintype_apply]
  | succ r ih =>
    rw [piPMF, show Fin.init (fun _ : Fin (r + 1) => (PMF.uniformOfFintype α).map g) =
      fun _ => (PMF.uniformOfFintype α).map g from rfl, ← ih]
    relabel_uniform ((Fin.snocEquiv (fun _ : Fin (r + 1) => α)).symm.trans (Equiv.prodComm _ _))
      with s
    ext q
    induction q using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc, Fin.init]

/-- Seeded Forbes–Kelley restriction composition of any base/mask generator `gK` and shift
generator `gX` over `t` rounds, unpacking `sK` base bits followed by `t` round blocks of
`sK + sX` bits. -/
@[expose] def fkGenOf {L t sK sX : ℕ}
    (gK : BitString sK → BitString L) (gX : BitString sX → BitString L)
    (u : BitString (sK + t * (sK + sX))) : BitString L :=
  fkCompose t
    (fun q => gK fun i =>
      u ⟨sK + q.val * (sK + sX) + i.val, by nlinarith [q.isLt, i.isLt]⟩)
    (fun q => gX fun i =>
      u ⟨sK + q.val * (sK + sX) + sK + i.val, by nlinarith [q.isLt, i.isLt]⟩)
    (gK fun i => u ⟨i.val, by omega⟩)

private def fkSeedEquiv (t sK sX : ℕ) :
    BitString (sK + t * (sK + sX)) ≃
      (BitString sK × ((Fin t → BitString sK) × (Fin t → BitString sX))) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _)
        (blocksEquiv.trans
          ((Equiv.piCongrRight fun _ =>
            (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
              (Equiv.sumArrowEquivProdArrow _ _ _)).trans
            (Equiv.arrowProdEquivProdArrow _ _ _)))))

/-- Pushing the uniform seed distribution through `fkGenOf gK gX` yields `fkDist` with i.i.d.
mask/base pushforwards of `gK` and shift pushforwards of `gX`. -/
theorem map_fkGenOf_eq_fkDist {L t sK sX : ℕ}
    (gK : BitString sK → BitString L) (gX : BitString sX → BitString L) :
    (PMF.uniformOfFintype (BitString (sK + t * (sK + sX)))).map (fkGenOf (t := t) gK gX) =
      fkDist t
        (fun _ => (PMF.uniformOfFintype (BitString sK)).map gK)
        (fun _ => (PMF.uniformOfFintype (BitString sX)).map gX)
        ((PMF.uniformOfFintype (BitString sK)).map gK) := by
  have hgen : fkGenOf (t := t) gK gX = fun u =>
      let p := fkSeedEquiv t sK sX u
      fkCompose t (fun q => gK (p.2.1 q)) (fun q => gX (p.2.2 q)) (gK p.1) :=
    funext fun u => by
      dsimp only [fkGenOf, fkSeedEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
        Equiv.prodCongr_apply, Equiv.refl_apply, blocksEquiv_apply, Equiv.piCongrRight_apply,
        Equiv.arrowProdEquivProdArrow_apply, block]
      congr <;>
      · funext q
        refine congrArg _ (funext fun i => congrArg u (Fin.ext ?_))
        simp only [Equiv.symm_symm, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finProdFinEquiv_apply_val, Fin.val_natAdd, Fin.val_castAdd]
        ring
  rw [hgen, fkDist_eq_piPMF, ← piPMF_eq_uniformOfFintype_map t gK,
    ← piPMF_eq_uniformOfFintype_map t gX]
  relabel_uniform ((fkSeedEquiv t sK sX).trans ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))

end Cslib.BranchingPrograms
