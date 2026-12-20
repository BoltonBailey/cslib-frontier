/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subset and arbitrary-prior Nayak QRAC lower bounds

This module generalizes Nayak's quantum random access code (QRAC) information lower bound
([Nayak1999]; cf. `CslibFrontier.Foundations.Quantum.DensityMatrix.Nayak`, which handles
independent product priors) from the uniform distribution on `{0, 1}^ι` to an **arbitrary prior**
`μ : PMF (ι → Bool)` over any finite index type `ι`, and derives explicit subset counting bounds
for subsets `E : Finset (ι → Bool)` whose elements admit quantum encodings on `ℂ^P` (in particular
on `a` qubits, `|P| ≤ 2 ^ a`) achieving average per-bit recovery probability `p ≥ 1 / 2`.

## Main definitions

* `Cslib.Quantum.qracProb`: expected probability under a prior `μ : PMF (ι → Bool)` of recovering
  bit `i` from a quantum encoding `ρ x` using a two-outcome POVM `M i`.

## Main results

* `Cslib.Quantum.entropy_sub_sum_binEntropy_le_holevoInformation`: for any finite index type `ι`,
  prior `μ : PMF (ι → Bool)`, density-matrix encoding `ρ`, and two-outcome POVMs `M`,
  `H(μ) - ∑ i, h₂(qracProb μ ρ M i) ≤ χ(μ, ρ)`.
* `Cslib.Quantum.card_subset_le_logb_card_of_qrac_avg`: dimension-general subset Nayak counting
  bound `log₂ |E| ≤ log₂ |P| + |ι| · h₂(p)` for any nonempty `E ⊆ {0, 1}^ι` encoded into `ℂ^P`
  with per-string average recovery probability at least `p ≥ 1 / 2`.
* `Cslib.Quantum.card_subset_le_of_qrac_avg`: `a`-qubit specialization (`|P| ≤ 2 ^ a`)
  `log₂ |E| ≤ a + |ι| · h₂(p)`.
* `Cslib.Quantum.card_subset_le_of_qrac_pinsker`: general-`p` Pinsker subset counting bound
  `|E| ≤ |P| · 2 ^ |ι| · exp (-2 (p - 1 / 2)² |ι|)` for any `p ≥ 1 / 2`.

## References

* [A. Nayak, *Optimal Lower Bounds for Quantum Automata and Random Access Codes*][Nayak1999]
* [A. S. Holevo, *Bounds for the Quantity of Information Transmitted by a Quantum Communication
  Channel*][Holevo1973]
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open Cslib.Probability
open scoped BigOperators ENNReal ComplexOrder Cslib.Probability.PMF

/-! ### Arbitrary-prior QRAC bound via Holevo's theorem and Fano's inequality -/

section ArbitraryPriorQRAC

/-- Expected probability under prior `μ : PMF (ι → Bool)` of correctly predicting bit `i`
by measuring the density matrix `ρ x` with the two-outcome POVM `M i`. -/
@[expose] noncomputable def qracProb {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    (μ : PMF (ι → Bool)) (ρ : (ι → Bool) → Matrix P P ℂ)
    (M : ι → POVM Bool P) (i : ι) : ℝ :=
  ∑ x : ι → Bool, (μ x).toReal * (M i).densityProb (ρ x) (x i)

theorem qracProb_nonneg {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    (μ : PMF (ι → Bool)) {ρ : (ι → Bool) → Matrix P P ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P) (i : ι) :
    0 ≤ qracProb μ ρ M i :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg ((M i).densityProb_nonneg (hρ x).posSemidef (x i))

private theorem densityProb_le_one {P : Type*} [Fintype P] [DecidableEq P]
    {σ : Matrix P P ℂ} (hσ : IsDensityMatrix σ) (M : POVM Bool P) (b : Bool) :
    M.densityProb σ b ≤ 1 := by
  have hsum : ∑ c : Bool, M.densityProb σ c = 1 := by
    rw [M.sum_densityProb σ, hσ.trace_eq_one, Complex.one_re]
  exact hsum ▸ Finset.single_le_sum (fun c _ => M.densityProb_nonneg hσ.posSemidef c)
    (Finset.mem_univ b)

theorem qracProb_le_one {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    (μ : PMF (ι → Bool)) {ρ : (ι → Bool) → Matrix P P ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P) (i : ι) :
    qracProb μ ρ M i ≤ 1 := by
  calc qracProb μ ρ M i
      ≤ ∑ x : ι → Bool, (μ x).toReal * 1 :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (densityProb_le_one (hρ x) (M i) (x i)) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, PMF.sum_toReal]

private theorem holevoInformation_map_equiv {α β P : Type*} [Fintype α] [Fintype β]
    [Fintype P] [DecidableEq P] (e : α ≃ β) (μ : PMF α) (ρ : β → Matrix P P ℂ) :
    holevoInformation (μ.map e) ρ = holevoInformation μ (ρ ∘ e) := by
  simp only [holevoInformation]
  have happ (a : α) : (μ.map e) (e a) = μ a :=
    PMF.map_apply_of_injective μ e.injective a
  congr 1
  · congr 1
    exact (Fintype.sum_equiv e _ _ fun a => by rw [happ a]; rfl).symm
  · exact (Fintype.sum_equiv e _ _ fun a => by rw [happ a]; rfl).symm

/-- Single-bit Holevo–Fano inequality for an arbitrary binary prior `q : PMF Bool`: measuring the
binary ensemble `(q, σ)` with a two-outcome POVM `M` yields prediction probability
`p = ∑ b, q(b) · Tr(M_b σ_b)` satisfying `H(q) - h₂(p) ≤ χ(q, σ)`. -/
private theorem entropy_sub_binEntropy_div_log_two_le_holevoInformation_bool
    {P : Type*} [Fintype P] [DecidableEq P]
    (q : PMF Bool) {σ : Bool → Matrix P P ℂ} (hσ : ∀ b, IsDensityMatrix (σ b))
    (M : POVM Bool P) :
    PMF.entropy q -
        Real.binEntropy (∑ b : Bool, (q b).toReal * M.densityProb (σ b) b) / Real.log 2 ≤
      holevoInformation q σ := by
  let J : PMF (Bool × Bool) := q.bind fun b => (M.measureDensity (σ b) (hσ b)).map (b, ·)
  let J' : PMF (Bool × Bool) := J.map Prod.swap
  have hholevo : PMF.mutualInfo J ≤ holevoInformation q σ :=
    mutualInfo_measureDensity_le_holevoInformation q hσ M
  have hsnd_J' : J'.map Prod.snd = q := by
    rw [← PMF.map_fst_bind_pair q (fun b => M.measureDensity (σ b) (hσ b)), PMF.map_comp]
    rfl
  have hmi_eq : PMF.mutualInfo J = PMF.entropy q - PMF.conditionalEntropy J' := by
    rw [← PMF.mutualInfo_map_swap J, PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
      hsnd_J']
  have hfano : PMF.conditionalEntropy J' ≤
      Real.binEntropy (J'.toOuterMeasure {z | z.1 ≠ z.2}).toReal / Real.log 2 := by
    have hf := PMF.conditionalEntropy_le_binEntropy_add_mul_logb J' id
    have hlog1 : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      norm_num
    rwa [hlog1, mul_zero, add_zero] at hf
  set p : ℝ := ∑ b : Bool, (q b).toReal * M.densityProb (σ b) b
  have hJ_apply (b y : Bool) : (J (b, y)).toReal = (q b).toReal * M.densityProb (σ b) y := by
    rw [PMF.bind_map_prodMk_apply q (fun b => M.measureDensity (σ b) (hσ b)) (b, y),
      ENNReal.toReal_mul, POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (M.densityProb_nonneg (hσ b).posSemidef y)]
  have herr : (J'.toOuterMeasure {z | z.1 ≠ z.2}).toReal = 1 - p := by
    have hdiag : (J'.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal = p := by
      rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b (fun c _ hcb => by simp [Ne.symm hcb]) (by simp)]
      have hswap_app : J' (b, b) = J (b, b) := by
        simpa only [J', Prod.swap_prod_mk] using
          PMF.map_apply_of_injective J Prod.swap_injective (b, b)
      simp only [Set.mem_ofPred_eq, ↓reduceIte, hswap_app, hJ_apply]
    rw [← hdiag, ← PMF.toOuterMeasure_toReal_compl]; rfl
  have hsym : Real.binEntropy (1 - p) = Real.binEntropy p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
  rw [herr, hsym] at hfano
  linarith

private theorem cons_bool_marginal_mul {N : ℕ} (μ : PMF (Fin (N + 1) → Bool))
    (b : Bool) (y : Fin N → Bool) :
    let joint := μ.map (Fin.consEquiv (fun _ => Bool)).symm
    (joint.map Prod.fst b).toReal * (PMF.conditionalSnd joint b y).toReal =
      (μ (Fin.cons b y)).toReal := by
  intro joint
  have hj : joint (b, y) = μ (Fin.cons b y) := by
    have h1 : (Fin.consEquiv (fun _ => Bool)).symm (Fin.cons b y) = (b, y) :=
      (Fin.consEquiv (fun _ => Bool)).symm_apply_apply (b, y)
    simpa only [joint, h1] using
      PMF.map_apply_of_injective μ (Fin.consEquiv (fun _ => Bool)).symm.injective (Fin.cons b y)
  rw [← ENNReal.toReal_mul, PMF.marginal_mul_conditionalSnd joint b y, hj]

/-- Exact telescoping identity for `holevoInformation` when splitting off the head bit of
`Fin (N + 1) → Bool`. -/
private theorem holevoInformation_cons_bool {N : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (μ : PMF (Fin (N + 1) → Bool)) (ρ : (Fin (N + 1) → Bool) → Matrix P P ℂ) :
    let joint : PMF (Bool × (Fin N → Bool)) := μ.map (Fin.consEquiv (fun _ => Bool)).symm
    let q : PMF Bool := joint.map Prod.fst
    let μb (b : Bool) : PMF (Fin N → Bool) := PMF.conditionalSnd joint b
    let ρb (b : Bool) (y : Fin N → Bool) : Matrix P P ℂ := ρ (Fin.cons b y)
    let σ (b : Bool) : Matrix P P ℂ := ∑ y : Fin N → Bool, (μb b y).toReal • ρb b y
    holevoInformation μ ρ = holevoInformation q σ +
      (q false).toReal * holevoInformation (μb false) (ρb false) +
      (q true).toReal * holevoInformation (μb true) (ρb true) := by
  intro joint q μb ρb σ
  have hmul (b : Bool) (y : Fin N → Bool) :
      (q b).toReal * (μb b y).toReal = (μ (Fin.cons b y)).toReal :=
    cons_bool_marginal_mul μ b y
  have havg : (∑ x : Fin (N + 1) → Bool, (μ x).toReal • ρ x) =
      ∑ b : Bool, (q b).toReal • σ b := by
    rw [Fin.sum_univ_cons_bool (fun x => (μ x).toReal • ρ x), Fintype.sum_bool, add_comm]
    simp only [σ, Finset.smul_sum, smul_smul, hmul, ρb]
  simp only [holevoInformation, havg]
  rw [Fin.sum_univ_cons_bool (fun x => (μ x).toReal * vonNeumannEntropy (ρ x))]
  simp only [← hmul, mul_assoc, ← Finset.mul_sum, Fintype.sum_bool, ρb]
  ring

/-- Induction on `N` for the arbitrary-prior Nayak QRAC lower bound over `Fin N → Bool`. -/
private theorem entropy_sub_sum_binEntropy_le_holevoInformation_fin
    {P : Type*} [Fintype P] [DecidableEq P] :
    ∀ {N : ℕ} (μ : PMF (Fin N → Bool)) {ρ : (Fin N → Bool) → Matrix P P ℂ},
      (∀ x, IsDensityMatrix (ρ x)) →
      ∀ M : Fin N → POVM Bool P,
        PMF.entropy μ - ∑ i : Fin N, Real.binEntropy (qracProb μ ρ M i) / Real.log 2 ≤
          holevoInformation μ ρ
  | 0, μ, ρ, hρ, _ => by
    have hent : PMF.entropy μ = 0 :=
      PMF.entropy_eq_zero_of_subsingleton_support μ Set.subsingleton_of_subsingleton
    simp only [hent, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact holevoInformation_nonneg μ hρ
  | N + 1, μ, ρ, hρ, M => by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    let joint : PMF (Bool × (Fin N → Bool)) := μ.map e.symm
    let q : PMF Bool := joint.map Prod.fst
    let μb (b : Bool) : PMF (Fin N → Bool) := PMF.conditionalSnd joint b
    let ρb (b : Bool) (y : Fin N → Bool) : Matrix P P ℂ := ρ (Fin.cons b y)
    have hρb (b : Bool) (y : Fin N → Bool) : IsDensityMatrix (ρb b y) := hρ (Fin.cons b y)
    have hmul (b : Bool) (y : Fin N → Bool) :
        (q b).toReal * (μb b y).toReal = (μ (Fin.cons b y)).toReal :=
      cons_bool_marginal_mul μ b y
    have hq_sum : (q false).toReal + (q true).toReal = 1 := by
      have hs := PMF.sum_toReal q
      rwa [Fintype.sum_bool, add_comm] at hs
    have hentropy_chain :
        PMF.entropy μ = PMF.entropy q +
          (q false).toReal * PMF.entropy (μb false) +
          (q true).toReal * PMF.entropy (μb true) := by
      have h1 : PMF.entropy joint = PMF.entropy μ :=
        PMF.entropy_map_of_injective μ e.symm.injective
      have h2 := PMF.conditionalEntropy_eq_sum joint
      rw [PMF.conditionalEntropy, Fintype.sum_bool] at h2
      linarith
    let σ (b : Bool) : Matrix P P ℂ := ∑ y : Fin N → Bool, (μb b y).toReal • ρb b y
    have hσ (b : Bool) : IsDensityMatrix (σ b) := isDensityMatrix_pmf_sum (μb b) (ρb b) (hρb b)
    have htelescope := holevoInformation_cons_bool μ ρ
    have hp0 : qracProb μ ρ M 0 = ∑ b : Bool, (q b).toReal * (M 0).densityProb (σ b) b := by
      have hdp (b : Bool) : (M 0).densityProb (σ b) b =
          ∑ y : Fin N → Bool, (μb b y).toReal * (M 0).densityProb (ρb b y) b := by
        simp only [σ, POVM.densityProb_sum, POVM.densityProb_smul]
      rw [qracProb, Fin.sum_univ_cons_bool (fun x => (μ x).toReal * (M 0).densityProb (ρ x) (x 0)),
        Fintype.sum_bool, add_comm, hdp false, hdp true]
      simp only [Fin.cons_zero, ← hmul, mul_assoc, ← Finset.mul_sum, ρb]
    have hhead : PMF.entropy q - Real.binEntropy (qracProb μ ρ M 0) / Real.log 2 ≤
        holevoInformation q σ :=
      hp0 ▸ entropy_sub_binEntropy_div_log_two_le_holevoInformation_bool q hσ (M 0)
    let Mtail : Fin N → POVM Bool P := fun j => M j.succ
    have htail_avg (j : Fin N) :
        qracProb μ ρ M j.succ =
          (q false).toReal * qracProb (μb false) (ρb false) Mtail j +
          (q true).toReal * qracProb (μb true) (ρb true) Mtail j := by
      rw [qracProb,
        Fin.sum_univ_cons_bool (fun x => (μ x).toReal * (M j.succ).densityProb (ρ x) (x j.succ))]
      simp only [qracProb, Mtail, Fin.cons_succ, ← hmul, mul_assoc, ← Finset.mul_sum, ρb]
    have hsum_conc :
        (q false).toReal *
            (∑ j : Fin N, Real.binEntropy (qracProb (μb false) (ρb false) Mtail j) / Real.log 2) +
        (q true).toReal *
            (∑ j : Fin N, Real.binEntropy (qracProb (μb true) (ρb true) Mtail j) / Real.log 2) ≤
          ∑ j : Fin N, Real.binEntropy (qracProb μ ρ M j.succ) / Real.log 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := Real.strictConcave_binEntropy.concaveOn.2
        ⟨qracProb_nonneg (μb false) (hρb false) Mtail j,
          qracProb_le_one (μb false) (hρb false) Mtail j⟩
        ⟨qracProb_nonneg (μb true) (hρb true) Mtail j,
          qracProb_le_one (μb true) (hρb true) Mtail j⟩
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hq_sum
      simp only [smul_eq_mul, ← htail_avg j] at hc
      have hdiv := div_le_div_of_nonneg_right hc hlog2.le
      rwa [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    have hih0' := mul_le_mul_of_nonneg_left
      (entropy_sub_sum_binEntropy_le_holevoInformation_fin (μb false) (hρb false) Mtail)
      (ENNReal.toReal_nonneg (a := q false))
    have hih1' := mul_le_mul_of_nonneg_left
      (entropy_sub_sum_binEntropy_le_holevoInformation_fin (μb true) (hρb true) Mtail)
      (ENNReal.toReal_nonneg (a := q true))
    rw [Fin.sum_univ_succ, hentropy_chain, htelescope]
    linarith

/-- **Arbitrary-prior Nayak QRAC lower bound** (generalizing [Nayak1999], [Holevo1973]): for any
finite index type `ι`, prior `μ : PMF (ι → Bool)`, density-matrix encoding
`ρ : (ι → Bool) → Matrix P P ℂ`, and two-outcome POVMs `M : ι → POVM Bool P`,
`H(μ) - ∑ i, h₂(qracProb μ ρ M i) ≤ χ(μ, ρ)`. -/
theorem entropy_sub_sum_binEntropy_le_holevoInformation {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    (μ : PMF (ι → Bool)) {ρ : (ι → Bool) → Matrix P P ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P) :
    PMF.entropy μ - ∑ i : ι, Real.binEntropy (qracProb μ ρ M i) / Real.log 2 ≤
      holevoInformation μ ρ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eFun : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    Equiv.arrowCongr e.symm (Equiv.refl Bool)
  let μ' : PMF (Fin (Fintype.card ι) → Bool) := μ.map eFun.symm
  let ρ' : (Fin (Fintype.card ι) → Bool) → Matrix P P ℂ := ρ ∘ eFun
  let M' : Fin (Fintype.card ι) → POVM Bool P := fun j => M (e.symm j)
  have hρ' (y : Fin (Fintype.card ι) → Bool) : IsDensityMatrix (ρ' y) := hρ (eFun y)
  have hmap : μ'.map eFun = μ := by
    rw [PMF.map_comp]
    simpa only [Equiv.self_comp_symm] using PMF.map_id μ
  have hent : PMF.entropy μ' = PMF.entropy μ :=
    PMF.entropy_map_of_injective μ eFun.symm.injective
  have hholevo : holevoInformation μ' ρ' = holevoInformation μ ρ := by
    rw [← holevoInformation_map_equiv eFun μ' ρ, hmap]
  have hprob (i : ι) : qracProb μ ρ M i = qracProb μ' ρ' M' (e i) := by
    simp only [qracProb, ρ', M', Function.comp_apply, Equiv.symm_apply_apply]
    refine (Fintype.sum_equiv eFun _ _ fun y => ?_).symm
    have hμ' : μ' y = μ (eFun y) := by
      simpa only [μ', Equiv.symm_apply_apply] using
        PMF.map_apply_of_injective μ eFun.symm.injective (eFun y)
    simp only [hμ', eFun, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.symm_symm]
  have hfin := entropy_sub_sum_binEntropy_le_holevoInformation_fin μ' hρ' M'
  rw [hent, hholevo] at hfin
  have hsum : (∑ i : ι, Real.binEntropy (qracProb μ ρ M i) / Real.log 2) =
      ∑ j : Fin (Fintype.card ι), Real.binEntropy (qracProb μ' ρ' M' j) / Real.log 2 :=
    (Finset.sum_congr rfl fun i _ => by rw [hprob i]).trans (Fintype.sum_equiv e _ _ fun _ => rfl)
  rwa [hsum]

end ArbitraryPriorQRAC

/-! ### Subset Nayak counting bounds and general-`p` Pinsker bound -/

section SubsetCounting

/-- Nonemptiness of a QRAC-encoded subset with `p ≥ 1 / 2` forces `0 < |ι|`, `p ≤ 1`, and
`0 < |P|`. -/
private theorem card_pos_and_le_one_of_qrac_avg {ι P : Type*} [Fintype ι]
    [Fintype P] [DecidableEq P]
    {E : Finset (ι → Bool)} (hE : E.Nonempty)
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x ∈ E, IsDensityMatrix (ρ x))
    (M : ι → POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (havg : ∀ x ∈ E, p ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M i).densityProb (ρ x) (x i)) :
    0 < Fintype.card ι ∧ p ≤ 1 ∧ 0 < Fintype.card P := by
  obtain ⟨x₀, hx₀⟩ := hE
  have : Nonempty P := nonempty_of_isDensityMatrix (hρ x₀ hx₀)
  have hcardP : 0 < Fintype.card P := Fintype.card_pos
  have hcardι : 0 < Fintype.card ι := by
    by_contra hle
    have h := havg x₀ hx₀
    rw [Nat.eq_zero_of_not_pos hle, Nat.cast_zero, _root_.inv_zero, zero_mul] at h
    linarith
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcardι
  have hp1 : p ≤ 1 := by
    have hsum : ∑ i : ι, (M i).densityProb (ρ x₀) (x₀ i) ≤ (Fintype.card ι : ℝ) := by
      calc ∑ i : ι, (M i).densityProb (ρ x₀) (x₀ i)
          ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => densityProb_le_one (hρ x₀ hx₀) (M i) (x₀ i)
        _ = (Fintype.card ι : ℝ) := by simp only [Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hι_pos.le)
    rw [inv_mul_cancel₀ hι_pos.ne'] at hmul
    exact (havg x₀ hx₀).trans hmul
  exact ⟨hcardι, hp1, hcardP⟩

private theorem qracProb_uniformOfFinset {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P] {E : Finset (ι → Bool)} (hE : E.Nonempty)
    (ρ ρ' : (ι → Bool) → Matrix P P ℂ) (hagree : ∀ x ∈ E, ρ' x = ρ x)
    (M : ι → POVM Bool P) (i : ι) :
    qracProb (PMF.uniformOfFinset E hE) ρ' M i =
      (E.card : ℝ)⁻¹ * ∑ x ∈ E, (M i).densityProb (ρ x) (x i) := by
  rw [qracProb, Finset.mul_sum]
  have hterm (x : ι → Bool) :
      (PMF.uniformOfFinset E hE x).toReal * (M i).densityProb (ρ' x) (x i) =
        if x ∈ E then (E.card : ℝ)⁻¹ * (M i).densityProb (ρ x) (x i) else 0 := by
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, hagree x hx, PMF.uniformOfFinset_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    · simp only [hx, ↓reduceIte, PMF.uniformOfFinset_apply, ENNReal.toReal_zero, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Subset Nayak QRAC counting bound (dimension form)** (generalizing [Nayak1999]): if a
nonempty subset `E : Finset (ι → Bool)` has a quantum encoding `ρ : (ι → Bool) → Matrix P P ℂ`
and two-outcome POVMs `M` achieving average per-bit recovery probability at least `p ≥ 1 / 2` on
every `x ∈ E`, then `log₂ |E| ≤ log₂ |P| + |ι| · h₂(p)`. -/
theorem card_subset_le_logb_card_of_qrac_avg {ι P : Type*} [Fintype ι]
    [Fintype P] [DecidableEq P]
    {E : Finset (ι → Bool)} (hE : E.Nonempty)
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x ∈ E, IsDensityMatrix (ρ x))
    (M : ι → POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (havg : ∀ x ∈ E, p ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M i).densityProb (ρ x) (x i)) :
    Real.logb 2 (E.card : ℝ) ≤
      Real.logb 2 (Fintype.card P) + (Fintype.card ι : ℝ) * (Real.binEntropy p / Real.log 2) := by
  classical
  obtain ⟨hcardι, hp1, _⟩ := card_pos_and_le_one_of_qrac_avg hE hρ M hp havg
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcardι
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  let ρ' (x : ι → Bool) : Matrix P P ℂ := if x ∈ E then ρ x else ρ hE.choose
  have hρ' (x : ι → Bool) : IsDensityMatrix (ρ' x) := by
    by_cases hx : x ∈ E
    · simpa only [ρ', hx, ↓reduceIte] using hρ x hx
    · simpa only [ρ', hx, ↓reduceIte] using hρ hE.choose hE.choose_spec
  let μ : PMF (ι → Bool) := PMF.uniformOfFinset E hE
  have hmain := (entropy_sub_sum_binEntropy_le_holevoInformation μ hρ' M).trans
    (holevoInformation_le_logb_card μ hρ')
  rw [PMF.entropy_uniformOfFinset E hE] at hmain
  have hprob_eq (i : ι) :
      qracProb μ ρ' M i = (E.card : ℝ)⁻¹ * ∑ x ∈ E, (M i).densityProb (ρ x) (x i) :=
    qracProb_uniformOfFinset hE ρ ρ' (fun x hx => by simp [ρ', hx]) M i
  set pbar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, qracProb μ ρ' M i
  have hp_le_pbar : p ≤ pbar := by
    have hswap : pbar = (E.card : ℝ)⁻¹ *
        ∑ x ∈ E, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M i).densityProb (ρ x) (x i)) := by
      simp only [pbar, hprob_eq, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := E)]
      rw [mul_left_comm, Finset.mul_sum]
    rw [hswap]
    calc p = (E.card : ℝ)⁻¹ * ∑ _x ∈ E, p := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hE_pos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => havg x hx)
            (inv_nonneg.mpr hE_pos.le)
  have hpbar_le_one : pbar ≤ 1 := by
    rw [show pbar = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, qracProb μ ρ' M i from rfl,
      inv_mul_le_iff₀ hN_pos, mul_one]
    exact (Finset.sum_le_sum fun i _ => qracProb_le_one μ hρ' M i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
  have hjensen : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.binEntropy (qracProb μ ρ' M i) ≤
      Real.binEntropy pbar := by
    have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum
      (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (p := fun i => qracProb μ ρ' M i) (fun _ _ => inv_nonneg.mpr hN_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne'])
      (fun i _ => ⟨qracProb_nonneg μ hρ' M i, qracProb_le_one μ hρ' M i⟩)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hJ
  have hanti : Real.binEntropy pbar ≤ Real.binEntropy p :=
    Real.binEntropy_strictAntiOn.antitoneOn
      ⟨by linarith, hp1⟩ ⟨by linarith, hpbar_le_one⟩ hp_le_pbar
  have hsum_le : ∑ i : ι, Real.binEntropy (qracProb μ ρ' M i) / Real.log 2 ≤
      (Fintype.card ι : ℝ) * (Real.binEntropy p / Real.log 2) := by
    have h1 := mul_le_mul_of_nonneg_left (hjensen.trans hanti) hN_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h1
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hlog2.le
  linarith

/-- **Subset Nayak QRAC counting bound (`a`-qubit form)** (generalizing [Nayak1999]): if a
nonempty subset `E : Finset (ι → Bool)` has a quantum encoding `ρ` into a Hilbert space `ℂ^P`
with `|P| ≤ 2 ^ a` and two-outcome POVMs `M` achieving average per-bit recovery probability at
least `p ≥ 1 / 2` on every `x ∈ E`, then `log₂ |E| ≤ a + |ι| · h₂(p)`. -/
theorem card_subset_le_of_qrac_avg {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq P]
    {a : ℕ} (hdim : Fintype.card P ≤ 2 ^ a)
    {E : Finset (ι → Bool)} (hE : E.Nonempty)
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x ∈ E, IsDensityMatrix (ρ x))
    (M : ι → POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (havg : ∀ x ∈ E, p ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M i).densityProb (ρ x) (x i)) :
    Real.logb 2 (E.card : ℝ) ≤
      (a : ℝ) + (Fintype.card ι : ℝ) * (Real.binEntropy p / Real.log 2) := by
  obtain ⟨_, _, hcardP⟩ := card_pos_and_le_one_of_qrac_avg hE hρ M hp havg
  have hP_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr hcardP
  have hlog : Real.logb 2 (Fintype.card P) ≤ a := by
    calc Real.logb 2 (Fintype.card P)
        ≤ Real.logb 2 ((2 : ℝ) ^ a) :=
          Real.logb_le_logb_of_le one_lt_two hP_pos (by exact_mod_cast hdim)
      _ = a := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact (card_subset_le_logb_card_of_qrac_avg hE hρ M hp havg).trans (by linarith)

/-- Pinsker's quadratic lower bound on the binary entropy gap in nats (`CoverThomas2006`),
derived from `Cslib.Probability.two_mul_sq_le_binaryKL`. -/
theorem two_mul_sub_half_sq_le_log_two_sub_binEntropy {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - Real.binEntropy p := by
  have h := two_mul_sq_le_binaryKL ⟨hp0, hp1⟩ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [binaryKL_eq_mul_log (by norm_num) (by norm_num)] at h
  have hterm (t : ℝ) : t * Real.log (t / (1 / 2)) = t * Real.log 2 - Real.negMulLog t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [show t / (1 / 2 : ℝ) = t * 2 by ring, Real.log_mul ht two_ne_zero, Real.negMulLog]
      ring
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hterm p, hterm (1 - p)] at h
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

/-- **General-`p` Pinsker subset QRAC counting bound** (generalizing [Nayak1999]): any subset
`E : Finset (ι → Bool)` with a quantum encoding `ρ : (ι → Bool) → Matrix P P ℂ` and two-outcome
POVMs `M` achieving average per-bit recovery probability at least `p ≥ 1 / 2` on every `x ∈ E`
satisfies `|E| ≤ |P| · 2 ^ |ι| · exp (-2 (p - 1 / 2)² |ι|)`. -/
theorem card_subset_le_of_qrac_pinsker {ι P : Type*} [Fintype ι]
    [Fintype P] [DecidableEq P]
    {E : Finset (ι → Bool)}
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x ∈ E, IsDensityMatrix (ρ x))
    (M : ι → POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (havg : ∀ x ∈ E, p ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M i).densityProb (ρ x) (x i)) :
    (E.card : ℝ) ≤
      (Fintype.card P : ℝ) * (2 : ℝ) ^ (Fintype.card ι) *
        Real.exp (-2 * (p - 1 / 2) ^ 2 * Fintype.card ι) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨_, hp1, hcardP⟩ := card_pos_and_le_one_of_qrac_avg hE hρ M hp havg
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
    have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr hcardP
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog := card_subset_le_logb_card_of_qrac_avg hE hρ M hp havg
    have hmul : Real.log (E.card : ℝ) ≤
        Real.log (Fintype.card P : ℝ) + (Fintype.card ι : ℝ) * Real.binEntropy p := by
      have h := mul_le_mul_of_nonneg_right hlog hlog2.le
      simp only [Real.logb, add_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at h
      exact h
    have hpinsker := mul_le_mul_of_nonneg_left
      (two_mul_sub_half_sq_le_log_two_sub_binEntropy (by linarith) hp1)
      (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)
    have hexp := Real.exp_le_exp.mpr (show Real.log (E.card : ℝ) ≤
        Real.log (Fintype.card P : ℝ) + (Fintype.card ι : ℝ) * Real.log 2 +
          (-2 * (p - 1 / 2) ^ 2 * Fintype.card ι) by linarith)
    rwa [Real.exp_log hE_pos, Real.exp_add, Real.exp_add, Real.exp_log hP_pos,
      Real.exp_natCast_mul, Real.exp_log two_pos] at hexp

end SubsetCounting

end Cslib.Quantum
