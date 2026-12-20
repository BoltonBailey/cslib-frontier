/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Buckets
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.BucketPotential

/-!
# Circuit Induction and Variance Bounds for the `QCMA` Lower Bound

Combines the greedy block-fixing lemma (`Buckets.lean`) with the one-step quadratic-potential
drop bound (`BucketPotential.lean`) via induction over a forward-only unitary-oracle circuit,
together with the witness-fiber pigeonhole principle, the variance/Cauchy–Schwarz lower bound,
and the NO-side specification averaging bound needed by the headline `QCMA` lower bound in
`SubsetVerification.lean` [Fefferman and Kimmel][FeffermanKimmel2018].

## Main results

* `Cslib.Quantum.avgQuadPot_circuit_drop_le`: a `T`-query forward-only unitary-oracle circuit
  reduces the pivot-averaged quadratic potential `avgQuadPot` by at most `18 * T / √L`.
* `Cslib.Quantum.avgQuadPot_const_eq_four`: initial potential on a constant unit state is `4`.
* `Cslib.Quantum.exists_dense_witness_fiber`: pigeonhole witness fiber of density `≥ 2 ^ (-m)`.
* `Cslib.Quantum.avg_gap_implies_pot_drop`: expected YES–NO acceptance gap `≥ 1 / 3` forces
  expected quadratic-potential drop `≥ 1 / 36`.
* `Cslib.Quantum.avgPivot_accN_le`: NO-side soundness bounds pivot-averaged acceptance by `1 / 3`.

## Implementation notes

This module is imported privately by `SubsetVerification.lean` so the circuit-induction potential
machinery stays internal to the separation proof while `SubsetVerification.lean` serves as the
defining module for the registered headline theorems.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Circuit induction for the pivot-averaged quadratic potential -/

section CircuitInduction

variable {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
  (F : Finset (BucketMap n))

private theorem avgQuadPot_isometry (M : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) :
    avgQuadPot hn J g F (fun σ => M (ψ σ)) = avgQuadPot hn J g F ψ := by
  unfold avgQuadPot avgPivot quadPot quadMix
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← map_sum M, ← map_sum M, ← map_smul M, ← map_smul M, ← map_add M,
    LinearIsometryEquiv.norm_map]

/-- A single forward arity-`n` query instruction (uncontrolled or controlled) drops `avgQuadPot`
by at most `18 / √(2 ^ (n / 2 - 1))`. -/
private theorem avgQuadPot_query_step_drop_le (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (qctrl : Option ℕ) (qwires : List ℕ) (hqlen : qwires.length = n)
    (hqwf : (UnitaryOracleQueryCode.mk false qctrl qwires).WellFormed W)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ)
          [UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩]).eval (ψ σ)) ≤
      18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let A : Fin n ↪ Fin W :=
    (Fin.castOrderIso hqlen.symm).toEmbedding.trans (UnitaryOracleQueryCode.targetEmb hqwf)
  have hcomp (x : Fin n → Bool) (ext : _) : (splitEquiv A).symm (x, ext) ∘ A = x :=
    funext (splitEquiv_symm_apply_wire A x ext)
  cases qctrl with
  | none =>
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A (fun _ => True)
      fun σ x ext => ?_
    simp only [ite_eq_left trivial, UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
      List.filterMap_nil, UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons,
      Circuit.eval_nil]
    have haux : ∀ (k : ℕ) (hk : k = n) (B : Fin k ↪ Fin W)
        (_hB : B = (Fin.castOrderIso hk).toEmbedding.trans A),
        (unitaryEquiv (place B (plantPerm U n σ k)) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext)) := by
      rintro _ rfl B rfl
      rw [show (Fin.castOrderIso rfl).toEmbedding.trans A = A from by ext i; rfl,
        plantPerm_self, eval_place_ofPerm_apply, Equiv.apply_symm_apply, hcomp]
    exact haux qwires.length hqlen (UnitaryOracleQueryCode.targetEmb hqwf) (by ext i; rfl)
  | some cIdx =>
    obtain ⟨hc_lt, hc_not_mem⟩ := hqwf.2.2 cIdx rfl
    have hc_not : ¬∃ i : Fin n, A i = ⟨cIdx, hc_lt⟩ := fun ⟨i, hi⟩ => by
      have hmem : (A i).val ∈ qwires := List.getElem_mem (Fin.cast hqlen.symm i).isLt
      exact hc_not_mem (by rwa [hi] at hmem)
    let cExt : {j : Fin W // ¬∃ i, A i = j} := ⟨⟨cIdx, hc_lt⟩, hc_not⟩
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A
      (fun ext => ext cExt = true) fun σ x ext => ?_
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
    have haux : ∀ (k : ℕ) (hk : k = n) (B' : Fin (k + 1) ↪ Fin W)
        (_h0 : B' 0 = ⟨cIdx, hc_lt⟩)
        (_hsucc : ∀ i : Fin k, B' i.succ = A (Fin.cast hk i)),
        (unitaryEquiv (place B' (Gate.controlledGate (plantPerm U n σ k))) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        if ext cExt = true then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)) := by
      rintro _ rfl B' h0 hsucc
      rw [plantPerm_self, eval_place_controlled_ofPerm_apply A ⟨cIdx, hc_lt⟩
          (fun i hi => hc_not ⟨i, hi⟩) B' h0 hsucc σ (ψ σ),
        splitEquiv_symm_apply_of_not A x ext ⟨cIdx, hc_lt⟩ hc_not]
      cases ext cExt
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply, hcomp]
    exact haux qwires.length hqlen (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
      (Fin.ext rfl) (fun _ => Fin.ext rfl)

/-- A `T`-query forward-only unitary-oracle circuit reduces `avgQuadPot` by at most
`18 * T / √(2 ^ (n / 2 - 1))`. -/
theorem avgQuadPot_circuit_drop_le (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (codes : UnitaryOracleCircuit)
    (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) codes).eval (ψ σ)) ≤
      18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  induction codes generalizing ψ with
  | nil =>
    simp [UnitaryOracleCircuit.toCircuit, UnitaryOracleCircuit.queryCountAt, Circuit.eval_nil]
  | cons inst rest ih =>
    let ψ₁ : Equiv.Perm (Fin n → Bool) → Qubits W := fun σ =>
      (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) [inst]).eval (ψ σ)
    have hsplit (σ : Equiv.Perm (Fin n → Bool)) :
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) (inst :: rest)).eval (ψ σ) =
          (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) rest).eval (ψ₁ σ) := by
      rw [show inst :: rest = [inst] ++ rest from rfl,
        UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append]
    have hih := ih (fun i hi => hwf i (List.mem_cons_of_mem _ hi))
      (fun q hq hlen => hfwd q (List.mem_cons_of_mem _ hq) hlen)
      ψ₁ (fun σ => by simp only [ψ₁, LinearIsometryEquiv.norm_map, hψ σ])
    simp_rw [hsplit]
    by_cases hq : inst.isQueryAt n = true
    · cases inst with
      | gate c => cases hq
      | query q =>
        rcases q with ⟨qinv, qctrl, qwires⟩
        have hqlen : qwires.length = n := by simpa [UnitaryOracleGateCode.isQueryAt] using hq
        have hqinv : qinv = false := hfwd ⟨qinv, qctrl, qwires⟩ List.mem_cons_self hqlen
        subst hqinv
        have hstep := avgQuadPot_query_step_drop_le hn J g F hFne hF_low U qctrl qwires
          hqlen (hwf _ List.mem_cons_self) ψ hψ
        have hcount : UnitaryOracleCircuit.queryCountAt n
            (UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩ :: rest) =
            UnitaryOracleCircuit.queryCountAt n rest + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hqlen]
        rw [hcount, Nat.cast_add, Nat.cast_one]
        linarith [show 18 * ((UnitaryOracleCircuit.queryCountAt n rest : ℝ) + 1) /
            Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) =
          18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) +
            18 * (UnitaryOracleCircuit.queryCountAt n rest : ℝ) /
              Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) by ring]
    · have hcount : UnitaryOracleCircuit.queryCountAt n (inst :: rest) =
          UnitaryOracleCircuit.queryCountAt n rest := by
        simp [UnitaryOracleCircuit.queryCountAt, hq]
      have hψ₁_eq : ψ₁ = fun σ => (UnitaryOracleCircuit.toCircuit W U [inst]).eval (ψ σ) :=
        funext fun σ => congrArg (fun C : Circuit W => C.eval (ψ σ)) <| by
          simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil]
          congr 1
          exact UnitaryOracleGateCode.toPlacedGate?_congr inst fun q hinst =>
            plantPerm_ne U σ (by subst hinst; simpa [UnitaryOracleGateCode.isQueryAt] using hq)
      rw [hcount, ← avgQuadPot_isometry hn J g F (UnitaryOracleCircuit.toCircuit W U [inst]).eval ψ,
        ← hψ₁_eq]
      exact hih

/-- Initial potential on a constant unit state is identically `4`. -/
theorem avgQuadPot_const_eq_four (hF_ne : F.Nonempty)
    {φ : Qubits W} (hφ : ‖φ‖ = 1) :
    avgQuadPot hn J g F (fun _ => φ) = 4 := by
  have hinv_mul (k : ℕ) (hk : 0 < k) : ((k : ℝ)⁻¹ : ℂ) * (k : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')
  have hq4 (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
      quadPot hn J F (fun _ => φ) c π = 4 := by
    unfold quadPot quadMix
    rw [Finset.sum_const, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, hinv_mul _ hF_ne.card_pos,
      hinv_mul _ Fintype.card_pos, one_smul, ← two_smul ℂ φ, norm_smul, Complex.norm_ofNat, hφ,
      mul_one]
    norm_num
  rw [avgQuadPot,
    show quadPot hn J F (fun _ => φ) = fun _ _ => 4 from funext fun c => funext (hq4 c),
    avgPivot_const]

end CircuitInduction

/-! ### Gap-to-potential-drop variance bound and headline `QCMA` lower bound -/

private theorem pointwise_gap_quadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    ∃ x : ℝ, 0 ≤ x ∧
      ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψ (π * yesSwap hn J c h)) (accepting W)) -
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ b : BucketMap n, measureProb (ψ (π * noSwap hn J c b)) (accepting W)) ≤ 4 * x ∧
      4 * x ^ 2 ≤ 4 - quadPot hn J F ψ c π := by
  obtain ⟨hm_le, hvar, h4⟩ := avg_sq_dist_eq_one_sub_norm_sq hF_ne
    (univ_nonempty : (univ : Finset (BucketMap n)).Nonempty)
    (fun h => ψ (π * yesSwap hn J c h))
    (fun b => ψ (π * noSwap hn J c b))
    (fun h _ => hψ _) (fun b _ => hψ _)
  simp only [card_univ] at hm_le hvar h4
  set mid := midVec F (univ : Finset (BucketMap n))
    (fun h => ψ (π * yesSwap hn J c h)) (fun b => ψ (π * noSwap hn J c b))
  let a := (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖
  let b := (Fintype.card (BucketMap n) : ℝ)⁻¹ *
    ∑ u : BucketMap n, ‖ψ (π * noSwap hn J c u) - mid‖
  have hside (s : Finset (BucketMap n)) (hs : s.Nonempty) (f : BucketMap n → Qubits W)
      (hf : ∀ u ∈ s, ‖f u‖ = 1) :
      |(s.card : ℝ)⁻¹ * ∑ u ∈ s, measureProb (f u) (accepting W) -
          measureProb mid (accepting W)| ≤
        2 * ((s.card : ℝ)⁻¹ * ∑ u ∈ s, ‖f u - mid‖) := by
    have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [show measureProb mid (accepting W) =
        (s.card : ℝ)⁻¹ * ∑ _u ∈ s, measureProb mid (accepting W) by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne'],
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      mul_left_comm (2 : ℝ), Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu =>
        abs_measureProb_sub_le (hf u hu) hm_le (accepting W)))
      (inv_nonneg.mpr hpos.le)
  refine ⟨(a + b) / 2, by
      have ha : 0 ≤ a := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have hb : 0 ≤ b := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      linarith,
    ?_, ?_⟩
  · have hY := (abs_le.mp (hside F hF_ne (fun h => ψ (π * yesSwap hn J c h)) fun _ _ => hψ _)).2
    have hN := (abs_le.mp (hside univ univ_nonempty (fun u => ψ (π * noSwap hn J c u))
      fun _ _ => hψ _)).1
    simp only [card_univ] at hN
    dsimp only [a, b] at hY hN ⊢
    linarith
  · have ha_sq : a ^ 2 ≤ (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ ^ 2 :=
      real_avg_sq_le hF_ne _
    have hb_sq : b ^ 2 ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ u : BucketMap n, ‖ψ (π * noSwap hn J c u) - mid‖ ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset (BucketMap n)))
        univ_nonempty (fun u => ‖ψ (π * noSwap hn J c u) - mid‖)
    have hquad : quadPot hn J F ψ c π =
        ‖avgVec F (fun h => ψ (π * yesSwap hn J c h)) +
          avgVec (univ : Finset (BucketMap n)) (fun u => ψ (π * noSwap hn J c u))‖ ^ 2 := by
      simp only [quadPot, quadMix, avgVec, card_univ]
    rw [hquad, ← h4, ← hvar]
    nlinarith [sq_nonneg (a - b)]

/-- Pigeonhole principle: any map `wit : BucketMap n → (Fin m → Bool)` has a fiber of density
at least `2 ^ (-m)`. -/
theorem exists_dense_witness_fiber {n m : ℕ} (wit : BucketMap n → (Fin m → Bool)) :
    ∃ y₀ : Fin m → Bool,
      Fintype.card (Slot n) ^ Fintype.card (Bucket n) ≤
        2 ^ m * (univ.filter fun h : BucketMap n => wit h = y₀).card := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum : ∑ y : Fin m → Bool, (univ.filter fun h : BucketMap n => wit h = y).card =
      Fintype.card (BucketMap n) := by
    have h := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (BucketMap n)))
      (t := (univ : Finset (Fin m → Bool))) (f := wit) (fun _ _ => mem_univ _)).symm
    rwa [card_univ] at h
  have hmul : 2 ^ m * ∑ y : Fin m → Bool,
      (univ.filter fun h : BucketMap n => wit h = y).card <
      ∑ _y : Fin m → Bool, Fintype.card (Slot n) ^ Fintype.card (Bucket n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty fun y _ => hnone y
  rw [hsum, Finset.sum_const, card_univ, smul_eq_mul] at hmul
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hmul
  omega

/-- Variance + Cauchy–Schwarz lower bound: an expected YES–NO acceptance gap of at least `1 / 3`
forces an expected quadratic-potential drop `E[4 - Φ_end] ≥ 1 / 36`. -/
theorem avg_gap_implies_pot_drop {n W : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψEnd : ι → Equiv.Perm (Fin n → Bool) → Qubits W) (hψEnd : ∀ i σ, ‖ψEnd i σ‖ = 1)
    (hgap : 1 / 3 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψEnd i (π * yesSwap hn J c h)) (accepting W)) -
          ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ b : BucketMap n, measureProb (ψEnd i (π * noSwap hn J c b)) (accepting W)))) :
    (1 / 36 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
  have hι_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  choose xval hx_nn hx_gap hx_sq using
    fun i c π => pointwise_gap_quadPot hn J F hF_ne (ψEnd i) (hψEnd i) c π
  let Ex : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i)
  have hEx_ge : 1 / 3 ≤ 4 * Ex := hgap.trans <| by
    rw [show 4 * Ex =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π) by
      simp only [Ex, avgPivot_mul, ← Finset.mul_sum]
      ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => avgPivot_mono hn J g (hx_gap i))
      hι_nn
  have hEx_sq_le : 4 * Ex ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
    have h1 : Ex ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i) ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset ι)) univ_nonempty
        (fun i => avgPivot hn J g (xval i))
    calc 4 * Ex ^ 2
        ≤ 4 * ((Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => xval i c π ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => avgPivot_sq_le hn J g (xval i)) hι_nn)) (by norm_num)
      _ = (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π ^ 2) := by
          simp only [avgPivot_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hι_nn
          conv_rhs => rw [avgQuadPot, ← avgPivot_const hn J g 4, ← avgPivot_sub]
          exact avgPivot_mono hn J g (hx_sq i)
  have hEx_nn : 0 ≤ Ex :=
    mul_nonneg hι_nn (Finset.sum_nonneg fun i _ =>
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun c _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun π _ => hx_nn i c π)))
  nlinarith

/-- On any NO-side family obtained by fixing at most `2 ^ (n - n / 2) / 4` buckets in `J`,
soundness `≤ 1 / 3` on every NO specification bounds the pivot-averaged acceptance by `1 / 3`. -/
theorem avgPivot_accN_le {n : ℕ} (hn : 6 ≤ n) {ι : Type*} [Fintype ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (hJ : 4 * J.card ≤ 2 ^ (n - n / 2))
    (P : ι → Equiv.Perm (Fin n → Bool) → ℝ)
    (hNO : ∀ spec : Bucket n → Bool × Slot n,
      4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2) →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((specPermFinset hn spec).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn spec, P i σ ≤ 1 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
      (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ b : BucketMap n, P i (π * noSwap hn J c b)) ≤ 1 / 3 := by
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n, P i (π * noSwap hn J c b)) =
      (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ((specPermFinset hn (modSpec J g (fun v => (true, b v)))).card : ℝ)⁻¹ *
            ∑ σ ∈ specPermFinset hn (modSpec J g (fun v => (true, b v))), P i σ by
    simpa only [card_univ, noSwap] using
      avg_bucketSwap_eq hn J g (univ : Finset (BucketMap n)) (fun b v => (true, b v)) P]
  calc _ ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ _b : BucketMap n, (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hNO _ ?_)
          (inv_nonneg.mpr hBM_pos.le)
        rwa [show (univ.filter fun v => (modSpec J g (fun v => (true, b v)) v).1 = false) = J by
          ext v
          by_cases hv : v ∈ J <;> simp [modSpec, hv]]
    _ = 1 / 3 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM_pos.ne']

end Cslib.Quantum
