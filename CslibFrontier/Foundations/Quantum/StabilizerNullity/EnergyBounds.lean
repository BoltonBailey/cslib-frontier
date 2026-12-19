/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.Circuit
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer-nullity and adaptive `T`-gate energy lower bounds

Pure-state and adaptive Clifford + `T` energy lower bounds on hyperbolic `(P₁ + P₂) / √2` check
Hamiltonians, with instantiations for Kitaev's `T`-twisted 2D toric code and the 1-local
`magicLocalHamiltonian`.

## Main definitions

* `Cslib.Quantum.magicProductState`, `Cslib.Quantum.magicLocalHamiltonian`

## Main results

* `Cslib.Quantum.pauliSymp_eq_one_of_scaled_sum_sq_eq_one`
* `Cslib.Quantum.stabilizerNullity_energy_lb`, `Cslib.Quantum.adaptive_tGate_energy_lb`
* `Cslib.Quantum.toricTwisted_adaptive_tGate_lb`
* `Cslib.Quantum.magicLocalHamiltonian_commuting`,
  `Cslib.Quantum.magicLocalHamiltonian_frustrationFree`,
  `Cslib.Quantum.magicLocalHamiltonian_adaptive_tGate_lb`
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-! ### Ancilla lifting and general energy lower bounds -/

/-- Lift an `n`-qubit Pauli vector to `n + a` qubits by padding with identity on ancillas. -/
private def liftPauliVec (n a : ℕ) (p : PauliVec n) : PauliVec (n + a) :=
  (Fin.append p.1 (0 : Fin a → ZMod 2), Fin.append p.2 (0 : Fin a → ZMod 2))

private lemma pauliSymp_liftPauliVec (n a : ℕ) (p q : PauliVec n) :
    pauliSymp (liftPauliVec n a p) (liftPauliVec n a q) = pauliSymp p q := by
  unfold pauliSymp liftPauliVec
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma trace_hermPauliOp_partialTraceAnc {n a : ℕ} (p : PauliVec n)
    (ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    (hermPauliOp p * partialTraceAnc n a ρ).trace =
      (hermPauliOp (liftPauliVec n a p) * ρ).trace := by
  have hy : yCount (liftPauliVec n a p) = yCount p := by
    rw [yCount, yCount, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp [liftPauliVec]
  have hentry (x y : Fin n → Bool) (z₁ z₂ : Fin a → Bool) :
      hermPauliOp (liftPauliVec n a p) (Fin.append x z₁) (Fin.append y z₂) =
        if z₁ = z₂ then hermPauliOp p x y else 0 := by
    rw [hermPauliOp, hermPauliOp, hy, ← pauliString, ← pauliString]
    simp only [Matrix.smul_apply, pauliString_apply, smul_eq_mul]
    have hadd : Fin.append x z₁ + (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1 =
        Fin.append (x + (toZModSpace (Fin n)).symm p.1) z₁ :=
      funext <| Fin.addCases
        (fun i => by simp only [Pi.add_apply, Fin.append_left, liftPauliVec,
          toZModSpace_symm_apply])
        (fun j => by simp only [Pi.add_apply, Fin.append_right, liftPauliVec,
          toZModSpace_symm_apply, Pi.zero_apply, show bitEquiv 0 = (0 : Bool) from rfl, add_zero])
    have hiff :
        (Fin.append y z₂ =
          Fin.append x z₁ + (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1) ↔
        (y = x + (toZModSpace (Fin n)).symm p.1 ∧ z₁ = z₂) := by
      rw [hadd]
      simpa only [Fin.appendEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, eq_comm (a := z₂)] using
        (Fin.appendEquiv n a).injective.eq_iff
          (a := (y, z₂)) (b := (x + (toZModSpace (Fin n)).symm p.1, z₁))
    have hdot : (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).2 ⬝ᵥ Fin.append y z₂ =
        (toZModSpace (Fin n)).symm p.2 ⬝ᵥ y := by
      rw [dotProduct, dotProduct, Fin.sum_univ_add]
      simp only [liftPauliVec, toZModSpace_symm_apply, Fin.append_left, Fin.append_right,
        Pi.zero_apply, show bitEquiv 0 = (0 : Bool) from rfl, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [if_congr hiff rfl rfl, hdot]
    split_ifs <;> simp_all
  rw [Matrix.trace, Matrix.trace, ← (Fin.appendEquiv n a).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, partialTraceAnc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (Fin.appendEquiv n a).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma trace_anticommute_stabilizer_zero {N : ℕ} {ψ : Qubits N} {q p : PauliVec N}
    (hq : IsPauliStabilizer ψ q) (hanti : pauliSymp q p ≠ 0) :
    (hermPauliOp p * pureState ψ).trace = 0 := by
  rcases hq with ⟨sq, hsq⟩
  have hQψ : hermPauliOp q * pureState ψ * hermPauliOp q = pureState ψ := by
    nth_rw 2 [← (hermPauliOp_isHermitian q).eq]
    rw [mul_pureState_mul_conjTranspose,
      show WithLp.toLp 2 (hermPauliOp q *ᵥ ψ.ofLp) = (if sq then (-1 : ℂ) else 1) • ψ from
        WithLp.ofLp_injective _ hsq,
      pureState_smul_of_norm_eq_one _ (by cases sq <;> simp)]
  have hQP := hermPauliOp_mul_comm_iff q p
  rw [ite_eq_right hanti, neg_one_smul] at hQP
  have hneg : (hermPauliOp p * pureState ψ).trace = -(hermPauliOp p * pureState ψ).trace := by
    conv_lhs => rw [← hQψ, ← Matrix.mul_assoc (hermPauliOp p)]
    rw [Matrix.trace_mul_cycle, hQP, Matrix.neg_mul, Matrix.trace_neg, ← Matrix.mul_assoc,
      Matrix.mul_assoc (hermPauliOp p), hermPauliOp_mul_self, Matrix.mul_one]
  exact (mul_eq_zero.mp (by linear_combination hneg :
    (2 : ℂ) * (hermPauliOp p * pureState ψ).trace = 0)).resolve_left two_ne_zero

private lemma two_sub_sqrt2_div_four_pos : 0 < (2 - Real.sqrt 2) / 4 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  linarith

private lemma scaled_sum_pauli_sq {n : ℕ} (P Q : PauliVec n) :
    ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) *
      ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) =
      1 + (1 / 2 : ℂ) • (hermPauliOp P * hermPauliOp Q + hermPauliOp Q * hermPauliOp P) := by
  have hsq2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    have hrt : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    rw [one_div_mul_one_div, hrt]
  have hmul : (hermPauliOp P + hermPauliOp Q) * (hermPauliOp P + hermPauliOp Q) =
      (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (hermPauliOp P * hermPauliOp Q + hermPauliOp Q * hermPauliOp P) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hermPauliOp_mul_self, hermPauliOp_mul_self,
      two_smul]
    abel
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2, hmul, smul_add, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- If `(hermPauliOp P + hermPauliOp Q) / √2` squares to `1`, then `P` and `Q` anticommute
(`pauliSymp P Q = 1`). -/
theorem pauliSymp_eq_one_of_scaled_sum_sq_eq_one {n : ℕ} {P Q : PauliVec n}
    (hsq : ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) *
      ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) = 1) :
    pauliSymp P Q = 1 := by
  refine (ZMod.eq_zero_or_one (pauliSymp P Q)).resolve_left fun h0 => ?_
  have hcomm : hermPauliOp Q * hermPauliOp P = hermPauliOp P * hermPauliOp Q := by
    simpa only [pauliSymp_comm, h0, ↓reduceIte, one_smul] using hermPauliOp_mul_comm_iff Q P
  rw [scaled_sum_pauli_sq, hcomm, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hsq
  have hAB : hermPauliOp P * hermPauliOp Q = 0 := add_left_cancel (hsq.trans (add_zero 1).symm)
  have h10 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
    rw [show (1 : Matrix _ _ ℂ) = hermPauliOp P * (hermPauliOp P * hermPauliOp Q) * hermPauliOp Q by
        simp only [← Matrix.mul_assoc (hermPauliOp P), hermPauliOp_mul_self, Matrix.one_mul],
      hAB, Matrix.mul_zero, Matrix.zero_mul]
  simpa using congrFun (congrFun h10 (fun _ => false)) (fun _ => false)

/-- **Stabilizer-Nullity Energy Lower Bound (pure-state form):**
If `H : CheckHamiltonian n m` has `K` distinct checks `(P₁ i + P₂ i) / √2` with
`ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0` for `i ≠ j` (anticommutation `ω(P₁ i, P₂ i) = 1` is derived
from `H.sq_eq_one` and `hchk`, and `ω(P₂ i, P₂ j) = 0` is not required), then every unit state `ψ`
on `n + a` qubits satisfies
`H.energy (systemReducedState n a ψ) ≥ (max 0 (K - stabilizerNullity ψ) / m) * ((2 - √2) / 4)`. -/
theorem stabilizerNullity_energy_lb {n m a K : ℕ} (H : CheckHamiltonian n m)
    (chk : Fin K ↪ Fin m) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks (chk i) =
      (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i)))
    {ψ : Qubits (n + a)} (hψ : ‖ψ‖ = 1) :
    (max (0 : ℝ) ((K : ℝ) - (stabilizerNullity ψ : ℝ)) / (m : ℝ)) *
        ((2 - Real.sqrt 2) / 4) ≤
      H.energy (systemReducedState n a ψ) := by
  classical
  set ρ := systemReducedState n a ψ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_systemReducedState hψ
  set B := Finset.univ.filter fun i : Fin K =>
    ∀ q ∈ stabilizerSubspace ψ,
      pauliSymp q (liftPauliVec n a (P₁ i)) = 0 ∧ pauliSymp q (liftPauliVec n a (P₂ i)) = 0
  have hB_le : B.card ≤ stabilizerNullity ψ := by
    have hdim := isotropic_centralizer_dim_le (fun i => liftPauliVec n a (P₁ i))
      (fun i => liftPauliVec n a (P₂ i))
      (fun i => pauliSymp_liftPauliVec n a _ _ ▸
        pauliSymp_eq_one_of_scaled_sum_sq_eq_one (hchk i ▸ H.sq_eq_one (chk i)))
      (fun i j hne => by simpa only [pauliSymp_liftPauliVec] using hcomm i j hne)
      (stabilizerSubspace ψ) (stabilizerSubspace_isotropic ψ) B
      (fun i hi => (Finset.mem_filter.mp hi).2)
    have := finrank_stabilizerSubspace_le ψ
    unfold stabilizerNullity
    omega
  have hdef_ge : ∀ i ∈ Bᶜ, (2 - Real.sqrt 2) / 4 ≤ checkDefect (H.checks (chk i)) ρ := by
    intro i hi
    obtain ⟨q, hqS, hanti⟩ : ∃ q ∈ stabilizerSubspace ψ,
        pauliSymp q (liftPauliVec n a (P₁ i)) ≠ 0 ∨ pauliSymp q (liftPauliVec n a (P₂ i)) ≠ 0 := by
      simpa [B, imp_iff_not_or] using hi
    have hq_stab :=
      (mem_stabilizerSubspace_iff (norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)) q).mp hqS
    have hzero {P : PauliVec n} (h : pauliSymp q (liftPauliVec n a P) ≠ 0) :
        (hermPauliOp P * ρ).trace.re = 0 := by
      rw [show ρ = partialTraceAnc n a (pureState ψ) from rfl, trace_hermPauliOp_partialTraceAnc,
        trace_anticommute_stabilizer_zero hq_stab h, Complex.zero_re]
    have hle1 (P : PauliVec n) : (hermPauliOp P * ρ).trace.re ≤ 1 :=
      (abs_le.mp (abs_trace_mul_le_one (hermPauliOp_isHermitian P)
        (hermPauliOp_mul_self P) hρ)).2
    have hsum_le : (hermPauliOp (P₁ i) * ρ).trace.re + (hermPauliOp (P₂ i) * ρ).trace.re ≤ 1 := by
      rcases hanti with h | h
      · simpa only [hzero h, zero_add] using hle1 (P₂ i)
      · simpa only [hzero h, add_zero] using hle1 (P₁ i)
    have hbd_re : (H.checks (chk i) * ρ).trace.re ≤ 1 / Real.sqrt 2 := by
      rw [hchk i, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        show (1 / (Real.sqrt 2 : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) from by simp,
        Complex.re_ofReal_mul, Complex.add_re]
      exact mul_le_of_le_one_right (by positivity) hsum_le
    rw [checkDefect_eq hρ]
    have hsq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp
      exact (Real.sq_sqrt zero_le_two).symm
    linarith
  rw [H.energy_eq_avg_checkDefect, div_mul_eq_mul_div]
  have hsum_ge : ((Bᶜ.card : ℕ) : ℝ) * ((2 - Real.sqrt 2) / 4) ≤
      ∑ j : Fin m, checkDefect (H.checks j) ρ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum hdef_ge).trans ?_
    rw [← Finset.sum_image (f := fun j => checkDefect (H.checks j) ρ)
      fun _ _ _ _ h => chk.injective h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      checkDefect_nonneg (H.isHermitian j) (H.sq_eq_one j) hρ
  have hcast : (B.card : ℝ) + (Bᶜ.card : ℝ) = (K : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl B).trans (Fintype.card_fin K)
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (max_le (Nat.cast_nonneg _)
      (by linarith [Nat.cast_le (α := ℝ).mpr hB_le])) two_sub_sqrt2_div_four_pos.le).trans hsum_ge)
    (Nat.cast_nonneg m)

/-- **Adaptive Clifford + `T` Energy Lower Bound:**
If `H : CheckHamiltonian n m` has `K` distinct checks `(P₁ i + P₂ i) / √2` with
`ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0` for `i ≠ j` (anticommutation `ω(P₁ i, P₂ i) = 1` follows from
`H.sq_eq_one` and `hchk`, and `ω(P₂ i, P₂ j) = 0` is not required), then every adaptive
Clifford + `T` circuit on `n + a` qubits using at most `t` `T`-gates per path obeys
`H.energy (C.outputSystemState n a) ≥ (max 0 (K - t) / m) * ((2 - √2) / 4)`. -/
theorem adaptive_tGate_energy_lb {n m a K t : ℕ} (H : CheckHamiltonian n m)
    (chk : Fin K ↪ Fin m) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks (chk i) =
      (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i)))
    (C : AdaptiveCliffordT (n + a) t) :
    (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (m : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
      H.energy (C.outputSystemState n a) := by
  set B : ℝ := (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (m : ℝ)) * ((2 - Real.sqrt 2) / 4)
  have hge_list : ∀ l : List (ℝ × Qubits (n + a)),
      (∀ b ∈ l, 0 ≤ b.1 ∧ B ≤ H.energy (systemReducedState n a b.2)) →
      B * (l.map Prod.fst).sum ≤
        H.energy (partialTraceAnc n a (l.map fun b => (b.1 : ℂ) • pureState b.2).sum) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [CheckHamiltonian.energy, show partialTraceAnc n a (0 : Matrix _ _ ℂ) = 0 from
        Matrix.ext fun _ _ => by simp [partialTraceAnc]]
    | cons a' l ih =>
      intro hl
      obtain ⟨ha1, ha2⟩ := hl a' List.mem_cons_self
      have ihl := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hpt : partialTraceAnc n a ((a'.1 : ℂ) • pureState a'.2 +
          (l.map fun b => (b.1 : ℂ) • pureState b.2).sum) =
          (a'.1 : ℂ) • systemReducedState n a a'.2 +
          partialTraceAnc n a (l.map fun b => (b.1 : ℂ) • pureState b.2).sum :=
        Matrix.ext fun x y => by
          simp only [partialTraceAnc, systemReducedState, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [hpt, CheckHamiltonian.energy, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      change B * a'.1 + B * (l.map Prod.fst).sum ≤
        a'.1 * H.energy (systemReducedState n a a'.2) +
          H.energy (partialTraceAnc n a (l.map fun b => (b.1 : ℂ) • pureState b.2).sum)
      nlinarith
  have hres := hge_list (C.branches (ket (fun _ => false))) fun b hb => by
    obtain ⟨hp, hn, hnu⟩ := stabilizerNullity_adaptive_le C b hb
    have hmax : max (0 : ℝ) ((K : ℝ) - (t : ℝ)) ≤
        max (0 : ℝ) ((K : ℝ) - (stabilizerNullity b.2 : ℝ)) :=
      max_le_max_left 0 (by linarith [Nat.cast_le (α := ℝ).mpr hnu])
    exact ⟨hp.le, (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmax (Nat.cast_nonneg m))
      two_sub_sqrt2_div_four_pos.le).trans (stabilizerNullity_energy_lb H chk P₁ P₂ hcomm hchk hn)⟩
  rwa [StabilizerNullity.branches_sum_fst, mul_one] at hres

/-! ### `T`-twisted 2D toric code and magic local Hamiltonian -/

/-- **Unconditional Linear Adaptive `T`-Gate Lower Bound on `toricTwistedHamiltonian L`:**
For all `L ≥ 1` (nontrivial for `L ≥ 3`), all ancilla counts `a`, and every adaptive Clifford + `T`
circuit on `2 L² + a` qubits achieving energy `≤ ((L / 3)² / (4 L²)) * ((2 - √2) / 4)`, we have
`((L / 3)² : ℝ) / 2 ≤ t`. -/
theorem toricTwisted_adaptive_tGate_lb {L a t : ℕ} (hL : 1 ≤ L)
    (C : AdaptiveCliffordT (2 * L * L + a) t)
    (henergy : (toricTwistedHamiltonian L).energy (C.outputSystemState (2 * L * L) a) ≤
      ((((L / 3) ^ 2 : ℕ) : ℝ) / (4 * (L : ℝ) * (L : ℝ))) * ((2 - Real.sqrt 2) / 4)) :
    ((((L / 3) ^ 2 : ℕ) : ℝ) / 2) ≤ (t : ℝ) := by
  let K := (L / 3) * (L / 3)
  let chk : Fin K ↪ Fin (2 * L * L) :=
    ⟨(toricDisjointTriples L).a, toricDisjointTriples_a_injective L⟩
  let P₁ : Fin K → PauliVec (2 * L * L) := fun i =>
    (toZModSpace (Fin (2 * L * L)) (supportVec ((toricDisjointTriples L).starSupp i)), 0)
  let P₂ : Fin K → PauliVec (2 * L * L) := fun i =>
    (toZModSpace (Fin (2 * L * L)) (supportVec ((toricDisjointTriples L).starSupp i)),
      Pi.single ((toricDisjointTriples L).sharedEdge i) 1)
  have hnot_mem : ∀ i j : Fin K, i ≠ j →
      (toricDisjointTriples L).sharedEdge j ∉ (toricDisjointTriples L).starSupp i :=
    fun i j hne h =>
      Finset.disjoint_left.mp (toricDisjointTriples_totalSupport_disjoint L hne)
        (Finset.mem_union_right _ h)
        (Finset.mem_union_right _ (toricDisjointTriples_sharedEdge_mem_starSupp L j))
  have hlb := adaptive_tGate_energy_lb (toricTwistedHamiltonian L) chk P₁ P₂
    (fun i j hne => ⟨by
        simp only [P₁, StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_zero, zero_dotProduct,
          add_zero],
      by
        simp only [P₁, P₂, StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single,
          zero_dotProduct, add_zero, mul_one, toZModSpace_apply, supportVec,
          decide_eq_false_iff_not.mpr (hnot_mem i j hne), bitEquiv_symm_false]⟩)
    (fun i => by
      change (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).a i) = _
      dsimp only [P₁, P₂]
      rw [toricTwistedHamiltonian_checks_a, hermPauliOp_of_X, hermPauliOp_eq_pauliXWithY]
      simp only [supportVec, decide_eq_true_eq]
      exact toricDisjointTriples_sharedEdge_mem_starSupp L i) C
  have hm_pos : (0 : ℝ) < ((2 * L * L : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hK_eq : (K : ℝ) = (((L / 3) ^ 2 : ℕ) : ℝ) := by simp [K, sq]
  have hcomb : max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / ((2 * L * L : ℕ) : ℝ) ≤
      (K : ℝ) / (2 * ((2 * L * L : ℕ) : ℝ)) := by
    have : 4 * (L : ℝ) * (L : ℝ) = 2 * ((2 * L * L : ℕ) : ℝ) := by
      push_cast
      ring
    rw [← hK_eq, this] at henergy
    nlinarith [hlb, henergy, two_sub_sqrt2_div_four_pos]
  rw [div_le_iff₀ hm_pos] at hcomb
  have : (K : ℝ) / (2 * ((2 * L * L : ℕ) : ℝ)) * ((2 * L * L : ℕ) : ℝ) = (K : ℝ) / 2 := by
    field_simp
  have hmax : (K : ℝ) - (t : ℝ) ≤ (K : ℝ) / 2 := (le_max_right 0 _).trans (by linarith)
  linarith

/-- The `K`-qubit magic product state `|T⟩^{⊗K}` where `|T⟩ = (|0⟩ + ζ₈ |1⟩) / √2`. -/
@[expose] noncomputable def magicProductState (K : ℕ) : Qubits K :=
  WithLp.toLp 2 fun x : Fin K → Bool =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * ∏ i : Fin K, if x i then zeta8 else 1

private lemma norm_zeta8 : ‖zeta8‖ = 1 := by
  have h1 : ‖zeta8‖ ^ 2 = 1 := by
    have hc := zeta8_mul_star
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  nlinarith [norm_nonneg zeta8]

/-- Entrywise norm of `magicProductState K`. -/
theorem StabilizerNullity.norm_magicProductState_entry (K : ℕ) (x : Fin K → Bool) :
    ‖(magicProductState K).ofLp x‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
  dsimp only [magicProductState]
  have hprod : ‖∏ i : Fin K, if x i then zeta8 else (1 : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [norm_zeta8]
  rw [norm_mul, hprod, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

/-- `magicProductState K` is a unit vector. -/
theorem StabilizerNullity.norm_magicProductState (K : ℕ) : ‖magicProductState K‖ = 1 := by
  have hsq : ‖magicProductState K‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin K → Bool) : ‖(magicProductState K).ofLp x‖ ^ 2 = (2 : ℝ)⁻¹ ^ K := by
      rw [StabilizerNullity.norm_magicProductState_entry, ← pow_mul, mul_comm K 2, pow_mul,
        inv_pow, Real.sq_sqrt zero_le_two]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  nlinarith [norm_nonneg (magicProductState K)]

/-- The 1-local hyperbolic check `(X_i + Y_i) / √2` on wire `i` is Hermitian. -/
theorem scaled_sum_single_XY_isHermitian {N : ℕ} (i : Fin N) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) +
        hermPauliOp (Pi.single i 1, Pi.single i 1))).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (hermPauliOp_isHermitian _).eq,
    (hermPauliOp_isHermitian _).eq]
  congr 1
  simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The 1-local hyperbolic check `(X_i + Y_i) / √2` on wire `i` squares to `1`. -/
theorem scaled_sum_single_XY_sq_eq_one {N : ℕ} (i : Fin N) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) *
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) = 1 := by
  have hsymp : pauliSymp (Pi.single i (1 : ZMod 2), 0) (Pi.single i 1, Pi.single i 1) = 1 := by
    simp only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, Pi.zero_apply,
      Pi.single_eq_same, mul_one, add_zero]
  rw [scaled_sum_pauli_sq, hermPauliOp_mul_comm_iff, hsymp, ite_eq_right one_ne_zero,
    neg_one_smul, neg_add_cancel, smul_zero, add_zero]

/-- The `K`-qubit commuting 1-local magic Hamiltonian `H_T = (1 / K) ∑ᵢ (I - (Xᵢ + Yᵢ)/√2)/2`. -/
@[expose] noncomputable def magicLocalHamiltonian (K : ℕ) : CheckHamiltonian K K where
  checks i :=
    (1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))
  isHermitian := scaled_sum_single_XY_isHermitian
  sq_eq_one := scaled_sum_single_XY_sq_eq_one

/-- `magicLocalHamiltonian K` is commuting. -/
theorem magicLocalHamiltonian_commuting (K : ℕ) : (magicLocalHamiltonian K).IsCommuting := by
  intro i j
  by_cases h : i = j
  · exact h ▸ rfl
  · have hcc (b₁ b₂ : Fin K → ZMod 2) (h1 : b₁ j = 0) (h2 : b₂ i = 0) :
        hermPauliOp (Pi.single i 1, b₁) * hermPauliOp (Pi.single j 1, b₂) =
        hermPauliOp (Pi.single j 1, b₂) * hermPauliOp (Pi.single i 1, b₁) := by
      rw [hermPauliOp_mul_comm_iff, show pauliSymp (Pi.single i 1, b₁) (Pi.single j 1, b₂) = 0 by
        simp [StabilizerNullity.pauliSymp_eq_dotProduct, h1, h2], ite_eq_left rfl, one_smul]
    dsimp only [magicLocalHamiltonian]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      mul_add, add_mul, mul_add, mul_add, hcc 0 0 rfl rfl,
      hcc 0 (Pi.single j 1) rfl (Pi.single_eq_of_ne h 1),
      hcc (Pi.single i 1) 0 (Pi.single_eq_of_ne (Ne.symm h) 1) rfl,
      hcc (Pi.single i 1) (Pi.single j 1) (Pi.single_eq_of_ne (Ne.symm h) 1)
        (Pi.single_eq_of_ne h 1)]
    congr 2
    abel

/-- Any vector `ψ : (Fin N → Bool) → ℂ` satisfying the magic amplitude ratio
`ψ (Function.update x i (!x i)) = (if x i then star zeta8 else zeta8) * ψ x` is a `+1`
eigenvector of `(hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1)) / √2`.
-/
theorem scaled_sum_single_XY_mulVec_eq_self {N : ℕ} (i : Fin N)
    (ψ : (Fin N → Bool) → ℂ)
    (hratio : ∀ x, ψ (Function.update x i (!x i)) = (if x i then star zeta8 else zeta8) * ψ x) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) *ᵥ ψ =
      ψ := by
  have hsingle : toZModSpace (Fin N) (Pi.single i true) = Pi.single i (1 : ZMod 2) :=
    toZModSpace_single i true
  rw [← hsingle, hermPauliOp_of_X, hsingle,
    show hermPauliOp (Pi.single i 1, Pi.single i 1) = pauliXWithY (Pi.single i true) i by
      rw [← hermPauliOp_eq_pauliXWithY (Pi.single_eq_same (M := fun _ => Bool) i true), hsingle],
    Matrix.smul_mulVec, Matrix.add_mulVec]
  ext x
  have hflip_eq : x + Pi.single i true = Function.update x i (!x i) := funext fun k => by
    by_cases hk : k = i <;> simp [Pi.add_apply, hk, Bool.add_eq_xor]
  have hXm : (pauliXPow (Pi.single i true) *ᵥ ψ) x = ψ (Function.update x i (!x i)) := by
    simp [Matrix.mulVec, dotProduct, pauliXPow_apply, hflip_eq]
  have hYm : (pauliXWithY (Pi.single i true) i *ᵥ ψ) x =
      Complex.I * (signVal (!x i) : ℂ) * ψ (Function.update x i (!x i)) := by
    rw [pauliXWithY, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← pauliString,
      Matrix.mulVec, dotProduct]
    simp only [pauliString_apply, hflip_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, single_dotProduct, Bool.mul_eq_and, Bool.true_and, Function.update_self,
      mul_assoc]
  have hcoef : (1 / (Real.sqrt 2 : ℂ)) * (1 + Complex.I * (signVal (!x i) : ℂ)) *
      (if x i then star zeta8 else zeta8) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
    cases x i <;>
      simp only [Bool.not_false, Bool.not_true, signVal_true, signVal_false, Complex.ofReal_neg,
        Complex.ofReal_one, Bool.false_eq_true, ↓reduceIte, zeta8, Complex.star_def, map_div₀,
        map_add, map_one, Complex.conj_I, Complex.conj_ofReal] <;>
      field_simp [hne] <;>
      linear_combination -Complex.I_sq - h2
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hXm, hYm, hratio x]
  linear_combination ψ x * hcoef

/-- Flipping a bit `i ∈ S` scales `tTwistDiag S x` by `star zeta8` (if `x i`) or `zeta8`
(if `!x i`). -/
theorem tTwistDiag_update {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (x : Fin N → Bool) :
    tTwistDiag S (Function.update x i (!x i)) =
      (if x i then star zeta8 else zeta8) * tTwistDiag S x := by
  dsimp only [tTwistDiag]
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  have hrest : (∏ j ∈ S.erase i, if Function.update x i (!x i) j then zeta8 else 1) =
      ∏ j ∈ S.erase i, if x j then zeta8 else 1 :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self]
  cases x i
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← mul_assoc, mul_comm (star zeta8) zeta8, zeta8_mul_star, one_mul]

/-- Every check of `magicLocalHamiltonian K` fixes `magicProductState K`. -/
theorem StabilizerNullity.magicLocalHamiltonian_fixes_magicProductState (K : ℕ) (i : Fin K) :
    (magicLocalHamiltonian K).checks i *ᵥ (magicProductState K).ofLp =
      (magicProductState K).ofLp := by
  refine scaled_sum_single_XY_mulVec_eq_self i _ fun x => ?_
  dsimp only [magicProductState]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * tTwistDiag Finset.univ (Function.update x i (!x i)) =
    _ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * tTwistDiag Finset.univ x)
  rw [tTwistDiag_update (Finset.mem_univ i)]
  ring

/-- `magicLocalHamiltonian K` is frustration-free, with ground state `magicProductState K`. -/
theorem magicLocalHamiltonian_frustrationFree (K : ℕ) :
    (magicLocalHamiltonian K).IsFrustrationFree :=
  ⟨magicProductState K, StabilizerNullity.norm_magicProductState K,
    StabilizerNullity.magicLocalHamiltonian_fixes_magicProductState K⟩

/-- **Adaptive `T`-Gate Lower Bound on `magicLocalHamiltonian K`:**
Every adaptive Clifford + `T` circuit on `K + a` qubits with at most `t` `T`-gates satisfies
`energy(outputSystemState K a) ≥ (max 0 (K - t) / K) * ((2 - √2) / 4)`. -/
theorem magicLocalHamiltonian_adaptive_tGate_lb {K a t : ℕ} (C : AdaptiveCliffordT (K + a) t) :
    (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (K : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
      (magicLocalHamiltonian K).energy (C.outputSystemState K a) := by
  refine adaptive_tGate_energy_lb (magicLocalHamiltonian K) (Function.Embedding.refl (Fin K))
    (fun i => (Pi.single i 1, 0)) (fun i => (Pi.single i 1, Pi.single i 1)) ?_ (fun _ => rfl) C
  intro i j hne
  refine ⟨?_, ?_⟩
  · simp only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_zero, zero_dotProduct,
      add_zero]
  · simp only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, Pi.zero_apply,
      Pi.single_eq_of_ne hne.symm, mul_one, add_zero]

end Cslib.Quantum
