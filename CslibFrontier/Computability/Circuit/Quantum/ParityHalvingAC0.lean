/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Unconditional `QNC⁰/qpoly` and 2-round `QNC⁰` vs. `AC⁰` separation via Parity Halving

This module formalizes an unconditional separation between shallow quantum circuits (`QNC⁰/qpoly`
with a `GHZ` advice state, and 2-round advice-free `QNC⁰` using the depth-3 1D poor man's cat
state, accepting with exact probability `1`) and classical constant-depth polynomial-size
unbounded-fan-in circuits (`AC⁰` / `RAC⁰`, achieving average winning probability at most `1 / 2 + ε`
for every constant depth `d`, polynomially bounded size `S`, and fixed `ε > 0`) for the **Parity
Halving** search problem [WattsKothariSchaefferTal2019], [GrierSchaeffer2020]: given an even-weight
input `x : BitString n` supported on a subset `I ⊆ Fin n`, output `y : BitString n` whose parity
equals `(weight x / 2) % 2`.

## Proof outline

The core `m`-bit `AC⁰` average-case ceiling (`parityHalving_mbit_ac0_avg_win_le`) and Stage 3
affine ceiling (`card_agree_affine_parityHalving_le`) live in
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling` (backed by the Stage 2–3
read-once restriction and Fourier helpers in
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction`). This
module completes the separation in three stages:

1. **Subset domains and finite/randomized `AC⁰` ceilings**: restricting any `n`-input `AC⁰` circuit
   to `I ⊆ Fin n` yields `parityHalving_ac0_avg_win_le` and
   `parityHalving_randomized_ac0_avg_win_le`.
2. **Asymptotic `AC⁰` ceiling and exact-circuit impossibility**: instantiating
   `parityHalving_ac0_avg_win_le` with `s = (log₂ n)² + 2` and `B = 2^(3 ⌊log₂ n / 4⌋)` gives
   `parityHalving_ac0_asymptotic_ceiling` (`≤ 1 / 2 + ε` on any subset `I` with `2 * #I ≥ n`) and
   `parityHalving_ac0_not_exact`.
3. **Shallow quantum upper bounds & headline separations**: instantiating `PoorMansCat` at `p = 2`
   with `parityHalvingPhase = (1, i)` gives exact acceptance probability `1` for both `QNC⁰/qpoly`
   (depth `2`, arity `≤ 2`, `pGHzState 2 n`) and 2-round advice-free `QNC⁰` (Round 1 depth `3`,
   arity `≤ 2`; Round 2 depth `2`, arity `≤ 2`, `n ≤ 2 * #(I z)`), yielding the unconditional
   separations `parityHalving_qnc0QPoly_vs_ac0` and `parityHalving_twoRoundQNC0_vs_twoRoundAC0`.

## Main results

* `Cslib.Quantum.parityHalving_ac0_avg_win_le` and
  `Cslib.Quantum.parityHalving_randomized_ac0_avg_win_le`: finite and randomized `AC⁰` ceilings on
  subsets `I ⊆ Fin n`.
* `Cslib.Quantum.parityHalving_ac0_asymptotic_ceiling`: asymptotic `1 / 2 + ε` ceiling for `AC⁰`
  circuits on subsets of size `≥ n / 2`.
* `Cslib.Quantum.parityHalving_ac0_not_exact`: no constant-depth polynomial-size `AC⁰` family
  solves Parity Halving exactly on subsets of size `≥ n / 2`.
* `Cslib.Quantum.parityHalving_qnc0QPoly_accepts_eq_one` and
  `Cslib.Quantum.parityHalving_twoRoundQNC0_accepts_eq_one`: exact probability-`1` shallow quantum
  protocols.
* `Cslib.Quantum.parityHalving_qnc0QPoly_vs_ac0` and
  `Cslib.Quantum.parityHalving_twoRoundQNC0_vs_twoRoundAC0`: unconditional `QNC⁰/qpoly` vs. `AC⁰`
  and 2-round `QNC⁰` vs. 2-round `AC⁰` separations.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential separation between shallow quantum
  circuits and unbounded fan-in shallow classical circuits*][WattsKothariSchaefferTal2019]
* [D. Grier, L. Schaeffer, *Interactive shallow Clifford circuits: quantum advantage against NC¹
  and beyond*][GrierSchaeffer2020]
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### 1. Subset support, circuit restriction, and finite/randomized `AC⁰` ceilings -/

/-- The even-weight bit strings of length `n` supported on `I : Finset (Fin n)`. -/
@[expose] def evenSupported {n : ℕ} (I : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter fun x => supportedOn I x ∧ parity n x = false

private theorem card_filter_evenSupported {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (P : BitString n → Prop) [DecidablePred P] :
    ((evenSupported I).filter P).card =
      (Finset.univ.filter fun w : BitString I.card =>
        parity I.card w = false ∧ P (embedSupport I e w)).card := by
  have hback {x : BitString n} (hsup : supportedOn I x) :
      embedSupport I e (fun j => x (e j).val) = x :=
    funext fun i => by
      dsimp only [embedSupport]
      split_ifs with hi
      · exact congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩))
      · exact (Bool.eq_false_iff.2 fun hxi => hi (hsup i hxi)).symm
  refine Finset.card_nbij' (fun x j => x (e j).val) (embedSupport I e) (fun x hx => ?_)
    (fun w hw => ?_) (fun x hx => hback (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2.1)
    (fun w _ => funext fun j => by
      simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply])
  · simp only [Finset.mem_coe, evenSupported, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hb := hback hx.1.1
    exact ⟨by rw [← parity_embedSupport I e, hb, hx.1.2], hb.symm ▸ hx.2⟩
  · simp only [Finset.mem_coe, evenSupported, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨⟨supportedOn_embedSupport I e w, (parity_embedSupport I e w).trans hw.1⟩, hw.2⟩

/-- There are `2 ^ (I.card - 1)` even-weight bit strings supported on any nonempty `I`. -/
theorem card_evenSupported {n : ℕ} {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    (evenSupported I).card = 2 ^ (I.card - 1) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  rw [← card_filter_parity_eq_false hI, ← Finset.filter_true (evenSupported I),
    card_filter_evenSupported I e]
  simp only [and_true]

/-- Average-case winning probability of `f : BitString n → BitString n` on Parity Halving over
uniform even-weight inputs supported on `I`. -/
@[expose] noncomputable def parityHalvingAvgWin {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : ℝ :=
  (((evenSupported I).filter fun x => parityHalvingAccepts n x (f x)).card : ℝ) /
    ((evenSupported I).card : ℝ)

/-- `parityHalvingAvgWin` is always at most `1`. -/
theorem parityHalvingAvgWin_le_one {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : parityHalvingAvgWin I f ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Restrict an `n`-input unbounded fan-in circuit `C` to the coordinates in `I` (enumerated by
`e : Fin I.card ≃ I`), hardwiring all coordinates outside `I` to `false` via a single constant
gate. -/
private def restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    Cslib.Circuits.Circuit Unbounded.signature I.card r :=
  let sel : Fin n → Fin (I.card + 1) := fun i =>
    if h : i ∈ I then Fin.castAdd 1 (e.symm ⟨i, h⟩) else Fin.last I.card
  let prep : Cslib.Circuits.Circuit Unbounded.signature I.card (I.card + 1) :=
    (Cslib.Circuits.Circuit.wiring Unbounded.signature id).append
      (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false)
  C.comp ((Cslib.Circuits.Circuit.wiring Unbounded.signature sel).comp prep)

private theorem eval_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) (w : BitString I.card) :
    (restrictUnboundedCircuitToSubset I e C).eval Unbounded.interpretation w =
      C.eval Unbounded.interpretation (embedSupport I e w) := by
  simp only [restrictUnboundedCircuitToSubset, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_wiring, Cslib.Circuits.Circuit.eval_append]
  congr 1
  funext i
  simp only [Function.comp_apply, embedSupport]
  split_ifs with hi
  · simp only [Fin.append_left, Function.comp_id]
  · rw [show Fin.last I.card = Fin.natAdd I.card (0 : Fin 1) from Fin.ext (by simp),
      Fin.append_right, Unbounded.eval_constCircuit]

private theorem size_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).size = C.size + 1 := by
  simp [restrictUnboundedCircuitToSubset, add_comm]

private theorem depth_restrictUnboundedCircuitToSubset_le {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).depth ≤ C.depth + 1 := by
  unfold restrictUnboundedCircuitToSubset
  grw [Circuit.depth_comp_le, Circuit.depth_comp_le, Circuit.depth_append_le,
    Unbounded.depth_constCircuit_le]
  simp only [Circuit.depth_wiring]
  omega

/-- **Finite average-case ceiling for `AC⁰` on Parity Halving over any subset `I ⊆ Fin n`**:
for any unbounded fan-in circuit `C` of size `C.size` and depth `C.depth`, any subset `I` of size
`m = I.card`, and parameters `s ≥ 2`, `B ≥ 2`, `K ≥ 1` with `s * (16 * s + 1) ^ (C.depth + 1) ≤ m`
and `2 * B * K ≤ m / (16 * s + 1) ^ (C.depth + 1)`, the uniform average winning probability on
`evenSupported I` is bounded explicitly. -/
theorem parityHalving_ac0_avg_win_le {n s B K : ℕ}
    (I : Finset (Fin n)) (C : Cslib.Circuits.Circuit Unbounded.signature n n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (C.depth + 1) ≤ I.card)
    (hBK : 2 * B * K ≤ I.card / (16 * s + 1) ^ (C.depth + 1)) :
    parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let C' := restrictUnboundedCircuitToSubset I e C
  have hI1 : 1 ≤ I.card := by nlinarith [Nat.one_le_pow (C.depth + 1) (16 * s + 1) (by omega)]
  have hpow : (16 * s + 1) ^ C'.depth ≤ (16 * s + 1) ^ (C.depth + 1) :=
    Nat.pow_le_pow_right (by omega) (depth_restrictUnboundedCircuitToSubset_le I e C)
  have hdiv : I.card / (16 * s + 1) ^ (C.depth + 1) ≤ I.card / (16 * s + 1) ^ C'.depth :=
    Nat.div_le_div_left hpow (Nat.pow_pos (by omega))
  have hmain := parityHalving_mbit_ac0_avg_win_le C' hs hB hK
    ((Nat.mul_le_mul_left s hpow).trans hm) (hBK.trans hdiv)
  rw [parityHalvingAvgWin, card_evenSupported hI1, card_filter_evenSupported I e]
  simp only [parityHalvingAccepts, weight_embedSupport,
    ← eval_restrictUnboundedCircuitToSubset I e C, Nat.cast_pow, Nat.cast_ofNat]
  rw [size_restrictUnboundedCircuitToSubset] at hmain
  refine hmain.trans ?_
  have : 0 < I.card / (16 * s + 1) ^ (C.depth + 1) := by nlinarith
  gcongr

/-- **Randomized / 2-round `AC⁰` convex-mixture averaging**: if every outcome `ω : Ω` selects a
subset `I ω ⊆ Fin n` of size at least `m` and an `AC⁰` circuit `C ω` of depth `≤ d` and size `≤ S`,
then any convex mixture of their Parity Halving win probabilities obeys the same finite ceiling.
This covers both 1-round randomized `AC⁰` and 2-round randomized `AC⁰` (where Round 1 selects a
monochromatic subset `I ω` of size `≥ m`). -/
theorem parityHalving_randomized_ac0_avg_win_le {Ω : Type*} [Fintype Ω] {n m d S s B K : ℕ}
    (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (I : Ω → Finset (Fin n)) (hI : ∀ ω, m ≤ (I ω).card)
    (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n)
    (hdepth : ∀ ω, (C ω).depth ≤ d) (hsize : ∀ ω, (C ω).size ≤ S)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (d + 1) ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ (d + 1)) :
    ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])
  have hd_pow : (16 * s + 1) ^ ((C ω).depth + 1) ≤ (16 * s + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hdepth ω) 1)
  have hdiv : m / (16 * s + 1) ^ (d + 1) ≤ (I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) :=
    (Nat.div_le_div_right (hI ω)).trans (Nat.div_le_div_left hd_pow (Nat.pow_pos (by omega)))
  refine (parityHalving_ac0_avg_win_le (I ω) (C ω) hs hB hK
    (((Nat.mul_le_mul_left s hd_pow).trans hm).trans (hI ω)) (hBK.trans hdiv)).trans ?_
  have hpos : 0 < m / (16 * s + 1) ^ (d + 1) := by nlinarith
  gcongr
  exact hsize ω

/-! ### 2. Asymptotic `AC⁰` / randomized `AC⁰` ceiling and exact-circuit impossibility -/

/-- **Asymptotic `AC⁰` / `RAC⁰` / 2-round `AC⁰` ceiling for Parity Halving**: for any constant
depth `d`, any polynomially bounded size function `S`, and any `ε > 0`, there exists `n₀` such that
for every `n ≥ n₀`, every subset `I ⊆ Fin n` with `2 * I.card ≥ n`, and every `AC⁰` circuit `C` of
depth `≤ d` and size `≤ S n`, `parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε`
(and hence the same holds for any convex mixture / randomized / 2-round `AC⁰` protocol). -/
theorem parityHalving_ac0_asymptotic_ceiling (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε := by
  obtain ⟨C₀, r, hSbound⟩ := polynomiallyBounded_iff_le.1 hS
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hlt {a b : ℕ} (ha : 0 < a) (hle : M * a ≤ b) : (a : ℝ) / (b : ℝ) < ε / 4 := by
    have hR : (M : ℝ) * a ≤ b := by exact_mod_cast hle
    have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha
    rw [div_lt_iff₀ (by nlinarith [(div_pos (by norm_num) hε).trans hM])]
    nlinarith [(div_lt_iff₀ hε).1 hM]
  let K := 2 * (M + 1)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    (show PolynomiallyBounded fun u =>
      (2 * ((4 * u + 3) ^ 2 + 2) + 16 * (K + M)) * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) +
        M * ((4 * u + 3) ^ 2 + 2) ^ 2 by fun_prop).eventually_lt_two_pow
  set t₀ := max (max (4 * u₀ + 4) (C₀ + r + M + 4)) 16
  refine ⟨2 ^ t₀, fun n hn I hI C hCd hCs => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos t₀) hn
  set t := Nat.log 2 n
  have ht_ge : t₀ ≤ t := by
    simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hn
  have hn_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) n
  set u := t / 4
  set s := (4 * u + 3) ^ 2 + 2
  set B := 2 ^ (3 * u)
  set Q := (16 * s + 1) ^ (d + 1)
  have hpu : (2 * s + 16 * (K + M)) * Q + M * s ^ 2 < 2 ^ u := hu₀ u (by omega)
  have h2m_ge : 2 ^ u * B ≤ 2 * I.card :=
    ((pow_add 2 u (3 * u)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))).trans
      ((Nat.pow_log_le_self 2 hn_pos.ne').trans hI)
  have hI_div_ge : 8 * (K + M) * B ≤ I.card / Q :=
    (Nat.le_div_iff_mul_le (by positivity)).2 <| by
      nlinarith [Nat.mul_le_mul_right B (show 16 * (K + M) * Q ≤ 2 ^ u by nlinarith)]
  have hmain := parityHalving_randomized_ac0_avg_win_le (Ω := Unit) (s := s) (B := B) (K := K)
    (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ => I) (fun _ => le_rfl) (fun _ => C)
    (fun _ => hCd) (fun _ => hCs) (by omega) (Nat.le_self_pow (by omega) 2) (by omega)
    (show s * Q ≤ I.card by nlinarith [Nat.le_mul_of_pos_right (2 ^ u) (by positivity : 0 < B)])
    (show 2 * B * K ≤ I.card / Q by nlinarith)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul] at hmain
  have hterm1 : (Real.sqrt 2)⁻¹ ^ K < ε / 4 := by
    rw [pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, ← one_div]
    simpa using hlt (a := 1) (b := 2 ^ (M + 1)) Nat.one_pos
      (by linarith [Nat.lt_two_pow_self (n := M + 1)])
  have hterm2 : ((S n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s < ε / 4 := by
    have hsz : M * (S n + 1) ≤ 2 ^ (M + (C₀ + 1) + (t + 1) * r) := by
      rw [pow_add, pow_add, pow_mul, mul_assoc]
      exact (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (by nlinarith [hSbound n, Nat.one_le_pow r (n + 1) (by omega)])).trans
        (Nat.mul_le_mul_left _
          (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hn_lt r)))
    simpa using hlt (Nat.succ_pos _) (hsz.trans (Nat.pow_le_pow_right (by omega)
      (by nlinarith [show s = (4 * u + 3) ^ 2 + 2 from rfl, show C₀ + r + M + 4 ≤ t by omega,
        show t ≤ 4 * u + 3 by omega])))
  have hterm3 : (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 < ε / 4 := by
    have hB2 : M * (n * s ^ 2) ≤ B ^ 2 := by
      rw [show B ^ 2 = 2 ^ (5 * u) * 2 ^ u by
          rw [← pow_add, ← pow_mul, show 5 * u + u = 3 * u * 2 by omega],
        mul_left_comm]
      exact Nat.mul_le_mul (hn_lt.le.trans (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)
    simpa using hlt (a := n * s ^ 2) (b := B ^ 2) (by positivity) hB2
  linarith [show 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) < ε / 4 by
    simpa using hlt (a := 4 * B) (b := I.card / Q) (by positivity) (by nlinarith)]

/-- **Exact-circuit impossibility corollary**: no constant-depth, polynomially bounded `AC⁰`
circuit family solves Parity Halving with probability `1` on subsets of size `≥ n / 2` for all
sufficiently large `n`. -/
theorem parityHalving_ac0_not_exact (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        ∃ x ∈ evenSupported I, ¬ parityHalvingAccepts n x (C.eval Unbounded.interpretation x) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS (ε := 1 / 4) (by norm_num)
  refine ⟨max n₀ 2, fun n hn I hI C hCd hCs => ?_⟩
  by_contra! hall
  have hwin := hn₀ n (by omega) I hI C hCd hCs
  rw [parityHalvingAvgWin, Finset.filter_true_of_mem hall, card_evenSupported (by omega),
    div_self (by positivity)] at hwin
  linarith

/-! ### 3. Shallow quantum upper bounds (`QNC⁰/qpoly` & 2-round `QNC⁰`) and separations -/

/-- Phase table `0 ↦ 1, 1 ↦ i` (the controlled-`S` phase) used by the shallow quantum Parity
Halving circuit. -/
private noncomputable def parityHalvingPhase : Fin 2 → ℂ :=
  fun a => if a = 0 then 1 else Complex.I

private theorem norm_parityHalvingPhase (a : Fin 2) : ‖parityHalvingPhase a‖ = 1 := by
  fin_cases a <;> simp [parityHalvingPhase]

/-- Depth-2, arity-`≤ 2`, input-independent coherent Round-2 circuit for `n`-bit Parity Halving
(controlled-`S` layer followed by `H` layer on the `n` data qubits). -/
noncomputable def parityHalvingRound2LayeredCircuit (n : ℕ) :
    List (List (PlacedGate (n + n * Nat.clog 2 2))) :=
  catPhaseQftLayeredCircuit 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Flattened Round-2 circuit for `n`-bit Parity Halving. -/
noncomputable abbrev parityHalvingRound2Circuit (n : ℕ) :
    Circuit (n + n * Nat.clog 2 2) :=
  (parityHalvingRound2LayeredCircuit n).flatten

/-- Extract the `n`-bit Parity Halving output string from the `n` data qubits of Round 2. -/
@[expose] def parityHalvingOutput (n : ℕ) (u : Fin (n + n * Nat.clog 2 2) → Bool) : BitString n :=
  fun i =>
    (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by
      rw [clog_two_two]
      omega⟩)

/-- The Round-2 Parity Halving circuit has depth `2`. -/
theorem parityHalvingRound2LayeredCircuit_depth (n : ℕ) :
    (parityHalvingRound2LayeredCircuit n).length = 2 :=
  catPhaseQftLayeredCircuit_depth 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Every layer of the Round-2 Parity Halving circuit acts on disjoint wires. -/
theorem parityHalvingRound2LayeredCircuit_disjoint (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L :=
  catPhaseQftLayeredCircuit_disjoint 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Every gate of the Round-2 Parity Halving circuit has arity at most `2`. -/
theorem parityHalvingRound2LayeredCircuit_arity (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  exact (catPhaseQftLayeredCircuit_arity 2 n (by omega) parityHalvingPhase
    norm_parityHalvingPhase L hL g hg).trans (by rw [clog_two_two])

/-- Monochromatic subset `I(z) ⊆ Fin n` of size `≥ n / 2` determined by Round-1 bond outcomes
`z : Fin (n - 1) → Fin 2`. -/
noncomputable def parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) : Finset (Fin n) :=
  let c := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose
  Finset.univ.filter fun i => prefixSum 2 n (by omega) z i = c

/-- The monochromatic subset `parityHalvingMonoSubset n z` contains at least half of all `n`
coordinates. -/
theorem card_parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) :
    n ≤ 2 * (parityHalvingMonoSubset n z).card := by
  simpa only [parityHalvingMonoSubset, Fintype.card_fin] using
    (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose_spec

private theorem parityHalving_shiftedCat_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → Fin 2) (c : Fin 2) (x : BitString n)
    (hx_sup : ∀ i, x i = true → s i = c) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n) (tensorInputState x (shiftedCatState 2 n s)))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  let b : Bool := decide ((BitString.weight x / 2) % 2 = 1)
  refine (catPhaseQft_two_measure_parity n hn parityHalvingPhase norm_parityHalvingPhase
    s c x hx_sup b).trans ?_
  have hpar0 : BitString.weight x % 2 = 0 := by
    have : ¬ (BitString.weight x % 2 = 1) := decide_eq_false_iff_not.1 hx_even
    omega
  have hIpow : (parityHalvingPhase 1) ^ (BitString.weight x) = if b then (-1 : ℂ) else 1 := by
    rw [show parityHalvingPhase 1 = Complex.I by simp [parityHalvingPhase],
      show BitString.weight x = 2 * (BitString.weight x / 2) by omega, pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight x / 2) with h | h
    · simpa [b, h] using Even.neg_one_pow (α := ℂ) (Nat.even_iff.2 h)
    · simpa [b, h] using Odd.neg_one_pow (α := ℂ) (Nat.odd_iff.2 h)
  rw [show parityHalvingPhase 0 = 1 from rfl, one_pow, hIpow]
  cases b <;> norm_num

/-- **Exact `QNC⁰/qpoly` upper bound for Parity Halving**: starting from `|x⟩ ⊗ |GHZ_n⟩`, the
single input-independent depth-2 arity-`≤ 2` coherent circuit `parityHalvingRound2LayeredCircuit n`
accepts every even-weight `x : BitString n` (`1 ≤ n`) with exact probability `1`. -/
theorem parityHalving_qnc0QPoly_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (x : BitString n) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n)
        (tensorInputState x (pGHzState 2 n (by omega))))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 :=
  parityHalving_shiftedCat_accepts_eq_one hn (fun _ => 0) 0 x (fun _ _ => rfl) hx_even

/-- **Exact 2-round advice-free `QNC⁰` upper bound for Parity Halving**: starting from `|0⟩`,
Round 1 (`poorMansCatLayeredCircuit 2 n`, depth `3`, arity `≤ 2`, disjoint) produces every bond
outcome `z : Fin (n - 1) → Fin 2` with exact uniform probability `2^{-(n-1)}` and normalized
post-measurement state `shiftedCatState 2 n (prefixSum 2 n (by omega) z)`; on the monochromatic
subset `parityHalvingMonoSubset n z` (size `≥ n / 2`), Round 2
(`parityHalvingRound2LayeredCircuit n`, depth `2`, arity `≤ 2`, disjoint) accepts EVERY
`x ∈ evenSupported (parityHalvingMonoSubset n z)` with exact probability `1`. -/
theorem parityHalving_twoRoundQNC0_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin 2) :
    measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
        (Finset.univ.filter fun u =>
          u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        ((2 : ℝ) ^ (n - 1))⁻¹ ∧
      ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
        postDataState 2 n (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
          (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
      n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
      ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
        measureProb
          (Circuit.eval (parityHalvingRound2Circuit n)
            (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
          (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  refine ⟨poorMansCat_bondProb_eq 2 n (by omega) hn z,
    poorMansCat_postDataState 2 n (by omega) hn z,
    card_parityHalvingMonoSubset n z, fun x hx => ?_⟩
  obtain ⟨hsup, heven⟩ := (Finset.mem_filter.1 hx).2
  exact parityHalving_shiftedCat_accepts_eq_one hn (prefixSum 2 n (by omega) z) _ x
    (fun i hxi => (Finset.mem_filter.1 (hsup i hxi)).2) heven

/-- **Headline Separation (`QNC⁰/qpoly` vs. `AC⁰` / `RAC⁰`, Parity Halving)**: for every classical
depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently large `n`:
1. The single input-independent depth-2, arity-`≤ 2`, wire-disjoint `QNC⁰/qpoly` circuit
   `parityHalvingRound2LayeredCircuit n` with unit-norm `n`-qubit advice `pGHzState 2 n` accepts
   every even-weight input `x : BitString n` with exact probability `1`;
2. Every deterministic or randomized `AC⁰` circuit of depth `≤ d` and size `≤ S n` achieves average
   winning probability at most `1 / 2 + ε` over uniform even-weight inputs. -/
theorem parityHalving_qnc0QPoly_vs_ac0 (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ‖pGHzState 2 n (by omega)‖ = 1 ∧
        ∀ x ∈ evenSupported (Finset.univ : Finset (Fin n)),
          measureProb
            (Circuit.eval (parityHalvingRound2Circuit n)
              (tensorInputState x (pGHzState 2 n (by omega))))
            (Finset.univ.filter fun u =>
              parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (Finset.univ : Finset (Fin n))
            ((C ω).eval Unbounded.interpretation) ≤ 1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn =>
    ⟨⟨parityHalvingRound2LayeredCircuit_depth n, parityHalvingRound2LayeredCircuit_disjoint n,
      parityHalvingRound2LayeredCircuit_arity n, norm_pGHzState 2 n (by omega) (by omega),
      fun x hx => parityHalving_qnc0QPoly_accepts_eq_one (by omega) x (Finset.mem_filter.1 hx).2.2⟩,
      fun w hw_nn hw_sum C hCd hCs =>
        (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (hn₀ n (by omega) Finset.univ (by
            rw [Finset.card_univ, Fintype.card_fin]
            omega) (C ω) (hCd ω) (hCs ω)) (hw_nn ω)).trans_eq
          (by rw [← Finset.sum_mul, hw_sum, one_mul])⟩⟩

/-- **Headline Separation (2-Round Advice-Free `QNC⁰` vs. 2-Round `AC⁰` / `RAC⁰`, Parity Halving)**:
for every classical depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently
large `n`:
1. The 2-round advice-free `QNC⁰` protocol starting from `|0⟩` (Round 1 depth `3`, arity `≤ 2`;
   Round 2 depth `2`, arity `≤ 2`, all layers disjoint) prepares on every bond outcome `z` (uniform
   probability `2^{-(n-1)}`) a monochromatic subset `parityHalvingMonoSubset n z` of size `≥ n / 2`
   and accepts every even-weight input supported on it with exact probability `1`;
2. Every 2-round deterministic or randomized `AC⁰` protocol (any mixture of depth-`≤ d`,
   size-`≤ S n` circuits on subsets of size `≥ n / 2`) achieves expected winning probability at
   most `1 / 2 + ε`. -/
theorem parityHalving_twoRoundQNC0_vs_twoRoundAC0 (d : ℕ) {S : ℕ → ℕ}
    (hS : PolynomiallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((poorMansCatLayeredCircuit 2 n (by omega)).length = 3 ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), IsDisjointLayer L) ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), ∀ g ∈ L, g.arity ≤ 2) ∧
        (parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ∀ z : Fin (n - 1) → Fin 2,
          measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
              (Finset.univ.filter fun u =>
                u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              ((2 : ℝ) ^ (n - 1))⁻¹ ∧
            ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
              postDataState 2 n
                (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
                (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
            n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
            ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
              measureProb
                (Circuit.eval (parityHalvingRound2Circuit n)
                  (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
                (Finset.univ.filter fun u =>
                  parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (I : Ω → Finset (Fin n)), (∀ ω, n ≤ 2 * (I ω).card) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
            1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn =>
    ⟨⟨poorMansCatLayeredCircuit_depth 2 n (by omega),
      poorMansCatLayeredCircuit_disjoint 2 n (by omega),
      fun L hL g hg => (poorMansCatLayeredCircuit_arity 2 n (by omega) L hL g hg).trans
        (by rw [clog_two_two]),
      parityHalvingRound2LayeredCircuit_depth n, parityHalvingRound2LayeredCircuit_disjoint n,
      parityHalvingRound2LayeredCircuit_arity n,
      fun z => parityHalving_twoRoundQNC0_accepts_eq_one (by omega) z⟩,
      fun w hw_nn hw_sum I hI C hCd hCs =>
        (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (hn₀ n (by omega) (I ω) (hI ω) (C ω) (hCd ω) (hCs ω)) (hw_nn ω)).trans_eq
          (by rw [← Finset.sum_mul, hw_sum, one_mul])⟩⟩

end Cslib.Quantum
