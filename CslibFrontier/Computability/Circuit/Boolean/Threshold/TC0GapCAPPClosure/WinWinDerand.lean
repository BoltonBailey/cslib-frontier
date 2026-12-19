/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Defs
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Internal.Helpers
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerifyExt
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Win-Win Subexponential Nondeterministic Derandomization from `TC⁰`-GapCAPP

Proves `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`
([Williams2014], Section 5; [ImpagliazzoKabanetsWigderson2002], Theorem 1.1): under
`HasForallSubexpTC0GapCAPP`, either `P encBits ⊄ TC0`, or across every encoding `enc`,
`PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` for every `ε > 0`,
`BPP enc ⊆ NSUBEXP enc`, and `MA enc ⊆ NSUBEXP enc`.

The verifier guesses a polynomial-size `TC⁰` wire-evaluator circuit `E` for the uniform
De Morgan query circuit `Q` compiled via `CircuitValue.exists_uniformCircuitFamily`, checks
gate-by-gate consistency via an `OR_16`-amplified mismatch circuit
(`orAmp 16 (verifyDeMorganExt Q E)`), and evaluates `Q`'s output wire via
`extractOutput0Ext Q E` using the gap-CAPP decider.

## Main results

* `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, JACM 2014, Section 5][Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*, JCSS 2002,
  Theorem 1.1][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Turing.MultiTapeTM Cslib.Complexity Cslib.Circuits.Boolean Filter
open Cslib.Complexity.AlgorithmsToLowerBounds TC0GapCAPPClosure.Internal
open scoped Finset

attribute [local irreducible] ComputableInOWithOutput

/-! ### `OR_t` amplification -/

section OrAmp

private theorem satCount_le_two_pow {σ : Signature} {n : ℕ}
    (C : Circuit σ n 1) (I : Interpretation σ Bool) : C.satCount I ≤ 2 ^ n :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, BitString.card])

private abbrev orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature (t * n) 1 :=
  replicateGate C (Unbounded.ExtOp.ac (.or t))

private theorem eval_orAmp_eq_false_iff (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString (t * n)) :
    (orAmp t C).eval (Unbounded.extInterpretation g) x 0 = false ↔
      ∀ j : Fin t, C.eval (Unbounded.extInterpretation g) (BitString.block x j) 0 = false := by
  rw [orAmp, eval_replicateGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    decide_eq_false_iff_not, not_exists]
  simp only [Bool.not_eq_true]

private theorem satCount_orAmp_compl (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    2 ^ (t * n) - (orAmp t C).satCount (Unbounded.extInterpretation g) =
      (2 ^ n - C.satCount (Unbounded.extInterpretation g)) ^ t := by
  let I := Unbounded.extInterpretation g
  have hC := card_filter_eq_true_add_eq_false (fun y : BitString n => C.eval I y 0)
  have hO := card_filter_eq_true_add_eq_false (fun x : BitString (t * n) => (orAmp t C).eval I x 0)
  rw [BitString.card] at hC hO
  have hcongr : #{x : BitString (t * n) | (orAmp t C).eval I x 0 = false} =
      #{x : BitString (t * n) | ∀ j : Fin t, C.eval I (BitString.block x j) 0 = false} :=
    congrArg Finset.card (Finset.filter_congr fun x _ => eval_orAmp_eq_false_iff g t C x)
  change C.satCount I + _ = 2 ^ n at hC
  change (orAmp t C).satCount I + _ = 2 ^ (t * n) at hO
  rw [show 2 ^ (t * n) - (orAmp t C).satCount I =
      #{x : BitString (t * n) | (orAmp t C).eval I x 0 = false} by omega,
    hcongr, Cslib.BitString.card_filter_forall_block t n (fun y => C.eval I y 0 = false),
    show 2 ^ n - C.satCount I = #{y : BitString n | C.eval I y 0 = false} by omega]

private theorem satCount_orAmp_zero (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    {C : Circuit Unbounded.extSignature n 1}
    (hzero : C.satCount (Unbounded.extInterpretation g) = 0) :
    (orAmp t C).satCount (Unbounded.extInterpretation g) = 0 := by
  have hcompl := satCount_orAmp_compl g t C
  rw [hzero, Nat.sub_zero, ← pow_mul, mul_comm n t] at hcompl
  have hle := satCount_le_two_pow (orAmp t C) (Unbounded.extInterpretation g)
  omega

private theorem satCount_orAmp_cheating (g : ∀ k, BooleanFunction k) {n : ℕ}
    {C : Circuit Unbounded.extSignature n 1}
    (hcheat : 2 ^ n ≤ 12 * C.satCount (Unbounded.extInterpretation g)) :
    2 * 2 ^ (16 * n) ≤ 3 * (orAmp 16 C).satCount (Unbounded.extInterpretation g) := by
  let I := Unbounded.extInterpretation g
  change 2 ^ n ≤ 12 * C.satCount I at hcheat
  have hle := satCount_le_two_pow C I
  have hOr_le := satCount_le_two_pow (orAmp 16 C) I
  have hpow : (12 * (2 ^ n - C.satCount I)) ^ 16 ≤ (11 * 2 ^ n) ^ 16 :=
    Nat.pow_le_pow_left (by omega) 16
  rw [mul_pow, mul_pow, ← satCount_orAmp_compl g 16 C, ← pow_mul, mul_comm n 16] at hpow
  have hconst : 3 * 11 ^ 16 < 12 ^ 16 := by decide
  have h3 : 12 ^ 16 * (3 * (2 ^ (16 * n) - (orAmp 16 C).satCount I)) ≤
      12 ^ 16 * 2 ^ (16 * n) := by
    have h2 : 3 * 11 ^ 16 * 2 ^ (16 * n) ≤ 12 ^ 16 * 2 ^ (16 * n) :=
      Nat.mul_le_mul_right _ hconst.le
    nlinarith
  have h4 := Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 12 ^ 16)
  omega

/-- Concrete `orAmp` boundary witness on a 1-input conjunction gate. -/
private example :
    let c : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.ac (.and 1)) id
    (orAmp 2 c).depth ≤ 2 ∧
    (orAmp 2 c).size = 3 ∧
    (orAmp 2 c).totalFanIn = 4 ∧
    (orAmp 2 c).satCount (Unbounded.extInterpretation majority) = 3 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h1 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id).satCount
      (Unbounded.extInterpretation majority) = 1 := by decide
  have hcompl := satCount_orAmp_compl majority 2
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id)
  rw [h1] at hcompl
  change 2 ^ 2 - _ = (2 ^ 1 - 1) ^ 2 at hcompl
  omega

end OrAmp

/-! ### Uniform query circuit family, subexponential `NTIME` assembly, and soundness -/

section SubexpAssembly

private noncomputable abbrev mLen (p : Polynomial ℕ) (n : ℕ) : ℕ := (p + Polynomial.X + 1).eval n

private theorem mLen_eq (p : Polynomial ℕ) (n : ℕ) : mLen p n = p.eval n + (n + 1) := by
  simp only [mLen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem one_div_ceil_inv_le {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) / (Nat.ceil ((1 : ℝ) / ε) : ℕ) ≤ ε := by
  have hs : (0 : ℝ) < (Nat.ceil ((1 : ℝ) / ε) : ℕ) := by
    exact_mod_cast Nat.ceil_pos.2 (by positivity : (0 : ℝ) < 1 / ε)
  refine (div_le_iff₀ hs).2 ?_
  rw [mul_comm]
  simpa [one_div, inv_mul_cancel₀ hε.ne'] using
    mul_le_mul_of_nonneg_right (Nat.le_ceil ((1 : ℝ) / ε)) hε.le

private theorem nthRoot_poly_le_ceil_rpow (K d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r := (d + 1) * Nat.ceil ((1 : ℝ) / ε)
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → r.nthRoot (K * (n + 1) ^ d) ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
  let s : ℕ := Nat.ceil ((1 : ℝ) / ε)
  have hs : 0 < s := Nat.ceil_pos.2 (by positivity)
  refine ⟨max 1 (K * 2 ^ d), fun n hn => ?_⟩
  have hlt_nat : K * (n + 1) ^ d ≤ n ^ (d + 1) := by
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    calc K * (n + 1) ^ d ≤ K * (2 * n) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = (K * 2 ^ d) * n ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ ((le_max_right 1 _).trans hn)
      _ = n ^ (d + 1) := (pow_succ' n d).symm
  have hle_s : ((d + 1) * s).nthRoot (K * (n + 1) ^ d) ≤ s.nthRoot n := by
    have hr0 : (d + 1) * s ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero d) hs.ne'
    have hpow : (((d + 1) * s).nthRoot (K * (n + 1) ^ d) ^ s) ^ (d + 1) ≤ n ^ (d + 1) := by
      rw [← pow_mul, mul_comm s (d + 1)]
      exact (Nat.pow_nthRoot_le (Or.inl hr0)).trans hlt_nat
    exact (Nat.le_nthRoot_iff hs.ne').2
      (le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (Nat.zero_le _) hpow)
  exact hle_s.trans (Nat.nthRoot_le_ceil_rpow hs.ne' (one_div_ceil_inv_le hε) n)

private theorem exists_uniformQueryFamily {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ (qCirc : (a : α) → List Bool → Circuit Boolean.signature (mLen p (enc a).length) 1)
      (C_Q d_Q : ℕ),
      ComputableInPolyTime (fun u : α × List Bool => (qCirc u.1 u.2).code)
        (encProd enc encBits) Boolean.encCode ∧
      (∀ a yBits, yBits.length = q.eval (enc a).length →
        (qCirc a yBits).size ≤ C_Q * (2 * (enc a).length + q.eval (enc a).length + 2) ^ d_Q) ∧
      ∀ (a : α) (y : BitString (q.eval (enc a).length)),
        (qCirc a (List.ofFn y)).satCount Boolean.interpretation =
          (#{r : BitString (p.eval (enc a).length) |
            V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ ((enc a).length + 1) := by
  classical
  let encU := encProd enc encBits
  let F (s : (α × List Bool) × List Bool) : List Bool :=
    [V (s.1.1, s.1.2.take (q.eval (enc s.1.1).length) ++ s.2.take (p.eval (enc s.1.1).length))]
  have hF : ComputableInPolyTime F (encProd encU encBits) encBits := by
    have hqLen : ComputableInPolyTime (fun s : (α × List Bool) × List Bool =>
        q.eval (enc s.1.1).length) (encProd encU encBits) encUnary := by polytime
    have hpLen : ComputableInPolyTime (fun s : (α × List Bool) × List Bool =>
        p.eval (enc s.1.1).length) (encProd encU encBits) encUnary := by polytime
    have hfst : ComputableInPolyTime (fun s : (α × List Bool) × List Bool => s.1.1)
        (encProd encU encBits) enc :=
      (ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst encU encBits)
    have hyTake := ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst encU encBits)) hqLen
    have hrTake := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd encU encBits) hpLen
    have hV' := hV.comp (hfst.prod (by polytime :
      ComputableInPolyTime (fun s : (α × List Bool) × List Bool =>
        s.1.2.take (q.eval (enc s.1.1).length) ++ s.2.take (p.eval (enc s.1.1).length))
      (encProd encU encBits) encBits))
    exact hV'.of_enc_eq fun _ => rfl
  obtain ⟨qCirc0, hq_poly, hq_ev⟩ := CircuitValue.exists_uniformCircuitFamily
    (n := fun u : α × List Bool => mLen p (enc u.1).length) (m := fun _ => 1)
    (by dsimp [mLen]; polytime) (ComputableInPolyTime.const 1) hF
  obtain ⟨C_Q, d_Q, hsz_bd⟩ := hq_poly.polyBounded_length.exists_le
  refine ⟨fun a yBits => qCirc0 (a, yBits), C_Q, d_Q, hq_poly, fun a yBits hy => ?_, fun a y => ?_⟩
  · have hlen : (encU (a, yBits)).length + 1 = 2 * (enc a).length + q.eval (enc a).length + 2 := by
      dsimp only [encU]
      enc_len
    exact ((Nat.le_add_right _ _).trans
      (size_add_totalFanIn_le_length_encCode (qCirc0 (a, yBits)) Boolean.encOp)).trans
      (hlen ▸ hsz_bd (a, yBits))
  · let n := (enc a).length
    have hle : p.eval n ≤ mLen p n := (mLen_eq p n).symm ▸ Nat.le_add_right _ _
    have hsub : mLen p n - p.eval n = n + 1 := by rw [mLen_eq, Nat.add_sub_cancel_left]
    have hcard := Cslib.BitString.card_filter_take hle (fun w => V (a, List.ofFn y ++ w) = true)
    rw [hsub, mul_comm] at hcard
    have heq : #{r' : BitString (mLen p n) |
        (qCirc0 (a, List.ofFn y)).eval Boolean.interpretation r' 0 = true} =
      #{r' : BitString (mLen p n) |
        V (a, List.ofFn y ++ (List.ofFn r').take (p.eval n)) = true} := by
      refine congrArg Finset.card (Finset.filter_congr fun r' _ => ?_)
      rw [hq_ev (a, List.ofFn y) r' 0]
      simp only [F, Fin.val_zero, List.getD_cons_zero, List.take_of_length_le List.length_ofFn.le,
        n]
    exact heq.trans hcard

private theorem eventually_mul_pow_le_two_pow_ceil_rpow (K_ov d_ov : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_poly : ℕ, ∀ n : ℕ, M_poly ≤ n →
      K_ov * (n + 1) ^ d_ov ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  let s : ℕ := Nat.ceil ((1 : ℝ) / ε)
  have hs : 0 < s := Nat.ceil_pos.2 (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hs K_ov d_ov)
  exact ⟨M₁, fun n hn => (hM₁ n hn).trans
    (Nat.pow_le_pow_right two_pos (Nat.nthRoot_le_ceil_rpow hs.ne' (one_div_ceil_inv_le hε) n))⟩

private theorem exists_tc0_query_k_tot (q p : Polynomial ℕ) (C_Q d_Q cE kE : ℕ) :
    let m_len : ℕ → ℕ := mLen p
    let s_Q : ℕ → ℕ := fun n => C_Q * (2 * n + q.eval n + 2) ^ d_Q
    let L_E : ℕ → ℕ := fun n => cE * (m_len n + s_Q n + 1) ^ kE
    let c1_cap : ℕ → ℕ := fun n =>
      35 * (16 * (L_E n + 8 * s_Q n + 1) + 3) * (16 * (L_E n + 17 * s_Q n) + 17) *
        (16 * m_len n + (16 * (L_E n + 8 * s_Q n + 1) + 1) + 2)
    let c2_cap : ℕ → ℕ := fun n =>
      2 * m_len n + 1 + 32 * (L_E n + 1) * (m_len n + L_E n + 1) * (L_E n + 2)
    ∃ k_tot : ℕ,
      (∀ n : ℕ, c1_cap n ≤ (16 * m_len n + 1) ^ k_tot) ∧
      (∀ n : ℕ, c2_cap n ≤ (m_len n + 1) ^ k_tot) ∧
      PolynomiallyBounded L_E := by
  intro m_len s_Q L_E c1_cap c2_cap
  have hm_poly : PolynomiallyBounded m_len := by dsimp [m_len, mLen]; fun_prop
  have hsQ_poly : PolynomiallyBounded s_Q := by dsimp [s_Q]; fun_prop
  have hLE_poly : PolynomiallyBounded L_E := by dsimp [L_E]; fun_prop
  have hc1_poly : PolynomiallyBounded c1_cap := by dsimp [c1_cap]; fun_prop
  have hc2_poly : PolynomiallyBounded c2_cap := by dsimp [c2_cap]; fun_prop
  obtain ⟨C_tot, d_tot, hCtot_le⟩ := polynomiallyBounded_iff_le.1 (hc1_poly.add hc2_poly)
  let k_tot : ℕ := C_tot.size + d_tot
  have hpow_bd (n : ℕ) {b M : ℕ} (hb : b ≤ C_tot * (n + 1) ^ d_tot)
      (h2 : 2 ≤ M) (hn : n + 1 ≤ M) : b ≤ M ^ k_tot := by
    have hC : C_tot ≤ M ^ C_tot.size :=
      (Nat.lt_size_self C_tot).le.trans (Nat.pow_le_pow_left h2 _)
    calc b ≤ C_tot * (n + 1) ^ d_tot := hb
      _ ≤ M ^ C_tot.size * M ^ d_tot := Nat.mul_le_mul hC (Nat.pow_le_pow_left hn _)
      _ = M ^ k_tot := (pow_add _ _ _).symm
  refine ⟨k_tot, fun n => ?_, fun n => ?_, hLE_poly⟩
  · have hmn : m_len n = p.eval n + (n + 1) := mLen_eq p n
    exact hpow_bd n ((Nat.le_add_right _ _).trans (hCtot_le n)) (by omega) (by omega)
  · have hmn : m_len n = p.eval n + (n + 1) := mLen_eq p n
    exact hpow_bd n ((Nat.le_add_left _ _).trans (hCtot_le n)) (by omega) (by omega)

private theorem finite_short_witness_pairs {α : Type} (enc : α ↪ List Bool)
    {ℓ_raw : α → ℕ} {M₀ Cℓv dℓv : ℕ}
    (hℓ_le : ∀ a, ℓ_raw a ≤ Cℓv * ((enc a).length + 1) ^ dℓv) :
    {p : α × List Bool | (enc p.1).length < M₀ ∧ p.2.length = ℓ_raw p.1}.Finite := by
  let words : Finset (List Bool) :=
    ((List.range (2 * M₀ + 1 + Cℓv * (M₀ + 1) ^ dℓv + 1)).flatMap BitString.enumList).toFinset
  refine (words.finite_toSet.preimage (encProd enc encBits).injective.injOn).subset ?_
  rintro ⟨a, w⟩ ⟨ha, hw⟩
  dsimp only [Set.mem_ofPred_eq] at ha hw
  simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
    List.mem_range, BitString.mem_enumList, words]
  refine ⟨(encProd enc encBits (a, w)).length, ?_, rfl⟩
  have hlen : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + w.length := by
    enc_len
  have h1 := hℓ_le a
  have h2 : Cℓv * ((enc a).length + 1) ^ dℓv ≤ Cℓv * (M₀ + 1) ^ dℓv :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega

private theorem mem_NTIME_subexp_of_two_gapCAPP_deciders
    {α : Type} (enc : α ↪ List Bool) {ε : ℝ} (hε : 0 < ε)
    {r C_m d_m N₀ : ℕ} (hr_pos : 1 ≤ r)
    (hroot : ∀ n : ℕ, N₀ ≤ n → r.nthRoot ((16 * C_m) * (n + 1) ^ d_m) ≤ ⌈(n : ℝ) ^ ε⌉₊)
    {ℓ_raw : α → ℕ} {ℓ_len : ℕ → ℕ}
    (hℓ_eq : ∀ a, ℓ_raw a = ℓ_len (enc a).length)
    (hℓ_len_poly : PolynomiallyBounded ℓ_len)
    (hℓ_raw_poly : ComputableInPolyTime ℓ_raw enc encUnary)
    {ok : α × List Bool → Bool}
    (hok_poly : ComputableInPolyTime ok (encProd enc encBits) encBool)
    {c₁Fn c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1}
    (hc₁_poly : ComputableInPolyTime c₁Fn (encProd enc encBits) (Unbounded.encExtCircuit 1))
    (hc₂_poly : ComputableInPolyTime c₂Fn (encProd enc encBits) (Unbounded.encExtCircuit 1))
    (hc₁_arity : ∀ p, (c₁Fn p).1 ≤ (16 * C_m) * ((enc p.1).length + 1) ^ d_m)
    (hc₂_arity : ∀ p, (c₂Fn p).1 ≤ (16 * C_m) * ((enc p.1).length + 1) ^ d_m)
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    {T₁ S₁ T₂ S₂ : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ} {C₁ C₂ : ℕ}
    (hdec₁O : ComputableInOWithOutput dec₁ (Unbounded.encExtCircuit 1) encBool T₁ S₁)
    (hdec₂O : ComputableInOWithOutput dec₂ (Unbounded.encExtCircuit 1) encBool T₂ S₂)
    (hT₁_le : ∀ p, T₁ (c₁Fn p) ≤ C₁ * 2 ^ r.nthRoot (c₁Fn p).1 + C₁)
    (hT₂_le : ∀ p, T₂ (c₂Fn p) ≤ C₂ * 2 ^ r.nthRoot (c₂Fn p).1 + C₂) :
    {a : α | ∃ w : List Bool, w.length = ℓ_raw a ∧
      (if ok (a, w) = true then (if dec₁ (c₁Fn (a, w)) = true then false else dec₂ (c₂Fn (a, w)))
        else false) = true} ∈
      NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  classical
  obtain ⟨Tℓ, _, hTℓ, _, hℓO⟩ := hℓ_raw_poly.exists_computableInO
  obtain ⟨Tok, _, hTok, _, hokO⟩ := hok_poly.exists_computableInO
  obtain ⟨Tc1, _, hTc1, _, hc1O⟩ := hc₁_poly.exists_computableInO
  obtain ⟨Tc2, _, hTc2, _, hc2O⟩ := hc₂_poly.exists_computableInO
  let V_mid : α × List Bool → Bool := fun z =>
    if ok z = true then (if dec₁ (c₁Fn z) = true then false else dec₂ (c₂Fn z)) else false
  have hVmid_O :=
    (hokO.ite ((hdec₁O.comp hc1O).ite (ComputableInOWithOutput.const false) (hdec₂O.comp hc2O))
      (ComputableInOWithOutput.const false)).of_enc_eq (g := V_mid) fun _ => rfl
  obtain ⟨Cℓ, dℓ, hTℓ_le⟩ := hTℓ.exists_le
  have hTp : PolyBounded (fun z => (encProd enc encBits z).length)
      (fun z => Tok z + Tc1 z + Tc2 z) := by
    growth_poly
  obtain ⟨Cp, dp, hTp_le⟩ := hTp.exists_le
  obtain ⟨Cℓv, dℓv, hℓv_le⟩ := polynomiallyBounded_iff_le.1 hℓ_len_poly
  let P_pair (n : ℕ) : ℕ := 2 * n + 1 + Cℓv * (n + 1) ^ dℓv + 1
  let P_ov (n : ℕ) : ℕ := n + Cℓ * (n + 1) ^ dℓ + Cp * (P_pair n) ^ dp + P_pair n
  obtain ⟨K_ov, d_ov, hKov_le⟩ := polynomiallyBounded_iff_le.1
    (by dsimp [P_ov, P_pair]; fun_prop : PolynomiallyBounded P_ov)
  obtain ⟨M_poly, hPov_dom⟩ := eventually_mul_pow_le_two_pow_ceil_rpow K_ov d_ov hε
  let M₀ : ℕ := max N₀ M_poly
  have hfin_aw := finite_short_witness_pairs enc (M₀ := M₀) (Cℓv := Cℓv) (dℓv := dℓv)
    fun a => (hℓ_eq a).trans_le (hℓv_le (enc a).length)
  let ovRaw (p : α × List Bool) : ℕ :=
    (enc p.1).length + Tℓ p.1 + (Tok p + Tc1 p + Tc2 p) + (encProd enc encBits p).length
  let midRuntime (p : α × List Bool) : ℕ :=
    (enc p.1).length + Tℓ p.1 + (Tok p + if ok p = true then Tc1 p + T₁ (c₁Fn p) +
      (if (dec₁ ∘ c₁Fn) p = true then (encProd enc encBits p).length else Tc2 p + T₂ (c₂Fn p))
      else (encProd enc encBits p).length)
  obtain ⟨C_mid_fin, hC_mid_fin⟩ := (hfin_aw.image midRuntime).exists_le
  refine setOf_exists_mem_NTIME (C := max C_mid_fin (1 + C₁ + C₂)) hℓO hVmid_O fun a w hw => ?_
  by_cases hM₀ : M₀ ≤ (enc a).length
  · have hpair_le : (encProd enc encBits (a, w)).length + 1 ≤ P_pair (enc a).length := by
      have hlen_w := (hℓ_eq a).trans_le (hℓv_le (enc a).length)
      dsimp only [P_pair]
      enc_len
    have hnth_le {m T_val C : ℕ} (hT : T_val ≤ C * 2 ^ r.nthRoot m + C)
        (hm_b : m ≤ (16 * C_m) * ((enc a).length + 1) ^ d_m) :
        T_val ≤ C * 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ + C :=
      hT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos
        ((Nat.nthRoot_mono (Nat.ne_of_gt hr_pos) hm_b).trans
          (hroot _ ((le_max_left _ _).trans hM₀))))) C)
    have hc1_le := hnth_le (hT₁_le (a, w)) (hc₁_arity (a, w))
    have hc2_le := hnth_le (hT₂_le (a, w)) (hc₂_arity (a, w))
    have hpow_dom : ovRaw (a, w) ≤ 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ :=
      (show ovRaw (a, w) ≤ P_ov (enc a).length by
        have := hTℓ_le a
        have := (hTp_le (a, w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _))
        dsimp only [ovRaw, P_ov]
        omega).trans ((hKov_le _).trans (hPov_dom _ ((le_max_right _ _).trans hM₀)))
    have hmid_le : midRuntime (a, w) ≤ ovRaw (a, w) + T₁ (c₁Fn (a, w)) + T₂ (c₂Fn (a, w)) := by
      dsimp only [midRuntime, ovRaw]
      split_ifs <;> omega
    exact (by linarith : midRuntime (a, w) ≤ (1 + C₁ + C₂) * 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ +
      (C₁ + C₂)).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
      (le_trans (by omega) (le_max_right C_mid_fin _)))
  · exact (hC_mid_fin _ ⟨(a, w), ⟨Nat.lt_of_not_le hM₀, hw⟩, rfl⟩).trans
      ((le_max_left _ _).trans (Nat.le_add_left _ _))

private theorem subexp_no_soundness_of_gapCAPP {m : ℕ}
    (Q_real : Circuit Boolean.signature m 1)
    (E : Circuit Unbounded.extSignature m Q_real.size)
    (hno_y : 16 * Q_real.satCount Boolean.interpretation ≤ 2 ^ m)
    (hc1_lt : 3 * (orAmp 16 (verifyDeMorganExt Q_real E)).satCount
        (Unbounded.extInterpretation majority) < 2 * 2 ^ (16 * m))
    (hc2_gt : 2 ^ m < 3 * (extractOutput0Ext Q_real E).satCount
        (Unbounded.extInterpretation majority)) :
    False := by
  have hdm_lt : 12 * (verifyDeMorganExt Q_real E).satCount
      (Unbounded.extInterpretation majority) < 2 ^ m := by
    by_contra hge
    have := satCount_orAmp_cheating majority (C := verifyDeMorganExt Q_real E) (by omega)
    omega
  have hc2_sub := satCount_extractOutput0Ext_le_add_verifyDeMorganExt majority Q_real E
  omega

end SubexpAssembly

/-! ### Modular witness-compiler definitions and properties -/

private structure SubexpCompilerCtx {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ) where
  qCirc : (a : α) → List Bool → Circuit Boolean.signature (mLen p (enc a).length) 1
  d₀ : ℕ
  L_E : ℕ → ℕ

namespace SubexpCompilerCtx

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}

private def eCode (w : List Bool) : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  Unbounded.decExtCode.decode (undelimit (dropDelimited w))

private def qReal (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Boolean.signature (mLen p (enc z.1).length) 1 :=
  ctx.qCirc z.1 (undelimit z.2)

private def ok (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) : Bool :=
  let n := (enc z.1).length
  let m := mLen p n
  let ec := eCode z.2
  decide ((undelimit z.2).length = q.eval n) &&
  Cslib.Circuits.codeCheck Unbounded.extSignature m ec.1 &&
  decide (ec.2.length = (ctx.qReal z).code.1.length) &&
  ec.2.all (fun i => decide (i < m + ec.1.length)) &&
  decide (Circuit.rawDepthCode (σ := Unbounded.extSignature) m ec ≤ ctx.d₀ + 1) &&
  decide ((Circuit.encCode Unbounded.encExtOp ec).length ≤ ctx.L_E n)

private theorem ok_spec (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    (undelimit z.2).length = q.eval (enc z.1).length ∧
    Cslib.Circuits.codeCheck Unbounded.extSignature (mLen p (enc z.1).length)
      (eCode z.2).1 = true ∧
    (eCode z.2).2.length = (ctx.qReal z).size ∧
    (∀ i ∈ (eCode z.2).2, i < mLen p (enc z.1).length + (eCode z.2).1.length) ∧
    Circuit.rawDepthCode (σ := Unbounded.extSignature) (mLen p (enc z.1).length) (eCode z.2) ≤
      ctx.d₀ + 1 ∧
    (Circuit.encCode Unbounded.encExtOp (eCode z.2)).length ≤ ctx.L_E (enc z.1).length := by
  dsimp only [ok] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hqL, hc⟩, hlen⟩, hall⟩, hdep⟩, hlenE⟩
  exact ⟨hqL, hc, hlen.trans (Circuit.length_code_fst _), hall, hdep, hlenE⟩

private theorem isSome_ofCode_of_ok (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    (Circuit.ofCode (σ := Unbounded.extSignature)
      (mLen p (enc z.1).length) (ctx.qReal z).size (eCode z.2)).isSome = true := by
  rw [Circuit.isSome_ofCode_iff]
  have ⟨_, hc, hlen, hall, _, _⟩ := ctx.ok_spec hok
  exact ⟨(Cslib.Circuits.codeCheck_eq_true_iff).1 hc, hlen, hall⟩

private def evalCircOf (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) (ctx.qReal z).size :=
  (Circuit.ofCode (mLen p (enc z.1).length) (ctx.qReal z).size (eCode z.2)).get
    (ctx.isSome_ofCode_of_ok hok)

private theorem evalCircOf_code (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) : (ctx.evalCircOf hok).code = eCode z.2 :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (ctx.isSome_ofCode_of_ok hok)).symm

private theorem evalCircOf_bounds (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    (ctx.evalCircOf hok).depth ≤ ctx.d₀ + 1 ∧
      (ctx.evalCircOf hok).size + (ctx.evalCircOf hok).totalFanIn ≤ ctx.L_E (enc z.1).length := by
  have ⟨_, _, _, _, hdep, hlenE⟩ := ctx.ok_spec hok
  refine ⟨by rw [← Circuit.rawDepthCode_code_eq_depth, ctx.evalCircOf_code hok]; exact hdep, ?_⟩
  have h1 := size_add_totalFanIn_le_length_encCode (ctx.evalCircOf hok) Unbounded.encExtOp
  rw [ctx.evalCircOf_code hok] at h1
  exact h1.trans hlenE

private def c1Body (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) 1 :=
  if hok : ctx.ok z = true then verifyDeMorganExt (ctx.qReal z) (ctx.evalCircOf hok)
  else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, by rw [mLen_eq]; omega⟩

private def c1Circ (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (16 * mLen p (enc z.1).length) 1 :=
  orAmp 16 (ctx.c1Body z)

private theorem c1Circ_of_ok (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    ctx.c1Circ z = orAmp 16 (verifyDeMorganExt (ctx.qReal z) (ctx.evalCircOf hok)) := by
  dsimp only [c1Circ, c1Body]
  rw [dite_eq_left hok]

private def c2Circ (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) 1 :=
  if hok : ctx.ok z = true then extractOutput0Ext (ctx.qReal z) (ctx.evalCircOf hok)
  else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, by rw [mLen_eq]; omega⟩

private theorem c2Circ_of_ok (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (hok : ctx.ok z = true) :
    ctx.c2Circ z = extractOutput0Ext (ctx.qReal z) (ctx.evalCircOf hok) := by
  dsimp only [c2Circ]
  rw [dite_eq_left hok]

private theorem ok_mk (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (E : Circuit Unbounded.extSignature (mLen p (enc z.1).length) (ctx.qReal z).size)
    (hqL : (undelimit z.2).length = q.eval (enc z.1).length)
    (hec : eCode z.2 = E.code) (hdep : E.depth ≤ ctx.d₀ + 1)
    (hlenE : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ ctx.L_E (enc z.1).length) :
    ctx.ok z = true := by
  have hsome : (Circuit.ofCode (σ := Unbounded.extSignature) (mLen p (enc z.1).length)
      (ctx.qReal z).size (eCode z.2)).isSome = true := by
    rw [hec, Circuit.ofCode_code]
    rfl
  obtain ⟨hc1, hc2, hc3⟩ := (Circuit.isSome_ofCode_iff).1 hsome
  have hdep_raw :
      Circuit.rawDepthCode (σ := Unbounded.extSignature) (mLen p (enc z.1).length) (eCode z.2) ≤
        ctx.d₀ + 1 := by
    rw [hec, Circuit.rawDepthCode_code_eq_depth]
    exact hdep
  dsimp only [ok]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hqL, (Cslib.Circuits.codeCheck_eq_true_iff).2 hc1⟩,
    hc2.trans (Circuit.length_code_fst _).symm⟩, hc3⟩, hdep_raw⟩, hec.symm ▸ hlenE⟩

private theorem computableInPolyTime_mLen (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    ComputableInPolyTime (fun z : α × List Bool => mLen p (enc z.1).length)
      (encProd enc encBits) encUnary := by
  dsimp [mLen]
  polytime

private theorem computableInPolyTime_eCode (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun z : α × List Bool => eCode z.2)
      (encProd enc encBits) (Circuit.encCode Unbounded.encExtOp) :=
  (Unbounded.decExtCode.computableInPolyTime.comp (by polytime :
    ComputableInPolyTime (fun w : List Bool => undelimit (dropDelimited w)) encBits encBits)).comp
    (by polytime)

private theorem computableInPolyTime_qReal_code (ctx : SubexpCompilerCtx enc q p)
    (hqCirc_poly : ComputableInPolyTime (fun u : α × List Bool => (ctx.qCirc u.1 u.2).code)
      (encProd enc encBits) Boolean.encCode) :
    ComputableInPolyTime (fun z : α × List Bool => (ctx.qReal z).code)
      (encProd enc encBits) Boolean.encCode :=
  hqCirc_poly.comp (by polytime : ComputableInPolyTime
    (fun z : α × List Bool => (z.1, undelimit z.2)) (encProd enc encBits) (encProd enc encBits))

private theorem computableInPolyTime_ok (ctx : SubexpCompilerCtx enc q p)
    (hqCirc_poly : ComputableInPolyTime (fun u : α × List Bool => (ctx.qCirc u.1 u.2).code)
      (encProd enc encBits) Boolean.encCode)
    (hLE_u : ComputableInPolyTime ctx.L_E encUnary encUnary) :
    ComputableInPolyTime ctx.ok (encProd enc encBits) encBool := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have hm := computableInPolyTime_mLen enc p
  have hqCode := ctx.computableInPolyTime_qReal_code hqCirc_poly
  have heCode := computableInPolyTime_eCode enc
  have _ : ComputableInPolyTime (fun z : α × List Bool => ctx.L_E (enc z.1).length)
      (encProd enc encBits) encUnary := by polytime
  have _ := (Circuit.computableInPolyTime_rawDepthCode (σ := Unbounded.extSignature)
    Unbounded.encExtOp).comp (hm.prod heCode)
  have g1 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((undelimit z.2).length = q.eval (enc z.1).length))
      (encProd enc encBits) encBool := by polytime
  have g2 := Cslib.Circuits.computableInPolyTime_codeCheck
    Unbounded.computableInPolyTime_extArity hm heCode.fst'
  have g3 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((eCode z.2).2.length = (ctx.qReal z).code.1.length))
      (encProd enc encBits) encBool := by polytime
  have g4 := ComputableInPolyTime.allWith
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < x.1))
      (encProd encNat encNat) encBool)
    (by polytime : ComputableInPolyTime
      (fun z : α × List Bool => mLen p (enc z.1).length + (eCode z.2).1.length)
      (encProd enc encBits) encNat)
    heCode.snd'
  have g5 : ComputableInPolyTime
      (fun z : α × List Bool => decide (Circuit.rawDepthCode (σ := Unbounded.extSignature)
        (mLen p (enc z.1).length) (eCode z.2) ≤ ctx.d₀ + 1))
      (encProd enc encBits) encBool := by polytime
  have g6 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((encExtC (eCode z.2)).length ≤ ctx.L_E (enc z.1).length))
      (encProd enc encBits) encBool := by polytime
  exact ((((g1.bool_and' g2).bool_and' g3).bool_and' g4).bool_and' g5).bool_and' g6

private theorem computableInPolyTime_c1_c2 (ctx : SubexpCompilerCtx enc q p)
    (hqCirc_poly : ComputableInPolyTime (fun u : α × List Bool => (ctx.qCirc u.1 u.2).code)
      (encProd enc encBits) Boolean.encCode)
    (hLE_u : ComputableInPolyTime ctx.L_E encUnary encUnary) :
    ComputableInPolyTime
      (fun z => (⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩ :
        Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
    ComputableInPolyTime
      (fun z => (⟨mLen p (enc z.1).length, ctx.c2Circ z⟩ :
        Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have hm := computableInPolyTime_mLen enc p
  have hqCode := ctx.computableInPolyTime_qReal_code hqCirc_poly
  have heCode := computableInPolyTime_eCode enc
  have hok_poly := ctx.computableInPolyTime_ok hqCirc_poly hLE_u
  constructor
  · have hdm := computableInPolyTime_verifyDeMorganExtCode.comp (by polytime :
      ComputableInPolyTime (fun z : α × List Bool =>
        (mLen p (enc z.1).length, (ctx.qReal z).code.1, eCode z.2))
      (encProd enc encBits)
      (encProd encUnary (encProd (encList Boolean.encGate) encExtC)))
    have hc1Body : ComputableInPolyTime (fun z => (ctx.c1Body z).code)
        (encProd enc encBits) encExtC :=
      (hok_poly.ite hdm (by polytime : ComputableInPolyTime
        (fun _ : α × List Bool => (([], [0]) : List (Unbounded.ExtOp × List ℕ) × List ℕ))
        (encProd enc encBits) encExtC)).of_enc_eq fun z => congrArg encExtC <| by
        by_cases hok : ctx.ok z = true
        · dsimp only [c1Body, Function.comp_apply]
          rw [dite_eq_left hok, ite_eq_left hok, code_verifyDeMorganExt, ctx.evalCircOf_code hok]
        · simp [c1Body, dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]
    exact computableInPolyTime_replicateGate (op := fun _ => Unbounded.ExtOp.ac (.or 16))
      (by polytime) hm hc1Body
  · have hext := computableInPolyTime_extractOutput0ExtCode.comp (by polytime :
      ComputableInPolyTime (fun z : α × List Bool =>
        (mLen p (enc z.1).length, (ctx.qReal z).code.2, eCode z.2))
      (encProd enc encBits)
      (encProd encUnary (encProd (encList encNat) encExtC)))
    refine (hm.prod (hok_poly.ite hext (by polytime : ComputableInPolyTime
      (fun _ : α × List Bool => (([], [0]) : List (Unbounded.ExtOp × List ℕ) × List ℕ))
      (encProd enc encBits) encExtC))).of_enc_eq fun z => ?_
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    refine congrArg (encProd encUnary encExtC) (Prod.ext rfl ?_)
    by_cases hok : ctx.ok z = true
    · dsimp only [c2Circ, Function.comp_apply]
      rw [dite_eq_left hok, ite_eq_left hok, code_extractOutput0Ext, ctx.evalCircOf_code hok]
    · simp [c2Circ, dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]

private theorem c1_c2_bounds (ctx : SubexpCompilerCtx enc q p) {s_Q : ℕ → ℕ} {k_tot : ℕ}
    (hsQ_bd : ∀ a yBits, yBits.length = q.eval (enc a).length →
      (ctx.qCirc a yBits).size ≤ s_Q (enc a).length)
    (hk_tot_c1 : ∀ n : ℕ,
      let m := mLen p n
      35 * (16 * (ctx.L_E n + 8 * s_Q n + 1) + 3) * (16 * (ctx.L_E n + 17 * s_Q n) + 17) *
        (16 * m + (16 * (ctx.L_E n + 8 * s_Q n + 1) + 1) + 2) ≤ (16 * m + 1) ^ k_tot)
    (hk_tot_c2 : ∀ n : ℕ,
      let m := mLen p n
      2 * m + 1 + 32 * (ctx.L_E n + 1) * (m + ctx.L_E n + 1) * (ctx.L_E n + 2) ≤ (m + 1) ^ k_tot)
    (z : α × List Bool) :
    ((ctx.c1Circ z).depth ≤ ctx.d₀ + 6 ∧
      (Unbounded.encExtCircuit 1 ⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩).length ≤
        (16 * mLen p (enc z.1).length + 1) ^ k_tot) ∧
    ((ctx.c2Circ z).depth ≤ ctx.d₀ + 1 ∧
      (Unbounded.encExtCircuit 1 ⟨mLen p (enc z.1).length, ctx.c2Circ z⟩).length ≤
        (mLen p (enc z.1).length + 1) ^ k_tot) := by
  let n := (enc z.1).length
  constructor
  · have hbody : (ctx.c1Body z).depth ≤ ctx.d₀ + 5 ∧
        (ctx.c1Body z).size ≤ ctx.L_E n + 8 * s_Q n + 1 ∧
        (ctx.c1Body z).totalFanIn ≤ ctx.L_E n + 17 * s_Q n := by
      by_cases hok : ctx.ok z = true
      · have hq_sz := hsQ_bd z.1 (undelimit z.2) (ctx.ok_spec hok).1
        have ⟨hE_dep, hE_sz⟩ := ctx.evalCircOf_bounds hok
        have hc1_dep := (depth_verifyDeMorganExt_le (ctx.qReal z) (ctx.evalCircOf hok)).trans
          (by omega : (ctx.evalCircOf hok).depth + 4 ≤ ctx.d₀ + 5)
        have hc1_sz := size_verifyDeMorganExt_le (ctx.qReal z) (ctx.evalCircOf hok)
        have hc1_fi := totalFanIn_verifyDeMorganExt_le (ctx.qReal z) (ctx.evalCircOf hok)
        dsimp only [c1Body]
        rw [dite_eq_left hok]
        exact ⟨hc1_dep, by dsimp only [qReal, n] at hE_sz hc1_sz ⊢; omega,
          by dsimp only [qReal, n] at hE_sz hc1_fi ⊢; omega⟩
      · simp only [c1Body, dite_eq_right hok, Circuit.depth_wiring, Circuit.size_wiring,
          Circuit.totalFanIn_wiring]
        omega
    refine ⟨(depth_replicateGate_le (ctx.c1Body z) _).trans (Nat.add_le_add_right hbody.1 1),
      (length_encExtCircuit_le _).trans (le_trans ?_ (hk_tot_c1 n))⟩
    simp only [c1Circ, orAmp, size_replicateGate, totalFanIn_replicateGate]
    rcases hbody with ⟨_, hsz1, hfi1⟩
    change 35 * (16 * (ctx.c1Body z).size + 1 + 2) *
      (16 * (ctx.c1Body z).totalFanIn + 16 + 1) *
      (16 * mLen p n + (16 * (ctx.c1Body z).size + 1) + 2) ≤ _
    dsimp only [n] at hsz1 hfi1 ⊢
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35 (by omega)) (by omega)) (by omega)
  · have hbd : (ctx.c2Circ z).depth ≤ ctx.d₀ + 1 ∧
        (ctx.c2Circ z).size ≤ ctx.L_E n ∧ (ctx.c2Circ z).FanInAtMost (ctx.L_E n) := by
      by_cases hok : ctx.ok z = true
      · have ⟨hE_dep, hE_sz⟩ := ctx.evalCircOf_bounds hok
        rw [ctx.c2Circ_of_ok hok]
        refine ⟨(depth_extractOutput0Ext_le _ _).trans hE_dep, ?_,
          fanInAtMost_extractOutput0Ext _ _ ((ctx.evalCircOf hok).fanInAtMost_totalFanIn.mono
            (by dsimp only [n] at hE_sz ⊢; omega))⟩
        rw [size_extractOutput0Ext]
        dsimp only [n] at hE_sz ⊢
        omega
      · simp only [c2Circ, dite_eq_right hok, Circuit.depth_wiring, Circuit.size_wiring]
        exact ⟨Nat.zero_le _, Nat.zero_le _, Circuit.fanInAtMost_wiring _ _⟩
    refine ⟨hbd.1, (Unbounded.length_encExtCircuit_le_of_fanInAtMost (ctx.c2Circ z) hbd.2.2).trans
      (le_trans ?_ (hk_tot_c2 n))⟩
    have hsz2 := hbd.2.1
    dsimp only [n] at hsz2 ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) _

private theorem qReal_satCount_bound_of_errorExponentAt (ctx : SubexpCompilerCtx enc q p)
    {V : α × List Bool → Bool}
    (hq_sat : ∀ (a : α) (y : BitString (q.eval (enc a).length)),
      (ctx.qCirc a (List.ofFn y)).satCount Boolean.interpretation =
        (#{r : BitString (p.eval (enc a).length) |
          V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ ((enc a).length + 1))
    {a : α} {w : List Bool} {y : BitString (q.eval (enc a).length)}
    (hy_unf : undelimit w = List.ofFn y) {b : Bool}
    (herr : ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a b) :
    if b then
      15 * 2 ^ mLen p (enc a).length ≤ 16 * (ctx.qReal (a, w)).satCount Boolean.interpretation
    else
      16 * (ctx.qReal (a, w)).satCount Boolean.interpretation ≤ 2 ^ mLen p (enc a).length := by
  have hs : (ctx.qReal (a, w)).satCount Boolean.interpretation =
      (#{r : BitString (p.eval (enc a).length) | V (a, List.ofFn y ++ List.ofFn r) = true}) *
        2 ^ ((enc a).length + 1) := by
    dsimp only [qReal]
    rw [hy_unf, hq_sat]
  have h2m : 2 ^ mLen p (enc a).length = 2 ^ p.eval (enc a).length * 2 ^ ((enc a).length + 1) := by
    rw [mLen_eq, pow_add]
  cases b
  · simp only [ErrorExponentAt, Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16),
      Bool.not_false] at herr
    have hmul := Nat.mul_le_mul_right (2 ^ ((enc a).length + 1)) herr
    rw [Nat.mul_assoc, ← h2m] at hmul
    simpa only [Bool.false_eq_true, ↓reduceIte, hs] using hmul
  · have herr' := errorExponentAt_true_iff.1 herr
    simp only [Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16), acceptCount] at herr'
    have hmul := Nat.mul_le_mul_right (2 ^ ((enc a).length + 1)) herr'
    rw [Nat.mul_assoc, Nat.sub_mul, ← h2m, ← hs] at hmul
    simp only [↓reduceIte]
    omega

end

end SubexpCompilerCtx

/-! ### Witness acceptance, rejection, and subexponential `NTIME` simulation -/

section WitnessVerification

private theorem exists_packedWitness {qLen L_E : ℕ} (y : BitString qLen)
    (eCode : List (Unbounded.ExtOp × List ℕ) × List ℕ)
    (hE_len : (Circuit.encCode Unbounded.encExtOp eCode).length ≤ L_E) :
    ∃ w : List Bool, w.length = 2 * qLen + 2 * L_E + 4 ∧
      undelimit w = List.ofFn y ∧ SubexpCompilerCtx.eCode w = eCode := by
  let eb := Circuit.encCode Unbounded.encExtOp eCode
  let prefixW := delimit (List.ofFn y) ++ delimit eb
  have hprefW_le : prefixW.length ≤ 2 * qLen + 2 * L_E + 4 := by
    have hplen : prefixW.length = 2 * qLen + 1 + (2 * eb.length + 1) := by
      simp only [prefixW, List.length_append, length_delimit, List.length_ofFn]
    dsimp only [eb] at hplen
    omega
  let pad := List.replicate (2 * qLen + 2 * L_E + 4 - prefixW.length) false
  have hw_split : prefixW ++ pad = delimit (List.ofFn y) ++ (delimit eb ++ pad) := by
    simp [prefixW, List.append_assoc]
  refine ⟨prefixW ++ pad, by simp only [List.length_append, pad, List.length_replicate]; omega,
    by rw [hw_split, undelimit_delimit_append], ?_⟩
  dsimp only [SubexpCompilerCtx.eCode]
  rw [hw_split, dropDelimited_delimit_append, undelimit_delimit_append]
  exact Unbounded.decExtCode.decode_enc eCode

private theorem subexp_yes_witness_accepts {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (ctx : SubexpCompilerCtx enc q p)
    (hq_sat : ∀ (a : α) (y : BitString (q.eval (enc a).length)),
      (ctx.qCirc a (List.ofFn y)).satCount Boolean.interpretation =
        (#{r : BitString (p.eval (enc a).length) |
          V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ ((enc a).length + 1))
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    (hdec₁_no : ∀ z,
      3 * (ctx.c1Circ z).satCount (Unbounded.extInterpretation majority) ≤
        2 ^ (16 * mLen p (enc z.1).length) →
      dec₁ ⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩ = false)
    (hdec₂_yes : ∀ z,
      2 * 2 ^ mLen p (enc z.1).length ≤
        3 * (ctx.c2Circ z).satCount (Unbounded.extInterpretation majority) →
      dec₂ ⟨mLen p (enc z.1).length, ctx.c2Circ z⟩ = true)
    (a : α) (y : BitString (q.eval (enc a).length))
    (hy : ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a true)
    (E : Circuit Unbounded.extSignature (mLen p (enc a).length) (ctx.qCirc a (List.ofFn y)).size)
    (hE_ev : E.eval (Unbounded.extInterpretation majority) =
      (ctx.qCirc a (List.ofFn y)).program.eval Boolean.interpretation)
    (hE_dep : E.depth ≤ ctx.d₀ + 1)
    (hE_len : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ ctx.L_E (enc a).length) :
    ∃ w : List Bool, w.length = 2 * q.eval (enc a).length + 2 * ctx.L_E (enc a).length + 4 ∧
      (if ctx.ok (a, w) = true then
        (if dec₁ ⟨16 * mLen p (enc a).length, ctx.c1Circ (a, w)⟩ = true
          then false
          else dec₂ ⟨mLen p (enc a).length, ctx.c2Circ (a, w)⟩)
      else false) = true := by
  let n : ℕ := (enc a).length
  let m : ℕ := mLen p n
  obtain ⟨w, hw_len, hunf_w, heCode_w⟩ := exists_packedWitness y E.code hE_len
  have hQreal_eq : ctx.qReal (a, w) = ctx.qCirc a (List.ofFn y) := by
    dsimp only [SubexpCompilerCtx.qReal]
    rw [hunf_w]
  obtain ⟨E₁, hE₁c, hE₁d, hE₁l, hE₁ev⟩ :
      ∃ E₁ : Circuit Unbounded.extSignature m (ctx.qReal (a, w)).size,
        SubexpCompilerCtx.eCode w = E₁.code ∧ E₁.depth ≤ ctx.d₀ + 1 ∧
        (Circuit.encCode Unbounded.encExtOp E₁.code).length ≤ ctx.L_E n ∧
        E₁.eval (Unbounded.extInterpretation majority) =
          (ctx.qReal (a, w)).program.eval Boolean.interpretation := by
    rw [hQreal_eq]
    exact ⟨E, heCode_w, hE_dep, hE_len, hE_ev⟩
  have hok_w : ctx.ok (a, w) = true :=
    ctx.ok_mk E₁ (by rw [hunf_w, List.length_ofFn]) hE₁c hE₁d hE₁l
  have hE'_ev : (ctx.evalCircOf hok_w).eval (Unbounded.extInterpretation majority) =
      (ctx.qReal (a, w)).program.eval Boolean.interpretation := by
    rw [Circuit.code_injective ((ctx.evalCircOf_code hok_w).trans hE₁c)]
    exact hE₁ev
  have hdm_zero : (verifyDeMorganExt (ctx.qReal (a, w)) (ctx.evalCircOf hok_w)).satCount
      (Unbounded.extInterpretation majority) = 0 := by
    rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r' _ => by
      simp [(eval_verifyDeMorganExt_eq_false_iff majority _ _ r').2 (congrFun hE'_ev r')]
  have hdec1_false : dec₁ ⟨16 * m, ctx.c1Circ (a, w)⟩ = false := hdec₁_no (a, w) <| by
    rw [ctx.c1Circ_of_ok hok_w, satCount_orAmp_zero majority 16 hdm_zero]
    exact Nat.zero_le _
  have hc2_sat : (ctx.c2Circ (a, w)).satCount (Unbounded.extInterpretation majority) =
      (ctx.qReal (a, w)).satCount Boolean.interpretation := by
    rw [ctx.c2Circ_of_ok hok_w]
    refine congrArg Finset.card (Finset.filter_congr fun r' _ => ?_)
    rw [eval_extractOutput0Ext, congrFun hE'_ev r']
    rfl
  have hdec2_true : dec₂ ⟨m, ctx.c2Circ (a, w)⟩ = true := hdec₂_yes (a, w) <| by
    rw [hc2_sat]
    have h15 := ctx.qReal_satCount_bound_of_errorExponentAt hq_sat hunf_w hy
    simp only [↓reduceIte] at h15
    dsimp only [m, n] at h15 ⊢
    omega
  dsimp only [m, n] at hdec1_false hdec2_true
  exact ⟨w, hw_len, by simp only [hok_w, hdec1_false, Bool.false_eq_true, ↓reduceIte, hdec2_true]⟩

private theorem subexp_no_witness_rejects {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (ctx : SubexpCompilerCtx enc q p)
    (hq_sat : ∀ (a : α) (y : BitString (q.eval (enc a).length)),
      (ctx.qCirc a (List.ofFn y)).satCount Boolean.interpretation =
        (#{r : BitString (p.eval (enc a).length) |
          V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ ((enc a).length + 1))
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    (hdec₁_yes : ∀ z,
      2 * 2 ^ (16 * mLen p (enc z.1).length) ≤
        3 * (ctx.c1Circ z).satCount (Unbounded.extInterpretation majority) →
      dec₁ ⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩ = true)
    (hdec₂_no : ∀ z,
      3 * (ctx.c2Circ z).satCount (Unbounded.extInterpretation majority) ≤
        2 ^ mLen p (enc z.1).length →
      dec₂ ⟨mLen p (enc z.1).length, ctx.c2Circ z⟩ = false)
    (a : α) (w : List Bool)
    (hno : ∀ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)
    (hacc : (if ctx.ok (a, w) = true then
        (if dec₁ ⟨16 * mLen p (enc a).length, ctx.c1Circ (a, w)⟩ = true
          then false
          else dec₂ ⟨mLen p (enc a).length, ctx.c2Circ (a, w)⟩)
      else false) = true) : False := by
  set n : ℕ := (enc a).length
  set m : ℕ := mLen p n
  split_ifs at hacc with hok hdec1
  have hqL : (undelimit w).length = q.eval n := (ctx.ok_spec hok).1
  let y : BitString (q.eval n) := fun i => (undelimit w)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hqL.symm)
  have hy_unf : undelimit w = List.ofFn y :=
    List.ext_getElem (by simp [hqL]) fun i _ _ => by simp [y]
  have hno_y : 16 * (ctx.qReal (a, w)).satCount Boolean.interpretation ≤ 2 ^ m := by
    simpa only [Bool.false_eq_true, ↓reduceIte, m, n] using
      ctx.qReal_satCount_bound_of_errorExponentAt hq_sat hy_unf (hno y)
  have hc1_lt : 3 * (orAmp 16 (verifyDeMorganExt (ctx.qReal (a, w))
      (ctx.evalCircOf hok))).satCount (Unbounded.extInterpretation majority) <
        2 * 2 ^ (16 * m) := by
    by_contra hge
    exact hdec1 (hdec₁_yes (a, w) (ctx.c1Circ_of_ok hok ▸ not_lt.mp hge))
  have hc2_gt : 2 ^ m <
      3 * (extractOutput0Ext (ctx.qReal (a, w)) (ctx.evalCircOf hok)).satCount
        (Unbounded.extInterpretation majority) := by
    by_contra hle
    have hfalse := hdec₂_no (a, w) (ctx.c2Circ_of_ok hok ▸ not_lt.mp hle)
    rw [hfalse] at hacc
    cases hacc
  exact subexp_no_soundness_of_gapCAPP (ctx.qReal (a, w)) (ctx.evalCircOf hok) hno_y hc1_lt hc2_gt

private theorem exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0
    (hGap : HasForallSubexpTC0GapCAPP)
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) {q p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (Q : PromiseProblem α)
    (hyes : ∀ a ∈ Q.yes, ∃ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a true)
    (hno : ∀ a ∈ Q.no, ∀ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set α, B ∈ NTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      Q.yes ⊆ B ∧ Disjoint B Q.no ∧ (Q.yes ∪ Q.no = Set.univ → B = Q.yes) := by
  classical
  obtain ⟨qCirc, C_Q, d_Q, hq_poly, hq_sz, hq_sat⟩ := exists_uniformQueryFamily enc q p hV
  obtain ⟨d₀, cE, kE, hWE⟩ := exists_wireEvaluatorExt_of_circuitEval_mem_TC0
    (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  let s_Q (n : ℕ) : ℕ := C_Q * (2 * n + q.eval n + 2) ^ d_Q
  let L_E (n : ℕ) : ℕ := cE * (mLen p n + s_Q n + 1) ^ kE
  let ctx : SubexpCompilerCtx enc q p := ⟨qCirc, d₀, L_E⟩
  obtain ⟨k_tot, hk_tot_c1, hk_tot_c2, hLE_poly⟩ := exists_tc0_query_k_tot q p C_Q d_Q cE kE
  obtain ⟨C_m, d_m, hm_le⟩ := polynomiallyBounded_iff_le.1
    (by fun_prop : PolynomiallyBounded (fun n => mLen p n))
  let r : ℕ := (d_m + 1) * Nat.ceil ((1 : ℝ) / ε)
  have hr_pos : 1 ≤ r := Nat.mul_pos (Nat.succ_pos _) (Nat.ceil_pos.2 (by positivity))
  obtain ⟨N₀, hroot⟩ := nthRoot_poly_le_ceil_rpow (16 * C_m) d_m hε
  obtain ⟨dec₁, T₁, S₁, C₁, hdec₁O, hdec₁Spec⟩ := hGap (d₀ + 6) k_tot r hr_pos
  obtain ⟨dec₂, T₂, S₂, C₂, hdec₂O, hdec₂Spec⟩ := hGap (d₀ + 1) k_tot r hr_pos
  let ℓ_len (n : ℕ) : ℕ := 2 * q.eval n + 2 * L_E n + 4
  have hLE_u : ComputableInPolyTime L_E encUnary encUnary := by
    change ComputableInPolyTime
      (fun n => cE * ((p + Polynomial.X + 1).eval n +
        C_Q * (2 * n + q.eval n + 2) ^ d_Q + 1) ^ kE) encUnary encUnary
    polytime
  have hℓ_raw_poly : ComputableInPolyTime (fun a => ℓ_len (enc a).length) enc encUnary := by
    change ComputableInPolyTime
      (fun a => 2 * q.eval (enc a).length + 2 * L_E (enc a).length + 4) enc encUnary
    polytime
  obtain ⟨hc₁_poly, hc₂_poly⟩ := ctx.computableInPolyTime_c1_c2 hq_poly hLE_u
  have hbounds (z : α × List Bool) := ctx.c1_c2_bounds hq_sz hk_tot_c1 hk_tot_c2 z
  let c₁Fn (z : α × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
    ⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩
  let c₂Fn (z : α × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
    ⟨mLen p (enc z.1).length, ctx.c2Circ z⟩
  have hdec₁_all (z : α × List Bool) := hdec₁Spec (c₁Fn z) (hbounds z).1.1 (hbounds z).1.2
  have hdec₂_all (z : α × List Bool) := hdec₂Spec (c₂Fn z) (hbounds z).2.1 (hbounds z).2.2
  let B : Set α := {a | ∃ w : List Bool, w.length = ℓ_len (enc a).length ∧
    (if ctx.ok (a, w) = true then (if dec₁ (c₁Fn (a, w)) = true then false else dec₂ (c₂Fn (a, w)))
      else false) = true}
  have hB_NTIME : B ∈ NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ :=
    mem_NTIME_subexp_of_two_gapCAPP_deciders enc hε hr_pos hroot (fun _ => rfl)
      (by dsimp [ℓ_len]; fun_prop) hℓ_raw_poly (ctx.computableInPolyTime_ok hq_poly hLE_u)
      hc₁_poly hc₂_poly (fun p => by dsimp only [c₁Fn]; nlinarith [hm_le (enc p.1).length])
      (fun p => by dsimp only [c₂Fn]; nlinarith [hm_le (enc p.1).length])
      hdec₁O hdec₂O (fun p => (hdec₁_all p).2.2) (fun p => (hdec₂_all p).2.2)
  have hyes_B : Q.yes ⊆ B := fun a ha => by
    obtain ⟨y, hy⟩ := hyes a ha
    obtain ⟨E, hE_ev, hE_dep, -, -, hE_len⟩ := hWE (qCirc a (List.ofFn y))
    have hQsz := hq_sz a (List.ofFn y) List.length_ofFn
    exact subexp_yes_witness_accepts enc q p ctx hq_sat (fun z h => (hdec₁_all z).2.1 h)
      (fun z h => (hdec₂_all z).1 h) a y hy E hE_ev hE_dep
      (hE_len.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by dsimp only [s_Q]; omega) kE)))
  have hno_B : Disjoint B Q.no :=
    Set.disjoint_left.2 fun a ⟨w, _, hacc⟩ ha_no => subexp_no_witness_rejects enc q p ctx hq_sat
      (fun z h => (hdec₁_all z).1 h) (fun z h => (hdec₂_all z).2.1 h) a w (hno a ha_no) hacc
  exact ⟨B, hB_NTIME, hyes_B, hno_B, fun htot =>
    Set.Subset.antisymm (fun a ha => (htot.symm ▸ Set.mem_univ a : a ∈ Q.yes ∪ Q.no).elim id
      fun hn => (Set.disjoint_left.1 hno_B ha hn).elim) hyes_B⟩

end WitnessVerification

/-! ### Public win-win derandomization headline -/

/-- **Win-win subexponential nondeterministic derandomization from `HasForallSubexpTC0GapCAPP`**
([Williams2014], Section 5; [ImpagliazzoKabanetsWigderson2002], Theorem 1.1): if subexponential gap
`TC⁰`-CAPP holds for every constant depth and polynomial encoding size, then either
`P encBits ⊄ TC0`, or across every encoding `enc`,
`PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` for every `ε > 0`,
`BPP enc ⊆ NSUBEXP enc`, and `MA enc ⊆ NSUBEXP enc`. -/
theorem winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP
    (hGap : HasForallSubexpTC0GapCAPP) :
    (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
    (∀ {α : Type} (enc : α ↪ List Bool),
      (∀ ε : ℝ, 0 < ε → PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)) ∧
      BPP enc ⊆ NSUBEXP enc ∧ MA enc ⊆ NSUBEXP enc) := by
  by_cases hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0
  · right
    intro α enc
    have hPBPP : ∀ ε : ℝ, 0 < ε →
        PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊) := by
      intro ε hε Q hQ
      obtain ⟨p, V, hV, hsol⟩ := mem_PromiseBPP_iff_forall_solvesWithErrorExponent.1 hQ 4
      let y₀ (a : α) : BitString ((0 : Polynomial ℕ).eval (enc a).length) := fun i =>
        False.elim (Nat.not_lt_zero i.val (by simpa using i.isLt))
      have hnil (a : α) (y : BitString ((0 : Polynomial ℕ).eval (enc a).length)) :
          List.ofFn y = [] := List.length_eq_zero_iff.1 (by simp)
      obtain ⟨B, hB_nt, hB_y, hB_n, _⟩ :=
        exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0 hGap hP enc (q := 0) hV Q
          (fun a ha => ⟨y₀ a,
            ((hsol a).1 ha).congr fun r => by rw [hnil a (y₀ a), List.nil_append]⟩)
          (fun a ha y =>
            ((hsol a).2 ha).congr fun r => by rw [hnil a y, List.nil_append])
          hε
      exact ⟨B, hB_nt, hB_y, hB_n⟩
    have hMA : MA enc ⊆ NSUBEXP enc := by
      intro A hA
      obtain ⟨q, hq⟩ := mem_MA_iff_exists_forall_errorExponent.1 hA
      obtain ⟨p, V, hV, hMA⟩ := hq 4
      rw [mem_NSUBEXP_iff]
      intro ε hε
      obtain ⟨B, hB_nt, _, _, hBeq⟩ :=
        exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0 hGap hP enc hV
          (PromiseProblem.ofSet A) (fun a ha => (hMA a).1 ha) (fun a ha => (hMA a).2 ha) hε
      have hBeqA : B = A := hBeq PromiseProblem.promise_ofSet
      exact hBeqA ▸ hB_nt
    exact ⟨hPBPP, fun _ hA => hMA (BPP_subset_MA hA), hMA⟩
  · exact Or.inl hP

end Cslib.Circuits.Boolean.Threshold
