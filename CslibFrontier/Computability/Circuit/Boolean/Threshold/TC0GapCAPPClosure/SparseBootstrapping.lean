/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Defs
import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Internal.Helpers
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential-Error Sparse `TC⁰`-CAPP Bootstrapping and Depth-1 Witness

Proves the elementary sparse-error-to-gap bootstrapping step
`hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP`: a deterministic subexponential-time
decider for depth-`≤ d + 1` sparse unweighted majority circuits (`size, totalFanIn ≤ m ^ (1 + α)`)
tolerating error rate `≤ 2 ^ (-⌊m ^ (1 - δ)⌋₊)` implies standard `(2 / 3, 1 / 3)` gap-CAPP for
polynomial-size depth-`≤ d` circuits (`HasForallSubexpDepthGapCAPP d`) via polynomial padding and
`12 * u`-fold independent majority repetition.

Also includes a non-degenerate polynomial-time depth-1 CAPP witness (`decDepth1`) establishing
`HasForallSubexpDepthGapCAPP 1 ∧ HasSubexpErrorSparseDepthCAPP 1` and separating concrete YES/NO
depth-1 circuits at `n = 2` and `n = 4`.

## Main results

* `hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP`
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Turing.MultiTapeTM Cslib.Circuits.Boolean Filter
open TC0GapCAPPClosure.Internal
open scoped Finset

attribute [local irreducible] ComputableInOWithOutput

/-! ### Shared polynomial-to-subexponential time absorption and circuit projections -/

section LocalHelpers

private theorem computableInPolyTime_extArity_code :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1)
      (Unbounded.encExtCircuit 1) encUnary ∧
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code)
      (Unbounded.encExtCircuit 1) (Circuit.encCode Unbounded.encExtOp) :=
  let h :=
    Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  ⟨h.fst', h.snd'⟩

private theorem exists_poly_time_le_two_pow_nthRoot {r : ℕ} (hr : 1 ≤ r) {α : Type*}
    {T n len : α → ℕ} {C d : ℕ} (hT : ∀ c, T c ≤ C * (len c + 1) ^ d) (A k : ℕ) :
    ∃ M : ℕ, ∀ c, len c + 1 ≤ A * (n c + 1) ^ k → T c ≤ M * 2 ^ Nat.nthRoot r (n c) + M := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < r) (C * A ^ d) (k * d))
  refine ⟨max 1 (C * A ^ d * (N₀ + 1) ^ (k * d)), fun c hlen => ?_⟩
  have hpoly : T c ≤ C * A ^ d * (n c + 1) ^ (k * d) :=
    calc T c ≤ C * (len c + 1) ^ d := hT c
      _ ≤ C * (A * (n c + 1) ^ k) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen d)
      _ = C * A ^ d * (n c + 1) ^ (k * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
  by_cases hn : N₀ ≤ n c
  · have h1 := hN₀ (n c) hn
    have h2 : 2 ^ Nat.nthRoot r (n c) ≤
        max 1 (C * A ^ d * (N₀ + 1) ^ (k * d)) * 2 ^ Nat.nthRoot r (n c) :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    omega
  · exact hpoly.trans <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n c + 1 ≤ N₀ + 1) _)).trans
        ((le_max_right 1 _).trans (Nat.le_add_left _ _))

end LocalHelpers

/-! ### Subexponential-error sparse `TC⁰`-CAPP bootstrapping -/

section SubexpErrorSparseTC0CAPP

private abbrev ampMajorityCircuit {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature (t * n) 1 :=
  replicateGate C (Unbounded.ExtOp.gate t)

private theorem satCount_ampMajorityCircuit_exceptional_le {n : ℕ} (u : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    let I := Unbounded.extInterpretation majority
    let t := 12 * u
    (2 * 2 ^ n ≤ 3 * C.satCount I →
      2 ^ u * (2 ^ (t * n) - (ampMajorityCircuit t C).satCount I) ≤ 2 ^ (t * n)) ∧
    (3 * C.satCount I ≤ 2 ^ n →
      2 ^ u * (ampMajorityCircuit t C).satCount I ≤ 2 ^ (t * n)) := by
  intro I
  suffices ∀ t, t = 2 * (6 * u) →
      (2 * 2 ^ n ≤ 3 * C.satCount I →
        2 ^ u * (2 ^ (t * n) - (ampMajorityCircuit t C).satCount I) ≤ 2 ^ (t * n)) ∧
      (3 * C.satCount I ≤ 2 ^ n →
        2 ^ u * (ampMajorityCircuit t C).satCount I ≤ 2 ^ (t * n)) from this (12 * u) (by ring)
  rintro _ rfl
  set f : BitString n → Bool := fun x => C.eval I x 0
  set g : BitString (2 * (6 * u) * n) → Bool := fun x =>
    majority (2 * (6 * u)) fun j => f (BitString.block x j)
  have hsc : (ampMajorityCircuit (2 * (6 * u)) C).satCount I = #{x | g x = true} :=
    congrArg Finset.card (Finset.filter_congr fun x _ => by
      simp only [I, ampMajorityCircuit, eval_replicateGate, Unbounded.extInterpretation_gate, f, g])
  have hspG := card_filter_eq_true_add_eq_false g
  rw [BitString.card, ← hsc] at hspG
  have hspC : C.satCount I + #{s : BitString n | f s = false} = 2 ^ n := by
    simpa [BitString.card, Circuit.satCount, f] using card_filter_eq_true_add_eq_false f
  have hstep (b : Bool) (hP : 2 * 2 ^ n ≤ 3 * #{s : BitString n | f s = b}) :
      2 ^ u * #{x | g x = !b} ≤ 2 ^ (2 * (6 * u) * n) := by
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx => ?_)).trans
      (Cslib.BitString.two_pow_mul_card_filter_card_filter_block_le (m := n) (e := u)
        (R := 6 * u) rfl (fun s => f s = b) hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, majority, threshold_apply,
      BitString.weight] at hx ⊢
    cases b
    · have hsp := card_filter_eq_true_add_eq_false fun j : Fin (2 * (6 * u)) =>
        f (BitString.block x j)
      rw [Fintype.card_fin] at hsp
      simp only [Bool.not_false, decide_eq_true_eq] at hx
      omega
    · simp only [Bool.not_true, decide_eq_false_iff_not] at hx
      omega
  exact ⟨fun hyes => (show 2 ^ (2 * (6 * u) * n) - (ampMajorityCircuit (2 * (6 * u)) C).satCount I =
      #{x | g x = false} by omega) ▸ hstep true hyes,
    fun hno => hsc ▸ hstep false (by omega)⟩

private theorem nthRoot_mul_pow_le {r ℓ n : ℕ} (hr : 1 ≤ r) :
    Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n + 12 := by
  have hr0 : r ≠ 0 := by omega
  have htot0 : r * (ℓ + 2) ≠ 0 := by positivity
  by_cases h12 : 12 ≤ n
  · have hmul : 12 * n ^ (ℓ + 1) ≤ n ^ (ℓ + 2) :=
      (Nat.mul_le_mul_right _ h12).trans_eq (pow_succ' n (ℓ + 1)).symm
    have hpow := Nat.pow_nthRoot_le (n := r * (ℓ + 2)) (a := 12 * n ^ (ℓ + 1)) (Or.inl htot0)
    rw [pow_mul] at hpow
    have hle : Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n :=
      (Nat.le_nthRoot_iff hr0).2 (le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _)
        (hpow.trans hmul))
    omega
  · have h1 : (Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1))) ^ (r * (ℓ + 2)) ≤ 12 ^ (ℓ + 2) :=
      (Nat.pow_nthRoot_le (Or.inl htot0)).trans <|
        (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega : n ≤ 12) (ℓ + 1))).trans_eq
          (pow_succ' 12 (ℓ + 1)).symm
    have hle : Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ 12 :=
      le_of_pow_le_pow_left₀ htot0 (Nat.zero_le _)
        (h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hr)))
    omega

private theorem nthRoot_add_le {r n K : ℕ} (hr : 1 ≤ r) :
    Nat.nthRoot r (n + K) ≤ Nat.nthRoot r n + K + 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  set a := Nat.nthRoot (s + 1) n + 1
  have hlt : n < a ^ (s + 1) := Nat.lt_pow_nthRoot_add_one (Nat.succ_ne_zero s) n
  have hpow_ge : a ^ (s + 1) + K ≤ (a + K) ^ (s + 1) :=
    calc a ^ (s + 1) + K = a * a ^ s + K * 1 := by rw [pow_succ', mul_one]
      _ ≤ a * (a + K) ^ s + K * (a + K) ^ s := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right a K) s))
          (Nat.mul_le_mul_left _ (Nat.one_le_pow s (a + K) (by omega)))
      _ = (a + K) ^ (s + 1) := by rw [← add_mul, ← pow_succ']
  exact ((Nat.nthRoot_lt_iff (Nat.succ_ne_zero s)).2
    (show n + K < (Nat.nthRoot (s + 1) n + K + 1) ^ (s + 1) by
      rw [show Nat.nthRoot (s + 1) n + K + 1 = a + K by omega]; omega)).le

private theorem eventually_amp_wire_le {k ℓ : ℕ} {α : ℝ}
    (hℓ_alpha : ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α) :
    ∀ᶠ n : ℕ in atTop,
      ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤ ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := by
  have hα : 0 < α := lt_of_le_of_lt (by positivity) hℓ_alpha
  have hexp : ((ℓ + k : ℕ) : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * (1 + α) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ))).1 hℓ_alpha
    cast_linarith
  filter_upwards [eventually_ge_atTop 2,
    Cslib.eventually_mul_rpow_le_rpow hexp (2 ^ (k + 1) : ℝ)] with n hn hratio
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnat : 12 * n ^ ℓ * ((n + 1) ^ k + 1) ≤ 12 * (2 ^ (k + 1) * n ^ (ℓ + k)) := by
    have hnk : (n + 1) ^ k ≤ 2 ^ k * n ^ k :=
      (Nat.pow_le_pow_left (by omega) k).trans_eq (mul_pow 2 n k)
    have hpos : 1 ≤ 2 ^ k * n ^ k := Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by omega))
    have h1 : (n + 1) ^ k + 1 ≤ 2 ^ (k + 1) * n ^ k :=
      (Nat.add_le_add hnk hpos).trans_eq (by ring)
    calc 12 * n ^ ℓ * ((n + 1) ^ k + 1)
        ≤ 12 * n ^ ℓ * (2 ^ (k + 1) * n ^ k) := Nat.mul_le_mul_left _ h1
      _ = 12 * (2 ^ (k + 1) * n ^ (ℓ + k)) := by
        rw [pow_add]
        ring
  have hlhs : ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤
      12 * ((2 ^ (k + 1) : ℝ) * (n : ℝ) ^ ((ℓ + k : ℕ) : ℝ)) := by
    simpa only [Real.rpow_natCast] using (by exact_mod_cast hnat :
      ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤ 12 * ((2 ^ (k + 1) : ℝ) * (n : ℝ) ^ (ℓ + k)))
  have hrhs : (12 : ℝ) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 + α)) ≤
      ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ),
      ← Real.rpow_mul hn_pos.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_one 12).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
      (Real.rpow_nonneg hn_pos.le _)
  exact hlhs.trans ((mul_le_mul_of_nonneg_left hratio (by norm_num)).trans hrhs)

private theorem eventually_amp_exc_le {ℓ : ℕ} {δ : ℝ}
    (hℓ_delta : (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ ((n ^ ℓ : ℕ) : ℝ) := by
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) hℓ_delta
  have hexp : ((ℓ + 1 : ℕ) : ℝ) * (1 - δ) < (ℓ : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ))).1 hℓ_delta
    cast_linarith
  filter_upwards [eventually_ge_atTop 2, Cslib.eventually_mul_rpow_le_rpow hexp 12] with n hn h12
  have hn_pos : (0 : ℝ) < n := by positivity
  have h12pow : (12 : ℝ) ^ (1 - δ) ≤ 12 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 12)
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ),
    ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) ℓ]
  exact (mul_le_mul_of_nonneg_right h12pow (by positivity)).trans h12

private def padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨c.1 + N₁, c.2.comp (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁))⟩

private theorem satCount_padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (padExtCirc N₁ c).2.satCount (Unbounded.extInterpretation majority) =
      c.2.satCount (Unbounded.extInterpretation majority) * 2 ^ N₁ := by
  set I := Unbounded.extInterpretation majority
  dsimp only [padExtCirc]
  unfold Circuit.satCount
  have hcard := Finset.card_equiv (Fin.appendEquiv c.1 N₁).symm
    (s := Finset.univ.filter fun x : BitString (c.1 + N₁) =>
      (c.2.comp (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁))).eval I x 0 = true)
    (t := (Finset.univ.filter fun y : BitString c.1 => c.2.eval I y 0 = true) ×ˢ
      (Finset.univ : Finset (BitString N₁)))
    fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        Circuit.eval_comp, Circuit.eval_wiring]
      rfl
  rw [hcard, Finset.card_product, Finset.card_univ, BitString.card]

private theorem computableInPolyTime_padExtCirc (N₁ : ℕ) :
    ComputableInPolyTime (padExtCirc N₁)
      (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1) := by
  let encC := Unbounded.encExtCircuit 1
  obtain ⟨hn, hcode⟩ := computableInPolyTime_extArity_code
  have hrange : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => List.range c.1)
      encC (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hn
  have hwire : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁ : Fin c.1 → Fin (c.1 + N₁))).code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (([] : List (Unbounded.ExtOp × List ℕ)), List.range c.1))
      encC (Circuit.encCode Unbounded.encExtOp)).of_enc_eq fun c =>
      congrArg (Circuit.encCode Unbounded.encExtOp) (by simp only [Circuit.code_wiring_castAdd])
  have hcomp_c := Circuit.computableInPolyTime_code_comp (by polytime) hcode hwire
  have hadd : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1 + N₁) encC encUnary := by
    polytime
  exact (hadd.prod hcomp_c).of_enc_eq fun _ => rfl

private theorem exists_amp_exponent {k : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ ℓ : ℕ, ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α ∧
      (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < δ := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_nat_gt ((k + 2 : ℝ) / α)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_nat_gt (1 / δ)
  refine ⟨max ℓ₁ ℓ₂, ?_, ?_⟩
  · have h1 : (k + 2 : ℝ) < (max ℓ₁ ℓ₂ : ℕ) * α :=
      (div_lt_iff₀ hα).1 (hℓ₁.trans_le (by exact_mod_cast le_max_left ℓ₁ ℓ₂))
    rw [div_lt_iff₀ (by positivity)]
    cast_nlinarith
  · have h2 : (1 : ℝ) < (max ℓ₁ ℓ₂ : ℕ) * δ :=
      (div_lt_iff₀ hδ).1 (hℓ₂.trans_le (by exact_mod_cast le_max_right ℓ₁ ℓ₂))
    rw [div_lt_iff₀ (by positivity)]
    cast_nlinarith

private def ampPadCirc (ℓ N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  let p := padExtCirc N₁ c
  ⟨12 * p.1 ^ ℓ * p.1, ampMajorityCircuit (12 * p.1 ^ ℓ) p.2⟩

private theorem ampPadCirc_params {d k ℓ M₀ N₁ : ℕ} {α δ : ℝ}
    (c : Σ n, Circuit Unbounded.extSignature n 1)
    (hcd : c.2.depth ≤ d) (hclen : (Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k)
    (hM_n' : max M₀ 2 ≤ c.1 + N₁)
    (hwire_n' : ((12 * (c.1 + N₁) ^ ℓ * ((c.1 + N₁ + 1) ^ k + 1) : ℕ) : ℝ) ≤
      ((12 * (c.1 + N₁) ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α))
    (hexc_n' : ((12 * (c.1 + N₁) ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ (((c.1 + N₁) ^ ℓ : ℕ) : ℝ)) :
    (ampPadCirc ℓ N₁ c).1 = 12 * (c.1 + N₁) ^ (ℓ + 1) ∧ M₀ ≤ (ampPadCirc ℓ N₁ c).1 ∧
    (ampPadCirc ℓ N₁ c).2.depth ≤ d + 1 ∧
    ((ampPadCirc ℓ N₁ c).2.size : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) ∧
    ((ampPadCirc ℓ N₁ c).2.totalFanIn : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) ∧
    ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ ≤ (c.1 + N₁) ^ ℓ := by
  set n' := c.1 + N₁
  have hbuild_n : (ampPadCirc ℓ N₁ c).1 = 12 * n' ^ (ℓ + 1) := by
    dsimp only [ampPadCirc, padExtCirc, n']
    rw [pow_succ]
    ring
  have hbuild_M₀ : M₀ ≤ (ampPadCirc ℓ N₁ c).1 :=
    hbuild_n ▸ ((le_max_left M₀ 2).trans hM_n').trans
      ((Nat.le_self_pow (Nat.succ_ne_zero ℓ) n').trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hcode_le_circ : (Circuit.encCode Unbounded.encExtOp c.2.code).length ≤
      (Unbounded.encExtCircuit 1 c).length := by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    change _ ≤ (delimit (encUnary c.1) ++ Circuit.encCode Unbounded.encExtOp c.2.code).length
    rw [List.length_append]
    exact Nat.le_add_left _ _
  have hsf := (size_add_totalFanIn_le_length_encCode c.2 Unbounded.encExtOp).trans
    ((hcode_le_circ.trans hclen).trans (Nat.pow_le_pow_left (by omega : c.1 + 1 ≤ n' + 1) k))
  have hcast_wire {v : ℕ} (hv : v ≤ 12 * n' ^ ℓ * ((n' + 1) ^ k + 1)) :
      (v : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) :=
    hbuild_n ▸ (by exact_mod_cast hv : (v : ℝ) ≤ _).trans hwire_n'
  refine ⟨hbuild_n, hbuild_M₀, by circuit_bound [ampPadCirc, padExtCirc, ampMajorityCircuit],
    hcast_wire ?_, hcast_wire ?_, hbuild_n ▸ Nat.floor_le_of_le hexc_n'⟩
  · simp only [ampPadCirc, padExtCirc, ampMajorityCircuit, size_replicateGate, Circuit.size_comp,
      Circuit.size_wiring, zero_add]
    change 12 * n' ^ ℓ * c.2.size + 1 ≤ _
    rw [Nat.mul_add, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < n')))
  · simp only [ampPadCirc, padExtCirc, ampMajorityCircuit, totalFanIn_replicateGate,
      Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring, zero_add]
    change 12 * n' ^ ℓ * c.2.totalFanIn + 12 * n' ^ ℓ ≤ _
    rw [Nat.mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

private theorem ampPadCirc_satCount_bounds {ℓ N₁ : ℕ} {δ : ℝ}
    (c : Σ n, Circuit Unbounded.extSignature n 1)
    (hfloor_le : ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ ≤ (c.1 + N₁) ^ ℓ) :
    (2 * 2 ^ c.1 ≤ 3 * c.2.satCount (Unbounded.extInterpretation majority) →
      2 ^ ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ * (2 ^ (ampPadCirc ℓ N₁ c).1 -
        (ampPadCirc ℓ N₁ c).2.satCount (Unbounded.extInterpretation majority)) ≤
        2 ^ (ampPadCirc ℓ N₁ c).1) ∧
    (3 * c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 →
      2 ^ ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ *
        (ampPadCirc ℓ N₁ c).2.satCount (Unbounded.extInterpretation majority) ≤
        2 ^ (ampPadCirc ℓ N₁ c).1) := by
  have hpad_sat := satCount_padExtCirc N₁ c
  have hmono := Nat.pow_le_pow_right two_pos hfloor_le
  have hamp := satCount_ampMajorityCircuit_exceptional_le ((c.1 + N₁) ^ ℓ) (padExtCirc N₁ c).2
  refine ⟨fun hyes => (Nat.mul_le_mul_right _ hmono).trans (hamp.1 ?_),
    fun hno => (Nat.mul_le_mul_right _ hmono).trans (hamp.2 ?_)⟩ <;>
  · rw [hpad_sat]
    simp only [padExtCirc, pow_add]
    linarith [Nat.mul_le_mul_right (2 ^ N₁) ‹_›]

/-- **Elementary sparse-error-to-gap bootstrapping for fixed-depth `TC⁰`-CAPP**: a deterministic
subexponential-time decider for depth-`≤ d + 1` sparse unweighted majority circuits
(`size, totalFanIn ≤ m ^ (1 + α)`) tolerating error rate `≤ 2 ^ (-⌊m ^ (1 - δ)⌋₊)`
(`HasSubexpErrorSparseDepthCAPP (d + 1)`) implies standard `(2 / 3, 1 / 3)` gap-CAPP for
polynomial-size depth-`≤ d` circuits (`HasForallSubexpDepthGapCAPP d`) via polynomial padding and
`12 * u`-fold independent majority repetition.

This is an elementary majority-amplification step for the `2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` exceptional-
input regime rather than [ChenTell2019] Theorem 4 / Corollary 5 (Sections 1 and 5, which handles
only `B(m) = 2 ^ (m ^ (1 - c ^ (-d)))` exceptional inputs via a `TC⁰` averaging sampler). Applying
this theorem at every depth `d` maps `HasSubexpErrorSparseTC0CAPP` to `HasForallSubexpTC0GapCAPP`,
feeding directly into `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`
and `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`. -/
theorem hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP {d : ℕ}
    (hS : HasSubexpErrorSparseDepthCAPP (d + 1)) : HasForallSubexpDepthGapCAPP d := by
  intro k r hr
  obtain ⟨α, δ, M₀, hα, hδ, -, halg⟩ := hS
  obtain ⟨ℓ, hℓ_alpha, hℓ_delta⟩ := exists_amp_exponent (k := k) hα hδ
  obtain ⟨decQ, TQ, SQ, C₀, hdecQ_O, hdecQ_spec⟩ := halg (r * (ℓ + 2)) (by nlinarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (((eventually_amp_wire_le hℓ_alpha).and
    (eventually_amp_exc_le hℓ_delta)).and (eventually_ge_atTop (max M₀ 2)))
  obtain ⟨hn, hcode⟩ := computableInPolyTime_extArity_code
  have hop_pt : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
      Unbounded.ExtOp.gate (12 * c.1 ^ ℓ)) (Unbounded.encExtCircuit 1) Unbounded.encExtOp :=
    (by polytime : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
      3 * (12 * c.1 ^ ℓ) + 3) (Unbounded.encExtCircuit 1) encUnary).of_enc_eq fun _ => rfl
  obtain ⟨Tb, Sb, hTb, _, hbuildO⟩ :=
    ((computableInPolyTime_replicateGate hop_pt hn hcode).comp
      (computableInPolyTime_padExtCirc N₁)).exists_computableInO
  obtain ⟨Cb, db, hCb⟩ := hTb.exists_le
  obtain ⟨Mp, hMp⟩ := exists_poly_time_le_two_pow_nthRoot hr (n := fun c => c.1) hCb 2 k
  refine ⟨fun c => decQ (ampPadCirc ℓ N₁ c), fun c => Tb c + TQ (ampPadCirc ℓ N₁ c),
    fun c => Sb c + SQ (ampPadCirc ℓ N₁ c), Mp + C₀ * 2 ^ (12 + N₁ + 1) + C₀,
    hdecQ_O.comp hbuildO, fun c hcd hclen => ?_⟩
  obtain ⟨⟨hwire_n', hexc_n'⟩, hM_n'⟩ := hN₁ (c.1 + N₁) (Nat.le_add_left N₁ c.1)
  obtain ⟨hbuild_n, hbuild_M₀, hbuild_depth, hbuild_size, hbuild_wire, hfloor_le⟩ :=
    ampPadCirc_params c hcd hclen hM_n' hwire_n' hexc_n'
  obtain ⟨hq_yes, hq_no, hq_time⟩ :=
    hdecQ_spec (ampPadCirc ℓ N₁ c) hbuild_M₀ hbuild_depth hbuild_size hbuild_wire
  obtain ⟨hsat_yes, hsat_no⟩ := ampPadCirc_satCount_bounds c hfloor_le
  have h1 := Nat.one_le_pow k (c.1 + 1) (Nat.succ_pos _)
  have hpoly_part := hMp c (by omega)
  have hroot : Nat.nthRoot (r * (ℓ + 2)) (ampPadCirc ℓ N₁ c).1 ≤
      Nat.nthRoot r c.1 + (12 + N₁ + 1) := by
    rw [hbuild_n]
    have h1 := nthRoot_mul_pow_le (r := r) (ℓ := ℓ) (n := c.1 + N₁) hr
    have h2 := nthRoot_add_le (r := r) (n := c.1) (K := N₁) hr
    omega
  have hTQ_le : TQ (ampPadCirc ℓ N₁ c) ≤
      C₀ * 2 ^ (12 + N₁ + 1) * 2 ^ Nat.nthRoot r c.1 + C₀ :=
    hq_time.trans <| (Nat.add_le_add_right
      (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right two_pos hroot)) C₀).trans_eq
      (by rw [pow_add, ← mul_assoc, mul_right_comm])
  refine ⟨fun hyes => hq_yes (hsat_yes hyes), fun hno => hq_no (hsat_no hno),
    (Nat.add_le_add hpoly_part hTQ_le).trans ?_⟩
  rw [add_mul, add_mul]
  omega

end SubexpErrorSparseTC0CAPP

/-! ### Non-degenerate depth-1 CAPP witnesses and boundary checks -/

section DepthOneWitness

private def decDepth1Op (op : Unbounded.ExtOp) : Bool :=
  decide (op.toNat = 1) || (decide (2 < op.toNat) && decide (op.toNat % 3 ≠ 1))

private def decDepth1 (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  let outIdx := c.2.code.2.getD 0 0
  if outIdx < c.1 then false
  else decDepth1Op (c.2.code.1.getD (outIdx - c.1) (.ac .not, [])).1

private theorem computableInPolyTime_decDepth1 :
    ComputableInPolyTime decDepth1 (Unbounded.encExtCircuit 1) encBool := by
  let encC := Unbounded.encExtCircuit 1
  obtain ⟨hn, hcode⟩ := computableInPolyTime_extArity_code
  have hout : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code.2.getD 0 0) encC encNat :=
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      hcode.snd').of_enc_eq fun c =>
      congrArg encNat (by dsimp only [Function.comp_apply]; cases c.2.code.2 <;> rfl)
  have hgate : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        c.2.code.1.getD (c.2.code.2.getD 0 0 - c.1) (.ac .not, []))
      encC (Circuit.encGate Unbounded.encExtOp) :=
    ComputableInPolyTime.listGetD_binary ((Unbounded.ExtOp.ac .not, []) : Unbounded.ExtOp × List ℕ)
      (by polytime) (by polytime)
  have hopNat : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (c.2.code.1.getD (c.2.code.2.getD 0 0 - c.1) (.ac .not, [])).1.toNat) encC encUnary :=
    Unbounded.computableInPolyTime_extOp_toNat.comp hgate.fst'
  have hdecOp : ComputableInPolyTime
      (fun t : ℕ => decide (t = 1) || (decide (2 < t) && decide (t % 3 ≠ 1))) encUnary encBool := by
    polytime
  have hcond : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => decide (c.2.code.2.getD 0 0 < c.1))
      encC encBool :=
    ComputableInPolyTime.binary_lt' hout (ComputableInPolyTime.unary_to_binary.comp hn)
  exact (hcond.ite (ComputableInPolyTime.const false) (hdecOp.comp hopNat)).of_enc_eq fun c =>
    congrArg encBool (by by_cases h : c.2.code.2.getD 0 0 < c.1 <;> simp [decDepth1, decDepth1Op])

private theorem program_wire_input_of_depth_le_one {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) (hk : p.depths k ≤ 1)
    (a : Fin (σ.Arity (p.lines k).op)) :
    ∃ i : Fin n, (p.lines k).wires a = .input i := by
  have hlt := p.wireDepths_lines_lt k a
  cases hw : (p.lines k).wires a with
  | input i => exact ⟨i, rfl⟩
  | gate k' =>
    have := p.depths_pos k'
    rw [hw, Program.wireDepths, Wire.elim_gate] at hlt
    omega

private theorem two_mul_card_of_neg_or {n : ℕ} (f : BitString n → Bool) (b : Bool)
    (h : ∀ x : BitString n, f x = b ∨ f (fun j => !x j) = b) :
    2 ^ n ≤ 2 * #{x : BitString n | f x = b} := by
  let neg : BitString n ≃ BitString n :=
    Function.Involutive.toPerm (fun x j => !x j) (fun x => funext fun j => Bool.not_not (x j))
  have hsum := card_filter_eq_true_add_eq_false (fun x : BitString n => f x == b)
  simp only [BitString.card, beq_iff_eq, beq_eq_false_iff_ne] at hsum
  have hneg_card : #{x : BitString n | f (neg x) = b} = #{x : BitString n | f x = b} :=
    Finset.card_equiv neg fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : #{x : BitString n | f x ≠ b} ≤ #{x : BitString n | f (neg x) = b} :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (h x).resolve_left hx
  omega

private theorem decDepth1Op_dichotomy {n : ℕ} (op : Unbounded.ExtOp)
    (idx : Fin (Unbounded.extSignature.Arity op) → Fin n) (x : BitString n) :
    let I := Unbounded.extInterpretation majority
    I op (fun a => x (idx a)) = decDepth1Op op ∨
    I op (fun a => !x (idx a)) = decDepth1Op op := by
  intro I
  rcases op with (_ | (_ | m) | (_ | m)) | m
  · simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_not, decDepth1Op,
      Unbounded.ExtOp.toNat]
    cases x (idx 0) <;> simp
  · left
    simp [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_and, decDepth1Op,
      Unbounded.ExtOp.toNat]
  · rw [show decDepth1Op (.ac (.and (m + 1))) = false by
      simp [decDepth1Op, Unbounded.ExtOp.toNat, show (3 * (m + 1) + 1) % 3 = 1 by omega]]
    simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
      decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
    cases hx : x (idx 0)
    · exact Or.inl ⟨0, hx⟩
    · exact Or.inr ⟨0, by simp [hx]⟩
  · left
    simp [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decDepth1Op,
      Unbounded.ExtOp.toNat]
  · rw [show decDepth1Op (.ac (.or (m + 1))) = true by
      simp [decDepth1Op, Unbounded.ExtOp.toNat, show 2 < 3 * (m + 1) + 2 by omega]]
    simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]
    cases hx : x (idx 0)
    · exact Or.inr ⟨0, by simp [hx]⟩
    · exact Or.inl ⟨0, hx⟩
  · rw [show decDepth1Op (.gate m) = true by
      simp [decDepth1Op, Unbounded.ExtOp.toNat, show 2 < 3 * m + 3 by omega]]
    simp only [I, Unbounded.extInterpretation_gate, majority, threshold_apply,
      BitString.weight, decide_eq_true_eq]
    have hsplit := card_filter_eq_true_add_eq_false (fun a : Fin m => x (idx a))
    rw [Fintype.card_fin] at hsplit
    have hcomp : #{a : Fin m | (!x (idx a)) = true} = #{a : Fin m | x (idx a) = false} :=
      congrArg Finset.card (Finset.filter_congr fun a _ => by cases x (idx a) <;> decide)
    rw [hcomp]
    omega

private theorem decDepth1_eq_of_satCount {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (hd : C.depth ≤ 1) :
    (2 ^ n < 2 * C.satCount (Unbounded.extInterpretation majority) → decDepth1 ⟨n, C⟩ = true) ∧
    (2 * C.satCount (Unbounded.extInterpretation majority) < 2 ^ n → decDepth1 ⟨n, C⟩ = false) := by
  set I := Unbounded.extInterpretation majority
  have hout_idx : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    simp only [Circuit.code, List.ofFn_succ, List.getD_cons_zero]
  have hneg : ∀ x : BitString n,
      C.eval I x 0 = decDepth1 ⟨n, C⟩ ∨ C.eval I (fun j => !x j) 0 = decDepth1 ⟨n, C⟩ := by
    cases hout : C.outputs 0 with
    | input i =>
      have hdec : decDepth1 ⟨n, C⟩ = false := by
        simp only [decDepth1, hout_idx, hout, Wire.toNat_input, i.isLt, ↓reduceIte]
      intro x
      simp only [hdec, Circuit.eval, Function.comp_apply, hout, Program.trace, Wire.elim_input]
      cases x i <;> simp
    | gate k =>
      have hkd : C.program.depths k ≤ 1 := by
        have hC : C.depth = C.program.depths k := by
          rw [Circuit.depth, Fin.foldl_succ_last, Fin.foldl_zero, Circuit.outputDepths,
            Function.comp_apply, Fin.last_zero, hout, Program.wireDepths, Wire.elim_gate,
            Nat.zero_max]
        omega
      have hcode_k : (C.code.1.getD (C.code.2.getD 0 0 - n) (.ac .not, [])).1 =
          (C.program.lines k).op := by
        rw [hout_idx, hout, Wire.toNat_gate, Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ (by rw [Circuit.length_code_fst]; exact k.isLt)]
        change (C.program.code[k.val]'(by rw [Program.length_code]; exact k.isLt)).1 = _
        simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn, Line.code_fst]
      have hdec : decDepth1 ⟨n, C⟩ = decDepth1Op (C.program.lines k).op := by
        simp only [decDepth1, hout_idx, hout, Wire.toNat_gate, show ¬ n + k.val < n by omega,
          ↓reduceIte, ← hcode_k]
      choose idx hidx using fun a => program_wire_input_of_depth_le_one C.program k hkd a
      intro x
      have heval_in (y : BitString n) :
          C.eval I y 0 = I (C.program.lines k).op fun a => y (idx a) := by
        simp only [Circuit.eval, Function.comp_apply, hout, Program.trace_gate]
        exact congrArg (I _) (funext fun a => by rw [hidx a, Program.trace, Wire.elim_input])
      rw [heval_in x, heval_in (fun j => !x j), hdec]
      exact decDepth1Op_dichotomy (C.program.lines k).op idx x
  have hcard := two_mul_card_of_neg_or (fun x => C.eval I x 0) (decDepth1 ⟨n, C⟩) hneg
  have hsp := card_filter_eq_true_add_eq_false (fun x : BitString n => C.eval I x 0)
  rw [BitString.card] at hsp
  change C.satCount I + _ = 2 ^ n at hsp
  cases hdec : decDepth1 ⟨n, C⟩ <;> rw [hdec] at hcard
  · exact ⟨fun h => by omega, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun h => by change 2 ^ n ≤ 2 * C.satCount I at hcard; omega⟩

private theorem hasForallSubexpDepthGapCAPP_one : HasForallSubexpDepthGapCAPP 1 := by
  obtain ⟨Td, Sd, hTd, _, hdecO⟩ := computableInPolyTime_decDepth1.exists_computableInO
  obtain ⟨C, d, hTd_le⟩ := hTd.exists_le
  intro k r hr
  obtain ⟨C₀, hC₀⟩ := exists_poly_time_le_two_pow_nthRoot hr (n := fun c => c.1) hTd_le 2 k
  refine ⟨decDepth1, Td, Sd, C₀, hdecO, fun c hd hlen => ?_⟩
  have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
  have hdec := decDepth1_eq_of_satCount c.2 hd
  exact ⟨fun hyes => hdec.1 (by omega), fun hno => hdec.2 (by omega),
    hC₀ c (by have := Nat.one_le_pow k (c.1 + 1) (Nat.succ_pos _); omega)⟩

private theorem hasSubexpErrorSparseDepthCAPP_one : HasSubexpErrorSparseDepthCAPP 1 := by
  obtain ⟨Td, Sd, hTd, _, hdecO⟩ := computableInPolyTime_decDepth1.exists_computableInO
  obtain ⟨C, d, hTd_le⟩ := hTd.exists_le
  refine ⟨1, 1 / 2, 4, by norm_num, by norm_num, by norm_num, fun r hr => ?_⟩
  obtain ⟨C₀, hC₀⟩ :=
    exists_poly_time_le_two_pow_nthRoot hr (n := fun c => c.1) hTd_le (35 * 64 + 1) 6
  refine ⟨decDepth1, Td, Sd, C₀, hdecO, fun c hm hd hsz hfi => ?_⟩
  have hfl : 2 ≤ ⌊(c.1 : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊ := by
    rw [Nat.le_floor_iff (by positivity), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (c.1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)
  have hpow4 : 4 ≤ 2 ^ ⌊(c.1 : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊ :=
    (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right two_pos hfl
  have hle_sq {v : ℕ} (hv : (v : ℝ) ≤ (c.1 : ℝ) ^ ((1 : ℝ) + 1)) : v ≤ c.1 ^ 2 := by
    exact_mod_cast (by simpa [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] using hv :
      (v : ℝ) ≤ ((c.1 ^ 2 : ℕ) : ℝ))
  have hszN := hle_sq hsz
  have hfiN := hle_sq hfi
  have hlen1 : (Unbounded.encExtCircuit 1 c).length + 1 ≤ (35 * 64 + 1) * (c.1 + 1) ^ 6 := by
    have hsq : c.1 ^ 2 ≤ (c.1 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    have h1pos : 1 ≤ (c.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h6pos : 1 ≤ (c.1 + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hp1 : c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by omega
    have hp2 : c.2.totalFanIn + 1 ≤ 4 * (c.1 + 1) ^ 2 := by omega
    have hp3 : c.1 + c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by nlinarith
    have hlen := (length_encExtCircuit_le c).trans
      (calc 35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2)
          ≤ 35 * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) := by gcongr
        _ = 35 * 64 * (c.1 + 1) ^ 6 := by ring)
    omega
  have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
  have hdec := decDepth1_eq_of_satCount c.2 hd
  refine ⟨fun hyes => hdec.1 ?_, fun hno => hdec.2 ?_, hC₀ c hlen1⟩
  · have := (Nat.mul_le_mul_right _ hpow4).trans hyes
    omega
  · have := (Nat.mul_le_mul_right _ hpow4).trans hno
    omega

/-- Non-degenerate depth-1 CAPP witness: `decDepth1` witnesses both
`HasForallSubexpDepthGapCAPP 1` and `HasSubexpErrorSparseDepthCAPP 1`, separating inhabited
depth-1 YES and NO circuits both at `n = 2` (`or 2`, acceptance probability `3 / 4 ≥ 2 / 3`, vs.
`and 2`, acceptance probability `1 / 4 ≤ 1 / 3`) and at `n = 4 ≥ M₀ = 4` (`or 4`, error rate
`1 / 16 ≤ 1 / 4 = 2 ^ (-⌊4 ^ (1 / 2)⌋₊)`, vs. `and 4`, acceptance probability `1 / 16 ≤ 1 / 4`,
with `size = 1 ≤ 4 ^ 2` and `totalFanIn = 4 ≤ 4 ^ 2`). -/
private example :
    HasForallSubexpDepthGapCAPP 1 ∧
    HasSubexpErrorSparseDepthCAPP 1 ∧
    let cYes : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨2, Circuit.oneGate (.ac (.or 2)) id⟩
    let cNo : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨2, Circuit.oneGate (.ac (.and 2)) id⟩
    let cYes4 : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨4, Circuit.oneGate (.ac (.or 4)) id⟩
    let cNo4 : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨4, Circuit.oneGate (.ac (.and 4)) id⟩
    cYes.2.depth ≤ 1 ∧ cNo.2.depth ≤ 1 ∧
    2 * 2 ^ cYes.1 ≤ 3 * cYes.2.satCount (Unbounded.extInterpretation majority) ∧
    3 * cNo.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ cNo.1 ∧
    decDepth1 cYes = true ∧ decDepth1 cNo = false ∧
    4 ≤ cYes4.1 ∧ 4 ≤ cNo4.1 ∧ cYes4.2.depth ≤ 1 ∧ cNo4.2.depth ≤ 1 ∧
    cYes4.2.size ≤ cYes4.1 ^ 2 ∧ cYes4.2.totalFanIn ≤ cYes4.1 ^ 2 ∧
    cNo4.2.size ≤ cNo4.1 ^ 2 ∧ cNo4.2.totalFanIn ≤ cNo4.1 ^ 2 ∧
    4 * (2 ^ cYes4.1 - cYes4.2.satCount (Unbounded.extInterpretation majority)) ≤ 2 ^ cYes4.1 ∧
    4 * cNo4.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ cNo4.1 ∧
    decDepth1 cYes4 = true ∧ decDepth1 cNo4 = false :=
  ⟨hasForallSubexpDepthGapCAPP_one, hasSubexpErrorSparseDepthCAPP_one, by decide⟩

end DepthOneWitness

end Cslib.Circuits.Boolean.Threshold
