/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Complexity.FineGrained.SeededPlurality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Randomized time bounds with a power in the exponent

The power-exponential time bound for seeded promise solvers uses the same parameter and
encoded-length factors as the deterministic bound.

## Main definitions

* `Cslib.Complexity.SolvesWithErrorInPowerExpTime`: a worst-case time bound for seeded solvers.
* `Cslib.Complexity.ComputesWithErrorInPowerExpTime`: the bound for returning exact values.

## Main results

* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.mono_measure`: enlarge the instance parameter.
* `Cslib.Complexity.solvesWithErrorInPowerExpTime_deterministic_iff`: at zero error, the
  bound for a language agrees with deterministic decidability.
* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.of_promiseReduction`: transfer the power
  bound through a deterministic promise reduction.
* `Cslib.Complexity.ComputesWithErrorInPowerExpTime.of_reduction`: transfer an exact-output
  solver through deterministic preprocessing.
* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.of_seededVerifier`: allocate a unary seed
  when the verifier's error guarantees hold at every length above a power-exponential bound.
* `Cslib.Complexity.ComputesWithErrorInPowerExpTime.of_seededVerifier`: the same seed preparation
  for exact-output computations.
* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.exists_amplifiedVerifier`: amplify with an
  input-dependent unary error schedule, preserving the power in the time bound.
* `Cslib.Complexity.ComputesWithErrorInPowerExpTime.exists_amplifiedVerifier`:
  amplify exact-output computations using the same schedule and a plurality verifier.
* `Cslib.Complexity.ComputesWithErrorInPowerExpTime.combine_polyTime`:
  apply a polynomial-time function to two exact outputs with the same error and power bounds.
* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.of_polyTime_linear_reduction`:
  transfer along a polynomial-time many-one reduction with linear parameter blowup.
-/

public section

namespace Cslib.Complexity

open PromiseProblem Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {μ : α → ℕ} {p : ℝ}

/-- A solver with error profile `E` runs in time
`2 ^ (C * (μ a + 1) ^ p) * (L + 1) ^ e` up to constant factors for some `C,e : ℕ`,
where `L` is the encoded input length. The time bound holds on every seed. -/
@[expose] def SolvesWithErrorInPowerExpTime (Q : PromiseProblem α) (enc : α ↪ List Bool)
    (E : ErrorModel) (μ : α → ℕ) (p : ℝ) : Prop :=
  ∃ C e : ℕ, SolvesWithErrorInTimeO Q enc E
    fun a => (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e

/-- Exact-output randomized computation with time exponential in the `p`-th power of
`μ a + 1` and polynomial in the original encoded input length. -/
@[expose] def ComputesWithErrorInPowerExpTime {β : Type} [DecidableEq β] (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) (ε : ℝ) (μ : α → ℕ) (p : ℝ) : Prop :=
  ∃ C e : ℕ, ComputesWithErrorInTimeO f enc encOut ε
    fun a => (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e

/-- Relaxing the error profile preserves the power-exponential running time. -/
theorem SolvesWithErrorInPowerExpTime.mono_error {Q : PromiseProblem α} {E₁ E₂ : ErrorModel}
    (h : SolvesWithErrorInPowerExpTime Q enc E₁ μ p) (hE : E₁ ≤ E₂) :
    SolvesWithErrorInPowerExpTime Q enc E₂ μ p := by
  obtain ⟨C, e, h⟩ := h
  exact ⟨C, e, h.mono_error hE⟩

/-- At a nonnegative power, enlarging the instance parameter only relaxes the time bound. -/
theorem SolvesWithErrorInPowerExpTime.mono_measure {Q : PromiseProblem α} {E : ErrorModel}
    {ν : α → ℕ} (h : SolvesWithErrorInPowerExpTime Q enc E μ p)
    (hμ : ∀ a, μ a ≤ ν a) (hp : 0 ≤ p) :
    SolvesWithErrorInPowerExpTime Q enc E ν p := by
  obtain ⟨C, e, h⟩ := h
  refine ⟨C, e, h.mono 1 (fun a => ?_) (fun _ => by positivity)⟩
  have hbase : (μ a + 1 : ℝ) ≤ (ν a + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right (hμ a) 1
  exact (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hp)
      (Nat.cast_nonneg C)) le_rfl).trans (by simp)

private theorem exists_seededClockOfWidth {β : Type} {encOut : β ↪ List Bool}
    {q : ℝ} (hpq : p ≤ q) {ℓ : α → ℕ} {V : α × List Bool → β}
    (hℓ : ComputableInPowerExpTime ℓ enc encUnary μ q)
    (hV : ComputableInPowerExpTime V (encProd enc encBits) encOut (μ ∘ Prod.fst) p) :
    ∃ (C d c : ℕ) (tℓ : α → ℕ) (tV : α × List Bool → ℕ),
      ComputableInOWithOutput ℓ enc encUnary tℓ tℓ ∧
      ComputableInOWithOutput V (encProd enc encBits) encOut tV tV ∧
      ∀ a w, w.length = ℓ a →
        ((enc a).length + tℓ a + tV (a, w) : ℝ) ≤
          c * ((2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ q) * ((enc a).length + 1 : ℝ) ^ d) + c := by
  obtain ⟨C, d, hℓ⟩ := hℓ
  obtain ⟨tℓ, c, hℓ, htℓ⟩ := hℓ.exists_computableInO
  obtain ⟨l, hlen⟩ := hℓ.length_le_time
  obtain ⟨D, f, hV⟩ := hV
  obtain ⟨tV, k, hV, htV⟩ := hV.exists_computableInO
  let d' := max d 1
  let P (a : α) : ℝ := 2 ^ (C * (μ a + 1 : ℝ) ^ q) * ((enc a).length + 1) ^ d'
  let X (a : α) : ℝ := 2 ^ (D * (μ a + 1 : ℝ) ^ p)
  let K := 2 * c + 1
  let J := l * K + 3
  let M := 1 + k * (2 * J + 1) ^ f + k
  refine ⟨⌈(D : ℝ)⌉₊ + C * (f + 1), d' * (f + 1), K + M, tℓ, tV, hℓ, hV, ?_⟩
  intro a w hw
  have hP : ((enc a).length + 1 : ℝ) ≤ P a := by
    simpa only [pow_one] using pow_le_two_rpow_mul_pow (L := (enc a).length) (d := 1)
      (x := C * (μ a + 1 : ℝ) ^ q) (by positivity) (le_max_right d 1)
  have hP₁ : 1 ≤ P a := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hP
  have hX₁ : 1 ≤ X a := Real.one_le_rpow one_le_two (by positivity)
  have ht : (tℓ a : ℝ) ≤ (2 * c : ℝ) * P a :=
    le_two_mul_mul_of_le_mul_add (htℓ a)
      (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl (le_max_left d 1)) hP₁
  have hstart : ((enc a).length : ℝ) + tℓ a ≤ K * P a := by
    dsimp only [K]
    cast_linarith
  have hseed : (w.length : ℝ) ≤ l * ((tℓ a : ℝ) + 1) := by
    exact_mod_cast (by simpa only [hw, encUnary_apply, List.length_replicate] using hlen a)
  have hframe : ((encProd enc encBits (a, w)).length : ℝ) ≤ J * (P a + 1) := by
    have hseed' : (w.length : ℝ) ≤ l * (K * (P a + 1)) :=
      hseed.trans (mul_le_mul_of_nonneg_left (by dsimp only [K]; cast_linarith) (Nat.cast_nonneg l))
    simp only [length_encProd, encBits_apply, J]
    push_cast
    linarith
  have hverifier := reduction_add_time_le hP₁ hX₁ (C := 1) zero_le_one hframe
    (one_mul _).symm.le (htV (a, w))
  have hstep : (tV (a, w) : ℝ) ≤ M * (X a * P a ^ (f + 1)) := by
    dsimp only [M]
    rw [mul_one] at hverifier
    cast_linarith
  have hlarge : P a ≤ X a * P a ^ (f + 1) :=
    (le_self_pow₀ hP₁ (Nat.succ_ne_zero f)).trans (le_mul_of_one_le_left (by positivity) hX₁)
  have hwork : ((enc a).length : ℝ) + tℓ a + tV (a, w) ≤ (K + M : ℕ) * (X a * P a ^ (f + 1)) := by
    cast_nlinarith [hlarge]
  have henv := power_reduction_envelope_le (C := C) (d := d') (e := f)
    (x := (μ a + 1 : ℝ)) (y := ((enc a).length + 1 : ℝ)) (R := (D : ℝ))
    (q := q) (r := p) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (by positivity) (Nat.cast_nonneg D)
  rw [max_eq_left hpq] at henv
  exact (hwork.trans (by gcongr)).trans (le_add_of_nonneg_right (by positivity))

private theorem exists_seededClock {β : Type} {encOut : β ↪ List Bool}
    (hμ : ComputableInPolyTime μ enc encUnary) (hp : p < 1) {V : α × List Bool → β}
    (hV : ComputableInPowerExpTime V (encProd enc encBits) encOut (μ ∘ Prod.fst) p)
    (A e : ℕ) :
    ∃ (q : ℝ) (C d c : ℕ) (ℓ tℓ : α → ℕ) (tV : α × List Bool → ℕ),
      p < q ∧ 0 < q ∧ q < 1 ∧
      (∀ a, (2 : ℝ) ^ (A * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e ≤ ℓ a) ∧
      ComputableInOWithOutput ℓ enc encUnary tℓ tℓ ∧
      ComputableInOWithOutput V (encProd enc encBits) encOut tV tV ∧
      ∀ a w, w.length = ℓ a →
        ((enc a).length + tℓ a + tV (a, w) : ℝ) ≤
          c * ((2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ q) * ((enc a).length + 1) ^ d) + c := by
  obtain ⟨q, ℓ, hpq, hq₀, hq₁, hℓ, hwidth⟩ :=
    exists_computableInPowerExpTime_unary_majorant hμ hp A e
  obtain ⟨C, d, c, tℓ, tV, hℓ, hV, htime⟩ := exists_seededClockOfWidth hpq.le hℓ hV
  exact ⟨q, C, d, c, ℓ, tℓ, tV, hpq, hq₀, hq₁, hwidth, hℓ, hV, htime⟩

/-- A verifier whose error guarantees hold at every seed length above a power-exponential
threshold yields a seeded solver. The chosen seed length is computable in unary, and the
solver accounts for generating it and running on the full framed input at a power below one. -/
theorem SolvesWithErrorInPowerExpTime.of_seededVerifier {Q : PromiseProblem α} {E : ErrorModel}
    (hμ : ComputableInPolyTime μ enc encUnary) (hp : p < 1) {V : α × List Bool → Bool}
    (hV : ComputableInPowerExpTime V (encProd enc encBits) encBool (μ ∘ Prod.fst) p)
    (A e : ℕ)
    (hyes : ∀ a ∈ Q.yes, ∀ n : ℕ,
      (2 : ℝ) ^ (A * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e ≤ n →
      (acceptCount (fun x => !V x) a n : ℝ) ≤ E.yesErr * (2 : ℝ) ^ n)
    (hno : ∀ a ∈ Q.no, ∀ n : ℕ,
      (2 : ℝ) ^ (A * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e ≤ n →
      (acceptCount V a n : ℝ) ≤ E.noErr * (2 : ℝ) ^ n) :
    ∃ q : ℝ, p < q ∧ 0 < q ∧ q < 1 ∧ SolvesWithErrorInPowerExpTime Q enc E μ q := by
  obtain ⟨q, C, d, c, ℓ, tℓ, tV, hpq, hq₀, hq₁, hwidth, hℓ, hV, htime⟩ :=
    exists_seededClock hμ hp hV A e
  exact ⟨q, hpq, hq₀, hq₁, C, d, ℓ, V, tℓ, tℓ, tV, tV, c, hℓ, hV, htime,
    fun a ha => hyes a ha (ℓ a) (hwidth a), fun a ha => hno a ha (ℓ a) (hwidth a)⟩

/-- An exact-output verifier with error at most `ε` at every seed width above a
power-exponential threshold yields a native solver. Preparing the unary seed width and
running the verifier on the whole framed input keep the exponent power below one. -/
theorem ComputesWithErrorInPowerExpTime.of_seededVerifier {β : Type} [DecidableEq β]
    {f : α → β} {encOut : β ↪ List Bool} {ε : ℝ}
    (hμ : ComputableInPolyTime μ enc encUnary) (hp : p < 1) {V : α × List Bool → β}
    (hV : ComputableInPowerExpTime V (encProd enc encBits) encOut (μ ∘ Prod.fst) p)
    (A e : ℕ)
    (herror : ∀ a (n : ℕ),
      (2 : ℝ) ^ (A * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e ≤ n →
      (acceptCount (fun x => V x != f x.1) a n : ℝ) ≤ ε * (2 : ℝ) ^ n) :
    ∃ q : ℝ, p < q ∧ 0 < q ∧ q < 1 ∧ ComputesWithErrorInPowerExpTime f enc encOut ε μ q := by
  obtain ⟨q, C, d, c, ℓ, tℓ, tV, hpq, hq₀, hq₁, hwidth, hℓ, hV, htime⟩ :=
    exists_seededClock hμ hp hV A e
  exact ⟨q, hpq, hq₀, hq₁, C, d, ℓ, V, tℓ, tℓ, tV, tV, c, hℓ, hV, htime,
    fun a => herror a (ℓ a) (hwidth a)⟩

private def amplificationRounds (target : α → ℕ) (a : α) : ℕ := 10 * (target a + 1)

/-- Prepare the repetition schedule and bound the setup and legal per-run clocks. The same
budget applies to the original input or to a longer encoding containing it. -/
private theorem exists_amplificationBudget {C e c : ℕ} {target ℓ Tℓ Sℓ : α → ℕ}
    {Tv : α × List Bool → ℕ}
    (htarget : ComputableInPolyTime target enc encUnary)
    (hℓ : ComputableInOWithOutput ℓ enc encUnary Tℓ Sℓ)
    (htime : ∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤
      c * (2 ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e) + c) :
    ∃ (Tr Sr R : α → ℕ) (E : ℕ),
      ComputableInOWithOutput (amplificationRounds target) enc encUnary Tr Sr ∧
      (∀ a w, w.length = ℓ a → Tv (a, w) ≤ R a) ∧
      ∀ {γ : Type} (a : γ → α) (l : γ → ℕ), (∀ x, (enc (a x)).length ≤ l x) →
        let budget (x : γ) := ⌈(2 : ℝ) ^ (C * (μ (a x) + 1 : ℝ) ^ p) * (l x + 1 : ℝ) ^ E⌉₊
        PolyBounded budget l ∧ PolyBounded budget (Tr ∘ a) ∧
          PolyBounded budget (amplificationRounds target ∘ a) ∧
          PolyBounded budget (Tℓ ∘ a) ∧ PolyBounded budget (ℓ ∘ a) ∧
          PolyBounded budget (R ∘ a) := by
  have hrounds : ComputableInPolyTime (amplificationRounds target) enc encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10)
      (ComputableInPolyTime.unary_add' htarget (ComputableInPolyTime.const 1))
  obtain ⟨Tr, Sr, hTr, _, hr⟩ := hrounds.exists_computableInO
  obtain ⟨cr, hlenR⟩ := hr.length_le_time
  obtain ⟨cℓ, hlenℓ⟩ := hℓ.length_le_time
  let X (a : α) : ℝ := 2 ^ (C * (μ a + 1 : ℝ) ^ p)
  let P (a : α) : ℝ := X a * ((enc a).length + 1) ^ e
  let R (a : α) : ℕ := ⌈c * P a + c⌉₊
  have hTℓ (a : α) : (Tℓ a : ℝ) ≤ c * P a + c := by
    have ht := htime a (List.replicate (ℓ a) false) (List.length_replicate ..)
    linarith [Nat.cast_nonneg (α := ℝ) (enc a).length,
      Nat.cast_nonneg (α := ℝ) (Tv (a, List.replicate (ℓ a) false))]
  have hR (a : α) (w : List Bool) (hw : w.length = ℓ a) : Tv (a, w) ≤ R a := by
    have ht := htime a w hw
    have ht' : (Tv (a, w) : ℝ) ≤ c * P a + c := by
      linarith [Nat.cast_nonneg (α := ℝ) (enc a).length, Nat.cast_nonneg (α := ℝ) (Tℓ a)]
    exact Nat.cast_le.mp (ht'.trans (Nat.le_ceil _))
  obtain ⟨K, b, hTr'⟩ := hTr.exists_le
  let E := max (max e b) 1
  refine ⟨Tr, Sr, R, E, hr, hR, ?_⟩
  intro β a l hl size'
  have hX (x : β) : 1 ≤ X (a x) := Real.one_le_rpow one_le_two (by positivity)
  have hL (x : β) : 1 ≤ (l x + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hfull (x : β) : X (a x) * (l x + 1 : ℝ) ^ E ≤ size' x := Nat.le_ceil _
  have hbound (m : ℕ) (hm : m ≤ E) (x : β) :
      (((enc (a x)).length : ℝ) + 1) ^ m ≤ (l x + 1 : ℝ) ^ E :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (hl x) 1) _).trans
      (pow_le_pow_right₀ (hL x) hm)
  have hl' (x : β) : l x ≤ size' x := by
    have h1 : (l x + 1 : ℝ) ^ 1 ≤ (l x + 1 : ℝ) ^ E := pow_le_pow_right₀ (hL x) (le_max_right _ _)
    have h2 : (l x + 1 : ℝ) ^ E ≤ X (a x) * (l x + 1 : ℝ) ^ E :=
      le_mul_of_one_le_left (by positivity) (hX x)
    exact_mod_cast (by linarith [hfull x] : (l x : ℝ) ≤ size' x)
  have hP (x : β) : P (a x) ≤ size' x :=
    (mul_le_mul_of_nonneg_left (hbound e (by omega) x) (by positivity)).trans (hfull x)
  have hTr'' (x : β) : Tr (a x) ≤ K * size' x := by
    have hb' : ((enc (a x)).length + 1) ^ b ≤ size' x := by
      exact_mod_cast (hbound b (by omega) x).trans
        ((le_mul_of_one_le_left (by positivity) (hX x)).trans (hfull x))
    exact (hTr' (a x)).trans (Nat.mul_le_mul_left K hb')
  have hcost (x : β) : c * P (a x) + c ≤ (c * size' x + c : ℕ) := by push_cast; gcongr; exact hP x
  have hTℓ' (x : β) : Tℓ (a x) ≤ c * size' x + c := Nat.cast_le.mp ((hTℓ (a x)).trans (hcost x))
  have hR' (x : β) : R (a x) ≤ c * size' x + c := Nat.ceil_le.mpr (hcost x)
  dsimp only [R] at hR'
  simp only [encUnary_apply, List.length_replicate] at hlenR hlenℓ
  have hTr₀ : PolyBounded size' (Tr ∘ a) := by growth_poly [hTr'']
  have hTℓ₀ : PolyBounded size' (Tℓ ∘ a) := by growth_poly [hTℓ']
  exact ⟨by growth_poly [hl'], hTr₀, by growth_poly [fun x => hlenR (a x)],
    hTℓ₀, by growth_poly [fun x => hlenℓ (a x)], by growth_poly [hR']⟩

private theorem amplificationRate (k : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (10 * (k + 1)) ≤ (1 / 3 : ℝ) / 2 ^ k := by
  rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num, pow_mul]
  calc _ ≤ (1 / 3 : ℝ) ^ (k + 1) := by gcongr; norm_num
    _ = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := pow_succ' ..
    _ ≤ (1 / 3 : ℝ) * (1 / 2) ^ k := by gcongr; norm_num
    _ = _ := by simp only [div_eq_mul_inv, one_mul, inv_pow]

/-- A polynomial-time unary schedule `target` can lower bounded two-sided error to
`(1 / 3) / 2 ^ target a` by strict majority. Both the amplified unary seed length and the
verifier retain the solver's power in the exponent. The verifier's bound charges the length
of the whole framed seed input and applies even to seeds of a different length. -/
theorem SolvesWithErrorInPowerExpTime.exists_amplifiedVerifier {Q : PromiseProblem α}
    {target : α → ℕ} (htarget : ComputableInPolyTime target enc encUnary)
    (h : SolvesWithErrorInPowerExpTime Q enc ErrorModel.bounded μ p) :
    ∃ (width : α → ℕ) (verify : α × List Bool → Bool),
      ComputableInPowerExpTime width enc encUnary μ p ∧
      ComputableInPowerExpTime verify (encProd enc encBits) encBool (μ ∘ Prod.fst) p ∧
      (∀ a ∈ Q.yes, (acceptCount (fun x => !verify x) a (width a) : ℝ) ≤
        ((1 / 3 : ℝ) / 2 ^ target a) * 2 ^ width a) ∧
      (∀ a ∈ Q.no, (acceptCount verify a (width a) : ℝ) ≤
        ((1 / 3 : ℝ) / 2 ^ target a) * 2 ^ width a) := by
  obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, htime, hyes, hno⟩ := h
  obtain ⟨Tr, Sr, R, E, hr, hR, hbounds⟩ := exists_amplificationBudget htarget hℓ htime
  obtain ⟨d, f, g, _, _, hwidth, hverify, herror⟩ :=
    computableInO_amplifySeededMajority hℓ hr hV hR
  have hw := ComputableInPowerExpTime.of_polyBounded_time
    (μA := μ) (p := p) (C := C) (e := E) hwidth (by
    obtain ⟨hL, hR, hround, hT, hℓ', _⟩ := hbounds id (fun a => (enc a).length) (fun _ => le_rfl)
    simp only [id_eq, Function.comp_id] at hL hR hround hT hℓ'
    growth_poly)
  have hv := ComputableInPowerExpTime.of_polyBounded_time
    (μA := μ ∘ Prod.fst) (p := p) (C := C) (e := E) hverify (by
    obtain ⟨hL, hTr', hround, hT, _, hR'⟩ := hbounds Prod.fst
      (fun x => (encProd enc encBits x).length) (length_le_encProd_left enc encBits)
    dsimp only [Function.comp_apply]
    growth_poly)
  have herrEq (a : α) (truth : Bool) (he :
      (acceptCount (fun p => V p != truth) a (ℓ a) : ℝ) ≤ (1 / 3 : ℝ) * 2 ^ ℓ a) :=
    (herror a truth (by norm_num) (by norm_num) he).trans
      (mul_le_mul_of_nonneg_right (amplificationRate (target a)) (by positivity))
  refine ⟨_, _, hw, hv, fun a ha => ?_, fun a ha => ?_⟩
  · simpa only [Bool.bne_true] using herrEq a true
      (by simpa only [Bool.bne_true, ErrorModel.bounded, ErrorModel.twoSided] using hyes a ha)
  · simpa only [Bool.bne_false] using herrEq a false
      (by simpa only [Bool.bne_false, ErrorModel.bounded, ErrorModel.twoSided] using hno a ha)

/-- Plurality of independent runs amplifies exact output at error `1 / 3` to
`(1 / 3) / 2 ^ target a` for a polynomial-time unary schedule. Both the new seed width and
the verifier retain the original power in the exponent. The verifier's time bound applies
to every supplied tape, and the error bound uses a uniform tape of the prescribed width. -/
theorem ComputesWithErrorInPowerExpTime.exists_amplifiedVerifier {β : Type} [DecidableEq β]
    {f : α → β} {encOut : β ↪ List Bool} {target : α → ℕ}
    (htarget : ComputableInPolyTime target enc encUnary)
    (h : ComputesWithErrorInPowerExpTime f enc encOut (1 / 3) μ p) :
    ∃ (width : α → ℕ) (verify : α × List Bool → β),
      ComputableInPowerExpTime width enc encUnary μ p ∧
      ComputableInPowerExpTime verify (encProd enc encBits) encOut (μ ∘ Prod.fst) p ∧
      ∀ a, (acceptCount (fun x => verify x != f x.1) a (width a) : ℝ) ≤
        ((1 / 3 : ℝ) / 2 ^ target a) * 2 ^ width a := by
  obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, htime, herr⟩ := h
  by_cases hα : Nonempty α
  case neg =>
    refine ⟨ℓ, V, ?_, ?_, fun a => (hα ⟨a⟩).elim⟩
    · exact ComputableInPowerExpTime.of_polyBounded_time (C := 0) (e := 0) hℓ
        (.of_forall_le 0 0 fun a => (hα ⟨a⟩).elim)
    · exact ComputableInPowerExpTime.of_polyBounded_time (C := 0) (e := 0) hV
        (.of_forall_le 0 0 fun x => (hα ⟨x.1⟩).elim)
  obtain ⟨a₀⟩ := hα
  obtain ⟨Tr, Sr, R, E, hr, hR, hbounds⟩ := exists_amplificationBudget htarget hℓ htime
  let rounds := amplificationRounds target
  have htrials := hr.append hr (encOut := encUnary) (g := fun a => 2 * rounds a) fun a => by
    simp only [encUnary_apply, two_mul, List.replicate_add, rounds]
  obtain ⟨d, _, hmul⟩ := ComputableInPolyTime.unary_mul.exists_degree
  have hwidth := hmul.inO.comp (htrials.prod hℓ)
  have hw := ComputableInPowerExpTime.of_polyBounded_time
    (μA := μ) (p := p) (C := C) (e := E) hwidth (by
      obtain ⟨_, hTr, hrounds, hT, hseed, _⟩ :=
        hbounds id (fun a => (enc a).length) (fun _ => le_rfl)
      simp only [id_eq, Function.comp_id] at hTr hrounds hT hseed
      growth_poly)
  have hfst := ComputableInOWithOutput.fst enc encBits
  obtain ⟨hv, herror⟩ := computableInPowerExpTime_amplifySeededPlurality
    (r := rounds) (C := C) (E := E) (μ := μ) (q := p)
    (f a₀) hV (htrials.comp hfst) (hℓ.comp hfst) hR (by
      obtain ⟨hL, hTr, _, hT, _, hrun⟩ := hbounds Prod.fst
        (fun x => (encProd enc encBits x).length) (length_le_encProd_left enc encBits)
      growth_poly)
  exact ⟨_, _, hw, hv, fun a =>
    (herror a (f a) (by norm_num) (by norm_num) (herr a)).trans
      (mul_le_mul_of_nonneg_right (amplificationRate (target a)) (by positivity))⟩

private theorem polyTime_atPower {β : Type} {encOut : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f enc encOut) : ComputableInPowerExpTime f enc encOut μ p := by
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := μ) h
  exact ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩

private theorem powerTime_postcompose {β γ : Type} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : α → β} {g : β → γ}
    (hg : ComputableInPolyTime g encMid encOut)
    (hf : ComputableInPowerExpTime f enc encMid μ p) (hp : 0 ≤ p) :
    ComputableInPowerExpTime (g ∘ f) enc encOut μ p := by
  have hg' : ComputableInPowerExpTime g encMid encOut (fun _ => 0) 0 := polyTime_atPower hg
  simpa only [mul_zero, max_eq_left hp] using
    hg'.comp hf (b := 0) (K := 0) (fun _ => by simp) le_rfl

private theorem computableInPowerExpTime_seedPrefix {β : Type} {encOut : β ↪ List Bool}
    {width : α → ℕ} {V : α × List Bool → β} (hp : 0 ≤ p)
    (hw : ComputableInPowerExpTime width enc encUnary μ p)
    (hV : ComputableInPowerExpTime V (encProd enc encBits) encOut (μ ∘ Prod.fst) p) :
    ComputableInPowerExpTime (fun x => V (x.1, x.2.take (width x.1)))
      (encProd enc encBits) encOut (μ ∘ Prod.fst) p := by
  let encSeeded := encProd enc encBits
  have hwidth : ComputableInPowerExpTime (width ∘ Prod.fst) encSeeded encUnary
      (μ ∘ Prod.fst) p := by
    simpa only [one_mul] using hw.comp_polyTime (by polytime) (b := 1) (K := 0)
      (fun _ => by simp) zero_le_one hp
  have htrim := powerTime_postcompose (g := fun q : List Bool × ℕ => q.1.take q.2) (by polytime)
    ((polyTime_atPower (f := Prod.snd) (by polytime)).prod hwidth) hp
  have hpair := (polyTime_atPower (f := Prod.fst) (by polytime)).prod htrim
  simpa only [one_mul, max_self, Function.comp_def] using
    hV.comp hpair (b := 1) (K := 0) (fun _ => by simp) hp

/-- Two exact-output solvers with error at most one third can be combined by a polynomial-time
function of their answers at the same exponent power and error bound. Amplify each solver to
error at most one sixth and give it a prefix of a common uniform seed. The prefixes may overlap
since the error analysis only needs a union bound. -/
theorem ComputesWithErrorInPowerExpTime.combine_polyTime {β γ : Type}
    [DecidableEq β] [DecidableEq γ] {encB : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f₀ f₁ : α → β} {g : β × β → γ} (hp : 0 ≤ p)
    (h₀ : ComputesWithErrorInPowerExpTime f₀ enc encB (1 / 3) μ p)
    (h₁ : ComputesWithErrorInPowerExpTime f₁ enc encB (1 / 3) μ p)
    (hg : ComputableInPolyTime g (encProd encB encB) encOut) :
    ComputesWithErrorInPowerExpTime (fun a => g (f₀ a, f₁ a)) enc encOut (1 / 3) μ p := by
  obtain ⟨w₀, V₀, hw₀, hV₀, he₀⟩ := h₀.exists_amplifiedVerifier (ComputableInPolyTime.const 1)
  obtain ⟨w₁, V₁, hw₁, hV₁, he₁⟩ := h₁.exists_amplifiedVerifier (ComputableInPolyTime.const 1)
  let ℓ (a : α) := max (w₀ a) (w₁ a)
  let V (x : α × List Bool) := g (V₀ (x.1, x.2.take (w₀ x.1)), V₁ (x.1, x.2.take (w₁ x.1)))
  have hℓ : ComputableInPowerExpTime ℓ enc encUnary μ p :=
    powerTime_postcompose ComputableInPolyTime.unary_max (hw₀.prod hw₁) hp
  have hV : ComputableInPowerExpTime V (encProd enc encBits) encOut (μ ∘ Prod.fst) p :=
    powerTime_postcompose hg ((computableInPowerExpTime_seedPrefix hp hw₀ hV₀).prod
      (computableInPowerExpTime_seedPrefix hp hw₁ hV₁)) hp
  obtain ⟨C, e, c, tℓ, tV, hℓ, hV, htime⟩ := exists_seededClockOfWidth le_rfl hℓ hV
  refine ⟨C, e, ℓ, V, tℓ, tℓ, tV, tV, c, hℓ, hV, htime, fun a => ?_⟩
  let width (i : Bool) := if i then w₁ a else w₀ a
  let bad (i : Bool) (x : α × List Bool) :=
    if i then V₁ x != f₁ x.1 else V₀ x != f₀ x.1
  have hw (i : Bool) : width i ≤ ℓ a := by
    cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hbad (i : Bool) : (acceptCount (bad i) a (width i) : ℝ) ≤ (1 / 6 : ℝ) * 2 ^ width i := by
    have hε : (1 / 3 : ℝ) / 2 ^ (1 : ℕ) = 1 / 6 := by norm_num
    cases i
    · simpa only [bad, width, hε, Bool.false_eq_true, ↓reduceIte] using he₀ a
    · simpa only [bad, width, hε, ↓reduceIte] using he₁ a
  have hcover := acceptCount_le_sum_of_take_cover Finset.univ bad width
    (fun x => V x != g (f₀ x.1, f₁ x.1)) a (ℓ a) (fun i _ => hw i) (by
      intro w _ hne
      by_cases h₀ : V₀ (a, w.take (w₀ a)) = f₀ a
      · exact ⟨true, Finset.mem_univ _, by
          simpa [bad, width, bne_iff_ne] using fun h₁ => by simp [V, h₀, h₁] at hne⟩
      · exact ⟨false, Finset.mem_univ _, by simpa [bad, width] using h₀⟩)
  calc _ ≤ ∑ i : Bool, (2 : ℝ) ^ (ℓ a - width i) * acceptCount (bad i) a (width i) := by
        exact_mod_cast hcover
    _ ≤ ∑ _ : Bool, (1 / 6 : ℝ) * (2 : ℝ) ^ ℓ a := Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hbad i) (by positivity)).trans_eq <| by
          rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (hw i)]
    _ = _ := by rw [Fintype.sum_bool]; ring

/-- Zero-error seeded solvers of a language and deterministic deciders have the same power
bound. The polynomial factor can absorb the cost of reading the encoded input. -/
theorem solvesWithErrorInPowerExpTime_deterministic_iff {A : Set α} :
    SolvesWithErrorInPowerExpTime (ofSet A) enc ErrorModel.deterministic μ p ↔
      DecidableInPowerExpTime A enc μ p := by
  let time (C e : ℕ) (a : α) :=
    (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e
  have hlen (C e : ℕ) (a : α) : ((enc a).length : ℝ) ≤ time C (max e 1) a := by
    have h := pow_le_two_rpow_mul_pow (L := (enc a).length) (d := 1)
      (x := C * (μ a + 1 : ℝ) ^ p) (by positivity) (le_max_right e 1)
    rw [pow_one] at h
    exact (le_add_of_nonneg_right zero_le_one).trans h
  have hpad (C e : ℕ) (a : α) :
      time C e a ≤ (↑(1 : ℕ) : ℝ) * time C (max e 1) a + ↑(1 : ℕ) := by
    rw [Nat.cast_one, one_mul]
    exact (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl (le_max_left e 1) :
      time C e a ≤ time C (max e 1) a).trans (le_add_of_nonneg_right zero_le_one)
  have hnonneg (C e : ℕ) (a : α) : 0 ≤ time C (max e 1) a := by
    dsimp only [time]
    positivity
  have hbridge (C e : ℕ) :
      SolvesWithErrorInTimeO (ofSet A) enc ErrorModel.deterministic (time C (max e 1)) ↔
        DecidableInTimeO A enc (time C (max e 1)) :=
    (solvesWithErrorInTimeO_deterministic_iff (hlen C e)).trans solvesPromiseInTimeO_ofSet_iff
  constructor
  · rintro ⟨C, e, h⟩
    exact ⟨C, max e 1, (hbridge C e).mp (h.mono 1 (hpad C e) (hnonneg C e))⟩
  · rintro ⟨C, e, h⟩
    exact ⟨C, max e 1, (hbridge C e).mpr (h.mono 1 (hpad C e) (hnonneg C e))⟩

private theorem exists_powerReductionEnvelope {β : Type} {encB : β ↪ List Bool}
    {μB : β → ℕ} {r : α → β} {q b : ℝ} (hr : ComputableInPowerExpTime r enc encB μ q)
    {K D e : ℕ} (hsize : ∀ a, (μB (r a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p) :
    ∃ (P X : α → ℝ) (C' e' : ℕ),
      ComputableInTimeO r enc encB P ∧ (∀ a, ((enc a).length : ℝ) + 1 ≤ P a) ∧
      (∀ a, 1 ≤ X a) ∧ (∀ a, (2 : ℝ) ^ (D * (μB (r a) + 1 : ℝ) ^ p) ≤ 1 * X a) ∧
      ∀ a, X a * (P a) ^ (e + 1) ≤
        (2 : ℝ) ^ (C' * (μ a + 1 : ℝ) ^ max q (b * p)) * ((enc a).length + 1) ^ e' := by
  obtain ⟨C, d, hr⟩ := hr
  let d' := max d 1
  let P (a : α) : ℝ := (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ q) * ((enc a).length + 1) ^ d'
  let R : ℝ := D * (K + 1 : ℝ) ^ p
  let X (a : α) : ℝ := (2 : ℝ) ^ (R * (μ a + 1 : ℝ) ^ (b * p))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hP (a : α) : ((enc a).length + 1 : ℝ) ≤ P a := by
    have h := pow_le_two_rpow_mul_pow (L := (enc a).length) (d := 1)
      (x := C * (μ a + 1 : ℝ) ^ q) (by positivity) (le_max_right d 1)
    simpa only [pow_one] using h
  have hP0 (a : α) : 0 ≤ P a := by dsimp only [P]; positivity
  have hr' : ComputableInTimeO r enc encB P :=
    hr.mono 1 (fun a =>
      (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl (le_max_left d 1) :
        (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ q) * ((enc a).length + 1) ^ d ≤ P a).trans
        (by rw [Nat.cast_one, one_mul]; exact le_add_of_nonneg_right zero_le_one)) hP0
  have hX (a : α) : 1 ≤ X a := by
    dsimp only [X]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hY (a : α) : (2 : ℝ) ^ (D * (μB (r a) + 1 : ℝ) ^ p) ≤ 1 * X a := by
    rw [one_mul]
    exact two_rpow_mul_rpow_le_of_le_mul_rpow (by positivity) (by positivity)
      (by positivity) (hsize a) hp
  refine ⟨P, X, ⌈R⌉₊ + C * (e + 1), d' * (e + 1), hr', hP, hX, hY, ?_⟩
  intro a
  exact power_reduction_envelope_le (C := C) (d := d') (e := e)
    (x := (μ a + 1 : ℝ)) (y := ((enc a).length + 1 : ℝ)) (q := q) (r := b * p)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity) hR

/-- A deterministic promise reduction of power `q` with parameter blowup
`O((μA + 1) ^ b)` transports a target solver of power `p ≥ 0` to power `max q (b * p)`,
preserving its error profile. The reduction's time also bounds the length it writes. -/
theorem SolvesWithErrorInPowerExpTime.of_promiseReduction {β : Type} {encB : β ↪ List Bool}
    {A : PromiseProblem α} {B : PromiseProblem β} {E : ErrorModel} {μB : β → ℕ} {r : α → β}
    {q b : ℝ} (hr : ComputableInPowerExpTime r enc encB μ q)
    (hyes : ∀ a ∈ A.yes, r a ∈ B.yes) (hno : ∀ a ∈ A.no, r a ∈ B.no)
    {K : ℕ} (hsize : ∀ a, (μB (r a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p) (hB : SolvesWithErrorInPowerExpTime B encB E μB p) :
    SolvesWithErrorInPowerExpTime A enc E μ (max q (b * p)) := by
  obtain ⟨D, e, hB⟩ := hB
  obtain ⟨P, X, C', e', hr', hP, hX, hY, hbound⟩ :=
    exists_powerReductionEnvelope (D := D) (e := e) hr hsize hp
  have h := hB.of_promiseReduction hr' hyes hno hP hX zero_le_one hY
  refine ⟨C', e', h.mono 1 (fun a => ?_) (fun _ => by positivity)⟩
  rw [Nat.cast_one, one_mul]
  exact (hbound a).trans (le_add_of_nonneg_right zero_le_one)

/-- Deterministic input reduction with power `q` and parameter blowup `O((μ + 1) ^ b)`
preserves the exact-output error and gives power `max q (b * p)`. -/
theorem ComputesWithErrorInPowerExpTime.of_reduction {β γ : Type} [DecidableEq γ]
    {encB : β ↪ List Bool} {encOut : γ ↪ List Bool} {f : β → γ} {r : α → β}
    {μB : β → ℕ} {q b ε : ℝ} (hr : ComputableInPowerExpTime r enc encB μ q)
    {K : ℕ} (hsize : ∀ a, (μB (r a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p) (hB : ComputesWithErrorInPowerExpTime f encB encOut ε μB p) :
    ComputesWithErrorInPowerExpTime (f ∘ r) enc encOut ε μ (max q (b * p)) := by
  obtain ⟨D, e, hB⟩ := hB
  obtain ⟨P, X, C', e', hr', hP, hX, hY, hbound⟩ :=
    exists_powerReductionEnvelope (D := D) (e := e) hr hsize hp
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, k, hℓ, hV, ht, herr⟩ :=
    hB.of_reduction hr' hP hX zero_le_one hY
  refine ⟨C', e', ℓ, V, Tℓ, Sℓ, Tv, Sv, k, hℓ, hV, ?_, herr⟩
  intro a w hw
  exact (ht a w hw).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hbound a) (Nat.cast_nonneg k)) _)

/-- Polynomial-time deterministic preprocessing with parameter blowup `O((μ + 1) ^ b)`
preserves the exact-output error and multiplies the exponent power by `b`. -/
theorem ComputesWithErrorInPowerExpTime.of_polyTime_reduction {β γ : Type} [DecidableEq γ]
    {encB : β ↪ List Bool} {encOut : γ ↪ List Bool} {f : β → γ} {r : α → β}
    {μB : β → ℕ} {b ε : ℝ} (hr : ComputableInPolyTime r enc encB)
    {K : ℕ} (hsize : ∀ a, (μB (r a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ a + 1 : ℝ) ^ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hB : ComputesWithErrorInPowerExpTime f encB encOut ε μB p) :
    ComputesWithErrorInPowerExpTime (f ∘ r) enc encOut ε μ (b * p) := by
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hr
  rw [← max_eq_right (mul_nonneg hb hp)]
  exact hB.of_reduction ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩ hsize hp

/-- A polynomial-time promise reduction with parameter blowup `O((μA + 1) ^ b)` transports
power `p` to `b * p` with the same error profile. -/
theorem SolvesWithErrorInPowerExpTime.of_polyTime_promiseReduction
    {β : Type} {encB : β ↪ List Bool} {A : PromiseProblem α} {B : PromiseProblem β} {E : ErrorModel}
    {μB : β → ℕ} {r : α → β} {b : ℝ} (hr : ComputableInPolyTime r enc encB)
    (hyes : ∀ a ∈ A.yes, r a ∈ B.yes) (hno : ∀ a ∈ A.no, r a ∈ B.no)
    {K : ℕ} (hsize : ∀ a, (μB (r a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ a + 1 : ℝ) ^ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hB : SolvesWithErrorInPowerExpTime B encB E μB p) :
    SolvesWithErrorInPowerExpTime A enc E μ (b * p) := by
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hr
  rw [← max_eq_right (mul_nonneg hb hp)]
  exact hB.of_promiseReduction ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩
    hyes hno hsize hp

/-- Along a polynomial-time many-one reduction with linear parameter bound
`μB (r a) ≤ K * μ a + K`, a target solver at power `p ≥ 0` gives a source solver at the same
power `p` and error profile `E`. -/
theorem SolvesWithErrorInPowerExpTime.of_polyTime_linear_reduction
    {β : Type} {encB : β ↪ List Bool} {A : Set α} {B : Set β} {E : ErrorModel}
    {μB : β → ℕ} {r : α → β} (hr : ComputableInPolyTime r enc encB)
    (hmem : ∀ a, a ∈ A ↔ r a ∈ B) {K : ℕ}
    (hsize : ∀ a, μB (r a) ≤ K * μ a + K) (hp : 0 ≤ p)
    (hB : SolvesWithErrorInPowerExpTime (ofSet B) encB E μB p) :
    SolvesWithErrorInPowerExpTime (ofSet A) enc E μ p := by
  simpa only [one_mul] using hB.of_polyTime_promiseReduction (A := ofSet A) hr
    (fun a ha => (hmem a).mp ha) (fun a ha => mt (hmem a).mpr ha) (K := K) (b := 1) (fun a => by
      rw [Real.rpow_one]
      exact_mod_cast (show μB (r a) + 1 ≤ (K + 1) * (μ a + 1) by nlinarith [hsize a]))
    zero_le_one hp

end Cslib.Complexity
