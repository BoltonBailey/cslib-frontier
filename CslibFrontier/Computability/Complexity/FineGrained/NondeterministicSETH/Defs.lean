/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized nondeterministic time classes and `NETH` / `NSETH`

Internal foundation module for
`CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH`. Defines parameterized
nondeterministic and co-nondeterministic time classes on native `MultiTapeTM` verifiers, bridges
them to `Cslib.Complexity.NTIME`, `DecidableInTimeO`, and `SolvesWithErrorInTimeO`, and defines
the hypotheses `NETH` and `NSETH` together with `ETH_of_NETH` and `SETH_of_NSETH`.

## Main definitions

* `Cslib.Complexity.NondetDecidableInTimeO`, `Cslib.Complexity.CoNondetDecidableInTimeO`,
  `Cslib.Complexity.NondetDecidableInExpTime`, `Cslib.Complexity.CoNondetDecidableInExpTime`,
  `Cslib.Complexity.CoNondetDecidableInSubexpTime`: native verifier-based parameterized
  nondeterministic and co-nondeterministic time.
* `Cslib.Complexity.NETH`, `Cslib.Complexity.NSETH`: nondeterministic exponential time hypotheses.

## Main results

* `Cslib.Complexity.NondetDecidableInTimeO.mem_NTIME`,
  `Cslib.Complexity.DecidableInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.DecidableInExpTime.nondetDecidableInExpTime`,
  `Cslib.Complexity.DecidableInExpTime.coNondetDecidableInExpTime`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.coNondetDecidableInTimeO`: class bridges.
* `Cslib.Complexity.ETH_of_NETH`, `Cslib.Complexity.SETH_of_NSETH`: hypothesis implications.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM PromiseProblem

section ParameterizedClasses

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {T T' : α → ℝ}

/-- `A` is nondeterministically decidable within time `O(T a)` on native `MultiTapeTM` verifiers:
a unary witness-length map `ℓ` and a deterministic verifier `V` run jointly within `O(T a)` on
witnesses of length `ℓ a`, and `a ∈ A` iff some length-`ℓ a` witness is accepted. -/
@[expose] def NondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  ∃ (ℓ : α → ℕ) (V : α × List Bool → Bool) (Tℓ Sℓ : α → ℕ) (Tv Sv : α × List Bool → ℕ) (c : ℕ),
    ComputableInOWithOutput ℓ enc encUnary Tℓ Sℓ ∧
    ComputableInOWithOutput V (encProd enc encBits) encBool Tv Sv ∧
    (∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤ c * T a + c) ∧
    (∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true)

/-- Co-nondeterministic parameterized time `coNTIME(O(T a))`: `Aᶜ` is nondeterministically
decidable in time `O(T a)`. -/
@[expose] def CoNondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  NondetDecidableInTimeO Aᶜ enc T

/-- Nondeterministic exponential time `NTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def NondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  ∃ e : ℕ, NondetDecidableInTimeO A enc fun a => 2 ^ (δ * μ a) * ((enc a).length + 1) ^ e

/-- Co-nondeterministic exponential time `coNTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def CoNondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  NondetDecidableInExpTime Aᶜ enc μ δ

/-- Co-nondeterministic subexponential time in `μ`. -/
@[expose] def CoNondetDecidableInSubexpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → CoNondetDecidableInExpTime A enc μ δ

/-- Weakening the time bound in `NondetDecidableInTimeO` up to constants. -/
theorem NondetDecidableInTimeO.mono (h : NondetDecidableInTimeO A enc T) (c : ℕ)
    (hT : ∀ a, T a ≤ c * T' a + c) (hT' : ∀ a, 0 ≤ T' a) :
    NondetDecidableInTimeO A enc T' := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀, hℓ, hV, ht, hA⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀ * c + c₀, hℓ, hV, fun a w hw => (ht a w hw).trans ?_, hA⟩
  have h1 := mul_le_mul_of_nonneg_left (hT a) (Nat.cast_nonneg c₀)
  have h2 := mul_nonneg (Nat.cast_nonneg c₀) (hT' a)
  cast_nlinarith

/-- Larger exponential rates allow more nondeterministically decidable problems. -/
theorem NondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : NondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    NondetDecidableInExpTime A enc μ δ' := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, h.mono 1 (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) le_rfl).trans (by simp))
    fun _ => by positivity⟩

/-- Rescaling the parameter linearly rescales the nondeterministic exponential rate. -/
theorem NondetDecidableInExpTime.mono_measure {μ μ' : α → ℕ} {c : ℕ}
    (hμ : ∀ a, μ a ≤ c * μ' a + c) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : NondetDecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ' (c * δ) :=
  let ⟨e, h⟩ := h
  ⟨e, h.mono _ (fun a => two_rpow_mul_pow_le_natCeil_mul_add hδ (hμ a)) fun _ => by positivity⟩

/-- Larger exponential rates allow more co-nondeterministically decidable problems. -/
theorem CoNondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : CoNondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    CoNondetDecidableInExpTime A enc μ δ' :=
  NondetDecidableInExpTime.mono h hδ

/-- **Bridge to canonical `NTIME`**: a length-based `NondetDecidableInTimeO` verifier yields
membership in `Cslib.Complexity.NTIME enc t` via `setOf_exists_mem_NTIME`. -/
theorem NondetDecidableInTimeO.mem_NTIME {t : ℕ → ℕ}
    (h : NondetDecidableInTimeO A enc fun a => (t (enc a).length : ℝ)) :
    A ∈ NTIME enc t := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hA⟩ := h
  have heq : A = {a | ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true} := Set.ext hA
  rw [heq]
  exact setOf_exists_mem_NTIME hℓ hV (C := c) fun a w hw => by
    have h1 := ht a w hw
    dsimp only at h1
    exact_mod_cast h1

/-- Every one-sided `RP`-error solver (`noErr = 0`, `yesErr < 1`) yields a nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.nondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedRP ε h0 h1) T) :
    NondetDecidableInTimeO A enc T := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hyes, hno⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, fun a => ⟨fun ha => ?_, fun ⟨w, hw, hVw⟩ => ?_⟩⟩
  · have hy := hyes a ha
    have hsum : (acceptCount V a (ℓ a) : ℝ) + acceptCount (fun p => !V p) a (ℓ a) =
        (2 : ℝ) ^ ℓ a := by exact_mod_cast acceptCount_add_acceptCount_not V a (ℓ a)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ℓ a := by positivity
    dsimp only [ErrorModel.oneSidedRP] at hy
    have hpos : (0 : ℝ) < acceptCount V a (ℓ a) := by nlinarith
    exact acceptCount_pos_iff.mp (by exact_mod_cast hpos)
  · by_contra hna
    have hn := hno a hna
    dsimp only [ErrorModel.oneSidedRP] at hn
    rw [zero_mul] at hn
    have hzero : acceptCount V a (ℓ a) = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    exact (Nat.ne_of_gt (acceptCount_pos_iff.mpr ⟨w, hw, hVw⟩)) hzero

/-- Every one-sided `coRP`-error solver (`yesErr = 0`, `noErr < 1`) yields a co-nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.coNondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedCoRP ε h0 h1) T) :
    CoNondetDecidableInTimeO A enc T := by
  have hc := h.compl
  rw [ErrorModel.symm_oneSidedCoRP,
    show (ofSet A)ᶜ = ofSet Aᶜ from by ext a <;> simp [PromiseProblem.ofSet]] at hc
  exact hc.nondetDecidableInTimeO

/-- Every deterministic decider within `O(T a)` (when `|enc a| ≤ T a`) is nondeterministic with
an empty witness `ℓ _ = 0`. -/
theorem DecidableInTimeO.nondetDecidableInTimeO (h : DecidableInTimeO A enc T)
    (hL : ∀ a, ((enc a).length : ℝ) ≤ T a) :
    NondetDecidableInTimeO A enc T :=
  (((solvesWithErrorInTimeO_deterministic_iff hL).mpr
    (solvesPromiseInTimeO_ofSet_iff.mpr h)).mono_error
      (ErrorModel.deterministic_le
        (ErrorModel.oneSidedRP 0 le_rfl (by norm_num)))).nondetDecidableInTimeO

/-- Deterministic exponential time implies nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.nondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ δ :=
  let ⟨e, he⟩ := (solvesPromiseInExpTime_ofSet_iff.mpr h).solvesWithErrorInExpTime hδ
    (ErrorModel.oneSidedRP 0 le_rfl (by norm_num))
  ⟨e, he.nondetDecidableInTimeO⟩

/-- Deterministic exponential time implies co-nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.coNondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    CoNondetDecidableInExpTime A enc μ δ :=
  let ⟨e, he⟩ := (solvesPromiseInExpTime_ofSet_iff.mpr h).solvesWithErrorInExpTime hδ
    (ErrorModel.oneSidedCoRP 0 le_rfl (by norm_num))
  ⟨e, he.coNondetDecidableInTimeO⟩

end ParameterizedClasses

/-- **Nondeterministic Exponential Time Hypothesis (`NETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Section 1; Theorem 1 context):
for some `δ > 0`, `3`-SAT cannot be refuted in nondeterministic time `2 ^ (δ * n) * poly(L)`.

In the source, `¬NETH` is stated on RAMs as `∀ ε > 0, 3-taut ∈ NTIME[2^(εn)]` for `3`-DNF
tautologies (`3`-taut, dual to `3`-SAT); here `NETH` is formulated equivalently as
`CoNondetDecidableInExpTime` on `ThreeSAT` with native `MultiTapeTM` verifiers and polynomial
input-length overhead `poly(L)`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_ETH` via
`Cslib.Complexity.ETH_of_NETH`. -/
@[expose] def NETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬CoNondetDecidableInExpTime ThreeSAT encCNF CNF.numVars δ

/-- **Nondeterministic Strong Exponential Time Hypothesis (`NSETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Section 1): for every `ε > 0`,
some width `k` has `k`-SAT outside `coNTIME(2 ^ ((1 - ε) * n) * poly(L))`.

In the source, `NSETH` is stated on RAMs as `∀ ε > 0, ∃ k, k-taut ∉ NTIME[2^(n(1-ε))]` for `k`-DNF
tautologies (`k`-taut, the complement of `k`-SAT); here it is formulated equivalently via
`CoNondetDecidableInExpTime` on `KSAT k` with native `MultiTapeTM` verifiers and polynomial
input-length overhead `poly(L)`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_SETH` via
`Cslib.Complexity.SETH_of_NSETH`. -/
@[expose] def NSETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ¬CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)

/-- `NETH` is the negation of co-nondeterministic subexponential-time `3`-SAT. -/
theorem NETH_iff_not_coNondetDecidableInSubexpTime :
    NETH ↔ ¬CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  simp only [NETH, CoNondetDecidableInSubexpTime, not_forall, exists_prop]

/-- **`NETH → ETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem ETH_of_NETH (h : NETH) : ETH := by
  obtain ⟨δ, hδ, hnot⟩ := h
  intro hsub
  exact hnot ((hsub δ hδ).coNondetDecidableInExpTime hδ.le)

/-- **`NSETH → SETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem SETH_of_NSETH (h : NSETH) : SETH := by
  intro ε hε
  by_cases h1 : ε ≤ 1
  · obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun hdec => hk (hdec.coNondetDecidableInExpTime (by linarith))⟩
  · obtain ⟨k, hk⟩ := h (1 / 2) (by norm_num)
    exact ⟨k, fun hdec => hk ((hdec.mono (by linarith)).coNondetDecidableInExpTime (by norm_num))⟩

namespace NondeterministicSETH

/-- Rational dyadic sandwich between any real rates `δ < δ'` (`0 ≤ δ'`): there exist integers
`pRat, qRat` with `0 < qRat` such that `2 ^ (δ * n) ≤ 2 ^ (pRat * n / qRat + 1) ≤ 2 * 2 ^ (δ' * n)`
for all `n : ℕ`. -/
private theorem exists_rat_exp_approx {δ δ' : ℝ} (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ') :
    ∃ pRat qRat : ℕ, 0 < qRat ∧
      (∀ n : ℕ, (2 : ℝ) ^ (δ * n) ≤ (2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ∧
      (∀ n : ℕ, ((2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ≤ 2 * (2 : ℝ) ^ (δ' * n)) := by
  by_cases hδ0 : δ ≤ 0
  · refine ⟨0, 1, Nat.one_pos, fun n => ?_, fun n => ?_⟩
    · rw [← Real.rpow_natCast]
      have := mul_nonpos_of_nonpos_of_nonneg hδ0 (Nat.cast_nonneg n)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith)
    · simpa using le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2)
        (Real.one_le_rpow (by norm_num) (mul_nonneg hδ'_nn (Nat.cast_nonneg n)))
  · push Not at hδ0
    let qRat : ℕ := ⌈2 / (δ' - δ)⌉₊ + 1
    let pRat : ℕ := ⌈δ * qRat⌉₊
    have hq_pos : 0 < qRat := Nat.succ_pos _
    have hqR : (0 : ℝ) < qRat := by exact_mod_cast hq_pos
    have hp_ge : δ * qRat ≤ pRat := Nat.le_ceil _
    have hq_ge : 2 / (δ' - δ) < qRat := (Nat.le_ceil _).trans_lt (by
      exact_mod_cast Nat.lt_succ_self ⌈2 / (δ' - δ)⌉₊)
    have hp_lt : (pRat : ℝ) < δ * qRat + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpq_mul : (pRat : ℝ) ≤ δ' * qRat := by
      have := (div_lt_iff₀ (sub_pos.mpr hδ_lt)).mp hq_ge
      linarith
    refine ⟨pRat, qRat, hq_pos, fun n => ?_, fun n => ?_⟩
    · rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := Nat.lt_div_mul_add hq_pos (a := pRat * n)
      have := mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg n)
      cast_nlinarith
    · rw [pow_succ, mul_comm _ (2 : ℝ), ← Real.rpow_natCast]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        (by norm_num)
      have := Nat.div_mul_le_self (pRat * n) qRat
      have := mul_le_mul_of_nonneg_right hpq_mul (Nat.cast_nonneg n)
      cast_nlinarith

/-- Construct a unary-computable power-of-two witness length `ℓ a = 2 ^ expFull a` dominating
`C_tr * 2 ^ (δ * μA a) * (|encA a| + 1) ^ e` while keeping the total length-computation plus
linear verification cost within `O(2 ^ (δ' * μA a) * poly(|encA a|))` for `δ < δ'` (`0 ≤ δ'`). -/
theorem exists_exp_witness_len {α : Type} {encA : α ↪ List Bool} {μA : α → ℕ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (C_tr e : ℕ) :
    ∃ (E_tot K_tot : ℕ) (ℓ Tℓ Sℓ expFn : α → ℕ),
      ComputableInOWithOutput ℓ encA encUnary Tℓ Sℓ ∧
      (∀ a, (2 : ℝ) ^ (δ * μA a) ≤ (2 : ℝ) ^ expFn a) ∧
      (∀ a, C_tr * 2 ^ expFn a * ((encA a).length + 1) ^ e ≤ ℓ a) ∧
      (∀ a, ((encA a).length : ℝ) + Tℓ a + ((2 * (encA a).length + 1 + ℓ a : ℕ) : ℝ) ≤
        K_tot * (2 ^ (δ' * μA a) * ((encA a).length + 1) ^ E_tot) + K_tot) := by
  obtain ⟨pRat, qRat, _, hexp_ge, hexp_le⟩ := exists_rat_exp_approx hδ_lt hδ'_nn
  let expFn : α → ℕ := fun a => pRat * μA a / qRat + 1
  let expFull : α → ℕ := fun a => expFn a + e * Nat.size ((encA a).length + 1) + Nat.size C_tr
  let ℓ : α → ℕ := fun a => 2 ^ expFull a
  have hExpFull_pt : ComputableInPolyTime expFull encA encUnary := by
    have hdiv : ComputableInPolyTime (fun a => pRat * μA a / qRat) encA encUnary :=
      (ComputableInPolyTime.unary_div_const qRat).comp (by polytime)
    have hsz : ComputableInPolyTime (fun a => Nat.size ((encA a).length + 1)) encA encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    polytime [expFull, expFn]
  obtain ⟨Texp, Sexp, hTexp_poly, _, hExpFullO⟩ := hExpFull_pt.exists_computableInO
  obtain ⟨Cexp, dexp, hTexp_le⟩ := hTexp_poly.exists_le
  obtain ⟨cExpLen, dExpLen, hExpLen_le⟩ := hExpFull_pt.polyBounded_length.exists_le
  let M_ℓ := 2 * (2 * C_tr + 1) * 3 ^ e
  let E_tot := max dexp (dExpLen + e) + 1
  let K_tot := Cexp + (2 * cExpLen + 3) * M_ℓ + 8
  have hℓ_eq (a : α) :
      ℓ a = 2 ^ expFn a * 2 ^ (e * Nat.size ((encA a).length + 1)) * 2 ^ Nat.size C_tr := by
    simp [ℓ, expFull, pow_add]
  refine ⟨E_tot, K_tot, ℓ, _, _, expFn, ComputableInOWithOutput.unary_two_pow.comp hExpFullO,
    fun a => hexp_ge (μA a), fun a => ?_, fun a => ?_⟩
  · rw [hℓ_eq, mul_comm C_tr, mul_assoc, mul_comm C_tr, mul_assoc]
    have hL : ((encA a).length + 1) ^ e ≤ 2 ^ (e * Nat.size ((encA a).length + 1)) := by
      rw [mul_comm e, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hL (Nat.lt_size_self C_tr).le)
  · have hL : 2 ^ (e * Nat.size ((encA a).length + 1)) ≤ 3 ^ e * ((encA a).length + 1) ^ e := by
      rw [mul_comm e, pow_mul, ← mul_pow]
      have := Nat.two_pow_size_le ((encA a).length + 1)
      exact Nat.pow_le_pow_left (by omega) _
    have hnat : ℓ a ≤ ((2 * C_tr + 1) * 3 ^ e) * (2 ^ expFn a * ((encA a).length + 1) ^ e) :=
      (hℓ_eq a ▸ Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (Nat.two_pow_size_le C_tr)).trans_eq
        (by ring)
    have hℓR : (ℓ a : ℝ) ≤ (M_ℓ : ℝ) * (2 ^ (δ' * μA a) * ((encA a).length + 1) ^ e) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp_le (μA a))
        (by positivity : (0 : ℝ) ≤ (((encA a).length : ℝ) + 1) ^ e))
        (Nat.cast_nonneg ((2 * C_tr + 1) * 3 ^ e))
      dsimp only [M_ℓ]
      cast_linarith
    have hx : 0 ≤ δ' * μA a := mul_nonneg hδ'_nn (Nat.cast_nonneg _)
    set Z : ℝ := 2 ^ (δ' * μA a) * ((encA a).length + 1) ^ E_tot
    have hTexp_a := hTexp_le a
    have hZ_dexp : ((encA a).length + 1 : ℝ) ^ dexp ≤ Z :=
      pow_le_two_rpow_mul_pow (L := (encA a).length) hx (e := E_tot) (by omega)
    have hlen_Z : ((encA a).length : ℝ) + 1 ≤ Z := by
      simpa using pow_le_two_rpow_mul_pow (L := (encA a).length) hx (d := 1) (e := E_tot) (by omega)
    have hExpLen_a : expFull a ≤ cExpLen * ((encA a).length + 1) ^ dExpLen := by
      simpa only [encUnary_apply, List.length_replicate] using hExpLen_le a
    have hmul_Z : ((expFull a : ℝ) + 1) * (ℓ a : ℝ) ≤ ((cExpLen : ℝ) + 1) * M_ℓ * Z := by
      have hd1 : (1 : ℝ) ≤ ((encA a).length + 1 : ℝ) ^ dExpLen := one_le_pow₀ (by cast_linarith)
      refine ((mul_le_mul (by cast_linarith : (expFull a : ℝ) + 1 ≤
          ((cExpLen : ℝ) + 1) * ((encA a).length + 1) ^ dExpLen) hℓR (Nat.cast_nonneg _)
          (by positivity)).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_left (two_rpow_mul_pow_le_two_rpow_mul_pow (e := E_tot) le_rfl
          ((le_max_right _ _).trans (Nat.le_succ _))) (by positivity))
      rw [pow_add]
      ring
    dsimp only [K_tot, ℓ] at hmul_Z ⊢
    cast_nlinarith [(by positivity : (0 : ℝ) ≤ (expFull a : ℝ) * (2 ^ expFull a : ℝ)),
      mul_le_mul_of_nonneg_left hZ_dexp (Nat.cast_nonneg Cexp)]

end NondeterministicSETH

end Cslib.Complexity
