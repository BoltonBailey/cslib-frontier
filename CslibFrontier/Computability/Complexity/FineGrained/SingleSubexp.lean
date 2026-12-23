/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingExponents
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Analysis.SublinearEnvelope
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Single-machine subexponential time (`2 ^ o(μ)`) versus machine families (`∀ δ > 0, ∃ M`)

Fine-grained complexity distinguishes two formulations of subexponential runtime in a parameter
`μ : α → ℕ` [ImpagliazzoPaturi2001; ImpagliazzoPaturiZane2001]:

1. **Family subexponential time** (`Cslib.Complexity.DecidableInSubexpTime`,
   `Cslib.Complexity.ComputableInSubexpTime`): for every `δ > 0` there exist a machine `M_δ` and
   polynomial degree `e_δ` solving the problem within time `O(2 ^ (δ * μ a) * (L + 1) ^ e_δ)`.
   For instance, fixed-threshold sparsification [ImpagliazzoPaturiZane2001] chooses its branching
   fan-out threshold from the target accuracy `ε > 0`, producing a family indexed by `δ`.
2. **Single-machine subexponential time** (`Cslib.Complexity.DecidableInSingleSubexpTime`,
   `Cslib.Complexity.ComputableInSingleSubexpTime`): a *single* machine and fixed polynomial degree
   `e` solve the problem within time `O(2 ^ s (μ a) * (L + 1) ^ e)` for a nonnegative scale
   `s =o[atTop] id`.

This module formalizes single-machine subexponential decision and function computation and proves
their exact relationship to the family notions:

* **Quantifier-order characterization**
  (`decidableInSingleSubexpTime_iff_exists_machine`,
  `computableInSingleSubexpTime_iff_exists_machine`): single-machine `2 ^ o(μ)` time holds if and
  only if a single machine and polynomial degree `e` achieve the `2 ^ (δ * μ a) * (L + 1) ^ e`
  bound for every `δ > 0` (with only the leading constant `c` depending on `δ`).
* **Hierarchy** (`DecidableInSingleSubexpTime.decidableInSubexpTime`,
  `ComputableInSingleSubexpTime.computableInSubexpTime`): single-machine subexponential time
  implies family subexponential time, hence `ETH → SingleETH` and `SharpETH → SingleSharpETH`.
* **Monotone envelope and transfers** (`Cslib.exists_monotone_isLittleO_ge`,
  `DecidableInSingleSubexpTime.of_reduction`, `ComputableInSingleSubexpTime.of_reduction`):
  replacing `s` by its running maximum `(Finset.range (n + 1)).sup' _ s` preserves `s =o[atTop] id`
  while making `s` monotone, so single-machine subexponential time transfers unconditionally along
  linear-parameter polynomial-time and parsimonious reductions.
* **Effective-uniformity converse** (`PrecisionInput`,
  `DecidableInSingleSubexpTime.of_uniformFamily`, `ComputableInSingleSubexpTime.of_uniformFamily`):
  an effectively uniform rate family solving `(m, a)` at rate `1 / (m + 1)` with arbitrary
  per-precision overhead `g m` yields a single machine running in time `2 ^ o(μ a) · poly(L)` via
  a polynomial-time unary schedule `sched` tending to `∞` with `μ a` whose scheduled overhead
  `g (sched a)` stays `2 ^ o(μ a) · poly(L)`.

## Main definitions

* `Cslib.Complexity.DecidableInSingleSubexpTime`,
  `Cslib.Complexity.ComputableInSingleSubexpTime`: single-machine `2 ^ o(μ) · poly(L)` time.
* `Cslib.Complexity.PrecisionInput`, `Cslib.Complexity.PrecisionInput.encoding`: unary-precision
  input pairs for uniform rate families.
* `Cslib.Complexity.SingleETH`, `Cslib.Complexity.SingleSharpETH`: single-machine `ETH` and `#ETH`.

## Main results

* `Cslib.Complexity.decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime`: decision
  as single-machine computation of a Boolean indicator. The `Decidable…` transfers are derived from
  their `Computable…` counterparts through it.
* `Cslib.Complexity.decidableInSingleSubexpTime_iff_exists_machine`,
  `Cslib.Complexity.computableInSingleSubexpTime_iff_exists_machine`: equivalence with exchanging
  `∃ (M, e)` and `∀ δ > 0`.
* `Cslib.Complexity.DecidableInSingleSubexpTime.of_uniformFamily`,
  `Cslib.Complexity.ComputableInSingleSubexpTime.of_uniformFamily`: conversion from effectively
  uniform rate families with arbitrary per-precision overhead `g` and a compatible polynomial-time
  schedule back to a single `2 ^ o(μ)` machine.
* `Cslib.Complexity.DecidableInSingleSubexpTime.of_reduction`,
  `Cslib.Complexity.ComputableInSingleSubexpTime.of_reduction`,
  `Cslib.Complexity.DecidableInSingleSubexpTime.of_computableInSingleSubexpTime_polyBounded`:
  unconditional single-machine reduction and decision-from-counting transfers.

## References

* [R. Impagliazzo, R. Paturi, *On the complexity of k-SAT*][ImpagliazzoPaturi2001]
* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing Turing.MultiTapeTM Filter Asymptotics Cslib.ForMathlib.Asymptotics
  Topology

/-! ### Single-machine subexponential decision and function computation -/

section SingleBounds

variable {α β γ : Type*}

/-- `A` is decidable in *single-machine* subexponential time in `μ`: a single machine and fixed
polynomial degree `e` decide `A` within time `O(2 ^ s (μ a) * (L + 1) ^ e)` for a nonnegative
scale `s =o[atTop] id`. -/
@[expose] def DecidableInSingleSubexpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) : Prop :=
  ∃ (s : ℕ → ℝ) (e : ℕ), (∀ n, 0 ≤ s n) ∧ (s =o[atTop] fun n : ℕ => (n : ℝ)) ∧
    DecidableInTimeO A enc fun a => 2 ^ s (μ a) * ((enc a).length + 1) ^ e

/-- `f` is computable in *single-machine* subexponential time in `μ`: a single machine and fixed
polynomial degree `e` compute `f` within time `O(2 ^ s (μ a) * (L + 1) ^ e)` for a nonnegative
scale `s =o[atTop] id`. -/
@[expose] def ComputableInSingleSubexpTime (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (μ : α → ℕ) : Prop :=
  ∃ (s : ℕ → ℝ) (e : ℕ), (∀ n, 0 ≤ s n) ∧ (s =o[atTop] fun n : ℕ => (n : ℝ)) ∧
    ComputableInTimeO f encIn encOut fun a => 2 ^ s (μ a) * ((encIn a).length + 1) ^ e

/-- `DecidableInSingleSubexpTime` is `ComputableInSingleSubexpTime` of a Boolean indicator
function. -/
theorem decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime {A : Set α}
    {enc : α ↪ List Bool} {μ : α → ℕ} :
    DecidableInSingleSubexpTime A enc μ ↔
      ∃ g : α → Bool, (∀ a, a ∈ A ↔ g a = true) ∧
        ComputableInSingleSubexpTime g enc encBool μ := by
  refine ⟨fun ⟨s, e, hnn, hs_o, h⟩ =>
      let ⟨g, hA, hg⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp h
      ⟨g, hA, s, e, hnn, hs_o, hg⟩,
    fun ⟨g, hA, s, e, hnn, hs_o, hg⟩ =>
      ⟨s, e, hnn, hs_o, decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨g, hA, hg⟩⟩⟩

/-- **Single-machine implies family subexponential decision.** -/
theorem DecidableInSingleSubexpTime.decidableInSubexpTime {A : Set α} {enc : α ↪ List Bool}
    {μ : α → ℕ} (h : DecidableInSingleSubexpTime A enc μ) :
    DecidableInSubexpTime A enc μ := by
  obtain ⟨s, e, _, hs_o, hO⟩ := h
  intro δ hδ
  obtain ⟨K, _, hK⟩ := exists_two_pow_le_of_isLittleO hs_o hδ
  exact ⟨e, hO.mono _ (fun a => two_rpow_mul_pow_le_natCeil_mul_add_of_le (hK (μ a)))
    fun _ => by positivity⟩

/-- **Single-machine implies family subexponential function computation.** -/
theorem ComputableInSingleSubexpTime.computableInSubexpTime {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {μ : α → ℕ}
    (h : ComputableInSingleSubexpTime f encIn encOut μ) :
    ComputableInSubexpTime f encIn encOut μ := by
  obtain ⟨s, e, _, hs_o, hO⟩ := h
  intro δ hδ
  obtain ⟨K, _, hK⟩ := exists_two_pow_le_of_isLittleO hs_o hδ
  exact ⟨e, hO.mono _ (fun a => two_rpow_mul_pow_le_natCeil_mul_add_of_le (hK (μ a)))
    fun _ => by positivity⟩

/-! ### Quantifier-order characterization (`∃ (M, e), ∀ δ > 0, ∃ c`) -/

private theorem exists_isLittleO_of_forall_exp_bound {t : α → ℕ} {enc : α ↪ List Bool}
    {μ : α → ℕ} {e : ℕ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ c : ℕ,
      ∀ a, (t a : ℝ) ≤ c * (2 ^ (δ * μ a) * ((enc a).length + 1) ^ e) + c) :
    ∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n) ∧ (s =o[atTop] fun n : ℕ => (n : ℝ)) ∧
      ∀ a, (t a : ℝ) ≤ 2 ^ s (μ a) * ((enc a).length + 1) ^ e := by
  let fiber (n : ℕ) : Set ℝ :=
    (fun a : α => (t a : ℝ) / (((enc a).length : ℝ) + 1) ^ e) '' {a : α | μ a = n}
  have hbdd_of_delta : ∀ {δ : ℝ}, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
      ∀ n : ℕ, ∀ y ∈ fiber n, y ≤ K * 2 ^ (δ * n) := fun {δ} hδ => by
    obtain ⟨c, hc⟩ := h δ hδ
    refine ⟨2 * c + 1, by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)], ?_⟩
    rintro n _ ⟨a, rfl, rfl⟩
    have hXP : (1 : ℝ) ≤ 2 ^ (δ * μ a) * (((enc a).length : ℝ) + 1) ^ e :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (enc a).length]))
    rw [div_le_iff₀ (by positivity)]
    linarith [hc a, le_mul_of_one_le_right (Nat.cast_nonneg c) hXP]
  have hbdd (n : ℕ) : BddAbove (fiber n) :=
    let ⟨K, _, hK⟩ := hbdd_of_delta one_pos; ⟨K * 2 ^ ((1 : ℝ) * n), hK n⟩
  let R (n : ℕ) : ℝ := max 1 (sSup (fiber n))
  let s (n : ℕ) : ℝ := Real.logb 2 (R n)
  have hR1 (n : ℕ) : 1 ≤ R n := le_max_left 1 _
  have hnn (n : ℕ) : 0 ≤ s n := Real.logb_nonneg one_lt_two (hR1 n)
  refine ⟨s, hnn, isLittleO_natCast_of_forall_exists_add_mul (Eventually.of_forall hnn)
      fun ε hε => ?_, fun a => ?_⟩
  · obtain ⟨K, hK1, hK⟩ := hbdd_of_delta hε
    refine ⟨Real.logb 2 K, Eventually.of_forall fun n => ?_⟩
    have hR_le : R n ≤ K * 2 ^ (ε * n) :=
      max_le (one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow one_le_two (by positivity)))
        (Real.sSup_le (hK n) (by positivity))
    have hlog := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (hR1 n)) hR_le
    rwa [Real.logb_mul (zero_lt_one.trans_le hK1).ne' (by positivity),
      Real.logb_rpow two_pos (by norm_num)] at hlog
  · rw [Real.rpow_logb two_pos (by norm_num) (zero_lt_one.trans_le (hR1 (μ a))),
      ← div_le_iff₀ (by positivity)]
    exact (le_csSup (hbdd (μ a)) ⟨a, rfl, rfl⟩).trans (le_max_right 1 _)

/-- **Machine-quantifier characterization of `ComputableInSingleSubexpTime`.** Single-machine
`2 ^ o(μ)` function computation is equivalent to having *one* machine
(`ComputableInTimeAndSpace f encIn encOut t sp`) and *one* polynomial degree `e` that satisfy the
`2 ^ (δ * μ a) * (L + 1) ^ e` runtime bound for every `δ > 0`. -/
theorem computableInSingleSubexpTime_iff_exists_machine {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {μ : α → ℕ} :
    ComputableInSingleSubexpTime f encIn encOut μ ↔
      ∃ (t sp : α → ℕ) (e : ℕ), ComputableInTimeAndSpace f encIn encOut t sp ∧
        ∀ δ : ℝ, 0 < δ → ∃ c : ℕ,
          ∀ a, (t a : ℝ) ≤ c * (2 ^ (δ * μ a) * ((encIn a).length + 1) ^ e) + c := by
  constructor
  · rintro ⟨s, e, _, hs_o, c₀, t, sp, ht, hcomp⟩
    refine ⟨t, sp, e, hcomp, fun δ hδ => ?_⟩
    obtain ⟨K, _, hK⟩ := exists_two_pow_le_of_isLittleO hs_o hδ
    refine ⟨c₀ * ⌈K⌉₊ + c₀, fun a => (ht a).trans ?_⟩
    have h := mul_le_mul_of_nonneg_left (two_rpow_mul_pow_le_natCeil_mul_add_of_le
      (L := (encIn a).length) (e := e) (hK (μ a))) (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)
    have hpos : (0 : ℝ) ≤ c₀ * (2 ^ (δ * μ a) * (((encIn a).length : ℝ) + 1) ^ e) := by positivity
    cast_linarith
  · rintro ⟨t, sp, e, hcomp, h⟩
    obtain ⟨s, hnn, hs_o, hbound⟩ := exists_isLittleO_of_forall_exp_bound h
    exact ⟨s, e, hnn, hs_o, 1, t, sp, fun a => by cast_linarith [hbound a], hcomp⟩

/-- **Machine-quantifier characterization of `DecidableInSingleSubexpTime`.** Single-machine
`2 ^ o(μ)` decision is equivalent to having *one* machine (`DecidableInTimeAndSpace A enc t sp`)
and *one* polynomial degree `e` that satisfy the `2 ^ (δ * μ a) * (L + 1) ^ e` runtime bound for
every `δ > 0` (with only the constant `c` depending on `δ`). -/
theorem decidableInSingleSubexpTime_iff_exists_machine {A : Set α} {enc : α ↪ List Bool}
    {μ : α → ℕ} :
    DecidableInSingleSubexpTime A enc μ ↔
      ∃ (t sp : α → ℕ) (e : ℕ), DecidableInTimeAndSpace A enc t sp ∧
        ∀ δ : ℝ, 0 < δ → ∃ c : ℕ,
          ∀ a, (t a : ℝ) ≤ c * (2 ^ (δ * μ a) * ((enc a).length + 1) ^ e) + c := by
  rw [decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime]
  refine ⟨fun ⟨g, hA, hg⟩ =>
      let ⟨t, sp, e, hcomp, h⟩ := computableInSingleSubexpTime_iff_exists_machine.mp hg
      ⟨t, sp, e, decidableInTimeAndSpace_iff.mpr ⟨g, hcomp, hA⟩, h⟩,
    fun ⟨t, sp, e, hdec, h⟩ =>
      let ⟨g, hcomp, hA⟩ := decidableInTimeAndSpace_iff.mp hdec
      ⟨g, hA, computableInSingleSubexpTime_iff_exists_machine.mpr ⟨t, sp, e, hcomp, h⟩⟩⟩

/-! ### Measure rescaling and reduction transfers -/

/-- Single-machine subexponential function computation transfers to any parameter at least linear
in `μ`. -/
theorem ComputableInSingleSubexpTime.mono_measure {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {μ μ' : α → ℕ} {c : ℕ} (hμ : ∀ a, μ a ≤ c * μ' a + c)
    (h : ComputableInSingleSubexpTime f encIn encOut μ) :
    ComputableInSingleSubexpTime f encIn encOut μ' := by
  obtain ⟨s, e, hnn, hs_o, hO⟩ := h
  obtain ⟨sBar, hmono, hnnBar, hle, hsBar_o⟩ := exists_monotone_isLittleO_ge hnn hs_o
  refine ⟨fun n => sBar (c * n + c), e, fun n => hnnBar _, IsLittleO.comp_nat_linear hsBar_o c c,
    hO.mono 1 (fun a => ?_) fun _ => by positivity⟩
  have h := two_rpow_mul_pow_le_two_rpow_mul_pow (L := (encIn a).length) (d := e) (e := e)
    ((hle (μ a)).trans (hmono (hμ a))) le_rfl
  cast_linarith

/-- Single-machine subexponential decision transfers to any parameter at least linear in `μ`. -/
theorem DecidableInSingleSubexpTime.mono_measure {A : Set α} {enc : α ↪ List Bool}
    {μ μ' : α → ℕ} {c : ℕ} (hμ : ∀ a, μ a ≤ c * μ' a + c)
    (h : DecidableInSingleSubexpTime A enc μ) :
    DecidableInSingleSubexpTime A enc μ' := by
  rw [decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime] at h ⊢
  exact h.imp fun g ⟨hA, hg⟩ => ⟨hA, hg.mono_measure hμ⟩

end SingleBounds

section SingleMachines

variable {α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
  {encOut : γ ↪ List Bool}

/-- Polynomial-time decidable sets are decidable in single-machine subexponential time. -/
theorem DecidableInSingleSubexpTime.of_computableInPolyTime {A : Set α} {μ : α → ℕ}
    {g : α → Bool} (hg : ComputableInPolyTime g encIn encBool) (hA : ∀ a, a ∈ A ↔ g a = true) :
    DecidableInSingleSubexpTime A encIn μ := by
  obtain ⟨e, hO⟩ := DecidableInExpTime.of_computableInPolyTime (μ := μ) hg hA
  exact ⟨0, e, fun _ => le_rfl, isLittleO_zero _ _, by simpa [Pi.zero_apply] using hO⟩

/-- Polynomial-time computable functions are computable in single-machine subexponential time. -/
theorem ComputableInSingleSubexpTime.of_computableInPolyTime {f : α → β} {μ : α → ℕ}
    (hf : ComputableInPolyTime f encIn encMid) :
    ComputableInSingleSubexpTime f encIn encMid μ := by
  obtain ⟨e, hO⟩ := ComputableInExpTime.of_computableInPolyTime (μ := μ) hf
  exact ⟨0, e, fun _ => le_rfl, isLittleO_zero _ _, by simpa [Pi.zero_apply] using hO⟩

/-- Guarding a single-machine subexponential function by a polynomial-time test and fallback
preserves single-machine subexponential time. -/
theorem ComputableInSingleSubexpTime.ite_polyTime {f g : α → β} {p : α → Bool} {μ : α → ℕ}
    (hp : ComputableInPolyTime p encIn encBool)
    (hf : ComputableInSingleSubexpTime f encIn encMid μ)
    (hg : ComputableInPolyTime g encIn encMid) :
    ComputableInSingleSubexpTime (fun a => if p a then f a else g a) encIn encMid μ := by
  obtain ⟨s, e, hnn, hs_o, hf⟩ := hf
  obtain ⟨e', h⟩ := hf.ite_polyTime_of_le hp hg (fun a => hnn (μ a)) fun _ _ => le_rfl
  exact ⟨s, e', hnn, hs_o, h⟩

/-- **Single-machine decision from function computation.** Composing a single-machine
subexponential function of polynomially bounded output length with a polynomial-time test yields a
single-machine subexponential decision procedure. -/
theorem DecidableInSingleSubexpTime.of_computableInSingleSubexpTime_polyBounded
    {f : α → β} {μ : α → ℕ}
    (hf : ComputableInSingleSubexpTime f encIn encMid μ)
    (hlen : PolyBounded (fun a => (encIn a).length) (fun a => (encMid (f a)).length))
    {test : β → Bool} (htest : ComputableInPolyTime test encMid encBool) :
    DecidableInSingleSubexpTime {a | test (f a) = true} encIn μ := by
  obtain ⟨s, e, hnn, hs_o, hf⟩ := hf
  exact ⟨s, (DecidableInTimeO.of_computableInTimeO_polyBounded (fun a => hnn (μ a)) hf hlen
    htest).imp fun _ h => ⟨hnn, hs_o, h⟩⟩

/-- **Transfer along linear-parameter parsimonious reductions (`SingleSubexp`).** -/
theorem ComputableInSingleSubexpTime.of_reduction {μA : α → ℕ} {μB : β → ℕ}
    {r : α → β} {g : β → γ}
    (hr : ComputableInPolyTime r encIn encMid) {c : ℕ}
    (hμ : ∀ a, μB (r a) ≤ c * μA a + c)
    (hg : ComputableInSingleSubexpTime g encMid encOut μB) :
    ComputableInSingleSubexpTime (g ∘ r) encIn encOut μA := by
  refine ComputableInSingleSubexpTime.mono_measure (μ := fun a => μB (r a)) hμ ?_
  obtain ⟨s, e, hnn, hs_o, hg_time⟩ := hg
  obtain ⟨t, k, hgO, ht⟩ := hg_time.exists_computableInO
  obtain ⟨d, _, hr'⟩ := hr.exists_degree
  obtain ⟨l, hl⟩ := hr'.inO.length_le_time
  refine ⟨s, d * (e + 1), hnn, hs_o,
    (ComputableInTimeO.of_computableInO (hgO.comp hr'.inO) fun _ => le_rfl).mono
      (1 + k * (2 * l + 1) ^ e + k) (fun a => ?_) fun _ => by positivity⟩
  set P : ℝ := (((encIn a).length : ℝ) + 1) ^ d
  set X : ℝ := (2 : ℝ) ^ s (μB (r a))
  have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (hnn _)
  have hn : ((encMid (r a)).length : ℝ) ≤ l * (P + 1) := by
    dsimp only [P]
    exact_mod_cast hl a
  have hsum := reduction_add_time_le (C := 1) (Y := X)
    hP hX (by norm_num) hn (by simp only [one_mul, le_rfl]) (ht (r a))
  simp only [mul_one] at hsum
  change ((((encIn a).length + 1) ^ d + t (r a) : ℕ) : ℝ) ≤ _
  have hc_nn : (0 : ℝ) ≤ (1 + k * (2 * l + 1) ^ e + k : ℕ) := Nat.cast_nonneg _
  push_cast at hc_nn ⊢
  rw [pow_mul]
  dsimp only [P, X] at hsum ⊢; linarith

/-- **Transfer along linear-parameter polynomial-time reductions (`SingleSubexp` decision).** -/
theorem DecidableInSingleSubexpTime.of_reduction {A : Set α} {B : Set β}
    {μA : α → ℕ} {μB : β → ℕ} {r : α → β}
    (hr : ComputableInPolyTime r encIn encMid) (hAB : ∀ a, a ∈ A ↔ r a ∈ B)
    {c : ℕ} (hμ : ∀ a, μB (r a) ≤ c * μA a + c)
    (hB : DecidableInSingleSubexpTime B encMid μB) :
    DecidableInSingleSubexpTime A encIn μA := by
  rw [decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime] at hB ⊢
  obtain ⟨g, hgB, hg⟩ := hB
  exact ⟨g ∘ r, fun a => (hAB a).trans (hgB (r a)), hg.of_reduction hr hμ⟩

end SingleMachines

/-- Problem instance `input` paired with a unary precision index `precision` (representing target
rate `1 / (precision + 1)` in an effectively uniform algorithm family). -/
structure PrecisionInput (α : Type) where
  /-- Unary precision index `m`. -/
  precision : ℕ
  /-- Underlying problem instance. -/
  input : α

/-- Framed encoding of `PrecisionInput α` (`encUnary` precision and `enc` instance). -/
@[expose] def PrecisionInput.encoding {α : Type} (enc : α ↪ List Bool) :
    PrecisionInput α ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun x => (x.precision, x.input), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
    (encProd encUnary enc)

section UniformFamily

variable {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- **Converse from an effectively uniform rate family (`ComputableInSingleSubexpTime`).**
While an arbitrary non-uniform `∀ δ > 0, ∃ M_δ` family need not collapse to one machine, a single
uniform machine `evalAt : PrecisionInput α → β` running in time
`≤ g m * (2 ^ (μ a / (m + 1)) * (|enc a| + 1) ^ e) + g m` for an arbitrary per-precision overhead
`g : ℕ → ℝ` (which may grow super-polynomially in `m`, e.g. `2 ^ m` or `2 ^ (2 ^ m)`, avoiding the
collapse to `FP` caused by a uniform polynomial `(m + 1) ^ d` overhead over all `m`), together with
a polynomial-time unary precision schedule `sched : α → ℕ` tending to `∞` with `μ a` whose
scheduled overhead satisfies `g (sched a) ≤ c * (2 ^ s₀ (μ a) * (|enc a| + 1) ^ d) + c` for some
`s₀ =o[atTop] id`, yields a single `2 ^ o(μ a) · poly(L)` machine. -/
theorem ComputableInSingleSubexpTime.of_uniformFamily {f : α → β} {μ : α → ℕ}
    {evalAt : PrecisionInput α → β} {T S : PrecisionInput α → ℕ}
    (heval : ComputableInOWithOutput evalAt (PrecisionInput.encoding encIn) encOut T S)
    (hcorrect : ∀ m a, evalAt { precision := m, input := a } = f a)
    {g : ℕ → ℝ} {e : ℕ}
    (htime : ∀ m a,
      (T { precision := m, input := a } : ℝ) ≤
        g m * (2 ^ ((μ a : ℝ) / (m + 1)) * ((encIn a).length + 1) ^ e) + g m)
    {sched : α → ℕ} (hsched : ComputableInPolyTime sched encIn encUnary)
    (htend : ∀ M : ℕ, ∃ N : ℕ, ∀ a, N ≤ μ a → M ≤ sched a)
    {s₀ : ℕ → ℝ} {c d : ℕ}
    (hs₀_o : s₀ =o[atTop] fun n : ℕ => (n : ℝ))
    (hg_sched : ∀ a, g (sched a) ≤ c * (2 ^ s₀ (μ a) * ((encIn a).length + 1) ^ d) + c) :
    ComputableInSingleSubexpTime f encIn encOut μ := by
  obtain ⟨dp, _, hmk_deg⟩ :=
    (ComputableInPolyTime.of_enc_eq (hsched.prod .id') (fun _ => rfl) :
      ComputableInPolyTime (fun a : α => PrecisionInput.mk (sched a) a) encIn
        (PrecisionInput.encoding encIn)).exists_degree
  have hfO := (funext fun a => hcorrect (sched a) a :
    (evalAt ∘ fun a : α => PrecisionInput.mk (sched a) a) = f) ▸ heval.comp hmk_deg.inO
  have hforall : ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ a : α,
      ((((encIn a).length + 1) ^ dp + T { precision := sched a, input := a } : ℕ) : ℝ) ≤
        C * (2 ^ (δ * μ a) * ((encIn a).length + 1) ^ (dp + d + e)) + C := fun δ hδ => by
    obtain ⟨K₀, _, hK₀⟩ := exists_two_pow_le_of_isLittleO hs₀_o (half_pos hδ)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨N, hN⟩ := htend M
    let K : ℕ := c * ⌈K₀⌉₊ + c
    refine ⟨1 + K * 2 ^ N + K, fun a => ?_⟩
    set L1 : ℝ := ((encIn a).length : ℝ) + 1
    have hL1 : 1 ≤ L1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hg_bound : g (sched a) ≤ (K : ℝ) * (2 ^ ((δ / 2) * μ a) * L1 ^ d) := by
      have h1 : (1 : ℝ) ≤ 2 ^ ((δ / 2) * μ a) * L1 ^ d := one_le_two_rpow_mul_pow (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((hK₀ (μ a)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K₀) (by positivity)))
        (by positivity : (0 : ℝ) ≤ L1 ^ d)) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      dsimp only [K, L1] at h1 h2 ⊢
      cast_nlinarith [hg_sched a]
    have hexp_bound :
        (2 : ℝ) ^ ((μ a : ℝ) / (sched a + 1)) ≤ (2 ^ N : ℝ) * 2 ^ ((δ / 2) * μ a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      by_cases hμN : N ≤ μ a
      · have hMs : M ≤ sched a := hN a hμN
        have hdiv : (μ a : ℝ) / (sched a + 1) ≤ 1 / ((M : ℝ) + 1) * μ a := by
          rw [one_div, inv_mul_eq_div]
          gcongr
        linarith [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (μ a)),
          (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · cast_linarith [(not_le.1 hμN).le, div_le_self (Nat.cast_nonneg (μ a))
          (le_add_of_nonneg_left (Nat.cast_nonneg _) : (1 : ℝ) ≤ sched a + 1),
          mul_nonneg (half_pos hδ).le (Nat.cast_nonneg (μ a))]
    set X : ℝ := 2 ^ (δ * μ a) * L1 ^ (dp + d + e)
    have hprod : g (sched a) * (2 ^ ((μ a : ℝ) / (sched a + 1)) * L1 ^ e) ≤
        (K : ℝ) * (2 ^ N : ℝ) * X := by
      have hmul := (mul_le_mul_of_nonneg_right hg_bound (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_bound
          (by positivity : (0 : ℝ) ≤ L1 ^ e)) (by positivity))
      have h2add : (2 : ℝ) ^ ((δ / 2) * μ a) * 2 ^ ((δ / 2) * μ a) = 2 ^ (δ * μ a) := by
        rw [← Real.rpow_add two_pos, ← add_mul, add_halves]
      have htop : (K : ℝ) * (2 ^ N : ℝ) * (2 ^ (δ * μ a) * (L1 ^ d * L1 ^ e)) ≤
          (K : ℝ) * (2 ^ N : ℝ) * X := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((pow_add L1 d e).symm.trans_le (pow_le_pow_right₀ hL1 (by omega))) (by positivity))
        (by positivity)
      rw [← h2add] at htop
      exact hmul.trans ((by ring : _ = _).trans_le htop)
    have hg_le_X : g (sched a) ≤ (K : ℝ) * X := hg_bound.trans <| mul_le_mul_of_nonneg_left
      (two_rpow_mul_pow_le_two_rpow_mul_pow (by nlinarith [Nat.cast_nonneg (α := ℝ) (μ a)])
        (by omega)) (Nat.cast_nonneg K)
    have hdp_le : L1 ^ dp ≤ X := pow_le_two_rpow_mul_pow (by positivity) (by omega)
    dsimp only [L1] at hprod hg_le_X hdp_le ⊢
    cast_linarith [htime (sched a) a, (Nat.cast_nonneg (1 + K * 2 ^ N + K) : (0 : ℝ) ≤ _)]
  obtain ⟨s, hnn, hs_o, hbound⟩ := exists_isLittleO_of_forall_exp_bound hforall
  exact ⟨s, dp + d + e, hnn, hs_o, ComputableInTimeO.of_computableInO hfO hbound⟩

/-- **Converse from an effectively uniform rate family (`DecidableInSingleSubexpTime`).**
Converts a uniform decision machine `decideAt : PrecisionInput α → Bool` with arbitrary
per-precision overhead `g : ℕ → ℝ` and a compatible polynomial-time unary schedule `sched : α → ℕ`
whose scheduled overhead stays `2 ^ o(μ a) · poly(L)` into a single `2 ^ o(μ a) · poly(L)`
decider. -/
theorem DecidableInSingleSubexpTime.of_uniformFamily {A : Set α} {μ : α → ℕ}
    {decideAt : PrecisionInput α → Bool} {T S : PrecisionInput α → ℕ}
    (hdec : ComputableInOWithOutput decideAt (PrecisionInput.encoding encIn) encBool T S)
    (hcorrect : ∀ m a, a ∈ A ↔ decideAt { precision := m, input := a } = true)
    {g : ℕ → ℝ} {e : ℕ}
    (htime : ∀ m a,
      (T { precision := m, input := a } : ℝ) ≤
        g m * (2 ^ ((μ a : ℝ) / (m + 1)) * ((encIn a).length + 1) ^ e) + g m)
    {sched : α → ℕ} (hsched : ComputableInPolyTime sched encIn encUnary)
    (htend : ∀ M : ℕ, ∃ N : ℕ, ∀ a, N ≤ μ a → M ≤ sched a)
    {s₀ : ℕ → ℝ} {c d : ℕ}
    (hs₀_o : s₀ =o[atTop] fun n : ℕ => (n : ℝ))
    (hg_sched : ∀ a, g (sched a) ≤ c * (2 ^ s₀ (μ a) * ((encIn a).length + 1) ^ d) + c) :
    DecidableInSingleSubexpTime A encIn μ := by
  let gA (a : α) : Bool := decideAt { precision := 0, input := a }
  exact decidableInSingleSubexpTime_iff_exists_computableInSingleSubexpTime.mpr ⟨gA,
    fun a => hcorrect 0 a, .of_uniformFamily hdec
      (fun m a => Bool.eq_iff_iff.mpr ((hcorrect m a).symm.trans (hcorrect 0 a)))
      htime hsched htend hs₀_o hg_sched⟩

end UniformFamily

/-! ### `SingleETH`, `SingleSharpETH`, and single-machine rate transfers -/

/-- **Single-machine `ETH`:** `3`-SAT is not decidable by a single machine in time
`2 ^ o(n) · poly(L)` (`n = φ.numVars`). -/
@[expose] def SingleETH : Prop :=
  ¬DecidableInSingleSubexpTime (KSAT 3) encCNF CNF.numVars

/-- **Single-machine `#ETH`:** `#3-SAT` is not computable by a single machine in time
`2 ^ o(n) · poly(L)` (`n = φ.numVars`). -/
@[expose] def SingleSharpETH : Prop :=
  ¬ComputableInSingleSubexpTime SharpThreeSAT encCNF encNat CNF.numVars

/-- Family `ETH` implies single-machine `SingleETH` (the contrapositive
`DecidableInSingleSubexpTime.decidableInSubexpTime` is unconditional). -/
theorem ETH.singleETH (h : ETH) : SingleETH := fun hsingle =>
  h hsingle.decidableInSubexpTime

/-- Family `SharpETH` implies single-machine `SingleSharpETH`. -/
theorem SharpETH.singleSharpETH (h : SharpETH) : SingleSharpETH := fun hsingle =>
  (SharpETH_iff_not_computableInSubexpTime.mp h) hsingle.computableInSubexpTime

/-- Single-machine `#k-SAT` counting gives single-machine `k`-SAT decision. -/
theorem DecidableInSingleSubexpTime.KSAT_of_SharpKSAT {k : ℕ}
    (h : ComputableInSingleSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars) :
    DecidableInSingleSubexpTime (KSAT k) encCNF CNF.numVars := by
  have hpos : ComputableInPolyTime (fun n : ℕ => decide (0 < n)) encNat encBool := by polytime
  have heq : {φ : CNF ℕ | decide (0 < SharpKSAT k φ) = true} = KSAT k :=
    Set.ext fun _ => by simp [mem_KSAT_iff_pos_SharpKSAT]
  exact heq ▸ .of_computableInSingleSubexpTime_polyBounded h
    (polyBounded_length_encNat_SharpKSAT k) hpos

/-- Single-machine decision hardness implies single-machine counting hardness
(`SingleETH → SingleSharpETH`). -/
theorem SingleETH.singleSharpETH (h : SingleETH) : SingleSharpETH := fun hcount =>
  h (DecidableInSingleSubexpTime.KSAT_of_SharpKSAT hcount)

/-- Single-machine `#k-SAT` counting in `numVars` gives single-machine `#k-SAT` counting in
clause count `List.length`. -/
theorem ComputableInSingleSubexpTime.SharpKSAT_length_of_numVars {k : ℕ}
    (h : ComputableInSingleSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars) :
    ComputableInSingleSubexpTime (SharpKSAT k) encCNF encNat List.length := by
  obtain ⟨s, e, hnn, hs_o, htime⟩ := h
  obtain ⟨sBar, hmono, hnnBar, hle, hsBar_o⟩ := exists_monotone_isLittleO_ge hnn hs_o
  obtain ⟨e', hite⟩ := htime.ite_polyTime_of_le (computableInPolyTime_all_length_le k)
    (ComputableInPolyTime.const 0) (y := fun φ => sBar (k * φ.length + 0)) (fun _ => hnnBar _)
    fun φ hφ => (hle _).trans (hmono (Nat.le_add_right_of_le (CNF.numVars_le_mul_length
      (by simpa only [List.all_eq_true, decide_eq_true_eq] using hφ))))
  refine ⟨fun m => sBar (k * m + 0), e', fun _ => hnnBar _,
    IsLittleO.comp_nat_linear hsBar_o k 0, ?_⟩
  simpa only [ite_all_length_le_SharpKSAT le_rfl] using hite

end Cslib.Complexity
