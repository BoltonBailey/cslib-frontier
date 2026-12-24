/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen

/-!
# `Σ_k TIME` and Nepomnjascii's theorem (`TISP(n ^ k, n ^ (1 - ε)) ⊆ Σ_c TIME(n)`)

Defines the `k`-quantifier (`k - 1`-alternation for `k ≥ 1`) verifier-form time classes
`SigmaKTIME k enc t` and `PiKTIME k enc t` using `Cslib.Complexity.Alternation` (extending
`Cslib.Complexity.SigmaTwoTIME` to arbitrary `k : ℕ`), bridges `SigmaKTIME k enc id` to native
all-branches-halting alternating multitape Turing machines (`Cslib.Complexity.ATIME enc id`), and
proves Nepomnjascii's theorem ([Nepomnjascii1970]; [FortnowVanMelkebeek2000]). Informally, for
`k ≥ 1`, `SigmaKTIME k enc t` and `PiKTIME k enc t` match native `k`-quantifier alternating time
`O(t n)` only for time-constructible `t` with `t n ≥ n`; for non-time-constructible `t ≥ n`, the
externally quantified block length `L ≥ c * t n + c` acts as a free unary clock (admitting strictly
larger classes, including undecidable sets for uncomputable `t`), and only the one-way `t = id`
bridge `Cslib.Complexity.SigmaKTIME_id_subset_ATIME` is currently proved in Lean:

* For any deterministic time–space bound `t n ≤ C * (n + 1) ^ k` and `s n ^ q ≤ C * (n + 1) ^ r`
  with `r < q`, recursive `m`-ary block splitting with branching factor
  `m(n) = ⌊(n + 1) ^ ((q - r) / (2 * q))⌋ + 1` reduces the simulation time from `T(n)` to single
  steps in `D = 2 * q * k + 2 * q + 2` alternating rounds while keeping each existential block
  length `O(m(n) * (s n + log n + 1)) = O(n)` and checking each leaf single-step transition in
  strictly linear time `O(n)` via `ComputableInOWithOutput.natToUnary` input lookup.
* Consequently, for every `k : ℕ` and real `ε > 0`, there exists a constant `c : ℕ` such that
  `TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id`
  and hence also `⊆ ATIME encBits id`.

## Main definitions

* `Cslib.Complexity.SigmaKTIME`, `Cslib.Complexity.PiKTIME`: `k`-quantifier alternating time
  classes starting existentially / universally.

## Main results

* `Cslib.Complexity.SigmaKTIME_zero`, `Cslib.Complexity.PiKTIME_zero`,
  `Cslib.Complexity.compl_mem_PiKTIME_iff`, `Cslib.Complexity.SigmaKTIME_mono_of_le_mul_add`,
  `Cslib.Complexity.SigmaKTIME_two_eq_SigmaTwoTIME`,
  `Cslib.Complexity.mem_SigmaP_of_mem_SigmaKTIME`,
  `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le`: structural properties and honest-time
  verifier certification for `SigmaKTIME`.
* `Cslib.Complexity.SigmaKTIME_id_subset_ATIME`: linear-time `Σ_k TIME(n)` lies in native
  `ATIME(n)`.
* `Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_rpow`: rational-exponent Nepomnjascii theorem.
* `Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space`,
  `Cslib.Complexity.TISP_subset_ATIME_linear_of_sublinear_space`: Nepomnjascii's theorem for
  `TISP((n + 1) ^ k, ⌊n ^ (1 - ε)⌋₊)`.

## References

* [V. A. Nepomnjascii, *Rudimentary predicates and Turing calculations*][Nepomnjascii1970]
* [L. Fortnow, D. van Melkebeek, *Time-Space Tradeoffs for Nondeterministic
  Computation*][FortnowVanMelkebeek2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (bitsEq linPair linAppend)

/-! ### Part 1: `k`-quantifier alternating time classes `SigmaKTIME` and `PiKTIME` -/

variable {α : Type} {enc : α ↪ List Bool}

/-- **`k`-quantifier (`k - 1`-alternation for `k ≥ 1`) verifier-form alternating time**
`Σ_k TIME(t)` (starting existentially): at `k = 0`, this is deterministic time `DTIME enc t`; for
`k ≥ 1`, the problems `A` with a threshold-monotone verifier `V : α × List Bool → Bool` computable
in linear time and space in `|encProd enc encBits (a, w)| = Θ(|enc a| + L)` and a threshold `c`
such that for every externally quantified block length `L ≥ c * t (enc a).length + c`, `a ∈ A` iff
`Alternation true (List.replicate k L)` holds on `fun w => V (a, w) = true`.

As in `Cslib.Complexity.SigmaTwoTIME`, informally for `k ≥ 1` this matches native
all-branches-halting `k`-quantifier (`k - 1`-alternation) alternating time `O(t n)` only for
time-constructible `t` with `t n ≥ n`. Below linear time (`t = o(n)`), the verifier still reads the
instance in linear time; for non-time-constructible `t` with `t n ≥ n`, the externally quantified
block length `L` acts as a free unary clock (admitting strictly larger classes, including
undecidable sets for uncomputable `t`). Only the one-way `t = id` bridge
`Cslib.Complexity.SigmaKTIME_id_subset_ATIME` is currently proved in Lean. -/
def SigmaKTIME (k : ℕ) (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  match k with
  | 0 => DTIME enc t
  | k + 1 =>
    {A | ∃ (V : α × List Bool → Bool) (c : ℕ),
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A ↔ Alternation true (List.replicate (k + 1) L) fun w => V (a, w) = true)}

/-- **`k`-quantifier (`k - 1`-alternation for `k ≥ 1`) verifier-form alternating time**
`Π_k TIME(t)` (starting universally): at `k = 0`, this is deterministic time `DTIME enc t`; for
`k ≥ 1`, dual to `SigmaKTIME k enc t` with the first quantifier universal, sharing the same
threshold-monotone verifier-form model and time-constructible `t n ≥ n` caveat as `SigmaKTIME` and
`SigmaTwoTIME` (including the free-unary-clock behavior for non-time-constructible `t`). -/
def PiKTIME (k : ℕ) (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  match k with
  | 0 => DTIME enc t
  | k + 1 =>
    {A | ∃ (V : α × List Bool → Bool) (c : ℕ),
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A ↔ Alternation false (List.replicate (k + 1) L) fun w => V (a, w) = true)}

/-- At `k = 0`, `Σ_0 TIME(t)` is deterministic time `DTIME enc t`. -/
theorem SigmaKTIME_zero {t : ℕ → ℕ} : SigmaKTIME 0 enc t = DTIME enc t := by
  unfold SigmaKTIME
  rfl

/-- At `k = 0`, `Π_0 TIME(t)` is deterministic time `DTIME enc t`. -/
theorem PiKTIME_zero {t : ℕ → ℕ} : PiKTIME 0 enc t = DTIME enc t := by
  unfold PiKTIME
  rfl

theorem mem_SigmaKTIME_iff {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ} :
    A ∈ SigmaKTIME k enc t ↔
      ∃ (V : α × List Bool → Bool) (c : ℕ),
        ComputableInOWithOutput V (encProd enc encBits) encBool
          (fun x => (encProd enc encBits x).length)
          (fun x => (encProd enc encBits x).length) ∧
        ∀ a L, c * t (enc a).length + c ≤ L →
          (a ∈ A ↔ Alternation true (List.replicate k L) fun w => V (a, w) = true) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Iff.rfl

theorem mem_PiKTIME_iff {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ} :
    A ∈ PiKTIME k enc t ↔
      ∃ (V : α × List Bool → Bool) (c : ℕ),
        ComputableInOWithOutput V (encProd enc encBits) encBool
          (fun x => (encProd enc encBits x).length)
          (fun x => (encProd enc encBits x).length) ∧
        ∀ a L, c * t (enc a).length + c ≤ L →
          (a ∈ A ↔ Alternation false (List.replicate k L) fun w => V (a, w) = true) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Iff.rfl

/-- `Σ_k TIME` absorbs constant factors in the time bound. -/
theorem SigmaKTIME_mono_of_le_mul_add {k : ℕ} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : SigmaKTIME k enc t₁ ⊆ SigmaKTIME k enc t₂ := by
  cases k with
  | zero => exact DTIME_mono_of_le_mul_add h
  | succ k =>
    rintro A ⟨V, c, hV, hA⟩
    exact ⟨V, c * C + c, hV, fun a L hL => hA a L (by nlinarith [h (enc a).length])⟩

/-- `Σ_k TIME` is monotone in the time bound. -/
theorem SigmaKTIME_mono {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    SigmaKTIME k enc t₁ ⊆ SigmaKTIME k enc t₂ :=
  SigmaKTIME_mono_of_le_mul_add (C := 1) fun n => (h n).trans (by omega)

/-- Complement duality: `Aᶜ ∈ Π_k TIME(t) ↔ A ∈ Σ_k TIME(t)`. -/
theorem compl_mem_PiKTIME_iff {k : ℕ} {A : Set α} {t : ℕ → ℕ} :
    Aᶜ ∈ PiKTIME k enc t ↔ A ∈ SigmaKTIME k enc t := by
  cases k with
  | zero =>
    rw [PiKTIME_zero, SigmaKTIME_zero]
    exact ⟨fun h => by simpa only [compl_compl] using compl_mem_DTIME h, compl_mem_DTIME⟩
  | succ k =>
    constructor <;> rintro ⟨V, c, hV, hA⟩ <;>
      refine ⟨fun x => !V x, c, hV.not', fun a L hL => ?_⟩
    · rw [← not_iff_not, ← Set.mem_compl_iff, hA a L hL, not_alternation]
      exact alternation_congr fun w => by simp
    · rw [Set.mem_compl_iff, hA a L hL, not_alternation]
      exact alternation_congr fun w => by simp

/-- Every problem in `Σ_k TIME(n ^ d)` lies in `Σ_kᵖ` (`SigmaP k`). -/
theorem mem_SigmaP_of_mem_SigmaKTIME {k d : ℕ} {A : Set α}
    (hA : A ∈ SigmaKTIME k enc (· ^ d)) : A ∈ SigmaP k enc := by
  cases k with
  | zero => exact SigmaP_zero ▸ mem_P_iff_exists_mem_DTIME.mpr ⟨d, hA⟩
  | succ k =>
    obtain ⟨V, c, hV, hc⟩ := hA
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ d + Polynomial.C c
    exact ⟨List.replicate (k + 1) p, V, List.length_replicate,
      hV.computableInPolyTime .self .self, fun a => by
        rw [List.map_replicate]
        exact hc a (p.eval (enc a).length) (by simp [p])⟩

/-- **Honest-time verifier certification for `Σ_k TIME` (`k ≥ 1`):** to show
`A ∈ SigmaKTIME k enc t`, it suffices to give a deterministic verifier `V : α × List Bool → Bool`
computable in time `T` and space `S` whose runtime is linear
(`≤ K * |encProd enc encBits (a, w)| + K`) on honest winning transcripts of the `k`-round
alternating game of block length `L ≥ c * t |enc a| + c`. Dishonest transcripts exceeding the
linear clock are truncated via linear saved-coin replay
(`Turing.MultiTapePTM.computableInDegree_runClosedCoins`) while preserving soundness. -/
theorem mem_SigmaKTIME_of_honest_time_le {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ}
    {V : α × List Bool → Bool} {T S : α × List Bool → ℕ} {c K : ℕ}
    (hV : ComputableInOWithOutput V (encProd enc encBits) encBool T S)
    (hcomplete : ∀ a ∈ A, ∀ L, c * t (enc a).length + c ≤ L →
      Alternation true (List.replicate k L) fun w =>
        V (a, w) = true ∧ T (a, w) ≤ K * (encProd enc encBits (a, w)).length + K)
    (hsound : ∀ a L, c * t (enc a).length + c ≤ L →
      (Alternation true (List.replicate k L) fun w => V (a, w) = true) → a ∈ A) :
    A ∈ SigmaKTIME k enc t := by
  obtain ⟨g, hg_lin, hg_imp, hg_eq⟩ := hV.exists_linear_imp_of_time_le K
  refine (mem_SigmaKTIME_iff hk).mpr ⟨g, c, hg_lin, fun a L hL => ⟨fun ha => ?_, fun hg => ?_⟩⟩
  · exact Alternation.mono (fun w ⟨hVw, hTw⟩ => by rw [hg_eq (a, w) hTw, hVw])
      (hcomplete a ha L hL)
  · exact hsound a L hL (Alternation.mono (fun w hw => hg_imp (a, w) hw) hg)

/-! ### Part 2: Exact compatibility with `SigmaTwoTIME` -/

/-- Exact compatibility of `SigmaKTIME 2` with `SigmaTwoTIME`. -/
theorem SigmaKTIME_two_eq_SigmaTwoTIME {t : ℕ → ℕ} :
    SigmaKTIME 2 enc t = SigmaTwoTIME enc t := by
  ext A
  rw [mem_SigmaKTIME_iff (by decide), mem_SigmaTwoTIME_iff]
  constructor
  · rintro ⟨V, c, hV, hA⟩
    have h2 := ComputableInOWithOutput.snd enc (encProd encBits encBits)
    exact ⟨_, c, linPair hV (.fst enc _) (linAppend h2.fst' h2.snd'), fun a L hL => by
      simpa only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
        alternation_false_cons, alternation_nil, List.append_nil] using hA a L hL⟩
  · rintro ⟨V, c, hV, hA⟩
    have hw := ComputableInOWithOutput.snd enc encBits
    have hhalf := (ComputableInOWithOutput.bitsLengthDivConst Nat.two_pos).comp_linear hw
    refine ⟨_, c, hV.comp_linear (((ComputableInOWithOutput.fst enc encBits).prod
      ((hw.bitsTake' hhalf).prod (hw.bitsDrop' hhalf))).mono
      (T' := fun x => (encProd enc encBits x).length)
      (S' := fun x => (encProd enc encBits x).length) 8
      (fun _ => by omega) (fun _ => by omega)), fun a L hL => ?_⟩
    rw [hA a L hL]
    simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil]
    refine exists_congr fun u => and_congr_right fun huL => forall_congr' fun v =>
      forall_congr' fun hvL => ?_
    simp only [Function.comp_apply,
      show (u ++ v).length / 2 = L by
        rw [List.length_append, huL, hvL]
        omega,
      List.take_left' huL, List.drop_left' huL]

/-- Parity-filtering transducer: extracts even-indexed (`pick = true`) or odd-indexed
(`pick = false`) bits of a word in linear time. -/
private def parityBitsT (start : Bool) : Transducer Bool Bool where
  q₀ := start
  step q b := (!q, if q then [b] else [])
  final _ := []
  length_step_le q b := by cases q <;> simp
  length_final_le _ := by simp

private def parityBits (start : Bool) (w : List Bool) : List Bool :=
  (parityBitsT start).run start w

private lemma parityBits_cons_cons (start b₁ b₂ : Bool) (w : List Bool) :
    parityBits start (b₁ :: b₂ :: w) =
      (if start then b₁ else b₂) :: parityBits start w := by
  cases start <;> rfl

private lemma parityBits_inO (start : Bool) :
    ComputableInOWithOutput (parityBits start) encBits encBits (fun w => w.length)
      (fun w => w.length) :=
  ((ComputableInDegree.of_transducer (parityBitsT start) fun _ => rfl).inO_one).mono 1
    (fun _ => by enc_len)
    (fun _ => by enc_len)

private lemma alternation_singleBits_block (q : Bool) (L : ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * L) 1) (fun z => P (parityBits q z)) ↔
      Alternation q [L] P := by
  induction L generalizing P with
  | zero =>
    cases q <;> simp [parityBits, parityBitsT, alternation_true_cons, alternation_false_cons]
  | succ L ih =>
    have ih' (b : Bool) := ih (fun r => P (b :: r))
    rw [alternation_replicate_succ]
    cases q
    · simp only [parityBits_cons_cons, Bool.false_eq_true, ↓reduceIte, ih',
        alternation_false_cons, alternation_nil, List.append_nil]
      refine ⟨fun ⟨_, h⟩ w hw => ?_, fun h => ⟨false, fun b w hw => h (b :: w) (by simp [hw])⟩⟩
      cases w with
      | nil => simp at hw
      | cons b w => exact h b w (by simpa using hw)
    · simp only [parityBits_cons_cons, ↓reduceIte, ih',
        alternation_true_cons, alternation_nil, List.append_nil]
      refine ⟨fun ⟨b, h⟩ => ?_, fun ⟨w, hw, hP⟩ => ?_⟩
      · obtain ⟨w, hw, hP⟩ := h false
        exact ⟨b :: w, by simp [hw], hP⟩
      · cases w with
        | nil => simp at hw
        | cons b w => exact ⟨b, fun _ => ⟨w, by simpa using hw, hP⟩⟩

private lemma alternation_append (q : Bool) (ns₁ ns₂ : List ℕ) (P : List Bool → Prop) :
    Alternation q (ns₁ ++ ns₂) P ↔
      Alternation q ns₁ (fun w₁ =>
        Alternation (if ns₁.length % 2 = 0 then q else !q) ns₂ (fun w₂ => P (w₁ ++ w₂))) := by
  induction ns₁ generalizing q P with
  | nil => simp
  | cons n ns₁ ih =>
    cases q
    · simp only [List.cons_append, alternation_false_cons, List.length_cons, ih,
        Bool.not_false, Bool.not_true, List.append_assoc,
        show (if ns₁.length % 2 = 0 then true else false) =
          (if (ns₁.length + 1) % 2 = 0 then false else true) by grind]
    · simp only [List.cons_append, alternation_true_cons, List.length_cons, ih,
        Bool.not_false, Bool.not_true, List.append_assoc,
        show (if ns₁.length % 2 = 0 then false else true) =
          (if (ns₁.length + 1) % 2 = 0 then true else false) by grind]

/-- Unpack `k` alternating blocks of length `L` from `2 * k * L` single-bit moves. -/
private def unpackBlocks (q : Bool) : ℕ → ℕ → List Bool → List Bool
  | 0, _, _ => []
  | k + 1, L, z =>
    parityBits q (z.take (2 * L)) ++ unpackBlocks (!q) k L (z.drop (2 * L))

private lemma alternation_unpackBlocks (q : Bool) (k L : ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * k * L) 1) (fun z => P (unpackBlocks q k L z)) ↔
      Alternation q (List.replicate k L) P := by
  induction k generalizing q P with
  | zero => simp [unpackBlocks]
  | succ k ih =>
    rw [show 2 * (k + 1) * L = 2 * L + 2 * k * L by ring, List.replicate_add, alternation_append]
    simp only [List.length_replicate, Nat.mul_mod_right, ↓reduceIte]
    refine (alternation_congr_of_length
      (Q := fun w₁ => Alternation (!q) (List.replicate k L) fun r => P (parityBits q w₁ ++ r))
      fun w₁ hw₁ => ?_).trans ?_
    · have hw₁' : w₁.length = 2 * L := by simpa using hw₁
      rw [← ih (!q) (fun r => P (parityBits q w₁ ++ r))]
      exact alternation_congr fun w₂ => by
        simp only [unpackBlocks, List.take_left' hw₁', List.drop_left' hw₁']
    · rw [alternation_singleBits_block q L
        (fun u => Alternation (!q) (List.replicate k L) fun r => P (u ++ r))]
      cases q <;> simp [List.replicate_succ, alternation_true_cons, alternation_false_cons]

private lemma unpackBlocks_inO (q : Bool) (k : ℕ) :
    ComputableInOWithOutput (fun p : List Bool × ℕ => unpackBlocks q k p.2 p.1)
      (encProd encBits encUnary) encBits
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length) := by
  induction k generalizing q with
  | zero => exact (ComputableInOWithOutput.const []).mono 1 (fun _ => by omega) (fun _ => by omega)
  | succ k ih =>
    have hz := ComputableInOWithOutput.fst encBits encUnary
    have hL := ComputableInOWithOutput.snd encBits encUnary
    have h2L := hL.append hL (encOut := encUnary) (g := fun p => 2 * p.2) fun p => by
      simpa only [encUnary_apply, two_mul] using List.replicate_add p.2 p.2 true
    exact (((parityBits_inO q).comp_linear (hz.bitsTake' h2L)).bitsAppend'
      ((ih (!q)).comp_linear ((hz.bitsDrop' h2L).prod hL))).mono 8
      (fun _ => by omega) (fun _ => by omega)

/-- **Linear-time `Σ_k TIME(n)` lies in native alternating linear time `ATIME(n)`.** -/
theorem SigmaKTIME_id_subset_ATIME {k : ℕ} :
    SigmaKTIME k enc id ⊆ ATIME enc id := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro A hA
    refine mem_ATIME_of_alternation (L := fun _ => 0) (V := fun x => indicator A x.1) (C := 8)
      (ComputableInOWithOutput.const 0)
      ((computableInO_indicator_of_mem_DTIME hA).comp_linear
        (ComputableInOWithOutput.fst enc encBits))
      (fun a => by simp [indicator])
      (fun a => show (enc a).length + 0 + (enc a).length ≤ 8 * (enc a).length + 8 by omega)
      (fun a z hz => by
        obtain rfl := List.length_eq_zero_iff.mp hz
        enc_len [id_eq])
  · rintro A hA
    obtain ⟨V, c, hV, hA⟩ := (mem_SigmaKTIME_iff hk).mp hA
    let L_blk (a : α) : ℕ := c * (enc a).length + c
    let L_moves (a : α) : ℕ := 2 * k * L_blk a
    have h2k : 0 < 2 * k := by omega
    have hz := ComputableInOWithOutput.snd enc encBits
    have hL_bound (a : α) : 2 * (enc a).length + 1 + L_moves a ≤
        (4 * k * c + 8) * (enc a).length + (4 * k * c + 8) := by
      have : L_moves a = 2 * (k * c * (enc a).length) + 2 * (k * c) := by
        dsimp only [L_moves, L_blk]
        ring
      have : (4 * k * c + 8) * (enc a).length + (4 * k * c + 8) =
          4 * (k * c * (enc a).length) + 8 * (enc a).length + 4 * (k * c) + 8 := by ring
      omega
    refine mem_ATIME_of_alternation (L := L_moves)
      (V := fun x => V (x.1, unpackBlocks true k (x.2.length / (2 * k)) x.2))
      (C := 4 * k * c + 8)
      ((ComputableInOWithOutput.unaryLinearLen enc (2 * k * c)).of_enc_eq fun a =>
        congrArg encUnary (by
          dsimp only [L_moves, L_blk]
          ring))
      (linPair hV (ComputableInOWithOutput.fst enc encBits)
        (linPair (unpackBlocks_inO true k) hz
          ((ComputableInOWithOutput.bitsLengthDivConst h2k).comp_linear hz)))
      (fun a => ?_)
      (fun a => (show (enc a).length + L_moves a + (enc a).length ≤
        2 * (enc a).length + 1 + L_moves a by omega).trans (hL_bound a))
      (fun a z hz => by
        have := hL_bound a
        enc_len [hz, id_eq])
    rw [hA a (L_blk a) le_rfl, ← alternation_unpackBlocks true k (L_blk a)]
    refine alternation_congr_of_length fun z hz => ?_
    have hz' : z.length = L_moves a := by simpa using hz
    rw [hz', Nat.mul_div_cancel_left _ h2k]

/-! ### Part 3: Strictly linear single-step simulator via `ComputableInOWithOutput.natToUnary` -/

private def fastInputSymbol (p : List Bool × ℕ) : Option ℕ :=
  let idx := if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1
  if decide (idx = 0) then none else
    let tail := (p.1.map eBit).drop (idx - 1)
    if tail.isEmpty then none else some (tail.headD 0)

private lemma fastInputSymbol_eq (x : List Bool) (pos : ℕ) :
    fastInputSymbol (x, pos) = inputSymbol (x.map eBit) pos := by
  have hhd (l : List ℕ) : (if l.isEmpty then none else some (l.headD 0)) = l.head? := by
    cases l <;> rfl
  simp only [fastInputSymbol, inputSymbol, hhd, decide_eq_true_eq]
  by_cases hle : pos ≤ x.length + 1
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte, show pos ≠ 0 by omega, show x.length + 1 ≠ 0 by omega,
      show (x.map eBit).drop (x.length + 1 - 1) = [] by simp,
      show (x.map eBit).drop (pos - 1) = [] by simp [show x.length ≤ pos - 1 by omega]]

private lemma fastInputSymbol_inO :
    ComputableInOWithOutput fastInputSymbol (encProd encBits encNat) eSym
      (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) := by
  have hx := ComputableInOWithOutput.fst encBits encNat
  have hpos := ComputableInOWithOutput.snd encBits encNat
  have hlen1 := (ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear
    (ComputableInOWithOutput.lengthNat.comp_linear hx)
  have hidx := ((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
    (hpos.prod hlen1)).iteDecide hpos hlen1
  have hdrop := (ComputableInDegree.dropUnary encUnary).inO_one.comp_linear
    ((computableInO_map_eBit.comp_linear hx).prod
      (ComputableInOWithOutput.unaryPred'.comp_linear
        (ComputableInOWithOutput.natToUnary.comp hidx)))
  have hhead := ((ComputableInDegree.listIsEmpty encUnary).inO_one.comp_linear hdrop).ite
    (.const none)
    (ComputableInOWithOutput.some'.comp_linear
      ((ComputableInOWithOutput.headD' 0).comp_linear hdrop))
  refine (((ComputableInOWithOutput.natIsZero' hidx).ite (.const none) hhead).of_enc_eq
    (g := fastInputSymbol) fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_)
  all_goals
    dsimp only [Function.comp_apply]
    split_ifs <;> enc_len

/-! ### Part 4: Divide-and-conquer `Σ_{2D} TIME(id)` verifier and Nepomnjascii's theorem -/

/-- Recursive `d`-round divide-and-conquer verifier between `w_lo` and `w_hi`:
at `d = 0`, checks 0 or 1 step via `rStep`; at `d + 1`, reads a guessed list of intermediate
configurations from `u = w.take L`, reads a branch index `i = leadingTrues ((w.drop L).take L)`,
and recurses on the `i`-th adjacent pair of `w_lo :: (E ++ [w_hi])`. -/
private def nepEval (rStep : List Bool × List Bool → List Bool) :
    ℕ → List Bool → List Bool → List Bool → List Bool → ℕ → List Bool → Bool
  | 0, clk, x, w_lo, w_hi, _, _ =>
    decide (w_hi = w_lo) || decide (rStep (clk, delimit x ++ w_lo) = w_hi)
  | d + 1, clk, x, w_lo, w_hi, L, w =>
    let u := w.take L
    let v := (w.drop L).take L
    let rest := w.drop (2 * L)
    let E := frames (undelimit (dropDelimited u))
    let R := (w_lo :: (E ++ [w_hi])).drop (leadingTrues v)
    if R.tail.isEmpty then true
    else nepEval rStep d clk x (R.headD []) (R.tail.headD []) L rest

/-- Six-field input `(clk, input, lo, hi, blockLen, witness)` to `nepEval`. -/
private structure NepEvalInput where
  /-- Clock bit string. -/
  clk : List Bool
  /-- Machine input bit string. -/
  input : List Bool
  /-- Lower endpoint configuration encoding. -/
  lo : List Bool
  /-- Upper endpoint configuration encoding. -/
  hi : List Bool
  /-- Unary block length `L`. -/
  blockLen : ℕ
  /-- Remaining witness tape. -/
  witness : List Bool

private enc_structure encNepEvalInput : NepEvalInput where
  clk : encBits,
  input : encBits,
  lo : encBits,
  hi : encBits,
  blockLen : encUnary,
  witness : encBits

private lemma nepEval_inO (rStep : List Bool × List Bool → List Bool)
    (hrStep : ComputableInOWithOutput rStep (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) (d : ℕ) :
    ComputableInOWithOutput
      (fun q : NepEvalInput => nepEval rStep d q.clk q.input q.lo q.hi q.blockLen q.witness)
      encNepEvalInput encBool
      (fun q => (encNepEvalInput q).length)
      (fun q => (encNepEvalInput q).length) := by
  have hclk := encNepEvalInput_clk_inO
  have hx := encNepEvalInput_input_inO
  have hwlo := encNepEvalInput_lo_inO
  have hwhi := encNepEvalInput_hi_inO
  induction d with
  | zero =>
    exact ((bitsEq.comp_linear (hwhi.prod hwlo)).or'
      (bitsEq.comp_linear ((hrStep.comp_linear (hclk.prod (hx.delimit'.bitsAppend' hwlo))).prod
        hwhi))).mono 16 (fun _ => by omega) (fun _ => by omega)
  | succ d ih =>
    have hL := encNepEvalInput_blockLen_inO
    have hw := encNepEvalInput_witness_inO
    have h2L := hL.append hL (encOut := encUnary) (g := fun q => 2 * q.blockLen) fun q => by
      simpa only [encUnary_apply, two_mul] using List.replicate_add q.blockLen q.blockLen true
    have hE := computableInDegree_frames.inO_one.comp_linear
      (hw.bitsTake' hL).dropDelimited'.undelimit'
    have hchain := ComputableInOWithOutput.cons'.comp_linear
      (hwlo.prod (ComputableInOWithOutput.snoc'.comp_linear (hE.prod hwhi)))
    have hR := (ComputableInDegree.dropUnary encBits).inO_one.comp_linear
      (hchain.prod (leadingTrues_inO.comp_linear ((hw.bitsDrop' hL).bitsTake' hL)))
    have hRt := ComputableInOWithOutput.tail'.comp_linear hR
    have harg := encNepEvalInput_mk_inO hclk hx
      ((ComputableInOWithOutput.headD' []).comp_linear hR)
      ((ComputableInOWithOutput.headD' []).comp_linear hRt) hL (hw.bitsDrop' h2L)
    exact ((((ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hRt).ite
      (.const true) (ih.comp_linear harg)).of_enc_eq fun _ => rfl).mono 64
      (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)

private lemma exists_leadingTrues_of_le {k L : ℕ} (hk : k ≤ L) :
    ∃ v : List Bool, v.length = L ∧ leadingTrues v = k := by
  rcases hk.eq_or_lt with rfl | hlt
  · exact ⟨List.replicate k true, List.length_replicate, leadingTrues_replicate_true k⟩
  · refine ⟨List.replicate k true ++ false :: List.replicate (L - k - 1) false, ?_,
      leadingTrues_replicate_append k _⟩
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega

private lemma nepEval_succ_append (rStep : List Bool × List Bool → List Bool)
    (d L : ℕ) (clk x w_lo w_hi u v rest : List Bool)
    (hu : u.length = L) (hv : v.length = L) :
    nepEval rStep (d + 1) clk x w_lo w_hi L (u ++ (v ++ rest)) =
      let R := (w_lo :: (frames (undelimit (dropDelimited u)) ++ [w_hi])).drop (leadingTrues v)
      if R.tail.isEmpty then true
      else nepEval rStep d clk x (R.headD []) (R.tail.headD []) L rest := by
  have h3 : (u ++ (v ++ rest)).drop (2 * L) = rest := by
    rw [← List.append_assoc]
    refine List.drop_left' ?_
    rw [List.length_append, hu, hv]
    omega
  simp only [nepEval, List.take_left' hu, List.drop_left' hu, List.take_left' hv, h3]

/-- **Soundness of `nepEval`:** if `Alternation true (List.replicate (2 * d) L)` accepts from
an honest configuration `eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, []))` to `w_hi`
(with any clock `clkFn w` that gives exact replay on words `w` of length `2 * d * L`), then `w_hi`
is reachable from `t₀` in some number of `stepOut` steps. -/
private lemma nepEval_sound {d_desc : Desc} {rStep : List Bool × List Bool → List Bool}
    {x : List Bool} {L : ℕ} :
    ∀ (d t₀ : ℕ) (w_hi : List Bool) (clkFn : List Bool → List Bool),
      (∀ w : List Bool, w.length = 2 * d * L → ∀ t : ℕ,
        let c := (stepOut d_desc (x.map eBit))^[t] (init d_desc, [])
        rStep (clkFn w, delimit x ++ eCfgOut c) = eCfgOut (stepOut d_desc (x.map eBit) c)) →
      Alternation true (List.replicate (2 * d) L)
        (fun w => nepEval rStep d (clkFn w) x
          (eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, []))) w_hi L w = true) →
      ∃ t : ℕ, w_hi = eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t] (init d_desc, [])) := by
  intro d
  induction d with
  | zero =>
    intro t₀ w_hi clkFn hstep_ok h
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, nepEval, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h1
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [← h1, hstep_ok [] (by simp) t₀, Function.iterate_succ_apply']⟩
  | succ d ih =>
    intro t₀ w_hi clkFn hstep_ok h
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
      alternation_true_cons] at h
    rcases h with ⟨u, hu, hall⟩
    rw [alternation_false_cons] at hall
    let E := frames (undelimit (dropDelimited u))
    let chain := eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, [])) :: (E ++ [w_hi])
    have hE_le : E.length ≤ L :=
      (length_frames_le _).trans ((length_undelimit_le _).trans
        ((length_dropDelimited_le u).trans hu.le))
    have hlen_chain : chain.length = E.length + 2 := by simp [chain]
    have hwalk : ∀ k (hk : k < chain.length), ∃ t : ℕ,
        chain[k] = eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t] (init d_desc, [])) := by
      intro k hk
      induction k with
      | zero => exact ⟨0, by simp [chain]⟩
      | succ k ihk =>
        obtain ⟨t_k, ht_k⟩ := ihk (by omega)
        obtain ⟨v, hv_len, hv_lead⟩ := exists_leadingTrues_of_le (by omega : k ≤ L)
        have hdrop : chain.drop k = chain[k] :: chain[k + 1] :: chain.drop (k + 2) := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
        obtain ⟨dt, hdt⟩ := ih (t₀ + t_k) chain[k + 1] (fun rest => clkFn (u ++ (v ++ rest)))
          (fun rest hrest => hstep_ok (u ++ (v ++ rest)) (by
            simp only [List.length_append, hu, hv_len, hrest]
            ring))
          ((hall v hv_len).mono fun rest hrest => by
            rw [nepEval_succ_append rStep d L _ _ _ _ u v rest hu hv_len, hv_lead] at hrest
            dsimp only at hrest
            rw [show eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, [])) ::
                (E ++ [w_hi]) = chain from rfl, hdrop] at hrest
            simpa only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, ht_k] using hrest)
        exact ⟨t_k + dt, Nat.add_assoc t₀ t_k dt ▸ hdt⟩
    obtain ⟨t_end, ht_end⟩ := hwalk (E.length + 1) (by omega)
    exact ⟨t_end, by simpa [chain] using ht_end⟩

/-- **Completeness of `nepEval`:** if every intermediate configuration in `[t_lo, t_hi]` has
encoded length `≤ B_cfg`, `t_lo ≤ t_hi ≤ t_lo + m ^ d` (`m ≥ 1`), and
`2 * (m * (2 * B_cfg + 1)) + 2 * B_cfg + 2 ≤ L`, then `Alternation true (List.replicate (2 * d) L)`
accepts and places `eCfgOut ...^[t_hi]` in `undelimit (w.take L)` whenever `0 < d`. -/
private lemma nepEval_complete {d_desc : Desc} {rStep : List Bool × List Bool → List Bool}
    {x : List Bool} {L m B_cfg : ℕ} (hm : 1 ≤ m)
    (hcfg_bd : ∀ t : ℕ,
      (eCfgOut ((stepOut d_desc (x.map eBit))^[t] (init d_desc, []))).length ≤ B_cfg)
    (hL_ge : 2 * (m * (2 * B_cfg + 1)) + 2 * B_cfg + 2 ≤ L) :
    ∀ (d t_lo t_hi : ℕ) (clkFn : List Bool → List Bool),
      (∀ w : List Bool, w.length = 2 * d * L → ∀ t : ℕ,
        let c := (stepOut d_desc (x.map eBit))^[t] (init d_desc, [])
        rStep (clkFn w, delimit x ++ eCfgOut c) = eCfgOut (stepOut d_desc (x.map eBit) c)) →
      t_lo ≤ t_hi → t_hi - t_lo ≤ m ^ d →
      Alternation true (List.replicate (2 * d) L)
        (fun w =>
          (d = 0 ∨ undelimit (w.take L) =
            eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))) ∧
          nepEval rStep d (clkFn w) x
            (eCfgOut ((stepOut d_desc (x.map eBit))^[t_lo] (init d_desc, [])))
            (eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))) L w = true) := by
  intro d
  induction d with
  | zero =>
    intro t_lo t_hi clkFn hstep_ok hle hdiff
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, nepEval, Bool.or_eq_true,
      decide_eq_true_eq, true_or, true_and, pow_zero] at hdiff ⊢
    rcases (show t_hi = t_lo ∨ t_hi = t_lo + 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [hstep_ok [] (by simp) t_lo, Function.iterate_succ_apply'])
  | succ d ih =>
    intro t_lo t_hi clkFn hstep_ok hle hdiff
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
      alternation_true_cons]
    let δ : ℕ := (t_hi - t_lo + m - 1) / m
    let ts (j : ℕ) : ℕ := min t_hi (t_lo + j * δ)
    let f (j : ℕ) : List Bool := eCfgOut ((stepOut d_desc (x.map eBit))^[ts j] (init d_desc, []))
    let ws : List (List Bool) := (List.range (m - 1)).map fun j => f (j + 1)
    let E_bits : List Bool := encList encBits ws
    have hδ_le : δ ≤ m ^ d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < m), ← pow_succ']
      omega
    have hmδ_ge : t_hi - t_lo ≤ m * δ := by
      have := Nat.div_add_mod (t_hi - t_lo + m - 1) m
      have := Nat.mod_lt (t_hi - t_lo + m - 1) (by omega : 0 < m)
      dsimp only [δ]
      omega
    have hchain_eq : eCfgOut ((stepOut d_desc (x.map eBit))^[t_lo] (init d_desc, [])) ::
        (ws ++ [eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))]) =
        (List.range (m + 1)).map f := by
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, show m = (m - 1) + 1 by omega,
        List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
        List.map_map]
      simp only [ws, f, ts, zero_mul, add_zero, Nat.min_eq_right hle, Nat.succ_eq_add_one,
        show m - 1 + 1 = m by omega, Nat.min_eq_left (by omega : t_hi ≤ t_lo + m * δ),
        Function.comp_def]
    have hE_len : E_bits.length ≤ m * (2 * B_cfg + 1) := by
      have h1 := length_encList_le encBits ws (b := B_cfg) fun _ hw => by
        rcases List.mem_map.mp hw with ⟨_, -, rfl⟩
        exact hcfg_bd _
      simp only [ws, List.length_map, List.length_range] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    let w_hi := eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))
    have hw_hi_len : w_hi.length ≤ B_cfg := hcfg_bd t_hi
    let u : List Bool := delimit w_hi ++ (delimit E_bits ++
      List.replicate (L - (2 * w_hi.length + 1 + (2 * E_bits.length + 1))) false)
    have hu_len : u.length = L := by enc_len [u]
    have hframes_u : frames (undelimit (dropDelimited u)) = ws := by
      rw [show dropDelimited u = delimit E_bits ++ _ from dropDelimited_delimit_append _ _,
        undelimit_delimit_append, frames_encList]
      exact (List.map_congr_left fun _ _ => encBits_apply _).trans (List.map_id ws)
    refine ⟨u, hu_len, ?_⟩
    rw [alternation_false_cons]
    intro v hv_len
    set i := leadingTrues v
    simp only [List.take_left' hu_len, show undelimit u = w_hi from undelimit_delimit_append _ _,
      nepEval_succ_append rStep d L _ _ _ _ u v _ hu_len hv_len, hframes_u,
      Nat.succ_ne_zero, false_or, true_and, w_hi, hchain_eq]
    by_cases him : i < m
    · have hts : ts i ≤ ts (i + 1) ∧ ts (i + 1) - ts i ≤ m ^ d := by
        dsimp only [ts]
        rw [Nat.add_mul, one_mul]
        generalize i * δ = a
        refine ⟨min_le_min_left _ (Nat.add_le_add_left (Nat.le_add_right a δ) t_lo),
          le_trans ?_ hδ_le⟩
        generalize δ = d'
        omega
      have hR_eq : ((List.range (m + 1)).map f).drop i =
          f i :: f (i + 1) :: ((List.range (m + 1)).map f).drop (i + 2) := by
        have hlen : ((List.range (m + 1)).map f).length = m + 1 := by simp
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
        simp
      simp only [show leadingTrues v = i from rfl, hR_eq, List.tail_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      exact (ih (ts i) (ts (i + 1)) (fun rest => clkFn (u ++ (v ++ rest)))
        (fun rest hrest => hstep_ok (u ++ (v ++ rest)) (by
          simp only [List.length_append, hu_len, hv_len, hrest]
          ring)) hts.1 hts.2).mono fun _ h => h.2
    · exact (alternation_const.mpr trivial).mono fun _ _ => by
        simp [show m ≤ leadingTrues v by omega]

/-- Top-level `Σ_{2(D+1)} TIME(id)` verifier for `TISP_subset_SigmaKTIME_linear_of_rpow`. -/
private def nepTopVerifier (rStep : List Bool × List Bool → List Bool)
    (D k_clk : ℕ) (w₀ accBits : List Bool) (p : List Bool × List Bool) : Bool :=
  let L := p.2.length / (2 * (D + 1))
  let w_fin := undelimit (p.2.take L)
  let clk := repeatPow2 k_clk (true :: (p.1 ++ p.2))
  decide (dropDelimited w_fin = accBits) && nepEval rStep (D + 1) clk p.1 w₀ w_fin L p.2

/-- Top-level linear-time verifier complexity for `TISP_subset_SigmaKTIME_linear_of_rpow`. -/
private lemma nepTopVerifier_inO (rStep : List Bool × List Bool → List Bool)
    (hrStep : ComputableInOWithOutput rStep (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length))
    (D k_clk : ℕ) (w₀ accBits : List Bool) :
    ComputableInOWithOutput (nepTopVerifier rStep D k_clk w₀ accBits)
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) := by
  have hx := ComputableInOWithOutput.fst encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  have hL := (ComputableInOWithOutput.bitsLengthDivConst
    (by omega : 0 < 2 * (D + 1))).comp_linear hw
  have hw_fin := (hw.bitsTake' hL).undelimit'
  have hclk := (ComputableInOWithOutput.repeatPow2 k_clk).comp_linear
    ((ComputableInOWithOutput.const [true]).bitsAppend' (hx.bitsAppend' hw))
  exact ((bitsEq.comp_linear (hw_fin.dropDelimited'.prod (.const accBits))).and'
    ((nepEval_inO rStep hrStep (D + 1)).comp_linear
      (encNepEvalInput_mk_inO hclk hx (.const w₀) hw_fin hL hw))).mono 32
    (fun _ => by omega) (fun _ => by omega)

/-- Top-level soundness of `nepTopVerifier`. -/
private lemma nepTopVerifier_sound (d : Desc) (rStep : List Bool × List Bool → List Bool)
    (D k_clk : ℕ) (x : List Bool) (L : ℕ)
    (hrStep_hon : ∀ w, w.length = 2 * (D + 1) * L → ∀ t,
      let c := (stepOut d (x.map eBit))^[t] (init d, [])
      rStep (repeatPow2 k_clk (true :: (x ++ w)), delimit x ++ eCfgOut c) =
        eCfgOut (stepOut d (x.map eBit) c))
    (hAlt : Alternation true (List.replicate (2 * (D + 1)) L)
      (fun w => nepTopVerifier rStep D k_clk (eCfgOut (init d, []))
        (encList encUnary [eBit true]) (x, w) = true)) :
    ∃ t_end : ℕ, ((stepOut d (x.map eBit))^[t_end] (init d, [])).2 = [eBit true] := by
  rw [show 2 * (D + 1) = (2 * D + 1) + 1 by omega, List.replicate_succ,
    alternation_true_cons] at hAlt
  rcases hAlt with ⟨u₀, hu₀, htail⟩
  set w_fin := undelimit u₀
  have hsplit : Alternation false (List.replicate (2 * D + 1) L) (fun t =>
      dropDelimited w_fin = encList encUnary [eBit true] ∧
      nepEval rStep (D + 1) (repeatPow2 k_clk (true :: (x ++ (u₀ ++ t)))) x
        (eCfgOut (init d, [])) w_fin L (u₀ ++ t) = true) :=
    htail.mono_of_length fun t ht h => by
      have hdiv : (u₀ ++ t).length / (2 * (D + 1)) = L := by
        rw [List.length_append, hu₀,
          show t.length = (2 * D + 1) * L by simpa only [List.sum_replicate, smul_eq_mul] using ht,
          show L + (2 * D + 1) * L = 2 * (D + 1) * L by ring]
        exact Nat.mul_div_cancel_left L (by omega)
      simpa only [nepTopVerifier, hdiv, List.take_left' hu₀, Bool.and_eq_true,
        decide_eq_true_eq] using h
  obtain ⟨t_end, ht_end⟩ := nepEval_sound (D + 1) 0 w_fin
    (fun w => repeatPow2 k_clk (true :: (x ++ w))) hrStep_hon <| by
      rw [show 2 * (D + 1) = (2 * D + 1) + 1 by omega, List.replicate_succ, alternation_true_cons]
      exact ⟨u₀, hu₀, hsplit.mono fun _ h => h.2⟩
  refine ⟨t_end, (encList encUnary).injective ?_⟩
  simpa only [ht_end, zero_add, eCfgOut, encProd_apply, dropDelimited_delimit_append] using
    alternation_const.mp (hsplit.mono fun _ h => h.1)

private lemma nep_branching_bounds {t s : ℕ → ℕ} {C k r q cM K_cfg : ℕ}
    (hrq : r < q) (ht : ∀ n, t n ≤ C * (n + 1) ^ k) (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r) :
    let m_fn (n : ℕ) : ℕ := Nat.nthRoot (2 * q) ((n + 1) ^ (q - r)) + 1
    let D : ℕ := 2 * q * k + 2 * q + 1
    (∃ C_mB : ℕ, ∀ n : ℕ,
      m_fn n * (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ≤ C_mB * (n + 1)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, cM * (t n + 1) ≤ (m_fn n) ^ (D + 1)) := by
  intro m_fn D
  have h2q : 0 < 2 * q := by omega
  obtain ⟨C_sz, hC_sz⟩ := exists_pow_length_encNat_le (2 * q)
  constructor
  · let C_s2 := (2 * (K_cfg * (cM + 2) + 2)) ^ (2 * q) * (C ^ 2 + C_sz)
    refine ⟨2 ^ (2 * q) * C_s2 + 1, fun n => le_of_pow_le_mul_pow h2q ?_⟩
    have h1 : K_cfg * (cM * (s n + 1) + n.size + 2) + 1 ≤
        (K_cfg * (cM + 2) + 2) * (s n + (n.size + 1)) := by
      have : cM * (s n + 1) + n.size + 2 ≤ (cM + 2) * (s n + (n.size + 1)) := by nlinarith
      nlinarith
    have hsn : s n ^ (2 * q) ≤ C ^ 2 * (n + 1) ^ (2 * r + 1) := by
      calc s n ^ (2 * q) = (s n ^ q) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ (C * (n + 1) ^ r) ^ 2 := Nat.pow_le_pow_left (hs n) 2
        _ = C ^ 2 * (n + 1) ^ (2 * r) := by rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
        _ ≤ C ^ 2 * (n + 1) ^ (2 * r + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _))
    have hnsz : (n.size + 1) ^ (2 * q) ≤ C_sz * (n + 1) ^ (2 * r + 1) :=
      (length_encNat_eq_size n ▸ hC_sz n).trans (Nat.mul_le_mul_left C_sz
        ((pow_one (n + 1)).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))))
    rw [mul_pow]
    calc (m_fn n) ^ (2 * q) * (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ^ (2 * q)
        ≤ (2 ^ (2 * q) * (n + 1) ^ (q - r)) *
            ((K_cfg * (cM + 2) + 2) * (s n + (n.size + 1))) ^ (2 * q) :=
          Nat.mul_le_mul (Nat.nthRoot_add_one_pow_le (Nat.pow_pos (Nat.succ_pos n))) (by gcongr)
      _ ≤ (2 ^ (2 * q) * (n + 1) ^ (q - r)) *
            ((K_cfg * (cM + 2) + 2) ^ (2 * q) * (2 ^ (2 * q) *
              (C ^ 2 * (n + 1) ^ (2 * r + 1) + C_sz * (n + 1) ^ (2 * r + 1)))) := by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ <|
            (add_pow_le_two_pow_mul _ _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add hsn hnsz))
      _ = 2 ^ (2 * q) * C_s2 * (n + 1) ^ ((q - r) + (2 * r + 1)) := by
          dsimp only [C_s2]
          rw [pow_add, mul_pow]
          ring
      _ ≤ 2 ^ (2 * q) * C_s2 * (n + 1) ^ (2 * q) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  · refine ⟨cM * (C + 1) + 1, fun n hn => (Nat.pow_le_pow_iff_left h2q.ne').mp ?_⟩
    have hT_le : cM * (t n + 1) ≤ (n + 1) ^ (k + 1) := by
      rw [pow_succ']
      nlinarith [ht n, Nat.one_le_pow k (n + 1) (Nat.succ_pos n)]
    calc (cM * (t n + 1)) ^ (2 * q)
        ≤ ((n + 1) ^ (k + 1)) ^ (2 * q) := by gcongr
      _ ≤ (n + 1) ^ ((q - r) * (D + 1)) := by
          rw [← pow_mul, Nat.mul_comm]
          exact Nat.pow_le_pow_right (Nat.succ_pos n) <|
            (show 2 * q * (k + 1) ≤ (2 * q * k + 2 * q + 1) + 1 by nlinarith).trans
              (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ q - r))
      _ ≤ ((m_fn n) ^ (2 * q)) ^ (D + 1) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one h2q.ne' _).le _
      _ = ((m_fn n) ^ (D + 1)) ^ (2 * q) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private lemma nep_rStep_honest_eq {d : Desc} {k_s c_step D L : ℕ} {Q_s : Type}
    {M_step : MultiTapeTM k_s Bool Q_s}
    (hM_step : ∀ p : List Bool × (SCfg × List ℕ),
      M_step.ComputesInTimeAndSpace (encProd encBits eCfgOut p)
        (eCfgOut (lookStep d fastInputSymbol p.1 p.2))
        (c_step * ((encProd encBits eCfgOut p).length +
          lookStepTime d fastInputSymbol (fun q => (encProd encBits encNat q).length)
            (fun q => (encProd encBits encNat q).length) p + 1))
        (c_step * ((encProd encBits eCfgOut p).length +
          lookStepTime d fastInputSymbol (fun q => (encProd encBits encNat q).length)
            (fun q => (encProd encBits encNat q).length) p + 1)))
    {x w : List Bool} (hw_len : w.length = 2 * (D + 1) * L) {t_idx : ℕ}
    (hl : (eCfgOut ((stepOut d (x.map eBit))^[t_idx] (init d, []))).length ≤ L)
    (ht_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).1.workTapes.length ≤ descLen d)
    (hp_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).1.inputPos ≤ x.length + 1)
    (ho_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).2.length ≤ 1) :
    let K_step := (2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100
    let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
    (MultiTapePTM.ofDeterministic M_step).runClosedCoins
        (repeatPow2 (c_step * K_step) (true :: (x ++ w))) (delimit x ++ eCfgOut c) =
      eCfgOut (stepOut d (x.map eBit) c) := by
  intro K_step
  set c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
  have hpos_sq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ 8 * (x.length + 2) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (length_encNat_mono hp_w) 1) 2).trans
      (length_encNat_eq_size _ ▸ size_succ_sq_le_linear (x.length + 1))
  have hcfg_le : (eCfg c.1).length ≤ L := by enc_len [eCfgOut] at hl ⊢
  have hwtime := wTime_le_of_tapes_add_table_le d c.1 (fastInputSymbol (x, c.1.inputPos))
    (fastInputSymbol_eq x c.1.inputPos ▸ length_eSym_inputSymbol_le x c.1.inputPos)
    (K := 2 * descLen d + 1) (by linarith [table_le d])
  have hpair_pos : (encProd encBits encNat (x, c.1.inputPos)).length ≤ 3 * x.length + 3 := by
    have : (encNat c.1.inputPos).length ≤ x.length + 1 :=
      (length_encNat_eq_size _ ▸ Nat.size_le.mpr Nat.lt_two_pow_self).trans hp_w
    enc_len
  have hpair_xc : (encProd encBits eCfgOut (x, c)).length ≤ 2 * x.length + 1 + L := by
    enc_len at hl ⊢
  set stepT := (encProd encBits eCfgOut (x, c)).length + lookStepTime d fastInputSymbol
    (fun p => (encProd encBits encNat p).length) (fun p => (encProd encBits encNat p).length)
    (x, c) + 1
  have htot_lt : stepT ≤ K_step * (x.length + w.length + 1) := by
    have hA : 4 * descLen d + 2 * (eCfg c.1).length + 12 ≤
        (4 * descLen d + 20) * (x.length + w.length + 1) := by nlinarith
    have hC : K_step * (x.length + w.length + 1) =
        (2 * descLen d + 1) * (descLen d + 1) * ((4 * descLen d + 20) *
          (x.length + w.length + 1)) + 100 * (x.length + w.length + 1) := by
      dsimp only [K_step]
      ring
    dsimp only [stepT, lookStepTime]
    linarith [hwtime, hpos_sq, hpair_pos, hpair_xc,
      Nat.mul_le_mul_left ((2 * descLen d + 1) * (descLen d + 1)) hA, hC,
      hw_len ▸ Nat.le_mul_of_pos_left L (by omega : 0 < 2 * (D + 1)), ho_w]
  have hclk_ge : c_step * stepT ≤ (repeatPow2 (c_step * K_step) (true :: (x ++ w))).length := by
    rw [length_repeatPow2, List.length_cons, List.length_append]
    calc c_step * stepT ≤ c_step * (K_step * (x.length + w.length + 1)) :=
          Nat.mul_le_mul_left _ htot_lt
      _ = (c_step * K_step) * (x.length + w.length + 1) := (Nat.mul_assoc ..).symm
      _ ≤ 2 ^ (c_step * K_step) * (x.length + w.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c_step * K_step)).le
  dsimp only
  rw [← lookStep_eq_stepOut d fastInputSymbol (fastInputSymbol_eq x c.1.inputPos)]
  simpa only [MultiTapePTM.runClosedCoins_ofDeterministic, encProd_apply, encBits_apply] using
    ((hM_step (x, c)).runFrom_of_le hclk_ge).2

/-- **Nepomnjascii's theorem (rational-exponent form):**
if `t n ≤ C * (n + 1) ^ k` and `s n ^ q ≤ C * (n + 1) ^ r` with `r < q`, then
`TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id`
([Nepomnjascii1970]; [FortnowVanMelkebeek2000]). -/
theorem TISP_subset_SigmaKTIME_linear_of_rpow {t s : ℕ → ℕ} {C k r q : ℕ}
    (hrq : r < q)
    (ht : ∀ n, t n ≤ C * (n + 1) ^ k)
    (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r) :
    TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id := by
  intro A hA
  obtain ⟨cM, ⟨numTapes, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit M
  let D : ℕ := 2 * q * k + 2 * q + 1
  obtain ⟨c_step, ⟨k_s, Q_s, _, M_step, hM_step⟩, -⟩ :=
    lookStep_inO d fastInputSymbol fastInputSymbol_inO
  let rStep : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic M_step).runClosedCoins p.1 p.2
  let k_clk : ℕ := c_step * ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100)
  let K_cfg : ℕ := 26 * descLen d + 84
  let m_fn (n : ℕ) : ℕ := Nat.nthRoot (2 * q) ((n + 1) ^ (q - r)) + 1
  let B_fn (n : ℕ) : ℕ := K_cfg * (cM * (s n + 1) + n.size + 2)
  obtain ⟨⟨C_mB, hC_mB⟩, ⟨N₀, hN₀⟩⟩ := nep_branching_bounds (cM := cM) (K_cfg := K_cfg) hrq ht hs
  let c_nep : ℕ := 16 * C_mB + 32 +
    (Finset.range N₀).sup fun n => 2 * ((cM * (t n + 1) + 1) * (2 * B_fn n + 1)) + 2 * B_fn n + 8
  refine (mem_SigmaKTIME_iff (by omega)).mpr
    ⟨nepTopVerifier rStep D k_clk (eCfgOut (init d, [])) (encList encUnary [eBit true]), c_nep,
      nepTopVerifier_inO rStep (MultiTapePTM.computableInDegree_runClosedCoins _).inO_one D k_clk
        _ _, fun x L hL => ?_⟩
  simp only [encBits_apply, id_eq] at hL
  have hcfg_hon (t_idx : ℕ) :
      let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
      (eCfgOut c).length ≤ B_fn x.length ∧
        c.1.workTapes.length ≤ descLen d ∧ c.1.inputPos ≤ x.length + 1 ∧ c.2.length ≤ 1 := by
    simpa only [length_encNat_eq_size, encBits_apply, encBool_apply, B_fn, K_cfg, d] using
      honest_cfg_bounds eS M (hM x) t_idx
  have hL_cm : 16 * C_mB * (x.length + 1) + 32 ≤ L := by
    nlinarith [show 16 * C_mB + 32 ≤ c_nep from Nat.le_add_right _ _]
  have hBm : m_fn x.length * (B_fn x.length + 1) ≤ C_mB * (x.length + 1) := hC_mB x.length
  have hm_pos : 1 ≤ m_fn x.length := Nat.succ_pos _
  have hB_le_L : B_fn x.length ≤ L := by nlinarith
  have hrStep_hon (w : List Bool) (hw_len : w.length = 2 * (D + 1) * L) (t_idx : ℕ) :
      let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
      rStep (repeatPow2 k_clk (true :: (x ++ w)), delimit x ++ eCfgOut c) =
        eCfgOut (stepOut d (x.map eBit) c) :=
    nep_rStep_honest_eq hM_step hw_len ((hcfg_hon t_idx).1.trans hB_le_L)
      (hcfg_hon t_idx).2.1 (hcfg_hon t_idx).2.2.1 (hcfg_hon t_idx).2.2.2
  constructor
  · intro hx
    set T_x := cM * (t x.length + 1)
    obtain ⟨m_use, hm_use1, hm_use_T, hL_use⟩ : ∃ m_use,
        1 ≤ m_use ∧ T_x ≤ m_use ^ (D + 1) ∧
        2 * (m_use * (2 * B_fn x.length + 1)) + 2 * B_fn x.length + 2 ≤ L := by
      by_cases hge : N₀ ≤ x.length
      · exact ⟨m_fn x.length, hm_pos, hN₀ x.length hge, by nlinarith⟩
      · have hsup := Finset.le_sup (f := fun n =>
            2 * ((cM * (t n + 1) + 1) * (2 * B_fn n + 1)) + 2 * B_fn n + 8)
          (Finset.mem_range.mpr (by omega : x.length < N₀))
        have hcle : c_nep ≤ L := (Nat.le_add_left c_nep _).trans hL
        refine ⟨T_x + 1, Nat.succ_pos _,
          (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero D) _), ?_⟩
        dsimp only [c_nep, T_x] at hcle ⊢
        omega
    have hacc : ((stepOut d (x.map eBit))^[T_x] (init d, [])).2 = [eBit true] := by
      have hout : ((stepOut d (x.map eBit))^[T_x] (init d, [])).2 =
          (M.runFrom (M.initCfg x) T_x).output.map eBit :=
        congrArg Prod.fst (simulate_desc eS eBit M x T_x)
      have hMx := hM x
      simp only [encBits_apply] at hMx
      rw [hout, (hMx.runFrom_of_le le_rfl).2]
      simp [indicator, hx]
    refine (nepEval_complete hm_use1 (fun t => (hcfg_hon t).1) hL_use (D + 1) 0 T_x
      (fun w => repeatPow2 k_clk (true :: (x ++ w))) hrStep_hon (Nat.zero_le T_x)
      (Nat.sub_zero T_x ▸ hm_use_T)).mono_of_length fun w hw ⟨hfin, heval⟩ => ?_
    have hdiv : w.length / (2 * (D + 1)) = L :=
      (show w.length = 2 * (D + 1) * L by simpa only [List.sum_replicate, smul_eq_mul] using hw) ▸
        Nat.mul_div_cancel_left L (by omega)
    have hacc_fin : dropDelimited (eCfgOut ((stepOut d (x.map eBit))^[T_x] (init d, []))) =
        encList encUnary [eBit true] := by
      simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append, hacc]
    simpa only [nepTopVerifier, hdiv, hfin.resolve_left (by omega), hacc_fin, decide_true,
      Bool.true_and, Function.iterate_zero_apply] using heval
  · intro hAlt
    obtain ⟨t_end, hout_eq⟩ := nepTopVerifier_sound d rStep D k_clk x L hrStep_hon hAlt
    obtain ⟨_, hr_tail⟩ : [eBit true] <+: [eBit (indicator A x)] := by
      simpa only [encBits_apply, encBool_apply,
        show (M.runFrom (M.initCfg x) t_end).output.map eBit = [eBit true] from
          (congrArg Prod.fst (simulate_desc eS eBit M x t_end)).symm.trans hout_eq,
        List.map_cons, List.map_nil] using
        (ComputesInTimeAndSpace.output_runFrom_prefix (hM x) t_end).map eBit
    by_contra hnot
    simpa [indicator, hnot] using (eBit.injective (List.cons.inj hr_tail).1).symm

/-- **Nepomnjascii's theorem (`TISP((n + 1) ^ k, ⌊n ^ (1 - ε)⌋₊) ⊆ Σ_c TIME(n)`):**
for every `k : ℕ` and real `ε > 0`, there exists a constant `c : ℕ` such that
`TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id`
([Nepomnjascii1970]; [FortnowVanMelkebeek2000]). -/
theorem TISP_subset_SigmaKTIME_linear_of_sublinear_space (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ,
      TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆
        SigmaKTIME c encBits id := by
  obtain ⟨q, hqR⟩ := exists_nat_gt (1 / ε)
  have hq_pos : 0 < q := by exact_mod_cast (one_div_pos.mpr hε).trans hqR
  have hexp_le : (1 - ε) * (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
    nlinarith [(div_lt_iff₀ hε).mp hqR]
  exact ⟨2 * (2 * q * k + 2 * q + 2),
    TISP_subset_SigmaKTIME_linear_of_rpow (C := 1) (k := k) (r := q - 1) (q := q)
      (by omega) (fun _ => by simp)
      (fun n => by simpa only [one_mul] using floor_rpow_pow_le_succ_pow hexp_le n)⟩

/-- **Nepomnjascii's theorem into native alternating linear time (`ATIME`):**
for every `k : ℕ` and real `ε > 0`,
`TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ ATIME encBits id`. -/
theorem TISP_subset_ATIME_linear_of_sublinear_space (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ ATIME encBits id :=
  let ⟨_, hsub⟩ := TISP_subset_SigmaKTIME_linear_of_sublinear_space k hε
  hsub.trans SigmaKTIME_id_subset_ATIME

end Cslib.Complexity
