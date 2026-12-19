/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix

/-!
# Run combinators and the `O(log n)` `FindMax` length-discovery prefix

Deterministic and coin-guessing run combinators (`Cslib.Complexity.DetRun`,
`Cslib.Complexity.DetExRun`, `Cslib.Complexity.GuessRun`) for `RandomAccessAltMachine`, together
with the shared `O(log n)` `FindMax` input-length discovery prefix (`Cslib.Complexity.FindMaxSt`,
`Cslib.Complexity.FindMaxSpec`, `Cslib.Complexity.findMax_short`,
`Cslib.Complexity.findMax_prefix`) used to compute `|w| - 1` on a target work tape.

## Main definitions

* `Cslib.Complexity.DetRun`, `Cslib.Complexity.DetExRun`: deterministic single-mode run phases.
* `Cslib.Complexity.GuessRun`: `W`-bit coin-guessing blocks with zero alternations.
* `Cslib.Complexity.FindMaxSt`, `Cslib.Complexity.findMaxAction`, `Cslib.Complexity.FindMaxSpec`,
  `Cslib.Complexity.findMaxExitCfg`: `O(log n)` doubling + binary-search prefix for `|w| - 1`.

## Main results

* `Cslib.Complexity.DetRun.iterate_sum`, `DetRun.iterate`, `DetRun.iterate_down`,
  `DetRun.finish_halt`, `DetRun.seq_spec`: composition and iteration of deterministic runs.
* `Cslib.Complexity.GuessRun.of_spec`, `GuessRun.seq_spec`: construction and composition of
  guessing runs.
* `Cslib.Complexity.findMax_short`, `Cslib.Complexity.findMax_prefix`: exact correctness and
  `6 * Nat.size (|w| - 1) + 4` step bound for any `FindMaxSpec` machine.
-/

public section

open Cslib Cslib.BitString
open scoped BigOperators

namespace Cslib.Complexity

open RandomAccessAltMachine (stepCoins_of_halted stepCoins_append altCount_append
  altCount_of_halted acceptsWithin_mono acceptsWithin_of_halted_stepCoins
  acceptsWithin_iff_of_halted stepCoins_altCount_extend acceptsWithin_of_accept
  not_acceptsWithin_of_reject)

/-! ### Deterministic and coin-guessing run combinators -/

section Runs

variable {k : ℕ} {State : Type}

/-- A deterministic (coin-independent) `n`-step phase whose intermediate states share a fixed
non-halting mode (`isUniv = false` existential, `isUniv = true` universal). -/
@[expose] def DetRun (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  (∀ bs : List Bool, bs.length = n →
    M.stepCoins input bs c₁ = c₂ ∧
    M.altCount input bs c₁ ≤
      if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) ∧
  (∀ rem, M.AcceptsWithin input (n + rem) c₁ ↔ M.AcceptsWithin input rem c₂)

/-- Deterministic existential-mode `DetRun` (`isUniv = false`). -/
abbrev DetExRun (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  DetRun false M input n c₁ c₂

/-- Zero-step reflexive deterministic run. -/
theorem DetRun.rfl (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (c : RandomAccessAltCfg k State) : DetRun isUniv M input 0 c c :=
  ⟨fun bs hbs => by
    obtain rfl := List.length_eq_zero_iff.mp hbs
    simp only [RandomAccessAltMachine.stepCoins_nil, RandomAccessAltMachine.altCount_nil,
      Nat.zero_le, and_self],
   fun _ => by simp only [zero_add]⟩

/-- Single-step deterministic run from a non-halting state matching `isUniv`. -/
theorem DetRun.single (isUniv : Bool) (M : RandomAccessAltMachine k State) (input : List Bool)
    {c₁ c₂ : RandomAccessAltCfg k State}
    (hk : M.kind c₁.state = if isUniv then .universal else .existential)
    (hnext : ∀ b, M.next input b c₁ = c₂) : DetRun isUniv M input 1 c₁ c₂ := by
  refine ⟨fun bs hbs => ?_, fun rem => by
    rw [Nat.add_comm 1 rem, RandomAccessAltMachine.AcceptsWithin, hk]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hnext, exists_const, forall_const]⟩
  rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
  · simp only [List.length_nil] at hbs; omega
  · simp only [RandomAccessAltMachine.stepCoins_cons, RandomAccessAltMachine.stepCoins_nil,
      RandomAccessAltMachine.altCount_cons, RandomAccessAltMachine.altCount_nil,
      hnext b, Nat.add_zero, true_and]
    cases isUniv <;> cases hq₂ : M.kind c₂.state <;>
      simp only [RandomAccessAltMachine.altStep, hk, hq₂, Bool.false_eq_true, ↓reduceIte,
        eq_self, reduceCtorEq, le_rfl]
  · simp only [List.length_cons] at hbs; omega

/-- Sequential composition of two deterministic runs at an intermediate state of mode `isUniv`. -/
theorem DetRun.trans {isUniv : Bool} {M : RandomAccessAltMachine k State}
    {input : List Bool} {n₁ n₂ : ℕ} {c₁ c₂ c₃ : RandomAccessAltCfg k State}
    (h₁ : DetRun isUniv M input n₁ c₁ c₂) (h₂ : DetRun isUniv M input n₂ c₂ c₃)
    (hk₂ : M.kind c₂.state = if isUniv then .universal else .existential) :
    DetRun isUniv M input (n₁ + n₂) c₁ c₃ := by
  refine ⟨fun bs hbs => ?_, fun rem => by rw [Nat.add_assoc, h₁.2, h₂.2]⟩
  obtain ⟨hs₁, ha₁⟩ := h₁.1 (bs.take n₁) (by simp only [List.length_take]; omega)
  obtain ⟨hs₂, ha₂⟩ := h₂.1 (bs.drop n₁) (by simp only [List.length_drop]; omega)
  have ha₁0 : M.altCount input (bs.take n₁) c₁ = 0 := by
    rw [hk₂] at ha₁
    cases isUniv <;>
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Nat.le_zero] at ha₁ <;> exact ha₁
  rw [← List.take_append_drop n₁ bs, stepCoins_append, hs₁, hs₂, altCount_append, hs₁, ha₁0,
    zero_add]
  exact ⟨_root_.rfl, ha₂⟩

/-- Variable-stride iteration of deterministic runs over `Finset.range r`. -/
theorem DetRun.iterate_sum (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ → ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input (stride i) (cfg i) (cfg (i + 1))) :
    DetRun isUniv M input (∑ i ∈ Finset.range r, stride i) (cfg 0) (cfg r) := by
  induction r with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using DetRun.rfl isUniv M input (cfg 0)
  | succ r ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).trans
      (hstep r (Nat.lt_succ_self r)) (hk r (Nat.lt_succ_self r))

/-- Fixed-stride forward iteration of deterministic runs (`stride * r` steps). -/
theorem DetRun.iterate (isUniv : Bool) (M : RandomAccessAltMachine k State) (input : List Bool)
    (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg i) (cfg (i + 1))) :
    DetRun isUniv M input (stride * r) (cfg 0) (cfg r) := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm] using
    DetRun.iterate_sum isUniv M input (fun _ => stride) cfg r hk hstep

/-- Unit-stride forward iteration of deterministic runs directly from single-step equations. -/
theorem DetRun.iterate_one (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, ∀ b, M.next input b (cfg i) = cfg (i + 1)) :
    DetRun isUniv M input r (cfg 0) (cfg r) := by
  simpa only [Nat.one_mul] using
    DetRun.iterate isUniv M input 1 cfg r hk fun i hi =>
      DetRun.single isUniv M input (hk i hi) (hstep i hi)

/-- Fixed-stride backward iteration of deterministic runs from `cfg r` down to `cfg 0`. -/
theorem DetRun.iterate_down (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg (i + 1)) (cfg i)) :
    DetRun isUniv M input (stride * r) (cfg r) (cfg 0) := by
  simpa only [Nat.sub_zero, Nat.sub_self] using
    DetRun.iterate isUniv M input stride (fun i => cfg (r - i)) r
      (fun i hi => by rw [show r - i = (r - 1 - i) + 1 by omega]; exact hk (r - 1 - i) (by omega))
      (fun i hi => by
        rw [show r - i = (r - 1 - i) + 1 by omega, show r - (i + 1) = r - 1 - i by omega]
        exact hstep (r - 1 - i) (by omega))

/-- Unit-stride backward iteration of deterministic runs directly from single-step equations. -/
theorem DetRun.iterate_down_one (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, ∀ b, M.next input b (cfg (i + 1)) = cfg i) :
    DetRun isUniv M input r (cfg r) (cfg 0) := by
  simpa only [Nat.one_mul] using
    DetRun.iterate_down isUniv M input 1 cfg r hk fun i hi =>
      DetRun.single isUniv M input (hk i hi) (hstep i hi)

/-- Halted deterministic run deciding `P` within `T` steps. -/
theorem DetRun.finish_halt {isUniv : Bool} {M : RandomAccessAltMachine k State}
    {w : List Bool} {S T : ℕ} {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hST : S ≤ T)
    (hhalt : M.IsHalted c₂.state) (hk : M.kind c₂.state = .accept ↔ P) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ 0) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨stepCoins_altCount_extend M w hST fun coins hlen => ?_, ?_⟩
  · obtain ⟨hs, ha⟩ := hdr.1 coins hlen
    refine ⟨hs ▸ hhalt, ?_⟩
    cases isUniv <;> rcases hhalt with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at ha <;> exact ha
  · rw [show T = S + (T - S) by omega, hdr.2]
    rcases hhalt with h | h
    · exact ⟨fun _ => hk.mp h, fun _ => acceptsWithin_of_accept M w _ h⟩
    · exact ⟨fun ha => absurd ha (not_acceptsWithin_of_reject M w _ h),
        fun hp => by have ha := hk.mpr hp; rw [h] at ha; cases ha⟩

/-- Halted deterministic run deciding a Boolean result `res` within `T` steps and any `alt` budget.
-/
theorem DetRun.finish_decide {isUniv : Bool} {M : RandomAccessAltMachine k State}
    {w : List Bool} {S T alt : ℕ} {c₁ c₂ : RandomAccessAltCfg k State}
    (res : Bool) (hST : S ≤ T) (hdr : DetRun isUniv M w S c₁ c₂)
    (hkind : M.kind c₂.state = if res then .accept else .reject) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ alt) ∧
    (M.AcceptsWithin w T c₁ ↔ res = true) := by
  have hf := hdr.finish_halt (P := res = true) hST (by
      cases res <;> simp only [RandomAccessAltMachine.IsHalted, hkind, Bool.false_eq_true,
        ↓reduceIte, true_or, or_true])
    (by cases res <;> simp only [hkind, Bool.false_eq_true, ↓reduceIte, reduceCtorEq])
  exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, (hf.1 coins hc).2.trans (Nat.zero_le _)⟩, hf.2⟩

/-- Compose a deterministic prefix run with a post-phase specification. -/
theorem DetRun.seq_spec {isUniv : Bool} {M : RandomAccessAltMachine k State}
    {w : List Bool} {S rem T alt : ℕ} {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hrem : S + rem ≤ T)
    (hpost : (∀ coins : List Bool, coins.length = rem →
      M.IsHalted (M.stepCoins w coins c₂).state ∧ M.altCount w coins c₂ ≤ alt) ∧
      (M.AcceptsWithin w rem c₂ ↔ P)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧
      M.altCount w coins c₁ ≤
        (if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) + alt) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨fun coins hlen => by
    obtain ⟨hs₁, ha₁⟩ := hdr.1 (coins.take S) (by simp only [List.length_take]; omega)
    obtain ⟨hs₂, ha₂⟩ := stepCoins_altCount_extend M w (by omega : rem ≤ T - S) hpost.1
      (coins.drop S) (by simp only [List.length_drop]; omega)
    rw [← List.take_append_drop S coins, stepCoins_append, hs₁, altCount_append, hs₁]
    exact ⟨hs₂, Nat.add_le_add ha₁ ha₂⟩, by
    rw [show T = S + (T - S) by omega, hdr.2,
      acceptsWithin_iff_of_halted M w (by omega : rem ≤ T - S) fun bs hbs => (hpost.1 bs hbs).1]
    exact hpost.2⟩

/-- A `W`-bit coin-guessing block of total length `S` transitioning from `c₁` to `cEnd v`
(`v < 2 ^ W`) with zero alternations. -/
@[expose] def GuessRun (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (w : List Bool) (W S : ℕ) (c₁ : RandomAccessAltCfg k State)
    (cEnd : ℕ → RandomAccessAltCfg k State) : Prop :=
  (∀ coins : List Bool, coins.length = S →
    ∃ v < 2 ^ W, M.stepCoins w coins c₁ = cEnd v ∧ M.altCount w coins c₁ = 0) ∧
  (∀ rem, M.AcceptsWithin w (S + rem) c₁ ↔
    if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
    else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v))

/-- Replay `r` coin-guessing steps along `cfgFwd`, tracking both coin execution and acceptance. -/
private theorem guess_run_prefix (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (w : List Bool) (W : ℕ) (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b])) :
    ∀ r bs0, bs0.length + r = W →
      (∀ s, s.length = r → M.stepCoins w s (cfgFwd bs0) = cfgFwd (bs0 ++ s) ∧
        M.altCount w s (cfgFwd bs0) = 0) ∧
      (∀ rem, M.AcceptsWithin w (r + rem) (cfgFwd bs0) ↔
        if isUniv then ∀ s : List Bool, s.length = r → M.AcceptsWithin w rem (cfgFwd (bs0 ++ s))
        else ∃ s : List Bool, s.length = r ∧ M.AcceptsWithin w rem (cfgFwd (bs0 ++ s))) := by
  intro r
  induction r with
  | zero =>
    intro bs0 _
    refine ⟨fun s hs => by
        rw [List.length_eq_zero_iff.mp hs]
        simp only [RandomAccessAltMachine.stepCoins_nil, RandomAccessAltMachine.altCount_nil,
          List.append_nil, and_self],
      fun rem => by
        rw [Nat.zero_add]; cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨fun h => ⟨[], rfl, by simpa only [List.append_nil] using h⟩,
            fun ⟨s, hs, hacc⟩ => by rwa [List.length_eq_zero_iff.mp hs, List.append_nil] at hacc⟩
        · exact ⟨fun h s hs => by rwa [List.length_eq_zero_iff.mp hs, List.append_nil],
            fun h => by simpa only [List.append_nil] using h [] rfl⟩⟩
  | succ r ih =>
    intro bs0 hlen
    have hltW : bs0.length < W := by omega
    have ihb (b : Bool) :=
      ih (bs0 ++ [b]) (by simp only [List.length_append, List.length_singleton]; omega)
    refine ⟨fun s hs => ?_, fun rem => ?_⟩
    · rcases s with _ | ⟨b, t⟩
      · cases hs
      · obtain ⟨hs', ha'⟩ := (ihb b).1 t (by simp only [List.length_cons] at hs; omega)
        have ha0 := M.altStep_same_mode (hk bs0 hltW.le)
          (hk (bs0 ++ [b]) (by simp only [List.length_append, List.length_singleton]; omega))
        simp only [RandomAccessAltMachine.stepCoins_cons, RandomAccessAltMachine.altCount_cons,
          hstep bs0 b hltW, hs', ha0, ha', List.append_assoc, List.singleton_append, add_zero,
          and_self]
    · rw [Nat.add_right_comm, RandomAccessAltMachine.AcceptsWithin, hk bs0 hltW.le]
      cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hstep bs0 _ hltW]
      · exact ⟨fun ⟨b, hb⟩ => let ⟨t, ht, hacc⟩ := ((ihb b).2 rem).mp hb
            ⟨b :: t, by simp only [List.length_cons, ht],
              by simpa only [List.append_assoc, List.singleton_append] using hacc⟩,
          fun ⟨s, hs, hacc⟩ => match s, hs, hacc with
            | b :: t, hs, hacc => ⟨b, ((ihb b).2 rem).mpr
                ⟨t, by simp only [List.length_cons] at hs; omega,
                  by simpa only [List.append_assoc, List.singleton_append] using hacc⟩⟩⟩
      · exact ⟨fun h s hs => match s, hs with
            | b :: t, hs => by simpa only [List.append_assoc, List.singleton_append] using
                ((ihb b).2 rem).mp (h b) t (by simp only [List.length_cons] at hs; omega),
          fun h b => ((ihb b).2 rem).mpr fun t ht => by
            simpa only [List.append_assoc, List.singleton_append] using
              h (b :: t) (by simp only [List.length_cons, ht])⟩

/-- Construct a `GuessRun` from a `W`-bit coin-guessing prefix followed by a deterministic `D`-step
suffix whose exit states `cfgEnd v` do not enter the opposite alternation mode. -/
theorem GuessRun.of_spec (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (w : List Bool) (W D : ℕ) (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (cfgEnd : ℕ → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b]))
    (hpost : ∀ bs, bs.length = W → DetRun isUniv M w D (cfgFwd bs) (cfgEnd (lsbValue bs)))
    (hk_end : ∀ v < 2 ^ W,
      M.kind (cfgEnd v).state ≠ if isUniv then .existential else .universal) :
    GuessRun isUniv M w W (W + D) (cfgFwd []) cfgEnd := by
  obtain ⟨hcoins_pre, hacc_pre⟩ := guess_run_prefix isUniv M w W cfgFwd hk hstep W []
    (by simp only [List.length_nil, zero_add])
  refine ⟨fun coins hcoins => ?_, fun rem => ?_⟩
  · have hc₁ : (coins.take W).length = W := by simp only [List.length_take]; omega
    obtain ⟨hs₁, ha₁⟩ := hcoins_pre (coins.take W) hc₁
    obtain ⟨hs₂, ha₂⟩ := (hpost (coins.take W) hc₁).1 (coins.drop W)
      (by simp only [List.length_drop]; omega)
    have hv : lsbValue (coins.take W) < 2 ^ W := lt_of_lt_of_eq (lsbValue_lt _) (by rw [hc₁])
    rw [ite_eq_right (hk_end _ hv), Nat.le_zero] at ha₂
    exact ⟨lsbValue (coins.take W), hv,
      by conv_lhs => rw [← List.take_append_drop W coins]
         rw [stepCoins_append, hs₁, List.nil_append, hs₂],
      by conv_lhs => rw [← List.take_append_drop W coins]
         rw [altCount_append, hs₁, List.nil_append, ha₁, zero_add, ha₂]⟩
  · rw [Nat.add_assoc, hacc_pre (D + rem)]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun ⟨s, hs, hacc⟩ => ⟨lsbValue s, hs ▸ lsbValue_lt s,
          ((hpost s hs).2 rem).mp (by simpa only [List.nil_append] using hacc)⟩,
        fun ⟨v, hv, hacc⟩ => ⟨lowBits W v, length_lowBits W v, by
          simpa only [List.nil_append] using ((hpost _ (length_lowBits W v)).2 rem).mpr
            (by simpa only [lsbValue_lowBits hv] using hacc)⟩⟩
    · exact ⟨fun h v hv => by
          simpa only [lsbValue_lowBits hv] using ((hpost _ (length_lowBits W v)).2 rem).mp
            (by simpa only [List.nil_append] using h (lowBits W v) (length_lowBits W v)),
        fun h s hs => by
          simpa only [List.nil_append] using
            ((hpost s hs).2 rem).mpr (h (lsbValue s) (hs ▸ lsbValue_lt s))⟩

/-- Compose a `W`-bit `GuessRun` block with a family of post-phase specifications. -/
theorem GuessRun.seq_spec {isUniv : Bool} {M : RandomAccessAltMachine k State}
    {w : List Bool} {W S rem T alt : ℕ} {c₁ : RandomAccessAltCfg k State}
    {cEnd : ℕ → RandomAccessAltCfg k State} {P : ℕ → Prop}
    (hgr : GuessRun isUniv M w W S c₁ cEnd) (hrem : S + rem ≤ T)
    (hpost : ∀ v < 2 ^ W,
      (∀ coins : List Bool, coins.length = rem →
        M.IsHalted (M.stepCoins w coins (cEnd v)).state ∧ M.altCount w coins (cEnd v) ≤ alt) ∧
      (M.AcceptsWithin w rem (cEnd v) ↔ P v)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ alt) ∧
    (M.AcceptsWithin w T c₁ ↔
      if isUniv then ∀ v < 2 ^ W, P v else ∃ v < 2 ^ W, P v) := by
  refine ⟨fun coins hlen => by
    obtain ⟨v, hv, hs₁, ha₁⟩ := hgr.1 (coins.take S) (by simp only [List.length_take]; omega)
    obtain ⟨hs₂, ha₂⟩ := stepCoins_altCount_extend M w (by omega : rem ≤ T - S) (hpost v hv).1
      (coins.drop S) (by simp only [List.length_drop]; omega)
    rw [← List.take_append_drop S coins, stepCoins_append, hs₁, altCount_append, hs₁, ha₁, zero_add]
    exact ⟨hs₂, ha₂⟩, by
    rw [show T = S + (T - S) by omega, hgr.2]
    have hiff (v : ℕ) (hv : v < 2 ^ W) : M.AcceptsWithin w (T - S) (cEnd v) ↔ P v :=
      (acceptsWithin_iff_of_halted M w (by omega : rem ≤ T - S)
        fun bs hbs => ((hpost v hv).1 bs hbs).1).trans (hpost v hv).2
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact exists_congr fun v => and_congr_right (hiff v)
    · exact forall_congr' fun v => imp_congr_right (hiff v)⟩

end Runs

/-! ### Shared `FindMax` length-discovery prefix (`O(log n)` binary search for `n - 1`) -/

/-- Control states for the `O(log n)` `FindMax` input-length discovery prefix. -/
inductive FindMaxSt where
  /-- Inspect index `0` to distinguish empty input from non-empty inputs. -/
  | checkZero
  /-- Inspect index `1` after recording `bFirst` to distinguish length `1` from `≥ 2`. -/
  | checkOne (bFirst : Bool)
  /-- Write `1` at bit `j` during exponential doubling. -/
  | dblWrite
  /-- Probe `input[2 ^ j]?` during exponential doubling. -/
  | dblCheck
  /-- Initialize the MSB `2 ^ (L - 1)` for binary search. -/
  | bsInit
  /-- Set bit `p` in candidate value during binary search (or exit to `copyOut`). -/
  | bsSet
  /-- Probe `input[cand]?` and record bit `p` of `n - 1`. -/
  | bsTest
  /-- Copy `n - 1` from `indexTape` to the target work tape. -/
  | copyOut
  /-- Rewind and erase `indexTape` before handing off to `qExit`. -/
  | eraseBack
  deriving DecidableEq

instance : Finite FindMaxSt :=
  Finite.of_injective
    (fun q : FindMaxSt => match q with
      | .checkOne b => (Sum.inl b : Bool ⊕ Fin 8)
      | .checkZero => .inr 0 | .dblWrite => .inr 1 | .dblCheck => .inr 2 | .bsInit => .inr 3
      | .bsSet => .inr 4 | .bsTest => .inr 5 | .copyOut => .inr 6 | .eraseBack => .inr 7)
    fun x y h => by cases x <;> cases y <;> simp_all

/-- Single-step action of the `FindMaxSt` input-length discovery prefix, parameterized by target
work tape `tTarget`, state embedding `embed`, halting states `qAcc`/`qRej`, and exit state
`qExit`. -/
@[expose] def findMaxAction {k : ℕ} {State : Type} (b0 b10 b11 : Bool)
    (tTarget : Fin k) (embed : FindMaxSt → State) (qAcc qRej qExit : State)
    (q : FindMaxSt) (ib is : Option Bool) (ws : Fin k → Option Bool) :
    RandomAccessAltAction k State :=
  let onIdx (q' : State) (iw : Option Bool) (id : SignType) : RandomAccessAltAction k State :=
    { nextState := q', indexWrite := iw, indexDir := id, workWrite := ws, workDir := fun _ => 0 }
  let onBoth (q' : State) (iw : Option Bool) (ww : Fin k → Option Bool) (d : SignType) :
      RandomAccessAltAction k State :=
    { nextState := q', indexWrite := iw, indexDir := d,
      workWrite := ww, workDir := fun j => if j = tTarget then d else 0 }
  match q with
  | .checkZero =>
    match ib with
    | none => .stay (if b0 then qAcc else qRej) is ws
    | some bFirst => onIdx (embed (.checkOne bFirst)) (some true) 0
  | .checkOne bFirst =>
    match ib with
    | none => .stay (if (if bFirst then b11 else b10) then qAcc else qRej) is ws
    | some _ => onIdx (embed .dblWrite) (some false) 1
  | .dblWrite => onIdx (embed .dblCheck) (some true) 0
  | .dblCheck =>
    match ib with
    | some _ => onIdx (embed .dblWrite) (some false) 1
    | none => onIdx (embed .bsInit) none (-1)
  | .bsInit => onIdx (embed .bsSet) (some true) (-1)
  | .bsSet =>
    match is with
    | some _ => onIdx (embed .bsTest) (some true) 0
    | none => onIdx (embed .copyOut) is 1
  | .bsTest => onIdx (embed .bsSet) (some ib.isSome) (-1)
  | .copyOut =>
    match is with
    | some bit => onBoth (embed .copyOut) (some bit) (Function.update ws tTarget (some bit)) 1
    | none => onBoth (embed .eraseBack) none ws (-1)
  | .eraseBack =>
    match ws tTarget with
    | some _ => onBoth (embed .eraseBack) none ws (-1)
    | none => onBoth qExit none ws 1

/-- Contract witnessing that `M` implements the `FindMaxSt` input-length discovery prefix on
target work tape `tTarget`. -/
structure FindMaxSpec {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (b0 b10 b11 : Bool) (tTarget : Fin k) (embed : FindMaxSt → State)
    (qAcc qRej qExit : State) : Prop where
  /-- Initial state is `embed .checkZero`. -/
  q₀_eq : M.q₀ = embed .checkZero
  /-- Every `FindMaxSt` state runs in existential mode. -/
  kind_embed : ∀ q, M.kind (embed q) = .existential
  /-- `qAcc` is an accepting state. -/
  kind_acc : M.kind qAcc = .accept
  /-- `qRej` is a rejecting state. -/
  kind_rej : M.kind qRej = .reject
  /-- Transition function on `embed q` agrees with `findMaxAction`. -/
  tr_embed : ∀ q ib is ws b, M.tr (embed q) ib is ws b =
    findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit q ib is ws

/-- Post-`FindMax` configuration with `n - 1` copied onto `tTarget` and `indexTape` erased. -/
@[expose] def findMaxExitCfg {k : ℕ} {State : Type} (qExit : State) (tTarget : Fin k)
    (L n st : ℕ) : RandomAccessAltCfg k State :=
  { state := qExit, indexTape := fun _ => none, indexPos := 0, workTapePos := fun _ => 0,
    workTapes := fun j => if j = tTarget then tapeBits L (n - 1) else fun _ => none, steps := st }

section FindMaxProof

variable {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
  {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}

/-- Intermediate configuration of a `FindMaxSt` prefix targeting work tape `tTarget`. -/
private def fmCfg (tTarget : Fin k) (q : State) (idxT : ℤ → Option Bool) (pI : ℤ)
    (tgtT : ℤ → Option Bool) (pT : ℤ) (st : ℕ) : RandomAccessAltCfg k State :=
  { state := q, indexTape := idxT, indexPos := pI,
    workTapes := fun j => if j = tTarget then tgtT else fun _ => none,
    workTapePos := fun j => if j = tTarget then pT else 0, steps := st }

/-- Binary-search prefix value `⌊(n - 1) / 2 ^ p⌋ * 2 ^ p` maintained during `FindMax`. -/
private def bsVal (n p : ℕ) : ℕ := ((n - 1) / 2 ^ p) * 2 ^ p

private theorem bsVal_bit (n p j : ℕ) :
    (bsVal n p).testBit j = if p ≤ j then (n - 1).testBit j else false := by
  dsimp only [bsVal]
  rw [Nat.testBit_mul_two_pow]
  by_cases hpj : p ≤ j
  · simp only [hpj, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hpj]
  · simp only [hpj, ↓reduceIte, decide_false, Bool.false_and]

/-- Unified single-step `FindMax` transition on `fmCfg`. -/
private theorem fm_step (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} {q : FindMaxSt} {idxT idxT' tgtT tgtT' : ℤ → Option Bool}
    {pI pI' pT pT' : ℤ} {st : ℕ} {q' : State} {iw tw : Option Bool} {dI dT : SignType}
    (hact : findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit q
      (w[(fmCfg tTarget (embed q) idxT pI tgtT pT st).indexAddr]?) (idxT pI)
      (fun j => if j = tTarget then tgtT pT else none) =
      { nextState := q', indexWrite := iw, indexDir := dI,
        workWrite := fun j => if j = tTarget then tw else none,
        workDir := fun j => if j = tTarget then dT else 0 })
    (hidx : Function.update idxT pI iw = idxT')
    (htgt : Function.update tgtT pT tw = tgtT')
    (hpI : pI + (dI : ℤ) = pI' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one, add_assoc])
    (hpT : pT + (dT : ℤ) = pT' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one, add_assoc]) :
    DetExRun M w 1 (fmCfg tTarget (embed q) idxT pI tgtT pT st)
      (fmCfg tTarget q' idxT' pI' tgtT' pT' (st + 1)) :=
  DetRun.single false M w (hfm.kind_embed q) fun b => by
    have hws : (fun i => (fmCfg tTarget (embed q) idxT pI tgtT pT st).workTapes i
        ((fmCfg tTarget (embed q) idxT pI tgtT pT st).workTapePos i)) =
        fun j => if j = tTarget then tgtT pT else none :=
      funext fun _ => by dsimp only [fmCfg]; split_ifs <;> rfl
    rw [M.next_eq w b (Or.inl (hfm.kind_embed q)) (hws.symm ▸ (hfm.tr_embed q ..).trans hact)]
    refine RandomAccessAltCfg.ext rfl hidx hpI ?_
      (workPos_shift_pred (· = tTarget) pT pT' (fun _ => 0) dT hpT) rfl
    funext j; dsimp only [fmCfg]
    by_cases hj : j = tTarget
    · subst hj; simp only [↓reduceIte, htgt]
    · simp only [hj, ↓reduceIte, Function.update_eq_self]

private theorem fm_initCfg_eq (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit) :
    M.initCfg = fmCfg tTarget (embed .checkZero) (fun _ => none) 0 (fun _ => none) 0 0 := by
  ext <;> simp only [RandomAccessAltMachine.initCfg, fmCfg, hfm.q₀_eq, ite_self]

private theorem fmCfg_indexAddr (q : State) {L v st : ℕ} (pI : ℤ) (tgtT : ℤ → Option Bool) (pT : ℤ)
    (hf : L ≤ st + 1) (hv : v < 2 ^ L) :
    (fmCfg tTarget q (tapeBits L v) pI tgtT pT st).indexAddr = v :=
  lsbValue_readIndexBits_tapeBits hf hv

/-- Single `FindMax` step modifying only `indexTape`. -/
private theorem fm_step_idx (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} {q : FindMaxSt} {idxT idxT' : ℤ → Option Bool} {pI pI' : ℤ}
    {tgtT : ℤ → Option Bool} {pT : ℤ} {st : ℕ} {q' : State} {iw : Option Bool} {id : SignType}
    (hact : findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit q
      (w[(fmCfg tTarget (embed q) idxT pI tgtT pT st).indexAddr]?) (idxT pI)
      (fun j => if j = tTarget then tgtT pT else none) =
      { nextState := q', indexWrite := iw, indexDir := id,
        workWrite := fun j => if j = tTarget then tgtT pT else none, workDir := fun _ => 0 })
    (hidx : Function.update idxT pI iw = idxT')
    (hp : pI + (id : ℤ) = pI' := by
      simp only [SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, add_zero, zero_add,
        neg_add_cancel, sub_eq_add_neg, Nat.cast_add, Nat.cast_one, add_assoc]) :
    DetExRun M w 1 (fmCfg tTarget (embed q) idxT pI tgtT pT st)
      (fmCfg tTarget q' idxT' pI' tgtT pT (st + 1)) :=
  fm_step hfm (dT := 0) (tw := tgtT pT)
    (hact.trans (by congr 1; funext j; simp only [ite_self]))
    hidx (Function.update_eq_self _ _) hp

private theorem fm_checkZero_cons (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    (bFirst : Bool) (tl : List Bool) :
    DetExRun M (bFirst :: tl) 1 M.initCfg
      (fmCfg tTarget (embed (.checkOne bFirst)) (tapeBits 1 1) 0 (fun _ => none) 0 1) := by
  rw [fm_initCfg_eq hfm]
  exact fm_step_idx hfm (iw := some true) (id := 0)
    (by simp only [findMaxAction, show (fmCfg tTarget (embed .checkZero) (fun _ => none) 0
          (fun _ => none) 0 0).indexAddr = 0 from rfl, List.getElem?_cons_zero])
    (by simpa only [tapeBits_zero, Nat.cast_zero] using tapeBits_update_pow_two 0)

/-- Short-input (`|w| < 2`) halting and acceptance specification for any `FindMaxSpec` machine.
-/
theorem findMax_short (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} {Ttot : ℕ} (hT : 2 ≤ Ttot) (hw : w.length < 2) :
    M.RunsInTimeAndAlt w Ttot 0 ∧
    (M.AcceptsWithin w Ttot M.initCfg ↔
      (match w with | [] => b0 | [false] => b10 | [true] => b11 | _ => false) = true) := by
  let fc (q : State) iT st := fmCfg tTarget q iT 0 (fun _ => none) 0 st
  rcases w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
  · have hdr : DetExRun M [] 1 M.initCfg (fc (if b0 then qAcc else qRej) (fun _ => none) 1) := by
      rw [fm_initCfg_eq hfm]
      exact fm_step_idx hfm (iw := none) (id := 0)
        (by simp only [findMaxAction, List.getElem?_nil, RandomAccessAltAction.stay])
        (Function.update_eq_self _ _)
    exact hdr.finish_decide (alt := 0) b0 (by omega)
      (by cases b0 <;> simp only [fc, fmCfg, hfm.kind_acc, hfm.kind_rej, Bool.false_eq_true,
            ↓reduceIte])
  · have h2 : DetExRun M [bFirst] 1 (fc (embed (.checkOne bFirst)) (tapeBits 1 1) 1)
        (fc (if (if bFirst then b11 else b10) then qAcc else qRej) (tapeBits 1 1) 2) :=
      fm_step_idx hfm (iw := tapeBits 1 1 0) (id := 0)
        (by rw [fmCfg_indexAddr _ _ _ _ (by decide) (by decide)]
            simp only [findMaxAction, List.getElem?_cons_succ, List.getElem?_nil,
              RandomAccessAltAction.stay])
        (Function.update_eq_self _ _)
    have hres := ((fm_checkZero_cons hfm bFirst []).trans h2 (hfm.kind_embed _)).finish_decide
      (alt := 0) (if bFirst then b11 else b10) hT (by
        cases bFirst <;> cases b10 <;> cases b11 <;>
          simp only [fc, fmCfg, hfm.kind_acc, hfm.kind_rej, Bool.false_eq_true, ↓reduceIte])
    cases bFirst <;> exact hres
  · simp only [List.length_cons] at hw; omega

/-- Phase 1 of `FindMax`: on `w = bFirst :: bSecond :: w''`, checks indices `0` and `1`,
doubles `2 ^ j` up to `L = Nat.size (w.length - 1)`, and initializes binary search with
`2 ^ (L - 1)`. -/
private theorem findMax_doubling (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {bFirst bSecond : Bool} {w'' : List Bool} :
    let w := bFirst :: bSecond :: w''
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 + 2 * (L - 1) + 3) M.initCfg
      (fmCfg tTarget (embed .bsSet) (tapeBits L (bsVal w.length (L - 1)))
        (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3)) := by
  intro w L
  let fc q iT pI st := fmCfg tTarget (embed q) iT pI (fun _ => none) 0 st
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by simp only [w, List.length_cons]; omega)
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  have hpow_lt m : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
  have h12 : DetExRun M w 1 (fc (.checkOne bFirst) (tapeBits 1 1) 0 1)
      (fc .dblWrite (tapeBits 1 0) 1 2) :=
    fm_step_idx hfm (iw := some false) (id := 1)
      (by rw [fmCfg_indexAddr _ _ _ _ (by decide) (by decide)]
          simp only [findMaxAction, w, List.getElem?_cons_succ, List.getElem?_cons_zero])
      (tapeBits_update_cell (j := 0) (by decide) rfl fun i hi hne => by omega)
  have hdblW (m st : ℕ) : DetExRun M w 1 (fc .dblWrite (tapeBits m 0) (m : ℕ) st)
      (fc .dblCheck (tapeBits (m + 1) (2 ^ m)) (m : ℕ) (st + 1)) :=
    fm_step_idx hfm (iw := some true) (id := 0) rfl (tapeBits_update_pow_two m)
  have hdbl := DetRun.iterate false M w 2
    (fun r => fc .dblWrite (tapeBits (1 + r) 0) (1 + r : ℕ) (2 + 2 * r)) (L - 1)
    (fun _ _ => hfm.kind_embed _) fun r hr => by
      have hlt : 2 ^ (1 + r) < w.length :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1 + r ≤ L - 1))
          (lt_of_le_of_lt hpow_lo (Nat.sub_lt (by simp only [w, List.length_cons]; omega)
            Nat.zero_lt_one))
      have hs2 : DetExRun M w 1
          (fc .dblCheck (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ) (2 + 2 * r + 1))
          (fc .dblWrite (tapeBits (1 + (r + 1)) 0) (1 + (r + 1) : ℕ) (2 + 2 * r + 1 + 1)) :=
        fm_step_idx hfm (iw := some false) (id := 1)
          (by rw [fmCfg_indexAddr _ _ _ _ (by omega) (hpow_lt _), List.getElem?_eq_getElem hlt]
              rfl)
          (tapeBits_update_cell (Nat.lt_succ_self (1 + r)) (Nat.zero_testBit _) fun i _ hne => by
            simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm])
      simpa only [show 2 + 2 * r + 1 + 1 = 2 + 2 * (r + 1) by omega] using
        (hdblW (1 + r) (2 + 2 * r)).trans hs2 (hfm.kind_embed _)
  simp only [Nat.add_zero, Nat.cast_one, mul_zero, show 1 + (L - 1) = L by omega] at hdbl
  have h4 : DetExRun M w 1
      (fc .dblCheck (tapeBits (L + 1) (2 ^ L)) (L : ℕ) (2 + 2 * (L - 1) + 1))
      (fc .bsInit (tapeBits L 0) (L - 1 : ℕ) (2 + 2 * (L - 1) + 2)) :=
    fm_step_idx hfm (iw := none) (id := -1)
      (by rw [fmCfg_indexAddr _ _ _ _ (by omega) (hpow_lt L), List.getElem?_eq_none (by omega)]
          rfl)
      (by rw [tapeBits_update_none, tapeBits_eq_of_mod_eq (u := 2 ^ L) (v := 0)
            (by simp only [Nat.mod_self, Nat.zero_mod])])
      (by simp only [SignType.coe_neg_one]; omega)
  have hbs : bsVal w.length (L - 1) = 2 ^ (L - 1) := by
    simp only [bsVal, Nat.div_eq_of_lt_le (k := 1) (by simpa only [one_mul] using hpow_lo)
      (hpow_hi.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hLpos])), one_mul]
  have h5 : DetExRun M w 1 (fc .bsInit (tapeBits L 0) (L - 1 : ℕ) (2 + 2 * (L - 1) + 2))
      (fc .bsSet (tapeBits L (bsVal w.length (L - 1))) (((L - 1 : ℕ) : ℤ) - 1)
        (2 + 2 * (L - 1) + 3)) :=
    fm_step_idx hfm (iw := some true) (id := -1) rfl
      (hbs ▸ tapeBits_update_cell (v := 2 ^ (L - 1)) (by omega : L - 1 < L)
        (by simp only [Nat.testBit_two_pow, decide_true]) fun i _ hne => by
          simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm])
  exact (show 1 + 1 + 2 * (L - 1) + 3 = 2 + 2 * (L - 1) + 3 by omega) ▸
    ((((fm_checkZero_cons hfm bFirst (bSecond :: w'')).trans h12 (hfm.kind_embed _)).trans hdbl
      (hfm.kind_embed _)).trans (((hdblW L (2 + 2 * (L - 1))).trans h4 (hfm.kind_embed _)).trans h5
      (hfm.kind_embed _)) (hfm.kind_embed _))

/-- Binary-search candidate arithmetic for bit position `p < Nat.size (w.length - 1)`. -/
private theorem findMax_binsearch_cand {w : List Bool} (hw : 2 ≤ w.length) {p : ℕ}
    (hp : p < Nat.size (w.length - 1)) :
    let L := Nat.size (w.length - 1)
    let candVal := bsVal w.length (p + 1) + 2 ^ p
    candVal < 2 ^ L ∧
    (∀ j, candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j) ∧
    ((w[candVal]?).isSome = (w.length - 1).testBit p) := by
  intro L candVal
  have hlow : (2 ^ p : ℕ) < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
  have hpowL : 2 ^ (L - (p + 1)) * 2 ^ (p + 1) = 2 ^ L := by
    rw [← pow_add, show L - (p + 1) + (p + 1) = L by omega]
  have hcand_lt : candVal < 2 ^ L := by
    have hdiv_lt : (w.length - 1) / 2 ^ (p + 1) < 2 ^ (L - (p + 1)) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpowL.symm ▸ Nat.lt_size_self (w.length - 1))
    exact (show candVal < ((w.length - 1) / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) by
      dsimp only [candVal, bsVal]; rw [Nat.succ_mul]; omega).trans_le
      ((Nat.mul_le_mul_right _ hdiv_lt).trans_eq hpowL)
  have hcand_bit (j : ℕ) :
      candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j := by
    dsimp only [candVal]
    rw [show bsVal w.length (p + 1) = 2 ^ (p + 1) * ((w.length - 1) / 2 ^ (p + 1)) from
      Nat.mul_comm _ _, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hjp : j = p
    · subst hjp; simp only [Nat.lt_succ_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
    · by_cases hj : j < p + 1
      · simp only [hjp, hj, ↓reduceIte, Nat.testBit_two_pow, decide_eq_false (Ne.symm hjp),
          Nat.testBit_two_pow_mul, decide_eq_false (show ¬(p + 1 ≤ j) by omega), Bool.false_and]
      · simp only [hjp, hj, ↓reduceIte, Nat.testBit_two_pow_mul,
          decide_eq_true (show p + 1 ≤ j by omega), Bool.true_and]
  have hcand_iff : candVal < w.length ↔ (w.length - 1).testBit p = true := by
    have hrem : bsVal w.length (p + 1) + (w.length - 1) % 2 ^ (p + 1) = w.length - 1 := by
      simpa only [bsVal, Nat.mul_comm] using Nat.div_add_mod (w.length - 1) (2 ^ (p + 1))
    have hmod := Nat.mod_two_pow_succ_testBit (w.length - 1) p
    have hm_lt : (w.length - 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    cases hbit : (w.length - 1).testBit p <;>
      simp only [hbit, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
        add_zero] at hmod ⊢ <;>
      [exact iff_false_intro (by dsimp only [candVal]; omega);
       exact iff_true_intro (by dsimp only [candVal]; omega)]
  refine ⟨hcand_lt, hcand_bit, ?_⟩
  by_cases hlt : candVal < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.isSome_some, (hcand_iff.mp hlt).symm]
  · rw [List.getElem?_eq_none (by omega), Option.isSome_none,
      (Bool.eq_false_iff.mpr (mt hcand_iff.mpr hlt)).symm]

/-- Phase 2 of `FindMax`: binary search determining the lower `L - 1` bits of `w.length - 1`
in `2 * (L - 1)` steps. -/
private theorem findMax_binsearch (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 * (L - 1))
      (fmCfg tTarget (embed .bsSet) (tapeBits L (bsVal w.length (L - 1)))
        (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3))
      (fmCfg tTarget (embed .bsSet) (tapeBits L (w.length - 1)) (-1)
        (fun _ => none) 0 (2 + 2 * (L - 1) + 3 + 2 * (L - 1))) := by
  intro L
  let fc q v p st := fmCfg tTarget (embed q) (tapeBits L v) p (fun _ => none) 0 st
  have h := DetRun.iterate_down false M w 2
    (fun p => fc .bsSet (bsVal w.length p) ((p : ℤ) - 1)
      (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - p)))
    (L - 1) (fun _ _ => hfm.kind_embed _) fun p hp => by
      have hpL : p < L := by omega
      set st := 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (p + 1))
      obtain ⟨hcand_lt, hcand_bit, hisSome⟩ := findMax_binsearch_cand hw hpL
      set candVal := bsVal w.length (p + 1) + 2 ^ p
      have hs1 : DetExRun M w 1 (fc .bsSet (bsVal w.length (p + 1)) (p : ℤ) st)
          (fc .bsTest candVal (p : ℤ) (st + 1)) :=
        fm_step_idx hfm (iw := some true) (id := 0) (by simp only [findMaxAction, tapeBits_at hpL])
          (tapeBits_update_cell hpL (by simp only [hcand_bit, ↓reduceIte])
            fun i _ hne => by simp only [hcand_bit, hne, ↓reduceIte])
      have hs2 : DetExRun M w 1 (fc .bsTest candVal (p : ℤ) (st + 1))
          (fc .bsSet (bsVal w.length p) ((p : ℤ) - 1) (st + 1 + 1)) :=
        fm_step_idx hfm (iw := some ((w.length - 1).testBit p)) (id := -1)
          (by rw [fmCfg_indexAddr _ _ _ _ (by omega) hcand_lt, findMaxAction, hisSome])
          (tapeBits_update_cell hpL (by simp only [bsVal_bit, le_rfl, ↓reduceIte]) fun i _ hne => by
            grind [bsVal_bit])
      simpa only [show (((p + 1 : ℕ) : ℤ) - 1) = (p : ℤ) by
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        show st + 1 + 1 = 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - p) by omega]
        using hs1.trans hs2 (hfm.kind_embed _)
  simpa only [Nat.sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero,
    bsVal, pow_zero, Nat.div_one, mul_one] using h

/-- Phase 3 of `FindMax`: copies `w.length - 1` onto `tTarget`, erases `indexTape`, and exits
to `qExit`. -/
private theorem findMax_copy_and_erase
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    let st0 := 2 + 2 * (L - 1) + 3 + 2 * (L - 1)
    DetExRun M w (1 + L + 1 + L + 1)
      (fmCfg tTarget (embed .bsSet) (tapeBits L (w.length - 1)) (-1) (fun _ => none) 0 st0)
      (findMaxExitCfg qExit tTarget L w.length (6 * L + 4)) := by
  intro L st0
  set n1 := w.length - 1
  let fc (q : State) iT pI tT pT st := fmCfg tTarget q iT pI tT pT st
  have hL1 : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hnone (z : ℤ) (hz : ¬ (0 ≤ z ∧ z < L)) := tapeBits_none (L := L) (v := n1) hz
  have hs1 : DetExRun M w 1 (fc (embed .bsSet) (tapeBits L n1) (-1) (fun _ => none) 0 st0)
      (fc (embed .copyOut) (tapeBits L n1) 0 (tapeBits 0 n1) 0 (st0 + 1)) := by
    simpa only [tapeBits_zero] using fm_step_idx hfm (w := w) (q := .bsSet) (iw := none) (id := 1)
      (by simp only [findMaxAction, hnone (-1) (by omega)])
      (by rw [← hnone (-1) (by omega), Function.update_eq_self])
  have hcopy := DetRun.iterate false M w 1
    (fun i => fc (embed .copyOut) (tapeBits L n1) (i : ℤ) (tapeBits i n1) (i : ℤ) (st0 + 1 + i))
    L (fun _ _ => hfm.kind_embed _) fun i hi =>
      fm_step hfm (iw := some (n1.testBit i)) (tw := some (n1.testBit i)) (dI := 1) (dT := 1)
        (by
          simp only [findMaxAction, tapeBits_at hi]
          congr 1
          funext j
          split_ifs with hj
          · exact hj ▸ Function.update_self ..
          · exact (Function.update_of_ne hj ..).trans (ite_eq_right hj))
        (by rw [← tapeBits_at hi, Function.update_eq_self]) tapeBits_update_bit
  have hs2 : DetExRun M w 1
      (fc (embed .copyOut) (tapeBits L n1) (L : ℤ) (tapeBits L n1) (L : ℤ) (st0 + 1 + L))
      (fc (embed .eraseBack) (tapeBits L n1) ((L : ℤ) - 1) (tapeBits L n1) ((L : ℤ) - 1)
        (st0 + 1 + L + 1)) :=
    fm_step hfm (iw := none) (tw := tapeBits L n1 (L : ℤ)) (dI := -1) (dT := -1)
      (by simp only [findMaxAction, hnone L (by omega)])
      (by rw [← hnone L (by omega), Function.update_eq_self]) (Function.update_eq_self _ _)
  have herase := DetRun.iterate_down false M w 1
    (fun k' => fc (embed .eraseBack) (tapeBits k' n1) ((k' : ℤ) - 1) (tapeBits L n1)
      ((k' : ℤ) - 1) (st0 + 1 + L + 1 + (L - k')))
    L (fun _ _ => hfm.kind_embed _) fun k' hk' => by
      rw [show (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) by
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        show st0 + 1 + L + 1 + (L - k') = st0 + 1 + L + 1 + (L - (k' + 1)) + 1 by omega]
      exact fm_step hfm (iw := none) (tw := tapeBits L n1 (k' : ℤ)) (dI := -1) (dT := -1)
        (by simp only [findMaxAction, ↓reduceIte, tapeBits_at hk'])
        tapeBits_update_none (Function.update_eq_self _ _)
  have hs3 : DetExRun M w 1
      (fc (embed .eraseBack) (tapeBits 0 n1) (-1) (tapeBits L n1) (-1) (st0 + 1 + L + 1 + L))
      (fc qExit (fun _ => none) 0 (tapeBits L n1) 0 (st0 + 1 + L + 1 + L + 1)) :=
    fm_step hfm (iw := none) (tw := tapeBits L n1 (-1)) (dI := 1) (dT := 1)
      (by simp only [findMaxAction, ↓reduceIte, hnone (-1) (by omega)])
      (by rw [tapeBits_zero, Function.update_eq_self]) (Function.update_eq_self _ _)
  simp only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub,
    Nat.sub_zero] at hcopy herase
  have hexit : fc qExit (fun _ => none) 0 (tapeBits L n1) 0 (st0 + 1 + L + 1 + L + 1) =
      findMaxExitCfg qExit tTarget L w.length (6 * L + 4) :=
    RandomAccessAltCfg.ext rfl rfl rfl (funext fun _ => rfl)
      (funext fun _ => by simp only [fc, fmCfg, findMaxExitCfg, ite_self])
      (by dsimp only [fc, fmCfg, findMaxExitCfg, st0]; omega)
  rw [hexit] at hs3
  exact (((hs1.trans hcopy (hfm.kind_embed _)).trans hs2 (hfm.kind_embed _)).trans
    herase (hfm.kind_embed _)).trans hs3 (hfm.kind_embed _)

/-- Combined `FindMax` prefix on inputs of length `≥ 2`: runs doubling, binary search, and
copy-and-erase in `6 * L + 4` steps (`L = Nat.size (w.length - 1)`). -/
theorem findMax_prefix (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    DetExRun M w (6 * L + 4) M.initCfg (findMaxExitCfg qExit tTarget L w.length (6 * L + 4)) := by
  rcases w with _ | ⟨bFirst, _ | ⟨bSecond, w''⟩⟩
  · simp only [List.length_nil] at hw; omega
  · simp only [List.length_cons, List.length_nil] at hw; omega
  · set L := Nat.size ((bFirst :: bSecond :: w'').length - 1)
    have hL1 : 1 ≤ L := Nat.size_pos.mpr (by simp only [List.length_cons]; omega)
    have hc := ((findMax_doubling hfm (bFirst := bFirst) (bSecond := bSecond)
      (w'' := w'')).trans (findMax_binsearch hfm hw) (hfm.kind_embed _)).trans
      (findMax_copy_and_erase hfm hw) (hfm.kind_embed _)
    rwa [show 2 + 2 * (L - 1) + 3 + 2 * (L - 1) + (1 + L + 1 + L + 1) = 6 * L + 4 by omega] at hc

end FindMaxProof

end Cslib.Complexity
