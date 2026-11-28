/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.QueryTree
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Elementary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uncompiled stream query schedules, lookahead composition, and allowance arithmetic

This module provides uncompiled query-schedule / lookahead helpers and standalone arithmetic
inequalities as intermediate steps after, and not formalizations of,
[OpenAI2026LogSpace, Sections 10.5--10.6, Lemma 10.8, Theorem 10.9]. Native Turing-machine or
counter-program space realization remains open and is tracked in #9181.

A `StreamSchedule Op Struct` at slack `d ≥ 1` packages:
* a domain precondition `ValidEnv` on operand streams and structural leaves,
* an exact mathematical target value `targetVal : (Op → ℝ) → (Struct → Bool) → ℝ` in `[-1, 1]`,
* a family of uncompiled conditional query trees `digitProg : ℕ → QueryProg Op Struct ℤ`,
* exact stream emission proofs (`emits_signed`, `emits_exact`) showing that emitted digits form a
  valid `{-6, ..., 6}` stream summing to `targetVal`, and
* a digit-query place lookahead bound `j ≤ t + lookaheadCoeff * slack` on every digit query
  actually executed in `(digitProg t).activeQueries env sEnv`.

Because `QueryProg` continuations are arbitrary host Lean functions, `StreamSchedule` and
`BoolSchedule` certify only exact signed-digit stream semantics and digit-query index lookahead;
they certify neither uniformity, computability, query counts, nor Turing-machine workspace.
Separately, `AllowanceBound` and its telescoping lemmas are pure arithmetic inequalities on
natural-number parameters after [OpenAI2026LogSpace, (10.18)].

## Main definitions

* `Cslib.StreamArithmetic.IsNormSignedStream`: signed-digit stream with value in `[-1, 1]`.
* `Cslib.StreamArithmetic.AllowanceBound`: standalone pure-arithmetic inequality after
  [OpenAI2026LogSpace, (10.18)].
* `Cslib.StreamArithmetic.StreamSchedule`: uncompiled exact-stream query schedule with digit-place
  lookahead at slack `d ≥ 1`.
* `Cslib.StreamArithmetic.StreamSchedule.compOfLookahead`: uncompiled stage-composition helper
  preserving exact stream evaluation and adding lookahead coefficients.
* `Cslib.StreamArithmetic.BoolSchedule`: uncompiled clock-zero Boolean query schedule with
  digit-place lookahead.
* `Cslib.StreamArithmetic.bufferedTestSchedule`: uncompiled query-schedule helper after
  [OpenAI2026LogSpace, Lemma 10.8].

## Main results

* `Cslib.StreamArithmetic.AllowanceBound.mono_coeff`, `AllowanceBound.comp_child`: pure-arithmetic
  coefficient unification and clock-difference telescoping helpers.
* `Cslib.StreamArithmetic.scheduleOfMod16Prog`: lifts any mod-16 scaled-approximation residue
  query tree with bounded lookahead to a `StreamSchedule` via `decodeDiffResidue 4`.
* `Cslib.StreamArithmetic.bufferedTestSchedule_true_of_two_mul_lt`,
  `bufferedTestSchedule_false_of_le`: soundness and completeness of `bufferedTestSchedule`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 10.5--10.6 (after Lemma 10.8 and Theorem 10.9; 23 September 2026, revision `7ef5c0cc`,
  not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream Finset

universe u u' v

/-- A signed-digit stream in `{-6, ..., 6}` whose represented real value lies in `[-1, 1]`. -/
@[expose] def IsNormSignedStream (x : ℕ → ℤ) : Prop :=
  IsSignedStream x ∧ |streamVal x| ≤ 1

section AllowanceAccounting

/-- Standalone pure-arithmetic clock-overshoot and suspended-record inequality after, and not a
machine-space formalization of, [OpenAI2026LogSpace, (10.18), Theorem 10.9] (native space
realization is tracked in #9181). For a digit-query place `some j` it requires lookahead
`j ≤ t + c * d` and `L ≤ a * d + b * (t - j)`; for a clock-zero query `none` it requires
`L ≤ a * d + b * t`. -/
@[expose] def AllowanceBound (d a b c t : ℕ) (place? : Option ℕ) (L : ℕ) : Prop :=
  match place? with
  | some j =>
      j ≤ t + c * d ∧ (L : ℤ) ≤ ((a * d : ℕ) : ℤ) + (b : ℤ) * ((t : ℤ) - (j : ℤ))
  | none =>
      (L : ℤ) ≤ ((a * d : ℕ) : ℤ) + (b : ℤ) * (t : ℤ)

theorem AllowanceBound.mono_ac {d a₀ a b c₀ c t L : ℕ}
    (ha : a₀ ≤ a) (hc : c₀ ≤ c) {place? : Option ℕ}
    (h : AllowanceBound d a₀ b c₀ t place? L) :
    AllowanceBound d a b c t place? L := by
  have had : ((a₀ * d : ℕ) : ℤ) ≤ ((a * d : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right d ha)
  cases place? with
  | some _ => exact ⟨h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hc) t),
      h.2.trans (add_le_add_left had _)⟩
  | none => exact h.trans (add_le_add_left had _)

/-- Pure-arithmetic coefficient-unification helper after [OpenAI2026LogSpace, Theorem 10.9 proof]
(not a machine-space bound; see #9181): increasing `b₀` to `b ≥ b₀` is absorbed by increasing `a₀`
to `a₀ + (b - b₀) * c₀`. -/
theorem AllowanceBound.mono_coeff {d a₀ b₀ b c₀ t L : ℕ}
    (hb : b₀ ≤ b) {place? : Option ℕ}
    (h : AllowanceBound d a₀ b₀ c₀ t place? L) :
    AllowanceBound d (a₀ + (b - b₀) * c₀) b c₀ t place? L := by
  cases place? with
  | some j =>
    refine ⟨h.1, ?_⟩
    have h1 : (b₀ : ℤ) ≤ b := Int.ofNat_le.mpr hb
    have h2 : (j : ℤ) ≤ (t : ℤ) + (c₀ * d : ℕ) := by exact_mod_cast h.1
    have hL := h.2
    push_cast [Nat.add_mul, Nat.mul_assoc, Int.ofNat_sub hb] at h2 hL ⊢
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  | none =>
    exact h.trans (add_le_add (Int.ofNat_le.mpr (Nat.mul_le_mul_right d (Nat.le_add_right _ _)))
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hb) (Nat.cast_nonneg t)))

theorem AllowanceBound.mono_clock {d a b c t₁ t₂ L : ℕ}
    (ht : t₁ ≤ t₂) {place? : Option ℕ}
    (h : AllowanceBound d a b c t₁ place? L) :
    AllowanceBound d a b c t₂ place? L := by
  have htZ : (t₁ : ℤ) ≤ (t₂ : ℤ) := Int.ofNat_le.mpr ht
  cases place? with
  | some _ =>
    exact ⟨h.1.trans (Nat.add_le_add_right ht _), h.2.trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right htZ _) (Nat.cast_nonneg b)) _⟩
  | none =>
    exact h.trans <| add_le_add_right (mul_le_mul_of_nonneg_left htZ (Nat.cast_nonneg b)) _

theorem AllowanceBound.shift_clock_up {d a b c t k L : ℕ}
    (hd : 1 ≤ d) {place? : Option ℕ}
    (h : AllowanceBound d a b c (t + k) place? L) :
    AllowanceBound d (a + b * k) b (c + k) t place? L := by
  have had : (b * k : ℕ) ≤ b * k * d := Nat.le_mul_of_pos_right (b * k) hd
  cases place? with
  | some _ =>
    refine ⟨by linarith [h.1, Nat.add_mul c k d, Nat.le_mul_of_pos_right k hd], ?_⟩
    have h2 := h.2
    push_cast [Nat.add_mul, Nat.mul_assoc] at had h2 ⊢
    linarith
  | none =>
    dsimp only [AllowanceBound] at h ⊢
    push_cast [Nat.add_mul, Nat.mul_assoc] at had h ⊢
    linarith

theorem AllowanceBound.add_const {d a b c t L : ℕ}
    (hd : 1 ≤ d) (extra : ℕ) {place? : Option ℕ}
    (h : AllowanceBound d a b c t place? L) :
    AllowanceBound d (a + extra) b c t place? (extra + L) := by
  have hex : extra ≤ extra * d := Nat.le_mul_of_pos_right extra hd
  cases place? with
  | some _ =>
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    push_cast at hex h2 ⊢; linarith
  | none =>
    dsimp only [AllowanceBound] at h ⊢
    push_cast at hex h ⊢; linarith

/-- Pure-arithmetic clock-difference telescoping helper after [OpenAI2026LogSpace, Theorem 10.9]
(not a machine-space bound; see #9181). -/
theorem AllowanceBound.comp_child {d a₁ a₂ b c₁ c₂ t u w L : ℕ}
    (hd : 1 ≤ d) (retBits : ℕ)
    (hu : u ≤ t + c₁ * d)
    (hw : (w : ℤ) ≤ ((a₁ * d : ℕ) : ℤ) + (b : ℤ) * ((t : ℤ) - (u : ℤ)))
    {place? : Option ℕ}
    (hChild : AllowanceBound d a₂ b c₂ u place? L) :
    AllowanceBound d (a₁ + a₂ + retBits) b (c₁ + c₂) t place? (w + retBits + L) := by
  have hret : retBits ≤ retBits * d := Nat.le_mul_of_pos_right retBits hd
  cases place? with
  | some _ =>
    refine ⟨by linarith [hu, hChild.1, Nat.add_mul c₁ c₂ d], ?_⟩
    have h2 := hChild.2
    push_cast at hw h2 hret ⊢
    linarith
  | none =>
    dsimp only [AllowanceBound] at hChild ⊢
    push_cast at hw hChild hret ⊢
    linarith

end AllowanceAccounting

section StreamSchedules

/-- Uncompiled conditional query schedule for an exact signed-digit stream at slack `slack ≥ 1`.
This is an intermediate query-semantics and lookahead helper after, and not a formalization of,
[OpenAI2026LogSpace, Theorem 10.9] (native space realization is tracked in #9181): it packages
exact signed-digit emission (`emits_signed`, `emits_exact`) and digit-query place lookahead
(`j ≤ t + lookaheadCoeff * slack`) over host `QueryProg` trees, without certifying uniformity,
computability, query counts, or Turing-machine workspace. -/
structure StreamSchedule (Op : Type u) (Struct : Type v) where
  /-- Slack parameter `d ≥ 1` scaling the digit-query lookahead bound. -/
  slack : ℕ
  slack_pos : 1 ≤ slack
  /-- Precondition on operand streams and structural leaves. -/
  ValidEnv : (Op → ℕ → ℤ) → (Struct → Bool) → Prop
  /-- Exact real value in `[-1, 1]` represented by the emitted stream. -/
  targetVal : (Op → ℝ) → (Struct → Bool) → ℝ
  /-- Uncompiled deterministic conditional query tree emitting place `t`. -/
  digitProg : ℕ → QueryProg Op Struct ℤ
  /-- Lookahead multiplier `c` bounding every executed digit query by `j ≤ t + c * slack`. -/
  lookaheadCoeff : ℕ
  abs_targetVal_le_one :
    ∀ {env sEnv}, ValidEnv env sEnv → |targetVal (fun op => streamVal (env op)) sEnv| ≤ 1
  emits_signed :
    ∀ {env sEnv}, ValidEnv env sEnv → IsSignedStream (fun t => (digitProg t).eval env sEnv)
  emits_exact :
    ∀ {env sEnv}, ValidEnv env sEnv →
      streamVal (fun t => (digitProg t).eval env sEnv) =
        targetVal (fun op => streamVal (env op)) sEnv
  lookahead :
    ∀ (t : ℕ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ},
      QueryEvent.digit op j ∈ (digitProg t).activeQueries env sEnv →
      j ≤ t + lookaheadCoeff * slack

namespace StreamSchedule

/-- Emitted digits of a `StreamSchedule` form a normalized signed stream in `[-1, 1]` whenever
`S.ValidEnv env sEnv`. -/
theorem emits_norm {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) {env : Op → ℕ → ℤ} {sEnv : Struct → Bool}
    (hV : S.ValidEnv env sEnv) :
    IsNormSignedStream (fun t => (S.digitProg t).eval env sEnv) :=
  ⟨S.emits_signed hV, by rw [S.emits_exact hV]; exact S.abs_targetVal_le_one hV⟩

/-- Strengthen the environment precondition of a `StreamSchedule`. -/
@[expose] noncomputable def weakenValid {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) (V' : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (hV : ∀ {env sEnv}, V' env sEnv → S.ValidEnv env sEnv) :
    StreamSchedule Op Struct where
  slack := S.slack
  slack_pos := S.slack_pos
  ValidEnv := V'
  targetVal := S.targetVal
  digitProg := S.digitProg
  lookaheadCoeff := S.lookaheadCoeff
  abs_targetVal_le_one h := S.abs_targetVal_le_one (hV h)
  emits_signed h := S.emits_signed (hV h)
  emits_exact h := S.emits_exact (hV h)
  lookahead := S.lookahead

/-- Rewrite the mathematical `targetVal` of a `StreamSchedule` on valid environments. -/
@[expose] noncomputable def congrTarget {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) (T' : (Op → ℝ) → (Struct → Bool) → ℝ)
    (hT : ∀ {env sEnv}, S.ValidEnv env sEnv →
      S.targetVal (fun op => streamVal (env op)) sEnv =
        T' (fun op => streamVal (env op)) sEnv) :
    StreamSchedule Op Struct where
  slack := S.slack
  slack_pos := S.slack_pos
  ValidEnv := S.ValidEnv
  targetVal := T'
  digitProg := S.digitProg
  lookaheadCoeff := S.lookaheadCoeff
  abs_targetVal_le_one h := by rw [← hT h]; exact S.abs_targetVal_le_one h
  emits_signed := S.emits_signed
  emits_exact h := by rw [S.emits_exact h, hT h]
  lookahead := S.lookahead

/-- Uncompiled stage-composition helper after, and not a formalization of,
[OpenAI2026LogSpace, Theorem 10.9] (native space realization is tracked in #9181): substituting
child `StreamSchedule`s whose lookahead coefficients are uniformly bounded by `cC` preserves exact
signed-digit stream evaluation and adds lookahead coefficients (`parent.lookaheadCoeff + cC`),
without certifying uniformity, computability, or Turing-machine workspace. -/
@[expose] noncomputable def compOfLookahead {Op₁ : Type u} {Op₂ : Type u'} {Struct : Type v}
    (parent : StreamSchedule Op₁ Struct)
    (child : Op₁ → StreamSchedule Op₂ Struct)
    (cC : ℕ)
    (hSlack : ∀ op, (child op).slack = parent.slack)
    (hLookahead : ∀ op, (child op).lookaheadCoeff ≤ cC) :
    StreamSchedule Op₂ Struct where
  slack := parent.slack
  slack_pos := parent.slack_pos
  ValidEnv := fun env₂ sEnv =>
    (∀ op, (child op).ValidEnv env₂ sEnv) ∧
      parent.ValidEnv (fun op u => ((child op).digitProg u).eval env₂ sEnv) sEnv
  targetVal := fun val₂ sEnv =>
    parent.targetVal (fun op => (child op).targetVal val₂ sEnv) sEnv
  digitProg := fun t =>
    (parent.digitProg t).substDigits (fun op u => (child op).digitProg u)
  lookaheadCoeff := parent.lookaheadCoeff + cC
  abs_targetVal_le_one := by
    rintro env₂ sEnv ⟨hCh, hPar⟩
    have heq : (fun op => (child op).targetVal (fun op₂ => streamVal (env₂ op₂)) sEnv) =
        fun op => streamVal (fun u => ((child op).digitProg u).eval env₂ sEnv) :=
      funext fun op => ((child op).emits_exact (hCh op)).symm
    rw [heq]
    exact parent.abs_targetVal_le_one hPar
  emits_signed := by
    rintro env₂ sEnv ⟨_, hPar⟩
    simp_rw [QueryProg.eval_substDigits]
    exact parent.emits_signed hPar
  emits_exact := by
    rintro env₂ sEnv ⟨hCh, hPar⟩
    simp_rw [QueryProg.eval_substDigits]
    rw [parent.emits_exact hPar]
    exact congrArg (parent.targetVal · sEnv)
      (funext fun op => (child op).emits_exact (hCh op))
  lookahead := by
    intro t env₂ sEnv op₂ j hev
    rcases QueryProg.mem_activeQueries_substDigits _ _ _ _ hev with
      ⟨_, _, hEq⟩ | ⟨op₁, u, hd, hevC⟩
    · nomatch hEq
    · have hu := parent.lookahead t _ sEnv hd
      have hj := (child op₁).lookahead u env₂ sEnv hevC
      rw [hSlack op₁] at hj
      have hc : (child op₁).lookaheadCoeff * parent.slack ≤ cC * parent.slack :=
        Nat.mul_le_mul_right _ (hLookahead op₁)
      rw [Nat.add_mul]
      omega

/-- Structural-leaf conditional branch between two `StreamSchedule`s (uncompiled query-schedule
helper after [OpenAI2026LogSpace, Section 10.5, Lemma 10.6]; see #9181). Only the branch selected
by `sEnv sOp` is evaluated or required to satisfy `ValidEnv`. -/
@[expose] noncomputable def condStruct {Op : Type u} {Struct : Type v}
    (sOp : Struct) (onTrue onFalse : StreamSchedule Op Struct)
    (hSlack : onFalse.slack = onTrue.slack) :
    StreamSchedule Op Struct where
  slack := onTrue.slack
  slack_pos := onTrue.slack_pos
  ValidEnv := fun env sEnv =>
    (sEnv sOp = true → onTrue.ValidEnv env sEnv) ∧
      (sEnv sOp = false → onFalse.ValidEnv env sEnv)
  targetVal := fun val sEnv =>
    if sEnv sOp then onTrue.targetVal val sEnv else onFalse.targetVal val sEnv
  digitProg := fun t =>
    .queryStruct sOp fun b => if b then onTrue.digitProg t else onFalse.digitProg t
  lookaheadCoeff := max onTrue.lookaheadCoeff onFalse.lookaheadCoeff
  abs_targetVal_le_one := by
    rintro env sEnv ⟨hT, hF⟩
    cases hs : sEnv sOp <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact onFalse.abs_targetVal_le_one (hF hs)
    · exact onTrue.abs_targetVal_le_one (hT hs)
  emits_signed := by
    rintro env sEnv ⟨hT, hF⟩
    cases hs : sEnv sOp <;>
      simpa only [QueryProg.eval, hs, Bool.false_eq_true, ↓reduceIte] using
        (by first | exact onFalse.emits_signed (hF hs)
                  | exact onTrue.emits_signed (hT hs))
  emits_exact := by
    rintro env sEnv ⟨hT, hF⟩
    cases hs : sEnv sOp <;>
      simpa only [QueryProg.eval, hs, Bool.false_eq_true, ↓reduceIte] using
        (by first | exact onFalse.emits_exact (hF hs)
                  | exact onTrue.emits_exact (hT hs))
  lookahead := by
    intro t env sEnv op j hev
    simp only [QueryProg.activeQueries, List.mem_cons] at hev
    rcases hev with hEq | hevRest
    · nomatch hEq
    · cases hs : sEnv sOp <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hevRest
      · have hF := onFalse.lookahead t env sEnv hevRest
        rw [hSlack] at hF
        exact hF.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) t)
      · exact (onTrue.lookahead t env sEnv hevRest).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) t)

end StreamSchedule

/-- Uncompiled clock-zero finite Boolean query schedule at slack `slack ≥ 1`. This is an
intermediate query-semantics and lookahead helper after, and not a formalization of,
[OpenAI2026LogSpace, Lemma 10.8] (native space realization is tracked in #9181): it records the
digit-query lookahead bound `j ≤ lookaheadCoeff * slack` on executed queries without certifying
uniformity, computability, query counts, or Turing-machine workspace. -/
structure BoolSchedule (Op : Type u) (Struct : Type v) where
  /-- Slack parameter `d ≥ 1` scaling the clock-zero lookahead bound. -/
  slack : ℕ
  slack_pos : 1 ≤ slack
  /-- Uncompiled deterministic conditional query tree computing the Boolean test. -/
  prog : QueryProg Op Struct Bool
  /-- Lookahead multiplier `c` bounding every executed digit query by `j ≤ c * slack`. -/
  lookaheadCoeff : ℕ
  lookahead :
    ∀ (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ},
      QueryEvent.digit op j ∈ prog.activeQueries env sEnv →
      j ≤ lookaheadCoeff * slack

end StreamSchedules

section StreamingBuildingBlocks

/-- Lift a mod-16 approximation residue query tree `resProg` (`(resProg s).eval = N s % 16`) to an
exact difference-digit query tree via `decodeDiffResidue 4` (after [OpenAI2026LogSpace,
Lemma 10.1]). -/
@[expose] def diffDigitProg {Op : Type u} {Struct : Type v}
    (resProg : ℕ → QueryProg Op Struct ℤ) : ℕ → QueryProg Op Struct ℤ
  | 0 => (resProg 0).map (fun rCurr => decodeDiffResidue 4 rCurr 0 0)
  | t + 1 =>
      (resProg (t + 1)).bind fun rCurr =>
        (resProg t).map fun rPrev =>
          decodeDiffResidue 4 rCurr rPrev (t + 1)

theorem eval_diffDigitProg {Op : Type u} {Struct : Type v}
    (resProg : ℕ → QueryProg Op Struct ℤ) (N : ℕ → ℤ) {z : ℝ}
    (hz : |z| ≤ 1) (hN : IsScaledApprox z N)
    {env : Op → ℕ → ℤ} {sEnv : Struct → Bool}
    (hRes : ∀ s, (resProg s).eval env sEnv = N s % 16) (t : ℕ) :
    (diffDigitProg resProg t).eval env sEnv = diffDigit N t := by
  have h16 : (16 : ℤ) = (2 : ℤ) ^ (4 : ℕ) := by decide
  cases t with
  | zero =>
    simpa only [diffDigitProg, QueryProg.eval_map, hRes 0, h16, decodeDiffResidue] using
      decodeDiffResidue_eq_diffDigit (by decide : 4 ≤ 4) hz hN 0
  | succ t =>
    simpa only [diffDigitProg, QueryProg.eval_bind, QueryProg.eval_map, hRes, h16,
      Nat.add_sub_cancel] using
      decodeDiffResidue_eq_diffDigit (by decide : 4 ≤ 4) hz hN (t + 1)

theorem lookahead_diffDigitProg {Op : Type u} {Struct : Type v} {d c : ℕ}
    (resProg : ℕ → QueryProg Op Struct ℤ)
    (hLook : ∀ (s : ℕ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ},
      QueryEvent.digit op j ∈ (resProg s).activeQueries env sEnv → j ≤ s + c * d)
    (t : ℕ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ (diffDigitProg resProg t).activeQueries env sEnv) :
    j ≤ t + c * d := by
  cases t with
  | zero =>
    simp only [diffDigitProg, QueryProg.activeQueries_map] at hev
    exact hLook 0 env sEnv hev
  | succ t =>
    simp only [diffDigitProg, QueryProg.activeQueries_bind, QueryProg.activeQueries_map,
      List.mem_append] at hev
    rcases hev with hev₁ | hev₀
    · exact hLook (t + 1) env sEnv hev₁
    · exact (hLook t env sEnv hev₀).trans (by omega)

/-- Package any mod-16 scaled-approximation residue query tree with bounded digit-place lookahead
into an uncompiled `StreamSchedule` (not a machine-space certificate; see #9181). -/
@[expose] noncomputable def scheduleOfMod16Prog {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d)
    (ValidEnv : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (targetVal : (Op → ℝ) → (Struct → Bool) → ℝ)
    (N : (Op → ℕ → ℤ) → (Struct → Bool) → ℕ → ℤ)
    (resProg : ℕ → QueryProg Op Struct ℤ)
    (c : ℕ)
    (hBound : ∀ {env sEnv}, ValidEnv env sEnv →
      |targetVal (fun op => streamVal (env op)) sEnv| ≤ 1)
    (hApprox : ∀ {env sEnv}, ValidEnv env sEnv →
      IsScaledApprox (targetVal (fun op => streamVal (env op)) sEnv) (N env sEnv))
    (hEval : ∀ {env sEnv}, ValidEnv env sEnv → ∀ s,
      (resProg s).eval env sEnv = N env sEnv s % 16)
    (hLook : ∀ (s : ℕ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ},
      QueryEvent.digit op j ∈ (resProg s).activeQueries env sEnv → j ≤ s + c * d) :
    StreamSchedule Op Struct where
  slack := d
  slack_pos := hd
  ValidEnv := ValidEnv
  targetVal := targetVal
  digitProg := diffDigitProg resProg
  lookaheadCoeff := c
  abs_targetVal_le_one := hBound
  emits_signed hV := by
    simp_rw [eval_diffDigitProg resProg (N _ _) (hBound hV) (hApprox hV) (hEval hV)]
    exact diffDigit_isSignedStream (hBound hV) (hApprox hV)
  emits_exact hV := by
    simp_rw [eval_diffDigitProg resProg (N _ _) (hBound hV) (hApprox hV) (hEval hV)]
    exact streamVal_diffDigit (hBound hV) (hApprox hV)
  lookahead t env sEnv _ _ hev := lookahead_diffDigitProg resProg hLook t env sEnv hev

/-- Tail-recursive modular Horner scan over `rem` consecutive digits starting at `idx`. -/
@[expose] def scanModAux {Op : Type u} {Struct : Type v} (op : Op) (W idx : ℕ) :
    ℕ → ℤ → QueryProg Op Struct ℤ
  | 0, acc => .ret (acc % (2 : ℤ) ^ W)
  | rem + 1, acc =>
      .queryDigit op idx fun d =>
        scanModAux op W (idx + 1) rem ((2 * acc + d) % (2 : ℤ) ^ W)

private def windowModFold (x : ℕ → ℤ) (M : ℤ) (idx : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc % M
  | rem + 1, acc => windowModFold x M (idx + 1) rem ((2 * acc + x idx) % M)

private theorem windowModFold_snoc (x : ℕ → ℤ) (M : ℤ) (idx rem : ℕ) (acc : ℤ) :
    windowModFold x M idx (rem + 1) acc =
      (2 * windowModFold x M idx rem acc + x (idx + rem)) % M := by
  induction rem generalizing idx acc with
  | zero =>
    simp only [windowModFold, Nat.add_zero, Int.emod_emod]
    conv_rhs => rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  | succ rem ih =>
    simpa only [windowModFold, show idx + 1 + rem = idx + (rem + 1) by omega] using
      ih (idx + 1) ((2 * acc + x idx) % M)

private theorem eval_scanModAux {Op : Type u} {Struct : Type v} (op : Op) (W idx rem : ℕ)
    (acc : ℤ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (scanModAux op W idx rem acc).eval env sEnv =
      windowModFold (env op) ((2 : ℤ) ^ W) idx rem acc := by
  induction rem generalizing idx acc with
  | zero => rfl
  | succ rem ih => exact ih _ _

private theorem windowModFold_eq_sum (x : ℕ → ℤ) (M : ℤ) (lo m : ℕ) :
    windowModFold x M lo m 0 =
      (∑ j ∈ Ico lo (lo + m), x j * (2 : ℤ) ^ (lo + m - 1 - j)) % M := by
  induction m with
  | zero => simp [windowModFold]
  | succ m ih =>
    rw [windowModFold_snoc, ih]
    have hsum : ∑ j ∈ Ico lo (lo + (m + 1)), x j * (2 : ℤ) ^ (lo + (m + 1) - 1 - j) =
        2 * (∑ j ∈ Ico lo (lo + m), x j * (2 : ℤ) ^ (lo + m - 1 - j)) + x (lo + m) := by
      rw [show lo + (m + 1) = (lo + m) + 1 by omega, sum_Ico_succ_top (Nat.le_add_right lo m),
        show lo + m + 1 - 1 - (lo + m) = 0 by omega, pow_zero, mul_one, mul_sum]
      refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
      have hjlt : j < lo + m := (mem_Ico.mp hj).2
      rw [show lo + m + 1 - 1 - j = (lo + m - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hsum, Int.add_emod, Int.mul_emod (2 : ℤ), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]

/-- Uncompiled windowed low-residue reader computing `intPrefix (env op) K % 2 ^ W` by querying
digits in `Ico (K + 1 - W) (K + 1)` (helper after [OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def windowPrefixModProg {Op : Type u} {Struct : Type v} (op : Op) (W K : ℕ) :
    QueryProg Op Struct ℤ :=
  let lo := K + 1 - W
  scanModAux op W lo (K + 1 - lo) 0

theorem eval_windowPrefixModProg {Op : Type u} {Struct : Type v} (op : Op) (W K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (windowPrefixModProg op W K).eval env sEnv = intPrefix (env op) K % (2 : ℤ) ^ W := by
  have hadd : K + 1 - W + (K + 1 - (K + 1 - W)) = K + 1 := Nat.add_sub_of_le (Nat.sub_le _ _)
  simp only [windowPrefixModProg, eval_scanModAux, windowModFold_eq_sum, hadd,
    Nat.add_sub_cancel, intPrefix_emod_eq_windowPrefix_emod]; rfl

theorem mem_activeQueries_windowPrefixModProg {Op : Type u} {Struct : Type v} (op : Op) (W K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (windowPrefixModProg op W K).activeQueries env sEnv) :
    ∃ j ≤ K, ev = .digit op j := by
  have haux : ∀ idx rem acc,
      ev ∈ (scanModAux op W idx rem acc).activeQueries env sEnv →
      ∃ j < idx + rem, ev = .digit op j := by
    intro idx rem
    induction rem generalizing idx with
    | zero => intro _ h; nomatch h
    | succ rem ih =>
      intro _ h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨idx, by omega, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih (idx + 1) _ h
        exact ⟨j, by omega, rfl⟩
  obtain ⟨j, hj, rfl⟩ := haux (K + 1 - W) (K + 1 - (K + 1 - W)) 0 hev
  exact ⟨j, by omega, rfl⟩

/-- Uncompiled top-down prefix comparison query tree computing `cmpPrefix (env op₁) (env op₂) K`
over places `0, ..., K` (helper after [OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def cmpPrefixProg {Op : Type u} {Struct : Type v} (op₁ op₂ : Op) :
    ℕ → QueryProg Op Struct ℤ
  | 0 =>
      .queryDigit op₁ 0 fun d₁ =>
        .queryDigit op₂ 0 fun d₂ =>
          .ret (cmpStep 0 (d₁ - d₂))
  | K + 1 =>
      (cmpPrefixProg op₁ op₂ K).bind fun state =>
        .queryDigit op₁ (K + 1) fun d₁ =>
          .queryDigit op₂ (K + 1) fun d₂ =>
            .ret (cmpStep state (d₁ - d₂))

theorem eval_cmpPrefixProg {Op : Type u} {Struct : Type v} (op₁ op₂ : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (cmpPrefixProg op₁ op₂ K).eval env sEnv = cmpPrefix (env op₁) (env op₂) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [cmpPrefixProg, QueryProg.eval_bind, QueryProg.eval, ih, cmpPrefix]

theorem mem_activeQueries_cmpPrefixProg {Op : Type u} {Struct : Type v} (op₁ op₂ : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (cmpPrefixProg op₁ op₂ K).activeQueries env sEnv) :
    ∃ op j, j ≤ K ∧ ev = .digit op j := by
  induction K generalizing ev with
  | zero =>
    simp only [cmpPrefixProg, QueryProg.activeQueries, List.mem_cons, List.not_mem_nil,
      or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨op₁, 0, le_rfl, rfl⟩
    · exact ⟨op₂, 0, le_rfl, rfl⟩
  | succ K ih =>
    simp only [cmpPrefixProg, QueryProg.activeQueries_bind, QueryProg.activeQueries,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev₀ | rfl | rfl
    · obtain ⟨op, j, hj, rfl⟩ := ih hev₀
      exact ⟨op, j, by omega, rfl⟩
    · exact ⟨op₁, K + 1, le_rfl, rfl⟩
    · exact ⟨op₂, K + 1, le_rfl, rfl⟩

/-- Uncompiled top-down prefix comparator query tree comparing `env op` against a fixed digit
sequence `bound` through place `K` (helper after [OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def cmpWithConstProg {Op : Type u} {Struct : Type v} (op : Op) (bound : ℕ → ℤ) :
    ℕ → QueryProg Op Struct ℤ
  | 0 =>
      .queryDigit op 0 fun d =>
        .ret (cmpStep 0 (d - bound 0))
  | K + 1 =>
      (cmpWithConstProg op bound K).bind fun state =>
        .queryDigit op (K + 1) fun d =>
          .ret (cmpStep state (d - bound (K + 1)))

theorem eval_cmpWithConstProg {Op : Type u} {Struct : Type v} (op : Op) (bound : ℕ → ℤ) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (cmpWithConstProg op bound K).eval env sEnv = cmpPrefix (env op) bound K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [cmpWithConstProg, QueryProg.eval_bind, QueryProg.eval, ih, cmpPrefix]

theorem mem_activeQueries_cmpWithConstProg {Op : Type u} {Struct : Type v} (op : Op)
    (bound : ℕ → ℤ) (K : ℕ) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (cmpWithConstProg op bound K).activeQueries env sEnv) :
    ∃ j ≤ K, ev = .digit op j := by
  induction K generalizing ev with
  | zero =>
    simp only [cmpWithConstProg, QueryProg.activeQueries, List.mem_cons, List.not_mem_nil,
      or_false] at hev
    rcases hev; exact ⟨0, le_rfl, rfl⟩
  | succ K ih =>
    simp only [cmpWithConstProg, QueryProg.activeQueries_bind, QueryProg.activeQueries,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev₀ | rfl
    · obtain ⟨j, hj, rfl⟩ := ih hev₀
      exact ⟨j, by omega, rfl⟩
    · exact ⟨K + 1, le_rfl, rfl⟩

private def cmpIter (stepFn : ℤ → ℤ → ℤ) (δFn : ℕ → ℤ) (idx : ℕ) : ℕ → ℤ → ℤ
  | 0, state => state
  | rem + 1, state => cmpIter stepFn δFn (idx + 1) rem (stepFn state (δFn idx))

private theorem cmpIter_snoc (stepFn : ℤ → ℤ → ℤ) (δFn : ℕ → ℤ) (idx rem : ℕ) (state : ℤ) :
    cmpIter stepFn δFn idx (rem + 1) state =
      stepFn (cmpIter stepFn δFn idx rem state) (δFn (idx + rem)) := by
  induction rem generalizing idx state with
  | zero => simp [cmpIter]
  | succ rem ih =>
    simpa only [cmpIter, show idx + 1 + rem = idx + (rem + 1) by omega] using
      ih (idx + 1) (stepFn state (δFn idx))

/-- Tail-recursive buffered comparator query tree for `bufferedTest` (`2 s - 3 u` clamped to
`[-31, 31]`). -/
@[expose] def cmpBufferedAux {Op : Type u} {Struct : Type v} (opS opU : Op) (idx : ℕ) :
    ℕ → ℤ → QueryProg Op Struct ℤ
  | 0, state => .ret state
  | rem + 1, state =>
      .queryDigit opS idx fun dS =>
        .queryDigit opU idx fun dU =>
          cmpBufferedAux opS opU (idx + 1) rem (cmpBufferedStep state (2 * dS - 3 * dU))

/-- Uncompiled buffered comparator query tree computing `cmpBuffered (env opS) (env opU) K` across
places `0, ..., K`. -/
@[expose] def cmpBufferedProg {Op : Type u} {Struct : Type v} (opS opU : Op) (K : ℕ) :
    QueryProg Op Struct ℤ :=
  cmpBufferedAux opS opU 0 (K + 1) 0

/-- Uncompiled clock-zero query tree evaluating `bufferedTest M R (env opS) (env opU)` at cutoff
`K = M + R + 7` (helper after [OpenAI2026LogSpace, Lemma 10.8]; see #9181). -/
@[expose] def bufferedTestProg {Op : Type u} {Struct : Type v} (opS opU : Op) (M R : ℕ) :
    QueryProg Op Struct Bool :=
  (cmpBufferedProg opS opU (M + R + 7)).map (fun c => decide (0 < c))

theorem eval_cmpBufferedProg {Op : Type u} {Struct : Type v} (opS opU : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (cmpBufferedProg opS opU K).eval env sEnv = cmpBuffered (env opS) (env opU) K := by
  have haux : ∀ idx rem state,
      (cmpBufferedAux opS opU idx rem state).eval env sEnv =
        cmpIter cmpBufferedStep (fun j => 2 * env opS j - 3 * env opU j) idx rem state := by
    intro idx rem state
    induction rem generalizing idx state with
    | zero => rfl
    | succ rem ih => exact ih _ _
  rw [cmpBufferedProg, haux]
  induction K with
  | zero => simp [cmpIter, cmpBuffered]
  | succ K ih => rw [cmpIter_snoc, Nat.zero_add, ih, cmpBuffered]

theorem eval_bufferedTestProg {Op : Type u} {Struct : Type v} (opS opU : Op) (M R : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (bufferedTestProg opS opU M R).eval env sEnv = bufferedTest M R (env opS) (env opU) := by
  unfold bufferedTestProg bufferedTest
  rw [QueryProg.eval_map, eval_cmpBufferedProg]

/-- Uncompiled query-schedule helper after, and not a formalization of,
[OpenAI2026LogSpace, Lemma 10.8] (native space realization is tracked in #9181): when
`M + R ≤ κ * d`, `bufferedTestProg` queries only digit places `j ≤ M + R + 7 ≤ (κ + 7) * d`.
No uniformity or machine workspace bound is claimed. -/
@[expose] def bufferedTestSchedule {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (opS opU : Op) (M R κ : ℕ) (hMR : M + R ≤ κ * d) :
    BoolSchedule Op Struct where
  slack := d
  slack_pos := hd
  prog := bufferedTestProg opS opU M R
  lookaheadCoeff := κ + 7
  lookahead := by
    intro env sEnv op j hev
    rw [bufferedTestProg, QueryProg.activeQueries_map, cmpBufferedProg] at hev
    have haux : ∀ idx rem state,
        QueryEvent.digit op j ∈ (cmpBufferedAux opS opU idx rem state).activeQueries env sEnv →
        j < idx + rem := by
      intro idx rem
      induction rem generalizing idx with
      | zero => intro state h; nomatch h
      | succ rem ih =>
        intro state h
        simp only [cmpBufferedAux, QueryProg.activeQueries, List.mem_cons] at h
        rcases h with h1 | h2 | h
        · cases h1; omega
        · cases h2; omega
        · have hj := ih (idx + 1) _ h; omega
    have hj := haux 0 ((M + R + 7) + 1) 0 hev
    have h7 : 7 ≤ 7 * d := Nat.le_mul_of_pos_right 7 hd
    rw [Nat.add_mul]; omega

theorem bufferedTestSchedule_true_of_two_mul_lt {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (opS opU : Op) {M R κ : ℕ} (hMR : M + R ≤ κ * d)
    {env : Op → ℕ → ℤ} (sEnv : Struct → Bool)
    (hs : IsSignedStream (env opS)) (hu : IsSignedStream (env opU))
    {sVal uVal ρ : ℝ} (hsVal : sVal = (2 : ℝ) ^ M * streamVal (env opS))
    (huVal : uVal = (2 : ℝ) ^ M * streamVal (env opU))
    (hρ : 1 / (2 : ℝ) ^ R ≤ ρ) (huρ : ρ ≤ uVal) (hlt : 2 * uVal < sVal) :
    (bufferedTestSchedule d hd opS opU M R κ hMR).prog.eval env sEnv = true := by
  change (bufferedTestProg opS opU M R).eval env sEnv = true
  rw [eval_bufferedTestProg]
  exact bufferedTest_eq_true_of_two_mul_lt hs hu hsVal huVal hρ huρ hlt

theorem bufferedTestSchedule_false_of_le {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (opS opU : Op) {M R κ : ℕ} (hMR : M + R ≤ κ * d)
    {env : Op → ℕ → ℤ} (sEnv : Struct → Bool)
    (hs : IsSignedStream (env opS)) (hu : IsSignedStream (env opU))
    {sVal uVal ρ : ℝ} (hsVal : sVal = (2 : ℝ) ^ M * streamVal (env opS))
    (huVal : uVal = (2 : ℝ) ^ M * streamVal (env opU))
    (hρ : 1 / (2 : ℝ) ^ R ≤ ρ) (huρ : ρ ≤ uVal) (hle : sVal ≤ uVal) :
    (bufferedTestSchedule d hd opS opU M R κ hMR).prog.eval env sEnv = false := by
  change (bufferedTestProg opS opU M R).eval env sEnv = false
  rw [eval_bufferedTestProg]
  exact bufferedTest_eq_false_of_le hs hu hsVal huVal hρ huρ hle

end StreamingBuildingBlocks

end Cslib.StreamArithmetic
