/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.Interface
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncompiled stream query schedules for arithmetic primitives

This module constructs uncompiled `StreamSchedule` exact-evaluation and digit-lookahead helpers as
intermediate steps after, and not formalizations of,
[OpenAI2026LogSpace, Sections 10.2--10.6, Lemmas 10.3--10.7]. Native Turing-machine or
counter-program space realization remains open and is tracked in #9181.

Because `QueryProg` continuations are arbitrary host Lean functions, every `StreamSchedule` below
certifies only exact signed-digit stream evaluation (`emits_signed`, `emits_exact`) and
digit-query index lookahead (`j ≤ t + lookaheadCoeff * slack`); no uniformity, computability, or
machine workspace bound is claimed.

* **Variables, rational constants, negation, and structural guards**:
  `Cslib.StreamArithmetic.varSchedule`, `Cslib.StreamArithmetic.ratSchedule`,
  `Cslib.StreamArithmetic.StreamSchedule.neg`, and
  `Cslib.StreamArithmetic.StreamSchedule.guardStruct`.
* **Elementary operations and shift-clip** (after Lemmas 10.3 & 10.7):
  `Cslib.StreamArithmetic.pairAvgSchedule`, `Cslib.StreamArithmetic.maxSchedule`,
  `Cslib.StreamArithmetic.minSchedule`, `Cslib.StreamArithmetic.shiftClipSchedule`, and direct
  schedule combinators `Cslib.StreamArithmetic.StreamSchedule.pairAvg`,
  `Cslib.StreamArithmetic.StreamSchedule.max`, `Cslib.StreamArithmetic.StreamSchedule.min`, and
  `Cslib.StreamArithmetic.StreamSchedule.shiftClip`.
* **Balanced binary-tree averages** (after Lemma 10.7):
  `Cslib.StreamArithmetic.balancedAvgPrimSchedule` and `Cslib.StreamArithmetic.balancedAvgSchedule`
  averaging `2 ^ r` streams (`r ≤ κ * d`) with lookahead `j ≤ t + 4 * r ≤ t + (4 * κ) * d`.
* **Minimum-index dyadic band multiplication** (after Lemma 10.4):
  `Cslib.StreamArithmetic.mulSchedule` and `Cslib.StreamArithmetic.StreamSchedule.mul` with
  lookahead `j ≤ t + 16 * d`.
* **Early-word reciprocal on `[1 / 4, 1]` and unit prefix clamping** (after Section 10.4,
  Lemma 10.5): `Cslib.StreamArithmetic.clipUnitPrefix`,
  `Cslib.StreamArithmetic.clippedUnitPrefixProg`, `Cslib.StreamArithmetic.recip64Schedule`, and
  `Cslib.StreamArithmetic.StreamSchedule.recip64`.
* **Zero-padded detector rank** (after Lemma 10.6 and Sections 4.2, 8.2):
  `Cslib.StreamArithmetic.zeroPaddedRankListSchedule` and
  `Cslib.StreamArithmetic.zeroPaddedRankFinsetSchedule`, computing `Finset.kthLargest` (clamping
  negative order statistics up to `0`) with lookahead `j ≤ t + 4 * d`.

## Main definitions

* `Cslib.StreamArithmetic.varSchedule`, `Cslib.StreamArithmetic.ratSchedule`,
  `Cslib.StreamArithmetic.StreamSchedule.neg`, `Cslib.StreamArithmetic.StreamSchedule.guardStruct`.
* `Cslib.StreamArithmetic.pairAvgSchedule`, `Cslib.StreamArithmetic.maxSchedule`,
  `Cslib.StreamArithmetic.minSchedule`, `Cslib.StreamArithmetic.shiftClipSchedule`,
  `Cslib.StreamArithmetic.balancedAvgPrimSchedule`, `Cslib.StreamArithmetic.balancedAvgSchedule`.
* `Cslib.StreamArithmetic.mulSchedule`, `Cslib.StreamArithmetic.recip64Schedule`,
  `Cslib.StreamArithmetic.clipUnitPrefix`, `Cslib.StreamArithmetic.clippedUnitPrefixProg`.
* `Cslib.StreamArithmetic.zeroPaddedRankListSchedule`,
  `Cslib.StreamArithmetic.zeroPaddedRankFinsetSchedule`.

## Main results

* `Cslib.StreamArithmetic.eval_pairAvgResProg`, `Cslib.StreamArithmetic.eval_maxResProg`,
  `Cslib.StreamArithmetic.eval_minResProg`, `Cslib.StreamArithmetic.eval_shiftClipResProg`.
* `Cslib.StreamArithmetic.balancedAvgDigitProg_emits`: exactness and signed-digit emission for
  depth-`r` balanced binary-tree averages.
* `Cslib.StreamArithmetic.eval_intPrefixProg`, `Cslib.StreamArithmetic.eval_clippedUnitPrefixProg`,
  `Cslib.StreamArithmetic.clipUnitPrefix_le_two_pow`,
  `Cslib.StreamArithmetic.abs_clipUnitPrefix_div_sub_streamVal_le`,
  `Cslib.StreamArithmetic.eval_recip64ResProg`.
* `Cslib.StreamArithmetic.eval_zeroPaddedRankListResProg`: exact mod-16 residue evaluation for
  zero-padded `Finset.kthLargest` over duplicate-free lists.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 10.2--10.6 (after Lemmas 10.3--10.7; 23 September 2026, revision `7ef5c0cc`,
  not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream Finset

universe u u' v w

/-! ## Variables, rational constants, negation, and structural guards -/

section BasicPrimitives

/-- Exact negation of a signed-digit stream negates its real value. -/
theorem streamVal_neg_eq (x : ℕ → ℤ) : streamVal (fun j => -x j) = -streamVal x := by
  simpa only [streamVal, Int.cast_neg, neg_div] using tsum_neg

/-- Identity `StreamSchedule` reading operand `op` directly at place `t` (`lookaheadCoeff = 0`). -/
@[expose] noncomputable def varSchedule {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (op : Op) : StreamSchedule Op Struct where
  slack := d
  slack_pos := hd
  ValidEnv env _ := IsNormSignedStream (env op)
  targetVal val _ := val op
  digitProg t := .queryDigit op t .ret
  lookaheadCoeff := 0
  abs_targetVal_le_one h := h.2
  emits_signed h := h.1
  emits_exact _ := rfl
  lookahead t _ _ _ _ hev := by
    rcases List.mem_cons.mp hev with hEq | hev
    · cases hEq; exact Nat.le_add_right _ _
    · nomatch hev

/-- Constant rational `StreamSchedule` emitting `ratStream q` for any `|q| ≤ 1` with zero oracle
queries (`lookaheadCoeff = 0`). -/
@[expose] noncomputable def ratSchedule {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (q : ℚ) (hq : |q| ≤ 1) :
    StreamSchedule Op Struct where
  slack := d
  slack_pos := hd
  ValidEnv _ _ := True
  targetVal _ _ := (q : ℝ)
  digitProg t := .ret (ratStream q t)
  lookaheadCoeff := 0
  abs_targetVal_le_one _ := by exact_mod_cast hq
  emits_signed _ := ratStream_isSignedStream hq
  emits_exact _ := streamVal_ratStream hq
  lookahead _ _ _ _ _ hev := nomatch hev

/-- Exact stream negation preserving `lookaheadCoeff`. -/
@[expose] noncomputable def StreamSchedule.neg {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) : StreamSchedule Op Struct where
  slack := S.slack
  slack_pos := S.slack_pos
  ValidEnv := S.ValidEnv
  targetVal val sEnv := -S.targetVal val sEnv
  digitProg t := (S.digitProg t).map (- ·)
  lookaheadCoeff := S.lookaheadCoeff
  abs_targetVal_le_one h := (abs_neg _).trans_le (S.abs_targetVal_le_one h)
  emits_signed h := by simp_rw [QueryProg.eval_map]; exact (S.emits_signed h).neg
  emits_exact h := by simp_rw [QueryProg.eval_map]; rw [streamVal_neg_eq, S.emits_exact h]
  lookahead t env sEnv _ _ hev :=
    S.lookahead t env sEnv (QueryProg.activeQueries_map _ _ _ _ ▸ hev)

/-- Structural indicator guard emitting `S` when `sEnv sOp = true` and `0` when
`sEnv sOp = false`, requiring `S.ValidEnv` only on the active branch `sEnv sOp = true`
(uncompiled helper after [OpenAI2026LogSpace, Section 10.5]; see #9181). -/
@[expose] noncomputable def StreamSchedule.guardStruct {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) (sOp : Struct) : StreamSchedule Op Struct :=
  let zeroS := ratSchedule (Op := Op) (Struct := Struct) S.slack S.slack_pos 0 (by norm_num)
  let raw := StreamSchedule.condStruct sOp S zeroS rfl
  (raw.weakenValid
    (fun env sEnv => sEnv sOp = true → S.ValidEnv env sEnv)
    (fun h => ⟨h, fun _ => trivial⟩)).congrTarget
    (fun val sEnv => if sEnv sOp then S.targetVal val sEnv else 0)
    (fun {env sEnv} _ => by
      change (if sEnv sOp then S.targetVal (fun op => streamVal (env op)) sEnv else ((0 : ℚ) : ℝ)) =
        if sEnv sOp then S.targetVal (fun op => streamVal (env op)) sEnv else 0
      rw [Rat.cast_zero])

/-- Remap operand indices inside a `QueryProg`. -/
@[expose] def QueryProg.reindexOp {Op₁ : Type u} {Op₂ : Type u'} {Struct : Type v}
    {α : Type w} (f : Op₁ → Op₂) : QueryProg Op₁ Struct α → QueryProg Op₂ Struct α
  | .ret a => .ret a
  | .queryDigit op j next => .queryDigit (f op) j (fun d => reindexOp f (next d))
  | .queryStruct sOp next => .queryStruct sOp (fun b => reindexOp f (next b))

@[simp]
theorem QueryProg.eval_reindexOp {Op₁ : Type u} {Op₂ : Type u'} {Struct : Type v}
    {α : Type w} (f : Op₁ → Op₂) (p : QueryProg Op₁ Struct α)
    (env : Op₂ → ℕ → ℤ) (sEnv : Struct → Bool) :
    (p.reindexOp f).eval env sEnv = p.eval (fun op => env (f op)) sEnv := by
  induction p with
  | ret _ => rfl
  | queryDigit _ _ _ ih | queryStruct _ _ ih => exact ih _

theorem QueryProg.mem_activeQueries_reindexOp {Op₁ : Type u} {Op₂ : Type u'} {Struct : Type v}
    {α : Type w} (f : Op₁ → Op₂) (p : QueryProg Op₁ Struct α)
    (env : Op₂ → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op₂ Struct}
    (hev : ev ∈ (p.reindexOp f).activeQueries env sEnv) :
    (∃ sOp, QueryEvent.struct sOp ∈ p.activeQueries (fun op => env (f op)) sEnv ∧
        ev = .struct sOp) ∨
      ∃ op j, QueryEvent.digit op j ∈ p.activeQueries (fun op => env (f op)) sEnv ∧
        ev = .digit (f op) j := by
  induction p with
  | ret _ => nomatch hev
  | queryDigit op j _ ih =>
    rcases List.mem_cons.mp hev with rfl | hev
    · exact Or.inr ⟨op, j, List.mem_cons_self, rfl⟩
    · exact (ih (env (f op) j) hev).imp
        (fun ⟨sOp, hs, h⟩ => ⟨sOp, List.mem_cons_of_mem _ hs, h⟩)
        (fun ⟨o, j', hd, h⟩ => ⟨o, j', List.mem_cons_of_mem _ hd, h⟩)
  | queryStruct sOp _ ih =>
    rcases List.mem_cons.mp hev with rfl | hev
    · exact Or.inl ⟨sOp, List.mem_cons_self, rfl⟩
    · exact (ih (sEnv sOp) hev).imp
        (fun ⟨sOp', hs, h⟩ => ⟨sOp', List.mem_cons_of_mem _ hs, h⟩)
        (fun ⟨o, j', hd, h⟩ => ⟨o, j', List.mem_cons_of_mem _ hd, h⟩)

end BasicPrimitives

/-! ## Elementary binary schedules (`pairAvg`, `max`, `min`) -/

section ElementarySchedules

/-! ### Pairwise average -/

/-- Uncompiled mod-16 residue query tree for `(streamVal x + streamVal y) / 2` using 9-place low
windows (helper after [OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def pairAvgResProg {Struct : Type v} (s : ℕ) : QueryProg (Fin 2) Struct ℤ :=
  (windowPrefixModProg 0 9 (s + 4)).bind fun r₀ =>
    (windowPrefixModProg 1 9 (s + 4)).map fun r₁ =>
      ((r₀ + r₁) % 512) / 32

theorem eval_pairAvgResProg {Struct : Type v} (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (pairAvgResProg s).eval env sEnv = pairAvgApprox (env 0) (env 1) s % 16 := by
  simp only [pairAvgResProg, QueryProg.eval_bind, QueryProg.eval_map,
    eval_windowPrefixModProg, pairAvgApprox, Int.reducePow]
  rw [← Int.add_emod]
  simpa only [Nat.reduceAdd, Int.reducePow] using
    (ediv_two_pow_emod_eq (intPrefix (env 0) (s + 4) + intPrefix (env 1) (s + 4)) 4 5).symm

theorem mem_activeQueries_pairAvgResProg {Struct : Type v} (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent (Fin 2) Struct}
    (hev : ev ∈ (pairAvgResProg s).activeQueries env sEnv) :
    ∃ op j, j ≤ s + 4 ∧ ev = .digit op j := by
  simp only [pairAvgResProg, QueryProg.activeQueries_bind, QueryProg.activeQueries_map,
    List.mem_append] at hev
  rcases hev with h₀ | h₁
  · obtain ⟨j, hj, rfl⟩ := mem_activeQueries_windowPrefixModProg 0 9 (s + 4) env sEnv h₀
    exact ⟨0, j, hj, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_activeQueries_windowPrefixModProg 1 9 (s + 4) env sEnv h₁
    exact ⟨1, j, hj, rfl⟩

/-- Uncompiled pairwise-average query schedule after, and not a machine-space formalization of,
[OpenAI2026LogSpace, Lemma 10.3] (native space realization is tracked in #9181): computes
`(val 0 + val 1) / 2` with digit lookahead `j ≤ t + 4 * d`. -/
@[expose] noncomputable def pairAvgSchedule {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) :
    StreamSchedule (Fin 2) Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => ∀ i, IsNormSignedStream (env i))
    (fun val _ => (val 0 + val 1) / 2)
    (fun env _ => pairAvgApprox (env 0) (env 1))
    pairAvgResProg 4
    (fun {env _} hV => by
      have h0 := (hV 0).2
      have h1 := (hV 1).2
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (streamVal (env 0)) (streamVal (env 1))])
    (fun hV => pairAvgApprox_isScaledApprox (hV 0).1 (hV 1).1)
    (fun _ s => eval_pairAvgResProg s _ _)
    (fun s env sEnv _ _ hev => by
      obtain ⟨_, _, hj, hEq⟩ := mem_activeQueries_pairAvgResProg s env sEnv hev
      cases hEq
      have h4 := Nat.le_mul_of_pos_right 4 hd
      omega)

/-! ### Windowed comparison, `max`, and `min` -/

/-- Discarding the low four bits of an 8-place Euclidean window residue gives the mod-16 residue of
the floor quotient by `16`; every `windowPrefixModProg _ 8 _` residue program reads its answer this
way. -/
private theorem emod_two_pow_eight_div_sixteen (a : ℤ) :
    a % (2 : ℤ) ^ (8 : ℕ) / 16 = a / 16 % 16 := by
  simpa only [Nat.reduceAdd, Int.reducePow] using (ediv_two_pow_emod_eq a 4 4).symm

private theorem lookahead_cmpWindowResProg {Struct : Type v} {d : ℕ} (hd : 1 ≤ d)
    (sel : ℤ → Fin 2) (s : ℕ) (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool)
    {op : Fin 2} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ ((cmpPrefixProg 0 1 (s + 4)).bind fun c =>
      (windowPrefixModProg (sel c) 8 (s + 4)).map (· / 16)).activeQueries env sEnv) :
    j ≤ s + 4 * d := by
  have h4 := Nat.le_mul_of_pos_right 4 hd
  simp only [QueryProg.activeQueries_bind, QueryProg.activeQueries_map, List.mem_append] at hev
  rcases hev with hev₀ | hev₁
  · obtain ⟨_, _, hj, hEq⟩ := mem_activeQueries_cmpPrefixProg 0 1 (s + 4) env sEnv hev₀
    cases hEq; omega
  · obtain ⟨_, hj, hEq⟩ := mem_activeQueries_windowPrefixModProg _ 8 (s + 4) env sEnv hev₁
    cases hEq; omega

private theorem eval_cmpWindowResProg {Struct : Type v} (sel : ℤ → Fin 2) (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    ((cmpPrefixProg 0 1 (s + 4)).bind fun c =>
      (windowPrefixModProg (sel c) 8 (s + 4)).map (· / 16)).eval env sEnv =
      intPrefix (env (sel (cmpPrefix (env 0) (env 1) (s + 4)))) (s + 4) / 16 % 16 := by
  rw [QueryProg.eval_bind, eval_cmpPrefixProg, QueryProg.eval_map,
    eval_windowPrefixModProg, emod_two_pow_eight_div_sixteen]

/-- Uncompiled mod-16 residue query tree for `max (streamVal x) (streamVal y)` (helper after
[OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def maxResProg {Struct : Type v} (s : ℕ) : QueryProg (Fin 2) Struct ℤ :=
  (cmpPrefixProg 0 1 (s + 4)).bind fun c =>
    let win : Fin 2 := if 0 ≤ c then 0 else 1
    (windowPrefixModProg win 8 (s + 4)).map (· / 16)

theorem eval_maxResProg {Struct : Type v} (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (maxResProg s).eval env sEnv = maxApprox (env 0) (env 1) s % 16 := by
  rw [maxResProg, eval_cmpWindowResProg, maxApprox]; split_ifs <;> rfl

/-- Uncompiled binary-maximum query schedule after, and not a machine-space formalization of,
[OpenAI2026LogSpace, Lemma 10.3] (native space realization is tracked in #9181): computes
`max (val 0) (val 1)` with digit lookahead `j ≤ t + 4 * d`. -/
@[expose] noncomputable def maxSchedule {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) :
    StreamSchedule (Fin 2) Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => ∀ i, IsNormSignedStream (env i))
    (fun val _ => max (val 0) (val 1))
    (fun env _ => maxApprox (env 0) (env 1))
    maxResProg 4
    (fun hV => abs_le.mpr ⟨(abs_le.mp (hV 0).2).1.trans (le_max_left _ _),
      max_le (abs_le.mp (hV 0).2).2 (abs_le.mp (hV 1).2).2⟩)
    (fun hV => maxApprox_isScaledApprox (hV 0).1 (hV 1).1)
    (fun _ s => eval_maxResProg s _ _)
    (fun s env sEnv _ _ hev => by exact lookahead_cmpWindowResProg hd _ s env sEnv hev)

/-- Uncompiled mod-16 residue query tree for `min (streamVal x) (streamVal y)` (helper after
[OpenAI2026LogSpace, Lemma 10.3]; see #9181). -/
@[expose] def minResProg {Struct : Type v} (s : ℕ) : QueryProg (Fin 2) Struct ℤ :=
  (cmpPrefixProg 0 1 (s + 4)).bind fun c =>
    let win : Fin 2 := if c ≤ 0 then 0 else 1
    (windowPrefixModProg win 8 (s + 4)).map (· / 16)

theorem eval_minResProg {Struct : Type v} (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (minResProg s).eval env sEnv = minApprox (env 0) (env 1) s % 16 := by
  rw [minResProg, eval_cmpWindowResProg, minApprox]; split_ifs <;> rfl

/-- Uncompiled binary-minimum query schedule after, and not a machine-space formalization of,
[OpenAI2026LogSpace, Lemma 10.3] (native space realization is tracked in #9181): computes
`min (val 0) (val 1)` with digit lookahead `j ≤ t + 4 * d`. -/
@[expose] noncomputable def minSchedule {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) :
    StreamSchedule (Fin 2) Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => ∀ i, IsNormSignedStream (env i))
    (fun val _ => min (val 0) (val 1))
    (fun env _ => minApprox (env 0) (env 1))
    minResProg 4
    (fun hV => abs_le.mpr ⟨le_min (abs_le.mp (hV 0).2).1 (abs_le.mp (hV 1).2).1,
      (min_le_left _ _).trans (abs_le.mp (hV 0).2).2⟩)
    (fun hV => minApprox_isScaledApprox (hV 0).1 (hV 1).1)
    (fun _ s => eval_minResProg s _ _)
    (fun s env sEnv _ _ hev => by exact lookahead_cmpWindowResProg hd _ s env sEnv hev)

/-! ### Binary schedule composition combinators -/

/-- Helper composing any normalized binary `StreamSchedule` on `Fin 2` with two child schedules
`S₁, S₂`. -/
@[expose] noncomputable def composeBinSchedule {Op : Type u} {Struct : Type v}
    (prim : StreamSchedule (Fin 2) Struct)
    (hPrimValid : ∀ (env₁ : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool),
      (∀ i, IsNormSignedStream (env₁ i)) → prim.ValidEnv env₁ sEnv)
    (S₁ S₂ : StreamSchedule Op Struct)
    (hSlackP : prim.slack = S₁.slack) (hSlack₂ : S₂.slack = S₁.slack) :
    StreamSchedule Op Struct :=
  let child : Fin 2 → StreamSchedule Op Struct := fun i => if i = 0 then S₁ else S₂
  let raw := prim.compOfLookahead child (max S₁.lookaheadCoeff S₂.lookaheadCoeff)
    (fun i => by dsimp only [child]; split_ifs <;> omega)
    (fun i => by dsimp only [child]; split_ifs; exacts [le_max_left _ _, le_max_right _ _])
  let cleaned := raw.weakenValid (fun env sEnv => S₁.ValidEnv env sEnv ∧ S₂.ValidEnv env sEnv)
    (fun ⟨h₁, h₂⟩ =>
      ⟨fun i => by dsimp only [child]; split_ifs; exacts [h₁, h₂],
        hPrimValid _ _ fun i => by
          dsimp only [child]; split_ifs; exacts [S₁.emits_norm h₁, S₂.emits_norm h₂]⟩)
  { cleaned with
    slack := S₁.slack
    slack_pos := S₁.slack_pos
    lookahead := fun t env sEnv _ _ hev => by
      have h := cleaned.lookahead t env sEnv hev
      change _ ≤ t + _ * prim.slack at h; rwa [hSlackP] at h }

/-- Compose two `StreamSchedule`s with exact pairwise average `(S₁ + S₂) / 2`. -/
@[expose] noncomputable def StreamSchedule.pairAvg {Op : Type u} {Struct : Type v}
    (S₁ S₂ : StreamSchedule Op Struct) (hSlack : S₂.slack = S₁.slack) :
    StreamSchedule Op Struct :=
  (composeBinSchedule (pairAvgSchedule S₁.slack S₁.slack_pos) (fun _ _ h => h) S₁ S₂ rfl
    hSlack).congrTarget
    (fun val sEnv => (S₁.targetVal val sEnv + S₂.targetVal val sEnv) / 2)
    (fun _ => rfl)

/-- Compose two `StreamSchedule`s with exact binary maximum `max S₁ S₂`. -/
@[expose] noncomputable def StreamSchedule.max {Op : Type u} {Struct : Type v}
    (S₁ S₂ : StreamSchedule Op Struct) (hSlack : S₂.slack = S₁.slack) :
    StreamSchedule Op Struct :=
  (composeBinSchedule (maxSchedule S₁.slack S₁.slack_pos) (fun _ _ h => h) S₁ S₂ rfl
    hSlack).congrTarget
    (fun val sEnv => Max.max (S₁.targetVal val sEnv) (S₂.targetVal val sEnv))
    (fun _ => rfl)

/-- Compose two `StreamSchedule`s with exact binary minimum `min S₁ S₂`. -/
@[expose] noncomputable def StreamSchedule.min {Op : Type u} {Struct : Type v}
    (S₁ S₂ : StreamSchedule Op Struct) (hSlack : S₂.slack = S₁.slack) :
    StreamSchedule Op Struct :=
  (composeBinSchedule (minSchedule S₁.slack S₁.slack_pos) (fun _ _ h => h) S₁ S₂ rfl
    hSlack).congrTarget
    (fun val sEnv => Min.min (S₁.targetVal val sEnv) (S₂.targetVal val sEnv))
    (fun _ => rfl)

end ElementarySchedules

/-! ## Shift-clip and balanced binary-tree averages -/

section ShiftClipAndBalancedAverage

/-! ### Shift-clip schedule -/

/-- Public signed-digit stream whose `K`-place `intPrefix` equals `2 ^ m` whenever `m ≤ K + 3`
and `4 ≤ m`. -/
@[expose] def clipBoundStream (m K : ℕ) (j : ℕ) : ℤ :=
  if m ≤ K then
    if j = K - m then 1 else 0
  else if m = K + 1 then
    if j = 0 then 2 else 0
  else if m = K + 2 then
    if j = 0 then 4 else 0
  else
    if j = 0 then 6 else if j = 1 then 4 else 0

theorem clipBoundStream_isSignedStream (m K : ℕ) : IsSignedStream (clipBoundStream m K) := by
  intro j
  unfold clipBoundStream IsSignedDigit
  split_ifs <;> decide

theorem intPrefix_neg_eq (x : ℕ → ℤ) (K : ℕ) :
    intPrefix (fun j => -x j) K = -intPrefix x K := by
  simp only [intPrefix, neg_mul, sum_neg_distrib]

theorem intPrefix_clipBoundStream_eq {m K : ℕ} (hm4 : 4 ≤ m) (hmK : m ≤ K + 3) :
    intPrefix (clipBoundStream m K) K = (2 : ℤ) ^ m := by
  unfold intPrefix clipBoundStream
  rcases (by omega : m ≤ K ∨ m = K + 1 ∨ m = K + 2 ∨ m = K + 3) with hle | rfl | rfl | rfl
  · simp only [hle, ↓reduceIte, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]
    simp [show K - m < K + 1 by omega, show K - (K - m) = m by omega]
  · simp only [show ¬ K + 1 ≤ K by omega, ↓reduceIte, ite_mul, zero_mul, sum_ite_eq',
      mem_range, Nat.zero_lt_succ, Nat.sub_zero]; ring
  · simp only [show ¬ K + 2 ≤ K by omega, show K + 2 ≠ K + 1 by omega, ↓reduceIte, ite_mul,
      zero_mul, sum_ite_eq', mem_range, Nat.zero_lt_succ, Nat.sub_zero]; ring
  · rcases K with _ | K'; · omega
    simp only [show ¬ K' + 1 + 3 ≤ K' + 1 by omega, show K' + 1 + 3 ≠ K' + 1 + 1 by omega,
      show K' + 1 + 3 ≠ K' + 1 + 2 by omega, ↓reduceIte]
    rw [sum_range_succ', sum_range_succ', sum_eq_zero fun k _ => by simp]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- Mod-16 saturated positive boundary residue `⌊2 ^ (s + 4) / 16⌋ % 16` for `shiftClipApprox`. -/
@[expose] def posClipRes (s : ℕ) : ℤ :=
  if s < 4 then (2 : ℤ) ^ s else 0

/-- Mod-16 saturated negative boundary residue `(-2 ^ s) % 16` for `shiftClipApprox`. -/
@[expose] def negClipRes (s : ℕ) : ℤ :=
  if s < 4 then (-(2 : ℤ) ^ s) % 16 else 0

theorem posClipRes_eq (s : ℕ) :
    posClipRes s = ((2 : ℤ) ^ (s + 4) / 16) % 16 := by
  rcases s with _ | _ | _ | _ | s <;> simp only [posClipRes]
  any_goals decide
  simp only [show s + 1 + 1 + 1 + 1 + 4 = s + 8 by omega, pow_add, Int.reducePow]
  omega

theorem negClipRes_eq (s : ℕ) :
    negClipRes s = ((-((2 : ℤ) ^ (s + 4))) / 16) % 16 := by
  rcases s with _ | _ | _ | _ | s <;> simp only [negClipRes]
  any_goals decide
  simp only [show s + 1 + 1 + 1 + 1 + 4 = s + 8 by omega, pow_add, Int.reducePow]
  omega

/-- Uncompiled mod-16 residue query tree for `shiftClipApprox v (env ()) s` using at most two
constant-bound prefix comparisons and an 8-bit low-residue window (helper after
[OpenAI2026LogSpace, Lemma 10.7]; see #9181). -/
@[expose] def shiftClipResProg {Struct : Type v} (v : ℤ) (s : ℕ) : QueryProg Unit Struct ℤ :=
  if (s : ℤ) + v + 4 < 0 then
    .ret 0
  else
    let K := ((s : ℤ) + v + 4).toNat
    if K + 4 ≤ s + 4 then
      (windowPrefixModProg () 8 K).map (· / 16)
    else
      (cmpWithConstProg () (clipBoundStream (s + 4) K) K).bind fun cHi =>
        if 0 ≤ cHi then
          .ret (posClipRes s)
        else
          (cmpWithConstProg () (fun j => -clipBoundStream (s + 4) K j) K).bind fun cLo =>
            if cLo ≤ 0 then
              .ret (negClipRes s)
            else
              (windowPrefixModProg () 8 K).map (· / 16)

theorem eval_shiftClipResProg {Struct : Type v} (v : ℤ) (s : ℕ)
    {env : Unit → ℕ → ℤ} (hx : IsSignedStream (env ())) (sEnv : Struct → Bool) :
    (shiftClipResProg v s).eval env sEnv = shiftClipApprox v (env ()) s % 16 := by
  unfold shiftClipResProg shiftClipApprox
  split_ifs with hneg
  · rfl
  set K := ((s : ℤ) + v + 4).toNat
  set B : ℤ := (2 : ℤ) ^ (s + 4)
  by_cases hsmall : K + 4 ≤ s + 4
  · simp only [hsmall, ↓reduceIte, QueryProg.eval_map, eval_windowPrefixModProg]
    have hpow : 16 * (2 : ℤ) ^ K ≤ B := by
      rw [show (16 : ℤ) * (2 : ℤ) ^ K = (2 : ℤ) ^ (K + 4) by ring]
      exact pow_le_pow_right₀ (by decide) hsmall
    obtain ⟨_, _⟩ := abs_le.mp (abs_intPrefix_le hx K)
    rw [min_eq_right (by omega), max_eq_right (by omega), emod_two_pow_eight_div_sixteen]
  have hb_sign := clipBoundStream_isSignedStream (s + 4) K
  have hb_pref : intPrefix (clipBoundStream (s + 4) K) K = B :=
    intPrefix_clipBoundStream_eq (by omega) (by omega)
  simp only [hsmall, ↓reduceIte, QueryProg.eval_bind, eval_cmpWithConstProg,
    cmpPrefix_nonneg_iff hx hb_sign K, hb_pref]
  by_cases hcHi : B ≤ intPrefix (env ()) K
  · simp only [hcHi, ↓reduceIte, QueryProg.eval, posClipRes_eq, min_eq_left hcHi,
      max_eq_right (neg_le_self (by positivity : 0 ≤ B)), B]
  simp only [hcHi, ↓reduceIte, QueryProg.eval_bind, eval_cmpWithConstProg,
    cmpPrefix_nonpos_iff hx hb_sign.neg K, intPrefix_neg_eq, hb_pref]
  have hle : intPrefix (env ()) K ≤ B := by omega
  by_cases hcLo : intPrefix (env ()) K ≤ -B
  · simp only [hcLo, ↓reduceIte, QueryProg.eval, negClipRes_eq, min_eq_right hle,
      max_eq_left hcLo, B]
  · simp only [hcLo, ↓reduceIte, QueryProg.eval_map, eval_windowPrefixModProg,
      emod_two_pow_eight_div_sixteen, min_eq_right hle,
      max_eq_right (by omega : -B ≤ intPrefix (env ()) K)]

private theorem shiftClipCutoff_le {d s κ : ℕ} {v : ℤ} (hd : 1 ≤ d)
    (hv : v ≤ ((κ * d : ℕ) : ℤ)) (hneg : ¬ ((s : ℤ) + v + 4 < 0)) :
    ((s : ℤ) + v + 4).toNat ≤ s + (κ + 4) * d := by
  have h4d := Nat.le_mul_of_pos_right 4 hd
  rw [Nat.add_mul]; omega

private theorem lookahead_shiftClipResProg {Struct : Type v} {d : ℕ} (hd : 1 ≤ d)
    (v : ℤ) (κ : ℕ) (hv : v ≤ ((κ * d : ℕ) : ℤ)) (s : ℕ)
    (env : Unit → ℕ → ℤ) (sEnv : Struct → Bool) {op : Unit} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ (shiftClipResProg v s).activeQueries env sEnv) :
    j ≤ s + (κ + 4) * d := by
  unfold shiftClipResProg at hev
  by_cases hneg : (s : ℤ) + v + 4 < 0
  · simp only [hneg, ↓reduceIte] at hev; nomatch hev
  simp only [hneg, ↓reduceIte] at hev
  set K := ((s : ℤ) + v + 4).toNat
  have hK_le : K ≤ s + (κ + 4) * d := shiftClipCutoff_le hd hv hneg
  have hWin : QueryEvent.digit op j ∈
      ((windowPrefixModProg () 8 K).map (· / 16)).activeQueries env sEnv →
      j ≤ s + (κ + 4) * d := fun h => by
    obtain ⟨_, hj, hEq⟩ := mem_activeQueries_windowPrefixModProg () 8 K env sEnv
      (QueryProg.activeQueries_map _ _ _ _ ▸ h)
    cases hEq; exact hj.trans hK_le
  have hCmp : ∀ bound,
      QueryEvent.digit op j ∈ (cmpWithConstProg () bound K).activeQueries env sEnv →
      j ≤ s + (κ + 4) * d := fun bound h => by
    obtain ⟨_, hj, hEq⟩ := mem_activeQueries_cmpWithConstProg () bound K env sEnv h
    cases hEq; exact hj.trans hK_le
  split_ifs at hev
  · exact hWin hev
  simp only [QueryProg.activeQueries_bind, List.mem_append] at hev
  rcases hev with h₀ | hev₁
  · exact hCmp _ h₀
  split_ifs at hev₁; · nomatch hev₁
  simp only [QueryProg.activeQueries_bind, List.mem_append] at hev₁
  rcases hev₁ with h₀ | hev₂
  · exact hCmp _ h₀
  split_ifs at hev₂; · nomatch hev₂
  exact hWin hev₂

/-- Uncompiled shift-and-clip query schedule after, and not a machine-space formalization of,
[OpenAI2026LogSpace, Lemma 10.7] (native space realization is tracked in #9181): computes
`max (-1) (min 1 (2 ^ v * streamVal x))` for any integer shift `v ≤ κ * d` with digit lookahead
`j ≤ t + (κ + 4) * d`. -/
@[expose] noncomputable def shiftClipSchedule {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (v : ℤ) (κ : ℕ) (hv : v ≤ ((κ * d : ℕ) : ℤ)) :
    StreamSchedule Unit Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => IsSignedStream (env ()))
    (fun val _ => shiftClipVal v (val ()))
    (fun env _ => shiftClipApprox v (env ()))
    (shiftClipResProg v) (κ + 4)
    (fun _ => abs_shiftClipVal_le_one v _)
    (fun hV => shiftClipApprox_isScaledApprox v hV)
    (fun hV s => eval_shiftClipResProg v s hV _)
    (fun s env sEnv _ _ hev => by exact lookahead_shiftClipResProg hd v κ hv s env sEnv hev)

/-- Apply exact shift-and-clip `max (-1) (min 1 (2 ^ v * S))` (`v ≤ κ * d`) to a
`StreamSchedule`. -/
@[expose] noncomputable def StreamSchedule.shiftClip {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) (v : ℤ) (κ : ℕ)
    (hv : v ≤ ((κ * S.slack : ℕ) : ℤ)) : StreamSchedule Op Struct :=
  let raw := (shiftClipSchedule S.slack S.slack_pos v κ hv).compOfLookahead (fun _ => S)
    S.lookaheadCoeff (fun _ => rfl) (fun _ => le_rfl)
  raw.weakenValid S.ValidEnv (fun h => ⟨fun _ => h, S.emits_signed h⟩)

/-! ### Balanced binary-tree averages -/

/-- Binary-tree child index embedding `Fin 2 × Fin (2 ^ r) → Fin (2 ^ (r + 1))`. -/
@[expose] def splitFinPow {r : ℕ} (b : Fin 2) (idx : Fin (2 ^ r)) : Fin (2 ^ (r + 1)) :=
  ⟨b.val * 2 ^ r + idx.val, by
    have hi := idx.isLt
    have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rcases b with ⟨_ | _ | b, hb⟩
    · simp only [Nat.zero_mul, Nat.zero_add, hp]
      omega
    · simp only [hp]
      omega
    · omega⟩

private theorem sum_fin_two_pow_succ {r : ℕ} (g : Fin (2 ^ (r + 1)) → ℝ) :
    ∑ i : Fin (2 ^ (r + 1)), g i =
      (∑ idx : Fin (2 ^ r), g (splitFinPow 0 idx)) +
        (∑ idx : Fin (2 ^ r), g (splitFinPow 1 idx)) := by
  rw [← Fin.sum_congr' g (by ring : 2 ^ r + 2 ^ r = 2 ^ (r + 1)), Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun idx _ =>
    congrArg g (Fin.ext (by simp [splitFinPow, Nat.add_comm]))

/-- Uncompiled balanced binary-tree average digit query tree over `2 ^ r` operand streams (helper
after [OpenAI2026LogSpace, Lemma 10.7]; see #9181). -/
@[expose] def balancedAvgDigitProg {Struct : Type v} :
    (r : ℕ) → ℕ → QueryProg (Fin (2 ^ r)) Struct ℤ
  | 0, t => .queryDigit ⟨0, by decide⟩ t .ret
  | r + 1, t =>
      (diffDigitProg pairAvgResProg t).substDigits fun b u =>
        (balancedAvgDigitProg r u).reindexOp (splitFinPow b)

theorem balancedAvgDigitProg_emits {Struct : Type v} (r : ℕ)
    {env : Fin (2 ^ r) → ℕ → ℤ} (hEnv : ∀ i, IsNormSignedStream (env i))
    (sEnv : Struct → Bool) :
    IsSignedStream (fun t => (balancedAvgDigitProg r t).eval env sEnv) ∧
      streamVal (fun t => (balancedAvgDigitProg r t).eval env sEnv) =
        (∑ i : Fin (2 ^ r), streamVal (env i)) / (2 : ℝ) ^ r ∧
      |(∑ i : Fin (2 ^ r), streamVal (env i)) / (2 : ℝ) ^ r| ≤ 1 := by
  induction r with
  | zero =>
    simpa using ⟨(hEnv ⟨0, by decide⟩).1, rfl, (hEnv ⟨0, by decide⟩).2⟩
  | succ r ih =>
    let cEnv : Fin 2 → ℕ → ℤ := fun b u =>
      (balancedAvgDigitProg r u).eval (fun idx => env (splitFinPow b idx)) sEnv
    obtain ⟨hs0, hval0, hbnd0⟩ := ih (env := fun idx => env (splitFinPow 0 idx)) (fun _ => hEnv _)
    obtain ⟨hs1, hval1, hbnd1⟩ := ih (env := fun idx => env (splitFinPow 1 idx)) (fun _ => hEnv _)
    have htarget : (∑ i : Fin (2 ^ (r + 1)), streamVal (env i)) / (2 : ℝ) ^ (r + 1) =
        (streamVal (cEnv 0) + streamVal (cEnv 1)) / 2 := by
      rw [hval0, hval1, sum_fin_two_pow_succ, pow_succ]; ring
    have hbound : |(streamVal (cEnv 0) + streamVal (cEnv 1)) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (streamVal (cEnv 0)) (streamVal (cEnv 1)), hval0 ▸ hbnd0, hval1 ▸ hbnd1]
    have happrox := pairAvgApprox_isScaledApprox hs0 hs1
    have heval : (fun t => (balancedAvgDigitProg (r + 1) t).eval env sEnv) =
        diffDigit (pairAvgApprox (cEnv 0) (cEnv 1)) := funext fun t => by
      simp only [balancedAvgDigitProg, QueryProg.eval_substDigits, QueryProg.eval_reindexOp]
      exact eval_diffDigitProg pairAvgResProg _ hbound happrox
        (fun s => eval_pairAvgResProg s cEnv sEnv) t
    rw [heval, htarget]
    exact ⟨diffDigit_isSignedStream hbound happrox, streamVal_diffDigit hbound happrox, hbound⟩

private theorem mem_activeQueries_diffDigit_pairAvg {Struct : Type v} (t : ℕ)
    (cEnv : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent (Fin 2) Struct}
    (hev : ev ∈ (diffDigitProg pairAvgResProg t).activeQueries cEnv sEnv) :
    ∃ b u, u ≤ t + 4 ∧ ev = .digit b u := by
  cases t with
  | zero =>
    obtain ⟨b, u, hu, rfl⟩ := mem_activeQueries_pairAvgResProg 0 cEnv sEnv
      (QueryProg.activeQueries_map _ _ _ _ ▸ hev)
    exact ⟨b, u, hu, rfl⟩
  | succ t =>
    simp only [diffDigitProg, QueryProg.activeQueries_bind, QueryProg.activeQueries_map,
      List.mem_append] at hev
    rcases hev with h₀ | h₁
    · obtain ⟨b, u, hu, rfl⟩ := mem_activeQueries_pairAvgResProg (t + 1) cEnv sEnv h₀
      exact ⟨b, u, hu, rfl⟩
    · obtain ⟨b, u, hu, rfl⟩ := mem_activeQueries_pairAvgResProg t cEnv sEnv h₁
      exact ⟨b, u, by omega, rfl⟩

theorem mem_activeQueries_balancedAvgDigitProg {Struct : Type v} (r t : ℕ)
    (env : Fin (2 ^ r) → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent (Fin (2 ^ r)) Struct}
    (hev : ev ∈ (balancedAvgDigitProg r t).activeQueries env sEnv) :
    ∃ op j, j ≤ t + 4 * r ∧ ev = .digit op j := by
  induction r generalizing t with
  | zero =>
    rcases List.mem_cons.mp hev with rfl | hev
    · exact ⟨⟨0, by decide⟩, t, by omega, rfl⟩
    · nomatch hev
  | succ r ih =>
    rcases QueryProg.mem_activeQueries_substDigits _ _ env sEnv hev with
      ⟨_, hs, _⟩ | ⟨b, u, hd, hevC⟩
    · obtain ⟨_, _, _, hEq⟩ := mem_activeQueries_diffDigit_pairAvg t _ sEnv hs; nomatch hEq
    · obtain ⟨_, _, hu, ⟨⟩⟩ := mem_activeQueries_diffDigit_pairAvg t _ sEnv hd
      rcases QueryProg.mem_activeQueries_reindexOp (splitFinPow b) _ env sEnv hevC with
        ⟨_, hsC, _⟩ | ⟨idx, j, hdC, rfl⟩
      · obtain ⟨_, _, _, hEqC⟩ := ih u _ hsC; nomatch hEqC
      · obtain ⟨_, _, hj, ⟨⟩⟩ := ih u _ hdC
        exact ⟨splitFinPow b idx, j, by omega, rfl⟩

/-- Uncompiled balanced binary-tree average query schedule after, and not a machine-space
formalization of, [OpenAI2026LogSpace, Lemma 10.7] (native space realization is tracked in #9181):
averages `2 ^ r` normalized streams (`r ≤ κ * d`) with digit lookahead
`j ≤ t + 4 * r ≤ t + (4 * κ) * d`. -/
@[expose] noncomputable def balancedAvgPrimSchedule {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (r κ : ℕ) (hr : r ≤ κ * d) :
    StreamSchedule (Fin (2 ^ r)) Struct where
  slack := d
  slack_pos := hd
  ValidEnv env _ := ∀ i, IsNormSignedStream (env i)
  targetVal val _ := (∑ i : Fin (2 ^ r), val i) / (2 : ℝ) ^ r
  digitProg := balancedAvgDigitProg r
  lookaheadCoeff := 4 * κ
  abs_targetVal_le_one {env sEnv} hV := (by exact (balancedAvgDigitProg_emits r hV sEnv).2.2)
  emits_signed {env sEnv} hV := (balancedAvgDigitProg_emits r hV sEnv).1
  emits_exact {env sEnv} hV := (by exact (balancedAvgDigitProg_emits r hV sEnv).2.1)
  lookahead t env sEnv _ _ hev := by
    obtain ⟨_, _, hj, hEq⟩ := mem_activeQueries_balancedAvgDigitProg r t env sEnv hev
    cases hEq
    have hr4 : 4 * r ≤ 4 * κ * d := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hr
    omega

/-- Compose `2 ^ r` (`r ≤ κ * d`) child `StreamSchedule`s with `balancedAvgPrimSchedule`
(uncompiled helper after [OpenAI2026LogSpace, Lemma 10.7]; see #9181). -/
@[expose] noncomputable def balancedAvgSchedule {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (r κ : ℕ) (hr : r ≤ κ * d)
    (children : Fin (2 ^ r) → StreamSchedule Op Struct)
    (cC : ℕ)
    (hSlack : ∀ i, (children i).slack = d)
    (hLookahead : ∀ i, (children i).lookaheadCoeff ≤ cC) :
    StreamSchedule Op Struct :=
  let raw := (balancedAvgPrimSchedule d hd r κ hr).compOfLookahead children cC hSlack hLookahead
  raw.weakenValid (fun env sEnv => ∀ i, (children i).ValidEnv env sEnv)
    (fun hV => ⟨hV, fun i => (children i).emits_norm (hV i)⟩)

end ShiftClipAndBalancedAverage

/-! ## Minimum-index dyadic band multiplication -/

section MultiplicationSchedule

/-! ### Band window geometry and scanning programs -/

/-- Decidable membership predicate for `(i, j) ∈ bandWindowPairs s 4 k`. -/
@[expose] def inBandWindow (s k i j : ℕ) : Prop :=
  bandStart k ≤ min i j ∧ min i j < bandEnd k ∧ i + j ≤ s + bandMargin k ∧ s < i + j + 4

instance instDecidableInBandWindow (s k i j : ℕ) : Decidable (inBandWindow s k i j) := by
  unfold inBandWindow
  infer_instance

private theorem mem_bandPairs_of_inBandWindow {s k i j : ℕ} (h : inBandWindow s k i j) :
    (i, j) ∈ bandPairs s k := by
  obtain ⟨hlo, hhi, hsum, _⟩ := h
  unfold bandPairs
  rw [mem_filter, mem_product, mem_range, mem_range]
  exact ⟨⟨by omega, by omega⟩, hlo, hhi, hsum⟩

private theorem bandWindowSum_eq_double_sum (x y : ℕ → ℤ) (s k : ℕ) :
    bandWindowSum x y s 4 k =
      ∑ i ∈ range (s + bandMargin k + 1),
        ∑ j ∈ range (s + bandMargin k + 1),
          if inBandWindow s k i j then
            x i * y j * (2 : ℤ) ^ (s + bandMargin k - (i + j))
          else 0 := by
  simp only [bandWindowSum, bandWindowPairs, bandPairs, Finset.filter_filter, sum_filter,
    sum_product, inBandWindow, and_assoc]

/-- Inner column loop accumulating band `k` terms modulo `2 ^ (4 + bandMargin k)`. -/
@[expose] def bandScanJ {Struct : Type v} (s k i idxJ : ℕ) :
    ℕ → ℤ → QueryProg (Fin 2) Struct ℤ
  | 0, acc => .ret (acc % (2 : ℤ) ^ (4 + bandMargin k))
  | remJ + 1, acc =>
      let M := (2 : ℤ) ^ (4 + bandMargin k)
      if inBandWindow s k i idxJ then
        .queryDigit 0 i fun d₀ =>
          .queryDigit 1 idxJ fun d₁ =>
            let term := d₀ * d₁ * (2 : ℤ) ^ (s + bandMargin k - (i + idxJ))
            bandScanJ s k i (idxJ + 1) remJ ((acc + term) % M)
      else
        bandScanJ s k i (idxJ + 1) remJ acc

/-- Row loop over `i ∈ range (s + bandMargin k + 1)` for band `k`. -/
@[expose] def bandScanI {Struct : Type v} (s k idxI : ℕ) :
    ℕ → ℤ → QueryProg (Fin 2) Struct ℤ
  | 0, acc => .ret (acc % (2 : ℤ) ^ (4 + bandMargin k))
  | remI + 1, acc =>
      (bandScanJ s k idxI 0 (s + bandMargin k + 1) acc).bind fun acc' =>
        bandScanI s k (idxI + 1) remI acc'

/-- Outer downward band fold from `maxBand s - 1` down to `0` (`step = 0 .. maxBand s`). -/
@[expose] def bandOuterAux {Struct : Type v} (s step : ℕ) :
    ℕ → ℤ → QueryProg (Fin 2) Struct ℤ
  | 0, prevFold => .ret (prevFold / (2 : ℤ) ^ mulBaseMargin)
  | rem + 1, prevFold =>
      let k := maxBand s - (step + 1)
      let shift := bandMargin (k + 1) - bandMargin k
      let M := (2 : ℤ) ^ (4 + bandMargin k)
      let initAcc := (prevFold / (2 : ℤ) ^ shift) % M
      (bandScanI s k 0 (s + bandMargin k + 1) initAcc).bind fun nextFold =>
        bandOuterAux s (step + 1) rem nextFold

/-- Uncompiled windowed mod-16 product residue query tree (helper after
[OpenAI2026LogSpace, Lemma 10.4]; see #9181). -/
@[expose] def mulResProg {Struct : Type v} (s : ℕ) : QueryProg (Fin 2) Struct ℤ :=
  bandOuterAux s 0 (maxBand s) 0

/-! ### Evaluation correctness -/

private def rowSumTerm (x y : ℕ → ℤ) (s k i j : ℕ) : ℤ :=
  if inBandWindow s k i j then x i * y j * (2 : ℤ) ^ (s + bandMargin k - (i + j)) else 0

private theorem eval_bandScanJ {Struct : Type v} (s k i idxJ remJ : ℕ) (acc : ℤ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (bandScanJ s k i idxJ remJ acc).eval env sEnv =
      (acc + ∑ j ∈ Ico idxJ (idxJ + remJ), rowSumTerm (env 0) (env 1) s k i j) %
        (2 : ℤ) ^ (4 + bandMargin k) := by
  induction remJ generalizing idxJ acc with
  | zero => simp [bandScanJ, QueryProg.eval]
  | succ remJ ih =>
    unfold bandScanJ
    rw [show idxJ + (remJ + 1) = idxJ + 1 + remJ by omega,
      sum_eq_sum_Ico_succ_bot (by omega : idxJ < idxJ + 1 + remJ)]
    by_cases hwin : inBandWindow s k i idxJ
    · simp only [hwin, ↓reduceIte, QueryProg.eval, ih, rowSumTerm]
      rw [← add_assoc, Int.add_emod (((acc + _) % _)), Int.emod_emod, ← Int.add_emod]
    · simp only [hwin, ↓reduceIte, ih, rowSumTerm, zero_add]

private theorem eval_bandScanI {Struct : Type v} (s k idxI remI : ℕ) (acc : ℤ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (bandScanI s k idxI remI acc).eval env sEnv =
      (acc + ∑ i ∈ Ico idxI (idxI + remI),
          ∑ j ∈ range (s + bandMargin k + 1), rowSumTerm (env 0) (env 1) s k i j) %
        (2 : ℤ) ^ (4 + bandMargin k) := by
  induction remI generalizing idxI acc with
  | zero => simp [bandScanI, QueryProg.eval]
  | succ remI ih =>
    simp only [bandScanI, QueryProg.eval_bind, eval_bandScanJ, ih, Nat.zero_add,
      ← Finset.range_eq_Ico]
    rw [show idxI + (remI + 1) = idxI + 1 + remI by omega,
      sum_eq_sum_Ico_succ_bot (by omega : idxI < idxI + 1 + remI),
      ← add_assoc, Int.add_emod (((acc + _) % _)), Int.emod_emod, ← Int.add_emod]

theorem eval_mulResProg {Struct : Type v} (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) :
    (mulResProg s).eval env sEnv = mulApprox (env 0) (env 1) s % 16 := by
  suffices h : ∀ step rem, step + rem = maxBand s →
      (bandOuterAux s step rem (bandFoldMod (env 0) (env 1) s 4 step)).eval env sEnv =
        mulResidue (env 0) (env 1) s 4 from
    (h 0 (maxBand s) (Nat.zero_add _)).trans (mulResidue_eq_mulApprox_emod _ _ s 4)
  intro step rem
  induction rem generalizing step with
  | zero => rintro rfl; rfl
  | succ rem ih =>
    intro hsum
    simp only [bandOuterAux, QueryProg.eval_bind, eval_bandScanI, Nat.zero_add,
      ← Finset.range_eq_Ico, rowSumTerm, ← bandWindowSum_eq_double_sum]
    set k := maxBand s - (step + 1)
    have hfold : ((bandFoldMod (env 0) (env 1) s 4 step /
          (2 : ℤ) ^ (bandMargin (k + 1) - bandMargin k)) % (2 : ℤ) ^ (4 + bandMargin k) +
        bandWindowSum (env 0) (env 1) s 4 k) % (2 : ℤ) ^ (4 + bandMargin k) =
        bandFoldMod (env 0) (env 1) s 4 (step + 1) := by
      simp only [bandFoldMod]
      rw [add_comm, Int.add_emod (bandWindowSum _ _ _ _ _), Int.emod_emod, ← Int.add_emod]
    rw [hfold]
    exact ih (step + 1) (by omega)

/-! ### Active queries and lookahead bound -/

private theorem mem_activeQueries_bandScanJ {Struct : Type v} (s k i idxJ remJ : ℕ) (acc : ℤ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent (Fin 2) Struct}
    (hev : ev ∈ (bandScanJ s k i idxJ remJ acc).activeQueries env sEnv) :
    ∃ op idx, (∃ j, inBandWindow s k i j ∧ (idx = i ∨ idx = j)) ∧ ev = .digit op idx := by
  induction remJ generalizing idxJ acc with
  | zero => nomatch hev
  | succ remJ ih =>
    unfold bandScanJ at hev
    split_ifs at hev with hwin
    · simp only [QueryProg.activeQueries, List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      exacts [⟨0, i, ⟨idxJ, hwin, Or.inl rfl⟩, rfl⟩,
        ⟨1, idxJ, ⟨idxJ, hwin, Or.inr rfl⟩, rfl⟩, ih (idxJ + 1) _ hev]
    · exact ih (idxJ + 1) _ hev

private theorem mem_activeQueries_bandScanI {Struct : Type v} (s k idxI remI : ℕ) (acc : ℤ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent (Fin 2) Struct}
    (hev : ev ∈ (bandScanI s k idxI remI acc).activeQueries env sEnv) :
    ∃ op idx, (∃ i j, inBandWindow s k i j ∧ (idx = i ∨ idx = j)) ∧ ev = .digit op idx := by
  induction remI generalizing idxI acc with
  | zero => nomatch hev
  | succ remI ih =>
    simp only [bandScanI, QueryProg.activeQueries_bind, List.mem_append] at hev
    rcases hev with hev₀ | hev₁
    · obtain ⟨op, idx, ⟨j, hwin, hidx⟩, rfl⟩ :=
        mem_activeQueries_bandScanJ s k idxI 0 _ acc env sEnv hev₀
      exact ⟨op, idx, ⟨idxI, j, hwin, hidx⟩, rfl⟩
    · exact ih (idxI + 1) _ hev₁

private theorem lookahead_bandScanI {Struct : Type v} {d : ℕ} (hd : 1 ≤ d)
    (s k idxI remI : ℕ) (acc : ℤ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {op : Fin 2} {idx : ℕ}
    (hev₀ : QueryEvent.digit op idx ∈ (bandScanI s k idxI remI acc).activeQueries env sEnv) :
    idx ≤ s + 16 * d := by
  obtain ⟨_, _, ⟨i, j, hwin, hidx⟩, hEq⟩ :=
    mem_activeQueries_bandScanI s k idxI remI acc env sEnv hev₀
  cases hEq
  have hidx_le := index_le_clock_add_baseMargin (mem_bandPairs_of_inBandWindow hwin)
  have h16d := Nat.le_mul_of_pos_right 16 hd
  unfold mulBaseMargin at hidx_le
  rcases hidx with rfl | rfl <;> omega

theorem lookahead_mulResProg {Struct : Type v} {d : ℕ} (hd : 1 ≤ d) (s : ℕ)
    (env : Fin 2 → ℕ → ℤ) (sEnv : Struct → Bool) {op : Fin 2} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ (mulResProg s).activeQueries env sEnv) :
    j ≤ s + 16 * d := by
  suffices h : ∀ step rem prevFold,
      QueryEvent.digit op j ∈ (bandOuterAux s step rem prevFold).activeQueries env sEnv →
      j ≤ s + 16 * d from h 0 (maxBand s) 0 hev
  intro step rem
  induction rem generalizing step with
  | zero => exact fun _ h => nomatch h
  | succ rem ih =>
    intro prevFold h
    simp only [bandOuterAux, QueryProg.activeQueries_bind, List.mem_append] at h
    rcases h with hev₀ | h₁
    · exact lookahead_bandScanI hd s (maxBand s - (step + 1)) 0 _ _ env sEnv hev₀
    · exact ih (step + 1) _ h₁

/-! ### Uncompiled multiplication schedule -/

/-- Uncompiled minimum-index dyadic band multiplication query schedule after, and not a
machine-space formalization of, [OpenAI2026LogSpace, Lemma 10.4] (native space realization is
tracked in #9181): computes `val 0 * val 1` with digit lookahead `j ≤ t + 16 * d`. -/
@[expose] noncomputable def mulSchedule {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) :
    StreamSchedule (Fin 2) Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => ∀ i, IsNormSignedStream (env i))
    (fun val _ => val 0 * val 1)
    (fun env _ => mulApprox (env 0) (env 1))
    mulResProg 16
    (fun hV => by
      rw [abs_mul]
      exact (mul_le_mul (hV 0).2 (hV 1).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (fun hV => mulApprox_isScaledApprox (hV 0).1 (hV 1).1)
    (fun _ s => eval_mulResProg s _ _)
    (fun s env sEnv _ _ hev => lookahead_mulResProg hd s env sEnv hev)

/-- Compose two `StreamSchedule`s with exact multiplication `S₁ * S₂`. -/
@[expose] noncomputable def StreamSchedule.mul {Op : Type u} {Struct : Type v}
    (S₁ S₂ : StreamSchedule Op Struct) (hSlack : S₂.slack = S₁.slack) :
    StreamSchedule Op Struct :=
  (composeBinSchedule (mulSchedule S₁.slack S₁.slack_pos) (fun _ _ h => h) S₁ S₂ rfl
    hSlack).congrTarget
    (fun val sEnv => S₁.targetVal val sEnv * S₂.targetVal val sEnv)
    (fun _ => rfl)

end MultiplicationSchedule

/-! ## Early-word reciprocal and unit prefix clamping -/

section ReciprocalSchedule

/-! ### Integer prefix queries and unit-interval clamping -/

/-- Tail-recursive early-word integer prefix query tree over `rem` consecutive digits starting at
`idx`. -/
@[expose] def intPrefixAux {Op : Type u} {Struct : Type v} (op : Op) (idx : ℕ) :
    ℕ → ℤ → QueryProg Op Struct ℤ
  | 0, acc => .ret acc
  | rem + 1, acc =>
      .queryDigit op idx fun d =>
        intPrefixAux op (idx + 1) rem (2 * acc + d)

/-- Uncompiled query tree computing `intPrefix (env op) K` by querying places `0, ..., K`. -/
@[expose] def intPrefixProg {Op : Type u} {Struct : Type v} (op : Op) (K : ℕ) :
    QueryProg Op Struct ℤ :=
  intPrefixAux op 0 (K + 1) 0

theorem eval_intPrefixProg {Op : Type u} {Struct : Type v} (op : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (intPrefixProg op K).eval env sEnv = intPrefix (env op) K := by
  have haux (rem n : ℕ) :
      (intPrefixAux op (n + 1) rem (intPrefix (env op) n)).eval env sEnv =
        intPrefix (env op) (n + rem) := by
    induction rem generalizing n with
    | zero => rfl
    | succ rem ih =>
      rw [intPrefixAux, QueryProg.eval, ← intPrefix_succ, ih (n + 1), Nat.add_right_comm,
        Nat.add_assoc]
  rw [intPrefixProg, intPrefixAux, QueryProg.eval, mul_zero, Int.zero_add,
    ← intPrefix_zero (env op), haux K 0, Nat.zero_add]

theorem mem_activeQueries_intPrefixProg {Op : Type u} {Struct : Type v} (op : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (intPrefixProg op K).activeQueries env sEnv) :
    ∃ j ≤ K, ev = .digit op j := by
  suffices h : ∀ idx rem acc, ev ∈ (intPrefixAux op idx rem acc).activeQueries env sEnv →
      ∃ j < idx + rem, ev = .digit op j by
    exact (h 0 (K + 1) 0 hev).imp fun j ⟨hj, e⟩ => ⟨by omega, e⟩
  intro idx rem acc h
  induction rem generalizing idx acc with
  | zero => nomatch h
  | succ rem ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨idx, by omega, rfl⟩
    · exact (ih (idx + 1) _ h).imp fun j ⟨hj, e⟩ => ⟨by omega, e⟩

/-- Clamp a `K`-place signed-digit integer prefix into the canonical nonnegative range
`{0, ..., 2 ^ K}` (after [OpenAI2026LogSpace, Section 10.4, Lemma 10.5]). -/
@[expose] def clipUnitPrefix (K : ℕ) (P : ℤ) : ℕ :=
  (min ((2 : ℤ) ^ K) (max 0 P)).toNat

/-- Uncompiled query tree computing the `{0, ..., 2 ^ K}`-clamped integer prefix of `env op` at
place `K` (helper after [OpenAI2026LogSpace, Section 10.4, Lemma 10.5]; see #9181). -/
@[expose] def clippedUnitPrefixProg {Op : Type u} {Struct : Type v} (op : Op) (K : ℕ) :
    QueryProg Op Struct ℕ :=
  (intPrefixProg op K).map (clipUnitPrefix K)

theorem eval_clippedUnitPrefixProg {Op : Type u} {Struct : Type v} (op : Op) (K : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (clippedUnitPrefixProg op K).eval env sEnv = clipUnitPrefix K (intPrefix (env op) K) := by
  rw [clippedUnitPrefixProg, QueryProg.eval_map, eval_intPrefixProg]

theorem clipUnitPrefix_le_two_pow (K : ℕ) (P : ℤ) : clipUnitPrefix K P ≤ 2 ^ K :=
  Int.toNat_le.mpr (by exact_mod_cast min_le_left ((2 : ℤ) ^ K) (max 0 P))

theorem abs_clipUnitPrefix_div_sub_streamVal_le {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    |(clipUnitPrefix K (intPrefix x K) : ℝ) / (2 : ℝ) ^ K - streamVal x| ≤ 6 / (2 : ℝ) ^ K := by
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hcast : ((clipUnitPrefix K (intPrefix x K) : ℕ) : ℝ) =
      min ((2 : ℝ) ^ K) (max 0 (intPrefix x K)) := by
    exact_mod_cast Int.toNat_of_nonneg (le_min (by positivity) (le_max_left _ _))
  rw [hcast, ← min_div_div_right h2K.le, ← max_div_div_right h2K.le, div_self h2K.ne', zero_div,
    ← streamPrefix_eq_intPrefix_div, max_comm 0]
  have hv : streamVal x = min 1 (max (streamVal x) 0) := by
    rw [max_eq_left hx_mem.1, min_eq_right hx_mem.2]
  conv_lhs => rw [hv]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (abs_max_sub_max_le_abs _ _ _).trans
    (abs_sub_comm (streamVal x) _ ▸ abs_streamVal_sub_streamPrefix_le hx K)

/-! ### Virtual reciprocal composition and evaluation -/

/-- Fixed slack-1 inner `StreamSchedule` computing `(v₀ + v₁ * v₂) / 2` over virtual streams
`Fin 3`. -/
@[expose] noncomputable def recipHalfVirtualSchedule {Struct : Type v} :
    StreamSchedule (Fin 3) Struct :=
  let prodS := (varSchedule 1 le_rfl (1 : Fin 3)).mul (varSchedule 1 le_rfl (2 : Fin 3)) rfl
  (varSchedule 1 le_rfl (0 : Fin 3)).pairAvg prodS rfl

/-- Virtual 3-operand environment `[ratStream α, ratStream β, suffixStream x (recipCutoff s)]`. -/
@[expose] def recipVirtualEnv (x : ℕ → ℤ) (s : ℕ) (i : Fin 3) : ℕ → ℤ :=
  if i = 0 then ratStream (recipAlpha x s)
  else if i = 1 then ratStream (recipBeta x s)
  else suffixStream x (recipCutoff s)

private theorem abs_recipProd_val_le {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (s : ℕ) :
    |(recipBeta x s : ℝ) * (streamVal x - (recipPrefixRat x s : ℝ))| ≤ 3 / 64 := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul
    (by exact_mod_cast abs_recipBeta_le_one hx hx_mem s : |(recipBeta x s : ℝ)| ≤ 1)
    (abs_tail_recipCutoff_le hx s) (abs_nonneg _) zero_le_one

private theorem eval_recipProdVirtual {Struct : Type v} {x : ℕ → ℤ}
    (hx : IsSignedStream x) (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1)
    (s : ℕ) (sEnv : Struct → Bool) (r : ℕ) :
    (((varSchedule 1 le_rfl (1 : Fin 3)).mul (varSchedule 1 le_rfl (2 : Fin 3)) rfl).digitProg
        r).eval (recipVirtualEnv x s) sEnv = recipProdStream x s r := by
  have hβ := abs_recipBeta_le_one hx hx_mem s
  change ((diffDigitProg mulResProg r).substDigits _).eval _ sEnv = _
  rw [QueryProg.eval_substDigits]
  let cMul : Fin 2 → ℕ → ℤ := fun b =>
    if b = 0 then ratStream (recipBeta x s) else suffixStream x (recipCutoff s)
  have hmul : (fun (b : Fin 2) w =>
      ((if b = 0 then varSchedule 1 le_rfl (1 : Fin 3)
        else varSchedule 1 le_rfl (2 : Fin 3)).digitProg w).eval (recipVirtualEnv x s) sEnv) =
      cMul := by ext b w; fin_cases b <;> rfl
  rw [hmul]
  exact eval_diffDigitProg mulResProg _
    (by simpa only [show cMul 0 = ratStream (recipBeta x s) from rfl,
          show cMul 1 = suffixStream x (recipCutoff s) from rfl,
          streamVal_ratStream hβ, streamVal_suffixStream hx, recipPrefixRat_cast] using
        (abs_recipProd_val_le hx hx_mem s).trans (by norm_num))
    (mulApprox_isScaledApprox (ratStream_isSignedStream hβ) (suffixStream_isSignedStream hx _))
    (fun t => eval_mulResProg t cMul sEnv) r

private theorem eval_recipHalfVirtualSchedule {Struct : Type v} {x : ℕ → ℤ}
    (hx : IsSignedStream x) (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1)
    (s : ℕ) (sEnv : Struct → Bool) (u : ℕ) :
    (recipHalfVirtualSchedule.digitProg u).eval (recipVirtualEnv x s) sEnv =
      recipHalfStream x s u := by
  have hα := abs_recipAlpha_le_one hx hx_mem s
  change ((diffDigitProg pairAvgResProg u).substDigits _).eval _ sEnv = _
  rw [QueryProg.eval_substDigits]
  let cAvg : Fin 2 → ℕ → ℤ := fun b =>
    if b = 0 then ratStream (recipAlpha x s) else recipProdStream x s
  let prodS : StreamSchedule (Fin 3) Struct :=
    (varSchedule 1 le_rfl (1 : Fin 3)).mul (varSchedule 1 le_rfl (2 : Fin 3)) rfl
  have hchild : (fun (b : Fin 2) w =>
      ((if b = 0 then varSchedule 1 le_rfl (0 : Fin 3) else prodS).digitProg
          w).eval (recipVirtualEnv x s) sEnv) = cAvg := by
    ext b w; fin_cases b; exacts [rfl, eval_recipProdVirtual hx hx_mem s sEnv w]
  rw [hchild]
  have hbavg : |(streamVal (cAvg 0) + streamVal (cAvg 1)) / 2| ≤ 1 := by
    rw [show cAvg 0 = ratStream (recipAlpha x s) from rfl,
      show cAvg 1 = recipProdStream x s from rfl,
      streamVal_ratStream hα, streamVal_recipProdStream hx hx_mem s, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hαR : |(recipAlpha x s : ℝ)| ≤ 1 := by exact_mod_cast hα
    have hpR := abs_recipProd_val_le hx hx_mem s
    linarith [abs_add_le (recipAlpha x s : ℝ)
      ((recipBeta x s : ℝ) * (streamVal x - (recipPrefixRat x s : ℝ)))]
  exact eval_diffDigitProg pairAvgResProg _ hbavg
    (pairAvgApprox_isScaledApprox (ratStream_isSignedStream hα)
      (recipProdStream_isSignedStream hx hx_mem s))
    (fun t => eval_pairAvgResProg t cAvg sEnv) u

private theorem recip64Approx_emod_sixteen {x : ℕ → ℤ}
    (hx : IsSignedStream x) (hx_mem : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (s : ℕ) :
    recip64Approx x s % 16 =
      (intPrefix (recipHalfStream x s) (s + 8) % (2 : ℤ) ^ (11 : ℕ)) / 128 := by
  set y := recipHalfStream x s
  have hα_le : |(recipAlpha x s : ℝ)| ≤ 1 / 12 := by
    have hlo := (recipPrefixRat_mem_Icc hx hx_mem s).1
    unfold recipAlpha; push_cast
    rw [abs_of_pos (div_pos (by norm_num) (by linarith))]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hy_val : |streamVal y| ≤ 1 / 8 := by
    rw [streamVal_recipHalfStream hx hx_mem s, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (recipAlpha x s : ℝ)
      ((recipBeta x s : ℝ) * (streamVal x - (recipPrefixRat x s : ℝ))),
      abs_recipProd_val_le hx hx_mem s]
  have hy_err := abs_streamVal_sub_streamPrefix_le (recipHalfStream_isSignedStream hx hx_mem s)
    (s + 8)
  have herr_le : (6 : ℝ) / (2 : ℝ) ^ (s + 8) ≤ 6 / 256 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((by norm_num : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ)) ▸ pow_le_pow_right₀ (by norm_num) (by omega))
  have hint_le : |intPrefix y (s + 8)| ≤ (2 : ℤ) ^ (s + 7) := by
    have hpref : |streamPrefix y (s + 8)| ≤ 1 / 2 := by
      have htri := abs_sub_le (streamPrefix y (s + 8)) (streamVal y) 0
      simp only [sub_zero] at htri; rw [abs_sub_comm] at hy_err; linarith
    rw [streamPrefix_eq_intPrefix_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + 8)),
      div_le_iff₀ (by positivity)] at hpref
    exact_mod_cast (by
      rwa [show (1 / 2 : ℝ) * (2 : ℝ) ^ (s + 8) = (((2 : ℤ) ^ (s + 7) : ℤ) : ℝ) by
        push_cast; ring, ← Int.cast_abs] at hpref :
        ((|intPrefix y (s + 8)| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (s + 7) : ℤ) : ℝ))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hint_le
  unfold recip64Approx shiftClipApprox
  simp only [show ¬ ((s + 3 : ℕ) : ℤ) + 1 + 4 < 0 by omega, ↓reduceIte,
    show (((s + 3 : ℕ) : ℤ) + 1 + 4).toNat = s + 8 by omega, show s + 3 + 4 = s + 7 by omega]
  rw [min_eq_right hhi, max_eq_right hlo, Int.ediv_ediv_of_nonneg (by decide),
    show (16 : ℤ) * 8 = (2 : ℤ) ^ (7 : ℕ) by decide,
    show (16 : ℤ) = (2 : ℤ) ^ (4 : ℕ) by decide,
    ediv_two_pow_emod_eq, show (2 : ℤ) ^ (7 : ℕ) = 128 by decide]

/-- Outer fixed-depth query tree over the 3 virtual reciprocal streams. -/
@[expose] noncomputable def recipOuterProg {Struct : Type v} (s : ℕ) :
    QueryProg (Fin 3) Struct ℤ :=
  ((windowPrefixModProg () 11 (s + 8)).map (· / 128)).substDigits fun _ u =>
    recipHalfVirtualSchedule.digitProg u

/-- Uncompiled early-word / suffix child query trees realizing `recipVirtualEnv`: streams `0, 1`
query places `j ≤ recipCutoff s` and stream `2` (`suffixStream`) queries `env ()` directly only
at places `r > recipCutoff s` (helper after [OpenAI2026LogSpace, Lemma 10.5]; see #9181). -/
@[expose] def recipChild {Struct : Type v} (s : ℕ) (op : Fin 3) (r : ℕ) :
    QueryProg Unit Struct ℤ :=
  if op = 0 then
    (intPrefixProg () (recipCutoff s)).map fun (P : ℤ) =>
      let x0 : ℚ := (P : ℚ) / (2 : ℚ) ^ recipCutoff s
      ratStream (1 / (64 * x0)) r
  else if op = 1 then
    (intPrefixProg () (recipCutoff s)).map fun (P : ℤ) =>
      let x0 : ℚ := (P : ℚ) / (2 : ℚ) ^ recipCutoff s
      ratStream (-1 / (64 * x0 ^ 2)) r
  else
    if r ≤ recipCutoff s then .ret 0 else .queryDigit () r .ret

/-- Uncompiled mod-16 residue query tree for `recip64Approx (env ()) s` (helper after
[OpenAI2026LogSpace, Lemma 10.5]; see #9181). -/
@[expose] noncomputable def recip64ResProg {Struct : Type v} (s : ℕ) :
    QueryProg Unit Struct ℤ :=
  (recipOuterProg s).substDigits (recipChild s)

private theorem eval_recipChild_eq {Struct : Type v} (s : ℕ)
    (env : Unit → ℕ → ℤ) (sEnv : Struct → Bool) :
    (fun op r => (recipChild s op r).eval env sEnv) = recipVirtualEnv (env ()) s := by
  ext op r
  fin_cases op <;>
    simp [recipChild, recipVirtualEnv, QueryProg.eval_map, QueryProg.eval,
      eval_intPrefixProg, recipAlpha, recipBeta, recipPrefixRat, suffixStream,
      apply_ite (QueryProg.eval · env sEnv)]

theorem eval_recip64ResProg {Struct : Type v} (s : ℕ)
    {env : Unit → ℕ → ℤ} (hx : IsSignedStream (env ()))
    (hx_mem : streamVal (env ()) ∈ Set.Icc (1 / 4 : ℝ) 1) (sEnv : Struct → Bool) :
    (recip64ResProg s).eval env sEnv = recip64Approx (env ()) s % 16 := by
  unfold recip64ResProg recipOuterProg
  rw [QueryProg.eval_substDigits, eval_recipChild_eq, QueryProg.eval_substDigits,
    QueryProg.eval_map, eval_windowPrefixModProg,
    funext fun u => eval_recipHalfVirtualSchedule hx hx_mem s sEnv u,
    recip64Approx_emod_sixteen hx hx_mem s]

/-! ### Active queries and lookahead bound -/

theorem mem_activeQueries_recipOuterProg_digit {Struct : Type v} (s : ℕ)
    (vEnv : Fin 3 → ℕ → ℤ) (sEnv : Struct → Bool) {op : Fin 3} {r : ℕ}
    (hev : QueryEvent.digit op r ∈ (recipOuterProg s).activeQueries vEnv sEnv) :
    r ≤ s + (8 + (recipHalfVirtualSchedule (Struct := Struct)).lookaheadCoeff) := by
  set H := recipHalfVirtualSchedule (Struct := Struct)
  rcases QueryProg.mem_activeQueries_substDigits _ _ vEnv sEnv hev with
    ⟨_, _, hEq⟩ | ⟨_, u, hd, hevH⟩
  · nomatch hEq
  · obtain ⟨_, hu, hEq⟩ := mem_activeQueries_windowPrefixModProg () 11 (s + 8) _ sEnv
      (QueryProg.activeQueries_map _ _ _ _ ▸ hd)
    cases hEq
    have hLookH := H.lookahead u vEnv sEnv hevH
    have hslack : H.slack = 1 := rfl
    rw [hslack, Nat.mul_one] at hLookH
    omega

private theorem lookahead_recip64ResProg {Struct : Type v} {d : ℕ} (hd : 1 ≤ d) (s : ℕ)
    (env : Unit → ℕ → ℤ) (sEnv : Struct → Bool) {op : Unit} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ (recip64ResProg s).activeQueries env sEnv) :
    j ≤ s + (8 + (recipHalfVirtualSchedule (Struct := Struct)).lookaheadCoeff) * d := by
  set H := recipHalfVirtualSchedule (Struct := Struct)
  set C₀ := 8 + H.lookaheadCoeff
  have hC₀d : C₀ ≤ C₀ * d := Nat.le_mul_of_pos_right C₀ hd
  rcases QueryProg.mem_activeQueries_substDigits _ _ env sEnv hev with
    ⟨_, _, hEq⟩ | ⟨vOp, r, hdOut, hevC⟩
  · nomatch hEq
  · have hr : r ≤ s + C₀ := mem_activeQueries_recipOuterProg_digit s _ sEnv hdOut
    unfold recipChild at hevC
    split_ifs at hevC
    any_goals
      rw [QueryProg.activeQueries_map] at hevC
      obtain ⟨_, hj, hEq⟩ := mem_activeQueries_intPrefixProg () (recipCutoff s) env sEnv hevC
      cases hEq
      have hrc : recipCutoff s = s / 2 + 7 := rfl
      omega
    · nomatch hevC
    · rcases List.mem_cons.mp hevC with hEq | hevC
      · cases hEq; omega
      · nomatch hevC

/-! ### Uncompiled reciprocal schedule -/

/-- Uncompiled early-word reciprocal query schedule on `[1 / 4, 1]` after, and not a machine-space
formalization of, [OpenAI2026LogSpace, Lemma 10.5] (native space realization is tracked in #9181):
computes `1 / (64 * val ())` for `streamVal (env ()) ∈ [1 / 4, 1]` with digit lookahead
`j ≤ t + (8 + recipHalfVirtualSchedule.lookaheadCoeff) * d`. -/
@[expose] noncomputable def recip64Schedule {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) :
    StreamSchedule Unit Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => IsNormSignedStream (env ()) ∧ streamVal (env ()) ∈ Set.Icc (1 / 4 : ℝ) 1)
    (fun val _ => 1 / (64 * val ()))
    (fun env _ => recip64Approx (env ()))
    recip64ResProg (8 + (recipHalfVirtualSchedule (Struct := Struct)).lookaheadCoeff)
    (fun {env _} ⟨_, hlo, _⟩ => by
      have hge16 : (16 : ℝ) ≤ 64 * streamVal (env ()) := by linarith
      have hpos : (0 : ℝ) < 64 * streamVal (env ()) := by linarith
      rw [abs_of_pos (div_pos one_pos hpos)]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hge16).trans (by norm_num))
    (fun ⟨⟨hs, _⟩, hmem⟩ => recip64Approx_isScaledApprox hs hmem)
    (fun ⟨⟨hs, _⟩, hmem⟩ s => eval_recip64ResProg s hs hmem _)
    (fun s env sEnv _ _ hev => by exact lookahead_recip64ResProg hd s env sEnv hev)

/-- Compose a `StreamSchedule` whose target value lies in `[1 / 4, 1]` with `recip64Schedule` to
obtain `1 / (64 * S)`. -/
@[expose] noncomputable def StreamSchedule.recip64 {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) : StreamSchedule Op Struct :=
  let raw := (recip64Schedule S.slack S.slack_pos).compOfLookahead (fun _ => S)
    S.lookaheadCoeff (fun _ => rfl) (fun _ => le_rfl)
  raw.weakenValid
    (fun env sEnv =>
      S.ValidEnv env sEnv ∧
        S.targetVal (fun op => streamVal (env op)) sEnv ∈ Set.Icc (1 / 4 : ℝ) 1)
    (fun ⟨hS, hMem⟩ => ⟨fun _ => hS, S.emits_norm hS, by rwa [S.emits_exact hS]⟩)

end ReciprocalSchedule

/-! ## Zero-padded detector rank -/

section RankSchedule

/-! ### Counting and fold query trees -/

/-- Count how many elements `w` in `ws` satisfy `0 ≤ cmpPrefixProg w i K`. -/
@[expose] def countAtLeastProg {Op : Type u} {Struct : Type v} (i : Op) (K : ℕ) :
    List Op → ℕ → QueryProg Op Struct ℕ
  | [], cnt => .ret cnt
  | w :: ws, cnt =>
      (cmpPrefixProg w i K).bind fun c =>
        countAtLeastProg i K ws (if 0 ≤ c then cnt + 1 else cnt)

/-- Uncompiled outer scan over candidate elements `rem` for the zero-padded detector rank, tracking
the index `best : Option Op` with largest positive `intPrefix` among elements exceeded or matched
by at least `k` members of `items`. -/
@[expose] def zeroPaddedRankFoldProg {Op : Type u} {Struct : Type v} (k : ℕ) (items : List Op)
    (K : ℕ) : List Op → Option Op → QueryProg Op Struct (Option Op)
  | [], best => .ret best
  | i :: rest, best =>
      (countAtLeastProg i K items 0).bind fun cnt =>
        if k ≤ cnt then
          (cmpWithConstProg i (fun _ => 0) K).bind fun cPos =>
            if 0 < cPos then
              match best with
              | none => zeroPaddedRankFoldProg k items K rest (some i)
              | some b =>
                  (cmpPrefixProg i b K).bind fun cBest =>
                    zeroPaddedRankFoldProg k items K rest (if 0 < cBest then some i else some b)
            else
              zeroPaddedRankFoldProg k items K rest best
        else
          zeroPaddedRankFoldProg k items K rest best

/-- Uncompiled mod-16 residue query tree for `zeroPaddedRankApprox k items.toFinset env s`
(clamping negative order statistics up to `0` as in `Finset.kthLargest`; helper after
[OpenAI2026LogSpace, Lemma 10.6] and Sections 4.2, 8.2; see #9181). -/
@[expose] def zeroPaddedRankListResProg {Op : Type u} {Struct : Type v}
    (k : ℕ) (items : List Op) (s : ℕ) : QueryProg Op Struct ℤ :=
  (zeroPaddedRankFoldProg k items (s + 4) items none).bind fun best =>
    match best with
    | none => .ret 0
    | some b => (windowPrefixModProg b 8 (s + 4)).map (· / 16)

/-! ### Evaluation correctness -/

private theorem eval_countAtLeastProg {Op : Type u} {Struct : Type v}
    (i : Op) (K : ℕ) (ws : List Op) (cnt : ℕ)
    {env : Op → ℕ → ℤ} (hi : IsSignedStream (env i))
    (hws : ∀ w ∈ ws, IsSignedStream (env w)) (sEnv : Struct → Bool) :
    (countAtLeastProg i K ws cnt).eval env sEnv =
      cnt + (ws.filter fun w => decide (intPrefix (env i) K ≤ intPrefix (env w) K)).length := by
  induction ws generalizing cnt with
  | nil => simp [countAtLeastProg, QueryProg.eval]
  | cons w ws ih =>
    have hw : IsSignedStream (env w) := hws w List.mem_cons_self
    simp only [countAtLeastProg, QueryProg.eval_bind, eval_cmpPrefixProg,
      ih _ fun w' hm => hws w' (List.mem_cons_of_mem w hm), List.filter_cons]
    by_cases hle : intPrefix (env i) K ≤ intPrefix (env w) K
    · simp [(cmpPrefix_nonneg_iff hw hi K).mpr hle, hle]; omega
    · simp [(cmpPrefix_nonneg_iff hw hi K).not.mpr hle, hle]

private def optIntPrefix {Op : Type u} (env : Op → ℕ → ℤ) (K : ℕ) : Option Op → ℤ
  | none => 0
  | some b => intPrefix (env b) K

private def foldQualMax {Op : Type u} (P : Op → Prop) [DecidablePred P] (h : Op → ℤ) :
    List Op → ℤ → ℤ
  | [], acc => acc
  | i :: rest, acc => foldQualMax P h rest (if P i then max acc (h i) else acc)

private theorem acc_le_foldQualMax {Op : Type u} (P : Op → Prop) [DecidablePred P] (h : Op → ℤ)
    (rem : List Op) (acc : ℤ) :
    acc ≤ foldQualMax P h rem acc := by
  induction rem generalizing acc with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [foldQualMax]; split_ifs
    exacts [(le_max_left _ _).trans (ih _), ih _]

private theorem mem_le_foldQualMax {Op : Type u} (P : Op → Prop) [DecidablePred P] (h : Op → ℤ)
    (rem : List Op) (acc : ℤ) {x : Op} (hx : x ∈ rem) (hPx : P x) :
    h x ≤ foldQualMax P h rem acc := by
  induction rem generalizing acc with
  | nil => nomatch hx
  | cons i rest ih =>
    simp only [foldQualMax]
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · simp only [hPx, ↓reduceIte]
      exact (le_max_right acc (h x)).trans (acc_le_foldQualMax P h rest _)
    · exact ih _ hx_rest

private theorem foldQualMax_le {Op : Type u} (P : Op → Prop) [DecidablePred P] (h : Op → ℤ)
    (rem : List Op) (acc U : ℤ) (hacc : acc ≤ U) (hrem : ∀ x ∈ rem, P x → h x ≤ U) :
    foldQualMax P h rem acc ≤ U := by
  induction rem generalizing acc with
  | nil => exact hacc
  | cons i rest ih =>
    simp only [foldQualMax]
    refine ih _ ?_ fun x hx => hrem x (List.mem_cons_of_mem i hx)
    split_ifs with hPi
    exacts [max_le hacc (hrem i List.mem_cons_self hPi), hacc]

private theorem eval_zeroPaddedRankFoldProg_optIntPrefix {Op : Type u} [DecidableEq Op]
    {Struct : Type v}
    (k : ℕ) (items : List Op) (hNodup : items.Nodup) (K : ℕ)
    (rem : List Op) (hSub : ∀ x ∈ rem, x ∈ items)
    {env : Op → ℕ → ℤ} (hEnv : ∀ x ∈ items, IsSignedStream (env x)) (sEnv : Struct → Bool)
    (best : Option Op)
    (hBestMem : ∀ b, best = some b → b ∈ items)
    (hBestNonneg : 0 ≤ optIntPrefix env K best) :
    let h : Op → ℤ := fun x => intPrefix (env x) K
    let P : Op → Prop := fun x => k ≤ #{w ∈ items.toFinset | h x ≤ h w}
    (∀ b, (zeroPaddedRankFoldProg k items K rem best).eval env sEnv = some b →
        b ∈ items) ∧
      optIntPrefix env K ((zeroPaddedRankFoldProg k items K rem best).eval env sEnv) =
        foldQualMax P h rem (optIntPrefix env K best) := by
  intro h P
  have cmpPos : ∀ {x y : ℕ → ℤ}, IsSignedStream x → IsSignedStream y →
      (0 < cmpPrefix x y K ↔ intPrefix y K < intPrefix x K) := fun hx hy => by
    rw [← not_le, cmpPrefix_nonpos_iff hx hy K, not_le]
  induction rem generalizing best with
  | nil => exact ⟨hBestMem, rfl⟩
  | cons i rest ih =>
    have hi_mem : i ∈ items := hSub i List.mem_cons_self
    have hrest_sub : ∀ x ∈ rest, x ∈ items := fun x hx => hSub x (List.mem_cons_of_mem i hx)
    have hcnt : (countAtLeastProg i K items 0).eval env sEnv =
        #{w ∈ items.toFinset | h i ≤ h w} := by
      rw [eval_countAtLeastProg i K items 0 (hEnv i hi_mem) hEnv sEnv, Nat.zero_add,
        ← List.toFinset_card_of_nodup (hNodup.filter _)]
      congr 1; ext w; simp [h, List.mem_toFinset, mem_filter]
    let step (next : Option Op) (hmem : ∀ b, next = some b → b ∈ items)
        (hval : optIntPrefix env K next = max (optIntPrefix env K best) (h i)) :=
      hval ▸ ih (hSub := hrest_sub) next hmem (hval ▸ hBestNonneg.trans (le_max_left _ _))
    simp only [zeroPaddedRankFoldProg, QueryProg.eval_bind, hcnt, foldQualMax, P]
    split_ifs with hPi
    · have h0 : intPrefix (fun _ => 0) K = 0 := sum_eq_zero fun _ _ => zero_mul _
      have hiMem : ∀ b, some i = some b → b ∈ items := fun _ hb => Option.some.inj hb ▸ hi_mem
      simp only [QueryProg.eval_bind, eval_cmpWithConstProg,
        cmpPos (hEnv i hi_mem) isSignedStream_zero, h0]
      split_ifs with hpos
      · cases best with
        | none => exact step (some i) hiMem (max_eq_right hpos.le).symm
        | some b =>
          simp only [QueryProg.eval_bind, eval_cmpPrefixProg,
            cmpPos (hEnv i hi_mem) (hEnv b (hBestMem b rfl))]
          split_ifs with hlt
          exacts [step (some i) hiMem (max_eq_right hlt.le).symm,
            step (some b) hBestMem (max_eq_left (not_lt.mp hlt)).symm]
      · exact step best hBestMem (max_eq_left ((not_lt.mp hpos).trans hBestNonneg)).symm
    · exact ih (hSub := hrest_sub) best hBestMem hBestNonneg

theorem eval_zeroPaddedRankListResProg {Op : Type u} [DecidableEq Op] {Struct : Type v}
    (k : ℕ) (items : List Op) (hNodup : items.Nodup) (s : ℕ)
    {env : Op → ℕ → ℤ} (hEnv : ∀ x ∈ items, IsSignedStream (env x)) (sEnv : Struct → Bool) :
    (zeroPaddedRankListResProg k items s).eval env sEnv =
      zeroPaddedRankApprox k items.toFinset env s % 16 := by
  set h : Op → ℤ := fun x => intPrefix (env x) (s + 4)
  set P : Op → Prop := fun x => k ≤ #{w ∈ items.toFinset | h x ≤ h w}
  obtain ⟨_, hFoldVal⟩ := eval_zeroPaddedRankFoldProg_optIntPrefix k items hNodup (s + 4)
    items (fun _ hx => hx) hEnv sEnv none (fun _ hb => nomatch hb) le_rfl
  have hkth : foldQualMax P h items 0 = kthLargest k items.toFinset h := le_antisymm
    (foldQualMax_le P h items 0 _ (le_max' _ _ (mem_insert_self _ _)) fun x hx hPx =>
      le_max' _ _ (mem_insert_of_mem
        (mem_image_of_mem h (mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hPx⟩))))
    (max'_le _ _ _ fun r hr => by
      rcases mem_insert.mp hr with rfl | hr
      · exact acc_le_foldQualMax P h items 0
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
        exact mem_le_foldQualMax P h items 0 (List.mem_toFinset.mp (mem_filter.mp hx).1)
          (mem_filter.mp hx).2)
  dsimp only [optIntPrefix] at hFoldVal
  rw [zeroPaddedRankListResProg, QueryProg.eval_bind, zeroPaddedRankApprox, ← hkth, ← hFoldVal]
  cases (zeroPaddedRankFoldProg k items (s + 4) items none).eval env sEnv with
  | none => rfl
  | some b =>
    simp only [QueryProg.eval_map, eval_windowPrefixModProg, emod_two_pow_eight_div_sixteen]

/-! ### Active queries and lookahead bound -/

private theorem mem_activeQueries_countAtLeastProg {Op : Type u} {Struct : Type v}
    (i : Op) (K : ℕ) (ws : List Op) (cnt : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (countAtLeastProg i K ws cnt).activeQueries env sEnv) :
    ∃ op j, j ≤ K ∧ ev = .digit op j := by
  induction ws generalizing cnt with
  | nil => nomatch hev
  | cons w ws ih =>
    simp only [countAtLeastProg, QueryProg.activeQueries_bind, List.mem_append] at hev
    rcases hev with h₀ | h₁
    · exact mem_activeQueries_cmpPrefixProg w i K env sEnv h₀
    · exact ih _ h₁

theorem mem_activeQueries_zeroPaddedRankFoldProg {Op : Type u} {Struct : Type v}
    (k : ℕ) (items : List Op) (K : ℕ) (rem : List Op) (best : Option Op)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op Struct}
    (hev : ev ∈ (zeroPaddedRankFoldProg k items K rem best).activeQueries env sEnv) :
    ∃ op j, j ≤ K ∧ ev = .digit op j := by
  induction rem generalizing best with
  | nil => nomatch hev
  | cons i rest ih =>
    simp only [zeroPaddedRankFoldProg, QueryProg.activeQueries_bind, List.mem_append] at hev
    rcases hev with h₀ | h₁
    · exact mem_activeQueries_countAtLeastProg i K items 0 env sEnv h₀
    split_ifs at h₁; swap; · exact ih _ h₁
    simp only [QueryProg.activeQueries_bind, List.mem_append] at h₁
    rcases h₁ with h₀ | h₂
    · obtain ⟨j, hj, rfl⟩ := mem_activeQueries_cmpWithConstProg i (fun _ => 0) K env sEnv h₀
      exact ⟨i, j, hj, rfl⟩
    split_ifs at h₂; swap; · exact ih _ h₂
    cases best with
    | none => exact ih _ h₂
    | some b =>
      simp only [QueryProg.activeQueries_bind, List.mem_append] at h₂
      rcases h₂ with h₀ | h₃
      · exact mem_activeQueries_cmpPrefixProg i b K env sEnv h₀
      · exact ih _ h₃

private theorem lookahead_zeroPaddedRankListResProg {Op : Type u} {Struct : Type v}
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (items : List Op) (s : ℕ)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) {op : Op} {j : ℕ}
    (hev : QueryEvent.digit op j ∈ (zeroPaddedRankListResProg k items s).activeQueries env sEnv) :
    j ≤ s + 4 * d := by
  have h4 := Nat.le_mul_of_pos_right 4 hd
  simp only [zeroPaddedRankListResProg, QueryProg.activeQueries_bind, List.mem_append] at hev
  rcases hev with h₀ | hev₁
  · obtain ⟨_, _, hj, hEq⟩ :=
      mem_activeQueries_zeroPaddedRankFoldProg k items (s + 4) items none env sEnv h₀
    cases hEq; omega
  · cases hbest : (zeroPaddedRankFoldProg k items (s + 4) items none).eval env sEnv with
    | none => rw [hbest] at hev₁; nomatch hev₁
    | some b =>
      rw [hbest, QueryProg.activeQueries_map] at hev₁
      obtain ⟨_, hj, hEq⟩ := mem_activeQueries_windowPrefixModProg b 8 (s + 4) env sEnv hev₁
      cases hEq; omega

/-! ### Uncompiled rank schedules -/

/-- Uncompiled zero-padded detector-rank query schedule over a duplicate-free list (intermediate
helper after, and not a machine-space formalization of, [OpenAI2026LogSpace, Lemma 10.6] and
Sections 4.2, 8.2; native space realization is tracked in #9181): computes
`Finset.kthLargest k items.toFinset` (clamping negative order statistics up to `0`) with digit
lookahead `j ≤ t + 4 * d`. -/
@[expose] noncomputable def zeroPaddedRankListSchedule {Op : Type u} [DecidableEq Op]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (items : List Op) (hNodup : items.Nodup) :
    StreamSchedule Op Struct :=
  scheduleOfMod16Prog d hd
    (fun env _ => ∀ x ∈ items.toFinset, IsNormSignedStream (env x))
    (fun val _ => kthLargest k items.toFinset val)
    (fun env _ => zeroPaddedRankApprox k items.toFinset env)
    (zeroPaddedRankListResProg k items) 4
    (fun hV => by
      rw [abs_le]
      refine ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans kthLargest_nonneg, ?_⟩
      exact kthLargest_le zero_le_one fun x hx => (abs_le.mp (hV x hx).2).2)
    (fun hV => zeroPaddedRankApprox_isScaledApprox k items.toFinset fun x hx => (hV x hx).1)
    (fun hV s => eval_zeroPaddedRankListResProg k items hNodup s
      (fun x hx => (hV x (List.mem_toFinset.mpr hx)).1) _)
    (fun s env sEnv _ _ hev => by
      exact lookahead_zeroPaddedRankListResProg hd k items s env sEnv hev)

/-- Noncomputable `Finset` wrapper for `zeroPaddedRankListSchedule` (uncompiled helper after
[OpenAI2026LogSpace, Lemma 10.6]; see #9181). Because `Finset.toList` uses `Classical.choose` to
pick an arbitrary list ordering, any future machine-realizable stage must pass an explicit
duplicate-free list directly to `zeroPaddedRankListSchedule`. -/
@[expose] noncomputable def zeroPaddedRankFinsetSchedule {Op : Type u} [DecidableEq Op]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (s : Finset Op) :
    StreamSchedule Op Struct :=
  let raw := zeroPaddedRankListSchedule (Struct := Struct) d hd k s.toList s.nodup_toList
  (raw.weakenValid (fun env _ => ∀ x ∈ s, IsNormSignedStream (env x))
    (fun hV x hx => hV x (s.toList_toFinset ▸ hx))).congrTarget
    (fun val _ => kthLargest k s val)
    (fun _ => by
      change kthLargest k s.toList.toFinset _ = kthLargest k s _
      rw [s.toList_toFinset])

end RankSchedule

end Cslib.StreamArithmetic
