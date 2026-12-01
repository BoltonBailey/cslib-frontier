/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
public import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# One-sided-error amplification via independent repetition

This module provides probability amplification for one-sided-error randomized verifiers:
repeating a verifier that accepts yes-instances with probability at least `1 / q(|x|)` and
always rejects no-instances for `q(|x|)` independent trials (`Cslib.Complexity.repeatAny`)
boosts the yes-instance acceptance probability to at least `1 / 2` while preserving zero error
on no-instances.

It also establishes that `Cslib.Complexity.repeatAny` preserves polynomial-time oracle
computability (`ComputableInPolyTimeWithOracle`).

## Main results

* `Cslib.Complexity.decidesWithOneSidedError_repeatAny_of_inv_bound`: boosting a
  `1 / q(|x|)` one-sided-error verifier to standard `1 / 2` one-sided error via `q(|x|)` trials.
* `Cslib.Complexity.computableInPolyTimeWithOracle_repeatAny`: oracle-polynomial-time
  closure of `Cslib.Complexity.repeatAny`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset

/-- Repeating a one-sided-error verifier whose single-trial acceptance probability on yes-instances
is at least `1 / q(|x|)` for `q(|x|)` independent trials achieves acceptance probability at least
`1 / 2`. -/
theorem decidesWithOneSidedError_repeatAny_of_inv_bound {α : Type} (enc : α ↪ List Bool)
    {q p : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}
    (hyes : ∀ a ∈ A, 2 ^ p.eval (enc a).length ≤
      q.eval (enc a).length * acceptCount V a (p.eval (enc a).length))
    (hno : ∀ a ∉ A, ∀ r : Fin (p.eval (enc a).length) → Bool, V (a, List.ofFn r) = false) :
    DecidesWithOneSidedError enc (q * p) (Cslib.Complexity.repeatAny enc q p V) A := by
  intro a
  refine ⟨fun ha => two_pow_le_two_mul_acceptCount_repeatAny (hyes a ha), fun ha r => ?_⟩
  rw [← Bool.not_eq_true]
  intro htrue
  have hr' : Cslib.Complexity.repeatAny enc q p V (a, List.ofFn (fun i :
      Fin (q.eval (enc a).length * p.eval (enc a).length) =>
      r ⟨i.val, by rw [Polynomial.eval_mul]; exact i.isLt⟩)) = true := by
    have hlist : List.ofFn (fun i : Fin (q.eval (enc a).length * p.eval (enc a).length) =>
        r ⟨i.val, by rw [Polynomial.eval_mul]; exact i.isLt⟩) = List.ofFn r :=
      List.ext_getElem (by simp [Polynomial.eval_mul]) fun i _ _ => by simp
    rwa [hlist]
  obtain ⟨j, hj⟩ := (repeatAny_ofFn_eq_true_iff (enc := enc) (q := q) (p := p) (V := V) a _).mp hr'
  rw [hno a ha] at hj
  cases hj

/-- Repeating an oracle-polynomial-time verifier `q(|x|)` times over blocks of `p(|x|)` bits
(`Cslib.Complexity.repeatAny`) remains computable in polynomial time with the same oracle. -/
theorem computableInPolyTimeWithOracle_repeatAny {α : Type} {enc : α ↪ List Bool}
    {X : Set (List Bool)} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle X V (encPair enc encBits) encBool)
    (q p : Polynomial ℕ) :
    ComputableInPolyTimeWithOracle X (Cslib.Complexity.repeatAny enc q p V)
      (encPair enc encBits) encBool := by
  obtain ⟨progV, hprogV_ppt, hprogV_eq⟩ := hV
  let encX := encPair enc encBits
  let encS := encPair encUnary encBool
  let count (x : α × List Bool) : ℕ := q.eval (enc x.1).length
  let width (x : α × List Bool) : ℕ := p.eval (enc x.1).length
  let rows (x : α × List Bool) : List (List Bool) :=
    BitString.listRows (count x) (width x) x.2
  let step (x : α × List Bool) (s : ℕ × Bool) : WordQueryComp Unit (ℕ × Bool) :=
    (fun b => (s.1 + 1, s.2 || b)) <$> progV (x.1, (rows x).getD s.1 [])
  have hcount_pt : ComputableInPolyTime count encX encUnary := by
    unfold count encX; fun_prop
  have hwidth_pt : ComputableInPolyTime width encX encUnary := by
    unfold width encX; fun_prop
  have hrows_pt : ComputableInPolyTime rows encX (encList encBits) := by
    unfold rows; fun_prop
  have hinit_pt : ComputableInPolyTime (fun _ : α × List Bool => (0, false)) encX encS :=
    ComputableInPolyTime.const (0, false)
  have harg_pt : ComputableInPolyTime
      (fun pair : (α × List Bool) × (ℕ × Bool) => (pair.1.1, (rows pair.1).getD pair.2.1 []))
      (encPair encX encS) (encPair enc encBits) := by
    have h1 : ComputableInPolyTime (fun pair : (α × List Bool) × (ℕ × Bool) => pair.1.1)
        (encPair encX encS) enc :=
      (ComputableInPolyTime.fst enc encBits).comp (.fst _ _)
    have h2 : ComputableInPolyTime
        (fun pair : (α × List Bool) × (ℕ × Bool) => (rows pair.1).getD pair.2.1 [])
        (encPair encX encS) encBits := by
      have hr : ComputableInPolyTime (fun pair : (α × List Bool) × (ℕ × Bool) => rows pair.1)
          (encPair encX encS) (encList encBits) := hrows_pt.comp (.fst _ _)
      have hi : ComputableInPolyTime (fun pair : (α × List Bool) × (ℕ × Bool) => pair.2.1)
          (encPair encX encS) encUnary :=
        (ComputableInPolyTime.fst encUnary encBool).comp (.snd _ _)
      exact (ComputableInPolyTime.listGetD (encA := encBits) ([] : List Bool)).comp (hr.prod hi)
    exact h1.prod h2
  have hpost_pt : ComputableInPolyTime
      (fun pair : ((α × List Bool) × (ℕ × Bool)) × Bool => (pair.1.2.1 + 1, pair.1.2.2 || pair.2))
      (encPair (encPair encX encS) encBool) encS := by
    have hs1 : ComputableInPolyTime
        (fun pair : ((α × List Bool) × (ℕ × Bool)) × Bool => pair.1.2.1 + 1)
        (encPair (encPair encX encS) encBool) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary encBool).comp
          ((ComputableInPolyTime.snd encX encS).comp (.fst _ _))) (.const 1)
    have hs2 : ComputableInPolyTime
        (fun pair : ((α × List Bool) × (ℕ × Bool)) × Bool => pair.1.2.2 || pair.2)
        (encPair (encPair encX encS) encBool) encBool :=
      ComputableInPolyTime.bool_or.comp
        (((ComputableInPolyTime.snd encUnary encBool).comp
          ((ComputableInPolyTime.snd encX encS).comp (.fst _ _))).prod (.snd _ _))
    exact hs1.prod hs2
  have hstep_ppt : Probability.IsOraclePPTOn (encPair encX encS) encS
      (fun pair => OracleComp.interpret ProbOracleComp.query
        (step pair.1 pair.2)) := by
    have h1 := (hprogV_ppt.preprocess harg_pt).map_with
      (f := fun (pair : (α × List Bool) × (ℕ × Bool)) (b : Bool) =>
        (pair.2.1 + 1, pair.2.2 || b)) hpost_pt
    refine h1.congr fun pair => ?_
    simp [step, OracleComp.interpret_map]
  have hsize_poly : PolyBounded (fun x : α × List Bool => (encX x).length)
      (fun x => 2 * count x + 10) := by
    refine ⟨fun n => 2 * q.eval n + 10, by fun_prop, fun x => ?_⟩
    dsimp only [count]
    have hmono : q.eval (enc x.1).length ≤ q.eval (encX x).length :=
      Polynomial.eval_mono q (length_le_encPair_left enc encBits x)
    omega
  have hiter := (Probability.IsOraclePPTOn.iterateWith_spec
    (step := fun x s => OracleComp.interpret ProbOracleComp.query (step x s))
    hcount_pt hinit_pt hstep_ppt
    (fun _ i s => s.1 = i) (fun _ => rfl)
    (fun x i s _ hs next hnext => by
      simp only [step, OracleComp.interpret_map, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨b, _, rfl⟩ := hnext
      exact congrArg (· + 1) hs)
    hsize_poly
    (fun x i s hi hs => by
      simp only [encS, encPair_apply, encUnary_apply, encBool_apply, List.length_append,
        length_frame, List.length_replicate, List.length_cons, List.length_nil]
      omega)).1
  refine ⟨fun x => Prod.snd <$> OracleComp.iterate (count x) (step x) (0, false),
    ?_, fun x => ?_⟩
  · have hm := hiter.map (ComputableInPolyTime.snd encUnary encBool)
    refine hm.congr fun x => ?_
    simp [OracleComp.interpret_map, OracleComp.interpret_iterate]
  · rw [OracleComp.interpret_map]
    have hloop : ∀ k ≤ count x,
        OracleComp.interpret (m := Id) (languageOracle X)
          (OracleComp.iterate k (step x) (0, false)) =
        (k, ((rows x).take k).any fun row => V (x.1, row)) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [OracleComp.iterate, OracleComp.interpret_bind, ih (Nat.le_of_succ_le hk)]
        change OracleComp.interpret (m := Id) (languageOracle X) (step x _) = _
        simp only [step, OracleComp.interpret_map, hprogV_eq]
        have hklt : k < (rows x).length := by
          simp only [rows, BitString.length_listRows]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.any_append,
          List.any_cons, List.any_nil, Bool.or_false, List.getD_eq_getElem _ _ hklt]
        rfl
    rw [hloop (count x) le_rfl]
    have htake : (rows x).take (count x) = rows x :=
      List.take_of_length_le (by simp [rows, BitString.length_listRows])
    change ((rows x).take (count x)).any (fun row => V (x.1, row)) = _
    simp only [htake, Cslib.Complexity.repeatAny, Cslib.Complexity.repeatVotes, List.any_map,
      Function.comp_def, id_eq, rows, count, width]

end Cslib.Complexity
