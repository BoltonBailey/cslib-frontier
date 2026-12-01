/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Total search problems, `NP`-hardness, and `NP = coNP`

A total `FNP` search problem (`Cslib.Complexity.TFNP`) is unlikely to be `NP`-hard, because any
polynomial-time reduction from an `NP`-hard decision problem to a `TFNP` relation collapses `NP` to
`coNP` ([MegiddoPapadimitriou1991]; [Papadimitriou2007], Section 2.2, p. 32).

This module formalizes this barrier at three levels of generality:

1. **Universal-property reductions** ([Papadimitriou2007], Section 2.2, p. 32): if `R ∈ FNP encB`
   (in particular `R ∈ TFNP encB`) and polynomial-time maps `f : α → β` and
   `P : α × List Bool → Bool` satisfy
   `∀ a, a ∈ A ↔ ∀ w, R (f a) w → P (a, w) = true`,
   then `A ∈ coNP encA` (`mem_coNP_of_forall_rel_iff`), because an existential witness `w` with
   `R (f a) w ∧ P (a, w) = false` certifies `a ∉ A`. Totality of `R` is not needed here because
   the biconditional itself guarantees a counterexample `w` whenever `a ∉ A`. Hence if `A` is
   `NP`-hard, then `NP = coNP` for every encoding (`NP_eq_coNP_of_NPHard_forall_rel_iff`).
2. **Single-query total search reductions**: if `R ∈ TFNP encB` and polynomial-time maps `f` and
   `P` satisfy `∀ a w, R (f a) w → (P (a, w) = true ↔ a ∈ A)`, then `A ∈ NP encA ∩ coNP encA`
   (`mem_NP_inter_coNP_of_total_search_decides`), so `NP`-hardness of `A` implies `NP = coNP`
   (`NP_eq_coNP_of_NPHard_total_search_decides`).
3. **Adaptive multi-query polynomial-time Turing reductions to `TFNP`**
   ([MegiddoPapadimitriou1991]): an `AdaptiveSearchReduction` makes `steps(|encA a|)` adaptive
   queries to any oracle returning solutions of `R ∈ TFNP encB`, maintaining a polynomially bounded
   bit-string state and deciding `A` regardless of which valid solutions the oracle returns.
   Guessing and verifying the full sequence of oracle answers puts `A ∈ NP encA ∩ coNP encA`
   (`AdaptiveSearchReduction.mem_NP_inter_coNP`), so an `NP`-hard problem with an
   `AdaptiveSearchReduction` to any `R ∈ TFNP encB` collapses `NP = coNP`
   (`NP_eq_coNP_of_NPHard_adaptiveSearchReduction`).

For the specialization of these barriers to two-player rational Nash equilibria
(`BimatrixCode.BimatrixNash`), see `CslibFrontier.GameTheory.Bimatrix.CoNPBarrier`.

## Main definitions

* `Cslib.Complexity.replayState`, `Cslib.Complexity.IsValidOracleTrace`: deterministic replay and
  oracle-trace validity for adaptive search reductions.
* `Cslib.Complexity.AdaptiveSearchReduction`: polynomial-time adaptive multi-query Turing
  reduction from a decision problem `A` to a search relation `R`.

## Main results

* `Cslib.Complexity.NP_eq_coNP_of_NPHard_mem_coNP`: an `NP`-hard problem in `coNP` implies
  `NP = coNP` for every encoding.
* `Cslib.Complexity.mem_coNP_of_forall_rel_iff`,
  `Cslib.Complexity.NP_eq_coNP_of_NPHard_forall_rel_iff`: universal-property reductions to `FNP` /
  `TFNP` place `A` in `coNP` and collapse `NP = coNP` when `A` is `NP`-hard ([Papadimitriou2007],
  Section 2.2, p. 32).
* `Cslib.Complexity.mem_NP_inter_coNP_of_total_search_decides`,
  `Cslib.Complexity.NP_eq_coNP_of_NPHard_total_search_decides`: single-query decision reductions
  to `TFNP` place `A` in `NP ∩ coNP`.
* `Cslib.Complexity.AdaptiveSearchReduction.mem_NP_inter_coNP`,
  `Cslib.Complexity.NP_eq_coNP_of_NPHard_adaptiveSearchReduction`: adaptive multi-query Turing
  reductions to `TFNP` place `A` in `NP ∩ coNP` and collapse `NP = coNP` when `A` is `NP`-hard
  ([MegiddoPapadimitriou1991]).

## References

* [N. Megiddo and C. H. Papadimitriou, *On Total Functions, Existence Theorems and Computational
  Complexity*][MegiddoPapadimitriou1991]
* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.2, p. 32
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type}

/-! ### Collapse from an `NP`-hard problem in `coNP` -/

/-- **An `NP`-hard problem in `coNP` implies `NP = coNP`**, for every encoding of instances. -/
theorem NP_eq_coNP_of_NPHard_mem_coNP {encA : α ↪ List Bool} {A : Set α}
    (hHard : NPHard encA A) (hco : A ∈ coNP encA) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC := by
  refine NP_eq_coNP_iff_coNP_subset_NP.2 fun encC B hB => ?_
  have hred : PolyTimeReducible encC encA B Aᶜ := by
    have h := hHard encC Bᶜ hB
    simpa only [compl_compl] using h.compl
  exact hred.mem_NP hco

/-! ### Universal-property and single-query reductions to `TFNP` -/

/-- **Universal-property reduction into `FNP` / `TFNP` puts `A` in `coNP`**
([Papadimitriou2007], Section 2.2, p. 32): if `R ∈ FNP encB` and polynomial-time maps `f` and `P`
satisfy `∀ a, a ∈ A ↔ ∀ w, R (f a) w → P (a, w) = true`, then `A ∈ coNP encA`. -/
theorem mem_coNP_of_forall_rel_iff {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {R : β → List Bool → Prop} (hR : R ∈ FNP encB)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {P : α × List Bool → Bool} (hP : ComputableInPolyTime P (encPair encA encBits) encBool)
    (hiff : ∀ a, a ∈ A ↔ ∀ w, R (f a) w → P (a, w) = true) :
    A ∈ coNP encA := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNP.mp hR
  obtain ⟨Q, hQ⟩ := hf.exists_polynomial_eval_length_le p
  let S : α → List Bool → Prop := fun a w => R (f a) w ∧ P (a, w) = false
  have hS_FNP : S ∈ FNP encA := by
    refine mem_FNP.mpr ⟨⟨Q, fun a w hw => (hp (f a) w hw.1).trans (hQ a)⟩,
      fun x => V (f x.1, x.2) && !(P x), ?_, fun a w => ?_⟩
    · exact bool_and' (hV.comp ((hf.comp (fst encA encBits)).prod (snd encA encBits)))
        (bool_not.comp hP)
    · simp only [S, Bool.and_eq_true, Bool.not_eq_true', hRV]
  have hdom : searchDomain S = Aᶜ := by
    ext a
    simp only [mem_searchDomain, S, Set.mem_compl_iff, hiff a, not_forall, exists_prop,
      Bool.not_eq_true]
  rw [mem_coNP, ← hdom]
  exact searchDomain_mem_NP hS_FNP

/-- **If an `NP`-hard problem reduces via a universal property to an `FNP` (in particular `TFNP`)
search problem, then `NP = coNP`** ([Papadimitriou2007], Section 2.2, p. 32). -/
theorem NP_eq_coNP_of_NPHard_forall_rel_iff {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {R : β → List Bool → Prop} (hHard : NPHard encA A) (hR : R ∈ FNP encB)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {P : α × List Bool → Bool} (hP : ComputableInPolyTime P (encPair encA encBits) encBool)
    (hiff : ∀ a, a ∈ A ↔ ∀ w, R (f a) w → P (a, w) = true) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  NP_eq_coNP_of_NPHard_mem_coNP hHard (mem_coNP_of_forall_rel_iff hR hf hP hiff)

/-- **Single-query total-search reduction puts `A` in `NP ∩ coNP`** ([MegiddoPapadimitriou1991]):
if `R ∈ TFNP encB` and polynomial-time `f` and `P` decide `A` from any solution of `R (f a)`,
then `A ∈ NP encA` and `A ∈ coNP encA`. -/
theorem mem_NP_inter_coNP_of_total_search_decides {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {R : β → List Bool → Prop} (hR : R ∈ TFNP encB)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {P : α × List Bool → Bool} (hP : ComputableInPolyTime P (encPair encA encBits) encBool)
    (hdec : ∀ a w, R (f a) w → (P (a, w) = true ↔ a ∈ A)) :
    A ∈ NP encA ∧ A ∈ coNP encA := by
  have hco : A ∈ coNP encA :=
    mem_coNP_of_forall_rel_iff hR.1 hf hP fun a =>
      ⟨fun ha w hw => (hdec a w hw).2 ha, fun hall =>
        let ⟨w, hw⟩ := hR.2 (f a); (hdec a w hw).1 (hall w hw)⟩
  have hnp : A ∈ NP encA := by
    have hco' : Aᶜ ∈ coNP encA :=
      mem_coNP_of_forall_rel_iff hR.1 hf (bool_not.comp hP) fun a =>
        ⟨fun ha w hw => by
            simp only [Function.comp_apply, Bool.not_eq_true']
            cases h : P (a, w) with
            | false => rfl
            | true => exact (ha ((hdec a w hw).1 h)).elim,
          fun hall ha =>
            let ⟨w, hw⟩ := hR.2 (f a)
            have h1 := (hdec a w hw).2 ha
            have h2 := hall w hw
            by simp [h1] at h2⟩
    simpa only [mem_coNP, compl_compl] using hco'
  exact ⟨hnp, hco⟩

/-- **If an `NP`-hard problem has a single-query polynomial-time reduction to a `TFNP` search
problem, then `NP = coNP`**. -/
theorem NP_eq_coNP_of_NPHard_total_search_decides {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {R : β → List Bool → Prop} (hHard : NPHard encA A) (hR : R ∈ TFNP encB)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {P : α × List Bool → Bool} (hP : ComputableInPolyTime P (encPair encA encBits) encBool)
    (hdec : ∀ a w, R (f a) w → (P (a, w) = true ↔ a ∈ A)) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  NP_eq_coNP_of_NPHard_mem_coNP hHard
    (mem_NP_inter_coNP_of_total_search_decides hR hf hP hdec).2

/-! ### Adaptive multi-query polynomial-time Turing reductions to `TFNP` -/

/-- The final state reached by replaying a sequence of oracle answers `ws` from an initial state
`init a` via transition `update`. -/
@[expose] def replayState (init : α → List Bool)
    (update : (α × List Bool) × List Bool → List Bool)
    (a : α) (ws : List (List Bool)) : List Bool :=
  ws.foldl (fun s w => update ((a, s), w)) (init a)

/-- Predicate stating that `ws` is a valid sequence of oracle answers to `R` along the replay
starting from `init a` with query map `query` and state transition `update`. -/
@[expose] def IsValidOracleTrace (R : β → List Bool → Prop) (init : α → List Bool)
    (query : α × List Bool → β) (update : (α × List Bool) × List Bool → List Bool)
    (a : α) (ws : List (List Bool)) : Prop :=
  ∀ (i : ℕ) (hi : i < ws.length),
    R (query (a, replayState init update a (ws.take i))) ws[i]

/-- A **polynomial-time adaptive Turing reduction** from a decision problem `A` to a search
relation `R` ([MegiddoPapadimitriou1991]): starting from `init a`, the reduction executes
`steps(|encA a|)` rounds, maintaining a bit-string state of length at most `stateBound(|encA a|)`.
In each round it computes a query `query (a, s)`, receives any valid solution `w` with
`R (query (a, s)) w`, updates `s ↦ update ((a, s), w)`, and after all rounds outputs
`finish (a, s)`, which correctly decides `a ∈ A` for every valid oracle answer sequence. -/
structure AdaptiveSearchReduction (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (R : β → List Bool → Prop) where
  /-- Number of adaptive oracle queries as a polynomial in `(encA a).length`. -/
  steps : Polynomial ℕ
  /-- Upper bound on the bit-length of the internal state as a polynomial in `(encA a).length`. -/
  stateBound : Polynomial ℕ
  /-- Initial state from the instance. -/
  init : α → List Bool
  /-- Query emitted from the instance and current state. -/
  query : α × List Bool → β
  /-- State transition given the instance, current state, and oracle answer. -/
  update : (α × List Bool) × List Bool → List Bool
  /-- Final decision bit extracted from the instance and final state. -/
  finish : α × List Bool → Bool
  /-- `init` is computable in polynomial time. -/
  init_polyTime : ComputableInPolyTime init encA encBits
  /-- `query` is computable in polynomial time. -/
  query_polyTime : ComputableInPolyTime query (encPair encA encBits) encB
  /-- `update` is computable in polynomial time. -/
  update_polyTime :
    ComputableInPolyTime update (encPair (encPair encA encBits) encBits) encBits
  /-- `finish` is computable in polynomial time. -/
  finish_polyTime : ComputableInPolyTime finish (encPair encA encBits) encBool
  /-- The initial state obeys `stateBound`. -/
  init_length_le : ∀ a, (init a).length ≤ stateBound.eval (encA a).length
  /-- Valid transitions preserve `stateBound`. -/
  update_length_le : ∀ a s w, s.length ≤ stateBound.eval (encA a).length →
    R (query (a, s)) w → (update ((a, s), w)).length ≤ stateBound.eval (encA a).length
  /-- Soundness: every valid trace of `steps(|encA a|)` oracle answers decides `a ∈ A`. -/
  correct : ∀ a ws, ws.length = steps.eval (encA a).length →
    IsValidOracleTrace R init query update a ws →
    (finish (a, replayState init update a ws) = true ↔ a ∈ A)

namespace AdaptiveSearchReduction

section TotalSearch

variable {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {R : β → List Bool → Prop}

/-- Inductive construction of a valid oracle trace of length `k` when `R` is total. -/
private theorem exists_valid_trace (red : AdaptiveSearchReduction encA encB A R)
    (hR : IsTotalSearch R) (a : α) :
    ∀ k : ℕ, ∃ ws : List (List Bool),
      ws.length = k ∧
      IsValidOracleTrace R red.init red.query red.update a ws ∧
      (replayState red.init red.update a ws).length ≤ red.stateBound.eval (encA a).length := by
  intro k
  induction k with
  | zero =>
    exact ⟨[], rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, red.init_length_le a⟩
  | succ k ih =>
    obtain ⟨ws, hlen, htr, hs⟩ := ih
    obtain ⟨w, hw⟩ := hR (red.query (a, replayState red.init red.update a ws))
    refine ⟨ws ++ [w], by simp [hlen], fun i hi => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < ws.length
      · have htake : (ws ++ [w]).take i = ws.take i := List.take_append_of_le_length hlt.le
        rw [htake, List.getElem_append_left hlt]
        exact htr i hlt
      · have hi_eq : i = ws.length := by omega
        subst hi_eq
        simp only [List.take_left', List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
        exact hw
    · simp only [replayState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact red.update_length_le a _ w hs hw

/-- Truncating replay step used by the polynomial-time trace checker: if `ok` is true, `V` accepts
the pair `(query (a, s), w)`, and the next state respects `stateBound`, advance the state; otherwise
reset the state to `[]` and set `ok := false`. -/
private def checkStep (encA : α ↪ List Bool) (stateBound : Polynomial ℕ)
    (query : α × List Bool → β) (update : (α × List Bool) × List Bool → List Bool)
    (V : β × List Bool → Bool) (a : α) (acc : List Bool × Bool) (w : List Bool) :
    List Bool × Bool :=
  if acc.2 && V (query (a, acc.1), w) then
    let s' := update ((a, acc.1), w)
    if decide (s'.length ≤ stateBound.eval (encA a).length) then (s', true) else ([], false)
  else ([], false)

private theorem foldl_checkStep_false (encA : α ↪ List Bool) (stateBound : Polynomial ℕ)
    (query : α × List Bool → β) (update : (α × List Bool) × List Bool → List Bool)
    (V : β × List Bool → Bool) (a : α) (l : List (List Bool)) :
    (l.foldl (checkStep encA stateBound query update V a) ([], false)).2 = false := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [checkStep, ih]

private theorem foldl_checkStep_eq_of_valid (red : AdaptiveSearchReduction encA encB A R)
    {V : β × List Bool → Bool} (hRV : ∀ b w, R b w ↔ V (b, w) = true) (a : α) :
    ∀ (ws : List (List Bool)) (s : List Bool),
      s.length ≤ red.stateBound.eval (encA a).length →
      (∀ (i : ℕ) (hi : i < ws.length),
        R (red.query (a, (ws.take i).foldl (fun st w => red.update ((a, st), w)) s)) ws[i]) →
      ws.foldl (checkStep encA red.stateBound red.query red.update V a) (s, true) =
          (ws.foldl (fun st w => red.update ((a, st), w)) s, true) ∧
        (ws.foldl (fun st w => red.update ((a, st), w)) s).length ≤
          red.stateBound.eval (encA a).length := by
  intro ws
  induction ws with
  | nil =>
    intro s hs _
    exact ⟨rfl, hs⟩
  | cons w tl ih =>
    intro s hs htr
    have hRw : R (red.query (a, s)) w := by
      have h0 := htr 0 (Nat.zero_lt_succ _)
      simpa using h0
    have hVw : V (red.query (a, s), w) = true := (hRV _ _).1 hRw
    have hs' : (red.update ((a, s), w)).length ≤ red.stateBound.eval (encA a).length :=
      red.update_length_le a s w hs hRw
    have hstep : checkStep encA red.stateBound red.query red.update V a (s, true) w =
        (red.update ((a, s), w), true) := by
      simp [checkStep, hVw, hs']
    rw [List.foldl_cons, hstep, List.foldl_cons]
    exact ih (red.update ((a, s), w)) hs' fun j hj => by
      have h1 := htr (j + 1) (Nat.succ_lt_succ hj)
      simpa using h1

private theorem valid_of_foldl_checkStep_snd (red : AdaptiveSearchReduction encA encB A R)
    {V : β × List Bool → Bool} (hRV : ∀ b w, R b w ↔ V (b, w) = true) (a : α) :
    ∀ (ws : List (List Bool)) (s : List Bool),
      s.length ≤ red.stateBound.eval (encA a).length →
      (ws.foldl (checkStep encA red.stateBound red.query red.update V a) (s, true)).2 = true →
      (∀ (i : ℕ) (hi : i < ws.length),
        R (red.query (a, (ws.take i).foldl (fun st w => red.update ((a, st), w)) s)) ws[i]) ∧
      (ws.foldl (checkStep encA red.stateBound red.query red.update V a) (s, true)).1 =
        ws.foldl (fun st w => red.update ((a, st), w)) s := by
  intro ws
  induction ws with
  | nil =>
    intro s _ _
    exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, rfl⟩
  | cons w tl ih =>
    intro s hs hok
    rw [List.foldl_cons] at hok ⊢
    by_cases hVw : V (red.query (a, s), w) = true
    · have hRw : R (red.query (a, s)) w := (hRV _ _).2 hVw
      have hs' : (red.update ((a, s), w)).length ≤ red.stateBound.eval (encA a).length :=
        red.update_length_le a s w hs hRw
      have hstep : checkStep encA red.stateBound red.query red.update V a (s, true) w =
          (red.update ((a, s), w), true) := by
        simp [checkStep, hVw, hs']
      rw [hstep] at hok ⊢
      obtain ⟨htr, hst⟩ := ih (red.update ((a, s), w)) hs' hok
      refine ⟨fun i hi => ?_, by simpa [List.foldl_cons] using hst⟩
      cases i with
      | zero => simpa using hRw
      | succ j =>
        have hj : j < tl.length := by simpa using hi
        simpa using htr j hj
    · have hstep : checkStep encA red.stateBound red.query red.update V a (s, true) w =
          ([], false) := by
        simp [checkStep, hVw]
      rw [hstep, foldl_checkStep_false] at hok
      simp at hok

/-- **Adaptive multi-query polynomial-time Turing reductions to `TFNP` place `A` in `NP ∩ coNP`**
([MegiddoPapadimitriou1991]). -/
theorem mem_NP_inter_coNP (red : AdaptiveSearchReduction encA encB A R) (hR : R ∈ TFNP encB) :
    A ∈ NP encA ∧ A ∈ coNP encA := by
  obtain ⟨⟨pR, hpR⟩, V, hV, hRV⟩ := mem_FNP.mp hR.1
  -- Proves `L ∈ NP encA` for both `target = true` (`L = A`) and `target = false` (`L = Aᶜ`).
  have hmem (target : Bool) :
      {a | (target = true ∧ a ∈ A) ∨ (target = false ∧ a ∉ A)} ∈ NP encA := by
    let check : α × List (List Bool) → Bool := fun x =>
      let res := x.2.foldl (checkStep encA red.stateBound red.query red.update V x.1)
        (red.init x.1, true)
      decide (x.2.length = red.steps.eval (encA x.1).length) &&
        res.2 && decide (red.finish (x.1, res.1) = target)
    -- Polynomial-time computability of `check` via bounded-growth foldl.
    have hcheck_pt : ComputableInPolyTime check (encPair encA (encList encBits)) encBool := by
      let encState : (List Bool × Bool) ↪ List Bool := encPair encBits encBool
      have hinit_pt : ComputableInPolyTime (fun x : α × List (List Bool) => (red.init x.1, true))
          (encPair encA (encList encBits)) encState :=
        (red.init_polyTime.comp (fst encA (encList encBits))).prod (const true)
      have hstep_pt : ComputableInPolyTime
          (fun p : ((α × List (List Bool)) × (List Bool × Bool)) × List Bool =>
            checkStep encA red.stateBound red.query red.update V p.1.1.1 p.1.2 p.2)
          (encPair (encPair (encPair encA (encList encBits)) encState) encBits) encState := by
        unfold checkStep
        let encP := encPair (encPair encA (encList encBits)) encState
        have hfstP := fst encP encBits
        have ha : ComputableInPolyTime
            (fun p : ((α × List (List Bool)) × (List Bool × Bool)) × List Bool => p.1.1.1)
            (encPair encP encBits) encA :=
          (fst encA (encList encBits)).comp
            ((fst (encPair encA (encList encBits)) encState).comp hfstP)
        have hs : ComputableInPolyTime
            (fun p : ((α × List (List Bool)) × (List Bool × Bool)) × List Bool => p.1.2.1)
            (encPair encP encBits) encBits :=
          (fst encBits encBool).comp ((snd (encPair encA (encList encBits)) encState).comp hfstP)
        have hok : ComputableInPolyTime
            (fun p : ((α × List (List Bool)) × (List Bool × Bool)) × List Bool => p.1.2.2)
            (encPair encP encBits) encBool :=
          (snd encBits encBool).comp ((snd (encPair encA (encList encBits)) encState).comp hfstP)
        have hw := snd encP encBits
        have hq := red.query_polyTime.comp (ha.prod hs)
        have hVw := hV.comp (hq.prod hw)
        have hs' := red.update_polyTime.comp ((ha.prod hs).prod hw)
        have hbound := (unary_eval red.stateBound).comp ((encoding_length encA).comp ha)
        have hlen := (length_bits.comp hs')
        exact (bool_and' hok hVw).ite
          ((unary_le' hlen hbound).ite
            (hs'.prod (const (encOut := encBool) true))
            (const (encOut := encState) ([], false)))
          (const (encOut := encState) ([], false))
      have hfold_pt : ComputableInPolyTime
          (fun x : α × List (List Bool) =>
            x.2.foldl (checkStep encA red.stateBound red.query red.update V x.1)
              (red.init x.1, true))
          (encPair encA (encList encBits)) encState := by
        refine foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
          hinit_pt ⟨snd encA (encList encBits), hstep_pt, inferInstance, inferInstance⟩
          (growth := fun x => 2 * red.stateBound.eval (encA x.1).length + 4) ⟨?_, ?_⟩
        · have h1 : PolyBounded
              (fun x : α × List (List Bool) => (encPair encA (encList encBits) x).length)
              (fun x => red.stateBound.eval (encA x.1).length) := by
            have hpb := ((unary_eval red.stateBound).comp ((encoding_length encA).comp
              (fst encA (encList encBits)))).polyBounded_length
            have hlen_u : ∀ n, (encUnary n).length = n := fun _ => List.length_replicate
            simpa only [Function.comp_apply, hlen_u] using hpb
          exact ((PolyBounded.const 2).mul h1).add (.const 4)
        · intro x state w _
          have hlen_b : ∀ b, (encBool b).length = 1 := fun _ => rfl
          dsimp only [encState, checkStep]
          split_ifs with h1 h2
          · simp only [length_encPair, encBits, Function.Embedding.refl_apply, hlen_b]
            have hle : (red.update ((x.1, state.1), w)).length ≤
                red.stateBound.eval (encA x.1).length := of_decide_eq_true h2
            omega
          · simp only [length_encPair, encBits, Function.Embedding.refl_apply, hlen_b,
              List.length_nil]
            omega
          · simp only [length_encPair, encBits, Function.Embedding.refl_apply, hlen_b,
              List.length_nil]
            omega
      have hlen_ws : ComputableInPolyTime
          (fun x : α × List (List Bool) => decide (x.2.length = red.steps.eval (encA x.1).length))
          (encPair encA (encList encBits)) encBool :=
        decide_eq' ((length_list encBits).comp (snd encA (encList encBits)))
          ((unary_eval red.steps).comp ((encoding_length encA).comp (fst encA (encList encBits))))
      have hfin : ComputableInPolyTime
          (fun x : α × List (List Bool) =>
            decide (red.finish (x.1, (x.2.foldl
              (checkStep encA red.stateBound red.query red.update V x.1)
              (red.init x.1, true)).1) = target))
          (encPair encA (encList encBits)) encBool :=
        decide_eq'
          (red.finish_polyTime.comp
            ((fst encA (encList encBits)).prod ((fst encBits encBool).comp hfold_pt)))
          (const target)
      exact bool_and' (bool_and' hlen_ws ((snd encBits encBool).comp hfold_pt)) hfin
    -- Polynomial upper bound on the encoded witness length `(encList encBits ws).length`.
    obtain ⟨Q, hQ⟩ := red.query_polyTime.exists_polynomial_eval_length_le pR
    have hq_bound : ∃ M : Polynomial ℕ, ∀ a (s : List Bool),
        s.length ≤ red.stateBound.eval (encA a).length →
        pR.eval (encB (red.query (a, s))).length ≤ M.eval (encA a).length := by
      let Ppair : Polynomial ℕ :=
        Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + red.stateBound
      refine ⟨Q.comp Ppair, fun a s hs => ?_⟩
      refine (hQ (a, s)).trans ?_
      rw [Polynomial.eval_comp]
      refine Polynomial.eval_mono Q ?_
      simp only [Ppair, length_encPair, encBits, Function.Embedding.refl_apply,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    obtain ⟨M, hM⟩ := hq_bound
    let Pwit : Polynomial ℕ := red.steps * (Polynomial.C 2 * M + Polynomial.C 1)
    refine mem_NP_of_check (D := Decoder.list Decoder.bits) (p := Pwit) hcheck_pt
      (fun a ws hchk => ?_) (fun a ha => ?_)
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlen, hok⟩, hfin⟩
      have hspec := valid_of_foldl_checkStep_snd red hRV a ws (red.init a)
        (red.init_length_le a) hok
      have hdec := red.correct a ws hlen hspec.1
      rw [replayState, ← hspec.2] at hdec
      cases target
      · exact .inr ⟨rfl, fun ha => by simp [hdec.2 ha] at hfin⟩
      · exact .inl ⟨rfl, hdec.1 hfin⟩
    · obtain ⟨ws, hlen, htr, _⟩ := exists_valid_trace red hR.2 a (red.steps.eval (encA a).length)
      refine ⟨ws, ?_, ?_⟩
      · have heq := (foldl_checkStep_eq_of_valid red hRV a ws (red.init a) (red.init_length_le a)
          htr).1
        simp only [check, heq, Bool.and_eq_true, decide_eq_true_eq, hlen, true_and]
        have hdec := red.correct a ws hlen htr
        rw [replayState] at hdec
        rcases ha with ⟨rfl, haA⟩ | ⟨rfl, haA⟩
        · exact hdec.2 haA
        · cases hf : red.finish (a, ws.foldl (fun st w => red.update ((a, st), w)) (red.init a))
          · rfl
          · exact (haA (hdec.1 hf)).elim
      · rw [length_encList]
        have hbound_elem : ∀ i (hi : i < ws.length),
            2 * ws[i].length + 1 ≤ 2 * M.eval (encA a).length + 1 := by
          intro i hi
          have hRi := htr i hi
          have htr_take : ∀ (j : ℕ) (hj : j < (ws.take i).length),
              R (red.query (a, ((ws.take i).take j).foldl (fun st w => red.update ((a, st), w))
                (red.init a))) (ws.take i)[j] := by
            intro j hj
            have hji : j < i := by
              rw [List.length_take] at hj; omega
            have hjws : j < ws.length := hji.trans hi
            have htake2 : (ws.take i).take j = ws.take j := by
              rw [List.take_take, Nat.min_eq_left hji.le]
            rw [htake2, List.getElem_take]
            exact htr j hjws
          have hsi : (replayState red.init red.update a (ws.take i)).length ≤
              red.stateBound.eval (encA a).length :=
            (foldl_checkStep_eq_of_valid red hRV a (ws.take i) (red.init a)
              (red.init_length_le a) htr_take).2
          have hwlen : ws[i].length ≤ M.eval (encA a).length :=
            (hpR _ _ hRi).trans (hM a _ hsi)
          omega
        have hsum_le : ∀ (l : List (List Bool)),
            (∀ i (hi : i < l.length), 2 * l[i].length + 1 ≤ 2 * M.eval (encA a).length + 1) →
            (l.map fun w => 2 * (encBits w).length + 1).sum ≤
              l.length * (2 * M.eval (encA a).length + 1) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons w tl ih =>
            intro hb
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h0 := hb 0 (Nat.zero_lt_succ _)
            have htl := ih fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)
            simp only [encBits, Function.Embedding.refl_apply, List.getElem_cons_zero] at h0 htl ⊢
            omega
        simpa only [Pwit, hlen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
          using hsum_le ws hbound_elem
  refine ⟨?_, ?_⟩
  · have htrue : {a | (true = true ∧ a ∈ A) ∨ (true = false ∧ a ∉ A)} = A := by ext a; simp
    rw [← htrue]
    exact hmem true
  · have hfalse : {a | (false = true ∧ a ∈ A) ∨ (false = false ∧ a ∉ A)} = Aᶜ := by ext a; simp
    rw [mem_coNP, ← hfalse]
    exact hmem false

end TotalSearch

end AdaptiveSearchReduction

/-- **Megiddo–Papadimitriou theorem** ([MegiddoPapadimitriou1991]): if an `NP`-hard decision
problem has a polynomial-time adaptive Turing reduction to a `TFNP` search problem, then
`NP = coNP` for every encoding. -/
theorem NP_eq_coNP_of_NPHard_adaptiveSearchReduction {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {R : β → List Bool → Prop} (hHard : NPHard encA A) (hR : R ∈ TFNP encB)
    (red : AdaptiveSearchReduction encA encB A R) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  NP_eq_coNP_of_NPHard_mem_coNP hHard (red.mem_NP_inter_coNP hR).2

end Cslib.Complexity
