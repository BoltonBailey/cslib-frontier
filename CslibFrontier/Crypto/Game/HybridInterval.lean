/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.HybridStep

/-!
# Hybrid hops at an index drawn by bounded rejection sampling

A reduction that guesses which of `L` adjacent hybrids to attack draws a uniform index below `L`.
A strict-PPT reduction draws it with `ProbComp.sampleUniformInterval L t`, which retries a
rejection sampler at most `t` times and fails with probability at most `2^-t`. When the reduction
outputs `false` on failure in both of its experiments, the endpoints are at most `L` times its
advantage apart, plus `2^-t`: given success, the index is uniform, and
`Game.advantage_hybrid_average` telescopes the hops.

## Main definitions

* `Cslib.Crypto.Game.zipTailHybrid`: adjacent-pair hybrid traversal applying `real` on a prefix
  and `ideal` on the remaining suffix.

## Main results

* `Cslib.Crypto.Game.advantage_hybrid_interval_le`: `adv(G 0, G L) ≤ L · adv + 2^-t`, where `adv`
  compares the experiments that run `G j` and `G (j + 1)` at the drawn index `j`.
* `Cslib.Crypto.Game.eval_bind_sampleUniformInterval_elim`: commutes an outer draw `p` with a
  `ProbComp.sampleUniformInterval d n` branch into the form expected by
  `advantage_hybrid_interval_le`.
* `Cslib.Crypto.Game.sum_succProbability_le_mul_sampleDyadicIndex`,
  `Cslib.Crypto.Game.succProbability_le_mul_sampleDyadicIndex`: dyadic-index sum and single-index
  success-probability bounds.
* `Cslib.Crypto.Game.mapM_const_eq_iid`: constant-distribution `List.mapM` as `PMF.iid`.
* `Cslib.Crypto.Game.eval_replicate_splice_pair`, `Cslib.Crypto.Game.eval_bind_splice_middle`:
  two-element `OracleComp.replicate` splicing and middle-slot challenge commutation.
* `Cslib.Crypto.Game.zip_tail_mapM_append_cons`, `Cslib.Crypto.Game.zipTailHybrid_zero`,
  `Cslib.Crypto.Game.zipTailHybrid_of_length_le_succ`,
  `Cslib.Crypto.Game.zipTailHybrid_append_cons_succ`,
  `Cslib.Crypto.Game.zipTailHybrid_append_cons`: adjacent-pair hybrid endpoint and step laws.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- **Averaging adjacent hybrids at a bounded-rejection index.** If a reduction draws its index `j`
by `ProbComp.sampleUniformInterval L t` and runs `G j` or `G (j + 1)`, with `false` when the
sampler fails, then the endpoints `G 0` and `G L` are at most `L` times the reduction's advantage
apart, plus the failure bound `2^-t`. -/
theorem advantage_hybrid_interval_le (L t : ℕ) (games : ℕ → Game) :
    advantage (games 0) (games L) ≤ (L : ℝ≥0) * advantage
      ((ProbComp.eval (ProbComp.sampleUniformInterval L t)).bind fun j? =>
        j?.elim (PMF.pure false) games)
      ((ProbComp.eval (ProbComp.sampleUniformInterval L t)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => games (j + 1)) + ((2 : ℝ≥0) ^ t)⁻¹ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have : NeZero L := ⟨hL.ne'⟩
  set μ := ProbComp.eval (ProbComp.sampleUniformInterval L t)
  set s := ProbComp.intervalSuccess L t
  set U := PMF.uniformOfFintype (Fin L)
  have hsplit (k : Option ℕ → Game) (b : Bool) :=
    Probability.PMF.bind_option_apply_of_some μ (U.map Fin.val) s
      (fun v => ProbComp.eval_sampleUniformInterval_some_eq L t v) k b
  have hmass : (μ none).toReal + s = 1 := by
    have h := hsplit (fun _ => PMF.pure true) true
    simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one] at h
    ennreal_to_real at h
    linarith
  have havg (H : ℕ → Game) :
      (succProbability (μ.bind fun j? => j?.elim (PMF.pure false) H) : ℝ) =
        s * succProbability (U.bind fun i => H i.val) := by
    simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal, hsplit, Option.elim_none,
      Option.elim_some, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
      ENNReal.toReal_mul, ENNReal.coe_toReal, PMF.bind_map, Function.comp_def]
  set a := (advantage (U.bind fun i => games i.val) (U.bind fun i => games (i.val + 1)) : ℝ)
  have hend : (advantage (games 0) (games L) : ℝ) = L * a := by
    dsimp only [a, U]
    hybrid_step
  have hred : (advantage (μ.bind fun j? => j?.elim (PMF.pure false) games)
      (μ.bind fun j? => j?.elim (PMF.pure false) fun j => games (j + 1)) : ℝ) = s * a := by
    rw [coe_advantage, havg, havg, ← mul_sub, abs_mul, abs_of_nonneg s.coe_nonneg, ← coe_advantage]
  have hfail : (μ none).toReal ≤ ((2 : ℝ) ^ t)⁻¹ := by
    have h := ProbComp.eval_sampleUniformInterval_none_le hL t
    ennreal_to_real at h
    simpa [inv_pow] using h
  have hle : (L : ℝ) * a ≤ 1 := hend ▸ (by exact_mod_cast advantage_le_one _ _)
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, hend, hred, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := μ none))]

/-- Commuting an outer PMF `p` with a `ProbComp.sampleUniformInterval d n` index draw into the
form expected by `Game.advantage_hybrid_interval_le`. -/
theorem eval_bind_sampleUniformInterval_elim {α : Type*} {d : ℕ} (n : ℕ)
    (p : PMF α) (k : Option ℕ → α → ProbComp Bool) (g : ℕ → Game)
    (hnone : ∀ a, ProbComp.eval (k none a) = PMF.pure false)
    (hsome : ∀ j : Fin d, p.bind (fun a => ProbComp.eval (k (some j.val) a)) = g j.val) :
    (p.bind (fun a => ProbComp.eval (ProbComp.sampleUniformInterval d n >>= fun j? => k j? a)) :
        Game) =
    (ProbComp.eval (ProbComp.sampleUniformInterval d n)).bind fun j? =>
      j?.elim (PMF.pure false) g := by
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp [hnone, PMF.bind_const]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simpa only [Option.elim_some] using hsome ⟨j, hj⟩

/-- Summing success probabilities of `g` over any subset `s ⊆ Finset.range (dyadicSize bound)` is
bounded by `dyadicSize bound` times the success probability at
`ProbComp.sampleDyadicIndex bound`. -/
theorem sum_succProbability_le_mul_sampleDyadicIndex (bound : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (dyadicSize bound)) (g : ℕ → Game) :
    ∑ j ∈ s, succProbability (g j) ≤
      (dyadicSize bound : ℝ≥0) *
        succProbability ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind g) := by
  have : NeZero (dyadicSize bound) := ⟨(dyadicSize_pos bound).ne'⟩
  simpa only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def] using
    sum_succProbability_le_mul_uniform s hs g

/-- The success probability of `g i` for `i ≤ bound` is bounded by `dyadicSize bound` times the
success probability at `ProbComp.sampleDyadicIndex bound`. -/
theorem succProbability_le_mul_sampleDyadicIndex (bound i : ℕ) (hi : i ≤ bound) (g : ℕ → Game) :
    succProbability (g i) ≤
      (dyadicSize bound : ℝ≥0) *
        succProbability ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind g) := by
  have : NeZero (dyadicSize bound) := ⟨(dyadicSize_pos bound).ne'⟩
  simpa only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def] using
    succProbability_le_mul_uniform (lt_of_le_of_lt hi (lt_dyadicSize bound)) g

/-- Traversing a list with a constant `PMF` distribution equals mapping `List.ofFn` over
`PMF.iid`. -/
theorem mapM_const_eq_iid {α β : Type} (xs : List α) (μ : PMF β) :
    xs.mapM (fun _ => μ) = (PMF.iid μ xs.length).map List.ofFn := by
  induction xs with
  | nil => simp [PMF.iid, Pure.pure]
  | cons _ xs ih =>
    simp only [List.mapM_cons, List.length_cons, PMF.iid, Bind.bind, Pure.pure, ih, PMF.map,
      Function.comp_apply, PMF.bind_bind, PMF.pure_bind, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]

/-- Draw two adjacent coordinates (with `next` drawn first) before independently drawing `before`
and `after` copies of `source`, then splice them back in order. -/
theorem eval_replicate_splice_pair {α : Type} (source : ProbComp α) (before after : ℕ) :
    ProbComp.eval (do
      let next ← source
      let front ← OracleComp.replicate before source
      let pred ← source
      let back ← OracleComp.replicate after source
      pure (front ++ pred :: next :: back)) =
      ProbComp.eval (OracleComp.replicate (before + after + 2) source) := by
  rw [show before + after + 2 = before + 1 + (after + 1) by omega,
    ← ProbComp.eval_replicate_splice source (before + 1) after]
  simp [OracleComp.replicate_snoc, bind_assoc, List.append_assoc]

/-- Commuting a challenge draw past an independent `front` sampler into a spliced middle
computation preserves the joint `ProbComp.eval` distribution. -/
theorem eval_bind_splice_middle {α β γ δ ε : Type}
    (challenge : ProbComp α) (front : ProbComp β)
    (middle : α → ProbComp γ) (middle' : ProbComp γ) (back : ProbComp δ)
    (combine : β → γ → δ → ε)
    (hmid : ProbComp.eval (challenge >>= middle) = ProbComp.eval middle') :
    ProbComp.eval (do
      let c ← challenge
      let f ← front
      let m ← middle c
      let b ← back
      pure (combine f m b)) =
    ProbComp.eval (do
      let f ← front
      let m ← middle'
      let b ← back
      pure (combine f m b)) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => by rw [← PMF.bind_bind, ← ProbComp.eval_bind, hmid])

/-- Splitting an adjacent-pair monadic traversal at a middle element keeps the shared boundary
element in both segments. -/
theorem zip_tail_mapM_append_cons {m : Type → Type*} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α × α → m β) (before : List α) (middle : α) (after : List α) :
    ((before ++ middle :: after).zip (before ++ middle :: after).tail).mapM f = (do
      let front ← ((before ++ [middle]).zip (before ++ [middle]).tail).mapM f
      let back ← ((middle :: after).zip (middle :: after).tail).mapM f
      pure (front ++ back)) := by
  rw [List.zip_tail_append_cons, List.mapM_append, List.tail_cons]

/-- Adjacent-pair hybrid traversal: applies `real` to the first `cut` adjacent pairs of `xs` and
`ideal` to the remaining adjacent pairs. -/
@[expose] def zipTailHybrid {m : Type → Type*} [Monad m] {α β : Type}
    (real ideal : α × α → m β) (cut : ℕ) (xs : List α) : m (List β) := do
  let front ← ((xs.take (cut + 1)).zip (xs.take (cut + 1)).tail).mapM real
  let back ← ((xs.drop cut).zip (xs.drop cut).tail).mapM ideal
  pure (front ++ back)

/-- At cut `0`, `zipTailHybrid` applies `ideal` to every adjacent pair. -/
@[simp] theorem zipTailHybrid_zero {m : Type → Type*} [Monad m] [LawfulMonad m]
    {α β : Type} (real ideal : α × α → m β) (xs : List α) :
    zipTailHybrid real ideal 0 xs = (xs.zip xs.tail).mapM ideal := by
  cases xs <;> simp [zipTailHybrid]

/-- At any cut `cut` with `xs.length ≤ cut + 1`, `zipTailHybrid` applies `real` to every adjacent
pair. -/
theorem zipTailHybrid_of_length_le_succ {m : Type → Type*} [Monad m] [LawfulMonad m]
    {α β : Type} (real ideal : α × α → m β) {cut : ℕ} {xs : List α}
    (hcut : xs.length ≤ cut + 1) :
    zipTailHybrid real ideal cut xs = (xs.zip xs.tail).mapM real := by
  have hback : ((xs.drop cut).zip (xs.drop cut).tail).mapM ideal = pure [] := by
    have htail : (xs.drop cut).length ≤ 1 := by rw [List.length_drop]; omega
    match h : xs.drop cut with
    | [] | [_] => rfl
    | _ :: _ :: _ => simp only [h, List.length_cons] at htail; omega
  simp only [zipTailHybrid, List.take_of_length_le hcut, hback, pure_bind, List.append_nil,
    bind_pure]

/-- Splicing a `real` transition for `(pred, next)` between a `real` prefix and an `ideal` suffix
recovers `zipTailHybrid` at `before.length + 1`. -/
theorem zipTailHybrid_append_cons_succ {m : Type → Type*} [Monad m] [LawfulMonad m]
    {α β : Type} (real ideal : α × α → m β) (before : List α) (pred next : α) (after : List α) :
    (do
      let front ← ((before ++ [pred]).zip (before ++ [pred]).tail).mapM real
      let middle ← real (pred, next)
      let back ← ((next :: after).zip (next :: after).tail).mapM ideal
      pure (front ++ middle :: back)) =
      zipTailHybrid real ideal (before.length + 1) (before ++ pred :: next :: after) := by
  simp only [zipTailHybrid, Nat.add_assoc, List.take_length_add_append, List.take_succ_cons,
    List.take_zero, List.drop_length_add_append, List.drop_succ_cons, List.drop_zero]
  rw [zip_tail_mapM_append_cons real before pred [next]]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.tail_cons, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]

/-- Splicing an `ideal` transition for `(pred, next)` between a `real` prefix and an `ideal` suffix
recovers `zipTailHybrid` at `before.length`. -/
theorem zipTailHybrid_append_cons {m : Type → Type*} [Monad m] [LawfulMonad m]
    {α β : Type} (real ideal : α × α → m β) (before : List α) (pred next : α) (after : List α) :
    (do
      let front ← ((before ++ [pred]).zip (before ++ [pred]).tail).mapM real
      let middle ← ideal (pred, next)
      let back ← ((next :: after).zip (next :: after).tail).mapM ideal
      pure (front ++ middle :: back)) =
      zipTailHybrid real ideal before.length (before ++ pred :: next :: after) := by
  simp [zipTailHybrid, List.take_length_add_append, List.take_succ_cons, List.take_zero,
    List.mapM_cons]

end Cslib.Crypto.Game
