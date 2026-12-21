/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Weighted pseudorandom generators and ROBP interval transition matrices

A *weighted pseudorandom generator* (WPRG, or pseudorandom pseudodistribution) `WeightedPRG Ω X L`
assigns each seed `z : Ω` a string `gen z : Fin L → X` and a signed real weight `weight z : ℝ`.
Its expectation on a test function `f` is `𝔼 z : Ω, weight z * f (gen z)` (`WeightedPRG.expect`),
and its `L₁` weight norm is `𝔼 z : Ω, |weight z|` (`WeightedPRG.l1Weight`). Ordinary generators
embed with constant weight `1` (`WeightedPRG.ofGenerator`), and seed spaces reindex cleanly along
equivalences (`WeightedPRG.reindex`).

For a read-once branching program `P : ReadOnceProgram L S X`, `runInterval P a b s x` executes `P`
on the half-open time slice `[a, b)` starting from state `s`, and `stepMatrix P i` is the uniform
one-step transition matrix at layer `i`. Under a uniform input `x : Fin L → X`, the transition
probability on `[a, b)` equals `Matrix.intervalProd (stepMatrix P) a b`
(`expect_runInterval_eq_intervalProd`). Any `W : WeightedPRG Ω X L` that `δ`-fools all
`ReadOnceProgram L S X` automatically fools every subinterval transition matrix `[a, b)` in
row-`ℓ₁` (`∞`-operator) norm within `2 * δ`, with no width factor `|S|`
(`WeightedPRG.sum_abs_intervalMatrix_sub_le`), and conversely `[0, L)` row-`ℓ₁` fooling implies
acceptance-probability fooling (`WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le`).

## Main definitions

* `Cslib.Crypto.PRG.WeightedPRG`: a weighted pseudorandom generator `(gen, weight)`.
* `Cslib.Crypto.PRG.WeightedPRG.ofGenerator`, `Cslib.Crypto.PRG.WeightedPRG.reindex`: embedding
  ordinary generators and reindexing seed spaces.
* `Cslib.Crypto.PRG.WeightedPRG.expect`, `Cslib.Crypto.PRG.WeightedPRG.l1Weight`,
  `Cslib.Crypto.PRG.WeightedPRG.evalExpect`, `Cslib.Crypto.PRG.WeightedPRG.FoolsProgram`,
  `Cslib.Crypto.PRG.WeightedPRG.FoolsWidth`: expectations, `L₁` norm, and ROBP fooling predicates.
* `Cslib.Crypto.PRG.runInterval`, `Cslib.Crypto.PRG.subProgram`, `Cslib.Crypto.PRG.padProgram`,
  `Cslib.Crypto.PRG.stepMatrix`, `Cslib.Crypto.PRG.WeightedPRG.intervalMatrix`: ROBP interval
  execution, subprograms, padding, and transition matrices.

## Main results

* `Cslib.Crypto.PRG.expect_runInterval_eq_intervalProd`: uniform interval transition probabilities
  equal `Matrix.intervalProd (stepMatrix P) a b`.
* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_sub_le`: sharp `2 * δ` row-`ℓ₁` fooling of
  all subinterval transition matrices without a width factor.
* `Cslib.Crypto.PRG.WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le`: acceptance fooling from
  `[0, L)` row-`ℓ₁` transition-matrix fooling.
* `Cslib.Crypto.PRG.foolsProgram_truncate`: truncating a length-`L'` generator to `L ≤ L'`
  preserves ROBP fooling error via `padProgram`.

## Implementation notes

`runInterval` recurses on the right endpoint `b` to match `Matrix.intervalProd` directly, keeping
`expect_runInterval_eq_intervalProd` a single right-endpoint induction. Core `WeightedPRG`
accessors (`ofGenerator`, `expect`, `l1Weight`, `evalExpect`, `FoolsProgram`, `FoolsWidth`,
`reindex`, `intervalMatrix`) and ROBP helpers (`runInterval`, `subProgram`, `padProgram`,
`stepMatrix`) are marked `@[expose]` so concrete witnesses and downstream Richardson–INW modules
can unfold them directly.

## References

* [M. Braverman, G. Cohen, S. Garg, *Pseudorandom Pseudo-Distributions with Near-Optimal Error
  for Read-Once Branching Programs*][BravermanCohenGarg2020]
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BranchingPrograms Finset Matrix
open scoped BigOperators

/-! ### Core `WeightedPRG` definitions -/

/-- A *weighted pseudorandom generator* (pseudodistribution) on seed space `Ω` producing length-`L`
strings over alphabet `X`, with signed real weight `weight z` on each seed `z : Ω`. -/
structure WeightedPRG (Ω X : Type*) (L : ℕ) where
  /-- Generated output string on seed `z`. -/
  gen : Ω → (Fin L → X)
  /-- Signed real weight on seed `z`. -/
  weight : Ω → ℝ

namespace WeightedPRG

variable {Ω Ω' S X : Type*} {L : ℕ}

/-- Embed an ordinary generator `G : Ω → (Fin L → X)` as a `WeightedPRG` with unit weights. -/
@[expose] def ofGenerator (G : Ω → (Fin L → X)) : WeightedPRG Ω X L where
  gen := G
  weight := fun _ => 1

/-- Weighted expectation of a real-valued test `f` under `W`:
`𝔼 z : Ω, W.weight z * f (W.gen z)`. -/
@[expose] noncomputable def expect [Fintype Ω] (W : WeightedPRG Ω X L)
    (f : (Fin L → X) → ℝ) : ℝ :=
  𝔼 z : Ω, W.weight z * f (W.gen z)

/-- The `L₁` weight norm `𝔼 z : Ω, |W.weight z|` of a weighted PRG. -/
@[expose] noncomputable def l1Weight [Fintype Ω] (W : WeightedPRG Ω X L) : ℝ :=
  𝔼 z : Ω, |W.weight z|

/-- Acceptance expectation of a read-once branching program `P` under `W`. -/
@[expose] noncomputable def evalExpect [Fintype Ω] (W : WeightedPRG Ω X L)
    (P : ReadOnceProgram L S X) : ℝ :=
  W.expect fun x => if P.eval x = true then 1 else 0

/-- `W` `ε`-fools a read-once branching program `P` when `W.evalExpect P` lies within `ε` of the
uniform acceptance probability of `P`. -/
@[expose] def FoolsProgram [Fintype Ω] [Fintype X] (W : WeightedPRG Ω X L)
    (P : ReadOnceProgram L S X) (ε : ℝ) : Prop :=
  |W.evalExpect P - 𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)| ≤ ε

/-- `W` `ε`-fools all width-`w` length-`L` read-once branching programs over `X`. -/
@[expose] def FoolsWidth [Fintype Ω] [Fintype X] (W : WeightedPRG Ω X L) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S], Fintype.card S ≤ w → ∀ P : ReadOnceProgram L S X, W.FoolsProgram P ε

theorem l1Weight_ofGenerator [Fintype Ω] [Nonempty Ω] (G : Ω → (Fin L → X)) :
    (ofGenerator G).l1Weight = 1 := by
  simp only [l1Weight, ofGenerator, abs_one, Fintype.expect_const]

theorem evalExpect_ofGenerator [Fintype Ω] (G : Ω → (Fin L → X)) (P : ReadOnceProgram L S X) :
    (ofGenerator G).evalExpect P = (Finset.dens {z : Ω | P.eval (G z) = true} : ℝ) := by
  classical
  simp only [evalExpect, expect, ofGenerator, one_mul]
  exact Fintype.expect_boole _

/-- Reindex the seed space of a `WeightedPRG` along an equivalence `e : Ω' ≃ Ω`. -/
@[expose] def reindex (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) : WeightedPRG Ω' X L where
  gen z := W.gen (e z)
  weight z := W.weight (e z)

theorem foolsProgram_reindex [Fintype Ω] [Fintype Ω'] [Fintype X] (W : WeightedPRG Ω X L)
    (e : Ω' ≃ Ω) (P : ReadOnceProgram L S X) (ε : ℝ) :
    (W.reindex e).FoolsProgram P ε ↔ W.FoolsProgram P ε := by
  rw [FoolsProgram, FoolsProgram, evalExpect, evalExpect,
    show (W.reindex e).expect (fun x => if P.eval x = true then 1 else 0) =
      W.expect (fun x => if P.eval x = true then 1 else 0) from
      Fintype.expect_equiv e _ _ fun _ => rfl]

end WeightedPRG

/-! ### ROBP interval execution, subprograms, and padding -/

section ROBPIntervals

variable {S X : Type*} {L : ℕ}

/-- Run a read-once branching program `P` on the half-open time interval `[a, b)` starting from
state `s`, reading `x i` at step `i`. Defined by recursion on `b`, mirroring
`Matrix.intervalProd`. -/
@[expose] def runInterval (P : ReadOnceProgram L S X) (a : ℕ) : ℕ → S → (Fin L → X) → S
  | 0, s, _ => s
  | b + 1, s, x =>
    if h : a ≤ b ∧ b < L then
      P.step ⟨b, h.2⟩ (runInterval P a b s x) (x ⟨b, h.2⟩)
    else s

theorem runInterval_of_le (P : ReadOnceProgram L S X) {a b : ℕ} (h : b ≤ a) (s : S)
    (x : Fin L → X) : runInterval P a b s x = s := by
  cases b with
  | zero => rfl
  | succ b => exact dite_eq_right (by omega)

@[simp] theorem runInterval_self (P : ReadOnceProgram L S X) (a : ℕ) (s : S) (x : Fin L → X) :
    runInterval P a a s x = s :=
  runInterval_of_le P le_rfl s x

theorem runInterval_succ_right (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b < L)
    (s : S) (x : Fin L → X) :
    runInterval P a (b + 1) s x = P.step ⟨b, hb⟩ (runInterval P a b s x) (x ⟨b, hb⟩) :=
  dite_eq_left ⟨hab, hb⟩

/-- Composition of interval runs along `[a, b)` then `[b, c)`. -/
theorem runInterval_comp (P : ReadOnceProgram L S X) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) (s : S) (x : Fin L → X) :
    runInterval P b c (runInterval P a b s x) x = runInterval P a c s x := by
  induction hbc with
  | refl => exact runInterval_self ..
  | @step c hbc ih =>
    rw [runInterval_succ_right P hbc hc, runInterval_succ_right P (hab.trans hbc) hc,
      ih (Nat.le_of_succ_le hc)]

/-- `runInterval P a b s x` depends only on coordinates `i` with `a ≤ i.val < b`. -/
theorem runInterval_congr (P : ReadOnceProgram L S X) {a b : ℕ} (s : S) {x y : Fin L → X}
    (hxy : ∀ i : Fin L, a ≤ i.val → i.val < b → x i = y i) :
    runInterval P a b s x = runInterval P a b s y := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold runInterval
    split_ifs with h
    · rw [ih fun i ha hb => hxy i ha (Nat.lt_succ_of_lt hb),
        hxy ⟨b, h.2⟩ h.1 (Nat.lt_succ_self b)]
    · rfl

/-- Running from time `0` to time `L` starting at `P.start` equals `P.finalState`. -/
theorem runInterval_zero_length (P : ReadOnceProgram L S X) (x : Fin L → X) :
    runInterval P 0 L P.start x = P.finalState x := by
  suffices ∀ m (hm : m ≤ L), runInterval P 0 m P.start x =
      Fin.foldl m (fun s i => P.step (Fin.castLE hm i) s (x (Fin.castLE hm i))) P.start from
    this L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [runInterval_succ_right P (Nat.zero_le m) hm, Fin.foldl_succ_last, ih (Nat.le_of_succ_le hm)]
    rfl

private theorem runInterval_eq_self_of_step {Q : ReadOnceProgram L S X} {a b : ℕ}
    (hstep : ∀ i : Fin L, a ≤ i.val → i.val < b → ∀ u c, Q.step i u c = u)
    (s : S) (x : Fin L → X) : runInterval Q a b s x = s := by
  induction b with
  | zero => rfl
  | succ b ih =>
    by_cases h : a ≤ b ∧ b < L
    · rw [runInterval, dite_eq_left h, hstep ⟨b, h.2⟩ h.1 (Nat.lt_succ_self b),
        ih fun i ha hb => hstep i ha (by omega)]
    · rw [runInterval, dite_eq_right h]

private theorem runInterval_eq_of_step {L' : ℕ} {P : ReadOnceProgram L S X}
    {Q : ReadOnceProgram L' S X} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (hb' : b ≤ L')
    (s : S) (x : Fin L → X) (y : Fin L' → X)
    (hstep : ∀ i (hi : i < b), a ≤ i → ∀ u,
      Q.step ⟨i, hi.trans_le hb'⟩ u (y ⟨i, hi.trans_le hb'⟩) =
        P.step ⟨i, hi.trans_le hb⟩ u (x ⟨i, hi.trans_le hb⟩)) :
    runInterval Q a b s y = runInterval P a b s x := by
  induction hab with
  | refl => simp only [runInterval_self]
  | @step b hab ih =>
    rw [runInterval_succ_right Q hab hb', runInterval_succ_right P hab hb,
      ih (Nat.le_of_succ_le hb) (Nat.le_of_succ_le hb') fun i hi => hstep i (by omega),
      hstep b (Nat.lt_succ_self b) hab]

/-- The subprogram of `P` active only on `[a, b)`, starting at `s` and accepting `accept`. -/
@[expose] def subProgram (P : ReadOnceProgram L S X) (a b : ℕ) (s : S) (accept : S → Bool) :
    ReadOnceProgram L S X where
  start := s
  step i u c := if a ≤ i.val ∧ i.val < b then P.step i u c else u
  accept := accept

/-- The final state of `subProgram P a b s accept` is `runInterval P a b s x`. -/
theorem finalState_subProgram (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (s : S) (accept : S → Bool) (x : Fin L → X) :
    (subProgram P a b s accept).finalState x = runInterval P a b s x := by
  let Q := subProgram P a b s accept
  rw [← runInterval_zero_length]
  change runInterval Q 0 L s x = _
  rw [← runInterval_comp Q (Nat.zero_le b) hb le_rfl s x,
    ← runInterval_comp Q (Nat.zero_le a) hab hb s x,
    runInterval_eq_self_of_step (a := b) (b := L) (fun i hi _ _ _ => ite_eq_right (by omega)),
    runInterval_eq_self_of_step (a := 0) (b := a) (fun i _ hi _ _ => ite_eq_right (by omega))]
  exact runInterval_eq_of_step hab hb hb s x x fun i hi ha _ =>
    ite_eq_left (⟨ha, hi⟩ : a ≤ i ∧ i < b)

/-- Pad a length-`L` read-once branching program to length `L'` with identity transitions past
`L`. -/
@[expose] def padProgram (L' : ℕ) (P : ReadOnceProgram L S X) : ReadOnceProgram L' S X where
  start := P.start
  step i s c := if h : i.val < L then P.step ⟨i.val, h⟩ s c else s
  accept := P.accept

theorem eval_padProgram {L' : ℕ} (hLL' : L ≤ L') (P : ReadOnceProgram L S X) (x : Fin L' → X) :
    (padProgram L' P).eval x = P.eval (fun i => x (Fin.castLE hLL' i)) := by
  refine congrArg P.accept ?_
  rw [← runInterval_zero_length, ← runInterval_zero_length]
  change runInterval (padProgram L' P) 0 L' P.start x = _
  rw [← runInterval_comp (padProgram L' P) (Nat.zero_le L) hLL' le_rfl P.start x,
    runInterval_eq_self_of_step (fun i hi _ _ _ => dite_eq_right (by omega))]
  exact runInterval_eq_of_step (Nat.zero_le L) le_rfl hLL' P.start _ x fun _ hi _ _ =>
    dite_eq_left hi

/-- Truncating a generator of length `L' ≥ L` to its first `L` coordinates preserves ROBP fooling
error. -/
theorem foolsProgram_truncate {Ω : Type*} [Fintype Ω] [Fintype X] [Nonempty X] {L' : ℕ}
    (hLL' : L ≤ L') (G : Ω → (Fin L' → X)) (P : ReadOnceProgram L S X) {ε : ℝ}
    (hG : (WeightedPRG.ofGenerator G).FoolsProgram (padProgram L' P) ε) :
    (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).FoolsProgram P ε := by
  let e : {i : Fin L' // i.val < L} ≃ Fin L :=
    ⟨fun i => ⟨i.val.val, i.property⟩, fun i => ⟨Fin.castLE hLL' i, i.isLt⟩, fun _ => rfl,
      fun _ => rfl⟩
  have huni :
      (𝔼 x : Fin L' → X, if (padProgram L' P).eval x = true then (1 : ℝ) else 0) =
        𝔼 x : Fin L → X, if P.eval x = true then (1 : ℝ) else 0 := by
    simp_rw [eval_padProgram hLL']
    exact (Fintype.expect_restrict_coordinates (p := fun i : Fin L' => i.val < L)
      (fun y => if P.eval (fun j => y (e.symm j)) = true then (1 : ℝ) else 0)).trans
      (Fintype.expect_comp_arrowCongr e fun x => if P.eval x = true then (1 : ℝ) else 0)
  have hgen : (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).evalExpect P =
      (WeightedPRG.ofGenerator G).evalExpect (padProgram L' P) := by
    simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.ofGenerator,
      eval_padProgram hLL']
    rfl
  rw [WeightedPRG.FoolsProgram, hgen, ← huni]
  exact hG

/-! ### Transition matrices and sharp `2 * δ` subinterval fooling -/

/-- The uniform one-step transition matrix of `P` at layer `i : Fin L`. -/
@[expose] noncomputable def stepMatrix [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) : Matrix S S ℝ :=
  fun s t => 𝔼 c : X, if P.step i s c = t then (1 : ℝ) else 0

theorem stepMatrix_nonneg [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) (s t : S) : 0 ≤ stepMatrix P i s t :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem sum_stepMatrix_eq_one [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) (i : Fin L) (s : S) :
    ∑ t, stepMatrix P i s t = 1 := by
  simp only [stepMatrix]
  rw [← Finset.expect_sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.expect_const]

/-- Under uniform `x : Fin L → X`, the transition probability of `P` on `[a, b)` equals
`Matrix.intervalProd (stepMatrix P) a b`. -/
theorem expect_runInterval_eq_intervalProd [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s t : S) :
    𝔼 x : Fin L → X, (if runInterval P a b s x = t then (1 : ℝ) else 0) =
      intervalProd (stepMatrix P) a b s t := by
  induction hab generalizing t with
  | refl => simp only [runInterval_self, intervalProd_self, Matrix.one_apply, Fintype.expect_const]
  | @step b hab ih =>
    rw [intervalProd_succ_right (stepMatrix P) hab hb, Matrix.mul_apply,
      ← Fintype.expect_expect_update _ ⟨b, hb⟩]
    have hstep (x : Fin L → X) (c : X) :
        runInterval P a (b + 1) s (Function.update x ⟨b, hb⟩ c) =
          P.step ⟨b, hb⟩ (runInterval P a b s x) c := by
      rw [runInterval_succ_right P hab hb, Function.update_self,
        runInterval_congr (b := b) P s fun i _ hi =>
          Function.update_of_ne (fun h => Nat.ne_of_lt hi (congrArg Fin.val h)) c x]
    simp_rw [hstep]
    change 𝔼 x, stepMatrix P ⟨b, hb⟩ (runInterval P a b s x) t = _
    have hsum (x : Fin L → X) : stepMatrix P ⟨b, hb⟩ (runInterval P a b s x) t =
        ∑ u : S, (if runInterval P a b s x = u then 1 else 0) * stepMatrix P ⟨b, hb⟩ u t := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum, Finset.expect_sum_comm, ← Finset.expect_mul, ih (Nat.le_of_succ_le hb)]

/-- The `(a, b)` interval transition matrix induced by a weighted PRG `W` on `P`. -/
@[expose] noncomputable def WeightedPRG.intervalMatrix {Ω : Type*} [Fintype Ω] [DecidableEq S]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) (a b : ℕ) : Matrix S S ℝ :=
  fun s t => W.expect fun x => if runInterval P a b s x = t then 1 else 0

/-- Express the acceptance-probability discrepancy of `Q` as a filtered sum of transition-matrix
discrepancies on `[a, b)` whenever `Q.eval x = acc (runInterval P a b s x)`. -/
private theorem evalExpect_sub_expect_eq_sum_filter {Ω : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] [Fintype X] [Nonempty X] (W : WeightedPRG Ω X L)
    (P Q : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s : S)
    (acc : S → Bool) (hQ : ∀ x, Q.eval x = acc (runInterval P a b s x)) :
    W.evalExpect Q - (𝔼 x : Fin L → X, if Q.eval x = true then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true),
        (W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t) := by
  have hind (u : S) : (if acc u = true then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), if u = t then (1 : ℝ) else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Finset.sum_sub_distrib, WeightedPRG.evalExpect, WeightedPRG.expect,
    WeightedPRG.intervalMatrix, ← expect_runInterval_eq_intervalProd P hab hb,
    ← Finset.expect_sum_comm, ← Finset.mul_sum, hQ, hind]

/-- **Sharp `2 * δ` row-`ℓ₁` fooling of all subinterval transition matrices**: if `W` `δ`-fools
every `ReadOnceProgram L S X`, then for every `P : ReadOnceProgram L S X`, every `a ≤ b ≤ L`, and
every `s : S`, the row-`ℓ₁` error between `W.intervalMatrix P a b` and
`intervalProd (stepMatrix P) a b` is at most `2 * δ` (independent of `|S|`). -/
theorem WeightedPRG.sum_abs_intervalMatrix_sub_le {Ω : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] [Fintype X] [Nonempty X]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {δ : ℝ}
    (hW : ∀ Q : ReadOnceProgram L S X, W.FoolsProgram Q δ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s : S) :
    ∑ t, |W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t| ≤ 2 * δ := by
  classical
  let diff : S → ℝ := fun t => W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t
  have hacc (acc : S → Bool) : |∑ t ∈ Finset.univ.filter (fun t => acc t = true), diff t| ≤ δ := by
    rw [← evalExpect_sub_expect_eq_sum_filter W P (subProgram P a b s acc) hab hb s acc
      fun x => congrArg acc (finalState_subProgram P hab hb s acc x)]
    exact hW _
  have hsplit : ∑ t : S, |diff t| =
      (∑ t ∈ Finset.univ.filter (fun t => decide (0 ≤ diff t) = true), diff t) +
        -(∑ t ∈ Finset.univ.filter (fun t => decide (¬ 0 ≤ diff t) = true), diff t) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : 0 ≤ diff t
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  exact hsplit.trans_le <| (add_le_add
    ((le_abs_self _).trans (hacc fun t => decide (0 ≤ diff t)))
    ((neg_le_abs _).trans (hacc fun t => decide (¬ 0 ≤ diff t)))).trans_eq (two_mul δ).symm

/-- Acceptance-probability fooling follows from row-`ℓ₁` transition-matrix fooling on `[0, L)`. -/
theorem WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le {Ω : Type*} [Fintype Ω]
    [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {ε : ℝ}
    (h : ∑ t, |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| ≤ ε) :
    W.FoolsProgram P ε := by
  rw [WeightedPRG.FoolsProgram, evalExpect_sub_expect_eq_sum_filter W P P (Nat.zero_le L) le_rfl
    P.start P.accept fun x => congrArg P.accept (runInterval_zero_length P x).symm]
  exact (abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      abs_nonneg _).trans h

end ROBPIntervals

end Cslib.Crypto.PRG
