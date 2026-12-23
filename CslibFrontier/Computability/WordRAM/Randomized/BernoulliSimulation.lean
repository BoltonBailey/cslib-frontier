/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Bernoulli
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Simulating a law by a segment of the indexed Bernoulli word RAM

The postcondition relates an abstract result, the next machine state and the exact
number of instructions executed. At every nonterminal node the one-step law must be
the actual flat machine transition. A deterministic block can therefore be reused
from a structured execution proof, and a random step can be coupled to its abstract
draw even when the two use different representations.

## Main definitions

* `expectedTime` sums the probability of not having halted, including faulted runs.
* `Simulates` couples a program segment with a distribution and a timed postcondition.

## Main results

* `Simulates.bind` composes successive segments and adds their instruction counts.
* `Simulates.running` and `Simulates.output` transfer the time bounds to clocked execution.
* `Simulates.event_le` and `Simulates.event_eq` transfer event probabilities to clocked runs.
* `Simulates.expectedTime_le` averages a pathwise clock bound over the simulated law.
-/

public section

namespace Cslib.WordRAM.Bernoulli

open scoped unitInterval

variable {B : Basis} {r : ℕ} {α β : Type}

/-- A pathwise simulation from an initial state to a continuation point.
The program counter is part of the final state. The count excludes any instruction
at that continuation point, in particular a final halt. -/
inductive Simulates (bias : ℕ → I) (w : ℕ) (p : Code B r) :
    State r → PMF α → (α → State r → ℕ → Prop) → Prop where
  /-- Stop at the current state. -/
  | done {s : State r} {a : α} {P : α → State r → ℕ → Prop} (h : P a s 0) :
      Simulates bias w p s (PMF.pure a) P
  /-- Match a single instruction and continue for every answer. -/
  | instr {s : State r} {γ : Type} {d : PMF γ} {next : γ → State r}
      {cont : γ → PMF α} {P : α → State r → ℕ → Prop}
      (law : eval bias w p 1 s = d.map (fun b => .running (next b)))
      (rest : ∀ b, Simulates bias w p (next b) (cont b) (fun a t n => P a t (n + 1))) :
      Simulates bias w p s (d.bind cont) P

variable {bias : ℕ → I} {w : ℕ} {p : Code B r} {s t : State r}

private theorem eval_after {γ : Type} {d : PMF γ} {next : γ → State r}
    (law : eval bias w p 1 s = d.map (fun b => .running (next b))) (T : ℕ) :
    eval bias w p (T + 1) s = d.bind fun b => eval bias w p T (next b) := by
  unfold eval at law ⊢
  rw [Nat.add_comm, OracleComp.iterate_add, OracleComp.evalWith_bind, law, PMF.bind_map]
  rfl

private theorem step_deterministic {o : Outcome r} (h : WordRAM.step w p.program s = o)
    (hok : o ≠ .fault) :
    step w p (.running s) = pure (RandCfg.ofOutcome s.data o) := by
  have hr := stepRand_eq_ofOutcome_of_ne_rand (w := w) (p := p.program) (s := s)
    (fun _ _ hpc => hok (h.symm.trans (step_rand hpc)))
  rw [h] at hr
  dsimp only [step]
  split
  · rename_i hpc
    exact False.elim (hok (h.symm.trans (step_rand hpc)))
  · rw [hr, ProbOracleComp.sample_pure]

/-- Expected instructions through the halt, as a sum of tail probabilities.
A fault or a nonterminating path counts as infinite time. -/
@[expose] noncomputable def expectedTime (bias : ℕ → I) (w : ℕ) (p : Code B r) (s : State r) :=
  ∑' T : ℕ, (eval bias w p T s).toOuterMeasure (RandCfg.haltedSet r)ᶜ

namespace Simulates

variable {d : PMF α} {P : α → State r → ℕ → Prop}

/-- Compose two simulations, retaining the exact sum of their instruction counts. -/
theorem bind {f : α → PMF β} {Q : β → State r → ℕ → Prop}
    (h : Simulates bias w p s d P)
    (k : ∀ a t n, P a t n → Simulates bias w p t (f a) (fun b u m => Q b u (n + m))) :
    Simulates bias w p s (d.bind f) Q := by
  induction h generalizing Q with
  | done hd =>
    rw [PMF.pure_bind]
    simpa using k _ _ _ hd
  | instr law _ ih =>
    rw [PMF.bind_bind]
    refine instr law fun b => ih b ?_
    intro a t n ha
    simpa only [Nat.succ_add] using k a t (n + 1) ha

/-- Weaken a verified postcondition. -/
theorem mono {Q : α → State r → ℕ → Prop} (h : Simulates bias w p s d P)
    (hQ : ∀ a t n, P a t n → Q a t n) :
    Simulates bias w p s d Q := by
  rw [← PMF.bind_pure d]
  exact h.bind fun a t n ha => .done (hQ a t n ha)

/-- Prepend a deterministic run, even in a program that uses tagged trials elsewhere. -/
theorem prepend {n : ℕ} (run : Runs w p.program s t n)
    (h : Simulates bias w p t d (fun a u m => P a u (n + m))) :
    Simulates bias w p s d P := by
  induction run using Relation.RelatesInSteps.head_induction_on generalizing P with
  | hrefl => simpa using h
  | @hhead s t n hst _ ih =>
    have law : eval bias w p 1 s = PMF.pure (.running t) := by
      simp only [eval, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
        step_deterministic hst (by simp), OracleComp.evalWith_pure, RandCfg.ofOutcome]
    have hd := instr (P := P) (d := PMF.pure ()) (next := fun _ => t)
      (cont := fun _ => d) (s := s) (p := p) (w := w) (bias := bias)
      (by rw [PMF.pure_map]; exact law) (fun _ => ih (by simpa only [Nat.succ_add] using h))
    rwa [PMF.pure_bind] at hd

/-- Resolve a conditional branch by computation of its test in the current state. -/
theorem branch {pc dst : ℕ} {x : Data r} {c : Cond r}
    (hp : p.program[pc]? = some (.branch c dst))
    (h : Simulates bias w p ⟨if c.Holds x then dst else pc + 1, x⟩ d
      (fun a t n => P a t (1 + n))) :
    Simulates bias w p ⟨pc, x⟩ d P :=
  prepend (.single (step_branch (s := ⟨pc, x⟩) hp)) h

/-- Follow an unconditional jump. -/
theorem jump {pc dst : ℕ} {x : Data r} (hp : p.program[pc]? = some (.jump dst))
    (h : Simulates bias w p ⟨dst, x⟩ d (fun a t n => P a t (1 + n))) :
    Simulates bias w p ⟨pc, x⟩ d P :=
  prepend (.single (step_jump (s := ⟨pc, x⟩) hp)) h

/-- Reuse a proved structured segment in a flat program containing its assembly. -/
theorem block {c : WordRAM.Code B r} {pc T : ℕ} {x y : Data r}
    (hp : p.program.Contains pc (c.assemble pc)) (hc : ExecWithin w c x y T)
    (h : ∀ n ≤ T, Simulates bias w p ⟨pc + c.size, y⟩ d (fun a u m => P a u (n + m))) :
    Simulates bias w p ⟨pc, x⟩ d P := by
  obtain ⟨n, hn, he⟩ := hc
  exact prepend (he.runs hp) (h n hn)

/-- A prefix with no completed path shorter than L is still running at clock L.
In particular, if the next instruction is a halt then it has not yet executed. -/
theorem running {L : ℕ} (h : Simulates bias w p s d P)
    (hl : ∀ a t n, P a t n → L ≤ n) :
    ∀ cfg ∈ (eval bias w p L s).support, ∃ u, cfg = .running u := by
  induction h generalizing L with
  | done hp =>
    have h0 := Nat.eq_zero_of_le_zero (hl _ _ _ hp)
    simp [h0, eval]
  | instr law _ ih =>
    cases L with
    | zero => simp [eval]
    | succ L =>
      rw [eval_after law]
      intro cfg hc
      obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc
      exact ih b (fun a t n ha => Nat.le_of_succ_le_succ (hl a t (n + 1) ha)) cfg hb

private theorem exists_end (h : Simulates bias w p s d P) : ∃ a t n, P a t n := by
  induction h with
  | done hd => exact ⟨_, _, 0, hd⟩
  | @instr _ _ d _ _ _ _ _ ih =>
    obtain ⟨b, -⟩ := d.support_nonempty
    obtain ⟨a, t, n, ha⟩ := ih b
    exact ⟨a, t, n + 1, ha⟩

private theorem eval_of_halt {v T : ℕ} (halt : WordRAM.step w p.program s = .halt v)
    (positive : 0 < T) : eval bias w p T s = PMF.pure (.halted v s.data) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have hfix : step w p (.halted v s.data) = pure (.halted v s.data) := rfl
  rw [eval, OracleComp.iterate_succ_bind, step_deterministic halt (by simp),
    RandCfg.ofOutcome, pure_bind, OracleComp.iterate_eq_pure _ _ _ hfix, OracleComp.evalWith_pure]

/-- Read an answer from the halted scalar and memory. A running or faulted
configuration has no decoded answer. -/
@[expose] def readOutput (decode : ℕ → Data r → α) : RandCfg r → Option α
  | .halted v x => some (decode v x)
  | _ => none

/-- With one final instruction available for the halt on every path, clocked execution
returns the prescribed distribution, with no mass on faults or unfinished runs. -/
theorem output {T : ℕ} (h : Simulates bias w p s d P) (decode : ℕ → Data r → α)
    (hend : ∀ a t n, P a t n → n < T ∧
      ∃ v, WordRAM.step w p.program t = .halt v ∧ decode v t.data = a) :
    (eval bias w p T s).map (readOutput decode) = d.map some := by
  induction h generalizing T with
  | @done s a P hp =>
    obtain ⟨hn, v, hv, rfl⟩ := hend a s 0 hp
    rw [eval_of_halt hv hn, PMF.pure_map, PMF.pure_map]
    rfl
  | @instr _ _ d _ _ _ law rest ih =>
    obtain ⟨b, -⟩ := d.support_nonempty
    obtain ⟨a, t, n, ha⟩ := (rest b).exists_end
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.zero_lt_of_lt (hend a t _ ha).1))
    rw [eval_after law, PMF.map_bind, PMF.map_bind]
    congr 1
    funext b
    exact ih b fun a t n ha => ⟨Nat.lt_of_succ_lt_succ (hend a t _ ha).1, (hend a t _ ha).2⟩

/-- Every simulated event whose paths halt within the clock contributes its full
probability to the corresponding machine event. Other paths may still be running. -/
theorem event_le (h : Simulates bias w p s d P) (T : ℕ) (A : Set α) (E : Set (RandCfg r))
    (hend : ∀ a t n, P a t n → a ∈ A → n < T ∧
      ∃ v, WordRAM.step w p.program t = .halt v ∧ RandCfg.halted v t.data ∈ E) :
    d.toOuterMeasure A ≤ (eval bias w p T s).toOuterMeasure E := by
  classical
  induction h generalizing T E with
  | @done s a P hp =>
    rw [PMF.toOuterMeasure_pure_apply]
    split
    · rename_i ha
      obtain ⟨hn, v, hv, he⟩ := hend a s 0 hp ha
      rw [eval_of_halt hv hn, PMF.toOuterMeasure_pure_apply, ite_eq_left he]
    · exact bot_le
  | @instr _ _ q _ f _ law _ ih =>
    cases T with
    | zero =>
      rw [PMF.toOuterMeasure_bind_apply]
      apply le_trans (b := 0) _ (bot_le)
      refine le_of_eq (tsum_eq_zero_iff.mpr fun b => ?_)
      have hz : (f b).toOuterMeasure A = 0 := by
        simpa using ih b 0 ∅ fun a t n ha hA => (Nat.not_lt_zero _ (hend a t _ ha hA).1).elim
      rw [hz, mul_zero]
    | succ T =>
      rw [eval_after law, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      exact tsum_le_tsum fun b => mul_le_mul_right
        (ih b T E fun a t n ha hA =>
          ⟨Nat.lt_of_succ_lt_succ (hend a t _ ha hA).1, (hend a t _ ha hA).2⟩) _

/-- A clock covering all supported answers gives exact event probabilities, even
when the machine only reports a projection of the simulated output. -/
theorem event_eq (h : Simulates bias w p s d P) (T : ℕ) (A : Set α) (E : Set (RandCfg r))
    (hend : ∀ a t n, P a t n → a ∈ d.support → n < T ∧
      ∃ v, WordRAM.step w p.program t = .halt v ∧ (a ∈ A ↔ RandCfg.halted v t.data ∈ E)) :
    d.toOuterMeasure A = (eval bias w p T s).toOuterMeasure E := by
  apply le_antisymm
  · refine (d.toOuterMeasure_mono (Set.Subset.refl (A ∩ d.support))).trans
      (h.event_le T _ _ ?_)
    rintro a t n hp ⟨ha, hs⟩
    obtain ⟨hn, v, hv, he⟩ := hend a t n hp hs
    exact ⟨hn, v, hv, he.mp ha⟩
  · have hc : d.toOuterMeasure Aᶜ ≤ (eval bias w p T s).toOuterMeasure Eᶜ := by
      refine (d.toOuterMeasure_mono (Set.Subset.refl (Aᶜ ∩ d.support))).trans
        (h.event_le T _ _ ?_)
      rintro a t n hp ⟨ha, hs⟩
      obtain ⟨hn, v, hv, he⟩ := hend a t n hp hs
      exact ⟨hn, v, hv, mt he.mpr ha⟩
    rw [← compl_compl E, ← compl_compl A, Probability.PMF.toOuterMeasure_compl _ Eᶜ,
      Probability.PMF.toOuterMeasure_compl d Aᶜ]
    exact tsub_le_tsub_left hc _

/-- Average a bound on the number of instructions, including the last halt.
The clock may depend on the abstract output, including any ghost counters. -/
theorem expectedTime_le (h : Simulates bias w p s d P) (clock : α → ℕ)
    (hend : ∀ a t n, P a t n → n < clock a ∧ ∃ v, WordRAM.step w p.program t = .halt v) :
    expectedTime bias w p s ≤ ∑' a, d a * clock a := by
  classical
  have tail (T : ℕ) :
      (eval bias w p T s).toOuterMeasure (RandCfg.haltedSet r)ᶜ ≤
        d.toOuterMeasure {a | clock a ≤ T}ᶜ := by
    rw [Probability.PMF.toOuterMeasure_compl, Probability.PMF.toOuterMeasure_compl]
    apply tsub_le_tsub_left
    refine h.event_le T _ _ ?_
    intro a t n hp ha
    obtain ⟨hn, v, hv⟩ := hend a t n hp
    exact ⟨hn.trans_le ha, v, hv, v, t.data, rfl⟩
  refine (tsum_le_tsum tail).trans ?_
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_le]
  rw [tsum_comm]
  refine tsum_le_tsum fun a => ?_
  rw [tsum_eq_sum (s := Finset.range (clock a)) (fun i hi => ite_eq_right
    (mt Finset.mem_range.mpr hi))]
  simp [Finset.sum_ite_of_true, Finset.mem_range, mul_comm]

end Simulates

end Cslib.WordRAM.Bernoulli
