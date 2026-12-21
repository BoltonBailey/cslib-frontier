/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Bounded adaptive loops of clean oracle phases

A loop of clean phases is a clean phase when one invariant bounds the encoded size of every
reachable state. Unlike closed loops, an adaptive loop with an external oracle cannot presample
its randomness: every iteration may query the shared stateful oracle, and its replies may be
arbitrarily long. The loop therefore runs the step machine itself, once per iteration, with a
unary counter stored beside the state; the counter stops the loop after exactly the requested
number of steps and the final round executes no step.

The invariant quantifies over every result possible for some stateful handler, so it holds for
every shared oracle. Storage growth is controlled by the client's size bound, not assumed.

## Main results

* `IsTidyOraclePPTOn.iterate_spec`: certify a bounded loop and its final
  supported invariant.
* `IsTidyOraclePPTOn.iterateWith_spec`: the step may capture the input.
* `ComputesTidilyInTimeOn.iterate_to_zero`: a countdown loop at an explicit clock, the counter
  in the state.

## References

Adapts Computability/Probabilistic/Adaptive.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to open oracles, running the probabilistic oracle
version of the tidy `iterateWhile` loop instead of presampled coins.
-/

public section

namespace Turing.MultiTapePTM.Internal.Oracle

open Cslib Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

variable {Operation α σ : Type} [DecidableEq Operation] {input : α ↪ List Bool}
  {stateEncoding : σ ↪ List Bool}

namespace IsTidyOraclePPTOn

/-- Countdown loop machine: given step machine `M` and zero-tester `T`, yields one finite machine
executing `remaining a` rounds for every starting state `a` meeting local round/size bounds. -/
private theorem iterate_to_zero_machine {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining : σ → ℕ}
    {tTest tStep : σ → ℕ} {kM kT : ℕ} {QM QT : Type} [Finite QM] [Finite QT]
    {M : MultiTapePTM kM Bool QM Operation} {T : MultiTapePTM kT Bool QT Operation}
    (hM : ∀ x, M.ComputesTidily (enc x) (tStep x) (enc <$> step x)) (hne : ∀ x, enc x ≠ [])
    (hT : ∀ x, T.ComputesTidily (enc x) (tTest x)
      (pure (if remaining x = 0 then [] else [true])))
    (hdec : ∀ x, 0 < remaining x → ∀ y ∈ OracleComp.support (step x),
      remaining y + 1 = remaining x) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (L : MultiTapePTM k Bool Q Operation),
      ∀ (a : σ) (tRound b : ℕ) (inv : ℕ → σ → Prop), inv 0 a →
        (∀ i x, i < remaining a → inv i x →
          ∀ y ∈ OracleComp.support (step x), inv (i + 1) y) →
        (∀ i x, i ≤ remaining a → inv i x → 2 * tTest x + tStep x ≤ tRound) →
        (∀ i x, i ≤ remaining a → inv i x → (enc x).length ≤ b) →
        L.ComputesTidily (enc a) ((remaining a + 1) * (tRound + 10 * b + 33) + 8 * b + 17)
          (enc <$> OracleComp.iterate (remaining a) step a) := by
  classical
  refine ⟨_, _, inferInstance, (itePTM T M T).iterateWhile true,
    fun a tRound b inv hbase hpreserve htime hbound => ?_⟩
  let test (x : σ) : List Bool := if remaining x = 0 then [] else [true]
  let program (w : List Bool) : FunctionOracleComp Operation (List Bool) :=
    Function.extend enc (fun x => enc <$> step x) (fun _ => pure []) w
  have hprog (x : σ) : program (enc x) = enc <$> step x := enc.injective.extend_apply _ _ x
  have hround (x : σ) (n : ℕ) (hn : n ≤ remaining a) (hx : inv n x) :
      (itePTM T M T).ComputesTidily (enc x) (tRound + 10)
        (if test x = [] then pure [] else enc <$> step x) := by
    have := htime n x hn hx
    refine (ComputesTidily.ite (hT x) (fun _ => hM x)
      (fun hw => by simpa [hw] using hT x)).mono ?_
    by_cases hz : remaining x = 0 <;> simp [hz] <;> omega
  have hlo := ComputesTidily.iterateWhile (tm := itePTM T M T) true (step := program)
    (fun n w => ∃ x, w = enc x ∧ remaining x + n = remaining a ∧ inv n x)
    (r := remaining a) (t := tRound + 10) (L := b) (w₀ := enc a)
    ⟨a, rfl, by omega, hbase⟩
    (by
      rintro n hn _ ⟨x, rfl, hr, hx⟩
      simpa only [hprog, test, show remaining x ≠ 0 by omega, ↓reduceIte, reduceCtorEq]
        using hround x n hn.le hx)
    (by
      rintro n hn _ ⟨x, rfl, hr, hx⟩ _ oracle s s' w hw
      rw [hprog] at hw
      obtain ⟨y, hy, rfl⟩ :=
        OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.mem_support_of_mem oracle hw)
      have := hdec x (by omega) y hy
      exact ⟨⟨y, rfl, by omega, hpreserve n x hn hx y hy⟩, hne y⟩)
    (by
      rintro _ ⟨x, rfl, hr, hx⟩
      simpa only [test, show remaining x = 0 by omega, ↓reduceIte] using hround x _ le_rfl hx)
    (by
      rintro n hn _ ⟨x, rfl, _, hx⟩
      exact hbound n x hn hx)
  rw [OracleComp.iterate_map (remaining a) step program enc hprog a] at hlo
  exact hlo.mono (le_of_eq (by ring))

/-- Turn a polynomial-time zero test into a clean oracle phase writing `[]` iff zero. -/
private theorem zeroTest_ppt {σ Operation : Type} [DecidableEq Operation] [Finite Operation]
    {enc : σ ↪ List Bool} {remaining : σ → ℕ}
    (htest : ComputableInPolyTime (fun a => decide (remaining a = 0)) enc encBool) :
    IsTidyOraclePPTOn enc encBits
      (fun x => (pure (if remaining x = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))) := by
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    of_computableInPolyTime (Operation := Operation)
      ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
        (fun b : Bool => if b then ([] : List Bool) else [true])).comp htest)

omit [DecidableEq Operation] in
/-- Counting down a stored counter commutes the paired loop with the state loop. -/
private theorem iterate_countdown (step : σ → FunctionOracleComp Operation σ) (c count : ℕ)
    (state : σ) :
    OracleComp.iterate count (fun p : ℕ × σ => (fun next => (p.1 - 1, next)) <$> step p.2)
        (c + count, state) =
      (fun final => (c, final)) <$> OracleComp.iterate count step state := by
  induction count generalizing state with
  | zero => simp
  | succ count ih =>
    simp only [OracleComp.iterate_succ_bind, ← Nat.add_assoc, Nat.add_sub_cancel, bind_map_left,
      map_bind, ih]

/-- A bounded loop of a clean step is clean when one invariant bounds every reachable state.
The invariant holds for every possible result under every stateful oracle, and it is also
established for the final state. -/
theorem iterate_spec {initial : α → σ} {count : α → ℕ}
    {step : σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn stateEncoding stateEncoding step)
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ OracleComp.support (step state), invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    IsTidyOraclePPTOn input stateEncoding
        (fun a => OracleComp.iterate (count a) step (initial a)) ∧
      ∀ a, ∀ state ∈ OracleComp.support (OracleComp.iterate (count a) step (initial a)),
        invariant a (count a) state := by
  classical
  refine ⟨?_, fun a => OracleComp.iterate_invariant (invariant a) (hbase a) (hpreserve a)⟩
  let : Finite Operation := hstep.1
  let encode : ℕ × σ ↪ List Bool := encProd encUnary stateEncoding
  let step' (p : ℕ × σ) : FunctionOracleComp Operation (ℕ × σ) :=
    (fun next => (p.1 - 1, next)) <$> step p.2
  have hstep' : IsTidyOraclePPTOn encode encode step' :=
    (hstep.preprocess (ComputableInPolyTime.snd encUnary stateEncoding)).map_with
      ((ComputableInPolyTime.unary_sub.comp
        (((ComputableInPolyTime.fst encUnary stateEncoding).comp
          (ComputableInPolyTime.fst encode stateEncoding)).prod (.const 1))).prod
        (ComputableInPolyTime.snd encode stateEncoding))
  obtain ⟨_, _, _, _, M, cM, dM, hM⟩ := hstep'
  obtain ⟨_, _, _, _, T, cT, dT, hT⟩ :=
    zeroTest_ppt (Operation := Operation) (remaining := Prod.fst)
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encUnary stateEncoding) (.const 0))
  obtain ⟨_, _, _, L, hL⟩ := iterate_to_zero_machine (remaining := Prod.fst) hM
    (fun _ => by simp [encode, encProd_apply, delimit])
    (fun x => by simpa only [coe_encBits, id_map] using hT x)
    (fun x hx y hy => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      omega)
  obtain ⟨_, _, _, _, P, cP, dP, hP⟩ :=
    of_computableInPolyTime (Operation := Operation) (hcount.prod hinitial)
  let tp (a : α) : ℕ := cP * ((input a).length + 1) ^ dP
  let bound (a : α) : ℕ := 2 * count a + 1 + size a
  let tRound (a : α) : ℕ := 2 * (cT * (bound a + 1) ^ dT) + cM * (bound a + 1) ^ dM
  let tLoop (a : α) : ℕ := (count a + 1) * (tRound a + 10 * bound a + 33) + 8 * bound a + 17
  have hfinal : IsTidyOraclePPTOn input encode
      (fun a => (fun final => (0, final)) <$> OracleComp.iterate (count a) step (initial a)) := by
    refine of_polyBounded (L.tidyComp P true)
      (time := fun a => 5 * tp a + tLoop a + 9) (by growth_poly) fun a => ?_
    have hlen {n : ℕ} {p : ℕ × σ} (hn : n ≤ count a) (hp1 : p.1 = count a - n)
        (hst : invariant a n p.2) : (encode p).length ≤ bound a := by
      have := hbound a n p.2 hn hst
      simp only [encode, length_encProd, encUnary_apply, List.length_replicate, bound]
      lia
    have hloop := hL (count a, initial a) (tRound a) (bound a)
      (fun n p => p.1 = count a - n ∧ invariant a n p.2) ⟨rfl, hbase a⟩
      (fun i p hi ⟨hp1, hst⟩ y hy => by
        obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        exact ⟨by omega, hpreserve a i p.2 hi hst z hz⟩)
      (fun i p hi ⟨hp1, hst⟩ => by
        have := hlen hi hp1 hst
        dsimp only [tRound]
        gcongr)
      (fun i p hi ⟨hp1, hst⟩ => hlen hi hp1 hst)
    have hcomp := ComputesTidily.comp_encoded encode true (hP a) (tm₂ := L)
      (prog₂ := fun p => encode <$> OracleComp.iterate (count a) step' p) (t₂ := tLoop a)
      fun p _ oracle s s' hp => by
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
        rw [hp.1]
        exact hloop
    simpa only [pure_bind, show (count a, initial a) = (0 + count a, initial a) by simp, step',
      iterate_countdown, Functor.map_map] using hcomp
  simpa only [Functor.map_map, id_map'] using
    hfinal.map (ComputableInPolyTime.snd encUnary stateEncoding)

/-- The loop body may capture the original input. The joint step certificate charges for both
that input and the changing state; the client invariant describes only the changing state. -/
theorem iterateWith_spec {initial : α → σ} {count : α → ℕ}
    {step : α → σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => step pair.1 pair.2))
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ OracleComp.support (step a state), invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    IsTidyOraclePPTOn input stateEncoding
        (fun a => OracleComp.iterate (count a) (step a) (initial a)) ∧
      ∀ a, ∀ state ∈ OracleComp.support (OracleComp.iterate (count a) (step a) (initial a)),
        invariant a (count a) state := by
  refine ⟨?_, fun a => OracleComp.iterate_invariant (invariant a) (hbase a) (hpreserve a)⟩
  let packedStep (pair : α × σ) : FunctionOracleComp Operation (α × σ) :=
    (fun next => (pair.1, next)) <$> step pair.1 pair.2
  have hpacked := (iterate_spec (step := packedStep) hcount
    (ComputableInPolyTime.id'.prod hinitial)
    (hstep.pair (ComputableInPolyTime.fst input stateEncoding))
    (fun a i pair => pair.1 = a ∧ invariant a i pair.2) (fun a => ⟨rfl, hbase a⟩)
    (fun a i ⟨captured, state⟩ hi ⟨rfl, hstate⟩ next hnext => by
      obtain ⟨value, hvalue, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact ⟨rfl, hpreserve captured i state hi hstate value hvalue⟩)
    (size := fun a => 2 * (input a).length + size a + 1) (by growth_poly)
    (fun a i ⟨captured, state⟩ hi ⟨rfl, hstate⟩ => by
      have := hbound captured i state hi hstate
      simp only [length_encProd]
      lia)).1
  refine (hpacked.map (ComputableInPolyTime.snd input stateEncoding)).congr fun a _ _ _ => ?_
  rw [OracleComp.iterate_map (count a) (step a) packedStep (fun state => (a, state))
    (fun _ => rfl) (initial a), Functor.map_map, id_map']

/-- Captured-input steps may grow by a polynomially bounded amount depending on that input,
for every possible next state under every stateful oracle. -/
theorem iterateWith_of_bounded_growth {initial : α → σ} {count : α → ℕ}
    {step : α → σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => step pair.1 pair.2))
    {growth : α → ℕ} (hpoly : PolyBounded (fun a => (input a).length) growth)
    (hgrowth : ∀ a state, ∀ next ∈ OracleComp.support (step a state),
      (stateEncoding next).length ≤ (stateEncoding state).length + growth a) :
    IsTidyOraclePPTOn input stateEncoding
      (fun a => OracleComp.iterate (count a) (step a) (initial a)) :=
  (iterateWith_spec hcount hinitial hstep
    (fun a i state => (stateEncoding state).length ≤
      (stateEncoding (initial a)).length + i * growth a)
    (by simp) (fun a i state _ hstate next hnext => by
      have := hgrowth a state next hnext
      nlinarith)
    (hinitial.polyBounded_length.add
      ((Turing.MultiTapeTM.ComputableInPolyTime.polyBounded hcount).mul hpoly))
    fun a i state hi hstate => by nlinarith).1

end IsTidyOraclePPTOn

/-- **A countdown loop at an explicit clock.** If one machine tidily computes `step` within
`tStep x` steps, another tidily writes `[]` when the counter `remaining x` is `0` and `[true]`
otherwise within `tTest x` steps, each supported transition decreases a positive counter by one,
and an invariant bounds `2 * tTest x + tStep x` by `tRound a` and the encoded state by `L a` on
every reachable state, then one machine tidily performs all `remaining a` rounds within
`(remaining a + 1) * (tRound a + 10 * L a + 33) + 8 * L a + 17` steps. The test counts twice
because in the last round the tester also writes the empty word that stops the loop. The counter
is part of the state, in the client's own encoding. A state encoding is nonempty so that a blank
output can stop the machine. -/
theorem ComputesTidilyInTimeOn.iterate_to_zero {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining : σ → ℕ}
    {tTest tStep tRound L : σ → ℕ}
    (hstep : ComputesTidilyInTimeOn enc enc tStep step) (hne : ∀ a, enc a ≠ [])
    (htest : ComputesTidilyInTimeOn enc encBits tTest
      (fun x => (pure (if remaining x = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))))
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ OracleComp.support (step a),
      remaining b + 1 = remaining a)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 a)
    (hpreserve : ∀ a i x, i < remaining a → inv a i x →
      ∀ y ∈ OracleComp.support (step x), inv a (i + 1) y)
    (htime : ∀ a i x, i ≤ remaining a → inv a i x → 2 * tTest x + tStep x ≤ tRound a)
    (hbound : ∀ a i x, i ≤ remaining a → inv a i x → (enc x).length ≤ L a) :
    ComputesTidilyInTimeOn enc enc
      (fun a => (remaining a + 1) * (tRound a + 10 * L a + 33) + 8 * L a + 17)
      (fun a => OracleComp.iterate (remaining a) step a) := by
  obtain ⟨hops, _, _, _, M, hM⟩ := hstep
  obtain ⟨_, _, _, _, T, hT⟩ := htest
  obtain ⟨_, _, _, loop, hL⟩ := IsTidyOraclePPTOn.iterate_to_zero_machine hM hne
    (fun x => by simpa only [coe_encBits, id_map] using hT x) hdec
  exact ⟨hops, _, _, inferInstance, loop, fun a =>
    hL a (tRound a) (L a) (inv a) (hbase a) (hpreserve a) (htime a) (hbound a)⟩

/-- If each supported transition decreases a positive counter by one, one native
word machine performs all the rounds in time linear in their number and polynomial in
the maximum active state length. The only operation required on the counter is a test for
zero. A state encoding is nonempty so that a blank output can stop the machine. -/
theorem IsTidyOraclePPTOn.exists_time_iterate_to_zero {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining size : σ → ℕ}
    (hp : IsTidyOraclePPTOn enc enc step) (hne : ∀ a, enc a ≠ [])
    (htest : ComputableInPolyTime (fun a => decide (remaining a = 0)) enc encBool)
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ OracleComp.support (step a),
      remaining b + 1 = remaining a)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 a)
    (hpreserve : ∀ a i x, i < remaining a → inv a i x →
      ∀ y ∈ OracleComp.support (step x), inv a (i + 1) y)
    (hbound : ∀ a i x, i ≤ remaining a → inv a i x → (enc x).length ≤ size a) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧
      ComputesTidilyInTimeOn enc enc (fun a => (remaining a + 1) * Q (size a))
        (fun a => OracleComp.iterate (remaining a) step a) ∧
      ∀ a z, z ∈ OracleComp.support (OracleComp.iterate (remaining a) step a) →
        (enc z).length ≤ size a := by
  let : Finite Operation := hp.1
  obtain ⟨c, d, hstep⟩ := hp.exists_tidy_clock
  obtain ⟨c', d', htest''⟩ := (zeroTest_ppt (Operation := Operation) htest).exists_tidy_clock
  let Q (n : ℕ) := 2 * (c' * (n + 1) ^ d') + c * (n + 1) ^ d + 18 * n + 50
  refine ⟨Q, ?_, ?_, fun a z hz => hbound a _ z le_rfl
    (OracleComp.iterate_invariant (inv a) (hbase a) (hpreserve a) z hz)⟩
  · dsimp only [Q]
    fun_prop
  · refine (ComputesTidilyInTimeOn.iterate_to_zero hstep hne htest'' hdec inv hbase hpreserve
      (tRound := fun a => 2 * (c' * (size a + 1) ^ d') + c * (size a + 1) ^ d) (L := size)
      (fun a i x hi hx => ?_) hbound).mono fun a => ?_
    · have := hbound a i x hi hx
      gcongr
    · dsimp only [Q]
      nlinarith [Nat.zero_le (remaining a * size a)]

end Turing.MultiTapePTM.Internal.Oracle
