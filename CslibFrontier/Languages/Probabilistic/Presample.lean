/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Saved samples in adaptive oracle interactions

An external handler can consume one saved sample per call while the client continues drawing
independent private randomness. For a program making at most `n` external queries, `n`
independent samples drawn in advance give exactly the online joint law of the result and the
handler's state (`ProbOracleComp.IsQueryBounded.run_interpret_presample`). Unused samples are
discarded in this equality; they need not be independent of the final state or the client's
stopping time. The handler's fallback value is never used, so a run on a sufficient list of
samples is a function of those samples.

The general theorem `OracleComp.IsCostBounded.run_interpret_presample_when` also allows
uncharged calls to change state, as when a quantum device acts between classical signing calls.
A program without private coins is the special case
`OracleComp.IsQueryBounded.run_interpret_presample`, and closed `ProbComp` handlers the special
case `ProbOracleComp.IsQueryBounded.eval_presample`.

## Main definitions

* `Cslib.OracleComp.withSampleList`: supply a list's head to a handler and retain its tail.

## Main results

* `Cslib.ProbOracleComp.IsQueryBounded.run_interpret_presample`: presampling preserves the joint
  law of result and state.
* `Cslib.ProbOracleComp.IsQueryBounded.runWith_withSampleList_map_congr`: two handlers agreeing on
  all entries of a sufficiently long saved tape give the same `(result, state)` law.
* `Cslib.ProbOracleComp.IsQueryBounded.runWith_withSampleList_eq_online_suffix`: presampling
  retaining the full tape as `used ++ rem` splits into an online run followed by an independent
  unused suffix.
* `Cslib.ProbOracleComp.runWith_presample_once`: presampling a one-shot draw outside `runWith`
  once a monotone `done` predicate is triggered.
* `Cslib.ProbOracleComp.IsQueryBounded.eval_presample`: the same for closed probabilistic handlers.
* `Cslib.OracleComp.IsQueryBounded.run_interpret_presample`: the same without private coins.

## References

Adapted from Languages/Probabilistic/Presample.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the typed sum of private and external calls.
-/

@[expose] public section

namespace Cslib

namespace OracleComp

universe u v w

/-- Supply the next saved sample to a stateful handler. The fallback makes short lists total;
the ordinary state and unused suffix are retained. -/
def withSampleList {Query : Type u} {spec : Query → Type v} {State Value : Type v}
    {m : Type v → Type w} [Functor m] (fallback : Value)
    (oracle : Value → (q : Query) → StateT State m (spec q))
    (q : Query) : StateT (State × List Value) m (spec q) := fun (state, values) =>
  (fun (answer, next) => (answer, next, values.tail)) <$> oracle (values.headD fallback) q state

/-- Consume a saved value on the selected calls. Other calls run the handler at its default
value and retain the whole tape, including when those calls modify the ordinary state. -/
noncomputable def withSampleListWhen {Query State Value : Type} {spec : Query → Type}
    (selected : Query → Bool) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State PMF (spec q)) (q : Query) :
    StateT (State × List Value) PMF (spec q) :=
  if selected q then withSampleList fallback oracle q else fun (s, tape) =>
    (oracle fallback q s).map fun (reply, next) => (reply, next, tape)

/-- Two sufficiently long tapes give the same law of the result and retained state if
corresponding entries implement the same selected calls and the other calls agree. -/
theorem IsCostBounded.run_interpret_sampleListWhen_congr {Q S V W α : Type} {spec : Q → Type}
    {program : OracleComp spec α} {n : ℕ} (selected : Q → Bool)
    (h : IsCostBounded (fun q => (selected q).toNat) program n)
    (v₀ : V) (w₀ : W) (f : V → (q : Q) → StateT S PMF (spec q))
    (g : W → (q : Q) → StateT S PMF (spec q))
    (off : ∀ q, selected q = false → f v₀ q = g w₀ q)
    (vs : List V) (ws : List W) (len : n ≤ vs.length)
    (on : List.Forall₂ (fun v w => ∀ q, selected q = true → f v q = g w q) vs ws) (s : S) :
    ((OracleComp.interpret (withSampleListWhen selected v₀ f) program).run (s, vs)).map
      (fun (a, s', _) => (a, s')) =
    ((OracleComp.interpret (withSampleListWhen selected w₀ g) program).run (s, ws)).map
      (fun (a, s', _) => (a, s')) := by
  induction h generalizing vs ws s with
  | pure a n => simp only [interp_norm, pmf_norm]
  | liftBind q cont n _ ih =>
    cases hq : selected q with
    | false =>
      simp only [run_interpret_bind, run_interpret_query, withSampleListWhen, hq, ↓reduceIte,
        Bool.false_eq_true, pmf_norm, off q hq]
      exact congrArg (fun k => (g w₀ q s).bind k)
        (funext fun v => ih v.1 vs ws (by simpa [hq] using len) on v.2)
    | true =>
      cases on with
      | nil => simp [hq] at len
      | cons equal tail =>
        simp only [run_interpret_bind, run_interpret_query, withSampleListWhen, hq, ↓reduceIte,
          withSampleList, List.headD_cons, List.tail_cons, pmf_norm, equal q hq]
        exact congrArg (fun k => (g _ q s).bind k)
          (funext fun v => ih v.1 _ _ (by simpa [hq] using len) tail v.2)

/-- Presampling the selected calls of an adaptive program preserves the joint law of its
result and final state. An uncharged call can read or change that state arbitrarily. -/
theorem IsCostBounded.run_interpret_presample_when {Query State Value α : Type}
    {spec : Query → Type} {program : OracleComp spec α} {n : ℕ} (selected : Query → Bool)
    (h : IsCostBounded (fun q => (selected q).toNat) program n)
    (source : PMF Value) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State PMF (spec q)) (s : State) :
    ((Probability.PMF.iid source n).map List.ofFn).bind (fun tape =>
      ((OracleComp.interpret (withSampleListWhen selected fallback oracle) program).run
        (s, tape)).map
        fun (result, next, _) => (result, next)) =
      (OracleComp.interpret (m := StateT State PMF) (fun q state =>
        if selected q then source.bind fun value => oracle value q state
        else oracle fallback q state) program).run s := by
  induction h generalizing s with
  | pure a n => simp only [interp_norm, pmf_norm, PMF.bind_const]
  | liftBind q cont n _ ih =>
    cases hq : selected q with
    | false =>
      simp only [run_interpret_bind, run_interpret_query, withSampleListWhen, hq, Bool.toNat_false,
        Nat.add_zero, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      pmf_swap with result
      rw [← ih result.1 result.2, PMF.bind_map]; rfl
    | true =>
      simp only [run_interpret_bind, run_interpret_query, withSampleListWhen, hq, Bool.toNat_true,
        ↓reduceIte, Probability.PMF.iid, withSampleList, pmf_norm, List.ofFn_succ, Fin.cons_zero,
        Fin.cons_succ, List.headD_cons, List.tail_cons]
      pmf_swap with value result
      rw [← ih result.1 result.2, PMF.bind_map]; rfl

end OracleComp

namespace ProbOracleComp

open OracleComp Probability

variable {Query α State Value : Type} {spec : Query → Type}

/-- **Presampling.** A program makes at most `n` external queries, and a handler draws one sample
from `source` per external query. Answering from `n` independent samples drawn in advance instead
gives the same joint law of the result and the handler's state. Private samples are drawn online
in both runs. The statement is exact and independent of the efficiency of the program, the
handler and the source. -/
theorem IsQueryBounded.run_interpret_presample {program : ProbOracleComp spec α} {n : ℕ}
    (h : program.IsQueryBounded n) (source : PMF Value) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State PMF (spec q)) (s : State) :
    ((PMF.iid source n).map List.ofFn).bind (fun values =>
      ((interpret (sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (withSampleList fallback oracle)) program).run (s, values)).map
          fun (result, next, _) => (result, next)) =
      (interpret (sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun q state => source.bind fun value => oracle value q state)) program).run s := by
  let selected : ℕ ⊕ Query → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let handler (v : Value) := sumHandler (m := StateT State PMF)
    (fun k => StateT.lift (ProbComp.unifOracle k)) (oracle v)
  have cost : (fun q => (selected q).toNat) = Sum.elim (fun _ => 0) (fun _ => 1) :=
    funext fun q => by cases q <;> rfl
  have saved : withSampleListWhen selected fallback handler =
      sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (withSampleList fallback oracle) := by
    funext q st
    rcases q with k | q
    · simp [withSampleListWhen, selected, handler, sumHandler, StateT.lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]
    · rfl
  have online : (fun q state => if selected q then source.bind fun v => handler v q state
      else handler fallback q state) = sumHandler (m := StateT State PMF)
        (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun q state => source.bind fun v => oracle v q state) := by
    funext q state
    cases q <;> rfl
  simpa only [saved, online] using OracleComp.IsCostBounded.run_interpret_presample_when
    selected (cost ▸ h) source fallback handler s

/-- **Presampling with closed probabilistic handlers.** The `ProbComp` form of
`IsQueryBounded.run_interpret_presample`: `n` saved samples from `source` give the online joint law
of the result and the handler's state. -/
theorem IsQueryBounded.eval_presample {program : ProbOracleComp spec α} {count : ℕ}
    (h : program.IsQueryBounded count) (source : ProbComp Value) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State ProbComp (spec q)) (s : State) :
    ProbComp.eval (do
      let values ← replicate count source
      (fun (result, next, _) => (result, next)) <$> (interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (withSampleList fallback oracle)) program).run (s, values)) =
      ProbComp.eval ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun q s => do
          let value ← source
          oracle value q s)) program).run s) := by
  have hstep (q : Query) (state : State × List Value) :
      ProbComp.eval (withSampleList fallback oracle q state) =
        withSampleList fallback (fun value q s => ProbComp.eval (oracle value q s)) q state := by
    simp [withSampleList, PMF.monad_map_eq_map]
  simpa only [ProbComp.eval_bind, ProbComp.eval_map, eval_run_interpret, hstep,
    ProbComp.eval_replicate_iid] using h.run_interpret_presample (ProbComp.eval source) fallback
      (fun value q s => ProbComp.eval (oracle value q s)) s

/-- **Congruence on saved tapes for `ProbOracleComp.runWith`**: if two stateful handlers agree on
every entry of a saved tape `tape` of length at least `n`, then running any `n`-query program with
`withSampleList` gives the same `(result, state)` marginal. -/
theorem IsQueryBounded.runWith_withSampleList_map_congr {program : ProbOracleComp spec α} {n : ℕ}
    (h : program.IsQueryBounded n) (fallback : Value)
    (oracle₁ oracle₂ : Value → (q : Query) → StateT State PMF (spec q))
    (P : Value → Prop) (hagree : ∀ v, P v → oracle₁ v = oracle₂ v)
    (s : State) (tape : List Value) (hlen : n ≤ tape.length) (hsub : ∀ v ∈ tape, P v) :
    (ProbOracleComp.runWith (withSampleList fallback oracle₁) program (s, tape)).map
        (fun (result, next, _) => (result, next)) =
      (ProbOracleComp.runWith (withSampleList fallback oracle₂) program (s, tape)).map
        (fun (result, next, _) => (result, next)) := by
  let selected : ℕ ⊕ Query → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let h₁ (v : Value) := sumHandler (m := StateT State PMF)
    (fun k => StateT.lift (ProbComp.unifOracle k)) (oracle₁ v)
  let h₂ (v : Value) := sumHandler (m := StateT State PMF)
    (fun k => StateT.lift (ProbComp.unifOracle k)) (oracle₂ v)
  have cost : (fun q => (selected q).toNat) = Sum.elim (fun _ => 0) (fun _ => 1) :=
    funext fun q => by cases q <;> rfl
  have saved (f : Value → (q : Query) → StateT State PMF (spec q)) :
      withSampleListWhen selected fallback
        (fun v => sumHandler (m := StateT State PMF)
          (fun k => StateT.lift (ProbComp.unifOracle k)) (f v)) =
      sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) (withSampleList fallback f) := by
    funext q st
    rcases q with k | q
    · simp [withSampleListWhen, selected, sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.map_bind]
    · rfl
  have hcost : OracleComp.IsCostBounded (fun q => (selected q).toNat) program n := by
    rwa [cost]
  have hkey := OracleComp.IsCostBounded.run_interpret_sampleListWhen_congr selected hcost
    fallback fallback h₁ h₂
    (fun q hq => by cases q with | inl k => rfl | inr q => simp [selected] at hq)
    tape tape hlen
    (List.forall₂_same.mpr fun v hv q hq => by
      cases q with
      | inl k => simp [selected] at hq
      | inr q => exact congrFun (hagree v (hsub v hv)) q) s
  simpa only [ProbOracleComp.runWith_eq_run_interpret, h₁, h₂, saved] using hkey

/-- **Presampling with independent unused suffix**: running an `n`-query program on `n` presampled
values while exposing the full tape `used ++ tape` has the same joint law as running online while
recording the consumed prefix `used'` and then appending `n + used.length - used'.length` fresh
independent samples from `source`. -/
theorem IsQueryBounded.runWith_withSampleList_eq_online_suffix {program : ProbOracleComp spec α}
    {n : ℕ} (h : program.IsQueryBounded n) (source : PMF Value) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State PMF (spec q)) (s : State) (used : List Value) :
    ((PMF.iid source n).map List.ofFn).bind (fun tape =>
      (ProbOracleComp.runWith (withSampleList fallback oracle) program (s, tape)).map
        fun (result, next, _) => (result, next, used ++ tape)) =
      (ProbOracleComp.runWith (fun q (st : State × List Value) =>
        source.bind fun v =>
          (oracle v q st.1).map fun p => (p.1, (p.2, st.2 ++ [v]))) program (s, used)).bind
        fun (result, next, used') =>
          ((PMF.iid source (n + used.length - used'.length)).map List.ofFn).map
            fun rem => (result, next, used' ++ rem) := by
  induction h generalizing s used with
  | pure a k =>
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, PMF.monad_pure_eq_pure,
      PMF.pure_map, PMF.pure_bind]
    rw [Nat.add_sub_cancel]
    simp only [pmf_norm]
    exact PMF.bind_pure_comp _ _
  | liftBind q cont k _ ih =>
    cases q with
    | inl k' =>
      simp only [Sum.elim_inl, Nat.add_zero, ProbOracleComp.runWith_eq_run_interpret, interp_norm,
        pmf_norm]
      pmf_swap with b
      simpa only [ProbOracleComp.runWith_eq_run_interpret, pmf_norm] using ih b s used
    | inr q =>
      simp only [Sum.elim_inr, PMF.iid, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler,
        withSampleList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.headD_cons,
        List.tail_cons, pmf_norm]
      refine congrArg (PMF.bind source) (funext fun v => ?_)
      pmf_swap with p
      have hlen : k + (used ++ [v]).length = (k + 1) + used.length := by simp; omega
      have hih := ih p.1 p.2 (used ++ [v])
      rw [hlen] at hih
      simpa only [ProbOracleComp.runWith_eq_run_interpret, List.append_assoc,
        List.singleton_append, pmf_norm] using hih

/-- Presampling a one-shot draw outside `ProbOracleComp.runWith` once a monotone `done` predicate
is triggered yields the same distribution. -/
theorem runWith_presample_once {R : Type}
    (h : PMF R → (q : Query) → StateT State PMF (spec q)) (dR : PMF R) (done : State → Prop)
    (hdone_eq : ∀ d₁ d₂ q s, done s → h d₁ q s = h d₂ q s)
    (hdone_pres : ∀ d q s, done s → ∀ a s', (a, s') ∈ (h d q s).support → done s')
    (hstep : ∀ q s, ¬ done s →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dR q s).support → ¬ done s') ∨
      (h dR q s = dR.bind (fun r => h (PMF.pure r) q s) ∧
        ∀ r a s', (a, s') ∈ (h (PMF.pure r) q s).support → done s'))
    (prog : ProbOracleComp spec α) (s : State) (hs : ¬ done s) :
    ProbOracleComp.runWith (h dR) prog s =
      dR.bind fun r => ProbOracleComp.runWith (h (PMF.pure r)) prog s := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure, PMF.bind_const]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    simp_rw [ih _ s hs]
    pmf_swap
  | query_bind req cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hstep req s hs with ⟨heq, hnot⟩ | ⟨hbind, hdone⟩
    · simp_rw [heq (PMF.pure _) dR]
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ih a s' (hnot a s' hm)
    · rw [hbind, PMF.bind_bind]
      refine congrArg dR.bind (funext fun x =>
        PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ?_)
      have hid {β : Type} : (fun p : β × State => (p.1, p.2)) = id := funext fun ⟨_, _⟩ => rfl
      have hinv := ProbOracleComp.runWith_map_state_of_invariant (h dR) (h (PMF.pure x)) id done
        (hdone_pres dR) (fun q st hst => by
          simpa only [id_eq, hid, PMF.map_id] using hdone_eq dR (PMF.pure x) q st hst)
        (cont a) s' (hdone x a s' hm)
      simpa only [id_eq, hid, PMF.map_id] using hinv

end ProbOracleComp

/-- **Presampling without private coins.** A program makes at most `n` calls, and a handler draws
one sample from `source` per call. Answering from `n` independent samples drawn in advance gives
the same joint law of the result and the handler's state. -/
theorem OracleComp.IsQueryBounded.run_interpret_presample {Query State Value γ : Type}
    {spec : Query → Type} {program : OracleComp spec γ} {n : ℕ} (h : program.IsQueryBounded n)
    (source : PMF Value) (fallback : Value)
    (oracle : Value → (q : Query) → StateT State PMF (spec q)) (s : State) :
    ((Probability.PMF.iid source n).map List.ofFn).bind (fun values =>
      ((interpret (withSampleList fallback oracle) program).run (s, values)).map
        fun (result, next, _) => (result, next)) =
      (interpret (m := StateT State PMF)
        (fun q state => source.bind fun value => oracle value q state) program).run s := by
  simpa only [interpret_interpret, ProbOracleComp.interpret_query] using
    h.probOracleComp.run_interpret_presample source fallback oracle s

end Cslib
