/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BiTape.Operations
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic-step polynomial-space oracle loops

Any deterministic state machine `(init, done, queryWord, step, extract)` whose local transitions
are unrelativized polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) and whose reachable
encoded states remain polynomially bounded along an oracle execution realizes a function in
`Cslib.Complexity.ComputableInPolySpaceWithOracle`.

The realizing `Turing.MultiTapePTM` machine combines existing deterministic tidy normal-form
phases (`Turing.MultiTapeTM.Internal.NormalForm.polyTime`, `Turing.MultiTapeTM.onWords`,
`Turing.MultiTapeTM.IterateWhile.prepareRound`, `Turing.MultiTapeMachine.repeatUntilBlank`) with
a single two-state oracle-query micro-machine (`queryAndBranch`) that drains the query tape into
the oracle query buffer, issues `.query ()`, and dispatches on the one-bit reply.

## Main definitions

* `Cslib.Complexity.oracleLoopStep`: one deterministic transition of a state machine querying a
  language oracle `A`.

## Main results

* `Cslib.Complexity.ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop`: compile a
  polynomially space-bounded deterministic oracle loop with polynomial-time local operations into
  `ComputableInPolySpaceWithOracle A`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
  (oracle Turing machine setup)
-/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeMachine (FiniteConfig)
open Cslib.Turing

/-! ### Public loop semantics -/

public section

open Classical in
/-- One deterministic transition of a state machine querying a language oracle `A`: a terminal
state (`done s = true`) stays fixed; otherwise the oracle is queried on `queryWord s` and `step`
advances the state with the reply bit. -/
@[expose]
noncomputable def oracleLoopStep {σ : Type} (A : Set (List Bool)) (done : σ → Bool)
    (queryWord : σ → List Bool) (step : σ × Bool → σ) (s : σ) : σ :=
  if done s then s else step (s, decide (queryWord s ∈ A))

end

/-! ### Internal finite-configuration and `answerStep` building blocks -/

/-- Non-empty tagged encoding of a state: prepends `true` so no encoded state is ever `[]`. -/
private def encTagged {σ : Type} (encS : σ ↪ List Bool) : σ ↪ List Bool where
  toFun s := true :: encS s
  inj' _ _ h := encS.injective (List.cons.inj h).2

/-- Canonical `FiniteConfig` corresponding to a `wordsCfg` with explicit oracle channels. -/
private def wordsFiniteConfig {k : ℕ} {State : Type} (x : List Bool) (q : Option State)
    (ws : Fin k → List Bool) (out : List Bool) (ch : Unit → List Bool × BiTape Bool) :
    FiniteConfig k Bool State Unit where
  tapes :=
    { input := x
      state := q
      inputPos := 1
      workTapes := fun i => BiTape.mk₁ (ws i)
      output := out }
  channels := ch

/-- Uniform storage bound on work tapes, query buffer, and answer tape of a `FiniteConfig`. -/
private def FiniteConfigSpaceLe {k : ℕ} {State : Type} (S : ℕ)
    (cfg : FiniteConfig k Bool State Unit) : Prop :=
  (∀ tape, (cfg.tapes.workTapes tape).spaceUsed ≤ S) ∧
    (cfg.channels ()).1.length ≤ S ∧
    (cfg.channels ()).2.spaceUsed ≤ S

private lemma FiniteConfigSpaceLe.mono {k : ℕ} {State : Type} {S S' : ℕ}
    {cfg : FiniteConfig k Bool State Unit} (h : FiniteConfigSpaceLe S cfg) (hle : S ≤ S') :
    FiniteConfigSpaceLe S' cfg :=
  ⟨fun i => (h.1 i).trans hle, h.2.1.trans hle, h.2.2.trans hle⟩

/-- `wordsFiniteConfig` represents the corresponding native `wordsCfg`. -/
private lemma wordsFiniteConfig_represents {k : ℕ} {State : Type} (x : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (out : List Bool)
    (ch : Unit → List Bool × BiTape Bool) :
    (wordsFiniteConfig x q ws out ch).tapes.Represents (wordsCfg x q ws out) := by
  refine ⟨rfl, rfl, fun i z => ?_, rfl⟩
  cases z <;> simp [wordsFiniteConfig, BiTape.read_mk₁, tapeOfList]

/-- Bounding `BiTape.spaceUsed` along a deterministic `RunPath` started from `wordsCfg`. -/
private lemma biTape_spaceUsed_le_of_represents_runPath {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {x : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {t s : ℕ}
    (hspace : (MultiTapeNTM.RunPath.ofDeterministic tm
      (wordsCfg x (some tm.q₀) ws out) t).space ≤ s)
    (tape : Fin k) {bt : BiTape Bool}
    (hrep : bt.Represents ((tm.runFrom (wordsCfg x (some tm.q₀) ws out) t).workTapes tape)
      ((tm.runFrom (wordsCfg x (some tm.q₀) ws out) t).workTapePos tape)) :
    bt.spaceUsed ≤ 4 * s + 2 * (ws tape).length + 1 := by
  let cfg₀ := wordsCfg x (some tm.q₀) ws out
  let p := MultiTapeNTM.RunPath.ofDeterministic tm cfg₀ t
  have hle : p.spaceUsedByTape tape ≤ s :=
    (Finset.single_le_sum (f := fun i => p.spaceUsedByTape i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ tape)).trans hspace
  have hhead : p.head = cfg₀ := rfl
  have hlast : p.last = tm.runFrom cfg₀ t := rfl
  have hpos : (p.last.workTapePos tape).natAbs ≤ s := by
    have hz := p.natAbs_le_spaceUsedByTape_of_mem_visited
      ((p.mem_visitedByTapeHead (i := tape) (z := p.last.workTapePos tape)).mpr
        ⟨p.last, p.last_mem, rfl⟩)
    rw [hhead] at hz
    simp only [cfg₀, wordsCfg_workTapePos, sub_zero] at hz
    exact hz.trans hle
  have hblank (pos : ℤ) (habs : 2 * s + (ws tape).length + 1 ≤ pos.natAbs) :
      bt.read pos = none := by
    rw [hrep pos, ← hlast]
    set z := p.last.workTapePos tape + pos
    have hz_abs : s + (ws tape).length + 1 ≤ z.natAbs := by omega
    by_cases hne : p.last.workTapes tape z = p.head.workTapes tape z
    · rw [hne, hhead]
      simp only [cfg₀, wordsCfg_workTapes, tapeOfList_eq_none_iff]
      omega
    · have hz := p.natAbs_le_spaceUsedByTape_of_mem_visited
        (p.mem_visitedByTapeHead_of_workTapes_ne hne)
      rw [hhead] at hz
      simp only [cfg₀, wordsCfg_workTapePos, sub_zero] at hz
      omega
  refine (BiTape.spaceUsed_le_of_read_eq_none bt (m := 2 * s + (ws tape).length)
    (fun j hj => hblank _ (by omega)) (fun j hj => hblank _ (by omega))).trans (by omega)

/-- Lifting a deterministic `TransformsTapes` phase via `ofDeterministic` to `FiniteConfig`
`answerStep` runs, preserving oracle channels and bounding intermediate `FiniteConfigSpaceLe`. -/
private lemma answerStep_ofDeterministic_transformsTapes {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State}
    {P : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    {t s L S_ch : ℕ} (h : TransformsTapes tm P Q t s)
    (ans : Unit × List Bool → List Bool)
    {x : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {ch : Unit → List Bool × BiTape Bool}
    (hP : P x ws) (hL : ∀ i, (ws i).length ≤ L)
    (hch : (ch ()).1.length ≤ S_ch ∧ (ch ()).2.spaceUsed ≤ S_ch) :
    let step := (ofDeterministic (Oracle := Unit) tm).answerStep ans
    let cfg₀ := wordsFiniteConfig x (some tm.q₀) ws out ch
    (∃ ws' emitted, Q x ws ws' emitted ∧
      step^[t] cfg₀ = wordsFiniteConfig x none ws' (out ++ emitted) ch) ∧
    ∀ m ≤ t, FiniteConfigSpaceLe (max (4 * s + 2 * L + 1) S_ch) (step^[m] cfg₀) := by
  intro step cfg₀
  obtain ⟨ws', emitted, hrun, hQ, hspace⟩ := (transformsTapes_iff_runFrom.mp h) x ws out hP
  have hiter (m : ℕ) := answerStep_ofDeterministic_represents tm ans (x := x) (finCfg := cfg₀)
    rfl (wordsFiniteConfig_represents x (some tm.q₀) ws out ch) m
  refine ⟨⟨ws', emitted, hQ, ?_⟩, fun m hm => ?_⟩
  · obtain ⟨hin, hrep, hch_eq⟩ := hiter t
    rw [hrun] at hrep
    generalize step^[t] cfg₀ = finCfg at hin hrep hch_eq ⊢
    rcases finCfg with ⟨⟨input, state, inputPos, workTapes, output⟩, channels⟩
    dsimp only at hin hch_eq
    subst input channels
    have hrep' := wordsFiniteConfig_represents (State := State) x none ws' (out ++ emitted) ch
    exact congrArg (MultiTapeMachine.FiniteConfig.mk · ch) (FiniteCfg.ext rfl hrep.state
      (heq_of_eq hrep.inputPos) (funext fun i => BiTape.read_injective (funext fun z =>
        (hrep.workTapes i z).trans (hrep'.workTapes i z).symm)) hrep.output)
  · obtain ⟨hin, hrep, hch_eq⟩ := hiter m
    generalize step^[m] cfg₀ = finCfg at hin hrep hch_eq ⊢
    rcases finCfg with ⟨⟨input, state, inputPos, workTapes, output⟩, channels⟩
    dsimp only at hin hch_eq
    subst input channels
    have hm_sp := (space_mono tm (wordsCfg x (some tm.q₀) ws out) hm).trans hspace
    refine ⟨fun tape => ?_, hch.1.trans (le_max_right _ _), hch.2.trans (le_max_right _ _)⟩
    have := biTape_spaceUsed_le_of_represents_runPath hm_sp tape (hrep.workTapes tape)
    have := hL tape
    exact le_trans (by omega) (le_max_left _ _)

/-- Specialization of `answerStep_ofDeterministic_transformsTapes` to deterministic phases whose
postcondition fixes `ws'` and `emitted` and whose space bound fits inside `S`. -/
private lemma answerStep_ofDeterministic_words {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State}
    {P : List Bool → (Fin k → List Bool) → Prop}
    {ws ws' : Fin k → List Bool} {emitted : List Bool}
    {ch : Unit → List Bool × BiTape Bool} {t s L S : ℕ}
    (h : TransformsTapes tm P (fun _ _ w' e => w' = ws' ∧ e = emitted) t s)
    (ans : Unit × List Bool → List Bool) (x : List Bool)
    (hP : P x ws) (hL : ∀ i, (ws i).length ≤ L)
    (hch : (ch ()).1.length ≤ S ∧ (ch ()).2.spaceUsed ≤ S)
    (hS : 4 * s + 2 * L + 1 ≤ S) :
    let step := (ofDeterministic (Oracle := Unit) tm).answerStep ans
    let cfg₀ := wordsFiniteConfig x (some tm.q₀) ws [] ch
    step^[t] cfg₀ = wordsFiniteConfig x none ws' emitted ch ∧
    ∀ m ≤ t, FiniteConfigSpaceLe S (step^[m] cfg₀) := by
  have hrun := answerStep_ofDeterministic_transformsTapes h ans (out := []) hP hL hch
  obtain ⟨_, _, ⟨rfl, rfl⟩, heq⟩ := hrun.1
  exact ⟨by simpa only [List.nil_append] using heq,
    fun m hm => (hrun.2 m hm).mono (max_le hS le_rfl)⟩

/-- Single-step commutation of `answerStep` under any control-state lift `mapOpt` compatible with
the transition tables on active states `some q`. -/
private lemma answerStep_lift_step {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M₂ : MultiTapePTM k Bool S₂ Unit)
    (ans : Unit × List Bool → List Bool) (mapOpt : Option S₁ → Option S₂) (f : S₁ → S₂)
    (hmap : ∀ q, mapOpt (some q) = some (f q))
    (htr : ∀ q inp work a,
      match M₁.tr q inp work a false with
      | .step act sym mv =>
          M₂.tr (f q) inp work a false = .step { act with state := mapOpt act.state } sym mv
      | .query op next =>
          M₂.tr (f q) inp work a false = .query op (f next))
    {c : FiniteConfig k Bool S₁ Unit} {q : S₁} (hs : c.tapes.state = some q) :
    M₂.answerStep ans { c with tapes := { c.tapes with state := mapOpt c.tapes.state } } =
      { M₁.answerStep ans c with
        tapes := { (M₁.answerStep ans c).tapes with
          state := mapOpt (M₁.answerStep ans c).tapes.state } } := by
  rcases c with ⟨⟨inp, st, ip, wt, out⟩, ch⟩
  dsimp only at hs
  subst st
  let c₁ : FiniteConfig k Bool S₁ Unit := ⟨⟨inp, some q, ip, wt, out⟩, ch⟩
  let c₂ : FiniteConfig k Bool S₂ Unit := ⟨⟨inp, some (f q), ip, wt, out⟩, ch⟩
  have hq := htr q c₁.tapes.inputSymbol c₁.tapes.workTapeSymbols c₁.answerSymbols
  have htr_eq :
      M₂.tr (f q) c₂.tapes.inputSymbol c₂.tapes.workTapeSymbols c₂.answerSymbols false =
        M₂.tr (f q) c₁.tapes.inputSymbol c₁.tapes.workTapeSymbols c₁.answerSymbols false := by
    simp only [c₁, c₂, FiniteCfg.inputSymbol_eq_getD]; rfl
  simp only [MultiTapePTM.answerStep, hmap]
  rw [htr_eq]
  cases hact : M₁.tr q c₁.tapes.inputSymbol c₁.tapes.workTapeSymbols c₁.answerSymbols false with
  | step act sym mv =>
    rw [hact] at hq
    simp only [hq, MultiTapeMachine.FiniteConfig.step, FiniteCfg.step]
  | query op next =>
    rw [hact] at hq
    simp only [hq, MultiTapeMachine.FiniteConfig.receive, hmap]

/-- Relabelling control states via `f : S₁ → S₂` with commuting transition tables preserves
iterated `answerStep`. -/
private lemma iterate_answerStep_mapState {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M₂ : MultiTapePTM k Bool S₂ Unit)
    (ans : Unit × List Bool → List Bool) (f : S₁ → S₂)
    (htr : ∀ q inp work a bit,
      M₂.tr (f q) inp work a bit =
        MultiTapeMachine.Action.mapState f (M₁.tr q inp work a bit))
    (n : ℕ) (c : FiniteConfig k Bool S₁ Unit) :
    (M₂.answerStep ans)^[n]
        { c with tapes := { c.tapes with state := c.tapes.state.map f } } =
      { (M₁.answerStep ans)^[n] c with
        tapes := { ((M₁.answerStep ans)^[n] c).tapes with
          state := ((M₁.answerStep ans)^[n] c).tapes.state.map f } } := by
  let lift (d : FiniteConfig k Bool S₁ Unit) : FiniteConfig k Bool S₂ Unit :=
    { d with tapes := { d.tapes with state := d.tapes.state.map f } }
  have hstep (d : FiniteConfig k Bool S₁ Unit) :
      M₂.answerStep ans (lift d) = lift (M₁.answerStep ans d) := by
    cases hs : d.tapes.state with
    | none => simp only [MultiTapePTM.answerStep, lift, hs, Option.map_none]
    | some q =>
      exact answerStep_lift_step M₁ M₂ ans (Option.map f) f (fun _ => rfl)
        (fun q inp work a => by
          have h := htr q inp work a false
          cases hact : M₁.tr q inp work a false <;> rw [hact] at h <;> exact h) hs
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, hstep, ih, ← Function.iterate_succ_apply]

/-- If `M₁` halts at step `t` within space `S`, then any state-relabelled embedding into `M₂`
stays within space `S` for every step `d`. -/
private lemma finiteConfigSpaceLe_iterate_answerStep_mapState {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M₂ : MultiTapePTM k Bool S₂ Unit)
    (ans : Unit × List Bool → List Bool) (f : S₁ → S₂)
    (htr : ∀ q inp work a bit,
      M₂.tr (f q) inp work a bit =
        MultiTapeMachine.Action.mapState f (M₁.tr q inp work a bit))
    {c c' : FiniteConfig k Bool S₁ Unit} {t S : ℕ}
    (hfin : (M₁.answerStep ans)^[t] c = c') (hhalt : c'.tapes.state = none)
    (hsp : ∀ m ≤ t, FiniteConfigSpaceLe S ((M₁.answerStep ans)^[m] c)) (d : ℕ) :
    FiniteConfigSpaceLe S ((M₂.answerStep ans)^[d]
      { c with tapes := { c.tapes with state := c.tapes.state.map f } }) := by
  rw [iterate_answerStep_mapState M₁ M₂ ans f htr d c]
  exact (le_total d t).elim (hsp d) fun hge =>
    (M₁.iterate_answerStep_of_halted ans (hfin.symm ▸ hhalt) hge).symm ▸ hsp t le_rfl

/-- Embed a first-phase `FiniteConfig` into `S₁ ⊕ S₂`, transferring a halted state to `next`. -/
private def handOverCfg {k : ℕ} {S₁ S₂ : Type} (next : S₂)
    (c : FiniteConfig k Bool S₁ Unit) : FiniteConfig k Bool (S₁ ⊕ S₂) Unit :=
  { c with tapes := { c.tapes with state := handOver next c.tapes.state } }

/-- A machine using `Sequential.leftAction next` in its left states executes one `answerStep` of
`M₁` on active states, transferring a halt to `next`. -/
private lemma answerStep_of_leftAction {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M : MultiTapePTM k Bool (S₁ ⊕ S₂) Unit)
    (ans : Unit × List Bool → List Bool) (next : S₂)
    (htr : ∀ q inp work a,
      M.tr (.inl q) inp work a false =
        MultiTapeMachine.Sequential.leftAction next (M₁.tr q inp work a false))
    {c : FiniteConfig k Bool S₁ Unit} (hc : c.tapes.state ≠ none) :
    M.answerStep ans (handOverCfg next c) = handOverCfg next (M₁.answerStep ans c) := by
  obtain ⟨q, hs⟩ := Option.ne_none_iff_exists'.mp hc
  exact answerStep_lift_step M₁ M ans (handOver next) .inl (fun _ => rfl) (fun q inp work a => by
    have h := htr q inp work a
    cases hact : M₁.tr q inp work a false with
    | step act sym mv => rw [hact] at h; exact h
    | query op nxt => rw [hact] at h; exact h) hs

/-- Running a `leftAction`-embedded first phase for up to `t` steps reaches the handoff
configuration in some `u ≤ t` steps while preserving any uniform `FiniteConfigSpaceLe` bound. -/
private lemma iterate_answerStep_of_leftAction {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M : MultiTapePTM k Bool (S₁ ⊕ S₂) Unit)
    (ans : Unit × List Bool → List Bool) (next : S₂)
    (htr : ∀ q inp work a,
      M.tr (.inl q) inp work a false =
        MultiTapeMachine.Sequential.leftAction next (M₁.tr q inp work a false))
    {c c' : FiniteConfig k Bool S₁ Unit} {t S : ℕ}
    (hfin : (M₁.answerStep ans)^[t] c = c')
    (hsp : ∀ m ≤ t, FiniteConfigSpaceLe S ((M₁.answerStep ans)^[m] c)) :
    ∃ u ≤ t, (M.answerStep ans)^[u] (handOverCfg next c) = handOverCfg next c' ∧
      ∀ m ≤ u, FiniteConfigSpaceLe S ((M.answerStep ans)^[m] (handOverCfg next c)) := by
  induction t generalizing c with
  | zero =>
    exact ⟨0, le_rfl, congrArg (handOverCfg next) hfin,
      fun m hm => Nat.le_zero.mp hm ▸ hsp 0 le_rfl⟩
  | succ t ih =>
    cases hs : c.tapes.state with
    | none =>
      exact ⟨0, Nat.zero_le _,
        congrArg (handOverCfg next)
          ((M₁.iterate_answerStep_of_halted ans (t := 0) hs (Nat.zero_le _)).symm.trans hfin),
        fun m hm => Nat.le_zero.mp hm ▸ hsp 0 (Nat.zero_le _)⟩
    | some q =>
      have hstep := answerStep_of_leftAction M₁ M ans next htr (hs ▸ Option.some_ne_none q)
      obtain ⟨u, hu_le, hu_eq, hu_sp⟩ := ih (c := M₁.answerStep ans c)
        (by rwa [← Function.iterate_succ_apply])
        (fun m hm => Function.iterate_succ_apply _ m c ▸ hsp (m + 1) (Nat.succ_le_succ hm))
      exact ⟨u + 1, Nat.succ_le_succ hu_le,
        by rw [Function.iterate_succ_apply, hstep, hu_eq], fun
        | 0, _ => hsp 0 (Nat.zero_le _)
        | m + 1, hm => Function.iterate_succ_apply _ m _ ▸
            hstep ▸ hu_sp m (Nat.le_of_succ_le_succ hm)⟩

/-- Sequencing two oracle machines under `answerStep` preserves halting, final tapes/channels, and
any common per-step `FiniteConfigSpaceLe` bound across all steps. -/
private lemma answerStep_seq {k : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapePTM k Bool S₁ Unit) (M₂ : MultiTapePTM k Bool S₂ Unit)
    (ans : Unit × List Bool → List Bool) {S t₁ t₂ : ℕ}
    {cfg₁ cfg₁' : FiniteConfig k Bool S₁ Unit} {q₁ : S₁}
    {cfg₂' : FiniteConfig k Bool S₂ Unit}
    (hq₁ : cfg₁.tapes.state = some q₁)
    (h₁_eq : (M₁.answerStep ans)^[t₁] cfg₁ = cfg₁')
    (h₁_halt : cfg₁'.tapes.state = none)
    (h₁_sp : ∀ m ≤ t₁, FiniteConfigSpaceLe S ((M₁.answerStep ans)^[m] cfg₁))
    (h₂_eq : (M₂.answerStep ans)^[t₂]
      { cfg₁' with tapes := { cfg₁'.tapes with state := some M₂.initial } } = cfg₂')
    (h₂_halt : cfg₂'.tapes.state = none)
    (h₂_sp : ∀ m ≤ t₂, FiniteConfigSpaceLe S ((M₂.answerStep ans)^[m]
      { cfg₁' with tapes := { cfg₁'.tapes with state := some M₂.initial } })) :
    let cfg₀ : FiniteConfig k Bool (S₁ ⊕ S₂) Unit :=
      { cfg₁ with tapes := { cfg₁.tapes with state := some (.inl q₁) } }
    ((M₁.seq M₂).answerStep ans)^[t₁ + t₂] cfg₀ =
      { cfg₂' with tapes := { cfg₂'.tapes with state := none } } ∧
    ∀ m, FiniteConfigSpaceLe S (((M₁.seq M₂).answerStep ans)^[m] cfg₀) := by
  let cfg₂₀ : FiniteConfig k Bool S₂ Unit :=
    { cfg₁' with tapes := { cfg₁'.tapes with state := some M₂.initial } }
  obtain ⟨u, hu_le, hu_left, hu_sp⟩ := iterate_answerStep_of_leftAction M₁ (M₁.seq M₂) ans
    M₂.initial (fun _ _ _ _ => rfl) h₁_eq h₁_sp
  have hu_eq : ((M₁.seq M₂).answerStep ans)^[u] (handOverCfg M₂.initial cfg₁) =
      { cfg₂₀ with tapes := { cfg₂₀.tapes with state := cfg₂₀.tapes.state.map .inr } } := by
    simpa only [handOverCfg, cfg₂₀, h₁_halt, handOver, Option.elim_none, Option.map_some]
      using hu_left
  have htrR : ∀ q inp work a bit, (M₁.seq M₂).tr (.inr q) inp work a bit =
      MultiTapeMachine.Action.mapState .inr (M₂.tr q inp work a bit) := fun _ _ _ _ _ => rfl
  have htail (d : ℕ) : ((M₁.seq M₂).answerStep ans)^[d + u] (handOverCfg M₂.initial cfg₁) =
      { (M₂.answerStep ans)^[d] cfg₂₀ with
        tapes := { ((M₂.answerStep ans)^[d] cfg₂₀).tapes with
          state := ((M₂.answerStep ans)^[d] cfg₂₀).tapes.state.map .inr } } := by
    rw [Function.iterate_add_apply, hu_eq]
    exact iterate_answerStep_mapState M₂ (M₁.seq M₂) ans .inr htrR d cfg₂₀
  rw [← show handOverCfg M₂.initial cfg₁ =
      { cfg₁ with tapes := { cfg₁.tapes with state := some (.inl q₁) } } by
    simp only [handOverCfg, hq₁, handOver, Option.elim_some]]
  refine ⟨?_, fun m => ?_⟩
  · rw [show t₁ + t₂ = (t₁ - u + t₂) + u by omega, htail,
      M₂.iterate_answerStep_of_halted ans (h₂_eq ▸ h₂_halt) (Nat.le_add_left t₂ (t₁ - u)), h₂_eq]
    simp only [h₂_halt, Option.map_none]
  · by_cases hm : m ≤ u
    · exact hu_sp m hm
    · rw [show m = (m - u) + u by omega, Function.iterate_add_apply, hu_eq]
      exact finiteConfigSpaceLe_iterate_answerStep_mapState M₂ (M₁.seq M₂) ans .inr htrR
        h₂_eq h₂_halt h₂_sp (m - u)

/-- Two-state query micro-machine: drains the word on `qTape` into the oracle query buffer,
submits `.query ()`, and dispatches to `tmTrue` if the reply bit is `true` and `tmFalse`
otherwise. -/
private def queryAndBranch {k : ℕ} {ST SF : Type} (qTape : Fin k)
    (tmTrue : MultiTapePTM k Bool ST Unit) (tmFalse : MultiTapePTM k Bool SF Unit) :
    MultiTapePTM k Bool (Bool ⊕ ST ⊕ SF) Unit where
  initial := .inl false
  tr q inp work ans bit :=
    match q with
    | .inl false =>
      match work qTape with
      | some b =>
        .step
          { inputTape := 0
            workTapes := Function.update (fun _ => (none, 0)) qTape (some none, 1)
            output := none
            state := some (.inl false) }
          (fun _ => some b) (fun _ => 0)
      | none => .query () (.inl true)
    | .inl true =>
      match ans () with
      | some true =>
        .step (Turing.Action.idle (some (.inr (.inl tmTrue.initial))))
          (fun _ => none) (fun _ => 0)
      | _ =>
        .step (Turing.Action.idle (some (.inr (.inr tmFalse.initial))))
          (fun _ => none) (fun _ => 0)
    | .inr (.inl qT) =>
      MultiTapeMachine.Action.mapState (fun s => .inr (.inl s))
        (tmTrue.tr qT inp work ans bit)
    | .inr (.inr qF) =>
      MultiTapeMachine.Action.mapState (fun s => .inr (.inr s))
        (tmFalse.tr qF inp work ans bit)

/-- The first `j ≤ (ws qTape).length` steps of `queryAndBranch` drain the first `j` symbols of
`ws qTape` from `qTape` into the oracle query buffer. -/
private lemma answerStep_queryAndBranch_drain {k : ℕ} {ST SF : Type} (qTape : Fin k)
    (tmTrue : MultiTapePTM k Bool ST Unit) (tmFalse : MultiTapePTM k Bool SF Unit)
    (ans : Unit × List Bool → List Bool) {x : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {ans₀ : BiTape Bool} {j : ℕ} (hj : j ≤ (ws qTape).length) :
    let ch₀ : Unit → List Bool × BiTape Bool := fun _ => ([], ans₀)
    let cfg₀ :=
      wordsFiniteConfig x (some (queryAndBranch qTape tmTrue tmFalse).initial) ws out ch₀
    ((queryAndBranch qTape tmTrue tmFalse).answerStep ans)^[j] cfg₀ =
      wordsFiniteConfig x (some (.inl false)) (Function.update ws qTape ((ws qTape).drop j)) out
        (fun _ => ((ws qTape).take j, ans₀)) := by
  dsimp only
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.drop_zero, Function.update_eq_self,
      List.take_zero]
    rfl
  | succ j ih =>
    have hlt : j < (ws qTape).length := Nat.lt_of_succ_le hj
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    have hdrop : (ws qTape).drop j = (ws qTape)[j] :: (ws qTape).drop (j + 1) :=
      List.drop_eq_getElem_cons hlt
    have htake : (ws qTape).take j ++ [(ws qTape)[j]] = (ws qTape).take (j + 1) :=
      (List.take_succ_eq_append_getElem hlt).symm
    simp only [MultiTapePTM.answerStep, queryAndBranch, wordsFiniteConfig,
      FiniteCfg.workTapeSymbols, Function.update_self, hdrop, BiTape.head_mk₁, List.head?_cons,
      MultiTapeMachine.FiniteConfig.step, FiniteCfg.step, Turing.moveInputPos_zero,
      Option.toList_none, List.append_nil, Option.toList_some, htake]
    refine MultiTapeMachine.FiniteConfig.ext ?_ (funext fun _ => by simp [BiTape.step])
    refine FiniteCfg.ext rfl rfl HEq.rfl (funext fun i => ?_) rfl
    by_cases hi : i = qTape
    · subst hi
      simp only [Function.update_self]
      exact BiTape.moveRight_write_none_mk₁ (ws i)[j] ((ws i).drop (j + 1))
    · simp [Function.update_of_ne hi, BiTape.step]

/-- Exact execution and per-step space bound of `queryAndBranch` against `languageOracle A`. -/
private lemma answerStep_queryAndBranch {k : ℕ} {ST SF : Type} (qTape : Fin k)
    (tmTrue : MultiTapePTM k Bool ST Unit) (tmFalse : MultiTapePTM k Bool SF Unit)
    (A : Set (List Bool)) {x : List Bool} {ws ws' : Fin k → List Bool} {out : List Bool}
    {ans₀ : BiTape Bool} {tB S : ℕ}
    (hS_ws : ∀ i, max 1 (ws i).length ≤ S)
    (hS_q : (ws qTape).length ≤ S)
    (hS_ans : ans₀.spaceUsed ≤ S)
    (hS_one : 1 ≤ S)
    (hbranch : open Classical in
      let ch₁ : Unit → List Bool × BiTape Bool :=
        fun _ => ([], BiTape.mk₁ [decide (ws qTape ∈ A)])
      if decide (ws qTape ∈ A) = true then
        let cfgT := wordsFiniteConfig x (some tmTrue.initial) (Function.update ws qTape []) out ch₁
        (tmTrue.answerStep (languageOracle A))^[tB] cfgT =
          wordsFiniteConfig x none ws' out ch₁ ∧
        ∀ m ≤ tB, FiniteConfigSpaceLe S ((tmTrue.answerStep (languageOracle A))^[m] cfgT)
      else
        let cfgF := wordsFiniteConfig x (some tmFalse.initial) (Function.update ws qTape []) out ch₁
        (tmFalse.answerStep (languageOracle A))^[tB] cfgF =
          wordsFiniteConfig x none ws' out ch₁ ∧
        ∀ m ≤ tB, FiniteConfigSpaceLe S ((tmFalse.answerStep (languageOracle A))^[m] cfgF)) :
    open Classical in
    let ch₀ : Unit → List Bool × BiTape Bool := fun _ => ([], ans₀)
    let ch₁ : Unit → List Bool × BiTape Bool :=
      fun _ => ([], BiTape.mk₁ [decide (ws qTape ∈ A)])
    let cfg₀ := wordsFiniteConfig x (some (queryAndBranch qTape tmTrue tmFalse).initial) ws out ch₀
    let step := (queryAndBranch qTape tmTrue tmFalse).answerStep (languageOracle A)
    step^[(ws qTape).length + 2 + tB] cfg₀ = wordsFiniteConfig x none ws' out ch₁ ∧
    ∀ m, FiniteConfigSpaceLe S (step^[m] cfg₀) := by
  classical
  dsimp only
  set q := ws qTape
  set ws₀ := Function.update ws qTape []
  set ch₁ : Unit → List Bool × BiTape Bool := fun _ => ([], BiTape.mk₁ [decide (q ∈ A)])
  let M := queryAndBranch qTape tmTrue tmFalse
  let cfg₀ := wordsFiniteConfig x (some M.initial) ws out fun _ => ([], ans₀)
  let step := M.answerStep (languageOracle A)
  have hq_step : step^[q.length + 1] cfg₀ = wordsFiniteConfig x (some (.inl true)) ws₀ out ch₁ := by
    rw [Function.iterate_succ_apply', answerStep_queryAndBranch_drain qTape tmTrue tmFalse _ le_rfl]
    simp only [step, M, MultiTapePTM.answerStep, queryAndBranch, wordsFiniteConfig, ws₀, q,
      FiniteCfg.workTapeSymbols, Function.update_self, List.drop_length, List.take_length,
      BiTape.head_mk₁, List.head?_nil, MultiTapeMachine.FiniteConfig.receive,
      languageOracle_apply, ch₁]
    exact congrArg (MultiTapeMachine.FiniteConfig.mk _) (funext fun () => rfl)
  have hdisp_step : step^[q.length + 2] cfg₀ =
      wordsFiniteConfig x (some (if decide (q ∈ A) = true then
        .inr (.inl tmTrue.initial) else .inr (.inr tmFalse.initial))) ws₀ out ch₁ := by
    rw [Function.iterate_succ_apply', hq_step]
    cases hb : decide (q ∈ A) <;>
      simp [step, M, MultiTapePTM.answerStep, queryAndBranch, wordsFiniteConfig, ch₁,
        MultiTapeMachine.FiniteConfig.answerSymbols, MultiTapeMachine.FiniteConfig.step,
        FiniteCfg.step, Turing.Action.idle, BiTape.step, hb]
  have hws_sp (u : List Bool) (hu : u.length ≤ q.length) (i : Fin k) :
      (BiTape.mk₁ (Function.update ws qTape u i)).spaceUsed ≤ S :=
    if hi : i = qTape then by
      simpa only [hi, Function.update_self, BiTape.spaceUsed_mk₁] using
        max_le hS_one (hu.trans hS_q)
    else by simpa only [Function.update_of_ne hi, BiTape.spaceUsed_mk₁] using hS_ws i
  have hfinish {SB : Type} (tmB : MultiTapePTM k Bool SB Unit) (emb : SB → Bool ⊕ ST ⊕ SF)
      (htr : ∀ s inp work a bit, M.tr (emb s) inp work a bit =
        MultiTapeMachine.Action.mapState emb (tmB.tr s inp work a bit))
      (hdisp : step^[q.length + 2] cfg₀ = wordsFiniteConfig x (some (emb tmB.initial)) ws₀ out ch₁)
      (hB : let cfgB := wordsFiniteConfig x (some tmB.initial) ws₀ out ch₁
        (tmB.answerStep (languageOracle A))^[tB] cfgB = wordsFiniteConfig x none ws' out ch₁ ∧
        ∀ m ≤ tB, FiniteConfigSpaceLe S ((tmB.answerStep (languageOracle A))^[m] cfgB)) :
      step^[q.length + 2 + tB] cfg₀ = wordsFiniteConfig x none ws' out ch₁ ∧
      ∀ m, FiniteConfigSpaceLe S (step^[m] cfg₀) := by
    refine ⟨?_, fun m => ?_⟩
    · rw [Nat.add_comm, Function.iterate_add_apply, hdisp]
      exact (iterate_answerStep_mapState tmB M (languageOracle A) emb htr tB _).trans
        (congrArg (fun c =>
          { c with tapes := { c.tapes with state := c.tapes.state.map emb } }) hB.1)
    · by_cases hmL : m ≤ q.length
      · rw [answerStep_queryAndBranch_drain qTape tmTrue tmFalse (languageOracle A) hmL]
        exact ⟨hws_sp (q.drop m) ((List.length_drop ..).trans_le (Nat.sub_le _ _)),
          ((List.length_take_le m q).trans hmL).trans hS_q, hS_ans⟩
      · by_cases hm1 : m = q.length + 1
        · rw [hm1, hq_step]
          exact ⟨hws_sp [] (Nat.zero_le _), Nat.zero_le S,
            by simpa [wordsFiniteConfig, ch₁, BiTape.spaceUsed_mk₁] using hS_one⟩
        · rw [show m = (m - (q.length + 2)) + (q.length + 2) by omega,
            Function.iterate_add_apply, hdisp]
          exact finiteConfigSpaceLe_iterate_answerStep_mapState tmB M (languageOracle A)
            emb htr hB.1 rfl hB.2 _
  cases hb : decide (q ∈ A)
  · simp only [q, hb, Bool.false_eq_true, ↓reduceIte] at hbranch hdisp_step
    exact hfinish tmFalse (fun s => .inr (.inr s)) (fun _ _ _ _ _ => rfl) hdisp_step hbranch
  · simp only [q, hb, ↓reduceIte] at hbranch hdisp_step
    exact hfinish tmTrue (fun s => .inr (.inl s)) (fun _ _ _ _ _ => rfl) hdisp_step hbranch

/-- Repeating a round machine via `MultiTapeMachine.repeatUntilBlank` under `answerStep` keeps
space uniformly bounded across all rounds independently of the round count `r`. -/
private lemma answerStep_repeatUntilBlank {k : ℕ} {State : Type} (checkTape : Fin k)
    (body : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    {x : List Bool} {r S : ℕ}
    (ws : ℕ → Fin k → List Bool) (ch : ℕ → Unit → List Bool × BiTape Bool) (t : ℕ → ℕ)
    (hcont : ∀ j < r, ws (j + 1) checkTape ≠ [])
    (hstop : ws (r + 1) checkTape = [])
    (hround : ∀ j ≤ r,
      let cfg := wordsFiniteConfig x (some body.initial) (ws j) [] (ch j)
      (body.answerStep ans)^[t j] cfg = wordsFiniteConfig x none (ws (j + 1)) [] (ch (j + 1)) ∧
      ∀ m ≤ t j, FiniteConfigSpaceLe S ((body.answerStep ans)^[m] cfg)) :
    let loop : MultiTapePTM k Bool (State ⊕ Unit) Unit :=
      MultiTapeMachine.repeatUntilBlank checkTape body
    let cfg₀ := wordsFiniteConfig x (some loop.initial) (ws 0) [] (ch 0)
    (∃ T, (loop.answerStep ans)^[T] cfg₀ = wordsFiniteConfig x none (ws (r + 1)) [] (ch (r + 1))) ∧
    ∀ m, FiniteConfigSpaceLe S ((loop.answerStep ans)^[m] cfg₀) := by
  let loop : MultiTapePTM k Bool (State ⊕ Unit) Unit :=
    MultiTapeMachine.repeatUntilBlank checkTape body
  let step := loop.answerStep ans
  let startCfg (j : ℕ) := handOverCfg () (wordsFiniteConfig x (some body.initial) (ws j) [] (ch j))
  let endCfg (j : ℕ) : FiniteConfig k Bool (State ⊕ Unit) Unit :=
    wordsFiniteConfig x ((ws j checkTape).head?.map fun _ => .inl body.initial) (ws j) [] (ch j)
  have hsp_add {c₀ c₁} {T : ℕ} (hT : step^[T] c₀ = c₁)
      (hsp₀ : ∀ m ≤ T, FiniteConfigSpaceLe S (step^[m] c₀))
      (m : ℕ) (hsp₁ : ¬ m ≤ T → FiniteConfigSpaceLe S (step^[m - T] c₁)) :
      FiniteConfigSpaceLe S (step^[m] c₀) :=
    if hle : m ≤ T then hsp₀ m hle
    else by rw [show m = (m - T) + T by omega, Function.iterate_add_apply, hT]; exact hsp₁ hle
  have hround_step (j : ℕ) (hj : j ≤ r) :
      ∃ T, step^[T] (startCfg j) = endCfg (j + 1) ∧
        ∀ m ≤ T, FiniteConfigSpaceLe S (step^[m] (startCfg j)) := by
    obtain ⟨hfinal, hsp⟩ := hround j hj
    obtain ⟨u, -, hu, husp⟩ := iterate_answerStep_of_leftAction body loop ans ()
      (fun _ _ _ _ => rfl) hfinal hsp
    have hchk : step (handOverCfg () (wordsFiniteConfig x none (ws (j + 1)) [] (ch (j + 1)))) =
        endCfg (j + 1) := by
      have hpure {α : Type} (a : α) : (pure a : ReaderT Bool Id α) false = a := rfl
      simp only [step, loop, handOverCfg, endCfg, wordsFiniteConfig, MultiTapePTM.answerStep,
        MultiTapeMachine.repeatUntilBlank, MultiTapeMachine.RepeatUntilBlank.checkAction,
        FiniteCfg.workTapeSymbols, BiTape.head_mk₁, handOver, Option.elim_none, hpure,
        MultiTapeMachine.FiniteConfig.step, FiniteCfg.step, Turing.Action.idle,
        BiTape.step, Turing.moveInputPos_zero, Option.toList_none, List.append_nil]
    refine ⟨u + 1, by rw [Function.iterate_succ_apply', hu, hchk], fun m hm =>
      hsp_add hu husp m fun _ => ?_⟩
    rw [show m - u = 1 by omega, Function.iterate_one, hchk]
    exact (hfinal ▸ hsp (t j) le_rfl : FiniteConfigSpaceLe S
      (wordsFiniteConfig (State := State) x none (ws (j + 1)) [] (ch (j + 1))))
  have hseq (n : ℕ) (hn : n ≤ r) :
      ∃ T, step^[T] (startCfg 0) = endCfg (n + 1) ∧
        ∀ m ≤ T, FiniteConfigSpaceLe S (step^[m] (startCfg 0)) := by
    induction n with
    | zero => exact hround_step 0 (Nat.zero_le r)
    | succ n ih =>
      obtain ⟨T₁, hT₁, hsp₁⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨T₂, hT₂, hsp₂⟩ := hround_step (n + 1) hn
      obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil (hcont n hn)
      have hend : endCfg (n + 1) = startCfg (n + 1) := by
        simp only [endCfg, startCfg, handOverCfg, wordsFiniteConfig, hb, List.head?_cons,
          Option.map_some, handOver, Option.elim_some]
      exact ⟨T₁ + T₂, by rw [Nat.add_comm, Function.iterate_add_apply, hT₁, hend, hT₂],
        fun m hm => hsp_add hT₁ hsp₁ m fun _ => hend ▸ hsp₂ (m - T₁) (by omega)⟩
  obtain ⟨T, hT, hsp⟩ := hseq r le_rfl
  have hT' : step^[T] (startCfg 0) = wordsFiniteConfig x none (ws (r + 1)) [] (ch (r + 1)) := by
    simpa only [endCfg, hstop, List.head?_nil, Option.map_none] using hT
  exact ⟨⟨T, hT'⟩, fun m => hsp_add hT' hsp m fun _ =>
    (loop.iterate_answerStep_of_halted ans
      (cfg := wordsFiniteConfig x none (ws (r + 1)) [] (ch (r + 1))) (t := 0) rfl
      (Nat.zero_le _)).symm ▸ hT' ▸ hsp T le_rfl⟩

/-- Lifting the local polynomial-time operations of an oracle loop to the non-empty tagged state
encoding `encTagged encS`. -/
private lemma computableInPolyTime_encTagged {α σ : Type}
    {input : α ↪ List Bool} {encS : σ ↪ List Bool}
    {init : α → σ} {done : σ → Bool} {queryWord : σ → List Bool}
    {step : σ × Bool → σ} {extract : σ → List Bool}
    (hinit : ComputableInPolyTime init input encS)
    (hdone : ComputableInPolyTime done encS encBool)
    (hquery : ComputableInPolyTime queryWord encS encBits)
    (hstep : ComputableInPolyTime step (encProd encS encBool) encS)
    (hextract : ComputableInPolyTime extract encS encBits) :
    ComputableInPolyTime init input (encTagged encS) ∧
    ComputableInPolyTime (fun s => if done s then [] else queryWord s) (encTagged encS) encBits ∧
    ComputableInPolyTime (fun s => if done s then [] else encTagged encS (step (s, true)))
      (encTagged encS) encBits ∧
    ComputableInPolyTime (fun s => if done s then [] else encTagged encS (step (s, false)))
      (encTagged encS) encBits ∧
    ComputableInPolyTime extract (encTagged encS) encBits := by
  have hto : ComputableInPolyTime (fun s : σ => s) encS (encTagged encS) :=
    (ComputableInPolyTime.bitsAppend (.const [true])
      (ComputableInPolyTime.of_eq (f := encS) (encOut := encBits) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  have hfrom : ComputableInPolyTime (fun s : σ => s) (encTagged encS) encS :=
    (ComputableInPolyTime.bitsTail.comp
      (ComputableInPolyTime.of_eq (f := encTagged encS) (encOut := encBits) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  have htag : ComputableInPolyTime (encTagged encS) encS encBits := hto.encoding_comp
  have hbranch (b : Bool) :
      ComputableInPolyTime (fun s => if done s then [] else encTagged encS (step (s, b)))
        (encTagged encS) encBits :=
    (by polytime : ComputableInPolyTime
      (fun s => if done s then [] else encTagged encS (step (s, b))) encS encBits).comp hfrom
  exact ⟨hto.comp hinit,
    (by polytime : ComputableInPolyTime (fun s => if done s then [] else queryWord s)
      encS encBits).comp hfrom,
    hbranch true, hbranch false, hextract.comp hfrom⟩

/-! ### Compiled oracle loop phases -/

/-- One oracle-query round machine: prepare the current/next tapes, compute the query word,
query the oracle, and execute the matching step branch. -/
private noncomputable def oracleLoopRound {K : ℕ} {SQ ST SF : Type}
    (tmQuery : MultiTapeTM K Bool SQ) (tmStepT : MultiTapeTM K Bool ST)
    (tmStepF : MultiTapeTM K Bool SF) :=
  (ofDeterministic (Oracle := Unit) (IterateWhile.prepareRound (k := K) true)).seq
    ((ofDeterministic (Oracle := Unit) (tmQuery.onWords true)).seq
      (queryAndBranch (IterateWhile.nextTape K)
        (ofDeterministic (Oracle := Unit) (tmStepT.onWords true))
        (ofDeterministic (Oracle := Unit) (tmStepF.onWords true))))

/-- Epilogue oracle machine: extract the output word from the terminal tagged state on `curTape`,
move it to `curTape`, and emit it onto the output tape. -/
private noncomputable def oracleLoopEpilogue {K : ℕ} {SE : Type}
    (tmExtract : MultiTapeTM K Bool SE) :=
  (ofDeterministic (Oracle := Unit) (tmExtract.onWords true)).seq
    ((ofDeterministic (Oracle := Unit) (IterateWhile.prepareRound (k := K) true)).seq
      (ofDeterministic (Oracle := Unit) (emitWord (IterateWhile.emitEmb K) true)))

/-- Full five-phase oracle loop machine: initialize the tagged state on `nextTape`, iterate
`oracleLoopRound` until `nextTape` is blank, and run `oracleLoopEpilogue`. -/
private noncomputable def oracleLoopMachine {K : ℕ} {SI SQ ST SF SE : Type}
    (tmInit : MultiTapeTM K Bool SI) (tmQuery : MultiTapeTM K Bool SQ)
    (tmStepT : MultiTapeTM K Bool ST) (tmStepF : MultiTapeTM K Bool SF)
    (tmExtract : MultiTapeTM K Bool SE) :=
  (ofDeterministic (Oracle := Unit)
    (tmInit.outputToWord.extendTapes (Fin.castLEEmb (show K + 1 ≤ K + 1 + 2 by omega)))).seq
    ((MultiTapeMachine.repeatUntilBlank (IterateWhile.nextTape K)
        (oracleLoopRound tmQuery tmStepT tmStepF)).seq
      (oracleLoopEpilogue tmExtract))

private lemma length_iterateWhile_words_le {K M : ℕ} {u w : List Bool}
    (hu : u.length ≤ M) (hw : w.length ≤ M) (i) :
    (IterateWhile.words (k := K) u w i).length ≤ M := by
  by_cases h1 : i = IterateWhile.nextTape K
  · simpa only [h1, IterateWhile.words_next] using hw
  · by_cases h2 : i = IterateWhile.curTape K
    · simpa only [h2, IterateWhile.words_cur] using hu
    · simp only [IterateWhile.words, h1, h2, ne_eq, not_false_eq_true, Function.update_of_ne,
        List.length_nil, Nat.zero_le]

/-- One round of the compiled oracle loop machine advances `words vp (encTagged encS s)` to
`words (encTagged encS s) (if done s then [] else encTagged encS (oracleLoopStep ... s))` within
a space bound polynomial in `|vp|` and `|encS s|`. -/
private lemma answerStep_oracleLoop_round {σ : Type} {K : ℕ} {SQ ST SF : Type}
    {A : Set (List Bool)} {encS : σ ↪ List Bool}
    {done : σ → Bool} {queryWord : σ → List Bool} {step : σ × Bool → σ}
    (tmQuery : MultiTapeTM K Bool SQ) (tmStepTrue : MultiTapeTM K Bool ST)
    (tmStepFalse : MultiTapeTM K Bool SF)
    {c d : ℕ}
    (hQuery : ∀ s, tmQuery.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else queryWord s)
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepT : ∀ s, tmStepTrue.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, true)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepF : ∀ s, tmStepFalse.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, false)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (x vp : List Bool) (s : σ) (ans₀ : BiTape Bool) {L : ℕ}
    (hvp : vp.length ≤ L) (hs : (encTagged encS s).length ≤ L)
    (hnext : (if done s then [] else encTagged encS (oracleLoopStep A done queryWord step s)).length
      ≤ L)
    (hq : (if done s then [] else queryWord s).length ≤ c * (L + 1) ^ d)
    (hans : ans₀.spaceUsed ≤ 12 * c * (L + 1) ^ d + 26 * L + 12 * K + 120) :
    let round := oracleLoopRound tmQuery tmStepTrue tmStepFalse
    let v' := if done s then [] else encTagged encS (oracleLoopStep A done queryWord step s)
    let q := if done s then [] else queryWord s
    let S := 12 * c * (L + 1) ^ d + 26 * L + 12 * K + 120
    open Classical in
    let ch₀ : Unit → List Bool × BiTape Bool := fun _ => ([], ans₀)
    let ch₁ : Unit → List Bool × BiTape Bool := fun _ => ([], BiTape.mk₁ [decide (q ∈ A)])
    let cfg₀ := wordsFiniteConfig x (some round.initial)
      (IterateWhile.words vp (encTagged encS s)) [] ch₀
    ∃ t,
      (round.answerStep (languageOracle A))^[t] cfg₀ =
        wordsFiniteConfig x none (IterateWhile.words (encTagged encS s) v') [] ch₁ ∧
      ∀ m ≤ t, FiniteConfigSpaceLe S ((round.answerStep (languageOracle A))^[m] cfg₀) := by
  classical
  dsimp only [oracleLoopRound]
  let v := encTagged encS s
  let q := if done s then [] else queryWord s
  let v' := if done s then [] else encTagged encS (oracleLoopStep A done queryWord step s)
  let B := c * (L + 1) ^ d
  let S := 12 * c * (L + 1) ^ d + 26 * L + 12 * K + 120
  let ch₀ : Unit → List Bool × BiTape Bool := fun _ => ([], ans₀)
  let ch₁ : Unit → List Bool × BiTape Bool := fun _ => ([], BiTape.mk₁ [decide (q ∈ A)])
  have hS_def : S = 12 * B + 26 * L + 12 * K + 120 := by simp only [S, B, Nat.mul_assoc]
  have hs' : v.length ≤ L := hs
  have hnext' : v'.length ≤ L := hnext
  have hq' : q.length ≤ B := hq
  have hB_s : c * ((encTagged encS s).length + 1) ^ d ≤ B :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) d)
  have hB_v : c * (v.length + 1) ^ d ≤ B := hB_s
  have hch₀ : (ch₀ ()).1.length ≤ S ∧ (ch₀ ()).2.spaceUsed ≤ S := ⟨Nat.zero_le S, hans⟩
  have hch₁ : (ch₁ ()).1.length ≤ S ∧ (ch₁ ()).2.spaceUsed ≤ S :=
    ⟨Nat.zero_le S, by simp only [ch₁, BiTape.spaceUsed_mk₁, List.length_singleton]; omega⟩
  have hP1 := answerStep_ofDeterministic_words
    (IterateWhile.transformsTapes_prepareRound (k := K) true vp v) (languageOracle A) x rfl
    (length_iterateWhile_words_le hvp hs') hch₀ (by omega)
  have hP2 := answerStep_ofDeterministic_words
    (IterateWhile.transformsTapes_onWords_step true (hQuery s)) (languageOracle A) x rfl
    (length_iterateWhile_words_le hs' (Nat.zero_le L)) hch₀ (by omega)
  have hbranch_run {SB : Type} (tmB : MultiTapeTM K Bool SB)
      (hB : tmB.ComputesTidilyInTimeAndSpace v v'
        (c * (v.length + 1) ^ d) (c * (v.length + 1) ^ d)) :=
    answerStep_ofDeterministic_words
      (IterateWhile.transformsTapes_onWords_step true hB) (languageOracle A) x rfl
      (length_iterateWhile_words_le hs' (Nat.zero_le L)) hch₁ (by omega)
  have hv'_eq (b : Bool) (hb : decide (q ∈ A) = b) :
      v' = if done s then [] else encTagged encS (step (s, b)) := by
    by_cases hd : done s = true
    · simp only [v', hd, ↓reduceIte]
    · simp only [v', q, oracleLoopStep, hd, Bool.false_eq_true, ↓reduceIte] at hb ⊢; rw [hb]
  have hP3 := answerStep_queryAndBranch (IterateWhile.nextTape K)
    (ofDeterministic (Oracle := Unit) (tmStepTrue.onWords true))
    (ofDeterministic (Oracle := Unit) (tmStepFalse.onWords true))
    A (x := x) (ws := IterateWhile.words v q) (ws' := IterateWhile.words v v')
    (out := []) (ans₀ := ans₀) (tB := c * (v.length + 1) ^ d + v'.length + 6) (S := S)
    (fun i => max_le (by omega)
      (length_iterateWhile_words_le (hs.trans (by omega)) (hq.trans (by omega)) i))
    ((IterateWhile.words_next (k := K) v q).symm ▸ hq.trans (by omega)) hans (by omega) (by
      rw [IterateWhile.words_next, IterateWhile.update_words_next]
      split_ifs with hb
      · exact hbranch_run tmStepTrue (hv'_eq true hb ▸ hStepT s)
      · exact hbranch_run tmStepFalse (hv'_eq false (Bool.eq_false_iff.mpr hb) ▸ hStepF s))
  have hP23 := answerStep_seq _ _ (languageOracle A) rfl hP2.1 rfl hP2.2 hP3.1 rfl
    (fun m _ => hP3.2 m)
  have hP123 := answerStep_seq _ _ (languageOracle A) rfl hP1.1 rfl hP1.2 hP23.1 rfl
    (fun m _ => hP23.2 m)
  exact ⟨_, hP123.1.trans (by simp only [wordsFiniteConfig, IterateWhile.words_next, v, q, v']),
    fun m _ => hP123.2 m⟩

/-- Normalize and pad the five local polynomial-time operations of an oracle loop to a common
work-tape count `K` and a single polynomial bound `c * (u.length + 1) ^ d`. -/
private lemma exists_padded_oracleLoop_machines {α σ : Type}
    {input : α ↪ List Bool} {encS : σ ↪ List Bool}
    {init : α → σ} {done : σ → Bool} {queryWord : σ → List Bool}
    {step : σ × Bool → σ} {extract : σ → List Bool}
    (hinit : ComputableInPolyTime init input encS)
    (hdone : ComputableInPolyTime done encS encBool)
    (hquery : ComputableInPolyTime queryWord encS encBits)
    (hstep : ComputableInPolyTime step (encProd encS encBool) encS)
    (hextract : ComputableInPolyTime extract encS encBits) :
    ∃ (c d K : ℕ) (SI SQ ST SF SE : Type)
      (_ : Finite SI) (_ : Finite SQ) (_ : Finite ST) (_ : Finite SF) (_ : Finite SE)
      (tmInit : MultiTapeTM K Bool SI) (tmQuery : MultiTapeTM K Bool SQ)
      (tmStepT : MultiTapeTM K Bool ST) (tmStepF : MultiTapeTM K Bool SF)
      (tmExtract : MultiTapeTM K Bool SE),
      (∀ a, tmInit.ComputesTidilyInTimeAndSpace (input a) (encTagged encS (init a))
        (c * ((input a).length + 1) ^ d) (c * ((input a).length + 1) ^ d)) ∧
      (∀ s, tmQuery.ComputesTidilyInTimeAndSpace (encTagged encS s)
        (if done s then [] else queryWord s)
        (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d)) ∧
      (∀ s, tmStepT.ComputesTidilyInTimeAndSpace (encTagged encS s)
        (if done s then [] else encTagged encS (step (s, true)))
        (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d)) ∧
      (∀ s, tmStepF.ComputesTidilyInTimeAndSpace (encTagged encS s)
        (if done s then [] else encTagged encS (step (s, false)))
        (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d)) ∧
      (∀ s, tmExtract.ComputesTidilyInTimeAndSpace (encTagged encS s) (extract s)
        (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d)) := by
  obtain ⟨hi, hq, hst, hsf, he⟩ := computableInPolyTime_encTagged hinit hdone hquery hstep hextract
  obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.polyTime hi
  obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.polyTime hq
  obtain ⟨c₃, d₃, k₃, S₃, _, tm₃, h₃⟩ := Internal.NormalForm.polyTime hst
  obtain ⟨c₄, d₄, k₄, S₄, _, tm₄, h₄⟩ := Internal.NormalForm.polyTime hsf
  obtain ⟨c₅, d₅, k₅, S₅, _, tm₅, h₅⟩ := Internal.NormalForm.polyTime he
  let K := max (max k₁ k₂) (max (max k₃ k₄) k₅)
  let c₀ := max (max c₁ c₂) (max (max c₃ c₄) c₅)
  let c := c₀ + K
  let d := max (max d₁ d₂) (max (max d₃ d₄) d₅)
  have hpad {ki ci di : ℕ} {Si : Type} {tm : MultiTapeTM ki Bool Si} {u v : List Bool}
      (hk : ki ≤ K) (hc : ci ≤ c₀) (hd : di ≤ d)
      (h : tm.ComputesTidilyInTimeAndSpace u v (ci * (u.length + 1) ^ di)
        (ci * (u.length + 1) ^ di)) :
      (tm.extendTapes (Fin.castLEEmb hk)).ComputesTidilyInTimeAndSpace u v
        (c * (u.length + 1) ^ d) (c * (u.length + 1) ^ d) := by
    have hpow : 1 ≤ (u.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have hle : ci * (u.length + 1) ^ di ≤ c₀ * (u.length + 1) ^ d :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
    have hK : K - ki ≤ K * (u.length + 1) ^ d :=
      (Nat.sub_le K ki).trans (Nat.le_mul_of_pos_right K hpow)
    exact (h.extendTapes (Fin.castLEEmb hk)).mono
      (hle.trans (Nat.mul_le_mul_right _ (Nat.le_add_right c₀ K)))
      ((Nat.add_le_add hle hK).trans_eq (Nat.add_mul c₀ K _).symm)
  exact ⟨c, d, K, S₁, S₂, S₃, S₄, S₅, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    tm₁.extendTapes (Fin.castLEEmb (by omega)), tm₂.extendTapes (Fin.castLEEmb (by omega)),
    tm₃.extendTapes (Fin.castLEEmb (by omega)), tm₄.extendTapes (Fin.castLEEmb (by omega)),
    tm₅.extendTapes (Fin.castLEEmb (by omega)),
    fun a => hpad (by omega) (by omega) (by omega) (h₁ a),
    fun s => hpad (by omega) (by omega) (by omega) (h₂ s),
    fun s => hpad (by omega) (by omega) (by omega) (h₃ s),
    fun s => hpad (by omega) (by omega) (by omega) (h₄ s),
    fun s => hpad (by omega) (by omega) (by omega) (h₅ s)⟩

/-- Epilogue execution: starting from `words v []`, `oracleLoopEpilogue tmExtract` computes `out`
onto the output tape while staying within `FiniteConfigSpaceLe (22 * P + 26 * L + 12 * K + 120)`
at every step. -/
private lemma answerStep_oracleLoop_epilogue {K : ℕ} {SE : Type}
    (tmExtract : MultiTapeTM K Bool SE) (A : Set (List Bool))
    {c d L : ℕ} {x v out : List Bool} {ch : Unit → List Bool × BiTape Bool}
    (hExtract : tmExtract.ComputesTidilyInTimeAndSpace v out
      (c * (v.length + 1) ^ d) (c * (v.length + 1) ^ d))
    (hv : v.length ≤ L)
    (hch : (ch ()).1.length ≤ 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120 ∧
      (ch ()).2.spaceUsed ≤ 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120) :
    let epilogue := oracleLoopEpilogue tmExtract
    let S := 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120
    let cfg₀ := wordsFiniteConfig x (some epilogue.initial) (IterateWhile.words v []) [] ch
    ∃ t,
      (epilogue.answerStep (languageOracle A))^[t] cfg₀ =
        wordsFiniteConfig x none (IterateWhile.words out []) out ch ∧
      ∀ m, FiniteConfigSpaceLe S ((epilogue.answerStep (languageOracle A))^[m] cfg₀) := by
  dsimp only [oracleLoopEpilogue]
  let P := c * (L + 1) ^ d
  have hP_v : c * (v.length + 1) ^ d ≤ P :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) d)
  have hout : out.length ≤ P := hExtract.length_output_le.trans hP_v
  have hP3 := answerStep_ofDeterministic_words
    (IterateWhile.transformsTapes_onWords_step true hExtract) (languageOracle A) x rfl
    (length_iterateWhile_words_le hv (Nat.zero_le L)) hch (by omega)
  have hP4 := answerStep_ofDeterministic_words
    (IterateWhile.transformsTapes_prepareRound (k := K) true v out) (languageOracle A) x rfl
    (length_iterateWhile_words_le (hv.trans (le_max_left L P)) (hout.trans (le_max_right L P)))
    hch (by omega)
  have hP5 := answerStep_ofDeterministic_words
    (IterateWhile.transformsTapes_emit (k := K) true out) (languageOracle A) x rfl
    (length_iterateWhile_words_le hout (Nat.zero_le P)) hch (by omega)
  have hP45 := answerStep_seq _ _ (languageOracle A) rfl hP4.1 rfl hP4.2 hP5.1 rfl hP5.2
  have hP345 := answerStep_seq _ _ (languageOracle A) rfl hP3.1 rfl hP3.2 hP45.1 rfl
    (fun m _ => hP45.2 m)
  exact ⟨_, hP345.1, hP345.2⟩

/-- Loop execution: iterating the oracle-query round machine via `repeatUntilBlank` from the
initial tagged state `words [] (encTagged encS (init a))` halts at the minimal terminal state
`st r` with `words (encTagged encS (st r)) []` and stays within `FiniteConfigSpaceLe S`. -/
private lemma answerStep_oracleLoop_loop {α σ : Type} {c d K : ℕ} {SQ ST SF : Type}
    {A : Set (List Bool)} {encS : σ ↪ List Bool}
    {init : α → σ} {done : σ → Bool} {queryWord : σ → List Bool} {step : σ × Bool → σ}
    (tmQuery : MultiTapeTM K Bool SQ) (tmStepT : MultiTapeTM K Bool ST)
    (tmStepF : MultiTapeTM K Bool SF)
    (hQuery : ∀ s, tmQuery.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else queryWord s)
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepT : ∀ s, tmStepT.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, true)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepF : ∀ s, tmStepF.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, false)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (x : List Bool) (a : α) {L T : ℕ}
    (hT_done : done ((oracleLoopStep A done queryWord step)^[T] (init a)) = true)
    (hT_tag : ∀ t ≤ T, (encTagged encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length
      ≤ L) :
    let loop : MultiTapePTM (K + 1 + 2) Bool _ Unit :=
      MultiTapeMachine.repeatUntilBlank (IterateWhile.nextTape K)
        (oracleLoopRound tmQuery tmStepT tmStepF)
    let S := 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120
    let cfg₀ := wordsFiniteConfig x (some loop.initial)
      (IterateWhile.words [] (encTagged encS (init a))) [] (fun _ => ([], BiTape.nil))
    ∃ (t : ℕ) (ch₁ : Unit → List Bool × BiTape Bool),
      (ch₁ ()).1.length ≤ S ∧ (ch₁ ()).2.spaceUsed ≤ S ∧
      (loop.answerStep (languageOracle A))^[t] cfg₀ =
        wordsFiniteConfig x none
          (IterateWhile.words (encTagged encS ((oracleLoopStep A done queryWord step)^[T] (init a)))
            []) [] ch₁ ∧
      ∀ m, FiniteConfigSpaceLe S ((loop.answerStep (languageOracle A))^[m] cfg₀) := by
  classical
  dsimp only
  let fstep := oracleLoopStep A done queryWord step
  let round := oracleLoopRound tmQuery tmStepT tmStepF
  let st (j : ℕ) : σ := fstep^[j] (init a)
  let S_r := 12 * c * (L + 1) ^ d + 26 * L + 12 * K + 120
  have hS_r_le : S_r ≤ 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120 := by
    simp only [S_r, Nat.mul_assoc]; omega
  have hex : ∃ j, done (st j) = true := ⟨T, hT_done⟩
  let r := Nat.find hex
  have hr_le : r ≤ T := Nat.find_min' hex hT_done
  have hr_done : done (st r) = true := Nat.find_spec hex
  have hr_not (j : ℕ) (hj : j < r) : done (st j) = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hex hj)
  have hst_T : st T = st r := by
    rw [show T = (T - r) + r by omega, show st ((T - r) + r) = fstep^[T - r] (st r) from
      Function.iterate_add_apply fstep (T - r) r (init a)]
    exact Function.iterate_fixed (by simp only [fstep, oracleLoopStep, hr_done, ↓reduceIte]) _
  let prev : ℕ → List Bool | 0 => [] | j + 1 => encTagged encS (st j)
  let nxt : ℕ → List Bool
    | 0 => encTagged encS (init a)
    | j + 1 => if done (st j) then [] else encTagged encS (st (j + 1))
  let ws (j : ℕ) := IterateWhile.words (k := K) (prev j) (nxt j)
  let ansWord : ℕ → List Bool
    | 0 => []
    | j + 1 => [decide ((if done (st j) then [] else queryWord (st j)) ∈ A)]
  let ch (j : ℕ) : Unit → List Bool × BiTape Bool := fun _ => ([], BiTape.mk₁ (ansWord j))
  have hnxt_eq {j : ℕ} (hj : j ≤ r) : nxt j = encTagged encS (st j) := by
    cases j with
    | zero => rfl
    | succ j => simp only [nxt, hr_not j hj, Bool.false_eq_true, ↓reduceIte]
  have hch_ans (j : ℕ) : (BiTape.mk₁ (ansWord j)).spaceUsed ≤ S_r := by
    cases j <;>
      simp only [ansWord, BiTape.spaceUsed_mk₁, List.length_nil, List.length_singleton] <;> omega
  have hround_ex (j : ℕ) (hj : j ≤ r) :
      ∃ t, (round.answerStep (languageOracle A))^[t]
        (wordsFiniteConfig x (some round.initial) (ws j) [] (ch j)) =
          wordsFiniteConfig x none (ws (j + 1)) [] (ch (j + 1)) ∧
        ∀ m ≤ t, FiniteConfigSpaceLe S_r ((round.answerStep (languageOracle A))^[m]
          (wordsFiniteConfig x (some round.initial) (ws j) [] (ch j))) := by
    have hvp : (prev j).length ≤ L := by
      cases j with
      | zero => exact Nat.zero_le L
      | succ j => exact hT_tag j ((Nat.le_of_lt hj).trans hr_le)
    have hst_succ : st (j + 1) = fstep (st j) := Function.iterate_succ_apply' fstep j (init a)
    have hnext : (if done (st j) then [] else encTagged encS (fstep (st j))).length ≤ L := by
      by_cases hd : done (st j) = true
      · simp only [hd, ↓reduceIte, List.length_nil, Nat.zero_le]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, ← hst_succ]
        exact hT_tag (j + 1) ((lt_of_le_of_ne hj fun heq => hd (heq ▸ hr_done)).trans_le hr_le)
    have hq_len : (if done (st j) then [] else queryWord (st j)).length ≤ c * (L + 1) ^ d :=
      (hQuery (st j)).length_output_le.trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hT_tag j (hj.trans hr_le)) 1) d))
    obtain ⟨t, ht_eq, ht_sp⟩ := answerStep_oracleLoop_round tmQuery tmStepT tmStepF hQuery hStepT
      hStepF x (prev j) (st j) (BiTape.mk₁ (ansWord j)) hvp (hT_tag j (hj.trans hr_le)) hnext
      hq_len (hch_ans j)
    have hws_j : ws j = IterateWhile.words (prev j) (encTagged encS (st j)) :=
      congrArg (IterateWhile.words (prev j)) (hnxt_eq hj)
    have hws_succ : ws (j + 1) = IterateWhile.words (encTagged encS (st j))
        (if done (st j) then [] else encTagged encS (fstep (st j))) := by
      simp only [ws, prev, nxt, hst_succ]
    exact ⟨t, by rw [hws_j, hws_succ]; exact ht_eq, fun m hm => hws_j.symm ▸ ht_sp m hm⟩
  have hP2 := answerStep_repeatUntilBlank (IterateWhile.nextTape K) round (languageOracle A)
    (r := r) ws ch (fun j => if hj : j ≤ r then (hround_ex j hj).choose else 0)
    (fun j hj => by
      simp only [ws, IterateWhile.words_next, nxt, hr_not j hj, Bool.false_eq_true, ↓reduceIte,
        encTagged, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [ws, IterateWhile.words_next, nxt, hr_done, ↓reduceIte])
    (fun j hj => by simpa only [dite_eq_left hj] using (hround_ex j hj).choose_spec)
  obtain ⟨T₂, hP2_eq⟩ := hP2.1
  have hws_end : ws (r + 1) = IterateWhile.words (encTagged encS (st T)) [] := by
    simp only [ws, prev, nxt, hr_done, ↓reduceIte, hst_T]
  exact ⟨T₂, ch (r + 1), Nat.zero_le _, (hch_ans (r + 1)).trans hS_r_le, hws_end ▸ hP2_eq,
    fun m => (hP2.2 m).mono hS_r_le⟩

/-- Pointwise execution of `oracleLoopMachine` on one input `a`: halts with output `output (f a)`
of length at most `S` while keeping every work tape, query buffer, and answer tape within `S`
along the entire run. -/
private lemma answerStep_oracleLoop_exec {α β σ : Type} {c d K : ℕ} {SI SQ ST SF SE : Type}
    {A : Set (List Bool)} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β}
    {init : α → σ} {done : σ → Bool} {queryWord : σ → List Bool}
    {step : σ × Bool → σ} {extract : σ → List Bool}
    (tmInit : MultiTapeTM K Bool SI) (tmQuery : MultiTapeTM K Bool SQ)
    (tmStepT : MultiTapeTM K Bool ST) (tmStepF : MultiTapeTM K Bool SF)
    (tmExtract : MultiTapeTM K Bool SE)
    (hInit : ∀ a, tmInit.ComputesTidilyInTimeAndSpace (input a) (encTagged encS (init a))
      (c * ((input a).length + 1) ^ d) (c * ((input a).length + 1) ^ d))
    (hQuery : ∀ s, tmQuery.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else queryWord s)
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepT : ∀ s, tmStepT.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, true)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hStepF : ∀ s, tmStepF.ComputesTidilyInTimeAndSpace (encTagged encS s)
      (if done s then [] else encTagged encS (step (s, false)))
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (hExtract : ∀ s, tmExtract.ComputesTidilyInTimeAndSpace (encTagged encS s) (extract s)
      (c * ((encTagged encS s).length + 1) ^ d) (c * ((encTagged encS s).length + 1) ^ d))
    (a : α) {B T : ℕ}
    (hT_done : done ((oracleLoopStep A done queryWord step)^[T] (init a)) = true)
    (hT_ext : extract ((oracleLoopStep A done queryWord step)^[T] (init a)) = output (f a))
    (hT_len : ∀ t ≤ T, (encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length ≤ B) :
    let M := oracleLoopMachine tmInit tmQuery tmStepT tmStepF tmExtract
    let L := max (input a).length (B + 1)
    let S := 22 * (c * (L + 1) ^ d) + 26 * L + 12 * K + 120
    (∃ N,
      ((M.answerStep (languageOracle A))^[N]
        (FiniteConfig.init M.initial (input a))).tapes.state = none ∧
      ((M.answerStep (languageOracle A))^[N]
        (FiniteConfig.init M.initial (input a))).tapes.output = output (f a)) ∧
    (output (f a)).length ≤ S ∧
    ∀ m, FiniteConfigSpaceLe S
      ((M.answerStep (languageOracle A))^[m] (FiniteConfig.init M.initial (input a))) := by
  dsimp only [oracleLoopMachine]
  let L := max (input a).length (B + 1)
  let P := c * (L + 1) ^ d
  let S := 22 * P + 26 * L + 12 * K + 120
  have hT_tag (t : ℕ) (ht : t ≤ T) :
      (encTagged encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length ≤ L := by
    have h1 := hT_len t ht
    have hlen : (encTagged encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length =
        (encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length + 1 := List.length_cons
    omega
  have hnil_sp : (BiTape.nil : BiTape Bool).spaceUsed ≤ S := by
    have : (BiTape.nil : BiTape Bool).spaceUsed = 1 := by
      simpa [BiTape.mk₁] using BiTape.spaceUsed_mk₁ ([] : List Bool)
    omega
  have hP_in : c * ((input a).length + 1) ^ d ≤ P :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left _ _) 1) d)
  have h0 : (encTagged encS (init a)).length ≤ L := hT_tag 0 (Nat.zero_le T)
  have hP1 := answerStep_ofDeterministic_words
    ((hInit a).outputToWord_onTape (e := Fin.castLEEmb (show K + 1 ≤ K + 1 + 2 by omega))
      (V := IterateWhile.nextTape K) (Fin.ext (by simp [IterateWhile.nextTape])))
    (languageOracle A) (input a) (ws := fun _ => []) (ch := fun _ => ([], BiTape.nil))
    ⟨rfl, rfl⟩ (fun _ => Nat.zero_le 0) ⟨Nat.zero_le S, hnil_sp⟩ (by omega)
  obtain ⟨T₂, ch₁, hch₁_q, hch₁_a, hP2_eq, hP2_sp⟩ := answerStep_oracleLoop_loop tmQuery tmStepT
    tmStepF hQuery hStepT hStepF (input a) a hT_done hT_tag
  obtain ⟨T₃, hP3_eq, hP3_sp⟩ := answerStep_oracleLoop_epilogue tmExtract A
    (hT_ext ▸ hExtract ((oracleLoopStep A done queryWord step)^[T] (init a)))
    (hT_tag T le_rfl) ⟨hch₁_q, hch₁_a⟩
  have hP23 := answerStep_seq _ _ (languageOracle A) rfl hP2_eq rfl
    (fun m _ => hP2_sp m) hP3_eq rfl (fun m _ => hP3_sp m)
  have hP123 := answerStep_seq _ _ (languageOracle A) rfl
    (by simpa only [← IterateWhile.words_nil_cur] using hP1.1) rfl hP1.2
    hP23.1 rfl (fun m _ => hP23.2 m)
  have hout_le : (output (f a)).length ≤ S := by
    have h := (hT_ext ▸ hExtract
      ((oracleLoopStep A done queryWord step)^[T] (init a))).length_output_le.trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (hT_tag T le_rfl) 1) d))
    omega
  exact ⟨⟨_, congrArg (fun c => c.tapes.state) hP123.1,
    congrArg (fun c => c.tapes.output) hP123.1⟩, hout_le, hP123.2⟩

/-! ### Public oracle-loop compiler -/

public section

/-- **Deterministic-step polynomial-space oracle loop compiler.** A function `f : α → β` whose
encoded output `output (f a)` is produced by iterating a deterministic state machine
`(init, done, queryWord, step, extract)` with unrelativized polynomial-time local operations and
polynomially bounded encoded states along each run belongs to
`ComputableInPolySpaceWithOracle A f input output`. -/
theorem ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop {α β σ : Type}
    {A : Set (List Bool)} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β}
    {init : α → σ} {done : σ → Bool} {queryWord : σ → List Bool}
    {step : σ × Bool → σ} {extract : σ → List Bool} {B : α → ℕ}
    (hinit : ComputableInPolyTime init input encS)
    (hdone : ComputableInPolyTime done encS encBool)
    (hquery : ComputableInPolyTime queryWord encS encBits)
    (hstep : ComputableInPolyTime step (encProd encS encBool) encS)
    (hextract : ComputableInPolyTime extract encS encBits)
    (hB : PolyBounded (fun a => (input a).length) B)
    (hrun : ∀ a, ∃ T,
      done ((oracleLoopStep A done queryWord step)^[T] (init a)) = true ∧
      extract ((oracleLoopStep A done queryWord step)^[T] (init a)) = output (f a) ∧
      ∀ t ≤ T, (encS ((oracleLoopStep A done queryWord step)^[t] (init a))).length ≤ B a) :
    ComputableInPolySpaceWithOracle A f input output := by
  obtain ⟨c, d, K, SI, SQ, ST, SF, SE, _, _, _, _, _,
    tmInit, tmQuery, tmStepT, tmStepF, tmExtract,
    hInit, hQuery, hStepT, hStepF, hExtract⟩ :=
    exists_padded_oracleLoop_machines hinit hdone hquery hstep hextract
  let L : α → ℕ := fun a => max (input a).length (B a + 1)
  let S : α → ℕ := fun a => 22 * (c * (L a + 1) ^ d) + 26 * L a + 12 * K + 120
  refine ⟨K + 1 + 2, _, inferInstance,
    oracleLoopMachine tmInit tmQuery tmStepT tmStepF tmExtract, S, by growth_poly, fun a => ?_⟩
  obtain ⟨T, hT_done, hT_ext, hT_len⟩ := hrun a
  exact answerStep_oracleLoop_exec tmInit tmQuery tmStepT tmStepF tmExtract
    hInit hQuery hStepT hStepF hExtract a hT_done hT_ext hT_len

end

end Cslib.Complexity
