/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.CompiledVisit

/-!
# Native replay loop, trace correspondence, and root startup composition

Wraps `compiledReplayVisit` in `repeatWhile (replayLoopGuard _)`, relates successful native
occurrence traces to online proof-tree transcripts, proves `compiledReplayLoop_correct`, and
composes the loop with `startReplayStack` in `startReplayStack_seq_correct`.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-! ### Loop guard, halting clock, and workspace bound -/

/-- Continue depth-first replay while the pending stack is nonempty and the status tape
still records success. Rejection stops the loop even when frames remain on the stack. -/
def replayLoopGuard (tapes : GateVisitTapes k) (_ : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  (work tapes.status == some true) && top.isSome

/-- The loop guard accepts precisely when the status tape holds `some true` and the stack is
nonempty. -/
private theorem replayLoopGuard_test_eq_true {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) :
    Loop.test (replayLoopGuard tapes) cfg = true ↔
      cfg.tapes.workTapeSymbols tapes.status = some true ∧ cfg.stack ≠ [] := by
  unfold Loop.test replayLoopGuard
  cases h : cfg.stack <;> simp [AuxPDA.Cfg.topSym, h]

section LoopBounds

variable {State : Type} (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
  (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
  (hready : ∀ cfg pending, ready cfg pending →
    cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)

include hready in
/-- A replay loop with a verified per-visit clock is bounded by the total unfolding bound of its
initial pending stack. -/
private theorem replayLoop_haltsWithin (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (visitClock : ℕ)
    (hbody : ∀ cfg g pending, ready cfg (g :: pending) →
      body.HaltsWithin visitClock (Loop.enter body cfg))
    (hvisit : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨
          ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
            some next ∧ ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (hcfg : ready cfg pending) :
    (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (C.pendingVisitBound pending * (visitClock + 1) + 1) (Loop.check cfg) := by
  classical
  let recover := Function.invFun (pendingGateBits (N := N))
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    c.tapes.workTapeSymbols tapes.status ≠ some true ∨ ready c (recover c.stack)
  let rank (c : AuxPDA.Cfg k Bool Bool State input) :=
    if c.tapes.workTapeSymbols tapes.status = some true then
      C.pendingVisitBound (recover c.stack) else 0
  have hrecover c stack (hr : ready c stack) : recover c.stack = stack :=
    (hready c stack hr).1 ▸ Function.leftInverse_invFun pendingGateBits_injective stack
  have hrank c stack (hr : ready c stack) : rank c = C.pendingVisitBound stack := by
    simp only [rank, (hready c stack hr).2, ite_true, hrecover c stack hr]
  have hnonempty c (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g rest, ready c (g :: rest) :=
    let ⟨hf, hs⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    hv.elim (fun he => (he hf).elim) fun hv =>
      match h : recover c.stack with
      | [] => (hs (hready c [] (h ▸ hv)).1).elim
      | g :: rest => ⟨g, rest, h ▸ hv⟩
  rw [← hrank cfg pending hcfg]
  exact Loop.haltsWithin_of_rank body (replayLoopGuard tapes) valid rank visitClock
    (fun c hc ht =>
      let ⟨g, rest, hr⟩ := hnonempty c hc ht
      hbody c g rest hr)
    (fun c hc ht indices out hrun hout =>
      let ⟨g, rest, hr⟩ := hnonempty c hc ht
      (hrank c (g :: rest) hr).symm ▸ (hvisit c g rest hr indices out hrun hout).elim
        (fun stop => ⟨Or.inl stop, by simpa only [rank, stop, ite_false] using
          C.pendingVisitBound_pos_cons g rest⟩)
        (fun ⟨_, next, hstep, hn⟩ => ⟨Or.inr ((hrecover out next hn).symm ▸ hn),
          (hrank out next hn).symm ▸ C.pendingVisitBound_lt_of_replayGate hstep⟩))
    cfg (Or.inr ((hrecover cfg pending hcfg).symm ▸ hcfg))

include hready in
/-- A common symmetric work-head bound for the visits bounds the space of the whole replay. -/
private theorem replayLoop_space_le (radius : ℕ)
    (hentry : ∀ cfg pending, ready cfg pending → ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hprefix : ∀ cfg g pending, ready cfg (g :: pending) →
      HeadBound body (Loop.enter body cfg) radius)
    (hnext : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨ ∃ next, ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (hcfg : ready cfg pending)
    (p : (body.repeatWhile (replayLoopGuard tapes)).toAuxPDA.RunPath input)
    (hhead : p.head = Loop.check cfg) : p.space ≤ k * (2 * radius + 1) := by
  let cells : Fin k → Finset ℤ := fun _ => Finset.Icc (-(radius : ℤ)) (radius : ℤ)
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    (∃ pending, ready c pending) ∨
      (c.tapes.workTapeSymbols tapes.status ≠ some true ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  have hactive c (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g pending, ready c (g :: pending) :=
    let ⟨hflag, hstack⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    hv.elim (fun ⟨pending, hr⟩ => match pending with
      | [] => (hstack (hready c [] hr).1).elim | g :: rest => ⟨g, rest, hr⟩)
      (fun ⟨hreject, _⟩ => (hreject hflag).elim)
  have hcard : (Finset.Icc (-(radius : ℤ)) (radius : ℤ)).card = 2 * radius + 1 := by
    rw [Int.card_Icc]
    omega
  simpa [cells, hcard, Nat.mul_comm] using Loop.space_le_of_invariant body (replayLoopGuard tapes)
    valid cells
    (fun c hv i => Finset.mem_Icc.mpr (abs_le.mp
      (hv.elim (fun ⟨p, hr⟩ => hentry c p hr i) (fun ⟨_, hr⟩ => hr i))))
    (fun c hv ht indices out hr i => let ⟨g, rest, hg⟩ := hactive c hv ht
      Finset.mem_Icc.mpr (abs_le.mp (hprefix c g rest hg indices out hr i)))
    (fun c hv ht indices out hr hh => let ⟨g, rest, hg⟩ := hactive c hv ht
      (hnext c g rest hg indices out hr hh).elim
        (fun hn => Or.inr ⟨hn, hprefix c g rest hg indices out hr⟩) Or.inl)
    cfg (Or.inl ⟨pending, hcfg⟩) p hhead

end LoopBounds

/-! ### Exact trace decomposition between online replay and native loop -/

section ReplayTrace

variable {State : Type} {body : CountingAuxPDA k Bool Bool State} {tapes : GateVisitTapes k}
  {C : LayeredSemiUnboundedCircuit (Fin N)} [DecidableRel C.orChild] {w : Fin N → ℕ}
  {ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop}

/-- Inductive decomposition of a successful native loop trace into online gate visits. -/
private inductive NativeReplayTrace (body : CountingAuxPDA k Bool Bool State)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop) :
    AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → List (Option (Fin N)) → List ℕ →
      AuxPDA.Cfg k Bool Bool State input → ℕ → Prop
  | done {cfg weight} (h : ready cfg [] weight) :
      NativeReplayTrace body C w ready cfg [] weight [] [0] cfg weight
  | visit {cfg mid final g pending next weight total choice rest before after}
      (h : ready cfg (g :: pending) weight)
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next)
      (hrun : body.runBranch (Loop.enter body cfg) before = some mid) (hh : mid.Halted)
      (tail : NativeReplayTrace body C w ready mid next (weight + w g) rest after final total) :
      NativeReplayTrace body C w ready cfg (g :: pending) weight (choice :: rest)
        (0 :: (before ++ after)) final total

variable
  (hready : ∀ cfg pending weight, ready cfg pending weight →
    cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
  (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
        out.Halted ∧ ready out next (weight + w g))
  (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
    body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
    out.tapes.workTapeSymbols tapes.status = some true →
      ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
        some next ∧ ready out next (weight + w g))
  (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
    ∀ before other mid mid',
      body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
      ready mid next (weight + w g) →
      body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
      ready mid' next (weight + w g) → other = before)

include hvisit in
private theorem NativeReplayTrace.of_online {cfg pending visits fuel weight total}
    (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total := by
  induction fuel generalizing cfg pending visits weight with
  | zero =>
    cases pending <;> cases visits <;> simp only [replayOnlineFrom, Option.some.injEq,
      reduceCtorEq] at htrace
    exact ⟨[0], cfg, htrace ▸ .done hcfg⟩
  | succ fuel ih =>
    cases pending with
    | nil =>
      cases visits <;> simp only [replayOnlineFrom, Option.some.injEq, reduceCtorEq] at htrace
      exact ⟨[0], cfg, htrace ▸ .done hcfg⟩
    | cons g pending =>
      obtain ⟨choice, rest, next, rfl, hstep, htail⟩ := replayOnlineFrom_cons_some w htrace
      obtain ⟨before, mid, hr, hh, hmid⟩ := hvisit cfg g pending weight choice next hcfg hstep
      obtain ⟨after, final, h⟩ := ih hmid htail
      exact ⟨0 :: (before ++ after), final, .visit hcfg hstep hr hh h⟩

include hready in
private theorem NativeReplayTrace.runBranch {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
    (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices =
      some (Loop.finish final) ∧ ready final [] total := by
  induction h with
  | @done cfg weight h =>
    exact ⟨Loop.runBranch_done body (replayLoopGuard tapes) cfg (Bool.eq_false_iff.mpr fun ht =>
      ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight h).1), h⟩
  | @visit cfg mid final g pending next weight total choice rest before after h _ hr hh _ ih =>
    obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight h
    exact ⟨(Loop.runBranch_iteration body (replayLoopGuard tapes)
      ((replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩) hr hh after).trans ih.1,
      ih.2⟩

include hready hsound in
private theorem NativeReplayTrace.of_success {cfg pending weight indices out}
    (hcfg : ready cfg pending weight)
    (hr : (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hflag : out.tapes.workTapeSymbols tapes.status = some true) :
    ∃ visits final total, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total ∧ Loop.finish final = out := by
  generalize hn : indices.length = n
  induction n using Nat.strong_induction_on generalizing cfg pending weight indices with
  | ind n ih =>
    cases pending with
    | nil =>
      obtain ⟨rfl, hf⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
        cfg out hh indices (Bool.eq_false_iff.mpr fun ht =>
          ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight hcfg).1)).mp hr
      exact ⟨[], cfg, weight, .done hcfg, hf.symm⟩
    | cons g pending =>
      obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight hcfg
      obtain ⟨before, ⟨mid, after, rfl, hfirst, hhalt, hrest⟩, _⟩ :=
        (Loop.runBranch_eq_some_iff_of_test_true body (replayLoopGuard tapes) cfg out hh indices
          ((replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩)).mp hr
      have hm : mid.tapes.workTapeSymbols tapes.status = some true := by
        by_contra hbad
        obtain ⟨_, he⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
          mid out hh after (Bool.eq_false_iff.mpr fun ht =>
            hbad ((replayLoopGuard_test_eq_true tapes mid).mp ht).1)).mp hrest
        rw [he] at hflag
        exact hbad hflag
      obtain ⟨choice, next, hstep, hnext⟩ := hsound cfg g pending weight hcfg before mid
        hfirst hhalt hm
      obtain ⟨visits, final, total, htail, he⟩ := ih after.length
        (by
          simp only [List.length_cons, List.length_append] at hn
          omega)
        hnext hrest rfl
      exact ⟨choice :: visits, final, total, .visit hcfg hstep hfirst hhalt htail, he⟩

private theorem NativeReplayTrace.online {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    {fuel : ℕ} (hbound : C.pendingVisitBound pending ≤ fuel) :
    C.replayOnlineFrom w fuel pending visits weight = some total := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @visit _ _ _ g pending _ _ _ _ _ _ _ _ hstep _ _ _ ih =>
    cases fuel with
    | zero => exact ((C.pendingVisitBound_pos_cons g pending).not_ge hbound).elim
    | succ fuel =>
      simp only [replayOnlineFrom, hstep]
      exact ih (Nat.lt_succ_iff.mp ((C.pendingVisitBound_lt_of_replayGate hstep).trans_le hbound))

include hunique in
private theorem NativeReplayTrace.trace_eq
    {cfg pending weight visits indices other final final' total total'}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    (h' : NativeReplayTrace body C w ready cfg pending weight visits other final' total') :
    other = indices := by
  have beginReady {cfg pending weight visits indices final total}
      (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
      ready cfg pending weight := by cases h <;> assumption
  induction h generalizing other final' total' with
  | done =>
    cases h'
    rfl
  | @visit cfg mid _ g pending next weight _ choice _ before _ hc hs hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ next' _ _ _ _ before' _ _ hs' hr' hh' tail' =>
      obtain rfl := Option.some.inj (hs.symm.trans hs')
      obtain rfl := hunique cfg g pending weight choice next hc hs before before' mid mid'
        hr hh (beginReady tail) hr' hh' (beginReady tail')
      obtain rfl := Option.some.inj (hr'.symm.trans hr)
      rw [ih tail']

include hready hvisit hsound hunique in
/-- Sound and complete per-visit certificates transfer both existence and uniqueness of
online transcripts at `target` to successful native traces returning `target`. -/
private theorem replayLoop_reports_iff_and_unique
    (readTotal : AuxPDA.Cfg k Bool Bool (Option State) input → ℕ)
    (hread : ∀ cfg weight, ready cfg [] weight → readTotal (Loop.finish cfg) = weight)
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight target : ℕ}
    (hcfg : ready cfg pending weight) :
    let reports (indices : List ℕ) :=
      ∃ out, (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices =
        some out ∧ out.Halted ∧ out.tapes.workTapeSymbols tapes.status = some true ∧
        readTotal out = target
    ((∃ visits, C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits weight =
        some target) ↔ ∃ indices, reports indices) ∧
      ((∃! visits, C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits weight =
        some target) → ∃! indices, reports indices) := by
  let M := body.repeatWhile (replayLoopGuard tapes)
  have hof visits (hv : C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits weight =
      some target) : ∃ indices final,
      NativeReplayTrace body C w ready cfg pending weight visits indices final target ∧
      M.runBranch (Loop.check cfg) indices = some (Loop.finish final) ∧ ready final [] target :=
    let ⟨indices, final, htr⟩ := NativeReplayTrace.of_online hvisit hcfg hv
    let ⟨hr, hf⟩ := htr.runBranch hready
    ⟨indices, final, htr, hr, hf⟩
  have hto indices out (hr : M.runBranch (Loop.check cfg) indices = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols tapes.status = some true) (ht : readTotal out = target) :
      ∃ visits final,
        NativeReplayTrace body C w ready cfg pending weight visits indices final target ∧
        C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits weight = some target := by
    obtain ⟨visits, final, total, htr, he⟩ :=
      NativeReplayTrace.of_success hready hsound hcfg hr hh hf
    have hw := hread final total (htr.runBranch hready).2
    rw [he, ht] at hw
    exact ⟨visits, final, hw ▸ htr, hw ▸ htr.online le_rfl⟩
  exact ⟨⟨fun ⟨visits, hv⟩ => let ⟨indices, final, _, hr, hf⟩ := hof visits hv
      ⟨indices, Loop.finish final, hr, rfl, (hready final [] target hf).2, hread final target hf⟩,
    fun ⟨indices, out, hr, hh, hf, ht⟩ => let ⟨visits, _, _, hv⟩ := hto indices out hr hh hf ht
      ⟨visits, hv⟩⟩,
    fun ⟨visits, hv, hu⟩ => let ⟨indices, final, htr, hr, hf⟩ := hof visits hv
      ⟨indices, ⟨Loop.finish final, hr, rfl, (hready final [] target hf).2, hread final target hf⟩,
        fun other ⟨out, hr', hh', hf', ht'⟩ =>
          let ⟨visits', _, htr', hv'⟩ := hto other out hr' hh' hf' ht'
          htr.trace_eq hunique (hu visits' hv' ▸ htr')⟩⟩

end ReplayTrace

/-! ### Compiled loop correctness and root-startup composition -/

open MultiTapeTM in
/-- The native loop preserves the replay potential, runs within the common visit bounds,
and realizes the proof-tree weights from a single root. A unique minimum-weight tree
gives a unique successful native trace at its weight. -/
theorem compiledReplayLoop_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (seed : List Bool) (w : Fin count → ℕ) (weightBound potential width : ℕ)
    (hweightBound : ∀ g, w g ≤ weightBound)
    (hwidth : ∀ n ≤ potential, (encReplayWeightState ⟨seed, n⟩).length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ∀ g n, n ≤ potential → n + w g ≤ potential →
      ReplayBufferedQuery weightTM input
        (encProd encBits encBits (finWord g, encReplayWeightState ⟨seed, n⟩))
        (encReplayWeightState ⟨seed, n + w g⟩) clockW spaceW)
    (hkind : ∀ g, ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ g (guess : List Bool), guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (pending : List (Fin count)) (initialWeight : ℕ)
    (hcfg : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg pending ⟨seed, initialWeight⟩)
    (hpotential : initialWeight + C.pendingVisitBound pending * weightBound ≤ potential) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let start := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let loop := body.repeatWhile (replayLoopGuard layout.gate)
    let overhead := replayVisitOverhead kw ki ko count width
    let visitClock := clockW + clockI + clockO + overhead
    let radius := spaceW + spaceI + spaceO + overhead + 1
    let clock := C.pendingVisitBound pending * (visitClock + 1) + 1
    let success := replayReports layout width loop (Loop.check start)
    loop.HaltsWithin clock (Loop.check start) ∧
      (∀ p : loop.toAuxPDA.RunPath input, p.head = Loop.check start →
        p.space ≤ replayWorkTapes kw ki ko * (2 * radius + 1)) ∧
      (∀ indices out, loop.runBranch (Loop.check start) indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin count))
          ⟨seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ target,
        (∃ p : ProofTree C root, p.weight w = target) ↔ ∃ indices, success target indices) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ p : ProofTree C root,
        IsMinOn (ProofTree.weight w) Set.univ p →
        (∀ q : ProofTree C root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
        ∃! indices, success (p.weight w) indices) := by
  intro layout body start loop overhead visitClock radius clock success
  let ready := (fun {S : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
    fun (c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) p n =>
      ReplayVisitReady layout c p ⟨seed, n⟩ ∧
        n + C.pendingVisitBound p * weightBound ≤ potential) body
  have hstart : ready start pending initialWeight := ⟨hcfg.withState _, hpotential⟩
  have hready c p n (h : ready c p n) := And.intro h.1.stack_eq h.1.success
  have hread c n (h : ready c [] n) : replayReadTotal layout width (Loop.finish c) = n :=
    replayReadTotal_of_weightWord layout width (Loop.finish c) ⟨seed, n⟩ h.1.weight_word
      (hwidth n (by
        have := h.2
        omega))
  have hvisit c g p n (h : ready c (g :: p) n) :
      body.HaltsWithin visitClock (Loop.enter body c) ∧ HeadBound body (Loop.enter body c) radius ∧
      ReplayVisitCorrect layout body (Loop.enter body c) C g p ⟨seed, n + w g⟩ := by
    have hn : n ≤ potential := by
      have := h.2
      omega
    have hw : n + w g ≤ potential := by
      have := Nat.mul_le_mul_right weightBound (C.pendingVisitBound_pos_cons g p)
      have := hweightBound g
      have := h.2
      omega
    obtain ⟨ht, hp, hc⟩ := compiledReplayVisit_correct weightTM kindTM orTM C g p
      ⟨seed, n⟩ ⟨seed, n + w g⟩ clockW spaceW clockI spaceI clockO spaceO
      ⟨c.tapes.withState (some ()), c.stack⟩ (hwidth n hn) (hwidth (n + w g) hw)
      (hweight g n hn hw) (hkind g) (hor g) (h.1.withState _) rfl
    exact ⟨ht, hp.mono (Nat.le_succ _), hc⟩
  have hpot {g p n choice next} (h : n + C.pendingVisitBound (g :: p) * weightBound ≤ potential)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :=
    (C.replayWeightPotential_le_of_replayGate hs n (w g) weightBound (hweightBound g)).trans h
  have hsound c g p n (h : ready c (g :: p) n) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next ∧
        ready out next (n + w g) :=
    let ⟨choice, next, hs, hv⟩ := (hvisit c g p n h).2.2.sound indices out hr hh hf
    ⟨choice, next, hs, hv, hpot h.2 hs⟩
  have hcomplete c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      ∃! indices, ∃ out, body.runBranch (Loop.enter body c) indices = some out ∧
        out.Halted ∧ ready out next (n + w g) :=
    let ⟨indices, ⟨out, hr, hh, hv⟩, hu⟩ := (hvisit c g p n h).2.2.complete choice next hs
    ⟨indices, ⟨out, hr, hh, hv, hpot h.2 hs⟩,
      fun other ⟨e, hr', hh', hv'⟩ => hu other ⟨e, hr', hh', hv'.1⟩⟩
  have hstep c g p (h : ∃ n, ready c (g :: p) n) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      out.tapes.workTapeSymbols layout.gate.status ≠ some true ∨
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
          some next ∧ ∃ n, ready out next n :=
    if hf : out.tapes.workTapeSymbols layout.gate.status = some true then
      let ⟨n, hn⟩ := h
      let ⟨choice, next, hs, hv⟩ := hsound c g p n hn indices out hr hh hf
      Or.inr ⟨choice, next, hs, n + w g, hv⟩
    else Or.inl hf
  have hrep target := replayLoop_reports_iff_and_unique (tapes := layout.gate)
    hready (fun c g p n choice next h hs => (hcomplete c g p n choice next h hs).exists) hsound
    (fun c g p n choice next h hs _ _ mid mid' hb hh hm ho hh' hm' =>
      (hcomplete c g p n choice next h hs).unique ⟨mid', ho, hh', hm'⟩ ⟨mid, hb, hh, hm⟩)
    (replayReadTotal layout width) hread (target := target) hstart
  exact ⟨replayLoop_haltsWithin body layout.gate (fun c p => ∃ n, ready c p n)
      (fun c p ⟨n, hn⟩ => hready c p n hn) C visitClock (fun c g p ⟨n, hn⟩ => (hvisit c g p n hn).1)
      hstep start pending ⟨initialWeight, hstart⟩,
    fun path hhead => replayLoop_space_le body layout.gate (fun c p => ∃ n, ready c p n)
      (fun c p ⟨n, hn⟩ => hready c p n hn) radius
      (fun _ _ ⟨_, hn⟩ i =>
        (compiledReplayLayout_ready_head_bound hn.1 i).trans
          (Int.ofNat_le.mpr (Nat.le_add_left 1 _)))
      (fun c g p ⟨n, hn⟩ => (hvisit c g p n hn).2.1)
      (fun c g p h indices out hr hh =>
        (hstep c g p h indices out hr hh).imp_right fun ⟨_, next, _, hv⟩ => ⟨next, hv⟩)
      start pending ⟨initialWeight, hstart⟩ path hhead,
    fun indices out hr hh hf => by
      obtain ⟨_, final, total, htrace, he⟩ :=
        NativeReplayTrace.of_success hready hsound hstart hr hh hf
      have hfinal := (htrace.runBranch hready).2
      rw [← he, hread final total hfinal]
      exact ⟨hfinal.1.withState _, (Nat.le_add_right _ _).trans hfinal.2⟩,
    fun root hroot hzero target =>
      (show (∃ visits, C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits
          initialWeight = some target) ↔ ∃ p : ProofTree C root, p.weight w = target by
        simpa only [hroot, hzero] using
          C.exists_replayOnlineFrom_singleton_iff w root target).symm.trans (hrep target).1,
    fun root hroot hzero p hp hu => (hrep (p.weight w)).2
      (by simpa only [hroot, hzero] using p.existsUnique_online_min w hp hu)⟩

open MultiTapeTM in
/-- Push the root from its prepared word before replay. This deterministic prefix preserves
each successful trace of the loop and adds only the cost of pushing and rewinding the word. -/
theorem startReplayStack_seq_correct {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ)
    (loop : CountingAuxPDA k Bool Bool State)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse)
    (hentry : ∀ i, |cfg.tapes.workTapePos i| ≤ 1)
    (clock space potential : ℕ) :
    let prep := startReplayStack layout.gate.frame
    let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let middle : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    let loopEntry := Sequential.start loop middle
    let prepClock := 2 * N.size + 3
    let whole := prep.seq loop
    let start := Sequential.left loop first
    loop.HaltsWithin clock loopEntry →
    (∀ p : loop.toAuxPDA.RunPath input, p.head = loopEntry → p.space ≤ space) →
    (∀ indices out, loop.runBranch loopEntry indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) →
    ∃ before, whole.HaltsWithin (prepClock + clock) start ∧
      (∀ p : whole.toAuxPDA.RunPath input, p.head = start →
        p.space ≤ k * (2 * max (1 + prepClock) (1 + space) + 1)) ∧
      (∀ indices out, whole.runBranch start indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      ∀ target indices, replayReports layout width whole start target indices ↔
        ∃ after, indices = before ++ after ∧ replayReports layout width loop loopEntry target after
    := by
  intro prep first middle loopEntry prepClock whole start hclock hspace hready
  obtain ⟨hc, ⟨before, hrun, _⟩, _⟩ :=
    startReplayStack_runBranch layout cfg root weight ready hstate hframe
  change prep.runBranch first before = some middle at hrun
  change prep.HaltsWithin prepClock first at hc
  have hdet := startReplayStack_actions_length_le_one (input := input) layout.gate.frame
  have hprefix {js out} := det_runBranch_eq prep hdet hrun rfl (t' := js) (out' := out)
  have hloopPos : HeadBound loop loopEntry (1 + space) := fun indices out hr i => by
    have := loop.abs_workTapePos_sub_le_of_space_le hspace hr i
    have : |loopEntry.tapes.workTapePos i| ≤ 1 := hentry i
    have htri := abs_add_le (out.tapes.workTapePos i - loopEntry.tapes.workTapePos i)
      (loopEntry.tapes.workTapePos i)
    rw [sub_add_cancel] at htri
    push_cast
    omega
  have hsplit indices out (hr : whole.runBranch start indices = some out) (hh : out.Halted) :
      ∃ after final, indices = before ++ after ∧ loop.runBranch loopEntry after = some final ∧
        final.Halted ∧ Sequential.right final = out := by
    obtain ⟨_, _, after, final, heq, hb, hm, ha, hf, hout⟩ :=
      Sequential.exists_runBranch_split prep loop hr hh
    obtain ⟨rfl, rfl⟩ := hprefix hb hm
    exact ⟨after, final, heq, ha, hf, hout.symm⟩
  exact ⟨before,
    Sequential.haltsWithin_left prep loop hc fun _ _ hr hh => (hprefix hr hh).2 ▸ hclock,
    fun path hhead => whole.space_le_of_runBranch_headRadius path (fun _ => 0)
      (max (1 + prepClock) (1 + space)) fun indices out hr i => by
        simpa only [sub_zero] using Sequential.abs_workTapePos_le_of_deterministic_first prep loop
          hdet hrun rfl (hc.length_le hrun) hentry hloopPos (hhead ▸ hr) i,
    fun indices out hr hh hf => by
      obtain ⟨after, final, _, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
      have h := hready after final hrun hhalt hf
      rw [show replayReadTotal layout width (Sequential.right final) =
        replayReadTotal layout width final from replayReadTotal_mapState _ _ _ _]
      exact ⟨h.1.withState _, h.2⟩,
    fun target indices =>
      ⟨fun ⟨out, hr, hh, hflag, htotal⟩ => by
         obtain ⟨after, final, heq, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
         exact ⟨after, heq, final, hrun, hhalt, hflag,
           (replayReadTotal_mapState layout width final _).symm.trans htotal⟩,
       fun ⟨after, heq, final, hr, hh, hf, ht⟩ =>
         ⟨Sequential.right final, heq ▸ Sequential.runBranch_append prep loop hrun rfl hr,
          Option.map_eq_none_iff.mpr hh, hf,
          (replayReadTotal_mapState layout width final _).trans ht⟩⟩⟩

/-- Transfer existence and uniqueness of reported traces across a fixed prefix bijection. -/
theorem replayReports_transfer_prefix {P Q : ℕ → List ℕ → Prop} {before : List ℕ}
    (h : ∀ target indices, P target indices ↔ ∃ after, indices = before ++ after ∧ Q target after) :
    (∀ target, (∃ indices, Q target indices) ↔ ∃ indices, P target indices) ∧
      (∀ target, (∃! indices, Q target indices) → ∃! indices, P target indices) := by
  refine ⟨fun target => ⟨fun ⟨i, hi⟩ => ⟨before ++ i, (h target _).mpr ⟨i, rfl, hi⟩⟩,
      fun ⟨i, hi⟩ =>
        let ⟨r, _, hr⟩ := (h target i).mp hi
        ⟨r, hr⟩⟩,
    fun target ⟨i, hi, hu⟩ => ⟨before ++ i, (h target _).mpr ⟨i, rfl, hi⟩, fun other ho =>
      let ⟨r, he, hr⟩ := (h target other).mp ho
      he ▸ congrArg (before ++ ·) (hu r hr)⟩⟩

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
