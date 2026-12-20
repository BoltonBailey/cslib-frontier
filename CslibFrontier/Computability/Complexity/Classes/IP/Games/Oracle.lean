/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.IP.Games.PolyRounds

import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle-model `IP[k]` and polynomial-round equivalence

See `CslibFrontier.Computability.Complexity.Classes.IP.Games.PolyRounds` for the mapped
source citations to [GoldwasserSipser1986] (GS1986).

Every oracle-PPT interactive proof verifier making at most `q(n)` queries can be simulated by a
game-tree private-coin verifier with `2 * q(n)` alternating moves, and conversely every dynamic
`IP[2 * q(n)]` game verifier is realized by a strict oracle-PPT verifier making at most `q(n)`
queries:

* `Cslib.Complexity.IPQueryBounded` and `Cslib.Complexity.IPPolyQueryBounded`: oracle-PPT `IP`
  with constant or input-length-dependent query budgets.
* `Cslib.Complexity.IPQueryBounded_eq_IPk` and `Cslib.Complexity.IPQueryBounded_eq_IPk_odd`:
  `IPQueryBounded enc q = IPk enc (2 * q) = IPk enc (2 * q + 1)`.
* `Cslib.Complexity.IPQueryBounded_zero` and `Cslib.Complexity.IPk_zero_eq_BPP`: zero-query
  interactive proofs and zero-round private-coin games coincide with `BPP`.
* `Cslib.Complexity.IPQueryBounded_eq_AM`: for every `1 ≤ q`, `IPQueryBounded enc q = AM enc`
  [Goldwasser and Sipser][GoldwasserSipser1986], [Babai and Moran][BabaiMoran1988].
* `Cslib.Complexity.IPPolyQueryBounded_eq_IPPolyRounds`,
  `Cslib.Complexity.IPPolyQueryBounded_subset_AMPolyRounds`, and
  `Cslib.Complexity.IP_subset_AMPolyRounds`: `IPPolyQueryBounded enc q = IPPolyRounds enc (2 * q ·)`
  and `IP ⊆ AM[poly]`, carrying Goldwasser–Sipser without round collapse to the full oracle model
  [Arora and Barak][AroraBarak09], [Arora and Barak (2007 draft)][AroraBarak07].

## Main definitions

* `Cslib.Complexity.IPQueryBounded`: oracle-PPT `IP` verifiers with a constant query budget `q`.
* `Cslib.Complexity.IPPolyQueryBounded`: oracle-PPT `IP` verifiers with input-length query budget
  `q : ℕ → ℕ`.

## Main results

* `Cslib.Complexity.IPk_zero_eq_BPP`, `Cslib.Complexity.IPQueryBounded_zero`: `IP[0] = BPP` and
  `IPQueryBounded enc 0 = BPP`.
* `Cslib.Complexity.IPQueryBounded_eq_IPk`, `Cslib.Complexity.IPQueryBounded_eq_IPk_odd`:
  equivalence between `q`-query oracle-PPT verifiers and `2 * q` (or `2 * q + 1`) alternating
  moves.
* `Cslib.Complexity.IPQueryBounded_eq_AM`: for `1 ≤ q`, `IPQueryBounded enc q = AM enc`.
* `Cslib.Complexity.IPPolyQueryBounded_eq_IPPolyRounds`: `IPPolyQueryBounded enc q` equals
  `IPPolyRounds enc (fun n => 2 * q n)` whenever `q` is computable in polynomial time.
* `Cslib.Complexity.IPPolyQueryBounded_subset_AMPolyRounds` and
  `Cslib.Complexity.IP_subset_AMPolyRounds`: `IPPolyQueryBounded enc q ⊆ AMPolyRounds enc`
  `(fun n => 2 * q n + 2)` and every `A ∈ IP enc` lies in `AMPolyRounds enc k`.

## References

* [S. Goldwasser, S. Micali, C. Rackoff, *The knowledge complexity of interactive proof
  systems*][GoldwasserMicaliRackoff1989]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [L. Babai, S. Moran, *Arthur-Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07] (locators unverified)
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Probability Turing.MultiTapeTM

variable {α : Type}

/-- Problems decided by strict oracle-PPT interactive proof verifiers making at most
`q (enc a).length` queries to the prover on each instance `a`. -/
@[expose] def IPPolyQueryBounded (enc : α ↪ List Bool) (q : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ verifier : α → FunctionOracleComp Unit Bool,
    IsOraclePPTOn enc encBool verifier ∧
      (∀ a, (verifier a).IsQueryBounded (q (enc a).length)) ∧
      IsInteractiveProof verifier A (2 / 3) (1 / 3)}

/-- Problems decided by strict oracle-PPT interactive proof verifiers making at most `q` queries to
the prover on every instance. -/
abbrev IPQueryBounded (enc : α ↪ List Bool) (q : ℕ) : Set (Set α) :=
  IPPolyQueryBounded enc (fun _ => q)

/-- Polynomial-query oracle-PPT interactive proofs are in `IP`. -/
theorem IPPolyQueryBounded_subset_IP (enc : α ↪ List Bool) (q : ℕ → ℕ) :
    IPPolyQueryBounded enc q ⊆ IP enc :=
  fun _ ⟨verifier, hV, _, hproof⟩ => ⟨verifier, hV, hproof⟩

/-- Every problem in `IP` admits a polynomial query budget. -/
theorem IP_subset_exists_IPPolyQueryBounded {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ IP enc) :
    ∃ c d : ℕ, A ∈ IPPolyQueryBounded enc (fun n => c * (n + 1) ^ d) :=
  let ⟨verifier, hV, hproof, c, d, hbounds⟩ := exists_queryBounds_of_mem_IP hA
  ⟨c, d, verifier, hV, fun a => (hbounds a).1, hproof⟩

/-! ### `IP[0] = BPP` -/

/-- Zero-round private-coin games coincide with `BPP`. -/
theorem IPk_zero_eq_BPP (enc : α ↪ List Bool) : IPk enc 0 = BPP enc := by
  have hbest (dec : α × List Bool × List Bool → Bool) (p : Polynomial ℕ) (msg) (a : α) :
      IPGame.countAt enc [] p msg dec a =
        acceptCount (fun x => dec (x.1, x.2, [])) a (p.eval (enc a).length) := by
    simp [IPGame.countAt, GameShape.evalShape, IPGame.bestCount, GameShape.evalNat,
      GameShape.eval, IPGame.acceptedCoins, IPGame.agrees, acceptCount]
  ext A
  refine ⟨fun ⟨G, ρ, msg, dec, hG, _, hdec, hA⟩ => ?_, fun ⟨p, V, hV, hA⟩ => ?_⟩
  · obtain rfl : G = [] := List.map_eq_nil_iff.1 hG
    refine ⟨ρ, fun x => dec (x.1, x.2, []),
      hdec.comp ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.snd _ _).prod (.const []))), fun a => ?_⟩
    exact ⟨(hbest dec .. ▸ hA a).1,
      fun ha => boundedErrorAt_false_iff.2 ((hbest dec .. ▸ hA a).2 ha)⟩
  · refine ⟨[], p, fun _ => [], fun x => V (x.1, x.2.1), rfl, .const [],
      hV.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst'),
      fun a => ?_⟩
    rw [hbest (fun x => V (x.1, x.2.1))]
    exact ⟨(hA a).1, fun h => boundedErrorAt_false_iff.1 ((hA a).2 h)⟩

/-! ### Bounded history extraction and polynomial-time helpers -/

/-- State for extracting interaction history from a transcript. -/
private structure ExtractState where
  /-- Remaining transcript to parse. -/
  rem : List Bool
  /-- Accumulated interaction history so far. -/
  hist : Interaction.History
  /-- Whether parsing is still successful. -/
  ok : Bool
  deriving Repr, DecidableEq

/-- Encoding for `ExtractState`. -/
private enc_structure encExtractState : ExtractState where
  rem : encBits, hist : Interaction.encHistory, ok : encBool

/-- State for simulating the interactive protocol. -/
private structure SimState where
  /-- The current round number. -/
  round : ℕ
  /-- The interaction transcript so far. -/
  transcript : List Bool
  deriving Repr, DecidableEq

/-- Encoding for `SimState`. -/
private enc_structure encSimState : SimState where
  round : encUnary, transcript : encBits


/-- One step of decoding a transcript prefix into a `History`. Stops (`ok := false`) once a
chunk starts with `false` or fewer than `2 * t + 3` bits remain. -/
private def extractStep (t : ℕ) (st : ExtractState) : ExtractState :=
  let ⟨rem, hist, ok⟩ := st
  if ok && decide (2 * t + 3 ≤ rem.length) && rem.getD 0 false then
    let m := Interaction.decodeWord ((rem.take (t + 2)).drop 1)
    let y := Interaction.decodeWord ((rem.drop (t + 2)).take (t + 1))
    ⟨rem.drop (2 * t + 3), hist ++ [(m, y)], true⟩
  else
    ⟨rem, hist, false⟩

/-- Decode a transcript prefix into a query-reply `History`, halting at the first padded round
whose verifier tag bit is `false`. -/
private def extractHistory (t : ℕ) (p : List Bool) : Interaction.History :=
  ((List.replicate p.length false).foldl (fun st _ => extractStep t st)
    (ExtractState.mk p [] true)).hist

private theorem computableInPolyTime_extractHistory {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ℕ} {p : γ → List Bool}
    (ht : ComputableInPolyTime t encIn encUnary)
    (hp : ComputableInPolyTime p encIn encBits) :
    ComputableInPolyTime (fun x => extractHistory (t x) (p x))
      encIn Interaction.encHistory := by
  have hdec := Interaction.computableInPolyTime_decodeWord
  have hspec := ComputableInPolyTime.foldlWith_spec
    (encP := encUnary) (encB := encExtractState) (encA := encBool) (encL := encBits)
    (par := t) (list := fun x => List.replicate (p x).length false)
    (init := fun x => ExtractState.mk (p x) ([] : Interaction.History) true)
    (step := fun t' st _ => extractStep t' st)
    ht (by polytime) (by polytime) (by polytime [extractStep])
    (fun x _ st => 6 * st.rem.length + (Interaction.encHistory st.hist).length ≤
      6 * (p x).length + 1)
    (fun _ => by simp [Interaction.encHistory, encList_nil])
    (fun x _ ⟨rem, hist, ok⟩ _ _ hs => by
      dsimp only [extractStep]
      split_ifs with hif
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
        enc_len [Interaction.encHistory, encList_append, List.append_nil, Interaction.decodeWord,
          List.length_drop, List.length_take] at *
      · exact hs)
    (((PolyBounded.const 12).mul hp.polyBounded_length).add (.const 6))
    (fun x _ st _ hs => by enc_len [encExtractState_apply, encExtractStateFields] at *)
  exact encExtractState_hist_polyTime hspec.1

private theorem foldl_extractStep_false (t : ℕ) : ∀ (k : ℕ) (rem : List Bool)
    (hist : Interaction.History),
    ((List.replicate k false).foldl (fun st _ => extractStep t st) ⟨rem, hist, false⟩).hist = hist
  | 0, _, _ => rfl
  | k + 1, rem, hist => foldl_extractStep_false t k rem hist

private theorem foldl_extractStep_nil (t : ℕ) : ∀ (k : ℕ) (hist : Interaction.History),
    ((List.replicate k false).foldl (fun st _ => extractStep t st) ⟨[], hist, true⟩).hist = hist
  | 0, _ => rfl
  | k + 1, hist => by
    simpa only [List.replicate_succ, List.foldl_cons,
      show extractStep t ⟨[], hist, true⟩ = ⟨[], hist, false⟩ by simp [extractStep]] using
      foldl_extractStep_false t k [] hist

private theorem foldl_extractStep_append (t k : ℕ) (v w rest : List Bool)
    (hist : Interaction.History)
    (hv : v.length = t + 2) (hw : w.length = t + 1) (hk : 1 ≤ k) :
    ((List.replicate k false).foldl (fun st _ => extractStep t st)
      ⟨v ++ w ++ rest, hist, true⟩).hist =
      if v.headD false then
        ((List.replicate (k - 1) false).foldl (fun st _ => extractStep t st)
          ⟨rest, hist ++ [(Interaction.decodeWord (v.drop 1), Interaction.decodeWord w)],
            true⟩).hist
      else hist := by
  cases k with
  | zero => omega
  | succ k' =>
    have hhead : (v ++ w ++ rest).getD 0 false = v.headD false := by
      cases v with | nil => simp at hv | cons _ _ => rfl
    simp only [List.replicate_succ, List.foldl_cons, extractStep,
      show 2 * t + 3 ≤ (v ++ w ++ rest).length by simp only [List.length_append, hv, hw]; omega,
      decide_true, Bool.true_and, hhead]
    split_ifs
    · rw [List.append_assoc v w rest, List.take_left' hv, List.drop_left' hv, List.take_left' hw,
        ← List.append_assoc v w rest,
        List.drop_left' (by simp only [List.length_append, hv, hw]; omega)]
      rfl
    · exact foldl_extractStep_false t k' (v ++ w ++ rest) hist

private theorem foldl_extractStep_length_ge (t k₁ k₂ : ℕ) (rem : List Bool)
    (hist : Interaction.History)
    (hk₁ : rem.length ≤ k₁) (hk₂ : rem.length ≤ k₂) :
    ((List.replicate k₁ false).foldl (fun st _ => extractStep t st) ⟨rem, hist, true⟩).hist =
      ((List.replicate k₂ false).foldl (fun st _ => extractStep t st) ⟨rem, hist, true⟩).hist := by
  induction k₁ generalizing k₂ rem hist with
  | zero =>
    exact List.eq_nil_of_length_eq_zero (l := rem) (by omega) ▸
      (foldl_extractStep_nil t k₂ hist).symm
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      exact List.eq_nil_of_length_eq_zero (l := rem) (by omega) ▸
        foldl_extractStep_nil t (k₁ + 1) hist
    | succ k₂ =>
      simp only [List.replicate_succ, List.foldl_cons]
      by_cases hif : (true && decide (2 * t + 3 ≤ rem.length) && rem.getD 0 false) = true
      · simp only [extractStep, hif, ite_true]
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hif
        exact ih k₂ _ _ (by simp only [List.length_drop]; omega)
          (by simp only [List.length_drop]; omega)
      · rw [show extractStep t ⟨rem, hist, true⟩ = ⟨rem, hist, false⟩ from
          ite_eq_right fun h => absurd h hif, foldl_extractStep_false, foldl_extractStep_false]

/-! ### Query budget bounds coin-family rounds -/

private theorem after_map {γ δ : Type} (f : γ → δ) : ∀ (p : WordQueryComp Unit γ)
    (h : Interaction.History),
    Interaction.after (f <$> p) h = (Interaction.after p h).map (f <$> ·)
  | .pure _, [] | .pure _, _ :: _ | .liftBind _ _, [] => rfl
  | .liftBind q next, x :: h => by
    change (if x.1 = q.2 then Interaction.after (f <$> next x.2) h else none) =
      Option.map (f <$> ·) (if x.1 = q.2 then Interaction.after (next x.2) h else none)
    split_ifs <;> simp [after_map f (next x.2) h]

private theorem exists_transcript_ge_of_after {γ : Type} (p : WordQueryComp Unit γ)
    (h : Interaction.History) (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool))
    (m : List Bool) (next : List Bool → WordQueryComp Unit γ)
    (hafter : Interaction.after p h = some (.liftBind ((), m) next)) :
    let oracle : Unit × List Bool → StateT Interaction.History PMF (List Bool) :=
      fun _ rem => match rem with | [] => PMF.pure ([], []) | (_, y) :: rem' => PMF.pure (y, rem')
    ∃ out s' tr', (out, s', tr') ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle) p).run (h, tr)).support ∧
      tr.length + h.length + 1 ≤ tr'.length := by
  intro oracle
  have hstep {m₀ y₀ h₀ h₁ tr₀} {cont : List Bool → WordQueryComp Unit γ}
      (ho : oracle ((), m₀) h₀ = PMF.pure (y₀, h₁)) :
      (OracleComp.interpret (OracleComp.withTranscript oracle)
        (PFunctor.FreeM.liftBind ((), m₀) cont)).run (h₀, tr₀) =
      (OracleComp.interpret (OracleComp.withTranscript oracle) (cont y₀)).run
        (h₁, ⟨((), m₀), y₀⟩ :: tr₀) := by
    rw [show (PFunctor.FreeM.liftBind ((), m₀) cont : WordQueryComp Unit γ) =
        OracleComp.query ((), m₀) >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    simp [OracleComp.withTranscript, StateT.run, ho, Probability.PMF.monad_bind_eq_bind]
  induction h generalizing p tr with
  | nil =>
    rw [Interaction.after_nil, Option.some.injEq] at hafter
    obtain ⟨⟨out, s', tr'⟩, hmem⟩ := PMF.support_nonempty
      ((OracleComp.interpret (OracleComp.withTranscript oracle) (next [])).run
        ([], ⟨((), m), []⟩ :: tr))
    obtain ⟨⟨_, _, fresh⟩, _, hrec⟩ := (PMF.mem_support_map_iff _ _ _).1
      (OracleComp.run_interpret_withTranscript_append .. ▸ hmem)
    have hlen : fresh.length + (tr.length + 1) = tr'.length := by
      simpa using congrArg (List.length ·.2.2) hrec
    exact ⟨out, s', tr', by rwa [hafter, hstep rfl], by simp only [List.length_nil]; omega⟩
  | cons e h ih =>
    rcases p with _ | ⟨⟨⟨⟩, m0⟩, cont⟩
    · simp at hafter
    · change (if e.1 = m0 then Interaction.after (cont e.2) h else none) = _ at hafter
      split_ifs at hafter with hm
      subst hm
      obtain ⟨out, s', tr', hmem, hlen⟩ := ih (cont e.2) (⟨((), e.1), e.2⟩ :: tr) hafter
      exact ⟨out, s', tr', by rwa [hstep rfl], by simp only [List.length_cons] at hlen ⊢; omega⟩

private theorem after_eq_liftBind_of_outcome_ask {p : WordQueryComp Unit Bool}
    {h : Interaction.History} {m : List Bool} (hm : Interaction.outcome p h = .ask m) :
    ∃ cont, Interaction.after p h = some (.liftBind ((), m) cont) := by
  unfold Interaction.outcome at hm
  rcases ha : Interaction.after p h with _ | _ | ⟨⟨⟨⟩, _⟩, cont⟩ <;>
    simp only [ha, Interaction.Outcome.ask.injEq, reduceCtorEq] at hm
  exact ⟨cont, hm ▸ rfl⟩

/-- If a machine-realized oracle verifier has query budget `D`, its fixed-coin family has
`rounds` bounded by `D`. -/
private theorem isBounded_coinFamily_of_isQueryBounded {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) {V : FunctionOracleComp Unit Bool} {t : ℕ}
    {x : List Bool} {D : ℕ}
    (hbound : V.IsQueryBounded D)
    (hreal : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool))
      (s : State),
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
        (encBool <$> V)).run s =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
        (MUnit.runOracle t x)).run s) :
    Interaction.IsBounded (Interaction.coinFamily MUnit t x) D t where
  rounds r₀ h m hm := by
    by_contra hge
    obtain ⟨cont, hah⟩ := after_eq_liftBind_of_outcome_ask hm
    rw [Interaction.coinFamily, Interaction.coinProgram, after_map] at hah
    rcases hcore : Interaction.after
        ((List.ofFn r₀).foldlM (Interaction.coinStep MUnit t)
          (Turing.MultiTapeMachine.FiniteConfig.init MUnit.initial x)) h with
      _ | _ | ⟨⟨⟨⟩, m'⟩, cont'⟩
    · simp [hcore] at hah
    · simp only [hcore, Option.map_some, Option.some.injEq] at hah
      cases hah
    · have hmap : Interaction.after ((fun cfg => cfg.tapes.output) <$>
            (List.ofFn r₀).foldlM (Interaction.coinStep MUnit t)
              (Turing.MultiTapeMachine.FiniteConfig.init MUnit.initial x)) h =
          some (.liftBind ((), m') fun y => (fun cfg => cfg.tapes.output) <$> cont' y) :=
        (after_map _ _ _).trans (by rw [hcore]; rfl)
      let oracle : Unit × List Bool → StateT Interaction.History PMF (List Bool) :=
        fun _ rem => match rem with | [] => PMF.pure ([], []) | (_, y) :: rem' => PMF.pure (y, rem')
      obtain ⟨out, s', tr, hmem, htr⟩ := exists_transcript_ge_of_after _ h [] m' _ hmap
      have hmemM := (PMF.mem_support_bind_iff (BitString.uniformList t)
        (fun coins => (OracleComp.interpret (OracleComp.withTranscript oracle)
          ((fun cfg => cfg.tapes.output) <$>
            coins.foldlM (Interaction.coinStep MUnit t)
              (Turing.MultiTapeMachine.FiniteConfig.init MUnit.initial x))).run (h, []))
        (out, s', tr)).2 ⟨List.ofFn r₀, (PMF.mem_support_map_iff ..).2 ⟨r₀, by simp, rfl⟩, hmem⟩
      rw [← Interaction.run_interpret_runOracle_eq_coins,
        ← hreal _ (OracleComp.withTranscript oracle) (h, []), OracleComp.interpret_map,
        StateT.run_map, _root_.PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hmemM
      obtain ⟨⟨_, _, trV⟩, hmemV, hres⟩ := hmemM
      have hlen := hbound.length_transcript_le oracle
        (ProbOracleComp.runWith_eq_run_interpret .. ▸ hmemV)
      have htrV : trV = tr := congrArg (·.2.2) hres
      simp only [htrV, List.length_nil] at hlen htr
      omega
  message := (Interaction.isBounded_coinFamily MUnit t x).message
  reply := (Interaction.isBounded_coinFamily MUnit t x).reply

/-! ### Simulation of `IPPolyQueryBounded` in `IPPolyRounds (2 * q ·)` -/

section SimGame

private noncomputable def simMsg (enc : α ↪ List Bool) {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ)
    (x : α × List Bool × ℕ × List Bool) : List Bool :=
  let n := (enc x.1).length
  let h := extractHistory (t n) x.2.2.2
  let s := Interaction.aliveRun (fun _ _ => true) id MUnit (enc x.1) x.2.1 h
  if s.live then List.replicate (t n + 2) false
  else [true] ++ Interaction.encodeWord (t n) (s.config.channels ()).1

private noncomputable def simDec (enc : α ↪ List Bool) {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ)
    (x : α × List Bool × List Bool) : Bool :=
  let n := (enc x.1).length
  Interaction.accepts (fun _ _ => true) id MUnit (enc x.1) x.2.1
    (extractHistory (t n) x.2.2)

open scoped Interaction in
private theorem computableInPolyTime_simMsg {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    [Finite Control] (MUnit : Turing.MultiTapePTM k Bool Control Unit) {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (simMsg enc MUnit t) (IPGame.encMsgInput enc) encBits := by
  have hhist := computableInPolyTime_extractHistory
    (encIn := IPGame.encMsgInput enc) (t := fun x => t (enc x.1).length) (p := fun x => x.2.2.2)
    (by polytime [IPGame.encMsgInput]) (by polytime [IPGame.encMsgInput])
  have halive := Interaction.computableInPolyTime_aliveRun (fun _ _ => true) id MUnit
    (encEntry := encProd encBits encBits) (fun _ => .const true) .id'
  polytime [simMsg, IPGame.encMsgInput, Interaction.encodeWord]

private theorem computableInPolyTime_simDec {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    [Finite Control] (MUnit : Turing.MultiTapePTM k Bool Control Unit) {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (simDec enc MUnit t) (IPGame.encDecInput enc) encBool := by
  have hhist := computableInPolyTime_extractHistory
    (encIn := IPGame.encDecInput enc) (t := fun x => t (enc x.1).length) (p := fun x => x.2.2)
    (by polytime [IPGame.encDecInput]) (by polytime [IPGame.encDecInput])
  have hacc := Interaction.computableInPolyTime_accepts (fun _ _ => true) id MUnit
    (encEntry := encProd encBits encBits) (fun _ => .const true) .id'
  polytime [simDec, IPGame.encDecInput]

private noncomputable def simGameShape (t q : ℕ) : GameShape :=
  (List.replicate q [(.verifier, t + 2), (.prover, t + 1)]).flatten

private theorem map_fst_replicate_pair {β : Type} (v p : β) : ∀ q : ℕ,
    ((List.replicate q [(GamePlayer.verifier, v), (.prover, p)]).flatten).map Prod.fst =
      GamePlayer.alternating .verifier (2 * q)
  | 0 => rfl
  | q + 1 => by
    simpa [Nat.mul_succ, List.replicate_succ, List.flatten_cons, GamePlayer.alternating_add_two,
      GamePlayer.other] using map_fst_replicate_pair v p q

private def HistLive (t : ℕ) (p : List Bool) (h : Interaction.History) : Prop :=
  ∀ rem, extractHistory t (p ++ rem) =
    ((List.replicate rem.length false).foldl (fun st _ => extractStep t st) ⟨rem, h, true⟩).hist

private def HistStopped (t : ℕ) (p : List Bool) (h : Interaction.History) : Prop :=
  ∀ rem, extractHistory t (p ++ rem) = h

private theorem histLive_extract {t : ℕ} {p : List Bool} {h : Interaction.History}
    (hp : HistLive t p h) : extractHistory t p = h := by
  simpa only [List.append_nil, foldl_extractStep_nil] using hp []

private theorem histLive_append_true {t : ℕ} {p v w : List Bool} {h : Interaction.History}
    (hp : HistLive t p h) (hv : v.length = t + 2) (hw : w.length = t + 1)
    (htr : v.headD false = true) :
    HistLive t (p ++ v ++ w)
      (h ++ [(Interaction.decodeWord (v.drop 1), Interaction.decodeWord w)]) := fun rem => by
  rw [List.append_assoc p v w, List.append_assoc, hp]
  have h1 := foldl_extractStep_append t (v ++ w ++ rem).length v w rem h hv hw
    (by simp only [List.length_append, hv, hw]; omega)
  simp only [htr, ↓reduceIte] at h1
  exact h1.trans (foldl_extractStep_length_ge t _ rem.length rem _
    (by simp only [List.length_append, hv, hw]; omega) le_rfl)

private theorem histLive_append_false {t : ℕ} {p v w : List Bool} {h : Interaction.History}
    (hp : HistLive t p h) (hv : v.length = t + 2) (hw : w.length = t + 1)
    (hf : v.headD false = false) :
    HistStopped t (p ++ v ++ w) h := fun rem => by
  rw [List.append_assoc, List.append_assoc, hp]
  simpa only [List.append_assoc, hf, Bool.false_eq_true, ↓reduceIte] using
    foldl_extractStep_append t (v ++ w ++ rem).length v w rem h hv hw
      (by simp only [List.length_append, hv, hw]; omega)

private theorem simMsg_of_outcome_ask {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ) (a : α)
    (c : BitString (t (enc a).length)) (j : ℕ) {p : List Bool} {h : Interaction.History}
    {m : List Bool} (hp : extractHistory (t (enc a).length) p = h)
    (hout : Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h =
      .ask m) :
    simMsg enc MUnit t (a, List.ofFn c, j, p) =
      [true] ++ Interaction.encodeWord (t (enc a).length) m := by
  have hc := Interaction.outcome_coinProgram MUnit (t (enc a).length) (enc a) (List.ofFn c) h
  rw [show Interaction.coinProgram _ _ _ _ = Interaction.coinFamily _ _ _ _ from rfl, hout] at hc
  rcases hs : Interaction.simulate MUnit (t (enc a).length) (enc a) (List.ofFn c) h with
    (_ | m') | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [Except.map, Interaction.replayOutcome]
  obtain ⟨_, _, hcfg, hm⟩ := Interaction.aliveRun_of_simulate_error_some MUnit
    (by rwa [List.length_ofFn])
  simp only [simMsg, hp, hcfg, hm, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem simMsg_of_outcome_done {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ) (a : α)
    (c : BitString (t (enc a).length)) (j : ℕ) {p : List Bool} {h : Interaction.History}
    {b : Bool} (hp : extractHistory (t (enc a).length) p = h)
    (hout : Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h =
      .done b) :
    simMsg enc MUnit t (a, List.ofFn c, j, p) =
      List.replicate (t (enc a).length + 2) false := by
  have hc := Interaction.outcome_coinProgram MUnit (t (enc a).length) (enc a) (List.ofFn c) h
  rw [show Interaction.coinProgram _ _ _ _ = Interaction.coinFamily _ _ _ _ from rfl, hout] at hc
  rcases hs : Interaction.simulate MUnit (t (enc a).length) (enc a) (List.ofFn c) h with
    (_ | _) | ⟨cfg, _ | _⟩ <;> simp_all [Except.map, Interaction.replayOutcome]
  have hcfg := Interaction.aliveRun_of_simulate_ok MUnit
    (by rwa [List.length_ofFn] :
      Interaction.simulate MUnit (List.ofFn c).length (enc a) (List.ofFn c) h = .ok (cfg, []))
  simp only [simMsg, hp, hcfg, ↓reduceIte]

private theorem after_eq_pure_of_outcome_done {p : WordQueryComp Unit Bool}
    {h : Interaction.History} {b : Bool} (hb : Interaction.outcome p h = .done b) :
    Interaction.after p h = some (.pure b) := by
  unfold Interaction.outcome at hb
  rcases ha : Interaction.after p h with _ | _ | ⟨_, _⟩ <;>
    simp only [ha, Interaction.Outcome.done.injEq, reduceCtorEq] at hb
  exact hb ▸ rfl

private theorem simDec_eq_of_outcome_done {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ) (a : α)
    (c : BitString (t (enc a).length)) {p : List Bool} {h : Interaction.History} {b : Bool}
    (hp : extractHistory (t (enc a).length) p = h)
    (hout : Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h =
      .done b) :
    simDec enc MUnit t (a, List.ofFn c, p) = b :=
  Bool.eq_iff_iff.2 (by
    rw [Interaction.coinFamily] at hout
    simpa only [simDec, hp, List.length_ofFn, hout, Interaction.Outcome.done.injEq] using
      Interaction.accepts_eq_true_iff MUnit (enc a) (List.ofFn c) h)

private theorem trace_sim_eq {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ) (a : α)
    {D : ℕ} (hF : Interaction.IsBounded (Interaction.coinFamily MUnit (t (enc a).length) (enc a))
      D (t (enc a).length))
    (c : BitString (t (enc a).length)) (PGame : ℕ → List Bool → List Bool)
    (PUnit : Prover Unit)
    (Match : ℕ → List Bool → Interaction.History → PUnit.State → Prop)
    (hstep : ∀ j p h s m, Match j p h s → HistLive (t (enc a).length) p h →
      Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h =
        .ask m →
      let v := [true] ++ Interaction.encodeWord (t (enc a).length) m
      let w := List.ofFn (BitString.ofList (t (enc a).length + 1) (PGame (j + 1) (p ++ v)))
      ∃ s', PUnit.respond ((), m) s = PMF.pure (Interaction.decodeWord w, s') ∧
        Match (j + 2) (p ++ v ++ w) (h ++ [(m, Interaction.decodeWord w)]) s') :
    ∀ (rem : ℕ) (j : ℕ) (p : List Bool) (h : Interaction.History) (s : PUnit.State),
      ((Match j p h s ∧ HistLive (t (enc a).length) p h ∧ h.length + rem = D ∧
          Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h ≠
            .invalid) ∨
        (HistStopped (t (enc a).length) p h ∧
          ∃ b, Interaction.outcome (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h =
            .done b)) →
      Interaction.acceptFrom PUnit s
        (Interaction.after (Interaction.coinFamily MUnit (t (enc a).length) (enc a) c) h) =
        if simDec enc MUnit t (a, List.ofFn c,
            p ++ IPGame.run (fun j' p' => simMsg enc MUnit t (a, List.ofFn c, j', p'))
              PGame (simGameShape (t (enc a).length) rem) j p) = true then 1 else 0 := by
  let t_n := t (enc a).length
  let F := Interaction.coinFamily MUnit t_n (enc a)
  let sm' j' p' := simMsg enc MUnit t (a, List.ofFn c, j', p')
  intro rem
  induction rem with
  | zero =>
    intro j p h s hinv
    obtain ⟨b, hb⟩ : ∃ b, Interaction.outcome (F c) h = .done b := hinv.elim
      (fun ⟨_, _, hlen, hvalid⟩ => match ho : Interaction.outcome (F c) h with
        | .invalid => absurd ho hvalid
        | .done b => ⟨b, rfl⟩
        | .ask m => absurd (hF.rounds c h m ho) (by omega)) (·.2)
    rw [show IPGame.run sm' PGame (simGameShape t_n 0) j p = [] from rfl, List.append_nil,
      after_eq_pure_of_outcome_done hb,
      simDec_eq_of_outcome_done MUnit t a c
        (hinv.elim (fun h => histLive_extract h.2.1) (fun h => by simpa using h.1 [])) hb]
    cases b <;> simp [Interaction.acceptFrom]
  | succ rem ih =>
    intro j p h s hinv
    have hrunCons {v} (hv : sm' j p = v) (hvlen : v.length = t_n + 2) :
        let p' := p ++ v ++ List.ofFn (BitString.ofList (t_n + 1) (PGame (j + 1) (p ++ v)))
        p ++ IPGame.run sm' PGame (simGameShape t_n (rem + 1)) j p =
          p' ++ IPGame.run sm' PGame (simGameShape t_n rem) (j + 2) p' := by
      simp only [simGameShape, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.nil_append, IPGame.run, hv, BitString.ofFn_ofList hvlen, List.append_assoc]
    rcases hinv with ⟨hm, hl, hlen, hvalid⟩ | ⟨hs, b, hb⟩
    · have hex := histLive_extract hl
      cases ho : Interaction.outcome (F c) h with
      | invalid => exact absurd ho hvalid
      | done b =>
        rw [hrunCons (simMsg_of_outcome_done MUnit t a c j hex ho) List.length_replicate]
        exact ih (j + 2) _ h s (Or.inr
          ⟨histLive_append_false hl List.length_replicate List.length_ofFn rfl, b, ho⟩)
      | ask m =>
        set v := [true] ++ Interaction.encodeWord t_n m
        have hvlen : v.length = t_n + 2 := by
          simp only [v, t_n, List.length_append, List.length_singleton,
            Interaction.length_encodeWord (hF.message c h m ho)]; omega
        set w := List.ofFn (BitString.ofList (t_n + 1) (PGame (j + 1) (p ++ v)))
        obtain ⟨s', hresp, hm'⟩ := hstep j p h s m hm hl ho
        have hl' : HistLive t_n (p ++ v ++ w) (h ++ [(m, Interaction.decodeWord w)]) := by
          simpa only [v, List.singleton_append, List.drop_succ_cons, List.drop_zero,
            Interaction.decodeWord_encodeWord] using
              histLive_append_true hl hvlen List.length_ofFn rfl
        obtain ⟨cont, hah⟩ := after_eq_liftBind_of_outcome_ask ho
        have hafter : Interaction.after (F c) (h ++ [(m, Interaction.decodeWord w)]) =
            some (cont (Interaction.decodeWord w)) := by
          rw [Interaction.after_append, hah]
          exact (ite_eq_left rfl).trans (Interaction.after_nil _)
        rw [hah, show (PFunctor.FreeM.liftBind ((), m) cont : WordQueryComp Unit Bool) =
            OracleComp.query ((), m) >>= cont from rfl, Interaction.acceptFrom,
          OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, StateT.run,
          hresp, Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_bind,
          hrunCons (simMsg_of_outcome_ask MUnit t a c j hex ho) hvlen]
        have hih := ih (j + 2) (p ++ v ++ w) (h ++ [(m, Interaction.decodeWord w)]) s'
          (Or.inl ⟨hm', hl', by simp only [List.length_append, List.length_singleton]; omega, by
            rw [Interaction.outcome, hafter]
            cases cont (Interaction.decodeWord w) <;> simp⟩)
        rwa [hafter] at hih
    · rw [hrunCons (simMsg_of_outcome_done MUnit t a c j (by simpa using hs []) hb)
        List.length_replicate]
      exact ih (j + 2) _ h s
        (Or.inr ⟨fun rem => by rw [List.append_assoc, List.append_assoc, hs], b, hb⟩)

private noncomputable def proverOfGame (t_n : ℕ) (PGame : ℕ → List Bool → List Bool) :
    Prover Unit where
  State := SimState
  init := SimState.mk 0 []
  respond q st :=
    let v := [true] ++ Interaction.encodeWord t_n q.2
    let w := List.ofFn (BitString.ofList (t_n + 1) (PGame (st.round + 1) (st.transcript ++ v)))
    PMF.pure (Interaction.decodeWord w, SimState.mk (st.round + 2) (st.transcript ++ v ++ w))

private noncomputable def gameProverOfOptimal {R : Type} [Fintype R]
    (F : R → WordQueryComp Unit Bool) (t_n D : ℕ) (_j : ℕ) (q_str : List Bool) : List Bool :=
  let p_pre := q_str.take (q_str.length - (t_n + 2))
  let v := q_str.drop (q_str.length - (t_n + 2))
  let h_pre := extractHistory t_n p_pre
  if v.headD false then
    Interaction.encodeWord t_n
      (Interaction.bestReply F t_n (D - h_pre.length - 1) h_pre
        (Interaction.decodeWord (v.drop 1)))
  else List.replicate (t_n + 1) false

private theorem sim_bestCount_eq_value {enc : α ↪ List Bool} {k : ℕ} {Control : Type}
    (MUnit : Turing.MultiTapePTM k Bool Control Unit) (t : ℕ → ℕ) (a : α) {D : ℕ}
    (hF : Interaction.IsBounded (Interaction.coinFamily MUnit (t (enc a).length) (enc a))
      D (t (enc a).length)) :
    IPGame.bestCount (fun (c : BitString (t (enc a).length)) j p =>
        simMsg enc MUnit t (a, List.ofFn c, j, p))
      (fun (c : BitString (t (enc a).length)) tr => simDec enc MUnit t (a, List.ofFn c, tr))
      (simGameShape (t (enc a).length) D) =
      Interaction.value (Interaction.coinFamily MUnit (t (enc a).length) (enc a))
        (t (enc a).length) D [] := by
  let t_n := t (enc a).length
  let F := Interaction.coinFamily MUnit t_n (enc a)
  let sm (c : BitString t_n) j p := simMsg enc MUnit t (a, List.ofFn c, j, p)
  let sd (c : BitString t_n) tr := simDec enc MUnit t (a, List.ofFn c, tr)
  have hsumOf (PGame : ℕ → List Bool → List Bool) (PUnit : Prover Unit)
      (Match : ℕ → List Bool → Interaction.History → PUnit.State → Prop)
      (hinit : Match 0 [] [] PUnit.init)
      (hstep : ∀ c j p h s m, Match j p h s → HistLive t_n p h →
        Interaction.outcome (F c) h = .ask m →
        let v := [true] ++ Interaction.encodeWord t_n m
        let w := List.ofFn (BitString.ofList (t_n + 1) (PGame (j + 1) (p ++ v)))
        ∃ s', PUnit.respond ((), m) s = PMF.pure (Interaction.decodeWord w, s') ∧
          Match (j + 2) (p ++ v ++ w) (h ++ [(m, Interaction.decodeWord w)]) s') :
      (∑ c : BitString t_n, Interaction.acceptFrom PUnit PUnit.init (some (F c))) =
        (#(univ.filter fun c : BitString t_n =>
          sd c (IPGame.run (sm c) PGame (simGameShape t_n D) 0 []) = true) : ENNReal) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ => by
      simpa only [Interaction.after_nil, List.nil_append, F, t_n, sm, sd, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero] using trace_sim_eq MUnit t a hF c PGame PUnit Match
          (hstep c) D 0 [] [] PUnit.init (Or.inl ⟨hinit, fun _ => rfl, by simp, by
            rw [Interaction.outcome, Interaction.after_nil]
            cases Interaction.coinFamily MUnit (t (enc a).length) (enc a) c <;> simp⟩)
  apply le_antisymm
  · obtain ⟨PGame, hP⟩ := IPGame.exists_card_filter_run_eq_bestCount sm sd (simGameShape t_n D)
    have hsum := hsumOf PGame (proverOfGame t_n PGame) (fun j p _ st => st = SimState.mk j p) rfl
      fun _ j p _ _ m hm _ _ => ⟨_, hm ▸ rfl, rfl⟩
    exact_mod_cast (hP ▸ hsum ▸ Interaction.sum_acceptFrom_le_value hF (proverOfGame t_n PGame))
  · let PGame := gameProverOfOptimal F t_n D
    have hsum := hsumOf PGame (Interaction.optimalProver F t_n D) (fun _ _ h st => st = h) rfl
      fun c j p h s m hm hl ho => by
        set v := [true] ++ Interaction.encodeWord t_n m
        set y := Interaction.bestReply F t_n (D - h.length - 1) h m
        have hdecy : Interaction.decodeWord
            (List.ofFn (BitString.ofList (t_n + 1) (PGame (j + 1) (p ++ v)))) = y := by
          rw [show PGame (j + 1) (p ++ v) = Interaction.encodeWord t_n y by
              dsimp only [PGame, gameProverOfOptimal]
              rw [show (p ++ v).length - (t_n + 2) = p.length by
                  simp only [v, t_n, List.length_append, List.length_singleton,
                    Interaction.length_encodeWord (hF.message c h m ho)]; omega,
                List.take_left, List.drop_left, histLive_extract hl]
              simp only [v, List.singleton_append, List.headD_cons, List.drop_succ_cons,
                List.drop_zero, Interaction.decodeWord_encodeWord, ↓reduceIte, y],
            BitString.ofFn_ofList (Interaction.length_encodeWord
              (BitString.mem_shortWords.1 (Interaction.bestReply_mem F t_n _ h m))),
            Interaction.decodeWord_encodeWord]
        refine ⟨h ++ [(m, y)], ?_, hdecy ▸ rfl⟩
        rw [hm]
        exact (congrArg (fun z => PMF.pure (z, h ++ [(m, y)])) hdecy).symm
    exact Nat.cast_injective (hsum.symm.trans (Interaction.sum_acceptFrom_optimalProver hF)) ▸
      IPGame.card_filter_run_le_bestCount sm sd (simGameShape t_n D) PGame

private theorem sim_verifier_bounds {enc : α ↪ List Bool} {A : Set α}
    {verifier : α → FunctionOracleComp Unit Bool} {q : ℕ → ℕ}
    (hV : IsOraclePPTOn enc encBool verifier)
    (hq : ∀ a, (verifier a).IsQueryBounded (q (enc a).length))
    (hproof : IsInteractiveProof verifier A (2 / 3) (1 / 3)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (MUnit : Turing.MultiTapePTM k Bool Control Unit) (tPoly : Polynomial ℕ),
      (ComputableInPolyTime (simMsg enc MUnit tPoly.eval) (IPGame.encMsgInput enc) encBits ∧
       ComputableInPolyTime (simDec enc MUnit tPoly.eval) (IPGame.encDecInput enc) encBool) ∧
      ∀ a,
        (a ∈ A → 2 * 2 ^ tPoly.eval (enc a).length ≤
          3 * IPGame.bestCount
            (fun (c : BitString (tPoly.eval (enc a).length)) j p =>
              simMsg enc MUnit tPoly.eval (a, List.ofFn c, j, p))
            (fun (c : BitString (tPoly.eval (enc a).length)) tr =>
              simDec enc MUnit tPoly.eval (a, List.ofFn c, tr))
            (simGameShape (tPoly.eval (enc a).length) (q (enc a).length))) ∧
        (a ∉ A →
          3 * IPGame.bestCount
            (fun (c : BitString (tPoly.eval (enc a).length)) j p =>
              simMsg enc MUnit tPoly.eval (a, List.ofFn c, j, p))
            (fun (c : BitString (tPoly.eval (enc a).length)) tr =>
              simDec enc MUnit tPoly.eval (a, List.ofFn c, tr))
            (simGameShape (tPoly.eval (enc a).length) (q (enc a).length)) ≤
            2 ^ tPoly.eval (enc a).length) := by
  obtain ⟨k, Control, hfin, MUnit, cM, dM, hreal⟩ := hV.exists_halting_polyClock
  let tPoly : Polynomial ℕ := Polynomial.C cM * (Polynomial.X + 1) ^ dM
  refine ⟨k, Control, hfin, MUnit, tPoly,
    ⟨computableInPolyTime_simMsg MUnit (.unary_eval tPoly),
      computableInPolyTime_simDec MUnit (.unary_eval tPoly)⟩, fun a => ?_⟩
  set t_n := tPoly.eval (enc a).length
  set F := Interaction.coinFamily MUnit t_n (enc a)
  have hreal_a (S : Type) (oracle : Unit × List Bool → StateT S PMF (List Bool)) (s : S) := by
    have h1 := (hreal a S oracle s).1
    rw [← ProbOracleComp.runWith_map, ProbOracleComp.runWith_eq_run_interpret,
      ProbOracleComp.runWith_eq_run_interpret,
      show cM * ((enc a).length + 1) ^ dM = t_n by simp [t_n, tPoly]] at h1
    exact h1
  have hF := isBounded_coinFamily_of_isQueryBounded MUnit (hq a) hreal_a
  have hpow : (2 : ENNReal) ^ t_n = ((2 ^ t_n : ℕ) : ENNReal) := by norm_cast
  rw [sim_bestCount_eq_value MUnit tPoly.eval a hF]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨P, hP⟩ := hproof.complete a ha
    have hle := (Interaction.acceptProb_eq_sum MUnit hreal_a P ▸ hP).trans
      (mul_le_mul_right (Interaction.sum_acceptFrom_le_value hF P) _)
    rw [mul_comm, ← div_eq_mul_inv, hpow] at hle
    simpa only [Nat.mul_comm _ 3] using
      (ENNReal.natCast_div_le_natCast_div_iff three_ne_zero (pow_pos two_pos _).ne' (a := 2)).1
        (by simpa using hle)
  · have hP := hproof.sound a ha (Interaction.optimalProver F t_n (q (enc a).length))
    rw [Interaction.acceptProb_eq_sum MUnit hreal_a,
      show ∑ r, Interaction.acceptFrom (Interaction.optimalProver F t_n (q (enc a).length)) _
        (some (Interaction.coinProgram MUnit t_n (enc a) (List.ofFn r))) = _ from
        Interaction.sum_acceptFrom_optimalProver hF,
      mul_comm, ← div_eq_mul_inv, hpow] at hP
    simpa only [one_mul, Nat.mul_comm _ 3] using
      (ENNReal.natCast_div_le_natCast_div_iff (pow_pos two_pos _).ne' three_ne_zero (c := 1)).1
        (by simpa using hP)

/-- Every polynomial-query oracle-PPT interactive proof embeds into `IP[2 * q(n)]` when `q` is
computable in polynomial time. -/
private theorem IPPolyQueryBounded_subset_IPPolyRounds {enc : α ↪ List Bool} {q : ℕ → ℕ}
    (hqPoly : ComputableInPolyTime q encUnary encUnary) :
    IPPolyQueryBounded enc q ⊆ IPPolyRounds enc (fun n => 2 * q n) := by
  rintro A ⟨verifier, hV, hq, hproof⟩
  obtain ⟨k, Control, _, MUnit, tPoly, ⟨hmsg, hdec⟩, hbounds⟩ := sim_verifier_bounds hV hq hproof
  have htPoly : ComputableInPolyTime tPoly.eval encUnary encUnary := .unary_eval tPoly
  exact ⟨fun n => simGameShape (tPoly.eval n) (q n), tPoly.eval,
    simMsg enc MUnit tPoly.eval, simDec enc MUnit tPoly.eval,
    fun n => map_fst_replicate_pair _ _ (q n),
    (ComputableInPolyTime.flatMapWithInput (encA := encBool)
      (f := fun n (_ : Bool) => [(.verifier, tPoly.eval n + 2), (.prover, tPoly.eval n + 1)])
      (ComputableInPolyTime.replicate hqPoly (.const false)) (by polytime)).of_enc_eq fun n =>
        congrArg encGameShape (by simp [simGameShape, List.flatMap_def]),
    htPoly, hmsg, hdec, hbounds⟩

end SimGame

/-! ### Simulation of `IPPolyRounds (2 * q ·)` in `IPPolyQueryBounded` -/

section SimOracle

private noncomputable def oracleStep (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (msg : α × List Bool × ℕ × List Bool → List Bool)
    (ac : α × List Bool) (st : SimState) : FunctionOracleComp Unit SimState :=
  let n := (enc ac.1).length
  let nv := ((g n).getD st.round (.verifier, 0)).2
  let np := ((g n).getD (st.round + 1) (.prover, 0)).2
  let m := BitString.listRow nv 0 (msg (ac.1, ac.2, st.round, st.transcript))
  (fun y => SimState.mk (st.round + 2) (st.transcript ++ m ++ BitString.listRow np 0 y)) <$>
    (List.take np <$> ProbOracleComp.query ((), m))

private noncomputable def oracleVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (ρ q : ℕ → ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (a : α) : FunctionOracleComp Unit Bool := do
  let c ← ProbOracleComp.sample (BitString.sampleList (ρ (enc a).length))
  let st ← OracleComp.iterate (q (enc a).length) (oracleStep enc g msg (a, c)) (SimState.mk 0 [])
  pure (dec (a, c, st.transcript))

private theorem isQueryBounded_oracleVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (ρ q : ℕ → ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (a : α) :
    (oracleVerifier enc g ρ q msg dec a).IsQueryBounded (q (enc a).length) :=
  (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun _ =>
    OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.iterate (fun _ =>
      (OracleComp.isCostBounded_map_iff ..).2 ((OracleComp.isCostBounded_map_iff ..).2
        (ProbOracleComp.IsQueryBounded.query _))) (q (enc a).length) (SimState.mk 0 []))
      fun _ => .pure _ 0).mono (by omega)

private theorem isOraclePPTOn_oracleStep {enc : α ↪ List Bool} {g : ℕ → GameShape}
    {msg : α × List Bool × ℕ × List Bool → List Bool}
    (hg : ComputableInPolyTime g encUnary encGameShape)
    (hmsg : ComputableInPolyTime msg (IPGame.encMsgInput enc) encBits) :
    IsOraclePPTOn (encProd (encProd enc encBits) encSimState) encSimState
      (fun arg => oracleStep enc g msg arg.1 arg.2) := by
  unfold IPGame.encMsgInput at hmsg
  exact (IsOraclePPTOn.query_take () (by polytime) (by polytime)).map_with (by polytime)

private theorem isOraclePPTOn_oracleVerifier {enc : α ↪ List Bool}
    {g : ℕ → GameShape} {ρ q : ℕ → ℕ}
    {msg : α × List Bool × ℕ × List Bool → List Bool} {dec : α × List Bool × List Bool → Bool}
    (hgmap : ∀ n, (g n).map Prod.fst = GamePlayer.alternating .verifier (2 * q n))
    (hg : ComputableInPolyTime g encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hmsg : ComputableInPolyTime msg (IPGame.encMsgInput enc) encBits)
    (hdec : ComputableInPolyTime dec (IPGame.encDecInput enc) encBool) :
    IsOraclePPTOn enc encBool (oracleVerifier enc g ρ q msg dec) := by
  let encAC : (α × List Bool) ↪ List Bool := encProd enc encBits
  have hcount : ComputableInPolyTime (fun ac : α × List Bool => q (enc ac.1).length)
      encAC encUnary := by polytime
  have hgn : ComputableInPolyTime (fun ac : α × List Bool => g (enc ac.1).length)
      encAC encGameShape := by polytime
  have hiter := IsOraclePPTOn.iterateWith_spec (input := encAC) (stateEncoding := encSimState)
    hcount (.const (SimState.mk 0 [])) (isOraclePPTOn_oracleStep hg hmsg)
    (fun ac i st => st.round = 2 * i ∧
      st.transcript.length = GameShape.transcriptLength ((g (enc ac.1).length).take (2 * i)))
    (fun _ => ⟨rfl, rfl⟩)
    (fun ac i st hi ⟨hst1, hplen⟩ next hnext => by
      simp only [oracleStep, OracleComp.support, OracleComp.mem_supportWith_map_iff,
        ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hnext
      obtain ⟨_, _, rfl⟩ := hnext
      have hlenG : (g (enc ac.1).length).length = 2 * q (enc ac.1).length := by
        simpa only [List.length_map, GamePlayer.length_alternating] using
          congrArg List.length (hgmap (enc ac.1).length)
      refine ⟨by dsimp only [SimState.round]; omega, ?_⟩
      simp only [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (show 2 * i < (g (enc ac.1).length).length by omega),
        List.getElem?_eq_getElem (show 2 * i + 1 < (g (enc ac.1).length).length by omega),
        List.getD_eq_getElem?_getD, Option.toList_some, Option.getD_some,
        GameShape.transcriptLength, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_nil, List.sum_nil, add_zero, hst1, hplen,
        BitString.listRow_zero, List.length_append, List.length_ofFn])
    ((((PolyBounded.const 4).mul hcount.polyBounded_length).add
      ((PolyBounded.const 2).mul hgn.polyBounded_length)).add (.const 3))
    (fun ac i st hi ⟨hj, hp⟩ => by
      have htrB : st.transcript.length ≤ (encGameShape (g (enc ac.1).length)).length :=
        hp ▸ (GameShape.transcriptLength_le_of_prefix (List.take_prefix _ _)).trans
          (GameShape.transcriptLength_le_length_encGameShape _)
      enc_len [encSimState_apply, encSimStateFields])
  unfold IPGame.encDecInput at hdec
  exact ((ComputableInPolyTime.sampleList (by polytime)).isOraclePPTOn
    (Operation := Unit)).bind_with
    (hiter.1.bind_with (ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
      (by polytime : ComputableInPolyTime _ (encProd encAC encSimState) encBool)))

private theorem acceptProb_sample_uniformList {k : ℕ}
    (next : List Bool → FunctionOracleComp Unit Bool)
    (P : Prover Unit) :
    acceptProb (ProbOracleComp.sample (BitString.sampleList k) >>= next) P =
      (2 ^ k : ENNReal)⁻¹ * ∑ c : BitString k, acceptProb (next (List.ofFn c)) P := by
  rw [acceptProb_sample_bind]
  simp only [BitString.eval_sampleList, BitString.uniformList, PMF.map_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, tsum_fintype, Finset.sum_mul, ite_mul, zero_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => tsum_ite_eq _ _

private theorem map_fst_two_moves_destr {g' : GameShape} {m : ℕ}
    (hgmap : g'.map Prod.fst = GamePlayer.alternating .verifier (2 * (m + 1))) :
    ∃ nv np g'', g' = (.verifier, nv) :: (.prover, np) :: g'' ∧
      g''.map Prod.fst = GamePlayer.alternating .verifier (2 * m) := by
  rw [Nat.mul_succ, GamePlayer.alternating_add_two] at hgmap
  obtain ⟨⟨_, nv⟩, g₁, rfl, rfl, hg₁⟩ := List.map_eq_cons_iff.1 hgmap
  obtain ⟨⟨_, np⟩, g'', rfl, rfl, hg''⟩ := List.map_eq_cons_iff.1 hg₁
  exact ⟨nv, np, g'', rfl, hg''⟩

private theorem execProg_acceptProb_step {enc : α ↪ List Bool} (g : ℕ → GameShape)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool)
    {ρn : ℕ} (a : α) (P : Prover Unit) (c : BitString ρn) (m j nv np : ℕ)
    (p : List Bool) (s : P.State)
    (hnv : ((g (enc a).length).getD j (.verifier, 0)).2 = nv)
    (hnp : ((g (enc a).length).getD (j + 1) (.prover, 0)).2 = np) :
    (P.run ((fun st => dec (a, List.ofFn c, st.transcript)) <$>
        OracleComp.iterate (m + 1) (oracleStep enc g msg (a, List.ofFn c)) (SimState.mk j p))
        s).map Prod.fst =
      (P.respond ((), List.ofFn (BitString.ofList nv (msg (a, List.ofFn c, j, p))))).run s >>=
        fun ys => (P.run ((fun st => dec (a, List.ofFn c, st.transcript)) <$>
          OracleComp.iterate m (oracleStep enc g msg (a, List.ofFn c))
            (SimState.mk (j + 2) (p ++ List.ofFn (BitString.ofList nv
              (msg (a, List.ofFn c, j, p))) ++
              List.ofFn (BitString.ofList np ys.1)))) ys.2).map Prod.fst := by
  rw [OracleComp.iterate_succ_bind]
  simp only [map_eq_bind_pure_comp, bind_assoc, oracleStep, hnv, hnp, BitString.listRow_zero,
    Prover.run_bind, Prover.run_pure, Prover.run_query, PMF.pure_bind, PMF.map_bind,
    Function.comp_apply, BitString.ofList_take, Probability.PMF.monad_bind_eq_bind]

private theorem execProg_acceptProb_le {enc : α ↪ List Bool} (g : ℕ → GameShape)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool)
    {ρn : ℕ} (a : α) (P : Prover Unit) :
    ∀ (m : ℕ) (g' : GameShape) (j : ℕ) (p : List Bool) (S : Finset (BitString ρn))
      (s : P.State),
      g'.map Prod.fst = GamePlayer.alternating .verifier (2 * m) →
      (∀ k d, g'.getD k d = (g (enc a).length).getD (j + k) d) →
      (∑ c ∈ S, (P.run ((fun st => dec (a, List.ofFn c, st.transcript)) <$>
          OracleComp.iterate m (oracleStep enc g msg (a, List.ofFn c)) (SimState.mk j p)) s).map
            Prod.fst true : ENNReal) ≤
        GameShape.evalNat g' (fun t => #(S.filter fun c =>
          (IPGame.agrees (fun j' p' => msg (a, List.ofFn c, j', p')) g' j p t &&
            dec (a, List.ofFn c, p ++ t)) = true))
  | 0, g', _, p, S, _, hgmap, _ => by
    obtain rfl : g' = [] := List.map_eq_nil_iff.1 hgmap
    simp only [OracleComp.iterate_zero, Functor.map, GameShape.evalNat_nil, IPGame.agrees,
      Bool.true_and, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_le_sum fun c _ => by cases dec (a, List.ofFn c, p) <;> simp [Prover.run_pure]
  | m + 1, g', j, p, S, s, hgmap, hget => by
    obtain ⟨nv, np, g'', rfl, hg''⟩ := map_fst_two_moves_destr hgmap
    let f (c : BitString ρn) := BitString.ofList nv (msg (a, List.ofFn c, j, p))
    simp_rw [fun c => (PMF.ext_iff.1 (execProg_acceptProb_step g msg dec a P c m j nv np p s
      (congrArg Prod.snd (hget 0 (.verifier, 0))).symm
      (congrArg Prod.snd (hget 1 (.prover, 0))).symm) true).trans (PMF.bind_apply _ _ true)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := univ) (g := f) fun _ _ => mem_univ _,
      GameShape.evalNat_verifier, Nat.cast_sum]
    refine Finset.sum_le_sum fun m0 _ => ?_
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine (tsum_congr fun ys => ?_).trans_le
      (Cslib.Probability.PMF.tsum_mul_le_of_forall_le ((P.respond ((), List.ofFn m0)).run s)
        fun ys => (execProg_acceptProb_le g msg dec a P m g'' (j + 2)
          (p ++ List.ofFn m0 ++ List.ofFn (BitString.ofList np ys.1))
          (S.filter fun c => f c = m0) ys.2 hg''
          fun k d => (show j + 2 + k = j + (k + 2) by omega) ▸ hget (k + 2) d).trans ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c hc => by
        rw [show BitString.ofList nv (msg (a, List.ofFn c, j, p)) = m0 from
          (Finset.mem_filter.1 hc).2]
    · rw [GameShape.evalNat_prover]
      refine Nat.cast_le.2 (le_trans (le_of_eq ?_)
        (Finset.le_sup (f := _) (mem_univ (BitString.ofList np ys.1))))
      refine GameShape.evalNat_congr_of_length g'' fun t _ => ?_
      rw [Finset.filter_filter]
      refine congrArg _ (Finset.filter_congr fun c _ => ?_)
      simp only [IPGame.agrees_verifier_ofFn, IPGame.agrees_prover_ofFn, Bool.and_eq_true,
        decide_eq_true_eq, List.append_assoc, show j + 1 + 1 = j + 2 by omega, f]
      tauto

@[reducible] private noncomputable def proverOfIPGame (enc : α ↪ List Bool)
    (g : ℕ → GameShape) (a : α) (PGame : ℕ → List Bool → List Bool) : Prover Unit where
  State := SimState
  init := SimState.mk 0 []
  respond q st :=
    let np := ((g (enc a).length).getD (2 * st.round + 1) (.prover, 0)).2
    let y := List.ofFn (BitString.ofList np (PGame (2 * st.round + 1) (st.transcript ++ q.2)))
    PMF.pure (y, SimState.mk (st.round + 1) (st.transcript ++ q.2 ++ y))

private theorem execProg_acceptProb_proverOfIPGame {enc : α ↪ List Bool}
    (g : ℕ → GameShape) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) {ρn : ℕ} (a : α)
    (PGame : ℕ → List Bool → List Bool) (c : BitString ρn) :
    ∀ (m : ℕ) (g' : GameShape) (i : ℕ) (p : List Bool),
      g'.map Prod.fst = GamePlayer.alternating .verifier (2 * m) →
      (∀ k d, g'.getD k d = (g (enc a).length).getD (2 * i + k) d) →
      ((proverOfIPGame enc g a PGame).run ((fun st => dec (a, List.ofFn c, st.transcript)) <$>
          OracleComp.iterate m (oracleStep enc g msg (a, List.ofFn c)) (SimState.mk (2 * i) p))
          (SimState.mk i p)).map Prod.fst true =
        if dec (a, List.ofFn c,
            p ++ IPGame.run (fun j' p' => msg (a, List.ofFn c, j', p')) PGame g' (2 * i) p) =
            true then 1 else 0
  | 0, g', _, p, hgmap, _ => by
    obtain rfl : g' = [] := List.map_eq_nil_iff.1 hgmap
    simp only [OracleComp.iterate_zero, Functor.map, IPGame.run, List.append_nil]
    cases hdec : dec (a, List.ofFn c, p) <;> simp [hdec, Prover.run_pure]
  | m + 1, g', i, p, hgmap, hget => by
    obtain ⟨nv, np, g'', rfl, hg''⟩ := map_fst_two_moves_destr hgmap
    have hnp : ((g (enc a).length).getD (2 * i + 1) (.prover, 0)).2 = np :=
      (congrArg Prod.snd (hget 1 (.prover, 0))).symm
    rw [PMF.ext_iff.1 (execProg_acceptProb_step g msg dec a (proverOfIPGame enc g a PGame) c m
      (2 * i) nv np p (SimState.mk i p) (congrArg Prod.snd (hget 0 (.verifier, 0))).symm hnp) true]
    subst hnp
    simp only [proverOfIPGame, StateT.run, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind,
      IPGame.run, BitString.ofList_ofFn, show 2 * i + 2 = 2 * (i + 1) by omega]
    rw [← List.append_assoc p, ← List.append_assoc (p ++ _)]
    exact execProg_acceptProb_proverOfIPGame g msg dec a PGame c m g'' (i + 1) _ hg'' fun k d =>
      (show 2 * (i + 1) + k = 2 * i + (k + 2) by omega) ▸ hget (k + 2) d

/-- Every dynamic `IP[2 * q(n)]` game class is simulated by an oracle-PPT verifier making at most
`q(n)` queries when `q` is computable in polynomial time. -/
private theorem IPPolyRounds_subset_IPPolyQueryBounded {enc : α ↪ List Bool} {q : ℕ → ℕ}
    (hqPoly : ComputableInPolyTime q encUnary encUnary) :
    IPPolyRounds enc (fun n => 2 * q n) ⊆ IPPolyQueryBounded enc q := by
  rintro A ⟨g, ρ, msg, dec, hgmap, hg, hρ, hmsg, hdec, hA⟩
  refine ⟨oracleVerifier enc g ρ q msg dec,
    isOraclePPTOn_oracleVerifier hgmap hg hρ hqPoly hmsg hdec,
    isQueryBounded_oracleVerifier enc g ρ q msg dec, fun a ha => ?_, fun a ha P => ?_⟩
  · let sm (c : BitString (ρ (enc a).length)) j p := msg (a, List.ofFn c, j, p)
    let sd (c : BitString (ρ (enc a).length)) tr := dec (a, List.ofFn c, tr)
    obtain ⟨PGame, hP⟩ := IPGame.exists_card_filter_run_eq_bestCount sm sd (g (enc a).length)
    refine ⟨proverOfIPGame enc g a PGame, ?_⟩
    rw [oracleVerifier, acceptProb_sample_uniformList,
      show ∑ c : BitString (ρ (enc a).length), _ =
          (IPGame.bestCount sm sd (g (enc a).length) : ENNReal) by
        rw [← hP, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun c _ => by
          simpa [acceptProb] using execProg_acceptProb_proverOfIPGame (enc := enc) g msg dec a
            PGame c (q (enc a).length) (g (enc a).length) 0 [] (hgmap (enc a).length)
            (fun _ _ => by simp),
      mul_comm, ← div_eq_mul_inv,
      show (2 : ENNReal) ^ ρ (enc a).length = ((2 ^ ρ (enc a).length : ℕ) : ENNReal) by norm_cast]
    simpa only [Nat.cast_ofNat] using
      (ENNReal.natCast_div_le_natCast_div_iff three_ne_zero (pow_pos two_pos _).ne' (a := 2)).2
        (by simpa [Nat.mul_comm] using (hA a).1 ha)
  · rw [oracleVerifier, acceptProb_sample_uniformList]
    simp_rw [acceptProb, bind_pure_comp]
    refine (mul_le_mul_right ((execProg_acceptProb_le (enc := enc) g msg dec
      (ρn := ρ (enc a).length) a P (q (enc a).length) (g (enc a).length) 0 [] univ P.init
      (hgmap (enc a).length) (fun _ _ => by simp)).trans_eq (congrArg Nat.cast
        (GameShape.evalNat_congr_of_length (f' := IPGame.acceptedCoins
          (fun (c : BitString (ρ (enc a).length)) j p => msg (a, List.ofFn c, j, p))
          (fun (c : BitString (ρ (enc a).length)) tr => dec (a, List.ofFn c, tr))
          (g (enc a).length)) _ fun _ _ => rfl))) _).trans ?_
    rw [mul_comm, ← div_eq_mul_inv,
      show (2 : ENNReal) ^ ρ (enc a).length = ((2 ^ ρ (enc a).length : ℕ) : ENNReal) by norm_cast]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (ENNReal.natCast_div_le_natCast_div_iff (pow_pos two_pos _).ne' three_ne_zero (c := 1)).2
        (by simpa only [IPGame.bestCount, one_mul, Nat.mul_comm] using (hA a).2 ha)

end SimOracle

/-! ### Main equivalences and `IP ⊆ AM[poly]` -/

/-- **Dynamic oracle-model equivalence**: for every polynomial-time query budget `q : ℕ → ℕ`,
`IPPolyQueryBounded enc q` coincides with `IPPolyRounds enc (fun n => 2 * q n)`. -/
theorem IPPolyQueryBounded_eq_IPPolyRounds {enc : α ↪ List Bool} {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    IPPolyQueryBounded enc q = IPPolyRounds enc (fun n => 2 * q n) :=
  le_antisymm (IPPolyQueryBounded_subset_IPPolyRounds hq)
    (IPPolyRounds_subset_IPPolyQueryBounded hq)

/-- **Oracle-model `IP[k]` equals `IP[2 * q]`**: oracle-PPT verifiers making at most `q` queries
decide exactly `IPk enc (2 * q)`. -/
theorem IPQueryBounded_eq_IPk (enc : α ↪ List Bool) (q : ℕ) :
    IPQueryBounded enc q = IPk enc (2 * q) :=
  (IPPolyQueryBounded_eq_IPPolyRounds (.const q)).trans (IPk_eq_IPPolyRounds (2 * q)).symm

/-- **Oracle-model `IP[k]` equals `IP[2 * q + 1]`**: appending one final verifier move does not
change the class. -/
theorem IPQueryBounded_eq_IPk_odd (enc : α ↪ List Bool) (q : ℕ) :
    IPQueryBounded enc q = IPk enc (2 * q + 1) :=
  (IPQueryBounded_eq_IPk enc q).trans (IPk_two_mul_add_one_eq q).symm

/-- Zero-query oracle-PPT interactive proofs coincide with `BPP`. -/
theorem IPQueryBounded_zero (enc : α ↪ List Bool) :
    IPQueryBounded enc 0 = BPP enc :=
  (IPQueryBounded_eq_IPk enc 0).trans (IPk_zero_eq_BPP enc)

/-- **Babai–Moran–Goldwasser–Sipser for oracle verifiers**: every constant non-zero query budget
`1 ≤ q` collapses `IPQueryBounded enc q` to `AM enc`. -/
theorem IPQueryBounded_eq_AM (enc : α ↪ List Bool) {q : ℕ} (hq : 1 ≤ q) :
    IPQueryBounded enc q = AM enc :=
  (IPQueryBounded_eq_IPk enc q).trans (IPk_eq_AM (by omega))

/-- **Goldwasser–Sipser without round collapse for oracle verifiers**: every `q(n)`-query
oracle-PPT interactive proof sits in `AM[2 * q(n) + 2]`. -/
theorem IPPolyQueryBounded_subset_AMPolyRounds {enc : α ↪ List Bool} {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    IPPolyQueryBounded enc q ⊆ AMPolyRounds enc (fun n => 2 * q n + 2) :=
  (IPPolyQueryBounded_subset_IPPolyRounds hq).trans
    (IPPolyRounds_subset_AMPolyRounds (fun n => 2 * q n))

/-- **Every problem in `IP` admits a dynamic public-coin `AM[k(n)]` protocol** with a
polynomial-time round count `k`. -/
theorem IP_subset_AMPolyRounds {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ IP enc) :
    ∃ k : ℕ → ℕ, ComputableInPolyTime k encUnary encUnary ∧ A ∈ AMPolyRounds enc k :=
  let ⟨c, d, hq⟩ := IP_subset_exists_IPPolyQueryBounded hA
  ⟨fun n => 2 * (c * (n + 1) ^ d) + 2, by polytime,
    IPPolyQueryBounded_subset_AMPolyRounds (by polytime) hq⟩

end Cslib.Complexity
