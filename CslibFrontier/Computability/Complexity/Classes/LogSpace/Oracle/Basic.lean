/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
public import Mathlib.Order.RelSeries

/-!
# Native Ruzzo–Simon–Tompa oracle machines for `NL^O`

This module defines nondeterministic logarithmic space relative to a language oracle
`O : Set (List Bool)` (`Cslib.Complexity.NLWithOracle`) on the library's native multi-tape oracle
machine `Turing.MultiTapeMachine k Bool State Unit Set`, together with `NL^{NL}`
(`Cslib.Complexity.NLWithNLOracle`) and the unrelativized lower bounds `NL ⊆ NL^O`, `O ∈ NL^O`,
and `Oᶜ ∈ NL^O`.

## Oracle space convention (Ruzzo–Simon–Tompa deterministic queries)

* The input tape is read-only and uncharged; the output tape is write-only and uncharged.
* The `k` work tapes obey the native visited-cell bound `c * (Nat.log2 (enc a).length + 1)` along
  every computation prefix (`Cslib.Complexity.OracleRunsInSpace`).
* The single oracle channel `()` has an uncharged write-only query buffer cleared upon query
  submission, and a one-bit reply installed at answer cell `0` with fixed answer head
  `answerPos = 0`.
* Every branch halts within a per-input step bound (`Cslib.Complexity.OracleRunsInTime`), matching
  the all-branches halting convention of `Cslib.Complexity.NL`.
* **Deterministic query writing (`Cslib.Complexity.DeterministicWhileQuerying`)**: whenever a
  reachable running configuration has a nonempty query buffer, its set of permitted actions is a
  subsingleton, ruling out nondeterministic guessing onto the uncharged oracle tape of
  [Ladner and Lynch][LadnerLynch1976] (following the Ruzzo–Simon–Tompa deterministic-query
  restriction).

## Main definitions

* `Cslib.Complexity.OracleStep`, `Cslib.Complexity.OracleRunPath`,
  `Cslib.Complexity.OracleComputationPath`.
* `Cslib.Complexity.OracleRunsInSpace`, `Cslib.Complexity.OracleRunsInTime`,
  `Cslib.Complexity.OracleAccepts`, `Cslib.Complexity.DeterministicWhileQuerying`,
  `Cslib.Complexity.DecidesInSpaceWithOracle`.
* `Cslib.Complexity.NLWithOracle`, `Cslib.Complexity.NLWithNLOracle`.

## Main results

* `Cslib.Complexity.NL_subset_NLWithOracle`, `Cslib.Complexity.NL_subset_NLWithNLOracle`.
* `Cslib.Complexity.oracle_mem_NLWithOracle`, `Cslib.Complexity.compl_oracle_mem_NLWithOracle`.

## References

* [R. E. Ladner, N. A. Lynch, *Relativization of Questions About Log Space
  Computability*][LadnerLynch1976]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Native Ruzzo–Simon–Tompa oracle execution -/

section OracleModel

variable {k : ℕ} {State : Type}

/-- One nondeterministic step of a multi-tape oracle machine `M` relative to the language oracle
`O : Set (List Bool)`: halted configurations self-loop, `.step` transitions update tapes and
append to the write-only query buffer, and `.query () nxt` installs the one-bit oracle reply
`[b]` (with `b = true ↔ queryBuffer ∈ O`), clears the query buffer, and resets `answerPos` to
`0`. -/
@[expose] def OracleStep (M : MultiTapeMachine k Bool State Unit Set) (O : Set (List Bool))
    {input : List Bool} (cfg next : MultiTapeMachine.Config k Bool State Unit input) : Prop :=
  match cfg.tapes.state with
  | none => next = cfg
  | some q =>
    ∃ act ∈ M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols,
      match act with
      | .step action qsym amov => next = cfg.step action qsym amov
      | .query () nxt =>
        ∃ b : Bool, (b = true ↔ (cfg.channels ()).queryBuffer ∈ O) ∧
          next = cfg.receive () nxt [b]

/-- Finite paths of `OracleStep` on a fixed input word. -/
abbrev OracleRunPath (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) :=
  RelSeries ({(c, c') | OracleStep (input := input) M O c c'} : SetRel _ _)

/-- A finite computation path of `M` relative to `O` starting from `M.initialConfig input`. -/
structure OracleComputationPath (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) where
  /-- The underlying sequence of configurations. -/
  toRunPath : OracleRunPath M O input
  /-- The path starts at the machine's initial configuration on `input`. -/
  head_eq : toRunPath.head = M.initialConfig input

/-- The last configuration of an oracle computation path. -/
@[expose] def OracleComputationPath.last {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {input : List Bool} (p : OracleComputationPath M O input) :
    MultiTapeMachine.Config k Bool State Unit input :=
  p.toRunPath.last

/-- The number of steps taken by an oracle computation path. -/
@[expose] def OracleComputationPath.time {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {input : List Bool} (p : OracleComputationPath M O input) : ℕ :=
  p.toRunPath.length

/-- Work-tape positions visited on tape `i` along an oracle run path. -/
@[expose] def oracleVisitedByTapeHead {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {input : List Bool} (p : OracleRunPath M O input) (i : Fin k) :
    Finset ℤ :=
  Finset.univ.image fun j : Fin (p.length + 1) => (p j).tapes.workTapePos i

/-- Total number of distinct work-tape cells visited along an oracle run path. The read-only input
tape, write-only output tape, and write-only oracle query buffer are not charged. -/
@[expose] def oracleSpace {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {input : List Bool} (p : OracleRunPath M O input) : ℕ :=
  ∑ i : Fin k, (oracleVisitedByTapeHead p i).card

/-- Every computation prefix of `M` on `input` relative to `O` visits at most `s` work-tape cells
and keeps the one-bit oracle answer head at cell `0`. -/
@[expose] def OracleRunsInSpace (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) (s : ℕ) : Prop :=
  ∀ p : OracleComputationPath M O input,
    oracleSpace p.toRunPath ≤ s ∧
    ∀ j : Fin (p.toRunPath.length + 1), ((p.toRunPath j).channels ()).answerPos = 0

/-- Every computation path of `M` on `input` relative to `O` of at least `t` steps has halted. -/
@[expose] def OracleRunsInTime (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) (t : ℕ) : Prop :=
  ∀ p : OracleComputationPath M O input, t ≤ p.time → p.last.tapes.Halted

/-- Some computation path of `M` on `input` relative to `O` halts with output `[true]`. -/
@[expose] def OracleAccepts (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) : Prop :=
  ∃ p : OracleComputationPath M O input, p.last.tapes.Halted ∧ p.last.tapes.output = [true]

/-- **Ruzzo–Simon–Tompa deterministic query-writing condition**: whenever a reachable running
configuration on `input` has a nonempty query buffer, at most one transition is permitted. -/
@[expose] def DeterministicWhileQuerying (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (input : List Bool) : Prop :=
  ∀ (p : OracleComputationPath M O input) (q : State),
    p.last.tapes.state = some q →
    (p.last.channels ()).queryBuffer ≠ [] →
    (M.tr q p.last.tapes.inputSymbol p.last.tapes.workTapeSymbols
      p.last.answerSymbols).Subsingleton

/-- `M` decides `A` (under `enc`) relative to oracle `O` within work space `s` under the
Ruzzo–Simon–Tompa deterministic-query convention and all-branches halting. -/
@[expose] def DecidesInSpaceWithOracle {α : Type} (M : MultiTapeMachine k Bool State Unit Set)
    (O : Set (List Bool)) (enc : α ↪ List Bool) (A : Set α) (s : α → ℕ) : Prop :=
  ∀ a,
    OracleRunsInSpace M O (enc a) (s a) ∧
    (∃ t, OracleRunsInTime M O (enc a) t) ∧
    DeterministicWhileQuerying M O (enc a) ∧
    (a ∈ A ↔ OracleAccepts M O (enc a))

/-- Nondeterministic logarithmic space relative to a language oracle `O : Set (List Bool)`, under
the Ruzzo–Simon–Tompa deterministic-query convention (`NL^O`). -/
@[expose] def NLWithOracle {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ),
    DecidesInSpaceWithOracle M O enc A fun a => c * (Nat.log2 (enc a).length + 1)}

/-- Nondeterministic logarithmic space relative to an `NL` oracle (`NL^{NL}`). -/
@[expose] def NLWithNLOracle {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NL encBits, NLWithOracle O enc

end OracleModel

/-! ### Lower bounds: `NL ⊆ NL^O`, `O ∈ NL^O`, and `Oᶜ ∈ NL^O` -/

section LowerBounds

private def liftNTM {k : ℕ} {State : Type} (ntm : MultiTapeNTM k Bool State) :
    MultiTapeMachine k Bool State Unit Set where
  initial := ntm.q₀
  tr q sym work _ :=
    {act | ∃ a, ntm.Tr q sym work a ∧ act = .step a (fun _ => none) (fun _ => 0)}

private theorem liftNTM_step_iff {k : ℕ} {State : Type} (ntm : MultiTapeNTM k Bool State)
    (O : Set (List Bool)) {input : List Bool}
    (cfg next : MultiTapeMachine.Config k Bool State Unit input) :
    OracleStep (liftNTM ntm) O cfg next ↔
      ntm.Step cfg.tapes next.tapes ∧ next.channels = cfg.channels := by
  cases hs : cfg.tapes.state with
  | none =>
    simp only [OracleStep, MultiTapeNTM.Step, hs]
    exact ⟨fun h => ⟨congrArg Config.tapes h, congrArg Config.channels h⟩,
      fun ⟨ht, hc⟩ => Config.ext ht hc⟩
  | some q =>
    simp only [OracleStep, MultiTapeNTM.Step, liftNTM, Set.mem_ofPred_eq, hs]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, funext fun _ => by simp [Config.step]⟩
    · rintro ⟨⟨a, ha, ht⟩, hc⟩
      refine ⟨.step a (fun _ => none) (fun _ => 0), ⟨a, ha, rfl⟩, Config.ext ht ?_⟩
      simpa [Config.step] using hc

private theorem liftNTM_to_ntm {k : ℕ} {State : Type} (ntm : MultiTapeNTM k Bool State)
    (O : Set (List Bool)) {input : List Bool} (p : OracleComputationPath (liftNTM ntm) O input) :
    ∃ (q : ntm.ComputationPath input) (hlen : q.toRunPath.length = p.toRunPath.length),
      (∀ j : Fin (p.toRunPath.length + 1), (p.toRunPath j).channels = fun _ => {}) ∧
      (∀ j : Fin (p.toRunPath.length + 1),
        q.toRunPath ⟨j.val, hlen.symm ▸ j.isLt⟩ = (p.toRunPath j).tapes) := by
  obtain ⟨r, hr⟩ := p
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    simp only [RelSeries.head_singleton] at hr
    subst hr
    exact ⟨⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  | snoc r c hstep ih =>
    simp only [RelSeries.head_snoc] at hr
    obtain ⟨q, hlen, hch, htap⟩ := ih hr
    obtain ⟨hst, hce⟩ := (liftNTM_step_iff ntm O r.last c).mp hstep
    have hqstep : ntm.Step q.toRunPath.last c.tapes := by
      have hfin : Fin.last q.toRunPath.length =
          ⟨(Fin.last r.length).val, hlen.symm ▸ (Fin.last r.length).isLt⟩ :=
        Fin.ext (by simp [hlen])
      have hl : q.toRunPath.last = r.last.tapes := by
        simpa only [RelSeries.last, hfin] using htap (Fin.last r.length)
      exact hl.symm ▸ hst
    refine ⟨⟨q.toRunPath.snoc c.tapes hqstep, (RelSeries.head_snoc ..).trans q.head_eq⟩,
      by simp [hlen], fun j => ?_, fun j => ?_⟩
    · have hjle : j.val ≤ r.length + 1 := Nat.le_of_lt_succ (by simpa using j.isLt)
      rcases lt_or_eq_of_le hjle with hlt | heq
      · have hj : j = Fin.cast (by simp) (Fin.castSucc ⟨j.val, hlt⟩) := Fin.ext rfl
        rw [hj]
        change ((r.snoc c hstep) _).channels = _
        rw [RelSeries.snoc_cast_castSucc]
        exact hch ⟨j.val, hlt⟩
      · have hj : j = Fin.last (r.snoc c hstep).length := Fin.ext (by simp [heq])
        rw [hj]
        change (r.snoc c hstep).last.channels = _
        rw [RelSeries.last_snoc]
        exact hce.trans (hch (Fin.last r.length))
    · have hjle : j.val ≤ r.length + 1 := Nat.le_of_lt_succ (by simpa using j.isLt)
      rcases lt_or_eq_of_le hjle with hlt | heq
      · have hjr : j = Fin.cast (by simp) (Fin.castSucc ⟨j.val, hlt⟩) := Fin.ext rfl
        have hjq : (⟨j.val, by simp [hlen]; omega⟩ :
            Fin ((q.toRunPath.snoc c.tapes hqstep).length + 1)) =
            Fin.cast (by simp) (Fin.castSucc ⟨j.val, hlen.symm ▸ hlt⟩) := Fin.ext rfl
        change (q.toRunPath.snoc c.tapes hqstep) _ = ((r.snoc c hstep) j).tapes
        calc (q.toRunPath.snoc c.tapes hqstep) _
            = (q.toRunPath.snoc c.tapes hqstep)
                (Fin.cast (by simp) (Fin.castSucc ⟨j.val, hlen.symm ▸ hlt⟩)) := congrArg _ hjq
          _ = q.toRunPath ⟨j.val, hlen.symm ▸ hlt⟩ := RelSeries.snoc_cast_castSucc ..
          _ = (r ⟨j.val, hlt⟩).tapes := htap ⟨j.val, hlt⟩
          _ = ((r.snoc c hstep) (Fin.cast (by simp) (Fin.castSucc ⟨j.val, hlt⟩))).tapes :=
              (congrArg Config.tapes (RelSeries.snoc_cast_castSucc r c hstep ⟨j.val, hlt⟩)).symm
          _ = ((r.snoc c hstep) j).tapes :=
              (congrArg (fun x => ((r.snoc c hstep) x).tapes) hjr).symm
      · have hjr : j = Fin.last (r.snoc c hstep).length := Fin.ext (by simp [heq])
        have hjq : (⟨j.val, by simp [hlen]; omega⟩ :
            Fin ((q.toRunPath.snoc c.tapes hqstep).length + 1)) =
            Fin.last (q.toRunPath.snoc c.tapes hqstep).length := Fin.ext (by simp [heq, hlen])
        change (q.toRunPath.snoc c.tapes hqstep) _ = ((r.snoc c hstep) j).tapes
        calc (q.toRunPath.snoc c.tapes hqstep) _
            = (q.toRunPath.snoc c.tapes hqstep).last := congrArg _ hjq
          _ = c.tapes := RelSeries.last_snoc ..
          _ = (r.snoc c hstep).last.tapes :=
              (congrArg Config.tapes (RelSeries.last_snoc r c hstep)).symm
          _ = ((r.snoc c hstep) j).tapes :=
              (congrArg (fun x => ((r.snoc c hstep) x).tapes) hjr).symm

private theorem ntm_to_liftNTM {k : ℕ} {State : Type} (ntm : MultiTapeNTM k Bool State)
    (O : Set (List Bool)) {input : List Bool} (q : ntm.ComputationPath input) :
    ∃ p : OracleComputationPath (liftNTM ntm) O input, p.last.tapes = q.last := by
  obtain ⟨r, hr⟩ := q
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    simp only [RelSeries.head_singleton] at hr
    subst hr
    exact ⟨⟨RelSeries.singleton _ ((liftNTM ntm).initialConfig input), rfl⟩, rfl⟩
  | snoc r c hstep ih =>
    simp only [RelSeries.head_snoc] at hr
    obtain ⟨p, hlast⟩ := ih hr
    have hstep' : OracleStep (liftNTM ntm) O p.last ⟨c, p.last.channels⟩ :=
      (liftNTM_step_iff ntm O p.last ⟨c, p.last.channels⟩).mpr ⟨hlast.symm ▸ hstep, rfl⟩
    exact ⟨⟨p.toRunPath.snoc ⟨c, p.last.channels⟩ hstep',
      (RelSeries.head_snoc ..).trans p.head_eq⟩, by
      simp [OracleComputationPath.last, RelSeries.last_snoc]⟩

/-- **Unrelativized `NL` lies inside `NL^O` for every oracle `O`**: an ordinary `MultiTapeNTM`
embeds without oracle actions, so its query buffer stays empty and `DeterministicWhileQuerying`
holds vacuously. -/
theorem NL_subset_NLWithOracle {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool) :
    NL enc ⊆ NLWithOracle O enc := by
  rintro A ⟨k, State, hfin, ntm, c, hrec, htime⟩
  refine ⟨k, State, hfin, liftNTM ntm, c, fun a => ⟨fun p => ?_, ?_, fun p q _ hne => ?_, ?_⟩⟩
  · obtain ⟨q, hlen, hch, htap⟩ := liftNTM_to_ntm ntm O p
    refine ⟨?_, fun j => by simp [hch j]⟩
    have hvis (i : Fin k) : oracleVisitedByTapeHead p.toRunPath i =
        MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i := by
      ext z
      simp only [oracleVisitedByTapeHead, MultiTapeNTM.RunPath.visitedByTapeHead,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, by simpa [htap j] using hj⟩,
        fun ⟨j, hj⟩ => ⟨⟨j.val, hlen ▸ j.isLt⟩, by simpa [htap ⟨j.val, hlen ▸ j.isLt⟩] using hj⟩⟩
    have hsp : oracleSpace p.toRunPath = MultiTapeNTM.RunPath.space q.toRunPath := by
      unfold oracleSpace MultiTapeNTM.RunPath.space MultiTapeNTM.RunPath.spaceUsedByTape
      simp only [hvis]
    rw [hsp]
    exact (hrec a).1 q
  · obtain ⟨t, ht⟩ := htime a
    refine ⟨t, fun p hp => ?_⟩
    obtain ⟨q, hlen, -, htap⟩ := liftNTM_to_ntm ntm O p
    have hl : q.last = p.last.tapes := by
      have hfin : Fin.last q.toRunPath.length =
          ⟨(Fin.last p.toRunPath.length).val, hlen.symm ▸ (Fin.last p.toRunPath.length).isLt⟩ :=
        Fin.ext (by simp [hlen])
      simpa only [OracleComputationPath.last, RelSeries.last, hfin] using
        htap (Fin.last p.toRunPath.length)
    exact hl ▸ ht q (by
      dsimp only [OracleComputationPath.time] at hp
      change t ≤ q.toRunPath.length
      omega)
  · obtain ⟨-, -, hch, -⟩ := liftNTM_to_ntm ntm O p
    exact (hne (by simp [OracleComputationPath.last, RelSeries.last, hch])).elim
  · rw [(hrec a).2]
    refine ⟨fun ⟨q, hhalt, hout⟩ => ?_, fun ⟨p, hhalt, hout⟩ => ?_⟩
    · obtain ⟨p, hlast⟩ := ntm_to_liftNTM ntm O q
      exact ⟨p, hlast ▸ hhalt, hlast ▸ hout⟩
    · obtain ⟨q, hlen, -, htap⟩ := liftNTM_to_ntm ntm O p
      have hl : q.last = p.last.tapes := by
        have hfin : Fin.last q.toRunPath.length =
            ⟨(Fin.last p.toRunPath.length).val, hlen.symm ▸ (Fin.last p.toRunPath.length).isLt⟩ :=
          Fin.ext (by simp [hlen])
        simpa only [OracleComputationPath.last, RelSeries.last, hfin] using
          htap (Fin.last p.toRunPath.length)
      exact ⟨q, hl ▸ hhalt, hl ▸ hout⟩

/-- Every problem in `NL` belongs to `NL^{NL}`. -/
theorem NL_subset_NLWithNLOracle {α : Type} (enc : α ↪ List Bool) :
    NL enc ⊆ NLWithNLOracle enc := by
  have hempty : (∅ : Set (List Bool)) ∈ NL encBits :=
    L_subset_NL ⟨fun _ => false, ComputableInLogSpace.const false, by simp⟩
  exact (NL_subset_NLWithOracle ∅ enc).trans
    (Set.subset_biUnion_of_mem (u := fun O => NLWithOracle O enc) hempty)

/-- A deterministic zero-work-tape oracle machine copying `input` to the query buffer, submitting
the query, and outputting `[b != neg]`. -/
private def querySelfMachine (neg : Bool) : MultiTapeMachine 0 Bool Bool Unit Set where
  initial := false
  tr q sym _ ans :=
    match q with
    | false =>
      match sym with
      | some b =>
        {.step ⟨1, Fin.elim0, none, some false⟩ (fun _ => some b) (fun _ => 0)}
      | none => {.query () true}
    | true =>
      {.step ⟨0, Fin.elim0, some ((ans ()).getD false != neg), none⟩
        (fun _ => none) (fun _ => 0)}

private def querySelfCopyCfg (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    MultiTapeMachine.Config 0 Bool Bool Unit w where
  tapes := ⟨some false, ⟨i + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩
  channels := fun _ => ⟨w.take i, [], 0⟩

private theorem querySelfMachine_step_det (neg : Bool) (O : Set (List Bool)) (w : List Bool)
    (i : ℕ) (hi : i < w.length) (next : MultiTapeMachine.Config 0 Bool Bool Unit w) :
    OracleStep (querySelfMachine neg) O (querySelfCopyCfg w i hi.le) next ↔
      next = querySelfCopyCfg w (i + 1) hi := by
  have hsym : (querySelfCopyCfg w i hi.le).tapes.inputSymbol = some w[i] := by
    simp only [querySelfCopyCfg, Cfg.inputSymbol_eq_inputAt, inputAt_eq_getD,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have hstep_eq : (querySelfCopyCfg w i hi.le).step ⟨1, Fin.elim0, none, some false⟩
      (fun _ => some w[i]) (fun _ => 0) = querySelfCopyCfg w (i + 1) hi := by
    refine Config.ext (Cfg.ext rfl ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl)
      (funext fun ⟨⟩ => ?_)
    · apply Fin.ext
      have hv := val_moveInputPos_eq (⟨i + 1, by omega⟩ : Fin (w.length + 2)) 1
      change (moveInputPos ⟨i + 1, _⟩ (1 : SignType)).val = i + 2
      have h1 : ((1 : SignType) : ℤ) = 1 := rfl
      rw [h1] at hv
      dsimp only at hv
      omega
    · have h0 : ((0 : SignType) : ℤ) = 0 := rfl
      simp only [Config.step, querySelfCopyCfg, Option.toList_some, h0, add_zero]
      rw [List.take_succ_eq_append_getElem hi]
  unfold OracleStep
  dsimp only [querySelfCopyCfg]
  change (∃ act ∈ (querySelfMachine neg).tr false
    (querySelfCopyCfg w i hi.le).tapes.inputSymbol _ _, _) ↔ _
  rw [hsym]
  simp only [querySelfMachine, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h => h.trans hstep_eq, fun h => h.trans hstep_eq.symm⟩

private theorem querySelfMachine_step_submit (neg : Bool) (O : Set (List Bool)) (w : List Bool)
    (next : MultiTapeMachine.Config 0 Bool Bool Unit w) :
    OracleStep (querySelfMachine neg) O (querySelfCopyCfg w w.length le_rfl) next ↔
      next = ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
        fun _ => ⟨[], [open scoped Classical in decide (w ∈ O)], 0⟩⟩ := by
  classical
  have hsym : (querySelfCopyCfg w w.length le_rfl).tapes.inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr rfl)
  unfold OracleStep
  dsimp only [querySelfCopyCfg]
  change (∃ act ∈ (querySelfMachine neg).tr false
    (querySelfCopyCfg w w.length le_rfl).tapes.inputSymbol _ _, _) ↔ _
  rw [hsym]
  simp only [querySelfMachine, Set.mem_singleton_iff, exists_eq_left, List.take_length]
  refine ⟨fun ⟨b, hb, hnext⟩ => ?_, fun hnext => ⟨decide (w ∈ O), by simp, ?_⟩⟩
  · have hbe : b = decide (w ∈ O) := by cases b <;> simp_all
    subst hbe
    exact hnext.trans (Config.ext rfl (funext fun ⟨⟩ => rfl))
  · exact hnext.trans (Config.ext rfl (funext fun ⟨⟩ => rfl))

private theorem querySelfMachine_step_finish (neg : Bool) (O : Set (List Bool)) (w : List Bool)
    (next : MultiTapeMachine.Config 0 Bool Bool Unit w) :
    OracleStep (querySelfMachine neg) O
      ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
        fun _ => ⟨[], [open scoped Classical in decide (w ∈ O)], 0⟩⟩ next ↔
      next = ⟨⟨none, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0,
        [open scoped Classical in (decide (w ∈ O) != neg)]⟩,
        fun _ => ⟨[], [open scoped Classical in decide (w ∈ O)], 0⟩⟩ := by
  classical
  let cfg₁ : MultiTapeMachine.Config 0 Bool Bool Unit w :=
    ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
      fun _ => ⟨[], [decide (w ∈ O)], 0⟩⟩
  have hans : cfg₁.answerSymbols () = some (decide (w ∈ O)) := by
    simp [cfg₁, Config.answerSymbols, Channel.answerSymbol]
  have hcfg : cfg₁.step ⟨0, Fin.elim0, some ((decide (w ∈ O)) != neg), none⟩
        (fun _ => none) (fun _ => 0) =
      ⟨⟨none, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, [decide (w ∈ O) != neg]⟩,
        fun _ => ⟨[], [decide (w ∈ O)], 0⟩⟩ := by
    refine Config.ext (Cfg.ext rfl (Fin.ext ?_) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (by simp [cfg₁, Config.step, Action.apply]))
      (funext fun ⟨⟩ => by simp [cfg₁, Config.step])
    have hv := val_moveInputPos_eq (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) 0
    have h0 : ((0 : SignType) : ℤ) = 0 := rfl
    rw [h0] at hv
    dsimp only at hv
    change (moveInputPos ⟨w.length + 1, _⟩ (0 : SignType)).val = w.length + 1
    omega
  change OracleStep (querySelfMachine neg) O cfg₁ next ↔ _
  unfold OracleStep
  dsimp only [cfg₁]
  simp only [querySelfMachine, Set.mem_singleton_iff, exists_eq_left]
  change (next = cfg₁.step ⟨0, Fin.elim0, some ((cfg₁.answerSymbols ()).getD false != neg), none⟩
    (fun _ => none) (fun _ => 0)) ↔ _
  rw [hans, Option.getD_some, hcfg]

private theorem querySelfMachine_prefix (neg : Bool) (O : Set (List Bool)) (w : List Bool)
    (p : OracleComputationPath (querySelfMachine neg) O w) :
    ∀ j : Fin (p.toRunPath.length + 1),
      (∃ hj : j.val ≤ w.length, p.toRunPath j = querySelfCopyCfg w j.val hj) ∨
      (j.val = w.length + 1 ∧ p.toRunPath j =
        ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
          fun _ => ⟨[], [open scoped Classical in decide (w ∈ O)], 0⟩⟩) ∨
      (w.length + 2 ≤ j.val ∧ p.toRunPath j =
        ⟨⟨none, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0,
          [open scoped Classical in (decide (w ∈ O) != neg)]⟩,
          fun _ => ⟨[], [open scoped Classical in decide (w ∈ O)], 0⟩⟩) := by
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    refine .inl ⟨Nat.zero_le _, ?_⟩
    change p.toRunPath.head = _
    rw [p.head_eq]
    exact Config.ext (Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl)
      (funext fun ⟨⟩ => rfl)
  | succ j ih =>
    have hstep : OracleStep (querySelfMachine neg) O
        (p.toRunPath ⟨j, by omega⟩) (p.toRunPath ⟨j + 1, hj⟩) := p.toRunPath.step ⟨j, by omega⟩
    rcases ih (by omega) with ⟨hjl, heq⟩ | ⟨hjl, heq⟩ | ⟨hjl, heq⟩
    · rw [heq] at hstep
      rcases lt_or_eq_of_le hjl with hlt | rfl
      · exact .inl ⟨hlt, (querySelfMachine_step_det neg O w j hlt _).mp hstep⟩
      · exact .inr (.inl ⟨rfl, (querySelfMachine_step_submit neg O w _).mp hstep⟩)
    · rw [heq] at hstep
      dsimp only at hjl
      exact .inr (.inr ⟨by dsimp only; omega, (querySelfMachine_step_finish neg O w _).mp hstep⟩)
    · rw [heq] at hstep
      dsimp only at hjl
      exact .inr (.inr ⟨by dsimp only; omega, hstep⟩)

private theorem querySelfMachine_build_copy (neg : Bool) (O : Set (List Bool)) (w : List Bool) :
    ∀ m (hm : m ≤ w.length), ∃ p : OracleComputationPath (querySelfMachine neg) O w,
      p.last = querySelfCopyCfg w m hm := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨⟨RelSeries.singleton _ ((querySelfMachine neg).initialConfig w), rfl⟩, ?_⟩
    exact Config.ext (Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl)
      (funext fun ⟨⟩ => rfl)
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hs : OracleStep (querySelfMachine neg) O p.toRunPath.last
        (querySelfCopyCfg w (m + 1) hm) := by
      change OracleStep (querySelfMachine neg) O p.last _
      rw [hp]
      exact (querySelfMachine_step_det neg O w m hm _).mpr rfl
    exact ⟨⟨p.toRunPath.snoc _ hs, (RelSeries.head_snoc ..).trans p.head_eq⟩,
      RelSeries.last_snoc p.toRunPath _ hs⟩

private theorem querySelfMachine_decides (neg : Bool) (O : Set (List Bool)) :
    DecidesInSpaceWithOracle (querySelfMachine neg) O encBits
      (if neg then Oᶜ else O) (fun w => 0 * (Nat.log2 (encBits w).length + 1)) := by
  classical
  intro w
  refine ⟨fun p => ⟨by simp [oracleSpace], fun j => ?_⟩,
    ⟨w.length + 2, fun p hp => ?_⟩, fun p q _ _ => ?_, ?_⟩
  · rcases querySelfMachine_prefix neg O w p j with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [h, querySelfCopyCfg]
  · dsimp only [OracleComputationPath.time] at hp
    rcases querySelfMachine_prefix neg O w p (Fin.last p.toRunPath.length) with
      ⟨hle, _⟩ | ⟨heq, _⟩ | ⟨_, h⟩
    · simp only [Fin.val_last] at hle; omega
    · simp only [Fin.val_last] at heq; omega
    · simp [OracleComputationPath.last, RelSeries.last, h, Cfg.Halted]
  · cases q <;> cases p.last.tapes.inputSymbol <;>
      simp [querySelfMachine, Set.subsingleton_singleton]
  · refine ⟨fun hw => ?_, fun ⟨p, hhalt, hout⟩ => ?_⟩
    · obtain ⟨p0, hp0⟩ := querySelfMachine_build_copy neg O w w.length le_rfl
      have hsub : OracleStep (querySelfMachine neg) O p0.toRunPath.last
          ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
            fun _ => ⟨[], [decide (w ∈ O)], 0⟩⟩ := by
        change OracleStep (querySelfMachine neg) O p0.last _
        rw [hp0]
        exact (querySelfMachine_step_submit neg O w _).mpr rfl
      let p1 : OracleComputationPath (querySelfMachine neg) O w :=
        ⟨p0.toRunPath.snoc _ hsub, (RelSeries.head_snoc ..).trans p0.head_eq⟩
      have hfin : OracleStep (querySelfMachine neg) O p1.toRunPath.last
          ⟨⟨none, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, [decide (w ∈ O) != neg]⟩,
            fun _ => ⟨[], [decide (w ∈ O)], 0⟩⟩ := by
        have hp1 : p1.toRunPath.last =
            ⟨⟨some true, ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩,
              fun _ => ⟨[], [decide (w ∈ O)], 0⟩⟩ := RelSeries.last_snoc p0.toRunPath _ hsub
        rw [hp1]
        exact (querySelfMachine_step_finish neg O w _).mpr rfl
      refine ⟨⟨p1.toRunPath.snoc _ hfin, (RelSeries.head_snoc ..).trans p1.head_eq⟩,
        by simp [OracleComputationPath.last, Cfg.Halted], ?_⟩
      cases neg <;> simp_all [OracleComputationPath.last]
    · rcases querySelfMachine_prefix neg O w p (Fin.last p.toRunPath.length) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · simp [OracleComputationPath.last, RelSeries.last, h, querySelfCopyCfg, Cfg.Halted] at hhalt
      · simp [OracleComputationPath.last, RelSeries.last, h, Cfg.Halted] at hhalt
      · simp only [OracleComputationPath.last, RelSeries.last, h, List.cons.injEq, and_true] at hout
        cases neg <;> simp_all

/-- **Every oracle language lies in `NL^O`**: a zero-work-tape deterministic oracle machine copies
the input verbatim onto the uncharged write-only query buffer and outputs the oracle answer. -/
theorem oracle_mem_NLWithOracle (O : Set (List Bool)) : O ∈ NLWithOracle O encBits :=
  ⟨0, Bool, inferInstance, querySelfMachine false, 0, by
    simpa using querySelfMachine_decides false O⟩

/-- **The complement of every oracle language lies in `NL^O`**. -/
theorem compl_oracle_mem_NLWithOracle (O : Set (List Bool)) : Oᶜ ∈ NLWithOracle O encBits :=
  ⟨0, Bool, inferInstance, querySelfMachine true, 0, by
    simpa using querySelfMachine_decides true O⟩

end LowerBounds

end Cslib.Complexity
