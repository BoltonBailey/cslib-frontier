/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration.Basic
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.SuppCases

/-!
# BCS-to-state-restoration prover reduction and coupled handler analysis

Constructs the explicit `ProbOracleComp` state-restoration prover `bcsToSRProver` simulating a
two-channel BCS random-oracle prover-and-verifier execution in at most `t_FS + r` state-restoration
queries (`isQueryBounded_bcsToSRProver`), together with the identical-until-bad coupling between
the lazy BCS random oracle (`bcsSRMemHandler`, projecting onto `bcsMemoize`) and the
state-restoration-backed handler (`bcsSRCoupledHandler`, projecting onto `sriopHandler`)
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Version 1.2 (2026-03-25), Chapter 25
Construction 25.2.3 and Lemma 25.2.2, printed pp. 278–280 / PDF pp. 294–296; Chapter 26
Construction 26.1.3 and Lemma 26.1.2, printed pp. 288–290 / PDF pp. 304–306).

## Implementation notes

* **Named state and invariants:** `BCSSRState` packages the Merkle trace `mt`, Fiat–Shamir trace
  `fs`, and unlocked prefix list `unlocked`; `BCSCoupledInv` and `WellFormedFSQuery` are
  `Prop`-valued structures with named fields avoiding nested product/conjunction projections.
* **Identical-until-bad decomposition:** `bcsSRStepWith` parameterizes one oracle step by its
  well-formed Fiat–Shamir response handler (an inlined uniform-challenge step in `bcsSRMemHandler`
  vs. `sriopHandler` in `bcsSRCoupledHandler`) wrapped with `withBadFlag`. Under `BCSCoupledInv`,
  every well-formed prefix is unlocked so both steps agree; once `BCSCoupledInv` fails, both steps
  deterministically raise `FlagBad`.
* **Two-budget bad-event accounting:** `toOuterMeasure_run_bcsSRMemHandler_bad_le` applies
  `OracleComp.toOuterMeasure_bad_le_two_budgets` to separate Merkle forbidden-digest hits
  (`3 * |mt| + r * |fs|` targets) from out-of-order Fiat–Shamir guesses (`|fs|` targets).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.WellFormedFSQuery`, `Cslib.Crypto.Protocols.BCS.bcsToSRHandler`,
  `Cslib.Crypto.Protocols.BCS.bcsToSRProver`: well-formed Fiat–Shamir chain predicate, stateful
  oracle-translation handler, and explicit `ProbOracleComp` state-restoration prover simulating a
  two-channel BCS prover-and-verifier execution.
* `Cslib.Crypto.Protocols.BCS.BCSSRState`, `Cslib.Crypto.Protocols.BCS.BCSCoupledInv`,
  `Cslib.Crypto.Protocols.BCS.bcsSRStepWith`, `Cslib.Crypto.Protocols.BCS.bcsSRMemHandler`,
  `Cslib.Crypto.Protocols.BCS.bcsSRCoupledHandler`: coupled state, good-run invariant,
  parameterized one-step transition, and flag-instrumented oracle handlers.

## Main results

* `Cslib.Crypto.Protocols.BCS.isQueryBounded_bcsToSRProver`,
  `Cslib.Crypto.Protocols.BCS.run_interpret_bcsSRMemHandler_map_proj`,
  `Cslib.Crypto.Protocols.BCS.runWith_sriopHandler_bcsToSRProver`,
  `Cslib.Crypto.Protocols.BCS.identicalUntilBad_bcsSRHandlers`,
  `Cslib.Crypto.Protocols.BCS.toOuterMeasure_run_bcsSRMemHandler_bad_le`,
  `Cslib.Crypto.Protocols.BCS.bcsSRMemHandler_goodFlagInv`,
  `Cslib.Crypto.Protocols.BCS.extractTable_eq_of_mem_support_bcsSRMem_liftLeft`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 25 (Lemma 25.2.2 and Construction 25.2.3, printed pp. 278–280 /
  PDF pp. 294–296) and Chapter 26 (Lemma 26.1.2 and Construction 26.1.3, printed pp. 288–290 / PDF
  pp. 304–306).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp
open scoped ENNReal

section BCSToSRProver

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- A Fiat–Shamir query `(x, rts, prevChals)` is well-formed relative to round count `r` and
recorded Fiat–Shamir trace `tr_FS` when `rts` is nonempty of length at most `r`, `prevChals` has
length `rts.length - 1`, and `(rts.dropLast, prevChals)` forms a valid recorded Fiat–Shamir chain
for `x` in `tr_FS`. -/
structure WellFormedFSQuery (r : ℕ) {Stmt Chal : Type}
    (tr_FS : List (BCSFSQuery Stmt Chal × Chal)) (x : Stmt)
    (rts : List (List Bool)) (prevChals : List Chal) : Prop where
  /-- At least one round root is present. -/
  roots_pos : 1 ≤ rts.length
  /-- The round index does not exceed the IOP round count `r`. -/
  roots_le : rts.length ≤ r
  /-- There is one prior challenge per strictly earlier round root. -/
  prev_len : prevChals.length + 1 = rts.length
  /-- All strictly earlier Fiat–Shamir queries in the chain are already recorded in `tr_FS`. -/
  valid_prefix : ValidFSChain tr_FS x rts.dropLast prevChals

private theorem WellFormedFSQuery.last_lt {tr_FS : List (BCSFSQuery Stmt Chal × Chal)} {x : Stmt}
    {rts : List (List Bool)} {prevChals : List Chal}
    (h : WellFormedFSQuery r tr_FS x rts prevChals) :
    rts.length - 1 < rts.length :=
  Nat.sub_lt h.roots_pos Nat.one_pos

private theorem WellFormedFSQuery.dropLast_length {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    {x : Stmt} {rts : List (List Bool)} {prevChals : List Chal}
    (h : WellFormedFSQuery r tr_FS x rts prevChals) :
    rts.dropLast.length = prevChals.length := by
  rw [List.length_dropLast]
  have := h.prev_len
  omega

private theorem WellFormedFSQuery.dropLast_length_le {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    {x : Stmt} {rts : List (List Bool)} {prevChals : List Chal}
    (h : WellFormedFSQuery r tr_FS x rts prevChals) :
    rts.dropLast.length ≤ r := by
  rw [List.length_dropLast]
  have := h.roots_le
  omega

/-- Stateful `ProbOracleComp (SRIOPSpec ...)` handler simulating the two-channel BCS random oracle:
Merkle queries (`Sum.inl`) sample private `σ`-bit strings lazily; cached Fiat–Shamir queries return
cached challenges; fresh well-formed chained Fiat–Shamir queries query `SRIOPSpec`; fresh
malformed/out-of-order Fiat–Shamir queries sample a private uniform challenge without querying
`SRIOPSpec`. -/
@[expose] noncomputable def bcsToSRHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) :
    StateT (BCSTraceState Stmt Chal) (ProbOracleComp (SRIOPSpec r d Stmt Sym Chal))
      (BCSROMSpec Stmt Chal q) :=
  fun (tr_MT, tr_FS) =>
    open Classical in
    match q with
    | .inl msg =>
      match tr_MT.lookup msg with
      | some ans => pure (ans, (tr_MT, tr_FS))
      | none => do
        let ans ← ProbOracleComp.sample (BitString.sampleList σ)
        pure (ans, ((msg, ans) :: tr_MT, tr_FS))
    | .inr (x, rts, prevChals) =>
      match tr_FS.lookup (x, rts, prevChals) with
      | some c => pure (c, (tr_MT, tr_FS))
      | none => do
        let c ←
          if hwf : WellFormedFSQuery r tr_FS x rts prevChals then
            ProbOracleComp.query ⟨x,
              bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals,
              bcsExtractTable decSym defaultSym tr_MT d
                (rts[rts.length - 1]'(Nat.sub_lt hwf.roots_pos Nat.one_pos))⟩
          else
            ProbOracleComp.sample (ProbComp.uniform Chal)
        pure (c, (tr_MT, ((x, rts, prevChals), c) :: tr_FS))

/-- **Explicit BCS-to-state-restoration prover reduction** (`bcsToSRProver`): simulates an
adaptive two-channel BCS prover `P` followed by the BCS verifier (`bcsChallengesProg` and
`bcsVerifyOpeningsProg`) against `bcsToSRHandler`, forwarding each fresh chained Fiat–Shamir query
to the state-restoration oracle and returning `(x, ⟨bcsExtractOracles decSym defaultSym st₁.1 d
prf.roots, chals⟩)` extracted from the prover's pre-verifier Merkle trace `st₁.1`. -/
@[expose] noncomputable def bcsToSRProver [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal]
    [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal) := do
  let ((x, prf), st₁) ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) P).run ([], [])
  let (chals, st₂) ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
      (OracleComp.liftRight (spec₁ := MerkleHashSpec) (bcsChallengesProg x prf.roots))).run st₁
  let _ ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
      (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
        (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂
  return (x, { oracles := bcsExtractOracles decSym defaultSym st₁.1 d prf.roots, chals := chals })

private theorem isQueryBounded_bcsToSRHandler [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) (st : BCSTraceState Stmt Chal) :
    ProbOracleComp.IsQueryBounded ((bcsToSRHandler r d decSym defaultSym σ q).run st)
      (bcsFSCost q) := by
  classical
  rcases st with ⟨tr_MT, tr_FS⟩
  cases q with
  | inl msg =>
    dsimp only [bcsToSRHandler, bcsFSCost, StateT.run]
    cases tr_MT.lookup msg with
    | some ans => exact OracleComp.IsCostBounded.pure (ans, (tr_MT, tr_FS)) 0
    | none =>
      exact (ProbOracleComp.IsQueryBounded.sample _).bind fun ans =>
        OracleComp.IsCostBounded.pure (ans, ((msg, ans) :: tr_MT, tr_FS)) 0
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    dsimp only [bcsToSRHandler, bcsFSCost, StateT.run]
    cases tr_FS.lookup (x, rts, prevChals) with
    | some c => exact OracleComp.IsCostBounded.pure (c, (tr_MT, tr_FS)) 1
    | none =>
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Chal)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- `bcsToSRProver` makes at most `t_FS + r` queries to the state-restoration IOP oracle whenever
`P` makes at most `t_FS` Fiat–Shamir queries. -/
theorem isQueryBounded_bcsToSRProver [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    ProbOracleComp.IsQueryBounded (bcsToSRProver iop encSym decSym defaultSym σ P) (t_FS + r) := by
  unfold bcsToSRProver
  have h1 : ProbOracleComp.IsQueryBounded
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) P).run ([], [])) t_FS :=
    OracleComp.IsCostBounded.run_interpret
      (isQueryBounded_bcsToSRHandler decSym defaultSym σ) hFS ([], [])
  have h2 (st₁ : BCSTraceState Stmt Chal) (x : Stmt) (prf : BCSProof r Sym) :
      ProbOracleComp.IsQueryBounded
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
          (OracleComp.liftRight (spec₁ := MerkleHashSpec)
            (bcsChallengesProg (Chal := Chal) x prf.roots))).run st₁) r :=
    OracleComp.IsCostBounded.run_interpret (isQueryBounded_bcsToSRHandler decSym defaultSym σ)
      ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl) st₁
  have h3 (st₂ : BCSTraceState Stmt Chal) (x : Stmt) (prf : BCSProof r Sym) (chals : Fin r → Chal) :
      ProbOracleComp.IsQueryBounded
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
          (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂) 0 :=
    OracleComp.IsCostBounded.run_interpret (isQueryBounded_bcsToSRHandler decSym defaultSym σ)
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _) st₂
  exact (h1.bind fun ((x, prf), st₁) => (h2 st₁ x prf).bind fun (chals, st₂) =>
    (h3 st₂ x prf chals).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

end BCSToSRProver

section CoupledHandlers

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Coupled state tracking the two-channel BCS random-oracle traces (`mt`, `fs`) together with
the list `unlocked` of state-restoration transcript prefixes unlocked so far. -/
@[ext]
structure BCSSRState (Stmt Sym Chal : Type) (d : ℕ) where
  /-- Recorded Merkle hash query-answer pairs. -/
  mt : List (List Bool × List Bool)
  /-- Recorded transcript-chained Fiat–Shamir query-answer pairs. -/
  fs : List (BCSFSQuery Stmt Chal × Chal)
  /-- State-restoration transcript prefixes unlocked by prior queries. -/
  unlocked : List (Stmt × List (OracleTable d Sym × Chal))

/-- Underlying two-channel BCS random-oracle trace pair `(s.mt, s.fs)`. -/
@[expose] def BCSSRState.trace (s : BCSSRState Stmt Sym Chal d) : BCSTraceState Stmt Chal :=
  (s.mt, s.fs)

/-- Initial empty coupled state with empty Merkle, Fiat–Shamir, and unlocked-prefix lists. -/
@[expose] def BCSSRState.empty : BCSSRState Stmt Sym Chal d :=
  ⟨[], [], []⟩

/-- Coupled invariant maintained while the bad flag remains `false`: the Merkle trace is
collision-free, both association-list traces have duplicate-free keys, and every recorded
Fiat–Shamir chain of length at most `r` corresponds to an empty or unlocked state-restoration
transcript prefix. -/
structure BCSCoupledInv (r d : ℕ) {Stmt Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (s : BCSSRState Stmt Sym Chal d) : Prop where
  /-- No two distinct Merkle inputs hash to the same digest in `s.mt`. -/
  collisionFree : TraceCollisionFree s.mt
  /-- Keys in the Merkle association list `s.mt` are pairwise distinct. -/
  mtNodup : (s.mt.map Prod.fst).Nodup
  /-- Keys in the Fiat–Shamir association list `s.fs` are pairwise distinct. -/
  fsNodup : (s.fs.map Prod.fst).Nodup
  /-- Every recorded Fiat–Shamir chain of length `≤ r` has an empty or unlocked extracted
  state-restoration transcript. -/
  unlocked_of_validFSChain :
    ∀ x rts chals, rts.length ≤ r → ValidFSChain s.fs x rts chals →
      rts = [] ∨ (x, bcsExtractTranscript decSym defaultSym d s.mt rts chals) ∈ s.unlocked

/-- Combined bad-state predicate used to bound `FlagBad` under `bcsSRMemHandler`. -/
private def BCSSRBad (r d : ℕ) {Stmt Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (p : BCSSRState Stmt Sym Chal d × Bool) : Prop :=
  p.2 = true ∨ ¬ BCSCoupledInv r d decSym defaultSym p.1

private theorem nodup_map_fst_cons_of_lookup_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup) {k : α} {v : β}
    (hlookup : l.lookup k = none) :
    (((k, v) :: l).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, hnodup⟩
  obtain ⟨⟨k', v'⟩, hp, rfl⟩ := List.mem_map.mp hmem
  exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlookup ⟨k', v'⟩ hp) rfl

theorem bcsCoupledInv_empty (r d : ℕ) (Stmt Sym Chal : Type)
    (decSym : List Bool → Sym) (defaultSym : Sym) :
    BCSCoupledInv (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym BCSSRState.empty where
  collisionFree := traceCollisionFree_nil
  mtNodup := List.nodup_nil
  fsNodup := List.nodup_nil
  unlocked_of_validFSChain x rts chals _ hchain := by
    cases rts with
    | nil => exact Or.inl rfl
    | cons _ _ => exact False.elim (List.not_mem_nil (hchain.2 0 (Nat.zero_lt_succ _)))

/-- Updated unlocked-prefix list after answering a fresh Fiat–Shamir query `(x₀, rts₀, prev₀)`
with challenge `c` under the direct BCS handler. -/
private noncomputable def bcsSRNextUnlocked (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (s : BCSSRState Stmt Sym Chal d) (x₀ : Stmt) (rts₀ : List (List Bool))
    (prev₀ : List Chal) (c : Chal) :
    List (Stmt × List (OracleTable d Sym × Chal)) :=
  open Classical in
  if hwf : WellFormedFSQuery r s.fs x₀ rts₀ prev₀ then
    (x₀, bcsExtractTranscript decSym defaultSym d s.mt rts₀.dropLast prev₀ ++
      [(bcsExtractTable decSym defaultSym s.mt d (rts₀[rts₀.length - 1]'hwf.last_lt), c)]) ::
      s.unlocked
  else s.unlocked

/-- Parameterized one-step transition shared by `bcsSRMemHandler` and `bcsSRCoupledHandler`:
`fsWellFormed` supplies the response and updated unlocked list on fresh well-formed Fiat–Shamir
queries, while both channels raise the step bad flag whenever `BCSCoupledInv` already failed or a
fresh sample hits a forbidden Merkle digest or out-of-order Fiat–Shamir target. -/
@[expose] noncomputable def bcsSRStepWith (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (fsWellFormed : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym →
      List (Stmt × List (OracleTable d Sym × Chal)) →
      PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))))
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) (s : BCSSRState Stmt Sym Chal d) :
    PMF (BCSROMSpec Stmt Chal q × (BCSSRState Stmt Sym Chal d × Bool)) :=
  open Classical in
  let badPre := !(decide (BCSCoupledInv r d decSym defaultSym s))
  match q with
  | .inl msg =>
    match s.mt.lookup msg with
    | some ans => PMF.pure (ans, (s, badPre))
    | none =>
      (BitString.uniformList σ).map fun ans =>
        (ans, ⟨(msg, ans) :: s.mt, s.fs, s.unlocked⟩,
          badPre || decide (ans ∈ bcsForbiddenDigests r s.trace))
  | .inr (x, rts, prevChals) =>
    match s.fs.lookup (x, rts, prevChals) with
    | some c => PMF.pure (c, (s, badPre))
    | none =>
      let res : PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))) :=
        if hwf : WellFormedFSQuery r s.fs x rts prevChals then
          fsWellFormed x
            (bcsExtractTranscript decSym defaultSym d s.mt rts.dropLast prevChals)
            (bcsExtractTable decSym defaultSym s.mt d
              (rts[rts.length - 1]'(Nat.sub_lt hwf.roots_pos Nat.one_pos)))
            s.unlocked
        else
          (PMF.uniformOfFintype Chal).map (·, s.unlocked)
      res.map fun (c, unlocked') =>
        (c, ⟨s.mt, ((x, rts, prevChals), c) :: s.fs, unlocked'⟩,
          badPre || decide (c ∈ fsOutOfOrderTargets (rts.length - 1) s.fs))

/-- Direct uniform Fiat–Shamir step unlocking `(x, pref ++ [(table, c)])` unconditionally. -/
private noncomputable abbrev bcsSRDirectFS [Fintype Chal] [Nonempty Chal] (x : Stmt)
    (pref : List (OracleTable d Sym × Chal)) (table : OracleTable d Sym)
    (unlocked : List (Stmt × List (OracleTable d Sym × Chal))) :
    PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))) :=
  (PMF.uniformOfFintype Chal).map fun c => (c, (x, pref ++ [(table, c)]) :: unlocked)

/-- Flag-instrumented lazy BCS random-oracle handler projecting onto `bcsMemoize`. -/
@[expose] noncomputable def bcsSRMemHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q) :=
  withBadFlag (bcsSRStepWith r d decSym defaultSym σ fun x pref table unlocked =>
    (PMF.uniformOfFintype Chal).map fun c => (c, (x, pref ++ [(table, c)]) :: unlocked))

/-- Flag-instrumented coupled handler delegating fresh well-formed Fiat–Shamir queries to
`sriopHandler`. -/
@[expose] noncomputable def bcsSRCoupledHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q) :=
  withBadFlag (bcsSRStepWith r d decSym defaultSym σ (fun x pref table unlocked =>
    sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked))

/-- On a fresh Fiat–Shamir query, `bcsSRStepWith ... bcsSRDirectFS` samples `c` uniformly and
updates `unlocked` via `bcsSRNextUnlocked`. -/
private theorem bcsSRStepWith_directFS_inr_none [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (s : BCSSRState Stmt Sym Chal d) (x₀ : Stmt) (rts₀ : List (List Bool)) (prev₀ : List Chal)
    (hlookup : s.fs.lookup (x₀, rts₀, prev₀) = none) :
    bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS (.inr (x₀, rts₀, prev₀)) s =
      open Classical in
      (PMF.uniformOfFintype Chal).map fun c =>
        (c, ⟨s.mt, ((x₀, rts₀, prev₀), c) :: s.fs,
            bcsSRNextUnlocked r d decSym defaultSym s x₀ rts₀ prev₀ c⟩,
          !(decide (BCSCoupledInv r d decSym defaultSym s)) ||
            decide (c ∈ fsOutOfOrderTargets (rts₀.length - 1) s.fs)) := by
  classical
  dsimp only [bcsSRStepWith, bcsSRNextUnlocked]
  rw [hlookup]
  split_ifs with hwf
  · simp only [bcsSRDirectFS, pmf_norm]
  · simp only [pmf_norm]

theorem run_interpret_bcsSRMemHandler_map_proj
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp (BCSROMSpec Stmt Chal) γ)
    (s : BCSSRState Stmt Sym Chal d) (flag : Bool) :
    ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run (s, flag)).map
        (fun (res, p) => (res, p.1.trace)) =
      (OracleComp.interpret (bcsMemoize σ) prog).run s.trace := by
  refine OracleComp.run_interpret_map_state
    (bcsSRMemHandler (r := r) (d := d) (Stmt := Stmt) (Sym := Sym) (Chal := Chal)
      decSym defaultSym σ)
    (bcsMemoize (Stmt := Stmt) (Chal := Chal) σ) (fun p => p.1.trace) (fun q ⟨s, fl⟩ => ?_)
    prog (s, flag)
  cases q with
  | inl msg =>
    rw [bcsMemoize, RandomOracle.memoizeSum_inl]
    dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith, BCSSRState.trace]
    cases h : s.mt.lookup msg with
    | some ans => simp [memoize_of_some _ _ _ _ h]
    | none =>
      simp [memoize_of_none _ _ _ h, pmf_norm, PMF.map]
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    rw [bcsMemoize, RandomOracle.memoizeSum_inr]
    dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith, BCSSRState.trace]
    cases h : s.fs.lookup (x, rts, prevChals) with
    | some c => simp [memoize_of_some _ _ _ _ h]
    | none =>
      rw [memoize_of_none _ _ _ h]
      split_ifs
      · simp [pmf_norm, PMF.map]
      · simp [pmf_norm, PMF.map]

private theorem runWith_sriopHandler_bcsToSRHandler_step
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) (s : BCSSRState Stmt Sym Chal d) :
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      ((bcsToSRHandler r d decSym defaultSym σ q).run s.trace) s.unlocked).map
      (fun ((a, st'), unl') => (a, BCSSRState.mk st'.1 st'.2 unl')) =
    (bcsSRStepWith r d decSym defaultSym σ
      (fun x pref table unl => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unl) q s).map
      (Prod.map id Prod.fst) := by
  classical
  have hsample_bind {α β : Type} (p : ProbComp α)
      (next : α → ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) β)
      (unl : List (Stmt × List (OracleTable d Sym × Chal))) :
      ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          (ProbOracleComp.sample p >>= next) unl =
        (ProbComp.eval p).bind fun a =>
          ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal) (next a) unl := by
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_bind,
      ProbOracleComp.run_interpret_sample]
    simp only [pmf_norm, ← ProbOracleComp.runWith_eq_run_interpret]
  cases q with
  | inl msg =>
    dsimp only [bcsToSRHandler, bcsSRStepWith, BCSSRState.trace, StateT.run]
    cases h : s.mt.lookup msg with
    | some ans => simp [ProbOracleComp.runWith]
    | none =>
      rw [hsample_bind, BitString.eval_sampleList]
      simp [ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    dsimp only [bcsToSRHandler, bcsSRStepWith, BCSSRState.trace, StateT.run]
    cases h : s.fs.lookup (x, rts, prevChals) with
    | some c => simp [ProbOracleComp.runWith]
    | none =>
      split_ifs
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp [ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
      · rw [hsample_bind, ProbComp.eval_uniform]
        simp [ProbOracleComp.runWith_pure, pmf_norm, PMF.map]

private theorem runWith_sriopHandler_run_interpret_bcsToSRHandler
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp (BCSROMSpec Stmt Chal) γ)
    (s : BCSSRState Stmt Sym Chal d) (flag : Bool) :
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) prog).run s.trace)
        s.unlocked).map (fun ((res, st'), unl') => (res, BCSSRState.mk st'.1 st'.2 unl')) =
      ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ) prog).run
        (s, flag)).map (Prod.map id Prod.fst) := by
  classical
  unfold bcsSRCoupledHandler
  rw [OracleComp.run_interpret_withBadFlag_map_fst _ _ (fun _ _ => rfl)]
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp [ProbOracleComp.runWith, OracleComp.runWith_pure, BCSSRState.trace]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    rw [ProbOracleComp.runWith_bind, PMF.map_bind,
      ← runWith_sriopHandler_bcsToSRHandler_step decSym defaultSym σ q s, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ((a, st'), unl') => ih a ⟨st'.1, st'.2, unl'⟩)

/-- Running `bcsToSRProver` against `sriopHandler` produces the exact same distribution as the
three-stage BCS execution under `bcsSRCoupledHandler` with the bad flag projected away. -/
theorem runWith_sriopHandler_bcsToSRProver
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        (bcsToSRProver iop encSym decSym defaultSym σ P) [] =
      ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ) P).run
        (BCSSRState.empty, false)).bind fun ((x, prf), s₁) =>
        ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ)
          (OracleComp.liftRight (spec₁ := MerkleHashSpec)
            (bcsChallengesProg x prf.roots))).run s₁).bind fun (chals, s₂) =>
          ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ)
            (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
              (bcsVerifyOpeningsProg iop encSym x prf chals))).run s₂).bind fun (_, s₃) =>
            PMF.pure
              ((x, SRIOPTranscript.mk
                  (bcsExtractOracles decSym defaultSym s₁.1.mt d prf.roots) chals),
                s₃.1.unlocked) := by
  classical
  have hbind {α β : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) α)
      (p : BCSSRState Stmt Sym Chal d × Bool) (g : α × BCSSRState Stmt Sym Chal d → PMF β) :
      (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) prog).run p.1.trace)
          p.1.unlocked).bind (fun ((a, st'), unl') => g (a, ⟨st'.1, st'.2, unl'⟩)) =
        ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ) prog).run p).bind
          (fun (a, p') => g (a, p'.1)) := by
    have h := congrArg (PMF.bind · g)
      (runWith_sriopHandler_run_interpret_bcsToSRHandler (r := r) (d := d)
        decSym defaultSym σ prog p.1 p.2)
    simpa only [pmf_norm, Prod.map, id_eq] using h
  rw [bcsToSRProver]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
  let mkOut (x : Stmt) (prf : BCSProof r Sym) (mt : List (List Bool × List Bool))
      (chals : Fin r → Chal) (unl : List (Stmt × List (OracleTable d Sym × Chal))) :=
    ((x, SRIOPTranscript.mk (bcsExtractOracles decSym defaultSym mt d prf.roots) chals), unl)
  let stageOpen (x : Stmt) (prf : BCSProof r Sym) (mt : List (List Bool × List Bool))
      (chals : Fin r → Chal) (s₂ : BCSSRState Stmt Sym Chal d) :=
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
        (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
          (bcsVerifyOpeningsProg iop encSym x prf chals))).run s₂.trace) s₂.unlocked).bind
      fun (_, unl₃) => PMF.pure (mkOut x prf mt chals unl₃)
  refine Eq.trans (hbind P (BCSSRState.empty, false) fun ((x, prf), s₁) =>
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
        (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg x prf.roots))).run s₁.trace) s₁.unlocked).bind
      fun ((chals, st₂), unl₂) => stageOpen x prf s₁.mt chals ⟨st₂.1, st₂.2, unl₂⟩) ?_
  refine congrArg (PMF.bind _) (funext fun ((x, prf), s₁) => ?_)
  refine Eq.trans (hbind (OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (bcsChallengesProg x prf.roots)) s₁ fun (chals, s₂) =>
    stageOpen x prf s₁.1.mt chals s₂) ?_
  refine congrArg (PMF.bind _) (funext fun (chals, s₂) => ?_)
  exact hbind (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
    (bcsVerifyOpeningsProg iop encSym x prf chals)) s₂ fun (_, s₃) =>
      PMF.pure (mkOut x prf s₁.1.mt chals s₃.unlocked)

/-- Under `BCSCoupledInv`, the direct BCS step and the `sriopHandler`-coupled step agree because
every well-formed Fiat–Shamir prefix is already unlocked. -/
private theorem bcsSRStepWith_eq_of_inv [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) {s : BCSSRState Stmt Sym Chal d}
    (hinv : BCSCoupledInv r d decSym defaultSym s) :
    bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS q s =
      bcsSRStepWith r d decSym defaultSym σ
        (fun x pref table unlocked => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked)
        q s := by
  classical
  cases q with
  | inl _ => rfl
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    dsimp only [bcsSRStepWith]
    cases s.fs.lookup (x, rts, prevChals) with
    | some _ => rfl
    | none =>
      split_ifs with hwf
      · simp only [bcsSRDirectFS, sriopHandler]
        have hlt :
            (bcsExtractTranscript decSym defaultSym d s.mt rts.dropLast prevChals).length < r := by
          rw [bcsExtractTranscript, List.length_map, List.length_zip, hwf.dropLast_length, min_self]
          have := hwf.prev_len
          have := hwf.roots_le
          omega
        have hunl :
            bcsExtractTranscript decSym defaultSym d s.mt rts.dropLast prevChals = [] ∨
              (x, bcsExtractTranscript decSym defaultSym d s.mt rts.dropLast prevChals) ∈
                s.unlocked := by
          rcases hinv.unlocked_of_validFSChain x rts.dropLast prevChals
              hwf.dropLast_length_le hwf.valid_prefix with hnil | hmem
          · exact Or.inl (by simp [hnil])
          · exact Or.inr hmem
        simp only [hlt, hunl, and_self, ↓reduceIte]
      · rfl

/-- Once `BCSCoupledInv` fails, `bcsSRStepWith` assigns zero probability to returning a `false`
bad flag regardless of `fsWellFormed`. -/
private theorem bcsSRStepWith_apply_false_eq_zero_of_not_inv [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (fsWellFormed : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym →
      List (Stmt × List (OracleTable d Sym × Chal)) →
      PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))))
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) {s s' : BCSSRState Stmt Sym Chal d}
    (hinv : ¬ BCSCoupledInv r d decSym defaultSym s) (a : BCSROMSpec Stmt Chal q) :
    (bcsSRStepWith r d decSym defaultSym σ fsWellFormed q s) (a, (s', false)) = 0 := by
  classical
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  cases q with
  | inl msg =>
    dsimp only [bcsSRStepWith] at hmem
    cases hlookup : s.mt.lookup msg with
    | some ans => simp [hlookup, hinv] at hmem
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, _, _, hfl⟩ := hmem
      simp [hinv] at hfl
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    dsimp only [bcsSRStepWith] at hmem
    cases hlookup : s.fs.lookup (x, rts, prevChals) with
    | some c => simp [hlookup, hinv] at hmem
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨_, _⟩, _, _, _, hfl⟩ := hmem
      simp [hinv] at hfl

theorem identicalUntilBad_bcsSRHandlers [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    OracleComp.IdenticalUntilBad
      (bcsSRMemHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      (bcsSRCoupledHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      FlagBad := by
  classical
  refine OracleComp.identicalUntilBad_withBadFlag
    (bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS)
    (bcsSRStepWith r d decSym defaultSym σ
      (fun x pref table unlocked => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked))
    fun q s a s' => ?_
  by_cases hinv : BCSCoupledInv r d decSym defaultSym s
  · rw [bcsSRStepWith_eq_of_inv decSym defaultSym σ q hinv]
  · rw [bcsSRStepWith_apply_false_eq_zero_of_not_inv decSym defaultSym σ _ q hinv a,
      bcsSRStepWith_apply_false_eq_zero_of_not_inv decSym defaultSym σ _ q hinv a]

end CoupledHandlers

section InvariantAndBadBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Prepending a fresh Merkle entry whose digest avoids `bcsForbiddenDigests` preserves
`BCSCoupledInv`. -/
private theorem bcsCoupledInv_of_mem_support_step_mt {decSym : List Bool → Sym}
    {defaultSym : Sym} {s : BCSSRState Stmt Sym Chal d}
    (hinv : BCSCoupledInv r d decSym defaultSym s)
    {msg ans : List Bool} (hlookup : s.mt.lookup msg = none)
    (hnot_forb : ans ∉ bcsForbiddenDigests r s.trace) :
    BCSCoupledInv r d decSym defaultSym ⟨(msg, ans) :: s.mt, s.fs, s.unlocked⟩ := by
  obtain ⟨hsnd, hchildren, hfs⟩ := mem_bcsForbiddenDigests_not_elim hnot_forb
  refine
    { collisionFree := traceCollisionFree_cons_iff.mpr
        ⟨hinv.collisionFree, fun q hq heq => (hsnd q hq heq).elim⟩
      mtNodup := nodup_map_fst_cons_of_lookup_none hinv.mtNodup hlookup
      fsNodup := hinv.fsNodup
      unlocked_of_validFSChain := fun x rts chals hr hchain => ?_ }
  rcases rts with _ | ⟨rt₀, rest⟩
  · exact Or.inl rfl
  · have hlast : ((x, rt₀ :: rest, chals.take rest.length),
        chals[rest.length]'(by simpa using hchain.1 ▸ Nat.lt_succ_self rest.length)) ∈ s.fs := by
      simpa [List.take_length] using hchain.2 rest.length (Nat.lt_succ_self rest.length)
    have hrts : ∀ rt ∈ rt₀ :: rest, ans ≠ rt := fun rt hrt heq => by
      refine hfs (List.mem_flatMap.mpr ⟨_, hlast, ?_⟩)
      dsimp only
      rwa [List.take_of_length_le hr, heq]
    rw [bcsExtractTranscript_cons_of_ne decSym defaultSym d s.mt msg chals hrts hchildren]
    exact hinv.unlocked_of_validFSChain x (rt₀ :: rest) chals hr hchain

/-- Prepending a fresh Fiat–Shamir entry whose challenge avoids `fsOutOfOrderTargets` preserves
`BCSCoupledInv` when `unlocked` is updated via `bcsSRNextUnlocked`. -/
private theorem bcsCoupledInv_of_mem_support_step_fs [DecidableEq Stmt] [DecidableEq Chal]
    {decSym : List Bool → Sym} {defaultSym : Sym} {s : BCSSRState Stmt Sym Chal d}
    (hinv : BCSCoupledInv r d decSym defaultSym s)
    {x₀ : Stmt} {rts₀ : List (List Bool)} {prev₀ : List Chal} {c : Chal}
    (hlookup : s.fs.lookup (x₀, rts₀, prev₀) = none)
    (hnot_ooo : c ∉ fsOutOfOrderTargets (rts₀.length - 1) s.fs) :
    BCSCoupledInv r d decSym defaultSym
      ⟨s.mt, ((x₀, rts₀, prev₀), c) :: s.fs,
        bcsSRNextUnlocked r d decSym defaultSym s x₀ rts₀ prev₀ c⟩ := by
  classical
  refine
    { collisionFree := hinv.collisionFree
      mtNodup := hinv.mtNodup
      fsNodup := nodup_map_fst_cons_of_lookup_none hinv.fsNodup hlookup
      unlocked_of_validFSChain := fun x rts chals hr ⟨hlen, hsteps⟩ => ?_ }
  -- Case 1: every step of the chain already lived in `s.fs`.
  by_cases hold : ∀ i (hi : i < rts.length),
      ((x, rts.take (i + 1), chals.take i), chals[i]'(hlen ▸ hi)) ∈ s.fs
  · rcases hinv.unlocked_of_validFSChain x rts chals hr ⟨hlen, hold⟩ with rfl | hmem
    · exact Or.inl rfl
    · right
      dsimp only [bcsSRNextUnlocked]
      split_ifs <;> simp [hmem]
  -- Case 2: some step `i₀` uses the newly prepended entry `((x₀, rts₀, prev₀), c)`.
  · push Not at hold
    obtain ⟨i₀, hi₀, hnot_old⟩ := hold
    have heq₀ := (List.mem_cons.mp (hsteps i₀ hi₀)).resolve_right hnot_old
    simp only [Prod.mk.injEq] at heq₀
    obtain ⟨⟨rfl, hrts₀_eq, hprev₀_eq⟩, hc_eq⟩ := heq₀
    have hrts₀_len : rts₀.length = i₀ + 1 := hrts₀_eq ▸ List.length_take_of_le hi₀
    have hmem_old_of_ne {j : ℕ} (hj : j < rts.length) (hne : j ≠ i₀) :
        ((x, rts.take (j + 1), chals.take j), chals[j]'(hlen ▸ hj)) ∈ s.fs :=
      (List.mem_cons.mp (hsteps j hj)).resolve_left fun hsame => by
        have hlen_eq := congrArg (fun ((_, rs, _), _) => rs.length) hsame
        simp only [List.length_take, hrts₀_len] at hlen_eq
        omega
    -- Subcase 2a: a strictly non-final occurrence contradicts `hnot_ooo`.
    by_cases hlast : i₀ + 1 < rts.length
    · refine False.elim (hnot_ooo (List.mem_filterMap.mpr ⟨_, hmem_old_of_ne hlast (by omega), ?_⟩))
      dsimp only
      rw [List.getElem?_eq_getElem
        ((List.length_take_of_le (l := chals) (i := i₀ + 1) (by omega)).symm ▸
          (by omega : rts₀.length - 1 < i₀ + 1))]
      exact congrArg some (by simpa [hrts₀_len] using hc_eq)
    -- Subcase 2b: `i₀` is the final round, so the query is well-formed and unlocks `(x, tr)`.
    · have hrts_eq : rts = rts₀ := by rw [← hrts₀_eq, List.take_of_length_le (by omega)]
      have hprev₀_len : prev₀.length = i₀ := by
        rw [← hprev₀_eq, List.length_take_of_le (by omega)]
      have hchals_eq : chals = prev₀ ++ [c] := by
        calc chals = chals.take (i₀ + 1) := (List.take_of_length_le (by omega)).symm
          _ = chals.take i₀ ++ [chals[i₀]'(hlen ▸ hi₀)] :=
            List.take_succ_eq_append_getElem (by omega)
          _ = prev₀ ++ [c] := by rw [hprev₀_eq, hc_eq]
      have hwf : WellFormedFSQuery r s.fs x rts₀ prev₀ :=
        { roots_pos := by omega
          roots_le := by omega
          prev_len := by omega
          valid_prefix := ⟨List.length_dropLast.trans (by omega), fun j hj => by
            rw [List.length_dropLast] at hj
            have hm₁ : min (j + 1) (rts₀.length - 1) = j + 1 := by omega
            have hm₂ : min j i₀ = j := by omega
            simpa [hrts_eq, List.dropLast_eq_take, ← hprev₀_eq, List.take_take, hm₁, hm₂] using
              hmem_old_of_ne (by omega : j < rts.length) (by omega)⟩ }
      right
      dsimp only [bcsSRNextUnlocked]
      simp only [hwf, ↓reduceDIte]
      have hrts₀_split : rts₀ = rts₀.dropLast ++ [rts₀[rts₀.length - 1]'hwf.last_lt] := by
        simpa [List.getLast_eq_getElem] using
          (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm
      rw [hrts_eq, hchals_eq]
      conv_rhs =>
        rw [hrts₀_split,
          bcsExtractTranscript_append_singleton decSym defaultSym d s.mt hwf.dropLast_length]
      exact List.mem_cons_self

private theorem bcsSRMemHandler_step_bad_le [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {decSym : List Bool → Sym} {defaultSym : Sym} (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) {p : BCSSRState Stmt Sym Chal d × Bool}
    (hp : ¬ BCSSRBad r d decSym defaultSym p) :
    (bcsSRMemHandler r d decSym defaultSym σ q p).toOuterMeasure
        {x | BCSSRBad r d decSym defaultSym x.2} ≤
      (bcsMTCost q : ℝ≥0∞) *
          (((3 * p.1.mt.length + r * p.1.fs.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) +
        (bcsFSCost q : ℝ≥0∞) *
          ((p.1.fs.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) := by
  classical
  rcases p with ⟨s, flag⟩
  obtain ⟨rfl, hinv⟩ : flag = false ∧ BCSCoupledInv r d decSym defaultSym s := by
    simpa [BCSSRBad] using hp
  dsimp only [bcsSRMemHandler]
  rw [withBadFlag_false]
  cases q with
  | inl msg =>
    rw [bcsMTCost, bcsFSCost, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    dsimp only [bcsSRStepWith]
    cases hlookup : s.mt.lookup msg with
    | some ans => simp [BCSSRBad, hinv]
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine ((BitString.uniformList σ).toOuterMeasure.mono
          (s₂ := {ans | ans ∈ bcsForbiddenDigests r s.trace}) fun ans hbad => by
        by_contra hnot_mem
        rcases hbad with hflag' | hnot_inv'
        · exact hnot_mem (by simpa [hinv] using hflag')
        · exact hnot_inv' (bcsCoupledInv_of_mem_support_step_mt hinv hlookup hnot_mem)).trans
        ((PMF.toOuterMeasure_uniformList_mem_list_le σ (bcsForbiddenDigests r s.trace)).trans
          (mul_le_mul_left (Nat.cast_le.mpr (length_bcsForbiddenDigests_le r s.trace))
            ((1 : ℝ≥0∞) / 2 ^ σ)))
  | inr fsq =>
    rcases fsq with ⟨x₀, rts₀, prev₀⟩
    rw [bcsMTCost, bcsFSCost, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    cases hlookup : s.fs.lookup (x₀, rts₀, prev₀) with
    | some c => simp [bcsSRStepWith, hlookup, BCSSRBad, hinv]
    | none =>
      rw [bcsSRStepWith_directFS_inr_none decSym defaultSym σ s x₀ rts₀ prev₀ hlookup,
        PMF.toOuterMeasure_map_apply]
      refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono
          (s₂ := {c | c ∈ fsOutOfOrderTargets (rts₀.length - 1) s.fs}) fun c hc => by
        by_contra hnot_ooo
        rcases hc with hflag' | hnot_inv'
        · exact hnot_ooo (by simpa [hinv] using hflag')
        · exact hnot_inv' (bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo)).trans
        ((PMF.toOuterMeasure_uniformOfFintype_mem_list_le
            (fsOutOfOrderTargets (rts₀.length - 1) s.fs)).trans
          (mul_le_mul_left (Nat.cast_le.mpr
              (length_fsOutOfOrderTargets_le (rts₀.length - 1) s.fs))
            ((1 : ℝ≥0∞) / Fintype.card Chal)))

/-- Every single step of `bcsSRMemHandler` grows `s.mt.length` by at most `bcsMTCost q` and
`s.fs.length` by at most `bcsFSCost q`. -/
private theorem length_le_of_mem_support_bcsSRMemHandler [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {decSym : List Bool → Sym} {defaultSym : Sym} (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) {s s' : BCSSRState Stmt Sym Chal d} {flag flag' : Bool}
    {a : BCSROMSpec Stmt Chal q}
    (hx : (a, (s', flag')) ∈ (bcsSRMemHandler r d decSym defaultSym σ q (s, flag)).support) :
    s'.mt.length ≤ s.mt.length + bcsMTCost q ∧ s'.fs.length ≤ s.fs.length + bcsFSCost q := by
  classical
  dsimp only [bcsSRMemHandler, withBadFlag] at hx
  obtain ⟨⟨_, s₀, _⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp only [Prod.map, id_eq, Prod.mk.injEq] at heq
  obtain ⟨_, hs_eq, _⟩ := heq
  subst hs_eq
  cases q with
  | inl msg =>
    dsimp only [bcsSRStepWith] at hmem
    cases hlookup : s.mt.lookup msg with
    | some ans =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl, _⟩ := hmem
      simp [bcsMTCost, bcsFSCost]
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨ans, _, _, rfl, _⟩ := hmem
      simp [bcsMTCost, bcsFSCost]
  | inr fsq =>
    rcases fsq with ⟨x₀, rts₀, prev₀⟩
    cases hlookup : s.fs.lookup (x₀, rts₀, prev₀) with
    | some c =>
      dsimp only [bcsSRStepWith] at hmem
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl, _⟩ := hmem
      simp [bcsMTCost, bcsFSCost]
    | none =>
      rw [bcsSRStepWith_directFS_inr_none decSym defaultSym σ s x₀ rts₀ prev₀ hlookup,
        PMF.mem_support_map_iff] at hmem
      obtain ⟨c, _, heq'⟩ := hmem
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨_, rfl, _⟩ := heq'
      simp [bcsMTCost, bcsFSCost]

theorem toOuterMeasure_run_bcsSRMemHandler_bad_le
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    {prog : OracleComp (BCSROMSpec Stmt Chal) γ} {Q_MT Q_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost prog Q_MT) (hFS : IsCostBounded bcsFSCost prog Q_FS) :
    ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run
        (BCSSRState.empty, false)).toOuterMeasure
        {out | FlagBad out.2} ≤
      (Q_FS : ℝ≥0∞) * ((Q_FS : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * Q_FS : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  refine ((PMF.toOuterMeasure _).mono (s₂ := {out | BCSSRBad r d decSym defaultSym out.2})
    fun _ h => Or.inl h).trans ?_
  refine (OracleComp.toOuterMeasure_bad_le_two_budgets
    (handler := bcsSRMemHandler r d decSym defaultSym σ)
    (bad := BCSSRBad r d decSym defaultSym)
    bcsMTCost bcsFSCost
    (fun p => ((3 * p.1.mt.length + r * p.1.fs.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))
    (fun p => (p.1.fs.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal))
    (3 * ((1 : ℝ≥0∞) / 2 ^ σ)) ((r : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) 0
    ((1 : ℝ≥0∞) / Fintype.card Chal)
    (fun q p hp => bcsSRMemHandler_step_bad_le σ q hp)
    (fun q ⟨s, flag⟩ _ ⟨a, s', flag'⟩ hx _ => by
      -- Per-step drift of the Merkle forbidden-digest budget.
      obtain ⟨hmt, hfs⟩ := length_le_of_mem_support_bcsSRMemHandler σ q hx
      have hnat : 3 * s'.mt.length + r * s'.fs.length ≤
          3 * s.mt.length + r * s.fs.length + 3 * bcsMTCost q + r * bcsFSCost q := by
        have h1 : 3 * s'.mt.length ≤ 3 * (s.mt.length + bcsMTCost q) := Nat.mul_le_mul_left 3 hmt
        have h2 : r * s'.fs.length ≤ r * (s.fs.length + bcsFSCost q) := Nat.mul_le_mul_left r hfs
        rw [Nat.mul_add] at h2
        omega
      refine (mul_le_mul_left (Nat.cast_le.mpr hnat) _).trans_eq ?_
      push_cast
      ring)
    (fun q ⟨s, flag⟩ _ ⟨a, s', flag'⟩ hx _ => by
      -- Per-step drift of the Fiat–Shamir out-of-order budget.
      obtain ⟨_, hfs⟩ := length_le_of_mem_support_bcsSRMemHandler σ q hx
      refine (mul_le_mul_left (Nat.cast_le.mpr hfs) _).trans_eq ?_
      push_cast
      ring)
    hMT hFS (s := (BCSSRState.empty, false))
    (fun h => h.elim Bool.false_ne_true
      (· (bcsCoupledInv_empty r d Stmt Sym Chal decSym defaultSym)))).trans_eq ?_
  simp only [BCSSRState.empty, List.length_nil, mul_zero, add_zero]
  push_cast
  ring

theorem bcsSRMemHandler_goodFlagInv [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {decSym : List Bool → Sym} {defaultSym : Sym} (σ : ℕ) :
    ∀ q (p : BCSSRState Stmt Sym Chal d × Bool),
      (p.2 = false → BCSCoupledInv r d decSym defaultSym p.1) →
      ∀ a p', (a, p') ∈ (bcsSRMemHandler r d decSym defaultSym σ q p).support →
        p'.2 = false → BCSCoupledInv r d decSym defaultSym p'.1 := by
  classical
  rintro q ⟨s, flag⟩ hp a ⟨s', flag'⟩ hmem hflag'
  -- Because `withBadFlag` is monotone, `flag' = false` forces `flag = false` and `BCSCoupledInv s`.
  have hflp : flag = false := by
    by_contra htf
    have hfl' := (OracleComp.isFlagMonotone_withBadFlag _).absorb q (s, flag)
      (Bool.eq_true_of_not_eq_false htf) _ hmem
    exact Bool.false_ne_true (hflag'.symm.trans hfl')
  subst hflp
  have hinv : BCSCoupledInv r d decSym defaultSym s := hp rfl
  have hmem' : (a, s', false) ∈
      (bcsSRMemHandler r d decSym defaultSym σ q (s, false)).support :=
    hflag' ▸ hmem
  cases q with
  | inl msg =>
    dsimp only [bcsSRMemHandler] at hmem'
    rw [withBadFlag_false] at hmem'
    dsimp only [bcsSRStepWith] at hmem'
    cases hlookup : s.mt.lookup msg with
    | some ans =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
      obtain ⟨_, rfl, _⟩ := hmem'
      exact hinv
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem'
      obtain ⟨ans, _, _, rfl, hfl⟩ := hmem'
      have hnot_mem : ans ∉ bcsForbiddenDigests r s.trace := by
        simpa [hinv] using hfl
      exact bcsCoupledInv_of_mem_support_step_mt hinv hlookup hnot_mem
  | inr fsq =>
    rcases fsq with ⟨x₀, rts₀, prev₀⟩
    dsimp only [bcsSRMemHandler] at hmem'
    rw [withBadFlag_false] at hmem'
    cases hlookup : s.fs.lookup (x₀, rts₀, prev₀) with
    | some c =>
      dsimp only [bcsSRStepWith] at hmem'
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
      obtain ⟨_, rfl, _⟩ := hmem'
      exact hinv
    | none =>
      rw [bcsSRStepWith_directFS_inr_none decSym defaultSym σ s x₀ rts₀ prev₀ hlookup,
        PMF.mem_support_map_iff] at hmem'
      obtain ⟨c, _, heq⟩ := hmem'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨_, rfl, hfl⟩ := heq
      have hnot_ooo : c ∉ fsOutOfOrderTargets (rts₀.length - 1) s.fs := by
        simpa [hinv] using hfl
      exact bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo

theorem extractTable_eq_of_mem_support_bcsSRMem_liftLeft {γ : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp MerkleHashSpec γ)
    {p p' : BCSSRState Stmt Sym Chal d × Bool} {res : γ}
    (hmem : (res, p') ∈
      ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
        (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal) prog)).run p).support)
    (hflag' : p'.2 = false) :
    p.2 = false ∧ p'.1.fs = p.1.fs ∧
      ∀ rt ∈ p.1.fs.flatMap (fun ((_, rts, _), _) => rts.take r),
        bcsExtractTable decSym defaultSym p'.1.mt d rt =
          bcsExtractTable decSym defaultSym p.1.mt d rt := by
  induction prog using OracleComp.induction generalizing p with
  | pure a =>
    supp_cases hmem [liftLeft_pure, run_interpret_pure]
    exact ⟨hflag', rfl, fun _ _ => rfl⟩
  | query_bind msg cont ih =>
    rcases p with ⟨s, flag⟩
    rw [← OracleComp.runWith_eq_run_interpret] at hmem
    supp_cases hmem [liftLeft_freeMBind, liftLeft_query, OracleComp.runWith_freeMBind,
      OracleComp.runWith_query] with ⟨⟨ans₂, p₁⟩, hq, hcont⟩
    rw [OracleComp.runWith_eq_run_interpret] at hcont
    obtain ⟨hflag₁, hfs_eq, hextract_tail⟩ := ih ans₂ hcont
    dsimp only at hflag₁ hfs_eq hextract_tail
    dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hq
    obtain ⟨⟨ans₀, s₁, b₁⟩, hstep, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have hp₁ : p₁ = (s₁, flag || b₁) := congrArg Prod.snd heq.symm
    rw [hp₁] at hflag₁ hfs_eq hextract_tail
    obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.mp hflag₁
    cases hlookup : s.mt.lookup msg with
    | some ans =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      obtain ⟨_, rfl, _⟩ := hstep
      exact ⟨rfl, hfs_eq, hextract_tail⟩
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
      obtain ⟨ans, _, _, rfl, hb₁⟩ := hstep
      have hnot_forb : ans ∉ bcsForbiddenDigests r s.trace := by
        simpa using (Bool.or_eq_false_iff.mp hb₁).2
      obtain ⟨_, hchildren, hnot_fs⟩ := mem_bcsForbiddenDigests_not_elim hnot_forb
      refine ⟨rfl, hfs_eq, fun rt hrt => ?_⟩
      rw [hextract_tail rt hrt]
      exact bcsExtractTable_cons_of_ne decSym defaultSym s.mt msg
        (fun heq => hnot_fs (heq ▸ hrt)) hchildren

end InvariantAndBadBounds

end Cslib.Crypto.Protocols.BCS
