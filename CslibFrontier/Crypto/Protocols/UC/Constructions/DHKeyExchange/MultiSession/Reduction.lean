/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Reduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete tight single-DDH reduction for all-honest multi-session UC DHKE

This module proves the all-honest (`C = ∅`) **tight single-DDH** concrete advantage bound
`advantage_dhMulti_le_of_queryBounded` for the shared-setup lazy multi-session Diffie–Hellman
protocol `dhMultiReal F gen SID` against `fkeGroupMulti F gen SID` and `dhMultiSim F SID`
(#11047, #8377, #6043, #5293).

Using `SSP.parFinLazy` and first-touch slot allocation (`SSP.allocMachine`), any
`Q κ`-query-bounded interaction with the per-session Diffie–Hellman tuple oracle collapses to
`Q κ + 1` pre-sampled independent sessions, whose joint distinguishing advantage reduces directly
via `PrimeOrderGroupFamily.MultiDDH` (`MultiDDH.lean`) to **one** `PrimeOrderGroupFamily.DDH`
call (`multiDDHToDDHDistinguisher`) with **DDH factor `1`** (no `Q κ` session-count loss factor
on the DDH advantage), plus the expected inverse group order
`(∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` and exponent/shift approximation error
`10 * (Q κ + 1) / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhTriple`, `Cslib.Crypto.Protocols.UC.DhMultiTriples`: public
  per-session tuple and multi-tuple challenge container exported for PPT certification without
  `import all` (sharing `Cslib.Crypto.Protocols.UC.DhFlags`).
* `Cslib.Crypto.Protocols.UC.dhMultiChallenge`: all-honest (`C = ∅`) executable word-model
  challenge machine backing the Multi-DDH distinguisher (ignores its `Finset (Fin 2)`
  corruption-set argument, retained for `Machine.IsPPTFamily` and `Machine.IsReplyBounded`).
* `Cslib.Crypto.Protocols.UC.dhMultiMultiDDHDistinguisher`: explicit `MultiDDHDistinguisher` built
  from `(Q, A, Z, aux)`.
* `Cslib.Crypto.Protocols.UC.dhMultiDistinguisherOfQueryBounded`: explicit single-DDH
  random-self-reduction distinguisher built via `multiDDHToDDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiReal_empty`,
  `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiIdeal_empty`: exact lazy `parFinLazy` tuple-world
  identities for the all-honest real and ideal multi-session executions.
* `Cslib.Crypto.Protocols.UC.advantage_dhMulti_prog_le_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_dhMulti_le_of_queryBounded`: tight factor-`1` concrete DDH
  reduction bounds (`DDH + E[1/|G|] + 10 * (Q κ + 1) / 2 ^ κ`).

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 and Section 10.11 (Exercise 10.11, Multi-DDH random self-reducibility).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

/-! ### Public tuple records and multi-session challenge machines -/

/-- One encoded Diffie–Hellman session tuple `(share0, share1, key)` for a fixed group
description. -/
structure DhTriple : Type where
  /-- Encoded initiator share `g^{x₀}`. -/
  share0 : List Bool
  /-- Encoded responder share `g^{x₁}`. -/
  share1 : List Bool
  /-- Encoded session key word. -/
  key : List Bool

/-- Project share `i` (`0` or `1`) from a `DhTriple`. -/
@[expose] def DhTriple.share (t : DhTriple)
    (i : Fin 2) : List Bool :=
  if i = 0 then t.share0 else t.share1

/-- Share `0` of a `DhTriple` is `share0`. -/
@[simp, dhke_simps]
theorem DhTriple.share_zero (t : DhTriple) : t.share 0 = t.share0 := rfl

/-- Share `1` of a `DhTriple` is `share1`. -/
@[simp, dhke_simps]
theorem DhTriple.share_one (t : DhTriple) : t.share 1 = t.share1 := rfl

/-- Multi-session challenge table passed from a `MultiDDHDistinguisher` into `dhMultiChallenge`. -/
structure DhMultiTriples (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Shared public group description `d`. -/
  desc : F.Desc
  /-- Sequence of per-slot session tuples `(share0, share1, key)`. -/
  triples : List DhTriple

/-- Fallback `DhTriple` used when an out-of-range block or slot index is queried. -/
@[expose] def dhDefaultTriple (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : DhTriple :=
  let g := F.encode d (F.generator d)
  { share0 := g, share1 := g, key := g }

/-- Convert one Multi-DDH (I) secret block `(u_j, [(v_j, w_j)])` into a `DhTriple`. -/
@[expose] def dhTripleOfBlock (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (b : F.Carrier d × List (F.Carrier d × F.Carrier d)) : DhTriple :=
  let p := b.2.headD (F.generator d, F.generator d)
  { share0 := F.encode d b.1
    share1 := F.encode d p.1
    key := F.encode d p.2 }

/-- Constant per-session resource machine returning its initial `α` sample without mutating
state. -/
@[expose, reducible] def dhUnitResource {α : Type} (draw : ProbComp α) :
    Machine OracleSpec.empty (fun _ : Unit => α) where
  State := α
  init := draw
  handle := fun () x => pure (x, x)

/-- Generic dynamic-session oracle mapping a per-session value `α` to a `DhTriple` via
`proj : α → DhTriple`, querying `(sid, ())` at most once per activation. -/
@[expose, reducible] noncomputable def dhMultiMappedOracle (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] {α : Type} (proj : α → DhTriple) (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => α))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List (SID × DhFlags)
  init := pure []
  handle
    | .inl (i, req) => fun st =>
        match req.input with
        | .params => pure (some (.inl d), st)
        | .key => do
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let x ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (req.ssid, ())
          let t := proj x
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            assocSet st req.ssid fl₁)
    | .inr (.inl _) => fun st => pure (.inl none, st)
    | .inr (.inr (.inl ())) => fun st => pure (.inr (.inl (some d)), st)
    | .inr (.inr (.inr a)) => fun st =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), st)
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let x ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ())
            pure (.inr (.inr (.inr (some ((proj x).share i)))), st)
          else pure (.inr (.inr (.inr none)), st)
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), st')

/-- Dynamic-session tuple oracle specialized to `DhTriple`. -/
noncomputable abbrev dhMultiTupleOracle (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) :=
  dhMultiMappedOracle F SID id d

/-- All-honest (`C = ∅`) closed-resource challenge machine backed by a single
`netSpec Unit (DhMultiTriples F)` oracle supplying `(d, triples)` and maintaining first-touch
slot allocation plus `DhFlags`. It models `C = ∅` only and ignores its `Finset (Fin 2)`
corruption-set argument `_C`, which is retained solely to match the
`ℕ → Finset (Fin 2) → Machine` family signature of `Machine.IsPPTFamily` and
`Machine.IsReplyBounded`. -/
@[expose, reducible] def dhMultiChallenge (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (_C : Finset (Fin 2)) :
    Machine (netSpec Unit (DhMultiTriples F))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List SID × List (SID × DhFlags)
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (seen, st) => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        match req.input with
        | .params => pure (some (.inl tr.desc), (seen, st))
        | .key =>
          let (j, seen') := SSP.allocSlot (Q κ) seen req.ssid
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            (seen', assocSet st req.ssid fl₁))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        pure (.inr (.inl (some tr.desc)), s)
    | .inr (.inr (.inr a)) => fun (seen, st) =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), (seen, st))
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let (j, seen') := SSP.allocSlot (Q κ) seen sid
            let tr ← queryNet (NetR := DhMultiTriples F) ()
            let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
            pure (.inr (.inr (.inr (some (t.share i)))), (seen', st))
          else pure (.inr (.inr (.inr none)), (seen, st))
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), (seen, st'))

private def answerMultiTriples {F : DecodablePrimeOrderGroupFamily} {α : Type}
    (prog : ProbOracleComp (netSpec Unit (DhMultiTriples F)) α) (tr : DhMultiTriples F) :
    ProbComp α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun _ => pure tr) prog

attribute [local uc_norm]
  ProbOracleComp.runWith_bind ProbOracleComp.runWith_query ProbOracleComp.runWith_pure
  ProbOracleComp.runWith_sample ProbOracleComp.runWith_map
  OracleComp.interpret_bind OracleComp.interpret_query OracleComp.interpret_pure

/-! ### General `parFinLazy` bridging helpers -/

private theorem closeEval_parFinLazy_unitResource_some {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID) (s0 : SID → Option α)
    (x : α) (hs : s0 sid = some x) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      PMF.pure (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]; rw [hs]; simp

private theorem closeEval_parFinLazy_unitResource_none {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID) (s0 : SID → Option α)
    (hs : s0 sid = none) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      draw.eval.map fun x => (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]; rw [hs]; simp

private theorem eval_runFrom_parFinLazy_map_unitResource_step
    {SID α β : Type} [DecidableEq SID] (draw₁ : ProbComp α)
    (draw₂ : ProbComp DhTriple) (proj : α → DhTriple)
    (hdraw : draw₂.eval = draw₁.eval.map proj) {γ : Type} (sid : SID)
    (f : DhTriple → γ)
    (k : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => α))
      (β × List (SID × DhFlags)))
    (k' : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
      (β × List (SID × DhFlags)))
    (s0 : SID → Option α) (s0' : SID → Option DhTriple)
    (hs0 : ∀ x, s0' x = (s0 x).map proj)
    (ih : ∀ r (t0 : SID → Option α) (t0' : SID → Option DhTriple),
      (∀ x, t0' x = (t0 x).map proj) →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
        (k r) t0)).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
        (k' r) t0')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
        fun a => k (f (proj a))) s0)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
        (sid, ()) >>= fun t => k' (f t)) s0')).map (fun x => x.1.1) := by
  have hupd (a : α) (x : SID) :
      Function.update s0' sid (some (proj a)) x =
        (Function.update s0 sid (some a) x).map proj := by
    by_cases hx : x = sid <;> simp [Function.update, hx, hs0 x]
  uc_norm
  cases hs : s0 sid with
  | some a =>
    have hs' : s0' sid = some (proj a) := by rw [hs0 sid, hs]; rfl
    uc_norm [closeEval_parFinLazy_unitResource_some draw₁ sid s0 a hs,
      closeEval_parFinLazy_unitResource_some draw₂ sid s0' (proj a) hs']
    exact ih (f (proj a)) (Function.update s0 sid (some a))
      (Function.update s0' sid (some (proj a))) (hupd a)
  | none =>
    have hs' : s0' sid = none := by rw [hs0 sid, hs]; rfl
    uc_norm [closeEval_parFinLazy_unitResource_none draw₁ sid s0 hs,
      closeEval_parFinLazy_unitResource_none draw₂ sid s0' hs', hdraw]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    exact ih (f (proj a)) (Function.update s0 sid (some a))
      (Function.update s0' sid (some (proj a))) (hupd a)

private theorem eval_runFrom_parFinLazy_map_unitResource (F : DecodablePrimeOrderGroupFamily)
    {SID α β : Type} [DecidableEq SID] (d : F.Desc) (draw₁ : ProbComp α)
    (draw₂ : ProbComp DhTriple) (proj : α → DhTriple)
    (hdraw : draw₂.eval = draw₁.eval.map proj)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : SID → Option α) (s0' : SID → Option DhTriple)
    (hs0 : ∀ x, s0' x = (s0 x).map proj)
    (st : List (SID × DhFlags)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      ((dhMultiMappedOracle F SID proj d).runFrom cont st) s0)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      ((dhMultiTupleOracle F SID d).runFrom cont st) s0')).map (fun x => x.1.1) := by
  induction cont using OracleComp.induction generalizing s0 s0' st with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiMappedOracle F SID proj d),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s0' hs0 st
    · rw [runFrom_query_bind (dhMultiMappedOracle F SID proj d),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 s0' hs0 st
        | key =>
          let fl₁ := ((assocGet st sid).getD {}).setStarted i
          dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact eval_runFrom_parFinLazy_map_unitResource_step draw₁ draw₂ proj hdraw
            (γ := Option (F.Desc ⊕ List Bool)) sid
            (fun t => if fl₁.released (1 - i) then some (.inr t.key) else none)
            (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) (assocSet st sid fl₁))
            (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) (assocSet st sid fl₁))
            s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 (assocSet st sid fl₁))
      · exact ih (.inl none) s0 s0' hs0 st
      · exact ih (.inr (.inl (some d))) s0 s0' hs0 st
      · rcases a with ⟨i, req⟩ | ⟨sid, b⟩
        · exact ih (.inr (.inr (.inl none))) s0 s0' hs0 st
        · cases b with
          | leak i =>
            dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
            by_cases hst : ((assocGet st sid).getD {}).started i
            · simp only [hst, ↓reduceIte, bind_assoc, pure_bind]
              exact eval_runFrom_parFinLazy_map_unitResource_step draw₁ draw₂ proj hdraw
                (γ := DhMultiRealR F) sid
                (fun t => (.inr (.inr (.inr (some (t.share i)))) : DhMultiRealR F))
                (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) st)
                (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) st)
                s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 st)
            · simp only [hst, Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact ih (.inr (.inr (.inr none))) s0 s0' hs0 st
          | release i => exact ih (.inr (.inr (.inr none))) s0 s0' hs0 _

private theorem eval_parFinLazy_comp_eq_run {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} (draw : ProbComp α)
    (M : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E) (sInit : M.State)
    (hinit : M.init = pure sInit) (prog : ProbOracleComp E β) :
    ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).run (M.link prog)).eval =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).runFrom
        (M.runFrom prog sInit) (fun _ => none))).map (fun x => x.1.1) := by
  have h0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw).init = pure (fun _ => none) := rfl
  uc_norm [Machine.run, Machine.link, h0, hinit, Machine.closeEval]

/-! ### All-honest real world equals `parFinLazy` over `dhRealTriple` -/

/-- Exact real-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRealTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp DhTriple := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  return {
    share0 := shareWord F d x0
    share1 := shareWord F d x1
    key := F.encode d
      (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d) }

private def dhTripleOfExps (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : DhExps) :
    DhTriple :=
  { share0 := shareWord F d e.exp0
    share1 := shareWord F d e.exp1
    key := F.encode d
      (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) • F.generator d) }

private theorem eval_dhRealTriple_eq_exps (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    (dhRealTriple F κ d).eval = (dhResolveExps F κ d none).eval.map (dhTripleOfExps F d) := by
  simp only [dhRealTriple, dhResolveExps, dhTripleOfExps, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, shareWord_mod, ZMod.natCast_mod]

private structure RealEmptyInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (s0 : SID → Option DhExps)
    (flMap : List (SID × DhFlags))
    (s2 : DhMultiState F SID × (SID → Option DuplexState)) : Prop where
  secEq : s2.1.secParam = κ
  descEq : s2.1.desc = d
  flagsEq : ∀ sid,
    let fl := (assocGet flMap sid).getD {}
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    fl.started0 = sess.started0 ∧ fl.started1 = sess.started1 ∧
    fl.released0 = au.slot0.released ∧ fl.released1 = au.slot1.released
  expsMatch : ∀ sid,
    let sess := (assocGet s2.1.sessions sid).getD {}
    s0 sid = sess.exps ∧
    (s0 sid = none → !sess.started0 && !sess.started1) ∧
    (∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)
  slotMsg : ∀ sid (i : Fin 2),
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    (au.get i).msg =
      if sess.started i then
        match sess.exps with
        | some e => some (shareWord F d (e.get i))
        | none => none
      else none
  relImp : ∀ sid (i : Fin 2),
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    (au.get i).released = true → sess.started i = true

private theorem realEmptyInv_started_some {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)}
    {s2 : DhMultiState F SID × (SID → Option DuplexState)}
    (hinv : RealEmptyInv F κ d s0 flMap s2) (sid : SID) (i : Fin 2)
    (hs : ((assocGet flMap sid).getD {}).started i = true) :
    ∃ e, s0 sid = some e ∧ e.exp0 < F.order d ∧ e.exp1 < F.order d := by
  have hf := hinv.flagsEq sid
  have hm := hinv.expsMatch sid
  have hst : ((assocGet s2.1.sessions sid).getD {}).started i = true := by
    fin_cases i <;> simpa [hf.1, hf.2.1] using hs
  cases h0 : s0 sid with
  | none =>
    have hb := hm.2.1 h0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    fin_cases i <;> simp [hb.1, hb.2] at hst
  | some e => exact ⟨e, rfl, hm.2.2 e h0⟩

private theorem realEmptyInv_key_slotMsg (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hnone : s0 sid = none ∨ s0 sid = some e) :
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    ∀ x j,
      (((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).get j).msg =
        if res.2.1.started j ∧ x = sid ∨ x ≠ sid ∧ ((assocGet sm.sessions x).getD {}).started j then
          match (Function.update s0 sid (some e) x) with
          | some e' => some (shareWord F d (e'.get j))
          | none => none
        else none := by
  dsimp only
  intro x j
  by_cases hx : x = sid
  · subst hx
    have hmsg := hinv.slotMsg x j
    have hex : ((assocGet sm.sessions x).getD {}).exps = s0 x := (hinv.expsMatch x).1.symm
    dsimp only at hmsg ⊢
    rw [hex] at hmsg
    simp only [Function.update_self, Option.getD_some, dhMultiRealKeyStep]
    rcases hnone with h | h
    · have hb := (hinv.expsMatch x).2.1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      fin_cases i <;> fin_cases j <;>
        simp [hb.1, hb.2, AuthSlot.submit] at hmsg ⊢ <;> simp [hmsg]
    · fin_cases i <;> fin_cases j <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp [hs0, hs1, h, AuthSlot.submit] at hmsg ⊢ <;> simp [hmsg]
  · simp only [Function.update_of_ne hx, hx, and_false, false_or, ne_eq, not_false_eq_true,
      true_and]
    have hm := hinv.slotMsg x j
    dsimp only at hm ⊢
    rw [(hinv.expsMatch x).1]
    exact hm

private theorem realEmptyInv_key_relImp (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (x : SID) (j : Fin 2)
    (hr : (((Function.update auths sid (some (dhMultiRealKeyStep F d i e
      ((assocGet sm.sessions sid).getD {}) ((auths sid).getD { secParam := κ })).2.2) x).getD
        { secParam := κ }).get j).released = true) :
    ((assocGet (assocSet sm.sessions sid (dhMultiRealKeyStep F d i e
      ((assocGet sm.sessions sid).getD {}) ((auths sid).getD { secParam := κ })).2.1) x).getD
        {}).started j = true := by
  by_cases hx : x = sid
  · subst hx
    have hrel := hinv.relImp x j
    simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self,
      dhMultiRealKeyStep] at hr ⊢
    have hrel' : (((auths x).getD { secParam := κ }).get j).released = true := by
      cases hm0 : ((auths x).getD { secParam := κ }).slot0.msg <;>
        cases hm1 : ((auths x).getD { secParam := κ }).slot1.msg <;>
        fin_cases i <;> fin_cases j <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp_all [AuthSlot.submit, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    have hst := hrel hrel'
    fin_cases i <;> fin_cases j <;>
      cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
      simp [hs0, hs1] at hst ⊢
  · simp only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx] at hr ⊢
    exact hinv.relImp x j hr

private theorem realEmptyInv_key_flagsEq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (x : SID) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).started0 =
      ((assocGet (assocSet sm.sessions sid res.2.1) x).getD {}).started0 ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).started1 =
      ((assocGet (assocSet sm.sessions sid res.2.1) x).getD {}).started1 ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).released0 =
      ((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).slot0.released ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).released1 =
      ((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).slot1.released := by
  by_cases hx : x = sid
  · subst hx
    have hf := hinv.flagsEq x
    dsimp only
    simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self, dhMultiRealKeyStep]
    cases hm0 : ((auths x).getD { secParam := κ }).slot0.msg <;>
      cases hm1 : ((auths x).getD { secParam := κ }).slot1.msg <;>
      fin_cases i <;>
      cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
      simp [hm0, hm1, hs0, hs1, AuthSlot.submit, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  · dsimp only
    simp only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx]
    exact hinv.flagsEq x

private theorem realEmptyInv_key_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hl0 : e.exp0 < F.order d) (hl1 : e.exp1 < F.order d)
    (hnone : s0 sid = none ∨ s0 sid = some e) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    RealEmptyInv F κ d (Function.update s0 sid (some e)) (assocSet flMap sid fl₁)
      ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
        Function.update auths sid (some res.2.2)) := by
  refine ⟨hinv.secEq, hinv.descEq, fun x => realEmptyInv_key_flagsEq F i sid hinv x,
    fun x => ?_, fun x j => ?_, fun x j hr => realEmptyInv_key_relImp F i sid hinv x j hr⟩
  · by_cases hx : x = sid
    · subst hx
      dsimp only
      simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self, dhMultiRealKeyStep]
      refine ⟨?_, by simp, fun e' he' => by obtain rfl := Option.some.inj he'; exact ⟨hl0, hl1⟩⟩
      fin_cases i <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp [hs0, hs1]
    · simpa only [Function.update_of_ne hx, assocGet_assocSet_ne _ hx] using hinv.expsMatch x
  · have hm := realEmptyInv_key_slotMsg F i sid hinv hnone x j
    by_cases hx : x = sid
    · subst hx
      simp only [Function.update_self] at hm
      fin_cases i
      · by_cases hst : ((assocGet sm.sessions x).getD {}).started 0 <;>
          simpa [assocGet_assocSet_self, dhMultiRealKeyStep, hst] using hm
      · by_cases hst : ((assocGet sm.sessions x).getD {}).started 1 <;>
          simpa [assocGet_assocSet_self, dhMultiRealKeyStep, hst] using hm
    · simp only [Function.update_of_ne hx, hx, and_false, false_or, ne_eq, not_false_eq_true,
        true_and] at hm
      simpa only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx, ← (hinv.expsMatch x).1]
        using hm

private theorem realEmptyInv_key_out_eq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hnone : s0 sid = none ∨ s0 sid = some e) :
    (let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
     if fl₁.released (1 - i) then some (Sum.inr (dhTripleOfExps F d e).key) else none) =
    (dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })).1 := by
  have hf := hinv.flagsEq sid; have hm := hinv.expsMatch sid
  have hmsg0 := hinv.slotMsg sid 0; have hmsg1 := hinv.slotMsg sid 1
  have hrel0 := hinv.relImp sid 0; have hrel1 := hinv.relImp sid 1
  have hk01 := deriveKey_shareWord F d e.exp0 e.exp1
  have hk10 : deriveKey F d e.exp1 (shareWord F d e.exp0) =
      some (F.encode d (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) •
        F.generator d)) := by rw [deriveKey_shareWord, mul_comm]
  dsimp only [dhMultiRealKeyStep, dhTripleOfExps] at hmsg0 hmsg1 hrel0 hrel1 hf ⊢
  rcases hnone with hs | hs
  · have hb := hm.2.1 hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    rw [hm.1.symm.trans hs] at hmsg0 hmsg1
    fin_cases i
    · cases h0 : ((auths sid).getD { secParam := κ }).slot1.released <;>
        simp [hb.1, hb.2, AuthSlot.submit, AuthSlot.read, hf.2.2.1, hf.2.2.2, h0] at hrel1 ⊢
    · cases h0 : ((auths sid).getD { secParam := κ }).slot0.released <;>
        simp [hb.1, hb.2, AuthSlot.submit, AuthSlot.read, hf.2.2.1, hf.2.2.2, h0] at hrel0 ⊢
  · have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e := hm.1.symm.trans hs
    rw [hexp] at hmsg0 hmsg1
    fin_cases i <;>
      cases hr : ((auths sid).getD { secParam := κ }).slot1.released <;>
      cases hr0 : ((auths sid).getD { secParam := κ }).slot0.released <;>
      cases hs0 : ((assocGet sm.sessions sid).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions sid).getD {}).started1 <;>
      simp only [hr, hr0, hs0, hs1, DhFlags.setStarted, DhFlags.released,
        DhSessionState.started, DhExps.get, DuplexState.get, DuplexState.set, AuthSlot.submit,
        AuthSlot.read, hf.2.2.1, hf.2.2.2] at hmsg0 hmsg1 hrel0 hrel1 ⊢
    all_goals simp_all

private theorem realEmptyInv_key_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (i : Fin 2) (sid : SID)
    (s0 : SID → Option DhExps)
    (flMap : List (SID × DhFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let f1 : DhExps →
        execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) ×
        List (SID × DhFlags) :=
      fun e =>
        let t := dhTripleOfExps F d e
        (if fl₁.released (1 - i) then some (.inr t.key) else none, assocSet flMap sid fl₁)
    let f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState) :=
      fun e =>
        let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
          ((auths sid).getD { secParam := κ })
        ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
          Function.update auths sid (some res.2.2))
    Machine.closeEval
      (((dhMultiRealMachine F gen SID κ ∅).handle (.inl (i, ⟨sid, .key⟩))).run (sm, auths)) =
      (Machine.closeEval
        (((SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).handle
          (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
    ∀ y ∈ (Machine.closeEval
        (((SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).handle
          (sid, ())).run s0)).support,
      RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  have hhandle := dhMultiRealMachine_handle_inl_key F gen κ ∅ hi sid sm auths
  rw [hinv.secEq, hinv.descEq] at hhandle
  have hm := hinv.expsMatch sid
  dsimp only
  cases hs0 : s0 sid with
  | none =>
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = none := hm.1.symm.trans hs0
    uc_norm [closeEval_parFinLazy_unitResource_none (dhResolveExps F κ d none) sid s0 hs0,
      hhandle, hexp]
    refine ⟨Probability.PMF.map_congr_on_support _ _ _ fun e _ => ?_, fun y hy => ?_⟩
    · exact Prod.ext (realEmptyInv_key_out_eq F i sid hinv (.inl hs0)).symm
        (by dsimp only; rw [hinv.secEq, hinv.descEq]; rfl)
    · supp_cases hy with ⟨e, he, rfl⟩
      obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
      exact realEmptyInv_key_preserves F i sid hinv hl0 hl1 (.inl hs0)
  | some e0 =>
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e0 := hm.1.symm.trans hs0
    obtain ⟨hl0, hl1⟩ := hm.2.2 e0 hs0
    uc_norm [closeEval_parFinLazy_unitResource_some (dhResolveExps F κ d none) sid s0 e0 hs0,
      hhandle, hexp, dhResolveExps_some_eq hl0 hl1]
    refine ⟨congrArg PMF.pure (Prod.ext (realEmptyInv_key_out_eq F i sid hinv (.inr hs0)).symm
      (by rw [hinv.secEq, hinv.descEq]; rfl)), fun y hy => ?_⟩
    supp_cases hy
    exact realEmptyInv_key_preserves F i sid hinv hl0 hl1 (.inr hs0)

private theorem realEmptyInv_update_noop_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    RealEmptyInv F κ d s0 flMap
      (sm, Function.update auths sid (some ((auths sid).getD { secParam := κ }))) := by
  have hget (x : SID) :
      ((Function.update auths sid (some ((auths sid).getD { secParam := κ })) x).getD
        { secParam := κ }) = (auths x).getD { secParam := κ } := by
    by_cases hx : x = sid <;> simp [Function.update, hx]
  exact ⟨hinv.secEq, hinv.descEq, fun x => by simp only [hget]; exact hinv.flagsEq x,
    hinv.expsMatch, fun x j => by simp only [hget]; exact hinv.slotMsg x j,
    fun x j hr => by simp only [hget] at hr; exact hinv.relImp x j hr⟩

private theorem realEmptyInv_release_flagsEq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) (x : SID) :
    let fl := (assocGet flMap sid).getD {}
    let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
    let au' := ((auths sid).getD { secParam := κ }).set i
      (((auths sid).getD { secParam := κ }).get i).release
    let auths' := Function.update auths sid (some au')
    ((assocGet flMap' x).getD {}).started0 = ((assocGet sm.sessions x).getD {}).started0 ∧
    ((assocGet flMap' x).getD {}).started1 = ((assocGet sm.sessions x).getD {}).started1 ∧
    ((assocGet flMap' x).getD {}).released0 =
      ((auths' x).getD { secParam := κ }).slot0.released ∧
    ((assocGet flMap' x).getD {}).released1 =
      ((auths' x).getD { secParam := κ }).slot1.released := by
  by_cases hx : x = sid
  · subst hx
    have hf := hinv.flagsEq x
    have hmsg := hinv.slotMsg x i
    have hm := hinv.expsMatch x
    dsimp only at hf hmsg hm ⊢
    rw [Function.update_self, Option.getD_some]
    by_cases hs : ((assocGet flMap x).getD {}).started i
    · have hst : ((assocGet sm.sessions x).getD {}).started i = true := by
        fin_cases i <;> simpa [hf.1, hf.2.1] using hs
      have hexp : ∃ e, ((assocGet sm.sessions x).getD {}).exps = some e := by
        cases h0 : s0 x with
        | none =>
          have hb := hm.2.1 h0
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
          fin_cases i <;> simp [hb.1, hb.2] at hst
        | some e => exact ⟨e, hm.1.symm.trans h0⟩
      rcases hexp with ⟨e, he⟩
      have hsome : (((auths x).getD { secParam := κ }).get i).msg.isSome = true := by
        simp [hmsg, hst, he]
      simp only [hs, ↓reduceIte, assocGet_assocSet_self, Option.getD_some]
      fin_cases i <;> simp_all [AuthSlot.release]
    · have hst : ((assocGet sm.sessions x).getD {}).started i = false := by
        fin_cases i <;> simpa [hf.1, hf.2.1] using hs
      have hm0 : (((auths x).getD { secParam := κ }).get i).msg = none := by simp [hmsg, hst]
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      fin_cases i <;> simp_all [AuthSlot.release]
  · dsimp only
    by_cases hs : ((assocGet flMap sid).getD {}).started i <;>
      simpa only [hs, ↓reduceIte, Bool.false_eq_true, assocGet_assocSet_ne _ hx,
        Function.update_of_ne hx] using hinv.flagsEq x

private theorem realEmptyInv_release_relImp (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    (x : SID) (j : Fin 2)
    (hr : ((Function.update auths sid (some (((auths sid).getD { secParam := κ }).set i
      (((auths sid).getD { secParam := κ }).get i).release)) x).getD
        { secParam := κ } |>.get j).released = true) :
    ((assocGet sm.sessions x).getD {}).started j = true := by
  by_cases hx : x = sid
  · subst hx
    rw [Function.update_self, Option.getD_some] at hr
    have hrel := hinv.relImp x j
    have hmsg := hinv.slotMsg x i
    dsimp only at hrel hmsg
    by_cases hij : i = j
    · subst hij
      have hr' : (AuthSlot.release (((auths x).getD { secParam := κ }).get i)).released = true := by
        simpa [DuplexState.get_set_self] using hr
      cases hst : ((assocGet sm.sessions x).getD {}).started i with
      | true => rfl
      | false =>
        by_cases hm : (((auths x).getD { secParam := κ }).get i).msg.isSome
        · have hmsg' : (((auths x).getD { secParam := κ }).get i).msg = none := by
            simpa [hst] using hmsg
          simp [hmsg'] at hm
        · simp only [AuthSlot.release, hm, Bool.false_eq_true, ↓reduceIte] at hr'
          exact hst.symm.trans (hrel hr')
    · exact hrel (by simpa [DuplexState.get_set_of_ne _ (Ne.symm hij)] using hr)
  · rw [Function.update_of_ne hx] at hr
    exact hinv.relImp x j hr

private theorem realEmptyInv_release_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    let fl := (assocGet flMap sid).getD {}
    let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
    let step := DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
      ((auths sid).getD { secParam := κ })
    RealEmptyInv F κ d s0 flMap' (sm, Function.update auths sid (some step.2)) := by
  have hrouted : (DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
      ((auths sid).getD { secParam := κ })).2 =
      ((auths sid).getD { secParam := κ }).set i
        (((auths sid).getD { secParam := κ }).get i).release := rfl
  refine ⟨hinv.secEq, hinv.descEq, fun x => ?_, hinv.expsMatch, fun x j => ?_, fun x j hr => ?_⟩
  · simpa [hrouted] using realEmptyInv_release_flagsEq F i sid hinv x
  · by_cases hx : x = sid
    · subst hx
      dsimp only
      simp only [Function.update_self, Option.getD_some, hrouted]
      have hmsg := hinv.slotMsg x j
      have hrelMsg (s : AuthSlot) : (AuthSlot.release s).msg = s.msg := by
        cases h : s.msg <;> simp [AuthSlot.release, h]
      dsimp only at hmsg
      fin_cases i <;> fin_cases j <;> simpa [hrelMsg] using hmsg
    · dsimp only
      rw [Function.update_of_ne hx]
      exact hinv.slotMsg x j
  · exact realEmptyInv_release_relImp F i sid hinv x j (by simpa [hrouted] using hr)

private theorem realEmptyInv_duplex_leak (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (sid : SID) (i : Fin 2)
    (s0 : SID → Option DhExps)
    (flMap : List (SID × DhFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    (∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩)))) ×
          List (SID × DhFlags)))
        (g : List (SID × DhFlags) → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap = ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (sm, auths)) =
        p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, RealEmptyInv F κ d s0 y.2 (g y.2)) ∨
    (∃ (sid' : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩)))) ×
          List (SID × DhFlags))
        (f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid', ())
          >>= (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (sm, auths)) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid', ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid', ())).run s0)).support,
        RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  have hr := dhMultiRealMachine_handle_inr_inr_inr F gen κ ∅ (.inr ⟨sid, .leak i⟩) sm auths
  let au := (auths sid).getD { secParam := κ }
  let auths' := Function.update auths sid (some au)
  have hleak : DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.leak i)) au =
      (.inr (au.get i).msg, au) := rfl
  by_cases hs : ((assocGet flMap sid).getD {}).started i
  · obtain ⟨e0, hs0, -, -⟩ := realEmptyInv_started_some hinv sid i hs
    have hmsg := hinv.slotMsg sid i
    have hf := hinv.flagsEq sid
    have hm := hinv.expsMatch sid
    have hst : ((assocGet sm.sessions sid).getD {}).started i = true := by
      fin_cases i <;> simp_all
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e0 := hm.1.symm.trans hs0
    have hmsgEq : (au.get i).msg = some (shareWord F d (e0.get i)) := by simp [au, hmsg, hst, hexp]
    refine .inr ⟨sid,
      fun e => (.inr (.inr (.inr (some ((dhTripleOfExps F d e).share i)))), flMap),
      fun _ => (sm, auths'), ?_, ?_, ?_⟩
    · dsimp only [dhMultiMappedOracle, StateT.run]; simp [hs]
    · have htri : (dhTripleOfExps F d e0).share i = shareWord F d (e0.get i) := by
        fin_cases i <;> rfl
      refine hr.trans ((congrArg (fun m => PMF.pure
        ((Sum.inr (Sum.inr (Sum.inr m)) : DhMultiRealR F), (sm, auths')))
        (hmsgEq.trans (congrArg some htri.symm))).trans ?_)
      rw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0]
      exact (PMF.pure_map
        (fun y : DhExps × (SID → Option DhExps) =>
          ((Sum.inr (Sum.inr (Sum.inr (some ((dhTripleOfExps F d y.1).share i)))) :
            DhMultiRealR F), (sm, auths')))
        (e0, Function.update s0 sid (some e0))).symm
    · intro y hy
      supp_cases hy [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0]
      rw [Function.update_eq_self_iff.mpr hs0.symm]
      exact realEmptyInv_update_noop_preserves F sid hinv
  · have hmsg := hinv.slotMsg sid i
    have hf := hinv.flagsEq sid
    have hst : ((assocGet sm.sessions sid).getD {}).started i = false := by
      fin_cases i <;> simp_all
    have hmsgEq : (au.get i).msg = none := by simp [au, hmsg, hst]
    refine .inl ⟨pure (.inr (.inr (.inr none)), flMap), fun _ => (sm, auths'), ?_, ?_, ?_⟩
    · dsimp only [dhMultiMappedOracle, StateT.run]; simp [hs]
    · refine hr.trans ((congrArg (fun m => PMF.pure
        ((Sum.inr (Sum.inr (Sum.inr m)) : DhMultiRealR F), (sm, auths'))) hmsgEq).trans ?_)
      rw [ProbComp.eval_pure, PMF.pure_map]
    · intro y hy
      supp_cases hy
      exact realEmptyInv_update_noop_preserves F sid hinv

private theorem realEmptyInv_duplex_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps)
    (flMap : List (SID × DhFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    (∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) ×
          List (SID × DhFlags)))
        (g : List (SID × DhFlags) → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr a)))).run flMap = ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run (sm, auths)) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, RealEmptyInv F κ d s0 y.2 (g y.2)) ∨
    (∃ (sid : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) ×
          List (SID × DhFlags))
        (f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle (.inr (.inr (.inr a)))).run flMap =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
          (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run (sm, auths)) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support,
        RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  have hr := dhMultiRealMachine_handle_inr_inr_inr F gen κ ∅ a sm auths
  rcases a with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, b⟩
  · refine .inl ⟨pure (.inr (.inr (.inl none)), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
    · simp only [hr, Finset.notMem_empty, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · intro y hy
      supp_cases hy
      exact hinv
  · cases b with
    | leak i => exact realEmptyInv_duplex_leak F gen κ d sid i s0 flMap sm auths hinv
    | release i =>
      let fl := (assocGet flMap sid).getD {}
      let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
      let step := DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
        ((auths sid).getD { secParam := κ })
      refine .inl ⟨pure (.inr (.inr (.inr none)), flMap'),
        fun _ => (sm, Function.update auths sid (some step.2)), rfl, ?_, ?_⟩
      · rw [hr, ProbComp.eval_pure]
        simp only [PMF.pure_map]
        rfl
      · intro y hy
        supp_cases hy
        exact realEmptyInv_release_preserves F i sid hinv

private theorem eval_runFrom_dhMultiRealMachine_eq_parFinLazy
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((dhMultiRealMachine F gen SID κ ∅).runFrom cont
      ({ secParam := κ, desc := d, sessions := [] }, fun _ => none))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).runFrom cont [])
        (fun _ => none))).map (fun x => x.1.1) := by
  symm
  refine eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none))
    (dhMultiMappedOracle F SID (dhTripleOfExps F d) d) (dhMultiRealMachine F gen SID κ ∅)
    (RealEmptyInv F κ d)
    (fun s0 flMap s2 hinv q => Or.inr (by
      rcases s2 with ⟨sm, auths⟩
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params =>
          refine .inl ⟨pure (some (.inl d), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
          · refine (congrArg Machine.closeEval (dhMultiRealMachine_handle_inl_params _ _ _ _
              (Finset.notMem_empty i) sid (sm, auths))).trans ?_
            rw [Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
            exact congrArg (fun d' => PMF.pure (some (Sum.inl d'), (sm, auths))) hinv.descEq
          · intro y hy
            supp_cases hy
            exact hinv
        | key =>
          obtain ⟨hkey1, hkey2⟩ := realEmptyInv_key_step F gen κ d i sid s0 flMap sm auths hinv
          refine .inr ⟨sid, _, fun e =>
            let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
              ((auths sid).getD { secParam := κ })
            ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
              Function.update auths sid (some res.2.2)),
            rfl, hkey1, hkey2⟩
      · refine .inl ⟨pure (.inl none, flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
        · refine (congrArg Machine.closeEval
            (dhMultiRealMachine_handle_inr_inl F gen κ ∅ i req sm auths)).trans ?_
          uc_norm
        · intro y hy
          supp_cases hy
          exact hinv
      · refine .inl ⟨pure (.inr (.inl (some d)), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
        · refine (congrArg Machine.closeEval
            (dhMultiRealMachine_handle_inr_inr_inl F gen κ ∅ (sm, auths))).trans ?_
          rw [Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
          exact congrArg (fun d' => PMF.pure (Sum.inr (Sum.inl (some d')), (sm, auths))) hinv.descEq
        · intro y hy
          supp_cases hy
          exact hinv
      · exact realEmptyInv_duplex_step F gen κ d a s0 flMap sm auths hinv))
    cont (fun _ => none) [] ({ secParam := κ, desc := d, sessions := [] }, fun _ => none)
    { secEq := rfl, descEq := rfl, flagsEq := fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      expsMatch := fun _ => ⟨rfl, fun _ => rfl, fun _ h => by simp at h⟩,
      slotMsg := fun _ j => by fin_cases j <;> rfl,
      relImp := fun _ j h => by
        fin_cases j <;> simp only [DuplexState.get, Option.getD] at h <;> cases h }

/-- Exact all-honest (`C = ∅`) real-world execution equals the `parFinLazy` `dhRealTriple` tuple
world. -/
theorem eval_exec_dhMultiReal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (dhMultiReal F gen SID) A ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_eq_exec_dummy (dhMultiReal F gen SID) A ∅ Z κ aux, exec_dummyAdversary]
  set Z' := absorbAdversary ∅ A Z κ aux
  have hinitR : (dhMultiRealMachine F gen SID κ ∅).init =
      (fun d => (({ secParam := κ, desc := d, sessions := [] } : DhMultiState F SID),
        fun _ => none)) <$> gen κ := by
    uc_norm [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, IdealFunctionality.multiSessionProtocol, Machine.comp,
      IdealFunctionality.toProtocol, bind_pure_comp]
  rw [Machine.eval_run_eq_bind_closeEval, hinitR]
  uc_norm
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have hstep1 := eval_runFrom_dhMultiRealMachine_eq_parFinLazy F gen κ d Z'
  have hstep2 := eval_runFrom_parFinLazy_map_unitResource F d (dhResolveExps F κ d none)
    (dhRealTriple F κ d) (dhTripleOfExps F d) (eval_dhRealTriple_eq_exps F κ d) Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  rw [eval_parFinLazy_comp_eq_run (dhRealTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  exact hstep1.trans hstep2

/-! ### All-honest ideal world equals `parFinLazy` over `dhRandomTriple` -/

/-- Exact ideal-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRandomTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp DhTriple := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  let k ← uniformKey F d
  return { share0 := shareWord F d x0, share1 := shareWord F d x1, key := k }

private noncomputable def dhIdealPairDraw (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp (DhExps × List Bool) := do
  let e ← dhResolveExps F κ d none
  let k ← uniformKey F d
  return (e, k)

private def dhRandomTripleOfPair (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (p : DhExps × List Bool) : DhTriple :=
  { share0 := shareWord F d p.1.exp0, share1 := shareWord F d p.1.exp1, key := p.2 }

private theorem eval_dhRandomTriple_eq_pair (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    (dhRandomTriple F κ d).eval =
      (dhIdealPairDraw F κ d).eval.map (dhRandomTripleOfPair F d) := by
  simp only [dhRandomTriple, dhIdealPairDraw, dhRandomTripleOfPair, dhResolveExps,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, shareWord_mod]

private abbrev DhIdealExpsState (SID : Type) : Type :=
  List (SID × DhSimState) × List (SID × KeState)

private def keReq (ke : KeState) (i : Fin 2) : Bool :=
  if i = 0 then ke.req0 else ke.req1

@[local simp] private theorem keReq_zero (ke : KeState) : keReq ke 0 = ke.req0 := rfl
@[local simp] private theorem keReq_one (ke : KeState) : keReq ke 1 = ke.req1 := rfl

@[reducible] private noncomputable def dhMultiIdealExpsOracle
    (F : DecodablePrimeOrderGroupFamily) (SID : Type) [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (discardOnKey : Bool) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := DhIdealExpsState SID
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (simMap, keMap) =>
        match req.input with
        | .params => pure (some (.inl d), (simMap, keMap))
        | .key => do
          let ke0 := (assocGet keMap req.ssid).getD
            { secParam := κ, external := false, key := none }
          let ke1 ←
            if ke0.key.isNone then do
              let k ← ProbOracleComp.sample (uniformKey F d)
              pure { ke0 with key := some k }
            else pure ke0
          let (out, ke2) := KeState.input i ke1
          if discardOnKey then
            let _ ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (req.ssid, ())
            pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke2))
          else
            pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke2))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => pure (.inr (.inl (some d)), s)
    | .inr (.inr (.inr a)) => fun (simMap, keMap) =>
        let sid := routedNetSID a
        let sim0 := (assocGet simMap sid).getD { auth := { secParam := κ } }
        let ke0 := (assocGet keMap sid).getD { secParam := κ, external := false, key := none }
        if ke0.req0 || ke0.req1 then do
          let e ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
          let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
          pure (.inr (.inr r), (assocSet simMap sid sim1, assocSet keMap sid ke1))
        else
          let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
            { sim0.auth with secParam := κ }
          pure (.inr (.inr step.1), (assocSet simMap sid { sim0 with auth := step.2 }, keMap))

private theorem dhMultiIdealMachine_handle_inl_key_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (i : Fin 2) (sid : SID)
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) (hext : ke.external = false) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inl (i, ⟨sid, .key⟩))).run (sim, ke)) =
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    (if ke0.key.isNone then
      (uniformKey F ke.desc).eval.map fun k => { ke0 with key := some k }
     else PMF.pure ke0).map fun ke1 =>
      let (out, ke2) := KeState.input i ke1
      (Sum.inr <$> out, (sim, { ke with sessions := assocSet ke.sessions sid ke2 })) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
    (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) κ ∅ (Finset.notMem_empty i)
    ⟨sid, .key⟩ (sim, ke))).trans ?_
  uc_norm [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
    KeGroupMultiState.resolveKey, hext, Bool.not_false, Bool.true_and, StateT.run]
  cases hkey : ((assocGet ke.sessions sid).getD ke.emptySession).key <;>
    uc_norm [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]

private theorem dhMultiIdealMachine_handle_inr_inr_inr_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) (hsec : ke.secParam = κ) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let sessInit := assocSet ke.sessions sid ke0
    if ke0.req0 || ke0.req1 then
      (dhResolveExps F κ ke.desc sess.exps).eval.map fun e =>
        let res := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sess ke.desc ke0
        ((Sum.inr (.inr res.1) : DhMultiRealR F),
          (assocSet sim sid res.2.1, { ke with sessions := assocSet ke.sessions sid res.2.2 }))
    else
      let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
        { sess.auth with secParam := κ }
      PMF.pure ((Sum.inr (.inr step.1) : DhMultiRealR F),
        (assocSet sim sid { sess with auth := step.2 }, { ke with sessions := sessInit })) := by
  simpa [← Bool.or_eq_true] using
    closeEval_dhMultiIdealMachine_inr_inr_inr F gen κ ∅ a sim ke hsec

private structure IdealLazyInv1 (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID) : Prop where
  simEq : s1.1 = s2.1
  secEq : s2.2.secParam = κ
  extFalse : s2.2.external = false
  descEq : s2.2.desc = d
  keEq : ∀ sid,
    (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none } =
      (assocGet s2.2.sessions sid).getD s2.2.emptySession
  expsMatch : ∀ sid,
    let sim := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    s0 sid = sim.exps ∧
    (∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)

private theorem idealLazyInv1_key_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (i : Fin 2) (sid : SID) (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2) :
    ∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) × DhIdealExpsState SID))
        (g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inl (i, ⟨sid, .key⟩))).run s1 =
        ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inl (i, ⟨sid, .key⟩))).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, IdealLazyInv1 F κ d s0 y.2 (g y.2) := by
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) × DhIdealExpsState SID) := do
    let ke1 ← if ke0.key.isNone then (fun k => { ke0 with key := some k }) <$> uniformKey F d
      else pure ke0
    let (out, ke2) := KeState.input i ke1
    pure (Sum.inr <$> out, (s1.1, assocSet s1.2 sid ke2))
  let g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID :=
    fun q =>
      let ks := s2.2
      let keQ := (assocGet q.2 sid).getD { secParam := κ, external := false, key := none }
      (q.1, { ks with sessions := assocSet ks.sessions sid keQ })
  have h1 : ((dhMultiIdealExpsOracle F SID κ d false).handle (.inl (i, ⟨sid, .key⟩))).run s1 =
      ProbOracleComp.sample p := by
    rcases s1 with ⟨sim1, ke1⟩
    dsimp only [dhMultiIdealExpsOracle, StateT.run, p, ke0]
    cases hk : ((assocGet ke1 sid).getD { secParam := κ, external := false, key := none }).key
    · simp only [Option.isNone_none, ↓reduceIte, bind_pure_comp, pure_bind]; rfl
    · simp
  have h2 := dhMultiIdealMachine_handle_inl_key_empty F gen κ i sid s2.1 s2.2 hinv.extFalse
  rw [hinv.descEq, ← hinv.keEq sid, ← hinv.simEq] at h2
  refine ⟨p, g, h1, ?_, fun y hy => ?_⟩
  · rw [show s2 = (s1.1, s2.2) from Prod.ext hinv.simEq.symm rfl]
    refine h2.trans ?_
    dsimp only [p, g, ke0]
    cases hk : ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).key <;>
      · simp [assocGet_assocSet_self, Option.getD_some, hinv.descEq, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.map_comp, Function.comp_def]
        rfl
  · dsimp only [p, ke0] at hy
    cases hk : ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).key
    · supp_cases hy [hk, Option.isNone_none, ↓reduceIte]
      refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, hinv.expsMatch⟩
      by_cases hx : x = sid
      · subst hx; simp [g, KeGroupMultiState.emptySession, hinv.secEq, hinv.extFalse]
      · simp only [g, assocGet_assocSet_ne _ hx]; exact hinv.keEq x
    · supp_cases hy [hk, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, hinv.expsMatch⟩
      by_cases hx : x = sid
      · subst hx; simp [g, hinv.keEq x]
      · simp only [g, assocGet_assocSet_ne _ hx]; exact hinv.keEq x

private theorem idealLazyInv1_duplex_step_ready_inv (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (y : DhExps × (SID → Option DhExps))
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).handle (routedNetSID a, ())).run s0)).support) :
    let sid := routedNetSID a
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let r := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) y.1 sim0 d ke0
    IdealLazyInv1 F κ d y.2 (assocSet s1.1 sid r.2.1, assocSet s1.2 sid r.2.2)
      (assocSet s1.1 sid r.2.1, { s2.2 with sessions := assocSet s2.2.sessions sid r.2.2 }) := by
  let sid := routedNetSID a
  have hm := hinv.expsMatch sid
  have hsup : y.2 = Function.update s0 sid (some y.1) ∧
      y.1.exp0 < F.order d ∧ y.1.exp1 < F.order d := by
    cases hs0 : s0 sid with
    | none =>
      rw [closeEval_parFinLazy_unitResource_none _ sid s0 hs0] at hy
      supp_cases hy with ⟨e, he, rfl⟩
      obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
      exact ⟨rfl, hl0, hl1⟩
    | some e0 =>
      rw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0] at hy
      supp_cases hy
      exact ⟨rfl, hm.2 e0 hs0⟩
  refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = sid
    · subst hx
      simp [sid, dhMultiIdealDuplexStep, KeGroupMultiState.emptySession, hinv.secEq, hinv.extFalse]
    · simpa only [sid, KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using hinv.keEq x
  · by_cases hx : x = sid
    · subst hx
      dsimp only [sid] at hsup ⊢
      simp only [dhMultiIdealDuplexStep, assocGet_assocSet_self, Option.getD_some, hsup.1,
        Function.update_self]
      refine ⟨trivial, fun e' he' => ?_⟩
      obtain rfl := Option.some.inj he'
      exact ⟨hsup.2.1, hsup.2.2⟩
    · dsimp only [sid] at hx hsup ⊢
      simpa only [hsup.1, Function.update_of_ne hx, assocGet_assocSet_ne _ hx] using
        hinv.expsMatch x

private theorem idealLazyInv1_duplex_step_ready (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) = true) :
    ∃ (sid : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID)
        (f2 : DhExps → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
          (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support,
        IdealLazyInv1 F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  rcases s2 with ⟨sim2, ke2⟩
  have hsim : s1.1 = sim2 := hinv.simEq
  subst hsim
  let sid := routedNetSID a
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have h2 := dhMultiIdealMachine_handle_inr_inr_inr_empty F gen κ a s1.1 ke2 hinv.secEq
  dsimp only at h2
  rw [hinv.descEq, ← hinv.keEq sid] at h2
  refine ⟨sid,
    fun e =>
      let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
      (.inr (.inr r), (assocSet s1.1 sid sim1, assocSet s1.2 sid ke1)),
    fun e =>
      let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
      (assocSet s1.1 sid sim1, { ke2 with sessions := assocSet ke2.sessions sid ke1 }),
    ?_, ?_, fun y hy => idealLazyInv1_duplex_step_ready_inv F κ d a s0 s1 (s1.1, ke2) hinv y hy⟩
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hreq, ↓reduceIte]
    rfl
  · dsimp only [sid] at h2
    simp only [hreq, ↓reduceIte] at h2
    have hm := hinv.expsMatch sid
    cases hs0 : s0 sid with
    | none =>
      have hex : sim0.exps = none := hm.1.symm.trans hs0
      dsimp only [sim0, sid] at hex
      refine h2.trans ?_
      uc_norm [closeEval_parFinLazy_unitResource_none _ sid s0 hs0, hex]
      refine congrArg (fun fn => PMF.map fn (dhResolveExps F κ d none).eval) (funext fun e => ?_)
      dsimp only [sim0, ke0, sid]
      rw [hinv.descEq]
      rfl
    | some e0 =>
      have hex : sim0.exps = some e0 := hm.1.symm.trans hs0
      dsimp only [sim0, sid] at hex
      refine h2.trans ?_
      uc_norm [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0, hex,
        dhResolveExps_some_eq (hm.2 e0 hs0).1 (hm.2 e0 hs0).2]
      dsimp only [sim0, ke0, sid]
      rw [hinv.descEq]
      rfl

private theorem idealLazyInv1_duplex_step_idle (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) ≠ true) :
    ∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID))
        (g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, IdealLazyInv1 F κ d s0 y.2 (g y.2) := by
  rcases s2 with ⟨sim2, ke2⟩
  have hsim : s1.1 = sim2 := hinv.simEq
  subst hsim
  let sid := routedNetSID a
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
    { sim0.auth with secParam := κ }
  let sessInit := assocSet ke2.sessions sid ke0
  have h2 := dhMultiIdealMachine_handle_inr_inr_inr_empty F gen κ a s1.1 ke2 hinv.secEq
  dsimp only at h2
  rw [hinv.descEq, ← hinv.keEq sid] at h2
  have hreqF : (((assocGet s1.2 (routedNetSID a)).getD
      { secParam := κ, external := false, key := none }).req0 ||
    ((assocGet s1.2 (routedNetSID a)).getD
      { secParam := κ, external := false, key := none }).req1) = false :=
    Bool.eq_false_iff.mpr hreq
  refine ⟨pure (.inr (.inr step.1), (assocSet s1.1 sid { sim0 with auth := step.2 }, s1.2)),
    fun p => (p.1, { ke2 with sessions := sessInit }), ?_, ?_, ?_⟩
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hreqF, Bool.false_eq_true, ↓reduceIte]
    rfl
  · dsimp only [sid] at h2
    simp only [hreqF, Bool.false_eq_true, ↓reduceIte] at h2
    refine h2.trans ((congrArg (fun d' => PMF.pure
      ((Sum.inr (Sum.inr step.1) : DhMultiRealR F),
        (assocSet s1.1 sid { sim0 with auth := step.2 },
         { ke2 with desc := d', sessions := sessInit }))) hinv.descEq.symm).trans ?_)
    rw [ProbComp.eval_pure, PMF.pure_map]
  · intro y hy
    supp_cases hy
    refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = sid
      · subst hx
        simp [sessInit, ke0, KeGroupMultiState.emptySession]
      · simpa only [sessInit, KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using
          hinv.keEq x
    · by_cases hx : x = sid
      · subst hx
        simpa [assocGet_assocSet_self] using hinv.expsMatch sid
      · simpa only [assocGet_assocSet_ne _ hx] using hinv.expsMatch x

private theorem eval_runFrom_dhMultiIdeal_empty_step2_key (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type} (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) →
      ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (ih : ∀ r (s0' : SID → Option DhExps) s1',
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0')).map Prod.fst =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d false).runFrom (k r) s1') s0')).map Prod.fst) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle
          (.inl ⟨i, ⟨sid, .key⟩⟩)).run s1 >>= fun r =>
          (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d false).handle
          (.inl ⟨i, ⟨sid, .key⟩⟩)).run s1 >>= fun r =>
          (dhMultiIdealExpsOracle F SID κ d false).runFrom (k r.1) r.2) s0)).map Prod.fst := by
  have hhand (b : Bool) : ((dhMultiIdealExpsOracle F SID κ d b).handle
      (.inl ⟨i, ⟨sid, .key⟩⟩)).run s1 =
      (do
        let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
        let ke1 ← if ke0.key.isNone then do
            let k ← ProbOracleComp.sample (uniformKey F d)
            pure { ke0 with key := some k }
          else pure ke0
        let (out, ke2) := KeState.input i ke1
        if b then do
          let _ ← ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
            (sid, ())
          pure (Sum.inr <$> out, (s1.1, assocSet s1.2 sid ke2))
        else pure (Sum.inr <$> out, (s1.1, assocSet s1.2 sid ke2))) := rfl
  rw [hhand true, hhand false]
  cases hk : ((assocGet s1.2 sid).getD
      { secParam := κ, external := false, key := none }).key.isNone
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    refine (eval_runFrom_parFinLazy_discard_query
      (M₀ := dhUnitResource (dhResolveExps F κ d none)) id (fun _ => rfl) sid _ s0).trans ?_
    exact ih _ s0 _
  · simp only [hk, ↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind]
    rw [Machine.closeEval_runFrom_sample_bind, Machine.closeEval_runFrom_sample_bind,
      PMF.map_bind, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
    refine (eval_runFrom_parFinLazy_discard_query
      (M₀ := dhUnitResource (dhResolveExps F κ d none)) id (fun _ => rfl) sid _ s0).trans ?_
    exact ih _ s0 _

private theorem eval_runFrom_dhMultiIdeal_empty_step2 (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : SID → Option DhExps) (s1 : DhIdealExpsState SID) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom cont s1) s0)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom cont s1) s0)).map Prod.fst := by
  induction cont using OracleComp.induction generalizing s0 s1 with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d false)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s1
    · rw [runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d false)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 s1
        | key => exact eval_runFrom_dhMultiIdeal_empty_step2_key F κ d i sid k s0 s1 ih
      · exact ih (.inl none) s0 s1
      · exact ih (.inr (.inl (some d))) s0 s1
      · by_cases hreq :
            ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req0 ||
              ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req1
        · uc_norm [dhMultiIdealExpsOracle, StateT.run, hreq, ↓reduceIte]
          exact Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ih _ y.2 _
        · uc_norm [dhMultiIdealExpsOracle, StateT.run, hreq, Bool.false_eq_true, ↓reduceIte]
          exact ih _ s0 _

private structure IdealSessSpec (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (eOpt : Option DhExps) (pOpt : Option (DhExps × List Bool))
    (sim : DhSimState) (ke : KeState) (fl : DhFlags) : Prop where
  ext : ke.external = false
  sec : ke.secParam = κ
  st0 : fl.started0 = ke.req0
  st1 : fl.started1 = ke.req1
  rel0 : fl.released0 = sim.auth.slot0.released
  rel1 : fl.released1 = sim.auth.slot1.released
  out0 : ke.out0 = sim.auth.slot1.released
  out1 : ke.out1 = sim.auth.slot0.released
  idle : (!ke.req0 && !ke.req1) = true →
    ke.key = none ∧ eOpt = none ∧ pOpt = none ∧ sim.exps = none ∧
    sim.auth.slot0 = {} ∧ sim.auth.slot1 = {}
  active : (ke.req0 || ke.req1) = true →
    ∃ e k, eOpt = some e ∧ ke.key = some k ∧ pOpt = some (e, k) ∧
      e.exp0 < F.order d ∧ e.exp1 < F.order d ∧ (sim.exps = none ∨ sim.exps = some e)
  noneAuth : sim.exps = none → sim.auth.slot0 = {} ∧ sim.auth.slot1 = {}
  relImp : ∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true
  msgImp : ∀ i : Fin 2, (sim.auth.get i).msg.isSome = true →
    keReq ke i = true ∧ ∀ e, sim.exps = some e →
      (sim.auth.get i).msg = some (shareWord F d (e.get i))

private structure IdealLazyInv3 (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags)) : Prop where
  sessSpec : ∀ sid,
    IdealSessSpec F κ d (s0E sid) (s0P sid)
      ((assocGet s1.1 sid).getD { auth := { secParam := κ } })
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none })
      ((assocGet flMap sid).getD {})

private theorem idealLazyInv3_key_first_step (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : (!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    {e : DhExps} (he : e ∈ (dhResolveExps F κ d none).eval.support) (k : List Bool) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let ke2 := (KeState.input i { ke0 with key := some k }).2
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    IdealLazyInv3 F κ d (Function.update s0E sid (some e)) (s1.1, assocSet s1.2 sid ke2)
      (Function.update s0P sid (some (e, k))) (assocSet flMap sid fl₁) := by
  have ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
  refine ⟨fun x => ?_⟩
  by_cases hx : x = sid
  · subst hx; have hs := hinv.sessSpec x
    obtain ⟨hkn, hsEn, hsPn, he0, ha0, ha1⟩ := hs.idle hnot
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnot
    simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun h => by fin_cases i <;> simp [KeState.input, KeState.setReq] at h,
      fun _ => ⟨e, k, rfl, by fin_cases i <;> simp [KeState.input, KeState.setReq],
        rfl, hl0, hl1, .inl he0⟩,
      fun _ => ⟨ha0, ha1⟩,
      fun j h => by fin_cases j <;> simp [ha0, ha1] at h,
      fun j h => by fin_cases j <;> simp [ha0, ha1] at h⟩
    all_goals fin_cases i <;>
      simp [KeState.input, KeState.setReq, KeState.out, hs.ext, hs.sec,
        hs.st0, hs.st1, hnot.1, hnot.2, hs.out0, hs.out1, hs.rel0, hs.rel1]
  · simpa only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx] using hinv.sessSpec x

private theorem idealLazyInv3_key_later_step (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let ke2 := (KeState.input i ke0).2
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    IdealLazyInv3 F κ d s0E (s1.1, assocSet s1.2 sid ke2) s0P (assocSet flMap sid fl₁) := by
  refine ⟨fun x => ?_⟩
  by_cases hx : x = sid
  · subst hx; have hs := hinv.sessSpec x
    obtain ⟨e, k, hsE, hke, hsP, hl0, hl1, hex⟩ := hs.active hreq
    simp only [assocGet_assocSet_self, Option.getD_some]
    refine ⟨by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.ext],
      by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.sec],
      by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.st0],
      by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.st1],
      by fin_cases i <;> simp [hs.rel0],
      by fin_cases i <;> simp [hs.rel1],
      by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.out0],
      by fin_cases i <;> simp [KeState.input, KeState.setReq, hs.out1],
      fun h => by fin_cases i <;> simp [KeState.input, KeState.setReq] at h,
      fun _ => ⟨e, k, hsE, by fin_cases i <;> simp [KeState.input, KeState.setReq, hke],
        hsP, hl0, hl1, hex⟩,
      hs.noneAuth, hs.relImp, fun j hm => ?_⟩
    obtain ⟨hrj, hval⟩ := hs.msgImp j hm
    refine ⟨?_, hval⟩
    fin_cases i <;> fin_cases j <;>
      simp only [keReq, KeState.input, KeState.setReq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte, one_ne_zero] at hrj ⊢ <;>
      exact hrj
  · simp only [assocGet_assocSet_ne _ hx]; exact hinv.sessSpec x

private theorem idealLazyInv3_syncSlot {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} {sid : SID}
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) (j : Fin 2) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    (dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e
      { sim0.auth with secParam := κ }).get j =
      { msg := if keReq ke0 j then some (shareWord F d (e.get j)) else none
        released := (sim0.auth.get j).released } := by
  have hs := hinv.sessSpec sid
  obtain ⟨e', k, hsE', -, -, -, -, hex⟩ := hs.active hreq
  rw [hsE'] at hsE; obtain rfl := Option.some.inj hsE
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  dsimp only
  rw [dhSyncAuth_get]
  have hget : ({ sim0.auth with secParam := κ } : DuplexState).get j = sim0.auth.get j := by
    fin_cases j <;> rfl
  have hreqE : ({ desc := d, req0 := ke0.req0, req1 := ke0.req1 } : KeGroupStatus F).req j =
      keReq ke0 j := by fin_cases j <;> rfl
  dsimp only [sim0, ke0] at hget hreqE ⊢
  rw [hget, hreqE]
  by_cases hkj :
      keReq ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }) j
  · simp only [Finset.notMem_empty, not_false_eq_true, true_and, hkj, ↓reduceIte]
    rcases hsi : ((assocGet s1.1 sid).getD { auth := { secParam := κ } }).auth.get j with ⟨m, r⟩
    cases m with
    | none => simp [AuthSlot.submit]
    | some w =>
      have hmsg : (sim0.auth.get j).msg.isSome = true := by dsimp only [sim0]; rw [hsi]; rfl
      obtain ⟨_, hval⟩ := hs.msgImp j hmsg
      rcases hex with hexn | hexs
      · obtain ⟨ha0, ha1⟩ := hs.noneAuth hexn
        exfalso; fin_cases j <;> simp_all
      · have hw : w = shareWord F d (e'.get j) := by simpa [hsi] using hval e' hexs
        subst hw; simp [AuthSlot.submit]
  · simp only [Finset.notMem_empty, not_false_eq_true, true_and, hkj, Bool.false_eq_true,
      ↓reduceIte]
    rcases hsi : ((assocGet s1.1 sid).getD { auth := { secParam := κ } }).auth.get j with ⟨m, r⟩
    cases m with
    | none => simp
    | some w =>
      exfalso
      have hmsg : (sim0.auth.get j).msg.isSome = true := by dsimp only [sim0]; rw [hsi]; rfl
      exact hkj (hs.msgImp j hmsg).1

private theorem idealLazyInv3_duplex_preserves_rel {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e
      { sim0.auth with secParam := κ }
    let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    fl'.released0 = auth₂.slot0.released ∧ fl'.released1 = auth₂.slot1.released := by
  have hs := hinv.sessSpec sid
  have hs0 := idealLazyInv3_syncSlot hinv hreq e hsE 0
  have hs1 := idealLazyInv3_syncSlot hinv hreq e hsE 1
  dsimp only at hs0 hs1 ⊢
  let ke₀ := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let a₁ := dhSyncAuth F ∅ { desc := d, req0 := ke₀.req0, req1 := ke₀.req1 } e
    { ((assocGet s1.1 sid).getD { auth := { secParam := κ } }).auth with secParam := κ }
  have hno : ∀ auth, auth = a₁ →
      ((assocGet flMap sid).getD {}).released0 = auth.slot0.released ∧
        ((assocGet flMap sid).getD {}).released1 = auth.slot1.released := by
    rintro auth rfl
    exact ⟨hs.rel0.trans (by simpa using congrArg AuthSlot.released hs0.symm),
      hs.rel1.trans (by simpa using congrArg AuthSlot.released hs1.symm)⟩
  rcases a with ⟨i, y⟩ | ⟨i | i⟩
  · exact hno _ (by
      change (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, y)) a₁).2 = a₁
      simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty])
  · exact hno _ rfl
  · have ha : ∀ auth₁, (DuplexState.routed (fun _ _ => true) ∅ (.inr (.release i)) auth₁).2 =
        auth₁.set i (auth₁.get i).release := fun _ => rfl
    have hst0 := hs.st0
    have hst1 := hs.st1
    have hr0 := hs.rel0
    have hr1 := hs.rel1
    fin_cases i
    · by_cases hst : ((assocGet flMap sid).getD {}).started 0 <;>
        simp_all [keReq, AuthSlot.release, a₁, ke₀]
    · by_cases hst : ((assocGet flMap sid).getD {}).started 1 <;>
        simp_all [keReq, AuthSlot.release, a₁, ke₀]

private theorem idealLazyInv3_duplex_preserves_self_flSt {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap) :
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    fl'.started0 = ke0.req0 ∧ fl'.started1 = ke0.req1 := by
  have hs := hinv.sessSpec sid
  rcases a with ⟨i, y⟩ | ⟨i | i⟩
  · exact ⟨hs.st0, hs.st1⟩
  · exact ⟨hs.st0, hs.st1⟩
  · dsimp only
    fin_cases i <;> (dsimp only; split_ifs <;> simp [hs.st0, hs.st1])

private theorem idealLazyInv3_duplex_sync_relImp {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    {e' : DhExps} (hsE' : s0E sid = some e') :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e'
      { sim0.auth with secParam := κ }
    ∀ j : Fin 2, (auth₁.get j).released = true → (auth₁.get j).msg.isSome = true := by
  intro sim0 ke0 auth₁ j hr
  have hs := hinv.sessSpec sid
  rw [idealLazyInv3_syncSlot hinv hreq e' hsE' j] at hr ⊢
  simp [(hs.msgImp j (hs.relImp j hr)).1]

private theorem idealLazyInv3_duplex_preserves_self_msg {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e' : DhExps) (hsE' : s0E sid = some e') :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e' sim0 d ke0
    ∀ i : Fin 2, (step.2.1.auth.get i).msg.isSome = true →
      keReq step.2.2 i = true ∧ ∀ e'', step.2.1.exps = some e'' →
        (step.2.1.auth.get i).msg = some (shareWord F d (e''.get i)) := by
  obtain ⟨e0, k0, hsE0, hke, -, -, -, -⟩ := (hinv.sessSpec sid).active hreq
  obtain rfl := Option.some.inj (hsE0.symm.trans hsE')
  let sim0 : DhSimState := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 : KeState := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e0
    { sim0.auth with secParam := κ }
  let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
  obtain ⟨-, hmsg2, -, -, -⟩ :=
    duplexRouted_props ∅ a auth₁ (idealLazyInv3_duplex_sync_relImp sid hinv hreq hsE0)
  obtain ⟨-, -, -, hr0, hr1, -, -⟩ := dhFlushBackdoor_empty_props (F := F) (d := d) (e := e0)
    (ke := ke0) (auth₂ := auth₂) (by dsimp only [ke0]; rw [hke]; rfl)
  intro sim0' ke0' step j hm
  dsimp only [sim0', ke0', step, dhMultiIdealDuplexStep] at hm ⊢
  dsimp only [ke0, sim0, auth₁, auth₂] at hr0 hr1 hmsg2
  have hmi : (auth₂.get j).msg = if keReq ke0 j then some (shareWord F d (e0.get j)) else none := by
    simpa [auth₁, ke0, sim0, idealLazyInv3_syncSlot hinv hreq e0 hsE0 j] using
      hmsg2 j (Finset.notMem_empty j)
  change (auth₂.get j).msg.isSome = true at hm
  rw [hmi] at hm
  have hreqj : keReq ke0 j = true := by
    by_cases hkj : keReq ke0 j
    · exact hkj
    · simp [hkj] at hm
  refine ⟨by fin_cases j <;> simpa [keReq, hr0, hr1] using hreqj, fun e1 he1 => ?_⟩
  obtain rfl := Option.some.inj he1
  change (auth₂.get j).msg = _
  simp only [hmi, hreqj, ↓reduceIte]

private theorem idealLazyInv3_duplex_preserves_self {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e sim0 d ke0
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    IdealSessSpec F κ d (s0E sid) (s0P sid) step.2.1 step.2.2 fl' := by
  have hs := hinv.sessSpec sid
  obtain ⟨e', k, hsE', hke, hsP, hl0, hl1, -⟩ := hs.active hreq
  rw [hsE'] at hsE
  obtain rfl := Option.some.inj hsE
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e'
    { sim0.auth with secParam := κ }
  let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
  obtain ⟨hrel2, -, -, hmonoR, -⟩ :=
    duplexRouted_props ∅ a auth₁ (idealLazyInv3_duplex_sync_relImp sid hinv hreq hsE')
  obtain ⟨hextF, hsecF, hkF, hr0, hr1, ho0, ho1⟩ :=
    dhFlushBackdoor_empty_props (F := F) (d := d) (e := e') (ke := ke0) (auth₂ := auth₂)
      (by dsimp only [ke0]; rw [hke]; rfl)
  have hflRel := idealLazyInv3_duplex_preserves_rel sid a hinv hreq e' hsE'
  have hflSt := idealLazyInv3_duplex_preserves_self_flSt sid a hinv
  dsimp only [ke0, sim0, auth₁, auth₂] at hextF hsecF hkF hr0 hr1 ho0 ho1 hflSt hflRel
  refine ⟨hextF.trans hs.ext, hsecF.trans hs.sec,
    by simpa [dhMultiIdealDuplexStep, hr0] using hflSt.1,
    by simpa [dhMultiIdealDuplexStep, hr1] using hflSt.2, hflRel.1, hflRel.2, ?_, ?_, ?_,
    fun _ => ⟨e', k, hsE', by simpa [dhMultiIdealDuplexStep, hkF] using hke, hsP, hl0, hl1,
      .inr rfl⟩,
    fun h => by simp [dhMultiIdealDuplexStep] at h, hrel2,
    idealLazyInv3_duplex_preserves_self_msg sid a hinv hreq e' hsE'⟩
  · dsimp only [dhMultiIdealDuplexStep]; rw [ho0, hs.out0]
    cases h : sim0.auth.slot1.released
    · simp only [Bool.false_or]
    · have h1 := hmonoR 1 (by rw [idealLazyInv3_syncSlot hinv hreq e' hsE' 1]; exact h)
      simpa [auth₂, auth₁, sim0, ke0] using h1
  · dsimp only [dhMultiIdealDuplexStep]; rw [ho1, hs.out1]
    cases h : sim0.auth.slot0.released
    · simp only [Bool.false_or]
    · have h0 := hmonoR 0 (by rw [idealLazyInv3_syncSlot hinv hreq e' hsE' 0]; exact h)
      simpa [auth₂, auth₁, sim0, ke0] using h0
  · intro hneg
    simp only [Bool.and_eq_true, Bool.not_eq_true', dhMultiIdealDuplexStep] at hneg
    rw [hr0, hr1] at hneg
    simp_all

private theorem idealLazyInv3_duplex_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e sim0 d ke0
    let fl := (assocGet flMap sid).getD {}
    let flMap' := match a with
      | .inr (.release i) => if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
      | _ => flMap
    IdealLazyInv3 F κ d s0E (assocSet s1.1 sid step.2.1, assocSet s1.2 sid step.2.2) s0P flMap' :=
  ⟨fun x => by
    by_cases hx : x = sid
    · subst hx
      have hself := idealLazyInv3_duplex_preserves_self x a hinv hreq e hsE
      rcases a with ⟨i, y⟩ | ⟨i | i⟩
      · simpa only [assocGet_assocSet_self, Option.getD_some] using hself
      · simpa only [assocGet_assocSet_self, Option.getD_some] using hself
      · by_cases hst : ((assocGet flMap x).getD {}).started i <;>
          simpa only [hst, ↓reduceIte, Bool.false_eq_true, assocGet_assocSet_self,
            Option.getD_some] using hself
    · have hneq : assocGet (match a with
          | .inr (.release i) => if ((assocGet flMap sid).getD {}).started i then
              assocSet flMap sid (((assocGet flMap sid).getD {}).setReleased i) else flMap
          | _ => flMap) x = assocGet flMap x := by
        rcases a with ⟨i, y⟩ | ⟨i | i⟩ <;> try rfl
        dsimp only; split_ifs <;> simp [assocGet_assocSet_ne _ hx]
      simp only [assocGet_assocSet_ne _ hx, hneq]
      exact hinv.sessSpec x⟩

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_later (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (ih : ∀ r (s0E' : SID → Option DhExps) s1' (s0P' : SID → Option (DhExps × List Bool)) flMap',
      IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inl (i, ⟨sid, .key⟩))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inl (i, ⟨sid, .key⟩))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  have hs := hinv.sessSpec sid
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  obtain ⟨e0, k0, hsE0, hke0, hsP0, _, _, _⟩ := hs.active hreq
  dsimp only [dhMultiIdealExpsOracle, dhMultiMappedOracle, StateT.run]
  uc_norm [hke0, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0,
    closeEval_parFinLazy_unitResource_some _ sid s0P (e0, k0) hsP0]
  rw [Function.update_eq_self_iff.mpr hsE0.symm, Function.update_eq_self_iff.mpr hsP0.symm]
  have houtEq : (Sum.inr <$> (KeState.input i ke0).1 : Option (F.Desc ⊕ List Bool)) =
      if (((assocGet flMap sid).getD {}).setStarted i).released (1 - i) then
        some (Sum.inr (dhRandomTripleOfPair F d (e0, k0)).key) else none := by
    dsimp only [ke0, KeState.input, KeState.out]
    fin_cases i <;>
      simp [KeState.setReq, dhRandomTripleOfPair, hke0, hs.rel0, hs.rel1, ← hs.out0, ← hs.out1]
  rw [houtEq]
  exact ih _ _ _ _ _ (idealLazyInv3_key_later_step F i sid hinv hreq)

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_first_out
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}
    (i : Fin 2) (sid : SID)
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1)) = true)
    (eVal : DhExps) (kVal : List Bool) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    (Sum.inr <$> (KeState.input i { ke0 with key := some kVal }).1 : Option (F.Desc ⊕ List Bool)) =
      if (((assocGet flMap sid).getD {}).setStarted i).released (1 - i) then
        some (Sum.inr (dhRandomTripleOfPair F d (eVal, kVal)).key) else none := by
  have hs := hinv.sessSpec sid
  obtain ⟨-, -, -, -, ha0, ha1⟩ := hs.idle hnot
  have h0 := hs.out0; have h1 := hs.out1; have hf0 := hs.rel0; have hf1 := hs.rel1
  fin_cases i <;> simp [KeState.input, KeState.out, KeState.setReq, h0, h1, hf0, hf1, ha0, ha1]

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_first (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1)) = true)
    (ih : ∀ r (s0E' : SID → Option DhExps) s1' (s0P' : SID → Option (DhExps × List Bool)) flMap',
      IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inl (i, ⟨sid, .key⟩))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inl (i, ⟨sid, .key⟩))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  obtain ⟨hkn, hsEn, hsPn, -, -, -⟩ := (hinv.sessSpec sid).idle hnot
  have hid : (dhIdealPairDraw F κ d).eval = (uniformKey F d).eval.bind fun k =>
      (dhResolveExps F κ d none).eval.bind fun e => PMF.pure (e, k) := by
    simp only [dhIdealPairDraw, ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_comm _ _ _
  dsimp only [dhMultiIdealExpsOracle, dhMultiMappedOracle, StateT.run]
  uc_norm [hkn, Option.isNone_none, ↓reduceIte,
    closeEval_parFinLazy_unitResource_none _ sid s0P hsPn, hid]
  peel_binds kVal
  uc_norm [closeEval_parFinLazy_unitResource_none _ sid s0E hsEn]
  peel_binds eVal
  rw [eval_runFrom_dhMultiIdeal_empty_step3_key_first_out i sid hinv hnot eVal kVal]
  exact ih _ _ _ _ _ (idealLazyInv3_key_first_step F i sid hinv hnot eVal_mem kVal)

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_leak
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type} (sid' : SID) (j : Fin 2)
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }).req1) = true)
    (e0 : DhExps) (k0 : List Bool) (hsE0 : s0E sid' = some e0) (hsP0 : s0P sid' = some (e0, k0))
    (ih : ∀ r (s0E' : SID → Option DhExps) s1' (s0P' : SID → Option (DhExps × List Bool)) flMap',
      IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    let sim0 := (assocGet s1.1 sid').getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle (.inr ⟨sid', .leak j⟩))
      e0 sim0 d ke0
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k (.inr (.inr step.1)))
          (assocSet s1.1 sid' step.2.1, assocSet s1.2 sid' step.2.2)) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr (.inr ⟨sid', .leak j⟩))))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  have hs := hinv.sessSpec sid'
  have hnext := idealLazyInv3_duplex_preserves F sid' (routedNetToSingle (.inr ⟨sid', .leak j⟩))
    hinv hreq e0 hsE0
  have hsj := idealLazyInv3_syncSlot hinv hreq e0 hsE0 j
  have hleak_msg : (DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.leak j))
      (dhSyncAuth F ∅
        { desc := d,
          req0 := ((assocGet s1.2 sid').getD
            { secParam := κ, external := false, key := none }).req0,
          req1 := ((assocGet s1.2 sid').getD
            { secParam := κ, external := false, key := none }).req1 }
        e0 { ((assocGet s1.1 sid').getD
          { auth := { secParam := κ } }).auth with secParam := κ })).1 =
      Sum.inr (if keReq ((assocGet s1.2 sid').getD
          { secParam := κ, external := false, key := none })
        j then some (shareWord F d (e0.get j)) else none) :=
    congrArg (Sum.inr ∘ AuthSlot.msg) hsj
  dsimp only [dhMultiMappedOracle, StateT.run, dhMultiIdealDuplexStep, routedNetToSingle] at hnext ⊢
  have hst : ((assocGet flMap sid').getD {}).started j =
      keReq ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }) j := by
    fin_cases j <;> simp [hs.st0, hs.st1]
  rw [hleak_msg]
  by_cases hsi :
      keReq ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }) j
  · have hsfl : ((assocGet flMap sid').getD {}).started j = true := hst.trans hsi
    uc_norm [hsi, hsfl, ↓reduceIte,
      closeEval_parFinLazy_unitResource_some _ sid' s0P (e0, k0) hsP0]
    rw [Function.update_eq_self_iff.mpr hsP0.symm]
    have hsh : (dhRandomTripleOfPair F d (e0, k0)).share j = shareWord F d (e0.get j) := by
      fin_cases j <;> rfl
    rw [hsh]
    exact ih _ _ _ _ _ hnext
  · have hsfl : ((assocGet flMap sid').getD {}).started j = false := by
      rw [hst]
      exact Bool.eq_false_iff.mpr hsi
    simp only [hsi, hsfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ih _ _ _ _ _ hnext

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_ready
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) = true)
    (ih : ∀ r (s0E' : SID → Option DhExps) s1' (s0P' : SID → Option (DhExps × List Bool)) flMap',
      IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr a)))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  let sid := routedNetSID a
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  obtain ⟨e0, k0, hsE0, _, hsP0, _, _, _⟩ := (hinv.sessSpec sid).active hreq
  let step := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e0 sim0 d ke0
  have hhand : ((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 =
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
        fun e =>
          let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
          pure (.inr (.inr r), (assocSet s1.1 sid sim1, assocSet s1.2 sid ke1))) := by
    dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hreq, ↓reduceIte]
    rfl
  trans (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k (.inr (.inr step.1)))
          (assocSet s1.1 sid step.2.1, assocSet s1.2 sid step.2.2)) s0E)).map (fun x => x.1.1)
  · rw [hhand]
    have hupd : Function.update (s0E : SID → Option DhExps) sid (some e0) = s0E :=
      Function.update_eq_self_iff.mpr hsE0.symm
    uc_norm [closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0, hupd]
  dsimp only [step, sim0, ke0, sid] at hsE0 hsP0 ⊢
  have hnext := idealLazyInv3_duplex_preserves F sid (routedNetToSingle a) hinv hreq e0 hsE0
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · have hr : (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, x.input))
        (dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e0
          { sim0.auth with secParam := κ })).1 = .inl none := by
      simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
    simp only [routedNetSID, sim0, ke0, sid] at hr hnext ⊢
    dsimp only [dhMultiIdealDuplexStep, routedNetToSingle] at hr hnext ⊢
    rw [hr]
    uc_norm [dhMultiMappedOracle, StateT.run]
    exact ih _ _ _ _ _ hnext
  · simp only [routedNetSID] at hreq hsE0 hsP0 hnext ⊢
    cases b with
    | leak j =>
      exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_leak F κ d sid' j k s0E s1 s0P flMap hinv
        hreq e0 k0 hsE0 hsP0 ih
    | release j =>
      dsimp only [dhMultiIdealDuplexStep, routedNetToSingle, DuplexState.routed] at hnext ⊢
      uc_norm [dhMultiMappedOracle, StateT.run]
      exact ih _ _ _ _ _ hnext

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_noop
    {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    {s0E : SID → Option DhExps} {s1 : DhIdealExpsState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1)) = true) :
    let sid := routedNetSID a
    DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
      { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with secParam := κ } =
      (match a with
        | .inl _ => .inl none
        | .inr ⟨_, .leak _⟩ => .inr none
        | .inr ⟨_, .release _⟩ => .inr none,
      { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with secParam := κ }) := by
  let sid := routedNetSID a
  obtain ⟨-, -, -, -, ha0, ha1⟩ := (hinv.sessSpec sid).idle hnot
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
  · dsimp only [sid, routedNetSID] at ha0 ha1 ⊢
    cases b with
    | leak i =>
      fin_cases i <;>
        simp [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, ha0, ha1]
    | release i =>
      fin_cases i <;>
        simp [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
          AuthSlot.release, ha0, ha1]

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_idle
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) ≠ true)
    (ih : ∀ r (s0E' : SID → Option DhExps) s1' (s0P' : SID → Option (DhExps × List Bool)) flMap',
      IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr a)))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  let sid := routedNetSID a
  have hs := hinv.sessSpec sid
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have hnot : (!ke0.req0 && !ke0.req1) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hreq)
  obtain ⟨-, -, -, -, ha0, ha1⟩ := hs.idle hnot
  dsimp only [dhMultiIdealExpsOracle, StateT.run]
  simp only [hreq, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hsamp_noop := eval_runFrom_dhMultiIdeal_empty_step3_duplex_noop a hinv hnot
  have hflf : ∀ i : Fin 2, ((assocGet flMap sid).getD {}).started i = false := fun i => by
    have hnot' : ke0.req0 = false ∧ ke0.req1 = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hnot
    dsimp only [ke0] at hnot'
    fin_cases i <;> simp [hs.st0, hs.st1, hnot'.1, hnot'.2]
  have hinv' : IdealLazyInv3 F κ d s0E
      (assocSet s1.1 sid { (assocGet s1.1 sid).getD { auth := { secParam := κ } } with
        auth := { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with
          secParam := κ } }, s1.2) s0P flMap := ⟨fun x => by
    by_cases hx : x = sid
    · subst hx
      simp only [assocGet_assocSet_self, Option.getD_some]
      exact ⟨hs.ext, hs.sec, hs.st0, hs.st1, hs.rel0, hs.rel1, hs.out0, hs.out1,
        hs.idle, hs.active, hs.noneAuth,
        fun j hr => hs.relImp j (by fin_cases j <;> exact hr),
        fun j hm => hs.msgImp j (by fin_cases j <;> exact hm)⟩
    · simp only [assocGet_assocSet_ne _ hx]
      exact hinv.sessSpec x⟩
  dsimp only [sid] at hsamp_noop hinv'
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · rw [hsamp_noop]
    exact ih _ _ _ _ _ hinv'
  · rcases b with i | i <;>
    · have hsfl := hflf i
      rw [hsamp_noop]
      dsimp only [dhMultiMappedOracle, StateT.run, sid, routedNetSID] at hsfl hinv' ⊢
      simp only [hsfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ih _ _ _ _ _ hinv'

private theorem eval_runFrom_dhMultiIdeal_empty_step3 (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : SID → Option DhExps) (s1 : DhIdealExpsState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom cont s1) s0E)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom cont flMap) s0P)).map
        (fun x => x.1.1) := by
  induction cont using OracleComp.induction generalizing s0E s1 s0P flMap with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_coin_eq (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0E s1 s0P flMap hinv
    · rw [runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_query_bind (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0E s1 s0P flMap hinv
        | key =>
          let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
          by_cases hreq : ke0.req0 || ke0.req1
          · exact eval_runFrom_dhMultiIdeal_empty_step3_key_later F κ d i sid k s0E s1 s0P flMap
              hinv hreq ih
          · have hnot : (!ke0.req0 && !ke0.req1) = true := by
              cases h0 : ke0.req0 <;> cases h1 : ke0.req1 <;> simp_all
            exact eval_runFrom_dhMultiIdeal_empty_step3_key_first F κ d i sid k s0E s1 s0P flMap
              hinv hnot ih
      · exact ih (.inl none) s0E s1 s0P flMap hinv
      · exact ih (.inr (.inl (some d))) s0E s1 s0P flMap hinv
      · by_cases hreq :
            ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req0 ||
              ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req1
        · exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_ready F κ d a k s0E s1 s0P flMap hinv
            hreq ih
        · exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_idle F κ d a k s0E s1 s0P flMap hinv
            hreq ih

private theorem eval_runFrom_dhMultiIdealMachine_eq_step1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    {β : Type}
    (prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β) :
    (Machine.closeEval ((dhMultiIdealMachine F gen SID κ ∅).runFrom prog
      ([], { secParam := κ, external := false, desc := d, sessions := [] }))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom prog ([], []))
        (fun _ => none))).map (fun x => x.1.1) := by
  symm
  refine eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none)) (dhMultiIdealExpsOracle F SID κ d false)
    (dhMultiIdealMachine F gen SID κ ∅) (IdealLazyInv1 F κ d)
    (fun s0 s1 s2 hinv q => Or.inr ?_) prog (fun _ => none) ([], [])
    ([], { secParam := κ, external := false, desc := d, sessions := [] })
    { simEq := rfl, secEq := rfl, extFalse := rfl, descEq := rfl,
      keEq := fun _ => rfl, expsMatch := fun _ => ⟨rfl, fun _ h => by simp at h⟩ }
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
  · cases inp with
    | params =>
      refine .inl ⟨pure (some (.inl d), s1), fun _ => s2, rfl, ?_, fun y hy => by
        supp_cases hy
        exact hinv⟩
      refine (dhMultiIdealMachine_handle_inl_params F gen κ ∅ (Finset.notMem_empty i)
        sid s2.1 s2.2).trans ?_
      rw [ProbComp.eval_pure, PMF.pure_map]
      exact congrArg (fun d' => PMF.pure (some (Sum.inl d'), s2)) hinv.descEq
    | key =>
      obtain ⟨p, g, h1k, h2k, h3k⟩ := idealLazyInv1_key_step F gen κ d i sid s0 s1 s2 hinv
      exact .inl ⟨p, g, h1k, h2k, h3k⟩
  · refine .inl ⟨pure (.inl none, s1), fun _ => s2, rfl, ?_, fun y hy => by
      supp_cases hy
      exact hinv⟩
    refine (congrArg Machine.closeEval
      (dhMultiIdealMachine_handle_inr_inl F gen κ ∅ i req s2)).trans ?_
    rw [Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
  · refine .inl ⟨pure (.inr (.inl (some d)), s1), fun _ => s2, rfl, ?_, fun y hy => by
      supp_cases hy
      exact hinv⟩
    refine (dhMultiIdealMachine_handle_inr_inr_inl F gen κ ∅ s2.1 s2.2).trans ?_
    rw [ProbComp.eval_pure, PMF.pure_map]
    exact congrArg (fun d' => PMF.pure (Sum.inr (Sum.inl (some d')), s2)) hinv.descEq
  · by_cases hreq :
        ((assocGet s1.2 (routedNetSID a)).getD
            { secParam := κ, external := false, key := none }).req0 ||
          ((assocGet s1.2 (routedNetSID a)).getD
            { secParam := κ, external := false, key := none }).req1
    · exact .inr (idealLazyInv1_duplex_step_ready F gen κ d a s0 s1 s2 hinv hreq)
    · exact .inl (idealLazyInv1_duplex_step_idle F gen κ d a s0 s1 s2 hinv hreq)

private theorem idealLazyInv3_init (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (d : F.Desc) :
    IdealLazyInv3 F κ d (SID := SID) (fun _ => none) ([], []) (fun _ => none) [] :=
  ⟨fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => by simp at h, fun _ => ⟨rfl, rfl⟩,
      fun j h => by fin_cases j <;> simp at h,
      fun j h => by fin_cases j <;> simp at h⟩⟩

/-- Exact all-honest (`C = ∅`) ideal-world execution equals the `parFinLazy` `dhRandomTriple` tuple
world. -/
theorem eval_exec_dhMultiIdeal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRandomTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_compSim (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) A ∅ Z κ aux]
  set Z' := absorbAdversary ∅ A Z κ aux
  have hinitI : (dhMultiIdealMachine F gen SID κ ∅).init =
      (fun d => (([] : List (SID × DhSimState)),
        ({ secParam := κ, external := false, desc := d,
           sessions := [] } : KeGroupMultiState F SID))) <$>
        gen κ := by
    uc_norm [dhMultiIdealMachine, execMachine, dhMultiSim, liftAdversary, Machine.liftRight,
      Machine.comp, corruptRouter, fkeGroupMulti, IdealFunctionality.toProtocol, bind_pure_comp,
      ne_eq, not_true_eq_false, decide_false]
  rw [exec, Machine.eval_run_eq_bind_closeEval, hinitI]
  uc_norm
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have h1 := eval_runFrom_dhMultiIdealMachine_eq_step1 F gen κ d Z'
  have h2 := eval_runFrom_dhMultiIdeal_empty_step2 F κ d Z' (fun _ => none) ([], [])
  have h3 := eval_runFrom_dhMultiIdeal_empty_step3 F κ d Z' (fun _ => none) ([], [])
    (fun _ => none) [] (idealLazyInv3_init F κ d)
  have h4 := eval_runFrom_parFinLazy_map_unitResource F d (dhIdealPairDraw F κ d)
    (dhRandomTriple F κ d) (dhRandomTripleOfPair F d) (eval_dhRandomTriple_eq_pair F κ d) Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  rw [eval_parFinLazy_comp_eq_run (dhRandomTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  have h2' : (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom Z' ([], [])) (fun _ => none))).map
          (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom Z' ([], [])) (fun _ => none))).map
          (fun x => x.1.1) := by
    rw [show (fun x : (Bool × DhIdealExpsState SID) ×
          (SSP.parFinLazy fun _ : SID =>
            dhUnitResource (dhResolveExps F κ d none)).State => x.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← PMF.map_comp, ← PMF.map_comp, h2]
  exact h1.trans (h2'.trans (h3.trans h4))

/-! ### Query-bounded reduction to `MultiDDH` and tight single-`DDH` advantage bound -/

private theorem isQueryBounded_link_dhMultiMappedOracle
    (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] {α γ : Type} (proj : α → DhTriple) (d : F.Desc)
    {prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) γ}
    {b : ℕ} (h : ProbOracleComp.IsQueryBounded prog b) :
    ProbOracleComp.IsQueryBounded ((dhMultiMappedOracle F SID proj d).link prog) b := by
  have hrun : ∀ (st : List (SID × DhFlags)) {δ : Type}
      (p : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) δ)
      {k : ℕ} (hp : ProbOracleComp.IsQueryBounded p k),
      ProbOracleComp.IsQueryBounded
        (Prod.fst <$> (dhMultiMappedOracle F SID proj d).runFrom p st) k := by
    intro st δ p k hp
    induction hp generalizing st with
    | pure a n => exact OracleComp.IsCostBounded.pure _ _
    | liftBind q cont n hcont ih =>
      rcases q with r | q
      · rw [show (dhMultiMappedOracle F SID proj d).runFrom
            (OracleComp.query (Sum.inl r) >>= cont) st =
            ProbOracleComp.sample (ProbComp.unifFin r) >>= fun a =>
              (dhMultiMappedOracle F SID proj d).runFrom (cont a) st from
          runFrom_coin_eq (dhMultiMappedOracle F SID proj d) r cont st]
        rw [map_bind, ProbOracleComp.sample_unifFin]
        exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inl r)).bind fun a => by simpa only [ProbComp.unifFin] using ih a st).mono
          (by simp)
      · rw [show (dhMultiMappedOracle F SID proj d).runFrom
            (OracleComp.query (Sum.inr q) >>= cont) st =
            ((dhMultiMappedOracle F SID proj d).handle q).run st >>= fun p =>
              (dhMultiMappedOracle F SID proj d).runFrom (cont p.1) p.2 from
          runFrom_query_bind (dhMultiMappedOracle F SID proj d) cont st]
        rw [map_bind]
        rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
        · cases inp with
          | params => exact (ih _ st).mono (by simp only [Sum.elim]; omega)
          | key =>
            dsimp only [dhMultiMappedOracle, StateT.run]
            simp only [bind_assoc, pure_bind]
            exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
              (Sum.inr (sid, ()))).bind fun t => ih _ _).mono (by simp only [Sum.elim]; omega)
        · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
        · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
        · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
          · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
          · cases bk with
            | leak i =>
              dsimp only [dhMultiMappedOracle, StateT.run]; split_ifs
              · simp only [bind_assoc, pure_bind]
                exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
                  (Sum.inr (sid, ()))).bind fun t => ih _ _).mono
                  (by simp only [Sum.elim]; omega)
              · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
            | release i => exact (ih _ _).mono (by simp only [Sum.elim]; omega)
  dsimp only [Machine.link]
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact hrun [] prog (k := b) h

private theorem parFin_unitResource_runFrom
    {draw : ProbComp DhTriple} {m : ℕ} {γ : Type}
    (prog : ProbOracleComp (SSP.sessionSpec m (fun _ : Unit => DhTriple)) γ)
    (f : (SSP.parFin fun _ : Fin m => dhUnitResource draw).State) :
    (SSP.parFin fun _ : Fin m => dhUnitResource draw).runFrom prog f =
      (fun a => (a, f)) <$> ProbOracleComp.sample
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          prog) := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_call]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.sample_bind, map_bind]
    cases q with
    | inl k =>
      simp only [Machine.handler, OracleComp.sumHandler]
      exact congrArg (fun g => ProbOracleComp.sample (ProbComp.unifFin k) >>= g) (funext ih)
    | inr q =>
      rcases q with ⟨j, u⟩
      have hupd : Function.update f j (f j) = f := Function.update_eq_self j f
      simp only [Machine.handler, OracleComp.sumHandler]
      rw [show (((SSP.parFin fun _ : Fin m => dhUnitResource draw).handle (j, u)).run f) =
          pure (f j, Function.update f j (f j)) by
        rw [SSP.parFin_handle]; rfl]
      simp only [ProbOracleComp.sample_pure, pure_bind, hupd]
      exact ih (f j)

private theorem eval_run_parFin_unitResource
    {draw : ProbComp DhTriple} {m : ℕ} {γ : Type}
    (prog : ProbOracleComp (SSP.sessionSpec m (fun _ : Unit => DhTriple)) γ) :
    ((SSP.parFin fun _ : Fin m => dhUnitResource draw).run prog).eval =
      (Probability.PMF.iid draw.eval m).bind fun f =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          prog).eval := by
  have hinit : ProbComp.eval ((SSP.parFin fun _ : Fin m => dhUnitResource draw).init) =
      Probability.PMF.iid draw.eval m := by
    change ProbComp.eval (OracleComp.pi fun _ : Fin m => draw) = _
    rw [ProbComp.eval_pi_eq_piFin, Probability.PMF.piFin_const]
  rw [Machine.eval_run_eq_bind_closeEval, hinit]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun f _ => ?_
  uc_norm [parFin_unitResource_runFrom (draw := draw) prog f]
  exact PMF.map_id _

private theorem answerMultiTriples_allocStep (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (f : Fin (Q κ + 1) → DhTriple) {β : Type}
    (seen : (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).State) (sid : SID)
    (lhs : DhTriple → ProbOracleComp (netSpec Unit (DhMultiTriples F)) β)
    (rhs : DhTriple → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple)) β)
    (ih : ∀ t,
      answerMultiTriples (lhs t) { desc := d, triples := List.ofFn f } =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).runFrom
            (rhs t) (SSP.allocSlot (Q κ) seen sid).2)) :
    answerMultiTriples (queryNet (NetR := DhMultiTriples F) () >>= fun tr =>
        lhs (tr.triples.getD (SSP.allocSlot (Q κ) seen sid).1.val (dhDefaultTriple F tr.desc)))
        { desc := d, triples := List.ofFn f } =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
        (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).runFrom
          (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
            (sid, ()) >>= rhs) seen) := by
  have getD_ofFn (j : Fin (Q κ + 1)) :
      (List.ofFn f).getD j.val (dhDefaultTriple F d) = f j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [j.isLt, ↓reduceDIte, Option.getD_some]
  conv_lhs => dsimp only [answerMultiTriples, queryNet, ProbOracleComp.query]
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, pure_bind, getD_ofFn]
  rw [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  dsimp only [SSP.allocMachine, StateT.run, ProbOracleComp.query]
  rw [bind_assoc]
  simp only [pure_bind]
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, pure_bind]
  exact ih _

private theorem answerMultiTriples_dhMultiChallenge_eq (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (f : Fin (Q κ + 1) → DhTriple) {β : Type}
    (prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (seen : (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).State)
    (flMap : List (SID × DhFlags)) :
    answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom prog (seen, flMap))
        { desc := d, triples := List.ofFn f } =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
        (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).runFrom
          (Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom prog flMap) seen) := by
  induction prog using OracleComp.induction generalizing seen flMap with
  | pure b => uc_norm [answerMultiTriples]
  | query_bind q k ih =>
    rcases q with m | q
    · simp only [answerMultiTriples]
      rw [runFrom_coin_eq (dhMultiChallenge F SID Q κ ∅),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      simp only [map_bind]
      rw [Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [bind_map_left, map_bind, OracleComp.interpret_bind, ProbOracleComp.sample,
        ProbComp.unifFin]
      exact congrArg _ (funext fun c => ih c seen flMap)
    · rw [runFrom_query_bind (dhMultiChallenge F SID Q κ ∅),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params =>
          dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            queryNet, ProbOracleComp.query, answerMultiTriples]
          simp only [map_bind, bind_assoc, pure_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler]
          exact ih (some (.inl d)) seen flMap
        | key =>
          let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
          dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [map_bind, bind_assoc, pure_bind]
          exact answerMultiTriples_allocStep F Q κ d f seen sid
            (fun t => Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom
              (k (if fl₁.released (1 - i) then some (.inr t.key) else none))
              ((SSP.allocSlot (Q κ) seen sid).2, assocSet flMap sid fl₁))
            (fun t => Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom
              (k (if fl₁.released (1 - i) then some (.inr t.key) else none))
              (assocSet flMap sid fl₁))
            fun t => ih _ _ _
      · simp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          answerMultiTriples, pure_bind]
        exact ih _ seen flMap
      · dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          queryNet, ProbOracleComp.query, answerMultiTriples]
        simp only [map_bind, bind_assoc, pure_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler]
        exact ih _ seen flMap
      · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
        · simp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            answerMultiTriples, pure_bind]
          exact ih _ seen flMap
        · cases bk with
          | leak i =>
            dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
            split_ifs with hs
            · simp only [map_bind, bind_assoc, pure_bind]
              exact answerMultiTriples_allocStep F Q κ d f seen sid
                (fun t => Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom
                  (k (.inr (.inr (.inr (some (t.share i))))))
                  ((SSP.allocSlot (Q κ) seen sid).2, flMap))
                (fun t => Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom
                  (k (.inr (.inr (.inr (some (t.share i)))))) flMap)
                fun t => ih _ _ _
            · simp only [answerMultiTriples, pure_bind]
              exact ih _ seen flMap
          | release i =>
            simp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
              answerMultiTriples, pure_bind]
            exact ih _ seen _

/-- `MultiDDHDistinguisher` built from any program `prog : ℕ → ProbOracleComp ... Bool` and
query-bound schedule `Q`. -/
@[expose] def dhMultiMultiDDHDistinguisherProg (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ)
    (prog : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun κ d blocks =>
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun _ =>
        pure { desc := d, triples := blocks.map (dhTripleOfBlock F d) })
      ((dhMultiChallenge F SID Q κ ∅).link (prog κ))

/-- `MultiDDHDistinguisher` built from adversary `A`, environment `Z`, auxiliary input `aux`, and
query bound `Q`. -/
@[expose] def dhMultiMultiDDHDistinguisher (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (aux : List Bool) : F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => absorbAdversary ∅ A Z κ aux)

/-- Explicit single-DDH distinguisher obtained via
`PrimeOrderGroupFamily.multiDDHToDDHDistinguisher` with `secretCount κ = Q κ + 1` and
`pairCount = 1`. -/
@[expose] noncomputable def dhMultiDistinguisherOfQueryBounded
    (F : DecodablePrimeOrderGroupFamily) (SID : Type) [DecidableEq SID] (Q : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (aux : List Bool) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun κ => Q κ + 1) (fun _ => 1)
    (dhMultiMultiDDHDistinguisher F SID Q A Z aux)

private noncomputable def dhRealTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF DhTriple :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      PMF.pure {
        share0 := F.encode d (α • F.generator d)
        share1 := F.encode d (β • F.generator d)
        key := F.encode d ((α * β) • F.generator d) }

private noncomputable def dhRandomTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF DhTriple :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        PMF.pure {
          share0 := F.encode d (α • F.generator d)
          share1 := F.encode d (β • F.generator d)
          key := F.encode d (γ • F.generator d) }

private theorem multiDDHRealBlockLaw_map_dhTriple (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) :
    (F.toPrimeOrderGroupFamily.multiDDHRealBlockLaw d 1).map (dhTripleOfBlock F d) =
      dhRealTripleLaw F d := by
  simp only [PrimeOrderGroupFamily.multiDDHRealBlockLaw,
    PrimeOrderGroupFamily.multiDDHRealTupleLaw, dhRealTripleLaw, pmf_norm, PMF.map_bind,
    PMF.bind_map, PMF.pure_map, dhTripleOfBlock, List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  peel_binds α
  relabel_uniform (Equiv.funUnique (Fin 1) (ZMod (F.order d))).symm with β

private theorem multiDDHRandomBlockLaw_map_dhTriple (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) :
    (F.toPrimeOrderGroupFamily.multiDDHRandomBlockLaw d 1).map (dhTripleOfBlock F d) =
      dhRandomTripleLaw F d := by
  simp only [PrimeOrderGroupFamily.multiDDHRandomBlockLaw,
    PrimeOrderGroupFamily.multiDDHRandomTupleLaw, dhRandomTripleLaw, pmf_norm, PMF.map_bind,
    PMF.bind_map, PMF.pure_map, dhTripleOfBlock, List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  peel_binds α
  relabel_uniform (Equiv.funUnique (Fin 1)
    (ZMod (F.order d) × ZMod (F.order d))).symm with p

private theorem advantage_iid_realTriple_le (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) (m : ℕ) (test : (Fin m → DhTriple) → Game) :
    Game.advantage ((Probability.PMF.iid (dhRealTriple F κ d).eval m).bind test)
      ((Probability.PMF.iid (dhRealTripleLaw F d) m).bind test) ≤ 2 * m / 2 ^ κ := by
  have hone : Probability.CloseTo (dhRealTriple F κ d).eval (dhRealTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
      simpa [dhRealTriple, dhRealTripleLaw, shareWord_eq_encode, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β => k
          { share0 := F.encode d (α • F.generator d)
            share1 := F.encode d (β • F.generator d)
            key := F.encode d ((α * β) • F.generator d) }
  have h := Game.coe_advantage_bind_le_of_closeTo
    (Probability.CloseTo.piFin (k := m) fun _ => hone) test
  rw [Probability.PMF.piFin_const, Probability.PMF.piFin_const, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  refine (ENNReal.coe_le_coe.1 h).trans_eq ?_
  ring

private theorem advantage_iid_randomTriple_le (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) (m : ℕ) (test : (Fin m → DhTriple) → Game) :
    Game.advantage ((Probability.PMF.iid (dhRandomTriple F κ d).eval m).bind test)
      ((Probability.PMF.iid (dhRandomTripleLaw F d) m).bind test) ≤ 2 * m / 2 ^ κ := by
  have hone : Probability.CloseTo (dhRandomTriple F κ d).eval (dhRandomTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
      simp only [dhRandomTriple, dhRandomTripleLaw, uniformKey, shareWord_eq_encode,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
      exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β =>
        (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
          k { share0 := F.encode d (α • F.generator d)
              share1 := F.encode d (β • F.generator d)
              key := F.encode d (γ • F.generator d) }
  have h := Game.coe_advantage_bind_le_of_closeTo
    (Probability.CloseTo.piFin (k := m) fun _ => hone) test
  rw [Probability.PMF.piFin_const, Probability.PMF.piFin_const, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  refine (ENNReal.coe_le_coe.1 h).trans_eq ?_
  ring

/-- Concrete tight factor-`1` DDH reduction bound for any `Q κ`-query-bounded execution program
`prog κ` against the `parFinLazy` `dhRealTriple` and `dhRandomTriple` worlds. -/
theorem advantage_dhMulti_prog_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ)
    (prog : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (κ : ℕ) (hQ : ProbOracleComp.IsQueryBounded (prog κ) (Q κ)) :
    Game.advantage
        ((gen κ).eval.bind fun d =>
          ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
            ((dhMultiTupleOracle F SID d).link (prog κ))).eval)
        ((gen κ).eval.bind fun d =>
          ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRandomTriple F κ d)).run
            ((dhMultiTupleOracle F SID d).link (prog κ))).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun n => Q n + 1) (fun _ => 1)
            (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun n => Q n + 1) (fun _ => 1)
            (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ) +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  let D := dhMultiMultiDDHDistinguisherProg F SID Q prog
  let evalF (d : F.Desc) (f : Fin (Q κ + 1) → DhTriple) : Game :=
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
      ((SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple)).link
        ((dhMultiTupleOracle F SID d).link (prog κ)))).eval
  have sideEq (draw : F.Desc → ProbComp DhTriple) (d : F.Desc) :
      ((SSP.parFinLazy fun _ : SID => dhUnitResource (draw d)).run
        ((dhMultiTupleOracle F SID d).link (prog κ))).eval =
      (Probability.PMF.iid (draw d).eval (Q κ + 1)).bind (evalF d) := by
    rw [SSP.eval_run_parFinLazy_eq_parFin_alloc_of_costBounded _ _
      (isQueryBounded_link_dhMultiMappedOracle F SID id d hQ)]
    exact eval_run_parFin_unitResource _
  have blockEq (d : F.Desc)
      (blocks : Fin (Q κ + 1) → F.Carrier d × List (F.Carrier d × F.Carrier d)) :
      ProbComp.eval (D κ d (List.ofFn blocks)) =
        evalF d (fun j => dhTripleOfBlock F d (blocks j)) := by
    dsimp only [D, dhMultiMultiDDHDistinguisherProg, evalF]
    rw [List.map_ofFn]
    exact congrArg ProbComp.eval (answerMultiTriples_dhMultiChallenge_eq F Q κ d
      (fun j => dhTripleOfBlock F d (blocks j)) (prog κ) [] [])
  let gReal : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRealTriple F κ d).eval (Q κ + 1)).bind (evalF d)
  let gIdeal : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRandomTriple F κ d).eval (Q κ + 1)).bind (evalF d)
  let mReal : Game := F.toPrimeOrderGroupFamily.multiDDHRealGame (fun n => (gen n).eval)
    (fun n => Q n + 1) (fun _ => 1) D κ
  let mRand : Game := F.toPrimeOrderGroupFamily.multiDDHRandomGame (fun n => (gen n).eval)
    (fun n => Q n + 1) (fun _ => 1) D κ
  have hm (law : (d : F.Desc) → PMF (F.Carrier d × List (F.Carrier d × F.Carrier d)))
      (tlaw : F.Desc → PMF DhTriple)
      (hmap : ∀ d, (law d).map (dhTripleOfBlock F d) = tlaw d) :
      ((gen κ).eval.bind fun d =>
        (Probability.PMF.iid (law d) (Q κ + 1)).bind fun blocks =>
          ProbComp.eval (D κ d (List.ofFn blocks))) =
        (gen κ).eval.bind fun d =>
          (Probability.PMF.iid (tlaw d) (Q κ + 1)).bind (evalF d) := by
    refine congrArg _ (funext fun d => ?_)
    simp_rw [blockEq d, ← hmap d, Probability.PMF.iid_map, PMF.bind_map]
    rfl
  have hmReal : mReal = (gen κ).eval.bind fun d =>
      (Probability.PMF.iid (dhRealTripleLaw F d) (Q κ + 1)).bind (evalF d) := by
    simpa only [mReal, PrimeOrderGroupFamily.multiDDHRealGame, pmf_norm] using
      hm _ _ (multiDDHRealBlockLaw_map_dhTriple F)
  have hmRand : mRand = (gen κ).eval.bind fun d =>
      (Probability.PMF.iid (dhRandomTripleLaw F d) (Q κ + 1)).bind (evalF d) := by
    simpa only [mRand, PrimeOrderGroupFamily.multiDDHRandomGame, pmf_norm] using
      hm _ _ (multiDDHRandomBlockLaw_map_dhTriple F)
  have hrealHop : gReal.advantage mReal ≤ 2 * (↑(Q κ + 1) : ℝ≥0) / 2 ^ κ := by
    rw [hmReal]
    peel_binds d
    exact advantage_iid_realTriple_le F κ d (Q κ + 1) (evalF d)
  have hmidHop := F.toPrimeOrderGroupFamily.advantage_multiDDHGame_le (fun n => (gen n).eval)
    (fun n => Q n + 1) (fun _ => 1) D κ
  have hrandHop : mRand.advantage gIdeal ≤ 2 * (↑(Q κ + 1) : ℝ≥0) / 2 ^ κ := by
    rw [hmRand, Game.advantage_comm]
    peel_binds d
    exact advantage_iid_randomTriple_le F κ d (Q κ + 1) (evalF d)
  simp_rw [sideEq (dhRealTriple F κ), sideEq (dhRandomTriple F κ)]
  simp only [Nat.cast_add, Nat.cast_one] at hrealHop hmidHop hrandHop ⊢
  game_trans [mReal, mRand] using [hrealHop, hmidHop, hrandHop]

/-- **Tight single-DDH concrete reduction for all-honest multi-session UC DHKE** (#11047, #8377,
#6043, #5293): for any `Q κ`-query-bounded absorbed execution `absorbAdversary ∅ A Z κ aux`, the
all-honest (`C = ∅`) distinguishing advantage between `dhMultiReal F gen SID` with `A` and
`(fkeGroupMulti F gen SID).toProtocol` with `compSim (dhMultiSim F SID) A` is bounded by **1** ×
the DDH advantage of `dhMultiDistinguisherOfQueryBounded F SID Q A Z aux` plus the expected
inverse group order and `10 * (Q κ + 1) / 2 ^ κ`. -/
theorem advantage_dhMulti_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool)
    (hQ : ProbOracleComp.IsQueryBounded (absorbAdversary ∅ A Z κ aux) (Q κ)) :
    advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
        A (compSim (dhMultiSim F SID) A) ∅ Z κ aux ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ) +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  unfold advantage
  rw [eval_exec_dhMultiReal_empty, eval_exec_dhMultiIdeal_empty]
  exact advantage_dhMulti_prog_le_of_queryBounded F gen Q
    (fun n => absorbAdversary ∅ A Z n aux) κ hQ

end Cslib.Crypto.Protocols.UC
