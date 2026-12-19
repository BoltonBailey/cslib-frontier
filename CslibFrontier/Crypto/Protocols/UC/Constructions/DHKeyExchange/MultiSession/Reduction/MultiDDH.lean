/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Defs
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Multi-session UC DHKE reduction: query-bounded Multi-DDH and tight single-DDH bound

This module builds the explicit `MultiDDHDistinguisher` and single-`DDH` random-self-reduction
distinguisher (`dhMultiMultiDDHDistinguisherProg`, `dhMultiMultiDDHDistinguisher`,
`dhMultiDistinguisherOfQueryBounded`) from `dhMultiChallenge`, and proves the tight factor-`1`
concrete DDH reduction bound `advantage_dhMulti_prog_le_of_queryBounded` for any `Q κ`-query-bounded
program against the `SSP.parFinLazy` `dhRealTriple` and `dhRandomTriple` worlds.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhMultiMultiDDHDistinguisherProg`: `MultiDDHDistinguisher` built from
  any execution program and query-bound schedule `Q`.
* `Cslib.Crypto.Protocols.UC.dhMultiMultiDDHDistinguisher`: `MultiDDHDistinguisher` built from
  `(Q, A, Z, aux)`.
* `Cslib.Crypto.Protocols.UC.dhMultiDistinguisherOfQueryBounded`: explicit single-DDH
  random-self-reduction distinguisher built via `multiDDHToDDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_dhMulti_prog_le_of_queryBounded`: tight factor-`1` concrete
  DDH reduction bound (`DDH + E[1/|G|] + 10 * (Q κ + 1) / 2 ^ κ`) for any `Q κ`-query-bounded
  program.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

section

variable {F : DecodablePrimeOrderGroupFamily} {SID : Type} [DecidableEq SID]

private def answerMultiTriples {α : Type}
    (prog : ProbOracleComp (netSpec Unit (DhMultiTriples F)) α) (tr : DhMultiTriples F) :
    ProbComp α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun _ => pure tr) prog

private theorem answerMultiTriples_queryNet {α : Type} (tr : DhMultiTriples F)
    (k : DhMultiTriples F → ProbOracleComp (netSpec Unit (DhMultiTriples F)) α) :
    answerMultiTriples (queryNet (NetR := DhMultiTriples F) () >>= k) tr =
      answerMultiTriples (k tr) tr := by
  simp only [answerMultiTriples, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.sumHandler, pure_bind]

private theorem isQueryBounded_link_dhMultiMappedOracle {α γ : Type}
    (proj : α → DhTriple) (d : F.Desc)
    {prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) γ}
    {b : ℕ} (h : ProbOracleComp.IsQueryBounded prog b) :
    ProbOracleComp.IsQueryBounded ((dhMultiMappedOracle F SID proj d).link prog) b := by
  suffices hrun : ∀ (st : List (SID × DhFlags)) {δ : Type}
      (p : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) δ) {k : ℕ},
      ProbOracleComp.IsQueryBounded p k →
      ProbOracleComp.IsQueryBounded
        (Prod.fst <$> (dhMultiMappedOracle F SID proj d).runFrom p st) k by
    dsimp only [Machine.link]
    rw [ProbOracleComp.sample_pure, pure_bind]
    exact hrun [] prog h
  intro st δ p k hp
  induction hp generalizing st with
  | pure a n => exact OracleComp.IsCostBounded.pure _ _
  | liftBind q cont n hcont ih =>
    have hqStep (sid : SID)
        (k' : α → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => α)) δ)
        (hk' : ∀ a, ProbOracleComp.IsQueryBounded (k' a) n) :
        ProbOracleComp.IsQueryBounded
          (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ())
            >>= k') (n + 1) :=
      ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr (sid, ()))).bind hk').mono (by simp only [Sum.elim]; omega)
    rcases q with r | q
    · rw [← PFunctor.FreeM.bind_eq_bind,
        runFrom_coin_eq (dhMultiMappedOracle F SID proj d) r cont st,
        map_bind, ProbOracleComp.sample_unifFin]
      exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl r)).bind fun a => by simpa only [ProbComp.unifFin] using ih a st).mono (by simp)
    · rw [← PFunctor.FreeM.bind_eq_bind,
        runFrom_query_bind (dhMultiMappedOracle F SID proj d) cont st, map_bind]
      simp only [Sum.elim_inr]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact (ih _ st).mono (by omega)
        | key =>
          dsimp only [dhMultiMappedOracle, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact hqStep sid _ fun _ => ih _ _
      · exact (ih _ st).mono (by omega)
      · exact (ih _ st).mono (by omega)
      · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
        · exact (ih _ st).mono (by omega)
        · cases bk with
          | leak i =>
            dsimp only [dhMultiMappedOracle, StateT.run]
            split_ifs
            · simp only [bind_assoc, pure_bind]
              exact hqStep sid _ fun _ => ih _ _
            · exact (ih _ st).mono (by omega)
          | release i => exact (ih _ _).mono (by omega)

private theorem parFin_unitResource_runFrom {draw : ProbComp DhTriple} {m : ℕ} {γ : Type}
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
      ProbOracleComp.sample_bind, map_bind, Machine.handler, OracleComp.sumHandler]
    cases q with
    | inl k =>
      exact congrArg (fun g => ProbOracleComp.sample (ProbComp.unifFin k) >>= g) (funext ih)
    | inr q =>
      rcases q with ⟨j, u⟩
      have hupd : Function.update f j (f j) = f := Function.update_eq_self j f
      rw [show (((SSP.parFin fun _ : Fin m => dhUnitResource draw).handle (j, u)).run f) =
          pure (f j, Function.update f j (f j)) by
        rw [SSP.parFin_handle]
        rfl]
      simp only [ProbOracleComp.sample_pure, pure_bind, hupd]
      exact ih (f j)

private theorem eval_run_parFin_unitResource {draw : ProbComp DhTriple} {m : ℕ} {γ : Type}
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

private theorem answerMultiTriples_allocStep (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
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
  rw [answerMultiTriples_queryNet]
  simp only [getD_ofFn]
  rw [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  dsimp only [SSP.allocMachine, StateT.run, ProbOracleComp.query]
  rw [bind_assoc]
  simp only [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler]
  exact ih _

private theorem answerMultiTriples_dhMultiChallenge_eq (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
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
  | pure b =>
    simp only [Machine.runFrom_pure, map_pure, answerMultiTriples, OracleComp.interpret_pure]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiChallenge F SID Q κ ∅),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      simp only [answerMultiTriples, map_bind]
      rw [Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [bind_map_left, map_bind, OracleComp.interpret_bind, ProbOracleComp.sample,
        ProbComp.unifFin]
      exact congrArg _ (funext fun c => ih c seen flMap)
    · rw [runFrom_query_bind (dhMultiChallenge F SID Q κ ∅),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params =>
          dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [map_bind, bind_assoc, pure_bind]
          rw [answerMultiTriples_queryNet]
          exact ih (some (.inl d)) seen flMap
        | key =>
          let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
          dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [map_bind, bind_assoc, pure_bind]
          exact answerMultiTriples_allocStep Q κ d f seen sid
            (fun t => Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom
              (k (if fl₁.released (1 - i) then some (.inr t.key) else none))
              ((SSP.allocSlot (Q κ) seen sid).2, assocSet flMap sid fl₁))
            (fun t => Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom
              (k (if fl₁.released (1 - i) then some (.inr t.key) else none))
              (assocSet flMap sid fl₁))
            fun _ => ih _ _ _
      · exact ih _ seen flMap
      · dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
        simp only [map_bind, bind_assoc, pure_bind]
        rw [answerMultiTriples_queryNet]
        exact ih _ seen flMap
      · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
        · exact ih _ seen flMap
        · cases bk with
          | leak i =>
            dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
            split_ifs
            · simp only [map_bind, bind_assoc, pure_bind]
              exact answerMultiTriples_allocStep Q κ d f seen sid
                (fun t => Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom
                  (k (.inr (.inr (.inr (some (t.share i))))))
                  ((SSP.allocSlot (Q κ) seen sid).2, flMap))
                (fun t => Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom
                  (k (.inr (.inr (.inr (some (t.share i)))))) flMap)
                fun _ => ih _ _ _
            · exact ih _ seen flMap
          | release i => exact ih _ seen _

end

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

section

variable {F : DecodablePrimeOrderGroupFamily}

private noncomputable def dhRealTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF DhTriple :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      PMF.pure ⟨F.encode d (α • F.generator d), F.encode d (β • F.generator d),
        F.encode d ((α * β) • F.generator d)⟩

private noncomputable def dhRandomTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF DhTriple :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        PMF.pure ⟨F.encode d (α • F.generator d), F.encode d (β • F.generator d),
          F.encode d (γ • F.generator d)⟩

private theorem multiDDHRealBlockLaw_map_dhTriple (d : F.Desc) :
    (F.toPrimeOrderGroupFamily.multiDDHRealBlockLaw d 1).map (dhTripleOfBlock F d) =
      dhRealTripleLaw F d := by
  simp only [PrimeOrderGroupFamily.multiDDHRealBlockLaw,
    PrimeOrderGroupFamily.multiDDHRealTupleLaw, dhRealTripleLaw, pmf_norm, PMF.map_bind,
    PMF.bind_map, PMF.pure_map, dhTripleOfBlock, List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  peel_binds α
  relabel_uniform (Equiv.funUnique (Fin 1) (ZMod (F.order d))).symm with β

private theorem multiDDHRandomBlockLaw_map_dhTriple (d : F.Desc) :
    (F.toPrimeOrderGroupFamily.multiDDHRandomBlockLaw d 1).map (dhTripleOfBlock F d) =
      dhRandomTripleLaw F d := by
  simp only [PrimeOrderGroupFamily.multiDDHRandomBlockLaw,
    PrimeOrderGroupFamily.multiDDHRandomTupleLaw, dhRandomTripleLaw, pmf_norm, PMF.map_bind,
    PMF.bind_map, PMF.pure_map, dhTripleOfBlock, List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  peel_binds α
  relabel_uniform (Equiv.funUnique (Fin 1)
    (ZMod (F.order d) × ZMod (F.order d))).symm with p

private theorem advantage_iid_le_of_closeTo {α : Type} {p q : PMF α} {κ m : ℕ}
    (hone : Probability.CloseTo p q ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞))
    (test : (Fin m → α) → Game) :
    Game.advantage ((Probability.PMF.iid p m).bind test)
      ((Probability.PMF.iid q m).bind test) ≤ 2 * m / 2 ^ κ := by
  have h := Game.coe_advantage_bind_le_of_closeTo
    (Probability.CloseTo.piFin (k := m) fun _ => hone) test
  rw [Probability.PMF.piFin_const, Probability.PMF.piFin_const, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  refine (ENNReal.coe_le_coe.1 h).trans_eq ?_
  ring

private theorem closeTo_dhRealTriple (κ : ℕ) (d : F.Desc) :
    Probability.CloseTo (dhRealTriple F κ d).eval (dhRealTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
  Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
    simpa [dhRealTriple, dhRealTripleLaw, shareWord_eq_encode, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β => k
        { share0 := F.encode d (α • F.generator d)
          share1 := F.encode d (β • F.generator d)
          key := F.encode d ((α * β) • F.generator d) }

private theorem closeTo_dhRandomTriple (κ : ℕ) (d : F.Desc) :
    Probability.CloseTo (dhRandomTriple F κ d).eval (dhRandomTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
  Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
    simp only [dhRandomTriple, dhRandomTripleLaw, uniformKey, shareWord_eq_encode,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β =>
      (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        k { share0 := F.encode d (α • F.generator d)
            share1 := F.encode d (β • F.generator d)
            key := F.encode d (γ • F.generator d) }

end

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
      (isQueryBounded_link_dhMultiMappedOracle id d hQ)]
    exact eval_run_parFin_unitResource _
  have blockEq (d : F.Desc)
      (blocks : Fin (Q κ + 1) → F.Carrier d × List (F.Carrier d × F.Carrier d)) :
      ProbComp.eval (D κ d (List.ofFn blocks)) =
        evalF d (fun j => dhTripleOfBlock F d (blocks j)) := by
    dsimp only [D, dhMultiMultiDDHDistinguisherProg, evalF]
    rw [List.map_ofFn]
    exact congrArg ProbComp.eval (answerMultiTriples_dhMultiChallenge_eq Q κ d
      (fun j => dhTripleOfBlock F d (blocks j)) (prog κ) [] [])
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
  have hrealHop :
      Game.advantage
        ((gen κ).eval.bind fun d =>
          (Probability.PMF.iid (dhRealTriple F κ d).eval (Q κ + 1)).bind (evalF d))
        mReal ≤ 2 * (↑(Q κ + 1) : ℝ≥0) / 2 ^ κ := by
    rw [show mReal = _ from by
      simpa only [mReal, PrimeOrderGroupFamily.multiDDHRealGame, pmf_norm] using
        hm _ _ multiDDHRealBlockLaw_map_dhTriple]
    peel_binds d
    exact advantage_iid_le_of_closeTo (closeTo_dhRealTriple κ d) (evalF d)
  have hmidHop := F.toPrimeOrderGroupFamily.advantage_multiDDHGame_le (fun n => (gen n).eval)
    (fun n => Q n + 1) (fun _ => 1) D κ
  have hrandHop :
      Game.advantage mRand
        ((gen κ).eval.bind fun d =>
          (Probability.PMF.iid (dhRandomTriple F κ d).eval (Q κ + 1)).bind (evalF d)) ≤
        2 * (↑(Q κ + 1) : ℝ≥0) / 2 ^ κ := by
    rw [show mRand = _ from by
      simpa only [mRand, PrimeOrderGroupFamily.multiDDHRandomGame, pmf_norm] using
        hm _ _ multiDDHRandomBlockLaw_map_dhTriple, Game.advantage_comm]
    peel_binds d
    exact advantage_iid_le_of_closeTo (closeTo_dhRandomTriple κ d) (evalF d)
  simp_rw [sideEq (dhRealTriple F κ), sideEq (dhRandomTriple F κ)]
  simp only [Nat.cast_add, Nat.cast_one] at hrealHop hmidHop hrandHop ⊢
  game_trans [mReal, mRand] using [hrealHop, hmidHop, hrandHop]

end Cslib.Crypto.Protocols.UC
