/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Call-Budget Bounds, Kernel Bridge, and Both-Corrupt Proof for `hComMulSim`

This module establishes the shared structural properties of `hComMulSim cap` used across all four
static corruption regimes:

* Constant call budget `(hComMulSim cap).PolyBounded 4`.
* Exact kernel bridge (`eval_exec_hComMul_of_kernel`) into `hComMulRealEager`.
* Ideal-functionality oracle evaluation lemmas (`runFrom_fHComMul_qIdealParty`,
  `runFrom_fHComMul_qIdealBack`, `runFrom_fHComMul_qIdealHComBack`).
* Exact `0`-error simulation for both-corrupt executions (`eval_exec_hComMul_bothCorrupt`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulSim_polyBounded`: `(hComMulSim cap).PolyBounded 4`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_of_kernel`: exact kernel bridge into
  `hComMulRealEager`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_bothCorrupt`: exact `0`-error simulation when
  `0 ∈ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString

/-! ### Constant call-budget bound (`≤ 4`) for `hComMulSim cap` -/

private theorem qb_qIdealParty (i : Fin 2) (x : HComMulInput) :
    OracleComp.IsQueryBounded (qIdealParty i x) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec HComMulIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inl (i, x)))).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono (by omega)

private theorem qb_qIdealBack (bq : HComMulBackdoor) :
    OracleComp.IsQueryBounded (qIdealBack bq) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec HComMulIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inr bq))).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono (by omega)

private theorem qb_qIdealHComBack (bq : HComAndBackdoor) :
    OracleComp.IsQueryBounded (qIdealHComBack bq) 1 :=
  ((qb_qIdealBack (.hcomAnd bq)).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono
    (by omega)

private theorem qb_sampleOrDeriveA (K vShift : ℕ) (C : Finset (Fin 2)) (otSt : FixedLenOTState)
    (es ys : List Bool) :
    OracleComp.IsQueryBounded (sampleOrDeriveA K vShift C otSt es ys) 1 := by
  dsimp only [sampleOrDeriveA]
  split_ifs
  · cases otSt.ot.receiverChoice <;> cases otSt.ot.receiverOutput
    all_goals try cases ‹OTOutput (List Bool)›
    all_goals first
      | exact .pure _ _
      | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded K)
  · exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded K)

private theorem qb_simSub0 (c : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimSub0 c C subQ s) 4 := by
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [hComMulSimSub0]
    by_cases hi : i ∈ C
    · simp only [hi, not_true_eq_false, ↓reduceIte]
      cases x <;> dsimp only <;> split_ifs
      all_goals first
        | exact ((qb_qIdealParty i _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => by
            split_ifs <;> exact .pure _ _).mono (by omega)
        | exact .pure _ _
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact .pure _ _
  · dsimp only [hComMulSimSub0]
    cases bq with
    | hcom bq =>
      rcases bq with ⟨sender, cmd⟩
      cases cmd <;> dsimp only <;> (try split_ifs)
      all_goals first
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact .pure _ _
    | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
      dsimp only; split_ifs
      all_goals first
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact .pure _ _

private theorem qb_simSub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimSub1 c κ C subQ s) 4 := by
  rcases subQ with ⟨i, x⟩ | ⟨⟨sp, mId, j⟩, bq⟩
  · dsimp only [hComMulSimSub1]; split_ifs <;> exact .pure _ _
  · cases bq with
    | query | abort => exact .pure _ _
    | deliver =>
      dsimp only [hComMulSimSub1]
      split_ifs
      · cases (s.ot ⟨sp, mId, j⟩).ot.receiverChoice with
        | none => exact .pure _ _
        | some _ =>
          refine OracleComp.IsCostBounded.mono (n := 3) ?_ (by omega)
          refine (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 2) fun _ => ?_
          cases s.chal1Data mId j <;>
            (refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_
             · first | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)
                     | exact .pure _ 1
             · cases s.chal2Data mId j <;>
                 exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
                   (by first | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)
                             | exact .pure _ 1) fun _ => .pure _ _)
      · exact .pure _ _

private theorem qb_back_pure {α : Type} (bq : HComMulBackdoor) (f : HComMulBackR → α)
    {n : ℕ} (hn : 1 ≤ n) :
    OracleComp.IsQueryBounded (qIdealBack bq >>= fun r => pure (f r)) n :=
  ((qb_qIdealBack bq).bind (m := 0) fun _ => .pure _ _).mono (by omega)

private theorem qb_hcomBack_if {α : Type} (bq : HComAndBackdoor)
    (cond : Option HComAndOutput → Bool) (t : ProbOracleComp HComMulIdealNetSpec α) (e : α)
    (ht : OracleComp.IsQueryBounded t 3) :
    OracleComp.IsQueryBounded (do
      let oc ← qIdealHComBack bq
      if cond oc then t else pure e) 4 :=
  (qb_qIdealHComBack bq).bind (m := 3) fun _ => by
    split_ifs <;> [exact ht; exact .pure _ _]

private theorem qb_back2_pure {α : Type} (b1 b2 : HComMulBackdoor) (a : α) :
    OracleComp.IsQueryBounded (do
      let _ ← qIdealBack b1
      let _ ← qIdealBack b2
      pure a) 2 :=
  (qb_qIdealBack b1).bind (m := 1) fun _ => qb_back_pure b2 (fun _ => a) le_rfl

private theorem qb_simNet (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimNetP0 c κ C q s) 4 ∧
      OracleComp.IsQueryBounded (hComMulSimNetP1 c κ C q s) 4 := by
  dsimp only [hComMulSimNetP0, hComMulSimNetP1]
  constructor <;> split <;> cases q <;> dsimp only <;>
    repeat' (first | exact .pure _ _ | exact qb_back_pure _ _ (by omega) | split)
  all_goals first
    | exact ((qb_qIdealBack _).bind (m := 1) fun _ => by
        repeat' (first | exact .pure _ _ | exact qb_back_pure _ _ le_rfl | split)).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind (m := 0)
        fun _ => .pure _ _).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (qb_sampleOrDeriveA _ _ _ _ _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (qb_sampleOrDeriveA _ _ _ _ _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | exact qb_hcomBack_if _ _ _ _ (.pure _ _)
    | exact qb_hcomBack_if _ _ _ _ (qb_back_pure _ _ (by omega))
    | exact qb_hcomBack_if _ _ _ _ ((qb_back2_pure _ _ _).mono (by omega))
    | exact qb_hcomBack_if _ _ _ _ ((qb_qIdealParty _ _).bind (m := 2) fun _ =>
        qb_back2_pure _ _ _)
    | exact qb_hcomBack_if _ _ _ _ (((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind
        (m := 0) fun _ => .pure _ _).mono (by omega))

/-- `hComMulSim cap` makes at most `4` calls per activation (constant, independent of `κ` and
`cap`). -/
theorem hComMulSim_polyBounded (cap : ℕ → ℕ) : (hComMulSim cap).PolyBounded 4 := fun κ C => by
  have hev : (4 : Polynomial ℕ).eval κ = 4 := by simp
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact .pure _ _
  · rcases q with q | ⟨j, subQ⟩
    · dsimp only [hComMulSim, StateT.run]
      cases q with
      | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
      | openD _ | commitU _ | finish0 _ =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simNet (cap κ) κ C _ s).1
      | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
      | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simNet (cap κ) κ C _ s).2
      | abortParty mId p =>
        fin_cases p
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (qb_simNet (cap κ) κ C (.abortParty mId 0) s).1
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (qb_simNet (cap κ) κ C (.abortParty mId 1) s).2
    · fin_cases j
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simSub0 (cap κ) C subQ s)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simSub1 (cap κ) κ C subQ s)

/-! ### Kernel bridges, ideal-query step lemmas, and shared probability helpers -/

/-- Exact distributional equality between `hComMulProtocol cap` (with `dummyAdversary`) and
`fHComMul cap` (with `hComMulSim cap`) from an exact state kernel into `hComMulRealEager`. -/
theorem eval_exec_hComMul_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComMulSimState × HComMulState → Prop)
    (μ : HComMulSimState × HComMulState → PMF HComMulRealState)
    (hstep : ∀ q s, Inv s →
      (μ s).bind (fun t => Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)) =
        (Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind
          fun y => (μ y.2).map (y.1, ·))
    (hkeep : ∀ q s, Inv s →
      ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
        Inv y.2)
    (hinit : (hComMulRealEager cap κ C).init.eval =
      (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval.bind μ)
    (hInv0 : ∀ s ∈ (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval.support,
      Inv s)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  rw [eval_exec_hComMul_eq_eager]
  exact Machine.eval_run_eq_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C) Inv μ hstep hkeep hinit hInv0
    (Z κ z)

theorem runFrom_fHComMul_qIdealParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (qIdealParty i x)) sF =
      pure (if i ∈ C then (sF.stepInput i x).1 else none,
        if i ∈ C then (sF.stepInput i x).2 else sF) := by
  by_cases hi : i ∈ C <;>
    uc_norm! [qIdealParty, liftNet, queryNet,
      (fHComMul cap).routedStep_eq_corruptRouter κ C (.inl (i, x)) sF,
      IdealFunctionality.routedStep, routeNet, fHComMul, hi]

theorem runFrom_fHComMul_qIdealBack (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComMulBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (qIdealBack bq)) sF =
      ProbOracleComp.sample (sF.stepBackdoor bq) := by
  uc_norm! [qIdealBack, liftNet, queryNet,
    (fHComMul cap).routedStep_eq_corruptRouter κ C (.inr bq) sF,
    IdealFunctionality.routedStep, routeNet, fHComMul]
  dsimp only [StateT.run]
  exact bind_pure _

theorem closeEval_runFrom_liftNet_pure (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (a : α) (sF : HComMulState) :
    Machine.closeEval
      ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (pure a)) sF) =
      PMF.pure (a, sF) := by
  change Machine.closeEval (pure (a, sF)) = _
  exact Machine.closeEval_pure (a, sF)

theorem closeEval_hComMulSim_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr q)).run (sS, sF)) =
      (Machine.closeEval
        ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
          (liftNet (((hComMulSim cap κ C).handle q).run sS)) sF)).map
        fun ((r, sS'), sF') => (r, (sS', sF')) := by
  uc_norm! [execMachine_handle_inr]

theorem hComMulReal_handle_sub0 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 0 subQ)))).run t =
      let (hyb, hcom, ot) := t
      let (out, hcom') := routedPure C HComAndState.stepInput HComAndState.stepBackdoor subQ hcom
      pure (.inr (.inr ⟨0, out⟩), (hyb, (hcom', ot))) := by
  rcases t with ⟨hyb, hcom, ot⟩
  uc_norm! [corruptRouter_handle_inr_inr, pkgMultiHybridWrap, hetReplyPkg, Machine.comp,
    Machine.liftRight, StateT.lift, eagerMulSubRouter]

theorem hComMulReal_handle_sub1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 1 subQ)))).run t =
      let (hyb, hcom, ot) := t
      match subQ with
      | .inl (i, x) =>
        if i ∈ C then
          let (out, ot') := multiOTStepIn i x ot
          pure (.inr (.inr ⟨1, .inl out⟩), (hyb, (hcom, ot')))
        else pure (.inr (.inr ⟨1, .inl none⟩), t)
      | .inr bq =>
        let (out, ot') := multiOTStepBack bq ot
        pure (.inr (.inr ⟨1, .inr out⟩), (hyb, (hcom, ot'))) := by
  rcases t with ⟨hyb, hcom, ot⟩
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C <;>
      uc_norm! [corruptRouter_handle_inr_inr, pkgMultiHybridWrap, hetReplyPkg, Machine.comp,
        Machine.liftRight, StateT.lift, eagerMulSubRouter, hi]
  · uc_norm! [corruptRouter_handle_inr_inr, pkgMultiHybridWrap, hetReplyPkg, Machine.comp,
      Machine.liftRight, StateT.lift, eagerMulSubRouter]

theorem hComMulReal_handle_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : MulNetQ) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run t =
      (fun ((r, hyb'), sub') => (.inr (.inl r), (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (hComMulNetHandle (cap κ) κ C q t.1)) t.2 := by
  rcases t with ⟨hyb, sub⟩
  have hmap : StateT.run (σ := HComMulHybridState) (m := ProbOracleComp MulPartySpec)
      (Sum.inl <$> (hComMulNetHandle (cap κ) κ C q :
        StateT HComMulHybridState (ProbOracleComp MulPartySpec) MulNetR)) hyb =
      (fun p : MulNetR × HComMulHybridState =>
        ((Sum.inl p.1 : MulNetR ⊕ (i : Fin 2) × RoutedNetR (HComMulSubOut i) (HComMulIdealNR i)),
          p.2)) <$> hComMulNetHandle (cap κ) κ C q hyb :=
    StateT.run_map Sum.inl (hComMulNetHandle (cap κ) κ C q :
      StateT HComMulHybridState (ProbOracleComp MulPartySpec) MulNetR) hyb
  dsimp only [StateT.run] at hmap
  uc_norm! [corruptRouter_handle_inr_inr]
  dsimp only [pkgMultiHybridWrap, hetReplyPkg, Machine.comp, Machine.liftRight,
    StateT.lift, hComMulHybrid, StateT.run]
  uc_norm! [hmap, liftHetMultiParty, OracleComp.interpret_map, Equiv.prodAssoc_apply]

theorem hComMulReal_handle_inl_of_notMem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComMulInput) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inl (i, x))).run t =
      (fun ((r, hyb'), sub') => (r, (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (hComMulPartyHandle (cap κ) C i x t.1)) t.2 := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  dsimp only [Machine.comp, pkgMultiHybridWrap, hComMulHybrid, StateT.run]
  rfl

theorem hComMulReal_handle_inr_inl_of_mem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (x : HComMulInput) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inl (i, x)))).run t =
      pure (.inl none, t) := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
  dsimp only [Functor.map, StateT.map, StateT.run, hComMulHybrid, pkgMultiHybridWrap,
    hComMulPartyHandle, Machine.comp, Machine.liftRight]
  simp only [hi, ↓reduceIte]
  rfl

theorem runFrom_fHComMul_qIdealBack_hcomAnd (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComAndBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
      (liftNet (qIdealBack (.hcomAnd bq))) sF =
      pure (.hcomAnd (sF.hcomAnd.stepBackdoor bq).1,
        { sF with hcomAnd := (sF.hcomAnd.stepBackdoor bq).2 }) := by
  rw [runFrom_fHComMul_qIdealBack]; rfl

theorem runFrom_fHComMul_qIdealHComBack (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComAndBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
      (liftNet (qIdealHComBack bq)) sF =
      pure ((sF.hcomAnd.stepBackdoor bq).1,
        { sF with hcomAnd := (sF.hcomAnd.stepBackdoor bq).2 }) := by
  uc_norm! [qIdealHComBack, liftNet, runFrom_fHComMul_qIdealBack_hcomAnd cap κ C bq sF]

/-! ### Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

theorem hcomAnd_stepInput_fst_none (i : Fin 2) (h : HComAndState) :
    (∀ id b, (h.stepInput i (.commit id b)).1 = none) ∧
    (∀ ids, (h.stepInput i (.openLin ids)).1 = none) ∧
    (∀ idA idB idD, (h.stepInput i (.proveAnd idA idB idD)).1 = none) := by
  refine ⟨fun id b => ?_, fun ids => ?_, fun idA idB idD => ?_⟩
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  · simp only [HComAndState.stepInput]
    split_ifs <;> rfl

theorem hcomAnd_stepInput_snd_query (i : Fin 2) (h : HComAndState) :
    (∀ id, (h.stepInput i (.queryCommit id)).2 = h) ∧
    (∀ ids, (h.stepInput i (.queryOpen ids)).2 = h) ∧
    (∀ idA idB idD, (h.stepInput i (.queryAnd idA idB idD)).2 = h) := by
  refine ⟨fun id => ?_, fun ids => ?_, fun idA idB idD => ?_⟩
  · simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  · simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  · simp only [HComAndState.stepInput]
    cases h.andSlots (1 - i) idD <;> dsimp only
    split_ifs <;> rfl

theorem hcomAnd_stepBackdoor_fst_none (h : HComAndState) :
    (∀ sender id, (h.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).1 = none) ∧
    (∀ sender ids, (h.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).1 = none) ∧
    (∀ sender, (h.stepBackdoor (.hcom ⟨sender, .abort⟩)).1 = none) ∧
    (∀ sender idD, (h.stepBackdoor (.deliverAnd sender idD)).1 = none) ∧
    (∀ sender idD, (h.stepBackdoor (.abortAnd sender idD)).1 = none) := by
  refine ⟨fun s id => ?_, fun s ids => ?_, fun s => ?_, fun s idD => ?_, fun s idD => ?_⟩
  · simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    split_ifs <;> rfl
  · simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    split_ifs <;> rfl
  · rfl
  · simp only [HComAndState.stepBackdoor]
    split_ifs <;> cases h.andSlots s idD <;> rfl
  · simp only [HComAndState.stepBackdoor]
    cases h.andSlots s idD <;> rfl

theorem hcomAnd_stepBackdoor_snd_query (h : HComAndState) :
    (∀ sender id, (h.stepBackdoor (.hcom ⟨sender, .queryCommit id⟩)).2 = h) ∧
    (∀ sender ids, (h.stepBackdoor (.hcom ⟨sender, .queryOpen ids⟩)).2 = h) ∧
    (∀ sender idD, (h.stepBackdoor (.queryAnd sender idD)).2 = h) := by
  refine ⟨fun s id => ?_, fun s ids => ?_, fun s idD => ?_⟩
  · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  · simp only [HComAndState.stepBackdoor]; cases h.andSlots s idD <;> rfl

private theorem bothCorrupt_sub0_step (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (hall : ∀ i : Fin 2, i ∈ C) (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 0 subQ)))).run
        (sS.hyb, (sS.hcom, sS.ot))) =
      (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.sub 0 subQ)))).run (sS, sF))).bind
        fun y => PMF.pure (y.1, (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))) := by
  uc_norm! [hComMulReal_handle_sub0, closeEval_hComMulSim_inr]
  rcases subQ with ⟨i, x⟩ | bq
  · rw [routedPure_inl_of_mem _ _ (hall i)]
    dsimp only [hComMulSim, hComMulSimSub0, StateT.run]
    simp only [hall i, hall (1 - i), not_true_eq_false, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    have ⟨hf1, hf2, hf3⟩ := hcomAnd_stepInput_fst_none i sS.hcom
    have ⟨hs1, hs2, hs3⟩ := hcomAnd_stepInput_snd_query i sS.hcom
    cases x with
    | commit _ _ | openLin _ | proveAnd _ _ _ =>
      dsimp only
      split_ifs
      · uc_norm! [liftNet, runFrom_fHComMul_qIdealParty cap κ C i _ sF, hf1, hf2, hf3]
      · uc_norm! [hf1, hf2, hf3]
    | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
      uc_norm! [hs1, hs2, hs3]
  · rw [routedPure_inr]
    dsimp only [hComMulSim, hComMulSimSub0, StateT.run]
    have ⟨hf1, hf2, hf3, hf4, hf5⟩ := hcomAnd_stepBackdoor_fst_none sS.hcom
    have ⟨hs1, hs2, hs3⟩ := hcomAnd_stepBackdoor_snd_query sS.hcom
    cases bq with
    | hcom q =>
      rcases q with ⟨sender, cmd⟩
      cases cmd with
      | queryCommit _ | queryOpen _ =>
        simp only [hall sender, not_true_eq_false, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        uc_norm! [hs1, hs2]
      | deliverCommit _ | deliverOpen _ =>
        dsimp only
        split_ifs <;>
          uc_norm! [liftNet, runFrom_fHComMul_qIdealBack_hcomAnd, hf1, hf2]
      | abort => uc_norm! [liftNet, runFrom_fHComMul_qIdealBack_hcomAnd, hf3]
    | queryAnd sender _ =>
      simp only [hall sender, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      uc_norm! [hs3]
    | deliverAnd _ _ =>
      dsimp only
      split_ifs <;> uc_norm! [liftNet, runFrom_fHComMul_qIdealBack_hcomAnd, hf4]
    | abortAnd sender idD =>
      dsimp only
      cases sS.hcom.andSlots sender idD <;> dsimp only <;> split_ifs <;>
        uc_norm! [liftNet, runFrom_fHComMul_qIdealBack_hcomAnd, hf5]

private theorem bothCorrupt_outer_step (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (q : MulNetQ)
    (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run
        (sS.hyb, (sS.hcom, sS.ot))) =
      (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.outer q)))).run (sS, sF))).bind
        fun y => PMF.pure (y.1, (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))) := by
  uc_norm! [hComMulReal_handle_outer, closeEval_hComMulSim_inr]
  cases q with
  | abortParty _ p =>
    fin_cases p <;>
      (dsimp only [hComMulNetHandle, hComMulNetP0, hComMulNetP1, hComMulSim, hComMulSimNetP0,
         hComMulSimNetP1, StateT.run]
       simp only [h0, h1, ↓reduceIte]
       uc_norm! [liftHetMultiParty, OracleComp.interpret_pure])
  | _ =>
    dsimp only [hComMulNetHandle, hComMulNetP0, hComMulNetP1, hComMulSim, hComMulSimNetP0,
      hComMulSimNetP1, StateT.run]
    simp only [h0, h1, ↓reduceIte]
    uc_norm! [liftHetMultiParty, OracleComp.interpret_pure]

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_hComMul_bothCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  have hall : ∀ i : Fin 2, i ∈ C := fun i => by fin_cases i <;> assumption
  refine eval_exec_hComMul_of_kernel cap κ C (fun _ => True)
    (fun s => PMF.pure (s.1.hyb, (s.1.hcom, s.1.ot)))
    (fun q ⟨sS, sF⟩ _ => ?_) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) Z z
  · uc_norm!
    rcases q with ⟨i, _⟩ | ⟨i, _⟩ | q | ⟨j, subQ⟩
    · uc_norm! [corruptRouter_handle_inl_of_mem C _ (hall i),
        closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSim cap) κ (hall i)]
    · uc_norm! [hComMulReal_handle_inr_inl_of_mem cap κ (hall i), closeEval_hComMulSim_inr]
      dsimp only [hComMulSim, StateT.run]
      uc_norm!
    · exact bothCorrupt_outer_step cap κ h0 h1 q sS sF
    · fin_cases j
      · exact bothCorrupt_sub0_step cap κ hall subQ sS sF
      · uc_norm! [hComMulReal_handle_sub1, closeEval_hComMulSim_inr]
        dsimp only [hComMulSim, hComMulSimSub1, StateT.run]
        rcases subQ with ⟨i, _⟩ | ⟨⟨_, _, _⟩, _ | _ | _⟩ <;>
          simp only [hall, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] <;>
          uc_norm!
  · change (ProbComp.eval _ : PMF HComMulRealState) = _
    uc_norm! [hComMulRealEager, execMachine, hComMulHybrid, pkgMultiHybridWrap, eagerMulSubRouter,
      hComMulSim, HComMulSimState.init, fHComMul, IdealFunctionality.toProtocol, mulExtCap,
      Machine.comp, corruptRouter, liftAdversary, Machine.liftRight]

end Cslib.Crypto.Protocols.UC
