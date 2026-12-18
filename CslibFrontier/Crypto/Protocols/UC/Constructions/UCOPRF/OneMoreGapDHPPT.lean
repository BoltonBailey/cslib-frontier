/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.OneMoreGapDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Certificate and `C = {1}` One-More Gap-DH Security for `2HashDH` UC OPRF

Certifies `oprfOMGapDHRed` (`OneMoreGapDHReduction.lean`) as a uniform strict oracle-PPT
One-More Gap-DH adversary via `IsOraclePPTOn.run_interpret_preprocess_open_of_budget` and
`runWith_run_interpret_lowerWith_eq_of_elemBounded`, and deduces asymptotic `C = {1}` UC
indistinguishability between `oprfReal` and `(foprf, compSim oprfSim A)` under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH` in this library's uniform strict-PPT pull-based
programmable-RO UC word model.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isOraclePPTOn_oprfOMGapDHRed`: uniform strict oracle-PPT
  efficiency certificate for `oprfOMGapDHRed`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_corruptClient_of_oneMoreGapDH`:
  asymptotic `C = {1}` sampled UC indistinguishability under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

Original formalization for this library's local pull-based programmable-RO UC word model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Strict oracle-PPT certificate for `oprfOMGapDHRed` -/

private enc_structure encOMRedState : OMRedState where
  allowed : encNat,
  used : encNat,
  serverUsed : encNat,
  resp : (encOption encBits),
  nextIdx : encNat,
  h1 : (encList (encProd encBits (encProd encNat encBits))),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  solved : (encList encOneMoreGapDHClaim),
  won : encBool,
  table : (encList (encProd encBits encNat))

@[local fun_prop]
private theorem isOraclePPTOn_ensureOMH1 (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x : α → List Bool} {nextIdx : α → ℕ}
    {h1 : α → List (List Bool × (ℕ × List Bool))}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encBits)
    (hni : ComputableInPolyTime nextIdx enc encNat)
    (hh1 : ComputableInPolyTime h1 enc (encList (encProd encBits (encProd encNat encBits)))) :
    IsOraclePPTOn enc
      (encProd (encProd encNat encBits)
        (encProd encNat (encList (encProd encBits (encProd encNat encBits)))))
      (fun a => ensureOMH1 F (d a) (x a) (nextIdx a) (h1 a)) := by
  have _ : ComputableInPolyTime (fun a => F.elemLenBound (d a)) enc encUnary :=
    F.computableInPolyTime_elemLenBound hd
  unfold ensureOMH1; realize_ppt

private noncomputable def omWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (a : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool)
    (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : OMRedState) :
    FunctionOracleComp OneMoreGapDHOp (List Bool × OMRedState) :=
  let I := oprfExecWire F descDecoder
  let q := I.decodeQuery req.1 req.2
  (fun p => (I.reply q p.1, p.2)) <$> oprfOMStep F outBits a.1 q st

private noncomputable def omROWordStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (x : OneMoreGapDHInput F.toPrimeOrderGroupFamily ×
      ((F.Desc × List Bool) ⊕ (List Bool × List Bool)) × OMRedState) :
    FunctionOracleComp OneMoreGapDHOp ((List Bool ⊕ ℕ) × OMRedState) :=
  let inp := x.1
  let κ := inp.secParam
  let d := inp.groupParameters
  let st := x.2.2
  match x.2.1 with
  | .inl (d', m) =>
    if F.encDesc d' == F.encDesc d then do
      let ((_, w), nextIdx', h1') ← ensureOMH1 F d m st.nextIdx st.h1
      return (.inl w, { st with nextIdx := nextIdx', h1 := h1' })
    else do
      let (w, ho') ← ProbOracleComp.sample (stepH1OtherList F κ d' m st.h1Other)
      return (.inl w, { st with h1Other := ho' })
  | .inr (m, u) =>
    match st.h2.lookup (m, u) with
    | some y => pure (.inr y, st)
    | none => do
      let ((idx, hWord), nextIdx', h1') ← ensureOMH1 F d m st.nextIdx st.h1
      let isDH ← queryOMDDH hWord u
      if isDH && F.isElem (d, u) then
        if st.used < st.allowed then do
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ m st.table)
          return (.inr y, { st with
            used := st.used + 1, nextIdx := nextIdx', h1 := h1',
            h2 := ((m, u), y) :: st.h2, solved := ⟨idx, u⟩ :: st.solved, table := tab' })
        else do
          let y ← ProbOracleComp.sample (dyadicSample outBits κ)
          return (.inr y, { st with
            nextIdx := nextIdx', h1 := h1', h2 := ((m, u), y) :: st.h2,
            solved := ⟨idx, u⟩ :: st.solved, won := true })
      else do
        let y ← ProbOracleComp.sample (dyadicSample outBits κ)
        return (.inr y, { st with
          nextIdx := nextIdx', h1 := h1', h2 := ((m, u), y) :: st.h2 })

private theorem isOraclePPTOn_omROWordStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
        (encProd (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) encOMRedState))
      (encProd (encSum encBits encNat) encOMRedState)
      (omROWordStep F outBits) := by
  classical
  unfold omROWordStep; realize_ppt

private theorem isOraclePPTOn_omWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinite (oprfExecWire F descDecoder).Channel) encOMRedState)
      (encProd encBits encOMRedState)
      (fun ⟨a, req, st⟩ => omWordHandler F descDecoder outBits a req st) := by
  classical
  have _ := isOraclePPTOn_omROWordStep F outBits houtBits
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime (fun a => F.elemLenBound (d a)) enc encUnary := fun hd =>
    F.computableInPolyTime_elemLenBound hd
  have hMain : IsOraclePPTOn
      (encHandlerCall (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinite (oprfExecWire F descDecoder).Channel) encOMRedState)
      (encProd encBits encOMRedState)
      (fun ⟨a, req, st⟩ =>
        let inp := a.1
        let κ := inp.secParam
        let d := inp.groupParameters
        if st.won then
          let I := oprfExecWire F descDecoder
          let q := I.decodeQuery req.1 req.2
          pure (I.reply q (oprfDummyReply F d q), st)
        else if req.1 = oprfPartyCh F descDecoder then
          let pq := (oprfPartyPort F descDecoder).queryDecoder.decode req.2
          if pq.1 = 1 then
            pure ((oprfPartyPort F descDecoder).reply none, st)
          else match oprfInputEquiv pq.2 with
            | .inl () =>
              pure ((oprfPartyPort F descDecoder).reply
                (some ((oprfOutputEquiv F.Desc).symm (.inl d))), st)
            | .inr (.inl msg) => do
              let (_, nextIdx', h1') ← ensureOMH1 F d msg st.nextIdx st.h1
              let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
              return ((oprfPartyPort F descDecoder).reply
                (some ((oprfOutputEquiv F.Desc).symm (.inr y))),
                { st with nextIdx := nextIdx', h1 := h1', table := tab' })
            | .inr (.inr (.inl ())) =>
              pure ((oprfPartyPort F descDecoder).reply none, { st with allowed := st.allowed + 1 })
            | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr ()))) =>
              pure ((oprfPartyPort F descDecoder).reply none, st)
        else
          match (oprfRealNetPort F descDecoder).queryDecoder.decode req.2 with
          | .inl _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), st)
          | .inr (.inl netQ) => match oprfNetQEquiv netQ with
            | .inl () =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inl d)))), st)
            | .inr (.inl ()) =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inl none))))), st)
            | .inr (.inr (.inr (.inl ()))) =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inl st.resp))))), st)
            | .inr (.inr (.inl msg)) =>
              if decide (st.serverUsed < st.allowed) && F.isElem (d, msg) then do
                let w ← queryOMDHEval (F.elemLenBound d) msg
                return ((oprfRealNetPort F descDecoder).reply
                  (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))),
                  { st with resp := some w, serverUsed := st.serverUsed + 1 })
              else
                pure ((oprfRealNetPort F descDecoder).reply
                  (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
            | .inr (.inr (.inr (.inr _))) =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
          | .inr (.inr (.inl (i, roQ))) =>
            if i = 1 then do
              let (v, st') ← omROWordStep F outBits (inp, oprfROQueryEquiv F roQ, st)
              return ((oprfRealNetPort F descDecoder).reply
                (.inr (.inr (.inl (some (oprfROValueEquiv.symm v))))), st')
            else
              pure ((oprfRealNetPort F descDecoder).reply (.inr (.inr (.inl none))), st)
          | .inr (.inr (.inr roQ)) => do
            let (v, st') ← omROWordStep F outBits (inp, oprfROQueryEquiv F roQ, st)
            return ((oprfRealNetPort F descDecoder).reply
              (.inr (.inr (.inr (oprfROValueEquiv.symm v)))), st')) := by
    realize_ppt [encHandlerCall, oprfPartyPort, oprfRealNetPort, WordPort.sum, WordPort.party]
  refine hMain.congr fun ⟨a, ⟨ch, req⟩, st⟩ ExtState oracle ext => ?_
  dsimp only [omWordHandler]
  by_cases hwon : st.won = true
  · simp only [hwon, ↓reduceIte, oprfOMStep, runWith_norm, pmf_norm, Prod.map, id_eq]
  · have hwf : st.won = false := Bool.eq_false_iff.mpr hwon
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    have hro_eq : ∀ roQ : OPRFROQuery F,
        ProbOracleComp.runWith oracle (omROWordStep F outBits (a.1, oprfROQueryEquiv F roQ, st))
            ext =
          (ProbOracleComp.runWith oracle (oprfOMROStep F outBits a.1 roQ st) ext).map
            fun ⟨⟨v, st'⟩, e'⟩ => ((oprfROValueEquiv v, st'), e') := by
      intro roQ
      cases roQ with
      | hashGroup d' x =>
        simp only [oprfROQueryEquiv, Equiv.coe_fn_mk, omROWordStep, oprfOMROStep]
        split_ifs <;>
          simp only [oprfROValueEquiv, Equiv.coe_fn_mk, runWith_norm, pmf_norm]
      | hashOut x u =>
        simp only [oprfROQueryEquiv, Equiv.coe_fn_mk, omROWordStep, oprfOMROStep]
        cases st.h2.lookup (x, u) with
        | some y => simp only [oprfROValueEquiv, Equiv.coe_fn_mk, runWith_norm, pmf_norm]
        | none =>
          simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨⟨p, nextIdx', h1'⟩, ext1⟩ => ?_)
          refine congrArg (PMF.bind _) (funext fun ⟨isDH, ext2⟩ => ?_)
          split_ifs <;> simp only [oprfROValueEquiv, Equiv.coe_fn_mk, runWith_norm, pmf_norm]
    rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
    · rw [ite_eq_left rfl]
      change ProbOracleComp.runWith oracle _ ext =
        ProbOracleComp.runWith oracle
          ((fun p => ((oprfPartyPort F descDecoder).reply p.1, p.2)) <$>
            oprfOMStep F outBits a.1
              (.inl ((oprfPartyPort F descDecoder).queryDecoder.decode req)) st) ext
      rcases hpq : (oprfPartyPort F descDecoder).queryDecoder.decode req with ⟨i, inp⟩
      dsimp only [oprfOMStep]; rw [ite_eq_right hwon]
      split_ifs
      · simp only [runWith_norm, pmf_norm, Prod.map, id_eq]
      · cases inp <;>
          simp only [oprfInputEquiv, oprfOutputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hwf,
            runWith_norm, pmf_norm, Prod.map, id_eq]
    · rw [ite_eq_right (oprfNetCh_ne_partyCh F descDecoder)]
      change ProbOracleComp.runWith oracle _ ext =
        ProbOracleComp.runWith oracle
          ((fun p => ((oprfRealNetPort F descDecoder).reply p.1, p.2)) <$>
            oprfOMStep F outBits a.1
              (.inr ((oprfRealNetPort F descDecoder).queryDecoder.decode req)) st) ext
      rcases hnet : (oprfRealNetPort F descDecoder).queryDecoder.decode req with
        _ | (nq | (⟨i, roQ⟩ | roQ))
      · simp only [oprfOMStep, ite_eq_right hwon, runWith_norm, pmf_norm, Prod.map, id_eq]
      · dsimp only [oprfOMStep]; rw [ite_eq_right hwon]
        cases nq with
        | deliverToServer msg =>
          simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          split_ifs <;> simp only [hwf, runWith_norm, pmf_norm, Prod.map, id_eq]
        | _ =>
          simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            runWith_norm, pmf_norm, Prod.map, id_eq]
      · dsimp only [oprfOMStep]; rw [ite_eq_right hwon]
        split_ifs <;>
          simp only [runWith_norm, pmf_norm, hro_eq, Equiv.symm_apply_apply, Prod.map, id_eq]
      · dsimp only [oprfOMStep]; rw [ite_eq_right hwon]
        simp only [runWith_norm, pmf_norm, hro_eq, Equiv.symm_apply_apply, Prod.map, id_eq]

private def OMGrowthInv (outBits : ℕ → ℕ) (κ k : ℕ) (st : OMRedState) : Prop :=
  st.nextIdx ≤ k ∧
  (∀ x idx w, (x, (idx, w)) ∈ st.h1 → idx < st.nextIdx) ∧
  (∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits κ)

private theorem mem_support_ensureOMH1_len (F : DecodablePrimeOrderGroupFamily) {outBits : ℕ → ℕ}
    {κ k Q : ℕ} (hk : k < Q) {d : F.Desc} {m : List Bool} {st : OMRedState}
    (hst : OMGrowthInv outBits κ k st) {ExtState : Type}
    (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {p : ℕ × List Bool} {nextIdx' : ℕ} {h1' : List (List Bool × (ℕ × List Bool))} {ext' : ExtState}
    (hm : ((p, nextIdx', h1'), ext') ∈
      (ProbOracleComp.runWith oracle (ensureOMH1 F d m st.nextIdx st.h1) ext).support) :
    p.1 ≤ Q ∧ nextIdx' ≤ k + 1 ∧
      (∀ x' idx' w', (x', (idx', w')) ∈ h1' → idx' < nextIdx') ∧
      (encNat nextIdx').length ≤ (encNat st.nextIdx).length + 1 ∧
      (encList (encProd encBits (encProd encNat encBits)) h1').length ≤
        (encList (encProd encBits (encProd encNat encBits)) st.h1).length +
          4 * m.length + 4 * Q + 2 * F.elemLenBound d + 12 := by
  have hni : st.nextIdx ≤ k := hst.1
  simp only [ensureOMH1] at hm
  cases hlu : st.h1.lookup m with
  | some p₀ =>
    supp_cases hm [hlu, runWith_norm, Prod.mk.injEq]
    have hp1 := hst.2.1 m p.1 p.2 (mem_of_lookup_eq_some hlu)
    exact ⟨by omega, Nat.le_succ_of_le hni, hst.2.1, Nat.le_succ _, by omega⟩
  | none =>
    supp_cases hm [hlu, queryOMChallenge, runWith_norm, pmf_norm, Prod.mk.injEq] with
      ⟨⟨w, ext1⟩, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hsucc := length_encNat_succ_le st.nextIdx
    have hniQ : (encNat st.nextIdx).length ≤ Q :=
      (length_encNat_le_self st.nextIdx).trans (by omega)
    have hwl : (List.take (F.elemLenBound d) w).length ≤ F.elemLenBound d := List.length_take_le _ _
    refine ⟨by omega, by omega, fun x' idx' w' hmem => ?_, hsucc, by enc_len⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hst.2.1 x' idx' w' hmem)

private theorem oprfOMROStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (k Q : ℕ) (hk : k < Q)
    (roQ : OPRFROQuery F) (st : OMRedState) (hst : OMGrowthInv outBits inp.secParam k st)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {v : OPRFROValue} {st'' : OMRedState} {ext1 : ExtState}
    (hro : ((v, st''), ext1) ∈
      (ProbOracleComp.runWith oracle (oprfOMROStep F outBits inp roQ st) ext).support) :
    OMGrowthInv outBits inp.secParam (k + 1) st'' ∧
      (encOMRedState st'').length ≤
        (encOMRedState st).length +
          (64 * oprfExecPayloadLen F (.inr (.inr (.inr (.inr roQ)))) +
            32 * Q + 16 * F.elemLenBound inp.groupParameters +
            16 * outBits inp.secParam + 128) := by
  have hinv_same : OMGrowthInv outBits inp.secParam (k + 1) st :=
    ⟨Nat.le_succ_of_le hst.1, hst.2.1, hst.2.2⟩
  cases roQ with
  | hashGroup d' x =>
    simp only [oprfOMROStep] at hro; split_ifs at hro
    · supp_cases hro [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq] with
        ⟨⟨⟨p, nextIdx', h1'⟩, ext2⟩, hm, ⟨_, rfl⟩, rfl⟩
      obtain ⟨_, hni', hh1Inv, hniL, hh1L⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
      exact ⟨⟨hni', hh1Inv, hst.2.2⟩, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨w, ho'⟩, hho, ⟨_, rfl⟩, rfl⟩
      have hhoL := mem_support_stepH1OtherList_len hho
      dsimp only at hhoL
      exact ⟨hinv_same, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
  | hashOut x u =>
    simp only [oprfOMROStep] at hro
    cases hlu : st.h2.lookup (x, u) with
    | some y =>
      supp_cases hro [hlu, runWith_norm, Prod.mk.injEq]
      exact ⟨hinv_same, Nat.le_add_right _ _⟩
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hro
      rcases hro with ⟨⟨⟨p, nextIdx', h1'⟩, ext2⟩, hm, ⟨isDH, ext3⟩, -, hrest⟩
      obtain ⟨hpQ, hni', hh1Inv, hniL, hh1L⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
      have hpL : (encNat p.1).length ≤ Q := (length_encNat_le_self p.1).trans hpQ
      split_ifs at hrest
      · supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with
          ⟨⟨y, tab'⟩, htab, ⟨_, rfl⟩, rfl⟩
        obtain ⟨hyL, htabInv, htabL⟩ := mem_support_stepTableList_len hst.2.2 htab
        dsimp only at hyL htabInv htabL
        have hused := length_encNat_succ_le st.used
        exact ⟨⟨hni', hh1Inv, htabInv⟩,
          by enc_len [encOMRedState_apply, encOneMoreGapDHClaim_apply, oprfExecPayloadLen]⟩
      all_goals
        supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨y, hy, ⟨_, rfl⟩, rfl⟩
        have hyL := mem_support_dyadicSample_length outBits inp.secParam hy
        exact ⟨⟨hni', hh1Inv, hst.2.2⟩,
          by enc_len [encOMRedState_apply, encOneMoreGapDHClaim_apply, oprfExecPayloadLen]⟩

private theorem oprfOMStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (k Q : ℕ) (hk : k < Q)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (st : OMRedState)
    (hst : OMGrowthInv outBits inp.secParam k st) {ExtState : Type}
    (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {x : (OPRFExecSpec F q × OMRedState) × ExtState}
    (hstep : x ∈ (ProbOracleComp.runWith oracle (oprfOMStep F outBits inp q st) ext).support) :
    OMGrowthInv outBits inp.secParam (k + 1) x.1.2 ∧
      (encOMRedState x.1.2).length ≤
        (encOMRedState st).length +
          (64 * oprfExecPayloadLen F q + 32 * Q +
            16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128) := by
  have hinv_same : OMGrowthInv outBits inp.secParam (k + 1) st :=
    ⟨Nat.le_succ_of_le hst.1, hst.2.1, hst.2.2⟩
  simp only [oprfOMStep] at hstep
  split_ifs at hstep
  · supp_cases hstep [runWith_norm]
    exact ⟨hinv_same, Nat.le_add_right _ _⟩
  · rcases q with ⟨i, xq⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
    · dsimp only at hstep
      split_ifs at hstep
      · supp_cases hstep [runWith_norm]
        exact ⟨hinv_same, Nat.le_add_right _ _⟩
      · cases xq with
        | allow =>
          supp_cases hstep [runWith_norm]
          have hsucc := length_encNat_succ_le st.allowed
          exact ⟨hinv_same, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        | serverEval msg =>
          supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm] with
            ⟨⟨⟨p, nextIdx', h1'⟩, ext1⟩, hm, ⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨_, hni', hh1Inv, hniL, hh1L⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
          obtain ⟨_, htabInv, htabL⟩ := mem_support_stepTableList_len hst.2.2 htab
          dsimp only at htabInv htabL
          exact ⟨⟨hni', hh1Inv, htabInv⟩, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        | _ =>
          supp_cases hstep [runWith_norm]
          exact ⟨hinv_same, Nat.le_add_right _ _⟩
    · supp_cases hstep [runWith_norm]
      exact ⟨hinv_same, Nat.le_add_right _ _⟩
    · cases netQ with
      | deliverToServer msg =>
        dsimp only at hstep
        split_ifs at hstep
        · supp_cases hstep [queryOMDHEval, runWith_norm, pmf_norm] with ⟨⟨w, ext1⟩, -, rfl⟩
          have hsucc := length_encNat_succ_le st.serverUsed
          have hwl : (List.take (F.elemLenBound inp.groupParameters) w).length ≤
              F.elemLenBound inp.groupParameters := List.length_take_le _ _
          exact ⟨hinv_same, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        · supp_cases hstep [runWith_norm]
          exact ⟨hinv_same, Nat.le_add_right _ _⟩
      | _ =>
        supp_cases hstep [runWith_norm]
        exact ⟨hinv_same, Nat.le_add_right _ _⟩
    · dsimp only at hstep
      split_ifs at hstep
      · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
          ⟨⟨⟨v, st''⟩, ext1⟩, hro, rfl⟩
        obtain ⟨hinv', hlen'⟩ := oprfOMROStep_state_preserve F outBits inp k Q hk roQ st hst oracle
          ext hro
        exact ⟨hinv', hlen'.trans (by cases roQ <;> simp [oprfExecPayloadLen])⟩
      · supp_cases hstep [runWith_norm]
        exact ⟨hinv_same, Nat.le_add_right _ _⟩
    · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨v, st''⟩, ext1⟩, hro, rfl⟩
      exact oprfOMROStep_state_preserve F outBits inp k Q hk roQ st hst oracle ext hro

/-- Uniform strict oracle-PPT efficiency certificate for `oprfOMGapDHRed` under an absorbed
strict-PPT environment `(absorbAdversary {1} A Z).IsPPT`, PPT auxiliary-input sampler `draw`,
polynomial-time `outBits`, and `OPRFElemBoundedAt` off-group element cap `elemCap`. -/
theorem isOraclePPTOn_oprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary {1} A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw)
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z)) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) (encList encOneMoreGapDHClaim)
      (oprfOMGapDHRed F outBits A Z draw) := by
  let I := oprfExecWire F descDecoder
  let EIn := encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBits
  let prepare : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool → EnvParam := fun a =>
    ⟨a.1.secParam, oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters, a.2⟩
  have hprepare : ComputableInPolyTime prepare EIn encEnvParam := by
    have hkd : ComputableInPolyTime
        (fun a : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
          (a.1.secParam, a.1.groupParameters)) EIn (encProd encUnary F.encDesc) := by fun_prop
    have hcap : ComputableInPolyTime
        (fun a : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
          oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters) EIn encUnary :=
      (computableInPolyTime_oprfReplyCap F outBits elemCap houtBits helemCap).comp hkd
    dsimp only [prepare]; fun_prop
  obtain ⟨cD, dD, hbounds⟩ := hZ'.query_bounds
  let budget : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool → ℕ :=
    fun a => cD * ((encEnvParam (prepare a)).length + 1) ^ dD
  have hbudget : ComputableInPolyTime budget EIn encUnary := by
    have hlen : ComputableInPolyTime (fun a => (encEnvParam (prepare a)).length) EIn encUnary :=
      (ComputableInPolyTime.encoding_length encEnvParam).comp hprepare
    dsimp only [budget]; fun_prop
  obtain ⟨pP, hpP, hpayBound⟩ := polyBounded_oprfReqPayloadLen F descDecoder
  obtain ⟨cP, dP, hcP⟩ := polynomiallyBounded_iff_le.mp hpP
  let growth : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool → ℕ := fun a =>
    64 * (cP * (budget a + 1) ^ dP) + 32 * budget a +
      16 * F.elemLenBound a.1.groupParameters + 16 * outBits a.1.secParam + 128
  have hgrowth : PolyBounded (fun a => (EIn a).length) growth := by
    have hB := F.computableInPolyTime_elemLenBound (by fun_prop :
      ComputableInPolyTime (fun a : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        a.1.groupParameters) EIn F.encDesc)
    have hc : ComputableInPolyTime growth EIn encUnary := by dsimp only [growth]; fun_prop
    simpa only [encUnary_apply, List.length_replicate] using hc.polyBounded_length
  have hsub : IsOraclePPTOn EIn (encProd encBool encOMRedState)
      (fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (omWordHandler F descDecoder outBits a))
          ((absorbAdversary {1} A Z a.1.secParam a.2).lowerWith I
            (oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters))).run {}) :=
    hZ'.run_interpret_preprocess_open_of_budget
      (operationEncoding := encFinite I.Channel) (stateEncoding := encOMRedState)
      hprepare (isOraclePPTOn_omWordHandler F descDecoder outBits houtBits)
      (.const ({} : OMRedState)) hbudget
      (fun a => (hbounds (prepare a)).1) (fun a => (hbounds (prepare a)).2)
      (fun a k st => OMGrowthInv outBits a.1.secParam k st)
      (fun _ => ⟨Nat.zero_le 0, fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩)
      hgrowth
      (fun a k req st hk hreq hinv result hres => by
        obtain ⟨ExtState, oracle, ext, ext', hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        supp_cases hrun [omWordHandler, ProbOracleComp.runWith_map] with
          ⟨⟨⟨rep, st'⟩, ext''⟩, hstep, heq⟩
        have hst' : st' = result.2 := congrArg (fun p => p.1.2) heq; subst hst'
        obtain ⟨hinv', hlen'⟩ := oprfOMStep_state_preserve F outBits a.1 k (budget a) hk
          (I.decodeQuery req.1 req.2) st hinv oracle ext hstep
        have hplen : oprfExecPayloadLen F (I.decodeQuery req.1 req.2) ≤
            cP * (budget a + 1) ^ dP :=
          (oprfExecPayloadLen_decodeQuery_le F descDecoder req.1 req.2).trans
            ((hpayBound req.2).trans ((hcP req.2.length).trans (Nat.mul_le_mul_left cP
              (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dP))))
        exact ⟨hinv', hlen'.trans (by dsimp only [growth]; omega)⟩)
  have hLowered : IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      (encList encOneMoreGapDHClaim)
      (fun inp => do
        let z ← ProbOracleComp.sample (draw inp.secParam)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (omWordHandler F descDecoder outBits (inp, z)))
          ((absorbAdversary {1} A Z inp.secParam z).lowerWith I
            (oprfReplyCap F outBits elemCap inp.secParam inp.groupParameters))).run {}
        return res.2.solved) := by
    realize_ppt
  refine hLowered.congr fun inp ExtState oracle ext => ?_
  dsimp only [oprfOMGapDHRed]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun z hz => ?_
  rw [runWith_run_interpret_lowerWith_eq_of_elemBounded descDecoder outBits elemCap inp.secParam
    inp.groupParameters oracle (oprfOMStep F outBits inp)
    (omWordHandler F descDecoder outBits (inp, z))
    (fun _ _ _ _ => rfl)
    (OMReplyInv F outBits inp.secParam (elemCap inp.secParam inp.groupParameters))
    (fun q st hst hq e _ _ _ hx =>
      (omStep_support_replyFits (hboundCap inp.secParam inp.groupParameters) q st hst hq oracle e
        hx).symm)
    (helem inp.secParam inp.groupParameters z hz) {}
    (omReplyInv_empty F outBits inp.secParam _) ext]

/-! ### Asymptotic `C = {1}` UC security under `OneMoreGapDH` -/

/-- Under `DecodablePrimeOrderGroupFamily.OneMoreGapDH`, `oprfReal` and
`(foprf, compSim oprfSim A)` have negligible sampled distinguishing advantage when `C = {1}`
(corrupted client, honest server), in this library's uniform strict-PPT pull-based programmable-RO
UC word model, assuming every off-group `hashGroup d' x` query satisfies the `OPRFElemBoundedAt`
cap `elemCap`. -/
theorem negligible_sampled_advantage_oprf_corruptClient_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary {1} A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (oprfReal F gen outBits) A {1} Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {1} Z) draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_lowerWith F descDecoder gen outBits elemCap
    A Z draw {1} hgen hdraw houtBits helemCap hZ'
  have hredPPT := isOraclePPTOn_oprfOMGapDHRed F descDecoder outBits elemCap A Z draw
    houtBits helemCap hboundCap hZ' hdraw helem
  have hnegRed : Negligible fun κ =>
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z draw) κ := hOM _ hredPPT
  have hnegErr : Negligible fun κ => (Q κ : ℝ≥0) / 2 ^ κ := hQpoly.negligible_div_two_pow
  exact negligible_of_le (hnegRed.add hnegErr) fun κ =>
    advantage_oprf_sampled_corruptClient_le_oneMoreGapDH F descDecoder gen outBits elemCap A Z draw
      κ (Q κ) (fun d _ => hboundCap κ d) (fun d _ z hz => helem κ d z hz)
      (fun d hd z hz => hQ κ d z hd hz)

end Cslib.Crypto.Protocols.UC.OPRF

end
