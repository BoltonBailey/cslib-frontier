/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.OneMoreGapDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Reduction Certificate and `C = {1}` Sampled Distinguishing-Advantage Step

Intermediate step toward `#8377` and `#11047`: proves only the `Close`-like sampled
distinguishing-advantage half at `C = {1}` for the call-bounded exact-sampling simulator `oprfSim`
under a directly assumed `(absorbAdversary {1} A Z).IsPPT`. Does not prove `oprfSim.IsPPT`,
`oprfReal.IsPPT`, or `Computational.Witness` / `EmulatesOn` (which require replacing exact
`ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ` with dyadic
sampling).

Certifies `oprfOMGapDHRed` (`OneMoreGapDHReduction.lean`) as a uniform strict oracle-PPT
One-More Gap-DH adversary via `isOraclePPTOn_oprfGuardedDrawRun` and
`isOraclePPTOn_oprfExecWordHandler`, and deduces negligible `C = {1}` sampled distinguishing
advantage between `oprfReal` and `(foprf, compSim oprfSim A)` under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isOraclePPTOn_oprfOMGapDHRed`: uniform strict oracle-PPT
  efficiency certificate for `oprfOMGapDHRed`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_corruptClient_of_oneMoreGapDH`:
  `C = {1}` sampled distinguishing-advantage step (toward `#8377` / `#11047`) under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH` (without `oprfSim.IsPPT`, `oprfReal.IsPPT`, or
  `Computational.EmulatesOn`).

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

private theorem isOraclePPTOn_omWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
        (encFinite (oprfExecWire F descDecoder).Channel) encOMRedState)
      (encProd encBits encOMRedState)
      (fun ⟨inp, req, st⟩ =>
        oprfExecWordHandler F descDecoder (fun _ => true)
          (oprfOMStep F outBits) inp req st) := by
  classical
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime (fun a => F.elemLenBound (d a)) enc encUnary := fun hd =>
    F.computableInPolyTime_elemLenBound hd
  have hroBase : IsOraclePPTOn
      (encProd (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encOMRedState)
        (oprfROPort F descDecoder).query)
      (encProd (oprfROPort F descDecoder).reply encOMRedState)
      (fun p => oprfOMROStep F outBits p.1.1 p.2 p.1.2) := by
    refine isOraclePPTOn_of_oprfROQuery_snd descDecoder ?_ ?_ <;>
      (dsimp only [oprfOMROStep]; realize_ppt)
  have _ : ∀ {α : Type} {enc : α ↪ List Bool}
      {inp : α → OneMoreGapDHInput F.toPrimeOrderGroupFamily}
      {roQ : α → OPRFROQuery F} {st : α → OMRedState},
      ComputableInPolyTime inp enc (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) →
      ComputableInPolyTime roQ enc (oprfROPort F descDecoder).query →
      ComputableInPolyTime st enc encOMRedState →
      IsOraclePPTOn enc (encProd (oprfROPort F descDecoder).reply encOMRedState)
        (fun a => oprfOMROStep F outBits (inp a) (roQ a) (st a)) :=
    fun hinp hroQ hst => hroBase.preprocess ((hinp.prod hst).prod hroQ)
  refine isOraclePPTOn_oprfExecWordHandler descDecoder (.const true) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isOraclePPTOn_of_oprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [oprfOMStep, oprfDummyReply]; simp only [Fin.reduceEq, ↓reduceIte]; realize_ppt)
  · dsimp only [oprfOMStep, oprfDummyReply]; simp only [↓reduceIte]; realize_ppt
  · dsimp only [oprfOMStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
  · refine isOraclePPTOn_of_oprfNetQ_snd descDecoder ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [oprfOMStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum])
  · dsimp only [oprfOMStep, oprfDummyReply]
    realize_ppt [oprfRealNetPort, WordPort.sum, WordPort.party]
  · refine IsOraclePPTOn.cond (by fun_prop) ?_ ?_
    · refine isOraclePPTOn_of_oprfROQuery_snd descDecoder ?_ ?_ <;>
        (dsimp only [oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum])
    · realize_ppt [oprfRealNetPort, WordPort.sum]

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
    have hsucc := length_encNat_add_le st.nextIdx 1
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
            (32 * Q + 16 * F.elemLenBound inp.groupParameters +
              16 * outBits inp.secParam + 128)) := by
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
        have hused := length_encNat_add_le st.used 1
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
          (64 * oprfExecPayloadLen F q +
            (32 * Q + 16 * F.elemLenBound inp.groupParameters +
              16 * outBits inp.secParam + 128)) := by
  have hinv_same : OMGrowthInv outBits inp.secParam (k + 1) st :=
    ⟨Nat.le_succ_of_le hst.1, hst.2.1, hst.2.2⟩
  have hsame {r : OPRFExecSpec F q}
      (h : x ∈ (ProbOracleComp.runWith oracle (pure (r, st)) ext).support) :
      OMGrowthInv outBits inp.secParam (k + 1) x.1.2 ∧
        (encOMRedState x.1.2).length ≤ (encOMRedState st).length +
          (64 * oprfExecPayloadLen F q +
            (32 * Q + 16 * F.elemLenBound inp.groupParameters +
              16 * outBits inp.secParam + 128)) := by
    supp_cases h [runWith_norm]
    exact ⟨hinv_same, Nat.le_add_right _ _⟩
  simp only [oprfOMStep] at hstep
  split_ifs at hstep
  · exact hsame hstep
  · rcases q with ⟨i, xq⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
    · dsimp only at hstep
      split_ifs at hstep
      · exact hsame hstep
      · cases xq with
        | allow =>
          supp_cases hstep [runWith_norm]
          have hsucc := length_encNat_add_le st.allowed 1
          exact ⟨hinv_same, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        | serverEval msg =>
          supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm] with
            ⟨⟨⟨p, nextIdx', h1'⟩, ext1⟩, hm, ⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨_, hni', hh1Inv, hniL, hh1L⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
          obtain ⟨_, htabInv, htabL⟩ := mem_support_stepTableList_len hst.2.2 htab
          dsimp only at htabInv htabL
          exact ⟨⟨hni', hh1Inv, htabInv⟩, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        | _ => exact hsame hstep
    · exact hsame hstep
    · cases netQ with
      | deliverToServer msg =>
        dsimp only at hstep
        split_ifs at hstep
        · supp_cases hstep [queryOMDHEval, runWith_norm, pmf_norm] with ⟨⟨w, ext1⟩, -, rfl⟩
          have hsucc := length_encNat_add_le st.serverUsed 1
          have hwl : (List.take (F.elemLenBound inp.groupParameters) w).length ≤
              F.elemLenBound inp.groupParameters := List.length_take_le _ _
          exact ⟨hinv_same, by enc_len [encOMRedState_apply, oprfExecPayloadLen]⟩
        · exact hsame hstep
      | _ => exact hsame hstep
    · dsimp only at hstep
      split_ifs at hstep
      · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
          ⟨⟨⟨v, st''⟩, ext1⟩, hro, rfl⟩
        obtain ⟨hinv', hlen'⟩ := oprfOMROStep_state_preserve F outBits inp k Q hk roQ st hst oracle
          ext hro
        exact ⟨hinv', hlen'.trans (by cases roQ <;> simp [oprfExecPayloadLen])⟩
      · exact hsame hstep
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
  have hbase : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × ℕ =>
        32 * p.2 + 16 * F.elemLenBound p.1.groupParameters + 16 * outBits p.1.secParam + 128)
      (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encUnary) encUnary := by
    have _ := F.computableInPolyTime_elemLenBound (by fun_prop :
      ComputableInPolyTime (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × ℕ =>
        p.1.groupParameters)
        (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encUnary) F.encDesc)
    fun_prop
  refine (isOraclePPTOn_oprfGuardedDrawRun descDecoder outBits elemCap A Z draw {1}
    (encState := encOMRedState) (secParam := OneMoreGapDHInput.secParam)
    (desc := OneMoreGapDHInput.groupParameters) (guard := fun _ => true)
    (step := oprfOMStep F outBits) ({} : OMRedState) (extract := OMRedState.solved) []
    houtBits helemCap hZ' hdraw (by fun_prop) (by fun_prop) (.const true) (by fun_prop)
    (isOraclePPTOn_omWordHandler F descDecoder outBits houtBits)
    (fun inp => OMGrowthInv outBits inp.secParam)
    (fun _ _ => ⟨Nat.zero_le 0, fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩)
    64 (fun inp Q => 32 * Q + 16 * F.elemLenBound inp.groupParameters +
      16 * outBits inp.secParam + 128) hbase
    (fun inp k Q q st _ hk hinv _ oracle ext _ _ _ hx =>
      oprfOMStep_state_preserve F outBits inp k Q hk q st hinv oracle ext hx)
    (fun inp => OMReplyInv F outBits inp.secParam (elemCap inp.secParam inp.groupParameters))
    (fun inp _ => omReplyInv_empty F outBits inp.secParam _)
    (fun inp _ q st hst hq _ oracle ext _ _ _ hx =>
      (omStep_support_replyFits (hboundCap inp.secParam inp.groupParameters) q st hst hq
        oracle ext hx).symm)
    (fun inp z _ hz => helem inp.secParam inp.groupParameters z hz)).of_eq fun _ => rfl

/-! ### `C = {1}` sampled distinguishing-advantage step (toward `#8377` / `#11047`) -/

/-- Sampled distinguishing-advantage step at `C = {1}` (toward `#8377` / `#11047`): proves only
the `Close`-like indistinguishability half between `oprfReal` and `(foprf, compSim oprfSim A)` for
the call-bounded exact-sampling simulator `oprfSim` under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH`, a directly assumed
`(absorbAdversary {1} A Z).IsPPT`, and `OPRFElemBoundedAt` cap `elemCap`. Does not prove
`oprfSim.IsPPT`, `oprfReal.IsPPT`, or `Computational.Witness` / `EmulatesOn` (exact
`ProbComp.uniform` sampling is non-dyadic). -/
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
