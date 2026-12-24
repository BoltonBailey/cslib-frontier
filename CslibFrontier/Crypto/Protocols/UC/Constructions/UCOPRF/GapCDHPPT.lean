/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Reduction Certificate and `C = ∅` Sampled Distinguishing-Advantage Step

Intermediate step toward `#8377` and `#11047`: proves only the `Close`-like sampled
distinguishing-advantage half at `C = ∅` for the call-bounded exact-sampling simulator `oprfSim`
under a directly assumed `(absorbAdversary ∅ A Z).IsPPT`. Does not prove `oprfSim.IsPPT`,
`oprfReal.IsPPT`, or `Computational.Witness` / `EmulatesOn` (which require replacing exact
`ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ` with dyadic
sampling).

Certifies `oprfGapCDHRed` (`GapCDHReduction.lean`) as a uniform strict oracle-PPT Gap-CDH
adversary via `isOraclePPTOn_oprfGuardedDrawRun` and `isOraclePPTOn_oprfExecWordHandler`, and
deduces negligible `C = ∅` sampled distinguishing advantage between `oprfReal` and
`(foprf, compSim oprfSim A)` under `DecodablePrimeOrderGroupFamily.GapCDH`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isOraclePPTOn_oprfGapCDHRed`: uniform strict oracle-PPT
  efficiency certificate for `oprfGapCDHRed`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_empty_of_gapCDH`: `C = ∅`
  sampled distinguishing-advantage step (toward `#8377` / `#11047`) under
  `DecodablePrimeOrderGroupFamily.GapCDH` (without `oprfSim.IsPPT`, `oprfReal.IsPPT`, or
  `Computational.EmulatesOn`).

Original formalization for this library's local pull-based programmable-RO UC word model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Strict oracle-PPT certificate for `oprfGapCDHRed` -/

private enc_structure encGapRedState : GapRedState where
  allowed : encNat,
  serverUsed : encNat,
  pending : (encOption (encProd encBits encNat)),
  resp : (encOption encBits),
  ready : (encOption encNat),
  h1 : (encList (encProd encBits encNat)),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  solution : (encOption encBits),
  table : (encList (encProd encBits encNat))

@[local fun_prop]
private theorem isPPTOn_ensureGapH1 (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc} {x : α → List Bool}
    {h1 : α → List (List Bool × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits)
    (hh1 : ComputableInPolyTime h1 enc (encList (encProd encBits encNat))) :
    IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
      (fun a => ensureGapH1 F (κ a) (d a) (x a) (h1 a)) := by
  unfold ensureGapH1
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd
  realize_ppt

private theorem isOraclePPTOn_gapWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encGapCDHInput F.toPrimeOrderGroupFamily)
        (encFinite (oprfExecWire F descDecoder).Channel) encGapRedState)
      (encProd encBits encGapRedState)
      (fun ⟨inp, req, st⟩ =>
        oprfExecWordHandler F descDecoder
          (fun inp => F.isElem (inp.groupParameters, inp.leftPublic) &&
            F.isElem (inp.groupParameters, inp.rightPublic))
          (oprfGapStep F outBits) inp req st) := by
  classical
  have _ := @computableInPolyTime_powMod
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc},
      ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d enc F.encDesc →
      IsPPTOn enc encNat (fun a => F.toPrimeOrderGroupFamily.sampleNonzeroExp (κ a) (d a)) :=
    fun hκ hd => F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd
  refine isOraclePPTOn_oprfExecWordHandler descDecoder (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isOraclePPTOn_of_oprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [oprfGapStep, oprfDummyReply]; simp only [↓reduceIte]; realize_ppt)
  · refine isOraclePPTOn_of_oprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [oprfGapStep, oprfDummyReply]; simp only [Fin.reduceEq, ↓reduceIte]; realize_ppt)
  · dsimp only [oprfGapStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
  · refine isOraclePPTOn_of_oprfNetQ_snd descDecoder ?_ ?_ ?_ ?_ ?_
    · dsimp only [oprfGapStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
    · dsimp only [oprfGapStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
    · dsimp only [oprfGapStep, oprfDummyReply, allowDeliverToServer]
      simp only [Finset.notMem_empty, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
      realize_ppt [oprfRealNetPort, WordPort.sum]
    · dsimp only [oprfGapStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
    · dsimp only [oprfGapStep, oprfDummyReply, allowDeliverToClient]
      simp only [Finset.notMem_empty, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
      realize_ppt [oprfRealNetPort, WordPort.sum]
  · dsimp only [oprfGapStep, oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum]
  · dsimp only [oprfGapStep]
    refine IsOraclePPTOn.cond (by fun_prop) ?_ ?_
    · refine isOraclePPTOn_of_oprfROQuery_snd descDecoder ?_ ?_ <;>
        (dsimp only [oprfDummyReply]; realize_ppt [oprfRealNetPort, WordPort.sum])
    · refine IsOraclePPTOn.bind (Operation := Unit)
        (middle := encProd (oprfROPort F descDecoder).reply encGapRedState)
        (second := fun x : OPRFROValue × GapRedState =>
          pure (Sum.inr (Sum.inr (Sum.inr x.1)), x.2)) ?_
        (by realize_ppt [oprfRealNetPort, WordPort.sum])
      refine isOraclePPTOn_of_oprfROQuery_snd descDecoder ?_ ?_ <;>
        (dsimp only [oprfGapROStep]; realize_ppt)

private theorem mem_support_ensureGapH1_len (F : DecodablePrimeOrderGroupFamily) {κ : ℕ}
    {d : F.Desc} {m : List Bool} {h1 : List (List Bool × ℕ)} {r : ℕ} {h1' : List (List Bool × ℕ)}
    (hm : (r, h1') ∈ (ensureGapH1 F κ d m h1).eval.support) :
    (encList (encProd encBits encNat) h1').length ≤
      (encList (encProd encBits encNat) h1).length +
        4 * m.length + 2 * (encNat (F.order d)).length + 8 := by
  simp only [ensureGapH1] at hm
  cases hlu : h1.lookup m with
  | some r₀ => supp_cases hm [hlu]; omega
  | none =>
    supp_cases hm [hlu] with ⟨r₀, hr₀, rfl, rfl⟩
    have hrl : (encNat r).length ≤ (encNat (F.order d)).length :=
      length_encNat_mono (Nat.le_of_lt
        (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr₀).2)
    enc_len

private theorem oprfGapROStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : GapRedState)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {v : OPRFROValue} {st' : GapRedState} {ext' : ExtState}
    (hro : ((v, st'), ext') ∈
      (ProbOracleComp.runWith oracle (oprfGapROStep F outBits inp roQ st) ext).support) :
    st'.table = st.table ∧
      (encGapRedState st').length ≤
        (encGapRedState st).length +
          (32 * oprfExecPayloadLen F (.inr (.inr (.inr (.inr roQ)))) +
            (16 * (encNat (F.order inp.groupParameters)).length +
              16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128)) := by
  cases roQ with
  | hashGroup d' x =>
    simp only [oprfGapROStep] at hro; split_ifs at hro
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨r, h1'⟩, hr, ⟨_, rfl⟩, rfl⟩
      have hh1 := mem_support_ensureGapH1_len F hr
      exact ⟨rfl, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨w, ho'⟩, hho, ⟨_, rfl⟩, rfl⟩
      have hhoL := mem_support_stepH1OtherList_len hho
      dsimp only at hhoL
      exact ⟨rfl, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
  | hashOut x w =>
    simp only [oprfGapROStep] at hro
    cases hlu : st.h2.lookup (x, w) with
    | some y =>
      supp_cases hro [hlu, runWith_norm, Prod.mk.injEq]
      exact ⟨rfl, Nat.le_add_right _ _⟩
    | none =>
      supp_cases hro [hlu, runWith_norm, pmf_norm, Prod.mk.injEq] with
        ⟨⟨r, h1'⟩, hr, ⟨isDH, ext3⟩, -, y, hy, ⟨_, rfl⟩, rfl⟩
      have hh1 := mem_support_ensureGapH1_len F hr
      have hyl := mem_support_dyadicSample_length outBits inp.secParam hy
      have hsolL : (encOption encBits (if isDH && F.isElem (inp.groupParameters, w) then
            some (F.smul (inp.groupParameters,
              powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2), w))
            else none)).length ≤ F.elemLenBound inp.groupParameters + 4 := by
        by_cases hcond : (isDH && F.isElem (inp.groupParameters, w)) = true
        · simp only [hcond, ↓reduceIte]
          have hwl := length_smul_le_elemLenBound_of_isElem F
            (a := powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2))
            ((Bool.and_eq_true _ _).mp hcond).2
          enc_len
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; enc_len
      exact ⟨rfl, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩

private theorem oprfGapStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (hlr : F.isElem (inp.groupParameters, inp.leftPublic) = true ∧
      F.isElem (inp.groupParameters, inp.rightPublic) = true)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : GapRedState)
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {x : (OPRFExecSpec F q × GapRedState) × ExtState}
    (hstep : x ∈ (ProbOracleComp.runWith oracle (oprfGapStep F outBits inp q st) ext).support) :
    (∀ x' y', (x', y') ∈ x.1.2.table → (encNat y').length ≤ outBits inp.secParam) ∧
      (encGapRedState x.1.2).length ≤
        (encGapRedState st).length +
          (32 * oprfExecPayloadLen F q +
            (16 * (encNat (F.order inp.groupParameters)).length +
              16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128)) := by
  have hsame {r : OPRFExecSpec F q}
      (h : x ∈ (ProbOracleComp.runWith oracle (pure (r, st)) ext).support) :
      (∀ x' y', (x', y') ∈ x.1.2.table → (encNat y').length ≤ outBits inp.secParam) ∧
        (encGapRedState x.1.2).length ≤ (encGapRedState st).length +
          (32 * oprfExecPayloadLen F q +
            (16 * (encNat (F.order inp.groupParameters)).length +
              16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128)) := by
    supp_cases h [runWith_norm]
    exact ⟨hst, Nat.le_add_right _ _⟩
  simp only [oprfGapStep] at hstep
  split_ifs at hstep
  · exact hsame hstep
  · rcases q with ⟨i, xq⟩ | (_ | (netQ | (_ | roQ))) <;> try exact hsame hstep
    · dsimp only at hstep
      split_ifs at hstep
      · cases xq <;> try exact hsame hstep
        · supp_cases hstep [runWith_norm, pmf_norm] with ⟨⟨r, h1'⟩, hr, ⟨y, tab'⟩, htab, rfl⟩
          have hh1 := mem_support_ensureGapH1_len F hr
          obtain ⟨_, htabInv, htabL⟩ := mem_support_stepTableList_len hst htab
          dsimp only at htabInv htabL
          exact ⟨htabInv, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
        · supp_cases hstep [runWith_norm]
          have hsucc := length_encNat_add_le st.allowed 1
          exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
      · cases xq <;> try exact hsame hstep
        cases hp : st.pending <;> simp only [hp] at hstep <;> try exact hsame hstep
        supp_cases hstep [runWith_norm, pmf_norm] with ⟨⟨r, h1'⟩, hr, rSim, hrSim, rfl⟩
        have hh1 := mem_support_ensureGapH1_len F hr
        have hrSimL : (encNat rSim).length ≤ (encNat (F.order inp.groupParameters)).length :=
          length_encNat_mono (Nat.le_of_lt
            (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp inp.secParam
              inp.groupParameters hrSim).2)
        exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen, hp]⟩
    · cases netQ <;> try exact hsame hstep
      · rcases hp : st.pending with _ | p <;> simp only [hp] at hstep <;> try exact hsame hstep
        split_ifs at hstep <;> try exact hsame hstep
        supp_cases hstep [runWith_norm]
        have hsucc := length_encNat_add_le st.serverUsed 1
        have hrl := length_smul_le_elemLenBound_of_isElem F (a := p.2) hlr.2
        exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen, hp]⟩
      · rcases hp : st.pending with _ | p <;> simp only [hp] at hstep <;> try exact hsame hstep
        split_ifs at hstep <;> try exact hsame hstep
        supp_cases hstep [runWith_norm, pmf_norm] with ⟨⟨y, tab'⟩, htab, rfl⟩
        obtain ⟨hy, htabInv, htabL⟩ := mem_support_stepTableList_len hst htab
        dsimp only at hy htabInv htabL
        have hpend : 2 * p.1.length ≤ (encOption (encProd encBits encNat) st.pending).length := by
          rw [hp]
          enc_len
        exact ⟨htabInv, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
    · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
        ⟨⟨⟨v, st''⟩, ext1⟩, hro, rfl⟩
      obtain ⟨htab, hlen⟩ := oprfGapROStep_state_preserve F outBits inp roQ st oracle ext hro
      exact ⟨htab ▸ hst, hlen⟩

/-- Uniform strict oracle-PPT efficiency certificate for `oprfGapCDHRed` under an absorbed
strict-PPT environment `(absorbAdversary ∅ A Z).IsPPT`, PPT auxiliary-input sampler `draw`,
polynomial-time `outBits`, and `OPRFElemBoundedAt` off-group element cap `elemCap`. -/
theorem isOraclePPTOn_oprfGapCDHRed (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw)
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z)) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (oprfGapCDHRed F outBits A Z draw) := by
  let guard (inp : GapCDHInput F.toPrimeOrderGroupFamily) : Bool :=
    F.isElem (inp.groupParameters, inp.leftPublic) &&
      F.isElem (inp.groupParameters, inp.rightPublic)
  have hbase : ComputableInPolyTime
      (fun p : GapCDHInput F.toPrimeOrderGroupFamily × ℕ =>
        16 * (encNat (F.order p.1.groupParameters)).length +
          16 * F.elemLenBound p.1.groupParameters + 16 * outBits p.1.secParam + 128)
      (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encUnary) encUnary := by
    have hd : ComputableInPolyTime
        (fun p : GapCDHInput F.toPrimeOrderGroupFamily × ℕ => p.1.groupParameters)
        (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encUnary) F.encDesc := by fun_prop
    have _ := (ComputableInPolyTime.encoding_length encNat).comp
      (F.computableInPolyTime_order.comp hd)
    have _ := F.computableInPolyTime_elemLenBound hd
    fun_prop
  have hcore := isOraclePPTOn_oprfGuardedDrawRun descDecoder outBits elemCap A Z draw ∅
    (encState := encGapRedState) (secParam := GapCDHInput.secParam)
    (desc := GapCDHInput.groupParameters) (guard := guard)
    (step := oprfGapStep F outBits) ({} : GapRedState) (extract := fun st => st.solution.getD [])
    ([] : List Bool) houtBits helemCap hZ' hdraw (by fun_prop) (by fun_prop)
    (by dsimp only [guard]; fun_prop) (by fun_prop)
    (isOraclePPTOn_gapWordHandler F descDecoder outBits houtBits)
    (fun inp _ st => ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    (fun _ _ _ _ h => by simp at h)
    32 (fun inp _ => 16 * (encNat (F.order inp.groupParameters)).length +
      16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128) hbase
    (fun inp _ _ q st hg _ hst _ oracle ext _ _ _ hx =>
      oprfGapStep_state_preserve F outBits inp (Bool.and_eq_true _ _ |>.mp hg) q st hst
        oracle ext hx)
    (fun inp => GapReplyInv F outBits inp.secParam (elemCap inp.secParam inp.groupParameters))
    (fun inp _ => gapReplyInv_empty F outBits inp.secParam _)
    (fun inp hg q st hst hq _ oracle ext _ _ _ hx =>
      let ⟨hl, hr⟩ := (Bool.and_eq_true _ _).mp hg
      gapStep_support_replyFits (hboundCap inp.secParam inp.groupParameters) hl hr q st hst hq
        oracle ext hx)
    (fun inp z _ hz => helem inp.secParam inp.groupParameters z hz)
  have hzero : ComputableInPolyTime
      (fun inp : GapCDHInput F.toPrimeOrderGroupFamily => F.encode inp.groupParameters 0)
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBits :=
    computableInPolyTime_encode_zero F (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun inp : GapCDHInput F.toPrimeOrderGroupFamily =>
        guard inp && (inp.leftPublic == F.encode inp.groupParameters 0))
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBool := by
    dsimp only [guard]; fun_prop
  refine (IsOraclePPTOn.cond hcond
    (hzero.isOraclePPTOn (Operation := Unit)) hcore).of_eq fun inp => by
    dsimp only [oprfGapCDHRed, guard]
    split_ifs <;> simp_all

/-! ### `C = ∅` sampled distinguishing-advantage step (toward `#8377` / `#11047`) -/

/-- Sampled distinguishing-advantage step at `C = ∅` (toward `#8377` / `#11047`): proves only
the `Close`-like indistinguishability half between `oprfReal` and `(foprf, compSim oprfSim A)` for
the call-bounded exact-sampling simulator `oprfSim` under
`DecodablePrimeOrderGroupFamily.GapCDH`, a directly assumed `(absorbAdversary ∅ A Z).IsPPT`, and
`OPRFElemBoundedAt` cap `elemCap`. Does not prove `oprfSim.IsPPT`, `oprfReal.IsPPT`, or
`Computational.Witness` / `EmulatesOn` (exact `ProbComp.uniform` sampling is non-dyadic). -/
theorem negligible_sampled_advantage_oprf_empty_of_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hgap : F.GapCDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (oprfReal F gen outBits) A ∅ Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) ∅ Z) draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_lowerWith F descDecoder gen outBits elemCap
    A Z draw ∅ hgen hdraw houtBits helemCap hZ'
  have hredPPT := isOraclePPTOn_oprfGapCDHRed F descDecoder outBits elemCap A Z draw
    houtBits helemCap hboundCap hZ' hdraw helem
  have hnegRed : Negligible fun κ =>
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z draw) κ) := hgap _ hredPPT
  have hnegErr : Negligible fun κ => (2 * Q κ : ℝ≥0) / 2 ^ κ := by
    have h2Q : PolynomiallyBounded (fun κ => 2 * Q κ) := by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2Q.negligible_div_two_pow
  exact negligible_of_le (hnegRed.add hnegErr) fun κ =>
    advantage_oprf_sampled_empty_le_gapCDH F descDecoder gen outBits elemCap A Z draw κ (Q κ)
      (fun d _ => hboundCap κ d) (fun d _ z hz => helem κ d z hz) (fun d hd z hz => hQ κ d z hd hz)

end Cslib.Crypto.Protocols.UC.OPRF

end
