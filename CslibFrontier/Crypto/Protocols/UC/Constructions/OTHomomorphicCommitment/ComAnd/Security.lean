/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Invariant
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.SuppCases

/-!
# Committed-AND Soundness and Unconditional UC Realization

Completes the two-hop security proof for `comAndProtocol` realizing `fHComAnd` in the
`fHCom2 (extCap cap)` hybrid model:

* **Hop 2 (`closeTo_mid_ideal`):** bounds the statistical distance between `midMachine` and the
  ideal execution `fHComAnd ∘ comAndSim` by `cap κ * 2⁻¹ ^ κ` via a per-slot soundness budget on
  corrupt-prover challenges (`SoundGood`).
* **Main theorems (`advantage_comAnd_le`, `realizesWithin_comAnd`, `realizes_comAnd`):** combine
  Hop 1 (`eval_exec_real_eq_mid`) and Hop 2 (`closeTo_mid_ideal`) with `comAndSim_polyBounded` to
  establish unconditional statistical UC realization whenever `cap` is polynomially bounded.

## Main results

* `advantage_comAnd_le`: concrete statistical distinguishing advantage `≤ cap κ * 2⁻¹ ^ κ`.
* `realizesWithin_comAnd`: concrete `RealizesWithin` with straight-line simulator overhead
  `compSimPoly (X + 2)`.
* `realizes_comAnd`: unconditional `Realizes (comAndProtocol cap) (fHComAnd cap)` for any
  polynomially bounded capacity `cap`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability
open scoped NNReal ENNReal

/-! ### Hop 2: `midMachine` to ideal execution (`≤ cap κ * 2⁻¹ ^ κ`) -/

private def SoundGood (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : Prop :=
  ∀ s ∈ C, (1 - s) ∉ C → ∀ idD,
    (∀ idA idB, st.1.simVerifier s idD = .verified idA idB ↔
      st.2.andSlots s idD = .verified idA idB) ∧
    (st.1.simVerifier s idD = .aborted ↔ st.2.andSlots s idD = .aborted) ∧
    (∀ idA idB es, st.1.simVerifier s idD = .challenged idA idB es →
      bitsAndHolds (st.2.hcom.bank s).bits idA idB idD = false →
      ∃ r < κ,
        let a := ((st.1.simHCom.bank s).bits idA).getD false
        let b := ((st.1.simHCom.bank s).bits idB).getD false
        let d := ((st.1.simHCom.bank s).bits idD).getD false
        let rBit := ((st.1.simHCom.bank s).bits (andRSlot (cap κ) κ idD r)).getD false
        let uBit := ((st.1.simHCom.bank s).bits (andUSlot (cap κ) κ idD r)).getD false
        let e := es.getD r false
        ((uBit ^^ (e && d)) ^^ ((rBit ^^ (e && a)) && b)) = true)

private theorem soundGood_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    SoundGood cap κ C
      ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
  fun _ _ _ _ => ⟨fun _ _ => by simp [HComAndState.init], by simp [HComAndState.init],
    fun _ _ _ h => by cases h⟩

private theorem soundGood_of_corrupt_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {st st' : ComAndSimState × HComAndState} (hg : SoundGood cap κ C st)
    (hEq : ∀ s ∈ C, (1 - s) ∉ C →
      (st'.1.simHCom.bank s).bits = (st.1.simHCom.bank s).bits ∧
      (st'.2.hcom.bank s).bits = (st.2.hcom.bank s).bits ∧
      st'.1.simVerifier s = st.1.simVerifier s ∧
      st'.2.andSlots s = st.2.andSlots s) :
    SoundGood cap κ C st' := fun s hm hv idD => by
  obtain ⟨h1, h2, h3, h4⟩ := hEq s hm hv
  simpa only [h1, h2, h3, h4] using hg s hm hv idD

private theorem soundGood_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (hg : SoundGood cap κ C (sS, sF)) :
    SoundGood cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) :=
  soundGood_of_corrupt_eq hg fun s hm _ =>
    ⟨syncProofPure_bits_of_corrupt (cap κ) κ sender hm idD sS sF, rfl,
      congrFun (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF) s, rfl⟩

private theorem soundGood_hcomBackdoor_of {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS s1 : ComAndSimState} {sF sF' : HComAndState} {sender : Fin 2} {bq : HComBackdoor}
    (hg : SoundGood cap κ C (sS, sF))
    (hbitsS : ∀ s ∈ C, (s1.simHCom.bank s).bits = (sS.simHCom.bank s).bits)
    (hverS : s1.simVerifier = sS.simVerifier)
    (hbitsF : ∀ s ∈ C, (1 - s) ∉ C → (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits)
    (handF : ∀ s ∈ C, (1 - s) ∉ C → sF'.andSlots s = sF.andSlots s) :
    SoundGood cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, bq⟩).2 }, sF') :=
  soundGood_of_corrupt_eq hg fun s hm hv =>
    ⟨(HCom2State.stepBackdoor_bits _ _ s).trans (hbitsS s hm), hbitsF s hm hv,
      congrFun hverS s, handF s hm hv⟩

private theorem soundGood_setVerifier_terminal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState} {aSt : AndSlotState}
    (hg : SoundGood cap κ C (sS, sF))
    (hver : ∀ a b, vSt = .verified a b ↔ aSt = .verified a b)
    (hab : vSt = .aborted ↔ aSt = .aborted)
    (hchal : ∀ a b es, vSt ≠ .challenged a b es) :
    SoundGood cap κ C (sS.setVerifier sender idD vSt, sF.setAnd sender idD aSt) :=
  fun s hm hv d => by
  rcases eq_or_ne s sender with rfl | e
  · rcases eq_or_ne d idD with rfl | ed
    · simpa [HComAndState.setAnd] using ⟨hver, hab, fun a b es hc _ => (hchal a b es hc).elim⟩
    · simpa [HComAndState.setAnd, ed] using hg s hm hv d
  · simpa [HComAndState.setAnd, e] using hg s hm hv d

private theorem evalVerifyAux_accepted_imp_andHolds {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    (hm : sender ∈ C) (hv : (1 - sender) ∉ C)
    (hvs : sS.simVerifier sender idD = .challenged idA idB es)
    (hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ = .accepted) :
    sF.andHolds sender idA idB idD = true := by
  cases hbh : bitsAndHolds (sF.hcom.bank sender).bits idA idB idD with
  | true => exact hbh
  | false =>
    exfalso
    have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
    obtain ⟨r, hr, hfail⟩ := (hg sender hm hv idD).2.2 idA idB es hvs hbh
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hslot.bits_idA
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hslot.bits_idB
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hslot.bits_idD
    obtain ⟨rBit, hrBit⟩ := Option.isSome_iff_exists.mp (hslot.bits_aux r hr).1
    obtain ⟨uBit, huBit⟩ := Option.isSome_iff_exists.mp (hslot.bits_aux r hr).2
    obtain ⟨t, _, ho1, _, ho2⟩ := (evalVerifyAux_accepted_iff _ _ _ _ _ _ _ _).mp hev r hr
    have ht : t = (rBit ^^ (es.getD r false && a)) := by
      simpa only [xorBits_andLin1 hrBit ha] using ((h sender).corrupt_opened_xor hm _ _ ho1).2
    have hfv : false = ((uBit ^^ (es.getD r false && d)) ^^ (t && b)) := by
      simpa only [xorBits_andLin2 huBit hd hb] using ((h sender).corrupt_opened_xor hm _ _ ho2).2
    dsimp only at ha hb hd hrBit huBit hfail
    simp only [ha, hb, hd, hrBit, huBit, Option.getD_some] at hfail
    simp only [ht, hfail, Bool.false_eq_true] at hfv

private theorem soundGood_corruptCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {id : ℕ} {b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF)) (hi : i ∈ C) :
    SoundGood cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 },
        if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) := by
  have hand : (if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF).andSlots =
      sF.andSlots := by split_ifs <;> rfl
  intro s hm hv idD
  rcases eq_or_ne s i with rfl | es
  · have h0 := h s
    dsimp only at h0
    have hg0 := hg s hm hv idD
    refine ⟨by simpa [hand] using hg0.1, by simpa [hand] using hg0.2.1, fun idA idB es hc hbh => ?_⟩
    have hslot := h0.corrupt_ver_chal hm hv idD idA idB es hc
    have hstep {bS : HComState} {j : ℕ} (hj : (bS.bits j).isSome = true) :
        ((bS.stepSender (.commit id b)).2).bits j = bS.bits j := by
      dsimp only [HComState.stepSender]
      split_ifs with hcond
      · exact Function.update_of_ne (fun eq => by
          rw [eq, Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hcond).2] at hj
          cases hj) _ _
      · rfl
    have hstepS (j : ℕ) (hj : ((sS.simHCom.bank s).bits j).isSome = true) :
        ((sS.simHCom.stepInput s (.commit id b)).2.bank s).bits j = (sS.simHCom.bank s).bits j := by
      simpa [HCom2State.stepInput] using hstep hj
    have hstepF (j : ℕ) (hj : j < cap κ) (hjs : ((sS.simHCom.bank s).bits j).isSome = true) :
        ((if id < cap κ then (sF.stepInput s (.commit id b)).2 else sF).hcom.bank s).bits j =
          (sF.hcom.bank s).bits j := by
      split_ifs
      · simpa [HComAndState.stepInput, HCom2State.stepInput] using
          hstep (bS := sF.hcom.bank s) (h0.corrupt_bits hm j hj ▸ hjs)
      · rfl
    have hbh0 : bitsAndHolds (sF.hcom.bank s).bits idA idB idD = false := by
      dsimp only [bitsAndHolds] at hbh ⊢
      rwa [hstepF _ hslot.idA_lt hslot.bits_idA, hstepF _ hslot.idB_lt hslot.bits_idB,
        hstepF _ hslot.idD_lt hslot.bits_idD] at hbh
    obtain ⟨r, hr, hfail⟩ := hg0.2.2 idA idB es hc hbh0
    refine ⟨r, hr, ?_⟩
    rw [hstepS _ hslot.bits_idA, hstepS _ hslot.bits_idB, hstepS _ hslot.bits_idD,
      hstepS _ (hslot.bits_aux r hr).1, hstepS _ (hslot.bits_aux r hr).2]
    exact hfail
  · have hbS : ((sS.simHCom.stepInput i (.commit id b)).2.bank s).bits =
        (sS.simHCom.bank s).bits := by simp [HCom2State.stepInput, es]
    have hbF : ((if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF).hcom.bank s).bits =
        (sF.hcom.bank s).bits := by
      split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, es]
    simpa only [hbS, hbF, hand] using hg s hm hv idD

private theorem soundGood_sendChallenge_good {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (hg : SoundGood cap κ C (sS, sF)) (hidle : sS.simVerifier sender idD = .idle)
    (hgood : sender ∈ C → (1 - sender) ∉ C →
      bitsAndHolds (sF.hcom.bank sender).bits idA idB idD = false →
      ∃ r < κ,
        let a := ((sS.simHCom.bank sender).bits idA).getD false
        let b := ((sS.simHCom.bank sender).bits idB).getD false
        let d := ((sS.simHCom.bank sender).bits idD).getD false
        let rBit := ((sS.simHCom.bank sender).bits (andRSlot (cap κ) κ idD r)).getD false
        let uBit := ((sS.simHCom.bank sender).bits (andUSlot (cap κ) κ idD r)).getD false
        let e := es.getD r false
        ((uBit ^^ (e && d)) ^^ ((rBit ^^ (e && a)) && b)) = true) :
    SoundGood cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) := by
  intro s hm hv d
  rcases eq_or_ne s sender with rfl | e
  · rcases eq_or_ne d idD with rfl | ed
    · obtain ⟨hver, hab, _⟩ := hg s hm hv d
      refine ⟨fun a b => ?_, ?_, fun a b es' hc hbh => ?_⟩
      · simp only [ComAndSimState.simVerifier_setVerifier, Function.update_self, reduceCtorEq,
          false_iff]
        exact fun h1 => by rw [hidle] at hver; cases (hver a b).mpr h1
      · simp only [ComAndSimState.simVerifier_setVerifier, Function.update_self, reduceCtorEq,
          false_iff]
        exact fun h1 => by rw [hidle] at hab; cases hab.mpr h1
      · simp only [ComAndSimState.simVerifier_setVerifier, Function.update_self,
          VerifierProofState.challenged.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        exact hgood hm hv hbh
    · simpa [ed] using hg s hm hv d
  · simpa [e] using hg s hm hv d

private theorem badChallenge_measure_le {κ : ℕ} {a b d : Bool} (rBit uBit : Fin κ → Bool)
    (hd : d ≠ (a && b)) :
    (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        { eVec : Fin κ → Bool |
          ∀ r : Fin κ, ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false } ≤
      (2 : ℝ≥0∞)⁻¹ ^ κ := by
  let S : Set (Fin κ → Bool) :=
    { eVec | ∀ r : Fin κ, ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false }
  have hsub : S.Subsingleton := fun e₁ h₁ e₂ h₂ => funext fun r =>
    andCheck_sound_unique hd (h₁ r) (h₂ r)
  change (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure S ≤ (2 : ℝ≥0∞)⁻¹ ^ κ
  rcases hsub.eq_empty_or_singleton with h0 | ⟨e₀, h1⟩
  · simp [h0]
  · rw [h1, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

private def remainingCount (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : ℕ :=
  ∑ s : Fin 2, if s ∈ C ∧ (1 - s) ∉ C then
    ((Finset.range (cap κ)).filter fun idD => st.1.simVerifier s idD = .idle).card
  else 0

private theorem remainingCount_le_cap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : remainingCount cap κ C st ≤ cap κ := by
  dsimp only [remainingCount]
  rw [Fin.sum_univ_two]
  have h01 : (1 - (0 : Fin 2)) = 1 := rfl
  have h10 : (1 - (1 : Fin 2)) = 0 := rfl
  rw [h01, h10]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [h0, h1, not_true_eq_false, not_false_eq_true, and_false, false_and, and_self,
      ↓reduceIte, add_zero, zero_add, Nat.zero_le]
  all_goals exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private theorem remainingCount_of_ver_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {st st' : ComAndSimState × HComAndState} (h : st'.1.simVerifier = st.1.simVerifier) :
    remainingCount cap κ C st' = remainingCount cap κ C st := by
  simp only [remainingCount, h]

private theorem remainingCount_setVerifier_challenged {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (hm : sender ∈ C) (hv : (1 - sender) ∉ C) (hD : idD < cap κ)
    (hidle : sS.simVerifier sender idD = .idle) :
    remainingCount cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) + 1 =
      remainingCount cap κ C (sS, sF) := by
  dsimp only [remainingCount, ComAndSimState.setVerifier]
  have hsub : ∀ s : Fin 2, s ≠ sender → ¬(s ∈ C ∧ (1 - s) ∉ C) := fun s hne ⟨hsm, hsv⟩ => by
    fin_cases sender <;> fin_cases s <;> simp_all
  rw [Finset.sum_eq_single sender (fun s _ hne => by simp [hsub s hne])
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single sender (fun s _ hne => by simp [hsub s hne])
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [hm, hv, not_false_eq_true, and_self, ↓reduceIte, Function.update_self]
  have hfilt :
      (Finset.range (cap κ)).filter
          (fun d => Function.update (sS.simVerifier sender) idD (.challenged idA idB es) d =
            .idle) =
        ((Finset.range (cap κ)).filter (fun d => sS.simVerifier sender d = .idle)).erase idD := by
    ext d
    by_cases ed : d = idD <;> simp [ed]
  rw [hfilt, Finset.card_erase_add_one]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hD, hidle⟩

private theorem remainingCount_setVerifier_same {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState}
    (h : sender ∉ C ∨ (1 - sender) ∈ C ∨ (sS.simVerifier sender idD ≠ .idle ∧ vSt ≠ .idle)) :
    remainingCount cap κ C (sS.setVerifier sender idD vSt, sF') =
      remainingCount cap κ C (sS, sF) := by
  dsimp only [remainingCount]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases e : s = sender
  · subst e
    rcases h with hns | hvc | ⟨h1, h2⟩
    · simp [hns]
    · simp [hvc]
    · split_ifs
      · congr 1
        ext d
        simp only [Finset.mem_filter, ComAndSimState.setVerifier, Function.update_self]
        by_cases ed : d = idD <;> simp [ed, h1, h2]
      · rfl
  · simp [ComAndSimState.setVerifier, e]

private theorem queryAnd_eq_of_soundGood {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (hg : SoundGood cap κ C (sS, sF)) {i : Fin 2} (hi : i ∉ C) (idA idB idD : ℕ) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, .queryAnd idA idB idD))).run
        (sS, sF)) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inl (i, .queryAnd idA idB idD))).run (sS, sF)) := by
  rw [closeEval_ideal_inl]
  simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure, HComAndState.stepInput]
  let sender := 1 - i
  have hv : (1 - sender) ∉ C := by rwa [sub_sub_cancel (1 : Fin 2) i]
  have hver : ∀ a b, sS.simVerifier sender idD = .verified a b ↔
      sF.andSlots sender idD = .verified a b := fun a b => by
    by_cases hm : sender ∈ C
    · exact (hg sender hm hv idD).1 a b
    · exact (h sender).honest_ver_eq hm hv idD a b
  have hab : sS.simVerifier sender idD = .aborted ↔ sF.andSlots sender idD = .aborted := by
    by_cases hm : sender ∈ C
    · exact (hg sender hm hv idD).2.1
    · exact ⟨fun h1 => ((h sender).honest_ver_no_abort hm idD h1).elim,
        fun h2 => ((h sender).honest_and_no_abort hm idD h2).elim⟩
  cases hvS : sS.simVerifier sender idD with
  | verified a₁ b₁ =>
    rw [(hver a₁ b₁).mp hvS]
    dsimp only
    split_ifs <;> rfl
  | aborted => rw [hab.mp hvS]
  | idle | challenged _ _ _ =>
    cases hvF : sF.andSlots sender idD with
    | verified a₂ b₂ => exact absurd ((hver a₂ b₂).mpr hvF) (by simp [hvS])
    | aborted => exact absurd (hab.mpr hvF) (by simp [hvS])
    | idle | pending _ _ => rfl

private theorem hop2_step_same {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st : ComAndSimState × HComAndState}
    {k₁ k₂ : ComAndExecSpec q × (ComAndSimState × HComAndState) → PMF α}
    (heq : Machine.closeEval (((midMachine cap κ C).handle q).run st) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st))
    (hk : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
      CloseTo (k₁ (r, st')) (k₂ (r, st'))
        ((remainingCount cap κ C st' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ))
    (hpres : ∀ y ∈ (Machine.closeEval (((midMachine cap κ C).handle q).run st)).support,
      SimInv cap κ C y.2 ∧ SoundGood cap κ C y.2 ∧
        remainingCount cap κ C y.2 ≤ remainingCount cap κ C st) :
    CloseTo ((Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st)).bind k₂)
      ((remainingCount cap κ C st : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  rw [← heq]
  refine CloseTo.bind_right _ fun y hy => ?_
  obtain ⟨hI, hG, hle⟩ := hpres y hy
  exact (hk y.1 y.2 hI hG).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)

private theorem hop2_step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : ComAndExecSpec q}
    {k₁ k₂ : ComAndExecSpec q × (ComAndSimState × HComAndState) → PMF α}
    (hI : SimInv cap κ C st)
    (hmid : Machine.closeEval (((midMachine cap κ C).handle q).run st) = PMF.pure (r, st'))
    (heq : Machine.closeEval (((midMachine cap κ C).handle q).run st) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st))
    (hk : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
      CloseTo (k₁ (r, st')) (k₂ (r, st'))
        ((remainingCount cap κ C st' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ))
    (hG' : SoundGood cap κ C st')
    (hle : remainingCount cap κ C st' ≤ remainingCount cap κ C st) :
    CloseTo ((Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st)).bind k₂)
      ((remainingCount cap κ C st : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) :=
  hop2_step_same heq hk fun y hy => by
    have hI' := simInv_mid_step cap κ C q st hI y hy
    rw [hmid] at hy
    supp_cases hy
    exact ⟨hI', hG', hle⟩

private theorem hop2_step_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {sender : Fin 2} {idA idB idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    {k₁ k₂ :
      ComAndExecSpec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) ×
        (ComAndSimState × HComAndState) → PMF α}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    (hk : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
      CloseTo (k₁ (r, st')) (k₂ (r, st'))
        ((remainingCount cap κ C st' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ)) :
    CloseTo
      ((Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run
          (sS, sF))).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sS, sF))).bind k₂)
      ((remainingCount cap κ C (sS, sF) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  have h1 := congrArg (fun m => PMF.bind m k₁)
    (closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF)
  have h2 := congrArg (fun m => PMF.bind m k₂)
    (closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF)
  refine h1.symm ▸ h2.symm ▸ ?_
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte, PMF.pure_bind]
    exact hk _ (sS, sF) h hg
  · simp only [hv, ↓reduceIte]
    have h1 := simInv_syncProof (sender := sender) (idD := idD) h
    have hg1 := soundGood_syncProof (sender := sender) (idD := idD) hg
    have hrc1 : remainingCount cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) =
        remainingCount cap κ C (sS, sF) :=
      remainingCount_of_ver_eq (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF)
    generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at h1 hg1 hrc1 ⊢
    cases hvs : s1.simVerifier sender idD with
    | challenged _ _ _ =>
      dsimp only
      split_ifs <;> simpa only [PMF.pure_bind, ← hrc1] using hk _ (s1, sF) h1 hg1
    | verified _ _ | aborted =>
      simpa only [PMF.pure_bind, ← hrc1] using hk _ (s1, sF) h1 hg1
    | idle =>
      dsimp only
      cases hcond : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
          !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
          (s1.simHCom.bank sender).comDelivered idB && (s1.simHCom.bank sender).comDelivered idD &&
          evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
      | false =>
        simpa only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, ← hrc1] using
          hk _ (s1, sF) h1 hg1
      | true =>
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, hauth⟩, _⟩, hcA⟩, hcB⟩, hcD⟩, haux⟩
        have hI' (eVec : Fin κ → Bool) := simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs
          hA hB hD (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
        rw [eval_sampleBits, PMF.map_comp, PMF.bind_map, PMF.bind_map]
        by_cases hcor : sender ∈ C ∧ bitsAndHolds (sF.hcom.bank sender).bits idA idB idD = false
        · obtain ⟨hm, hbh⟩ := hcor
          have h1s := h1 sender
          dsimp only at h1s
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h1s.comDel_bits idA hcA)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h1s.comDel_bits idB hcB)
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (h1s.comDel_bits idD hcD)
          have hne_and : d ≠ (a && b) := by
            simpa [bitsAndHolds, (h1s.corrupt_bits hm idA hA).symm.trans ha,
              (h1s.corrupt_bits hm idB hB).symm.trans hb,
              (h1s.corrupt_bits hm idD hD).symm.trans hd] using hbh
          let rBit : Fin κ → Bool := fun r =>
            ((s1.simHCom.bank sender).bits (andRSlot (cap κ) κ idD r.val)).getD false
          let uBit : Fin κ → Bool := fun r =>
            ((s1.simHCom.bank sender).bits (andUSlot (cap κ) κ idD r.val)).getD false
          let bad : Set (Fin κ → Bool) := { eVec |
            ∀ r : Fin κ, ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false }
          have hdrop (eVec : Fin κ → Bool) :
              remainingCount cap κ C
                (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) + 1 =
                remainingCount cap κ C (sS, sF) :=
            hrc1 ▸ remainingCount_setVerifier_challenged hm hv hD hvs
          have hbound :
              ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ +
                (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure bad ≤
              (remainingCount cap κ C (sS, sF) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ :=
            (add_le_add le_rfl (badChallenge_measure_le rBit uBit hne_and)).trans <| by
              have hpos : 1 ≤ remainingCount cap κ C (sS, sF) :=
                (Nat.le_add_left 1 _).trans (hdrop (fun _ => false)).le
              have hcast : ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞) + 1 =
                  (remainingCount cap κ C (sS, sF) : ℝ≥0∞) := by
                exact_mod_cast Nat.sub_add_cancel hpos
              rw [← add_one_mul, hcast]
          intro event
          refine (Probability.PMF.toOuterMeasure_bind_le_add_of_le
            (PMF.uniformOfFintype (Fin κ → Bool)) _ _ event event bad _
            fun eVec _ hnb => ?_).trans <| by
              rw [add_assoc]
              exact add_le_add le_rfl hbound
          have hG' : SoundGood cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) :=
            soundGood_sendChallenge_good hg1 hvs fun _ _ _ => by
              have ⟨⟨r, hr⟩, hfail⟩ : ∃ r : Fin κ,
                  ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) ≠ false := by
                by_contra hall
                push Not at hall
                exact hnb hall
              refine ⟨r, hr, ?_⟩
              simp only [ha, hb, hd, Option.getD_some, List.getD_eq_getElem?_getD,
                List.getElem?_ofFn, hr, ↓reduceDIte]
              exact Bool.eq_true_of_not_eq_false hfail
          have hrc' : remainingCount cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) =
              remainingCount cap κ C (sS, sF) - 1 :=
            Nat.eq_sub_of_add_eq (hdrop eVec)
          simpa only [Function.comp_def, hrc'] using hk _ _ (hI' eVec) hG' event
        · refine CloseTo.bind_right _ fun eVec _ => ?_
          have hG' := soundGood_sendChallenge_good (es := List.ofFn eVec) hg1 hvs
            fun hm _ hbh => (hcor ⟨hm, hbh⟩).elim
          have hle : remainingCount cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) ≤
              remainingCount cap κ C (sS, sF) := by
            by_cases hm : sender ∈ C
            · have := remainingCount_setVerifier_challenged (sF := sF) (es := List.ofFn eVec)
                (idA := idA) (idB := idB) hm hv hD hvs
              omega
            · rw [remainingCount_setVerifier_same (Or.inl hm), hrc1]
          exact (hk _ _ (hI' eVec) hG').mono
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)

private theorem soundGood_rc_of_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {r : α} {st st₀ : ComAndSimState × HComAndState} {y : α × (ComAndSimState × HComAndState)}
    (hy : y ∈ (PMF.pure (r, st)).support) (hg : SoundGood cap κ C st)
    (hrc : remainingCount cap κ C st ≤ remainingCount cap κ C st₀) :
    SoundGood cap κ C y.2 ∧ remainingCount cap κ C y.2 ≤ remainingCount cap κ C st₀ := by
  supp_cases hy
  exact ⟨hg, hrc⟩

private theorem hop2_step_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sender : Fin 2} {idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    {y : RoutedNetR HComAndOutput ComAndFullNetR × (ComAndSimState × HComAndState)}
    (hy : y ∈ (Machine.closeEval
      (((midMachine cap κ C).handle (.inr (.inr (.inl (.finishVerify sender idD))))).run
        (sS, sF))).support) :
    SoundGood cap κ C y.2 ∧ remainingCount cap κ C y.2 ≤ remainingCount cap κ C (sS, sF) := by
  change y ∈ (Machine.closeEval
    (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
      (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF))).support at hy
  rw [closeEval_ideal_finishVerify cap κ C sender idD sS sF] at hy
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte] at hy
    exact soundGood_rc_of_pure hy hg le_rfl
  · simp only [hv, ↓reduceIte] at hy
    cases hvs : sS.simVerifier sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvs] at hy
      exact soundGood_rc_of_pure hy hg le_rfl
    | challenged idA idB es =>
      simp only [hvs] at hy
      cases hab : (sS.simHCom.bank sender).aborted with
      | true =>
        simp only [hab, ↓reduceIte] at hy
        exact soundGood_rc_of_pure hy hg le_rfl
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy
        cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting =>
          simp only [hev] at hy
          exact soundGood_rc_of_pure hy hg le_rfl
        | rejected =>
          simp only [hev] at hy
          supp_cases hy
          by_cases hm : sender ∈ C
          · have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            rw [show (sF.stepBackdoor (.abortAnd sender idD)).2 = sF.setAnd sender idD .aborted by
              simp only [HComAndState.stepBackdoor, show sF.andSlots sender idD = .idle from
                hslot.and_idle]]
            exact ⟨soundGood_setVerifier_terminal hg (by simp) (by simp) (by simp),
              (remainingCount_setVerifier_same (Or.inr (Or.inr ⟨by simp [hvs], by simp⟩))).le⟩
          · exact (evalVerifyAux_ne_rejected idA es
              ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim
        | accepted =>
          simp only [hev] at hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            supp_cases hy
            have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            have hhold := evalVerifyAux_accepted_imp_andHolds h hg hm hv hvs hev
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            rw [show (((sF.stepInput sender (.proveAnd idA idB idD)).2).stepBackdoor
                (.deliverAnd sender idD)).2 = sF.setAnd sender idD (.verified idA idB) by
              dsimp only [HComAndState.stepInput, HComAndState.stepBackdoor]
              rw [hslot.and_idle, hhold]
              simp only [decide_true, Bool.true_and, ↓reduceIte, HComAndState.setAnd, habF,
                Bool.not_false, Function.update_self, Function.update_idem]]
            exact ⟨soundGood_setVerifier_terminal hg (by simp) (by simp) (by simp),
              (remainingCount_setVerifier_same (Or.inr (Or.inr ⟨by simp [hvs], by simp⟩))).le⟩
          · simp only [hm, ↓reduceIte] at hy
            supp_cases hy
            refine ⟨soundGood_of_corrupt_eq hg fun s hms _ => ?_,
              (remainingCount_setVerifier_same (Or.inl hm)).le⟩
            have hne : s ≠ sender := fun e => hm (e ▸ hms)
            refine ⟨rfl, ?_, by simp [ComAndSimState.setVerifier, hne], ?_⟩
            · dsimp only [HComAndState.stepBackdoor]
              split_ifs <;> cases sF.andSlots sender idD <;> rfl
            · dsimp only [HComAndState.stepBackdoor]
              split_ifs <;> cases sF.andSlots sender idD <;> simp [HComAndState.setAnd, hne]

private theorem closeTo_mid_ideal {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ComAndExecSpec α) :
    CloseTo ((midMachine cap κ C).run prog).eval
      ((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).run prog).eval
      ((cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  let R : (ComAndSimState × HComAndState) → (ComAndSimState × HComAndState) → Prop :=
    fun s₁ s₂ => s₁ = s₂ ∧ SimInv cap κ C s₁ ∧ SoundGood cap κ C s₁
  let budget : (ComAndSimState × HComAndState) → ℝ≥0∞ :=
    fun s => (remainingCount cap κ C s : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ
  refine Machine.closeTo_eval_run (midMachine cap κ C)
    (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C) R budget
    ((cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) prog ?_ ?_
  · intro k₁ k₂ hk
    have h1 : (midMachine cap κ C).init.eval.bind k₁ =
        k₁ ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
      (congrArg (fun m => PMF.bind m k₁) (midMachine_init_eval cap κ C)).trans (PMF.pure_bind _ _)
    have h2 : (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init.eval.bind k₂ =
        k₂ ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
      (congrArg (fun m => PMF.bind m k₂) (midMachine_init_eval cap κ C)).trans (PMF.pure_bind _ _)
    exact h1.symm ▸ h2.symm ▸
      (hk _ _ ⟨rfl, simInv_init cap κ C, soundGood_init cap κ C⟩).mono
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (remainingCount_le_cap cap κ C _)) zero_le)
  · intro q st₁ st₂ k₁ k₂ ⟨rfl, hI, hG⟩ hk
    have hk' : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
        CloseTo (k₁ (r, st')) (k₂ (r, st')) (budget st') :=
      fun r st' hI' hG' => hk r st' st' ⟨rfl, hI', hG'⟩
    rcases st₁ with ⟨sS, sF⟩
    rcases q with ⟨i, x⟩ | nq
    · by_cases hqa : ∃ idA idB idD, x = .queryAnd idA idB idD
      · rcases hqa with ⟨idA, idB, idD, rfl⟩
        by_cases hi : i ∈ C
        · exact hop2_step_det hI
            (by simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure]
                rfl)
            (Eq.trans
              (by simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure])
              ((closeEval_ideal_inl cap κ C i _ sS sF).trans (ite_eq_left hi)).symm) hk' hG le_rfl
        · exact hop2_step_det hI
            (by
              simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure]
              rfl)
            (queryAnd_eq_of_soundGood hI hG hi idA idB idD) hk' hG le_rfl
      · have hne : ∀ a b d, x ≠ .queryAnd a b d := fun a b d e => hqa ⟨a, b, d, e⟩
        have hMid := closeEval_mid_inl_of_ne_queryAnd cap κ C i x hne sS sF
        have hEq := hMid.trans (closeEval_ideal_inl cap κ C i x sS sF).symm
        by_cases hi : i ∈ C
        · exact hop2_step_det hI (by rw [hMid, ite_eq_left hi]) hEq hk' hG le_rfl
        · refine hop2_step_det (st' := (sS, (sF.stepInput i x).2)) hI
            (by rw [hMid, ite_eq_right hi]) hEq hk'
            (soundGood_of_corrupt_eq hG fun s hm _ => ?_) le_rfl
          have hne_i : s ≠ i := fun e => hi (e ▸ hm)
          cases x with
          | queryAnd a b d => exact (hne a b d rfl).elim
          | proveAnd _ _ _ =>
            refine ⟨rfl, ?_, rfl, ?_⟩
            · dsimp only [HComAndState.stepInput]
              split_ifs <;> rfl
            · dsimp only [HComAndState.stepInput]
              split_ifs <;> simp [HComAndState.setAnd, hne_i]
          | commit _ _ | openLin _ | queryCommit _ | queryOpen _ =>
            exact ⟨rfl, by simp [HComAndState.stepInput, HCom2State.stepInput, hne_i], rfl, rfl⟩
    · rcases nq with ⟨i, x⟩ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
      · exact hop2_step_det hI
          (closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF (.inl none)
            (by
              rw [comAndSim_handle_inl]
              rfl)) rfl hk' hG le_rfl
      · cases nq with
        | readProof sender idD =>
          refine hop2_step_det hI (closeEval_ideal_readProof cap κ C sender idD sS sF) rfl hk' ?_ ?_
          · split_ifs
            · exact hG
            · exact soundGood_syncProof hG
          · split_ifs
            · exact le_rfl
            · exact (remainingCount_of_ver_eq (syncProofPure_simVerifier ..)).le
        | sendChallenge sender idA idB idD => exact hop2_step_sendChallenge hI hG hk'
        | deliverChallenge sender idD es =>
          refine hop2_step_same rfl hk' fun y hy =>
            ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
          change y ∈ (Machine.closeEval
            (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
              (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sS, sF))).support at hy
          rw [closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF] at hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            exact soundGood_rc_of_pure hy hG le_rfl
          · simp only [hm, ↓reduceIte] at hy
            have hg1 := soundGood_syncProof (sender := sender) (idD := idD) hG
            have hrc1 : remainingCount cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) =
                remainingCount cap κ C (sS, sF) :=
              remainingCount_of_ver_eq (syncProofPure_simVerifier ..)
            generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy hg1 hrc1
            cases hp : s1.simProver sender idD with
            | idle | responded _ _ _ _ =>
              simp only [hp] at hy
              exact soundGood_rc_of_pure hy hg1 hrc1.le
            | committed idA idB =>
              simp only [hp] at hy
              split_ifs at hy with hlen
              · supp_cases hy with ⟨tBits, _, rfl⟩
                exact ⟨soundGood_of_corrupt_eq hg1 fun s hms _ =>
                    ⟨by simp [show s ≠ sender from fun e => hm (e ▸ hms)], rfl, rfl, rfl⟩,
                  (remainingCount_of_ver_eq (st := (s1, sF)) rfl).trans hrc1 |>.le⟩
              · exact soundGood_rc_of_pure hy hg1 hrc1.le
        | finishVerify sender idD =>
          exact hop2_step_same rfl hk' fun y hy =>
            ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, hop2_step_finishVerify hI hG hy⟩
      · have hMid := closeEval_ideal_corruptHCom cap κ C i cmd sS sF
        by_cases hi : i ∈ C
        · simp only [hi, not_true_eq_false, ↓reduceIte] at hMid
          cases cmd with
          | commit id b =>
            exact hop2_step_det hI hMid rfl hk' (soundGood_corruptCommit hI hG hi) le_rfl
          | openLin ids =>
            refine hop2_step_det hI hMid rfl hk' (soundGood_of_corrupt_eq hG fun s _ _ => ?_) le_rfl
            refine ⟨hcom2_stepInput_openLin_bits _ i s ids, ?_, rfl, by split_ifs <;> rfl⟩
            split_ifs
            · exact hcom2_stepInput_openLin_bits _ i s ids
            · rfl
          | queryCommit _ | queryOpen _ => exact hop2_step_det hI hMid rfl hk' hG le_rfl
        · simp only [hi, not_false_eq_true, ↓reduceIte] at hMid
          exact hop2_step_det hI hMid rfl hk' hG le_rfl
      · have hMid := closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF
        have hbd (p : Prop) [Decidable p] (bq' : HCom2Backdoor) (s : Fin 2) :
            ((if p then (sF.stepBackdoor (.hcom bq')).2 else sF).hcom.bank s).bits =
              (sF.hcom.bank s).bits ∧
            (if p then (sF.stepBackdoor (.hcom bq')).2 else sF).andSlots s = sF.andSlots s := by
          by_cases hp : p <;> simp [hp, HComAndState.stepBackdoor, HCom2State.stepBackdoor_bits]
        cases bq with
        | queryCommit id =>
          exact hop2_step_det hI hMid rfl hk'
            (soundGood_hcomBackdoor_of hG (fun _ hm => syncSlotPure_bits_of_corrupt _ _ _ hm ..)
              (syncSlotPure_simVerifier ..) (fun _ _ _ => rfl) (fun _ _ _ => rfl))
            (remainingCount_of_ver_eq (syncSlotPure_simVerifier ..)).le
        | queryOpen ids =>
          exact hop2_step_det hI hMid rfl hk'
            (soundGood_hcomBackdoor_of hG (fun s _ => syncUserOpenPure_bits _ _ _ s ..)
              (syncUserOpenPure_simVerifier ..) (fun _ _ _ => rfl) (fun _ _ _ => rfl))
            (remainingCount_of_ver_eq (syncUserOpenPure_simVerifier ..)).le
        | deliverCommit id =>
          exact hop2_step_det hI hMid rfl hk'
            (soundGood_hcomBackdoor_of hG (fun _ hm => syncSlotPure_bits_of_corrupt _ _ _ hm ..)
              (syncSlotPure_simVerifier ..)
              (fun s _ _ => (hbd _ _ s).1) (fun s _ _ => (hbd _ _ s).2))
            (remainingCount_of_ver_eq (syncSlotPure_simVerifier ..)).le
        | deliverOpen ids =>
          exact hop2_step_det hI hMid rfl hk'
            (soundGood_hcomBackdoor_of hG (fun s _ => syncUserOpenPure_bits _ _ _ s ..)
              (syncUserOpenPure_simVerifier ..)
              (fun s _ _ => (hbd _ _ s).1) (fun s _ _ => (hbd _ _ s).2))
            (remainingCount_of_ver_eq (syncUserOpenPure_simVerifier ..)).le
        | abort =>
          exact hop2_step_det hI hMid rfl hk'
            (soundGood_of_corrupt_eq hG fun s _ _ =>
              ⟨HCom2State.stepBackdoor_bits _ _ s, HCom2State.stepBackdoor_bits _ _ s, rfl, rfl⟩)
            le_rfl


/-! ### Master UC realization theorems -/

/-- Concrete advantage bound against the dummy adversary: for every environment `Z`, static
corruption set `C ⊆ Fin 2`, security parameter `κ`, and auxiliary input `z`, the straight-line
simulator `comAndSim cap` achieves statistical distinguishing advantage at most
`(cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` (zero computational assumptions). -/
theorem advantage_comAnd_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)) (κ : ℕ) (z : List Bool) :
    advantage (comAndProtocol cap) (fHComAnd cap).toProtocol (dummyAdversary 2 _ _)
      (comAndSim cap) C Z κ z ≤ (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hclose : CloseTo
      (exec (comAndProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComAnd cap).toProtocol (comAndSim cap) C Z κ z).eval
      (((cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [exec_dummyAdversary, eval_exec_real_eq_mid]
    have hcast : (((cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) =
        (cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      push_cast
      rfl
    rw [hcast]
    exact closeTo_mid_ideal cap κ C (Z κ z)
  exact ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)

/-- Concrete UC realization of `fHComAnd cap` in the `fHCom2 (extCap cap)` hybrid model with
explicit straight-line black-box simulator overhead `compSimPoly (X + 2)` and statistical error
`cap κ / 2 ^ κ`, independent of adversary and environment call budgets. -/
theorem realizesWithin_comAnd (cap : ℕ → ℕ) :
    RealizesWithin (comAndProtocol cap) (fHComAnd cap)
      (compSimPoly (Polynomial.X + 2))
      (fun _ _ κ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hdummy : EmulatesDummyWithin (comAndProtocol cap) (fHComAnd cap).toProtocol
      (Polynomial.X + 2) (fun _ κ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
    ⟨comAndSim cap, comAndSim_polyBounded cap,
      fun C Z _ _ κ z => advantage_comAnd_le cap C Z κ z⟩
  exact hdummy.emulatesWithin

/-- Unconditional statistical UC realization of `fHComAnd cap` in the `fHCom2 (extCap cap)` hybrid
model whenever the slot capacity `cap` is polynomially bounded (`PolynomiallyBounded cap`), with
zero computational assumptions.

*Source.* Parallel-repeated unconditional zero-knowledge committed-AND proof in the UC
`fHCom2`-hybrid model ([Canetti2020], Section 4; [CanettiFischlin2001], Figure 2), specialized to
this library's call-bounded static-corruption statistical UC framework (`UC.Realizes`). -/
theorem realizes_comAnd {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (comAndProtocol cap) (fHComAnd cap) :=
  (realizesWithin_comAnd cap).emulates fun _ _ => by
    simpa only [inv_pow] using hcap.negligible_mul_inv_two_pow


/-! #### Concrete boundary examples -/

/-- Valid committed-AND proof completeness at concrete capacity `4`, security parameter `2`, and
inputs `a = true, b = true`. -/
private example :
    (exec (comAndProtocol (fun _ => 4)) (dummyAdversary 2 _ _) ∅
      (comAndHonestEnv (fun _ => 4) 0 0 1 2 true true) 2 []).eval = PMF.pure true :=
  eval_exec_comAndHonestEnv (fun _ => 4) 0 true true 2 []
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Cheating-prover rejection witness: when the second linear opening `v_0` evaluates to `true`
(as forced on at least one challenge bit whenever `d ≠ a && b`), `evalVerifyAux` returns
`.rejected`. -/
private example :
    let l1 := andLin1 4 1 2 0 0 true
    let l2 := andLin2 4 1 2 1 0 true false
    let bank : HComState :=
      { cap := extCap (fun _ => 4) 1
        opened := Function.update (Function.update (fun _ => none) l1 (some false)) l2 (some true)
        openDelivered := Function.update (Function.update (fun _ => false) l1 true) l2 true }
    evalVerifyAux bank 4 1 2 0 1 [true] 1 = .rejected := by
  decide

/-- Abort boundary on `fHComAnd`: after sender `0` aborts, `deliverAnd 0 2` leaves slot `2`
pending and receiver `1`'s `queryAnd 0 1 2` returns `some .aborted`. -/
private example :
    let s1 := (HComAndState.stepInput 0 (.commit 0 true) (HComAndState.init 4)).2
    let s2 := (HComAndState.stepInput 0 (.commit 1 true) s1).2
    let s3 := (HComAndState.stepInput 0 (.commit 2 true) s2).2
    let s4 := (HComAndState.stepInput 0 (.proveAnd 0 1 2) s3).2
    let s5 := (HComAndState.stepBackdoor (.hcom ⟨0, .abort⟩) s4).2
    let s6 := (HComAndState.stepBackdoor (.deliverAnd 0 2) s5).2
    s6.andSlots 0 2 = .pending 0 1 ∧
      (HComAndState.stepInput 1 (.queryAnd 0 1 2) s6).1 = some .aborted := by
  simp [HComAndState.init, HCom2State.init, HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepSender, HComAndState.andHolds, bitsAndHolds, HComAndState.setAnd,
    HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]


end Cslib.Crypto.Protocols.UC
