/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Computational UC Emulation for Joint-State Multi-Session Dual-Mode DDH Commitment

This module certifies the multi-session DDH distinguisher `jucFixedCRSRun` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Security.lean` as uniform strict
PPT and proves the profile-based computational UC emulation statement `Computational.EmulatesOn`
for `jucCRSProtocol F d m` realizing `(fcom.multiSession (Fin m)).toProtocol` over one shared
`fcrs` instance under DDH (#1212, #8377, #5293; original to this library).

For every strict-PPT adversary `A` over `jucCRSRealNetPort m` and any control port `control`, the
composed simulator `compSim (jucCRSSim F d m) A` is strict PPT over `fcomMultiIdealNetPort m` and
`control` (`compSim_jucCRSSim_isPPT` in `UCJointStateCRS.Certificates`), and the real and ideal
executions are `Computational.Close` across all four static corruption sets `C ⊆ Fin 2`:
`advantage_jucCRS_dummy_le` is negligible by DDH, applied both to the certified distinguisher
`jucFixedCRSRun` (honest committer `0 ∉ C`, with additive term `(2 * m + 5) / 2 ^ κ`) and via
`PrimeOrderGroupFamily.DDH.negligible_inv_order` (corrupt committer `0 ∈ C`).

## Model boundary

Every result here holds in this library's static-corruption, fixed-`m` (`m ≥ 1`, `[NeZero m]`),
single-committer (`0 → 1`), pull-based, uniform strict-PPT word model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020]
is made. The emulation theorems assume only that the group descriptions `d κ` are computable in
polynomial time from the unary security parameter and that `F.DDH (fun n => PMF.pure (d n))` holds.
They assume nothing about the simulator or the distinguisher, and this module gives no strict-PPT
certificate for `jucCRSProtocol` itself.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.isPPT_jucFixedCRSRun`: the multi-session DDH
  distinguisher `jucFixedCRSRun F m C Z draw` is uniform strict PPT for every strict-PPT
  environment `Z` over `fcomMultiPartyPort m` and `jucCRSRealNetPort m` and every strict-PPT
  auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSDummyWitness_of_ddh`: designated computational UC
  witness pairing `dummyAdversary` directly with `jucCRSSim F d m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSWitness_of_ddh`: designated computational UC
  witness pairing any `jucCRSSource`-eligible adversary `A` with `compSim (jucCRSSim F d m) A`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRS_emulatesOn_admissible_of_ddh`:
  `jucCRSProtocol F d m` realizes `(fcom.multiSession (Fin m)).toProtocol` in the sense of
  `Computational.EmulatesOn`, for all four static corruption sets `C ⊆ Fin 2`, under DDH.

## Implementation notes

The strict-PPT certificate of `jucFixedCRSRun` lifts the single-session flat-state step
`CRSCommitmentInternal.flatStep` (`FixedCRSFlat`, `CRSCommitment.Realize`) coordinatewise across
`Fin m → FixedCRSFlat` encoded via `encPi encFixedCRSFlat` and delegates the oracle-run lowering to
`CRSCommitmentInternal.isPPT_ddhFixedMachineRun`. Because every single-session reply fits in
`ddhReplyBound F x` and each activation updates at most one slot `j : Fin m`, the encoded `encPi`
table grows by at most `2 * ddhResources F x req` bits per activation (independent of `m`).

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  and $\mathcal{F}_{\mathrm{com}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal JointStateCRSInternal
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Multi-session flat state, query projections, and lifted activation -/

private abbrev jucExecWire (m : ℕ) [NeZero m] : WordInterface (JucCRSExecSpec m) :=
  WordInterface.exec (fcomMultiPartyPort m) (jucCRSRealNetPort m)

private def jucNetSsid (m : ℕ) [NeZero m] : JucCRSRoutedQ m → Fin m :=
  Sum.elim (fun _ => 0) (Sum.elim JucCRSNetQ.ssid (Sum.elim (fun _ => 0) (fun _ => 0)))

private def dropSsid {m : ℕ} :
    JucCRSRoutedQ m → RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ :=
  Sum.elim (fun p => .inl (p.1, p.2.input))
    (Sum.elim (fun q => .inr (.inl q.query))
      (Sum.elim (fun p => .inr (.inr (.inl p))) (fun _ => .inr (.inr (.inr ())))))

private def dropExecSsid {m : ℕ} : JucCRSExecQ m → CRSExecQ
  | .inl (i, req) => .inl (i, req.input)
  | .inr nq => .inr (dropSsid nq)

private def jucExecSsid (m : ℕ) [NeZero m] : JucCRSExecQ m → Fin m
  | .inl (_, req) => req.ssid
  | .inr nq => jucNetSsid m nq

private def jucFlatOfState {m : ℕ} (st : JucCRSState m) : Fin m → FixedCRSFlat :=
  fun j => FixedCRSFlat.ofState (st j).toPair

private theorem jucFlatOfState_update {m : ℕ} (st : JucCRSState m) (j : Fin m)
    (p : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    jucFlatOfState (Function.update st j (JucCRSSlot.ofPair p)) =
      Function.update (jucFlatOfState st) j (FixedCRSFlat.ofState p) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [jucFlatOfState, JucCRSSlot.toPair, JucCRSSlot.ofPair]
  · simp [jucFlatOfState, Function.update_of_ne hk]

private noncomputable def jucFlatStep (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) {m : ℕ} [NeZero m]
    (q : JucCRSExecQ m) (gs : Fin m → FixedCRSFlat) (r : ℕ) :
    List Bool × (Fin m → FixedCRSFlat) :=
  let j := jucExecSsid m q
  let res := flatStep F desc crs C (dropExecSsid q) (gs j) r
  (res.1, Function.update gs j res.2)

private theorem fcomMultiPartyPort_reply_eq (m : ℕ) [NeZero m] :
    (fcomMultiPartyPort m).reply = fcomPartyPort.reply :=
  rfl

private theorem jucCRSRealNetPort_reply_eq (m : ℕ) [NeZero m] :
    (jucCRSRealNetPort m).reply = crsCommitRealNetPort.reply :=
  rfl

private theorem map_jucFixedCRSStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) {m : ℕ} [NeZero m] (dR : PMF (ZMod (F.order desc)))
    (q : JucCRSExecQ m) (st : JucCRSState m) :
    (jucFixedCRSStepWithPMFs F desc crs C (fun _ => dR) q st).map
        (fun y => ((jucExecWire m).reply q y.1, jucFlatOfState y.2)) =
      dR.map (fun ρ => jucFlatStep F desc crs C q (jucFlatOfState st) ρ.val) := by
  have hlift (j : Fin m) (fq : CRSExecQ) := congrArg
    (PMF.map fun y : List Bool × FixedCRSFlat => (y.1, Function.update (jucFlatOfState st) j y.2))
    (map_fixedCRSStep F desc crs C dR fq (st j).toPair)
  simp only [PMF.map_comp, Function.comp_def, WordInterface.exec, WordInterface.sum,
    WordInterface.net] at hlift
  have hPure (fq : CRSExecQ) (reply : CRSExecSpec fq)
      (hstep : ∀ d, fixedCRSStepWithPMF F desc crs C d fq (st 0).toPair =
        PMF.pure (reply, (st 0).toPair)) :
      PMF.pure ((WordInterface.exec fcomPartyPort crsCommitRealNetPort).reply fq reply,
        jucFlatOfState st) = dR.map fun ρ =>
          let res := flatStep F desc crs C fq (jucFlatOfState st 0) ρ.val
          (res.1, Function.update (jucFlatOfState st) 0 res.2) := by
    refine (PMF.map_const dR _).symm.trans (congrArg dR.map (funext fun ρ => ?_))
    have hm := map_fixedCRSStep F desc crs C (PMF.pure ρ) fq (st 0).toPair
    rw [hstep (PMF.pure ρ), PMF.pure_map, PMF.pure_map] at hm
    have hpt : ((WordInterface.exec fcomPartyPort crsCommitRealNetPort).reply fq reply,
        jucFlatOfState st 0) = flatStep F desc crs C fq (jucFlatOfState st 0) ρ.val := by
      simpa [PMF.pure_apply, jucFlatOfState, eq_comm] using
        congrArg (· (flatStep F desc crs C fq (jucFlatOfState st 0) ρ.val)) hm
    exact hpt ▸ Prod.ext rfl (Function.update_eq_self 0 (jucFlatOfState st)).symm
  simp only [WordInterface.exec, WordInterface.sum, WordInterface.net] at hPure
  rcases q with ⟨i, req⟩ | ⟨⟨i, req⟩ | ⟨j, cq⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩⟩
  all_goals simp only [jucExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
    jucFixedCRSStepWithPMFs, jucFlatStep, jucExecSsid, dropExecSsid, jucNetSsid, dropSsid,
    Sum.elim_inl, Sum.elim_inr, fcomMultiPartyPort_reply_eq, jucCRSRealNetPort_reply_eq]
  · simpa only [PMF.map_comp, Function.comp_def, jucFlatOfState_update, jucFlatOfState] using
      hlift req.ssid (.inl (i, req.input))
  · simpa only [PMF.pure_map] using hPure (.inr (.inl (i, req.input))) (.inl none) fun _ => rfl
  · simpa only [PMF.map_comp, Function.comp_def, jucFlatOfState_update, jucFlatOfState] using
      hlift j (.inr (.inr (.inl cq)))
  · by_cases hi : i ∈ C <;> simpa only [hi, ↓reduceIte, PMF.pure_map] using
      hPure (.inr (.inr (.inr (.inl (i, ()))))) _ fun _ => by simp [fixedCRSStepWithPMF, hi]
  · simpa only [PMF.pure_map] using
      hPure (.inr (.inr (.inr (.inr ())))) (.inr (.inr (.inr _))) fun _ => rfl

/-! ### Polynomial-time computability and size bounds of `jucFlatStep` -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

private theorem computable_jucNetSsid (m : ℕ) [NeZero m] :
    ComputableInPolyTime (jucNetSsid m) (jucCRSRealNetPort m).query (encFinEnum (Fin m)) :=
  ComputableInPolyTime.sumElim (.const 0)
    (ComputableInPolyTime.sumElim (encJucCRSNetQ_ssid_polyTime m .id')
      (ComputableInPolyTime.sumElim (.const 0) (.const 0)))

private theorem computable_partySsid (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => p.2.ssid)
      (fcomMultiPartyPort m).query (encFinEnum (Fin m)) := by
  polytime [fcomMultiPartyPort, WordPort.party, fcomMultiInputPort, subSessionInputPort]

private theorem computable_dropPartySsid (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => (p.1, p.2.input))
      (fcomMultiPartyPort m).query fcomPartyPort.query := by
  polytime [fcomMultiPartyPort, WordPort.party, fcomMultiInputPort, subSessionInputPort]

private theorem computable_dropSsid (m : ℕ) [NeZero m] :
    ComputableInPolyTime (dropSsid (m := m)) (jucCRSRealNetPort m).query
      crsCommitRealNetPort.query := by
  have _ := computable_dropPartySsid m
  have _ := encJucCRSNetQ_query_polyTime m .id'
  polytime [dropSsid, jucCRSRealNetPort, crsCommitRealNetPort, WordPort.sum]

private theorem length_encPi_update_le {Value : Type} {m : ℕ} (enc : Value ↪ List Bool)
    (gs : Fin m → Value) (j : Fin m) (v : Value) {Δ : ℕ}
    (hv : (enc v).length ≤ (enc (gs j)).length + Δ) :
    (encPi enc (Function.update gs j v)).length ≤ (encPi enc gs).length + 2 * Δ := by
  have hlen (f : Fin m → Value) :
      (encPi enc f).length = 2 * (∑ i : Fin m, (enc (f i)).length) + m := by
    rw [encPi_apply, Cslib.Encoding.length_encList, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
    refine congrArg₂ (· + ·) (congrArg (2 * ·) ?_) (Fintype.card_fin m)
    exact Fintype.sum_equiv (Fintype.equivFin (Fin m)).symm
      (fun i : Fin (Fintype.card (Fin m)) => (enc (f ((Fintype.equivFin (Fin m)).symm i))).length)
      (fun i : Fin m => (enc (f i)).length) fun _ => rfl
  rw [hlen, hlen, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => (enc (gs i)).length) (Finset.mem_univ j),
    Function.update_self, Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]]
  omega

private theorem length_jucFlatStep_fst_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) {m : ℕ} [NeZero m] (q : JucCRSExecQ m)
    (gs : Fin m → FixedCRSFlat) (r : ℕ) :
    (jucFlatStep F desc crs C q gs r).1.length ≤
      5 * F.elemLenBound desc + (encNat (F.order desc)).length + 8 :=
  length_flatStep_fst_le F desc crs C (dropExecSsid q) (gs (jucExecSsid m q)) r

private theorem length_enc_jucFlatStep_snd_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) {m : ℕ} [NeZero m] (q : JucCRSExecQ m)
    (gs : Fin m → FixedCRSFlat) (r : ℕ) {K : ℕ}
    (hK : ∀ b, (encCRSCommitMsg (dualModeCommit F desc (clampCRS (F.elemLenBound desc) crs) b
      (r % F.order desc))).length ≤ K) :
    (encPi encFixedCRSFlat (jucFlatStep F desc crs C q gs (r % F.order desc)).2).length ≤
      (encPi encFixedCRSFlat gs).length + 4 * K + 4 * (encNat (F.order desc)).length +
        4 * (encCRSCommitMsg (execCommit (dropExecSsid q))).length + 12 := by
  dsimp only [jucFlatStep]
  have hslot := length_enc_flatStep_snd_le F desc crs C (dropExecSsid q) (gs (jucExecSsid m q)) r hK
  have hup := length_encPi_update_le encFixedCRSFlat gs (jucExecSsid m q)
    (flatStep F desc crs C (dropExecSsid q) (gs (jucExecSsid m q)) (r % F.order desc)).2
    (Δ := 2 * K + 2 * (encNat (F.order desc)).length +
      2 * (encCRSCommitMsg (execCommit (dropExecSsid q))).length + 6) (by omega)
  omega

private theorem length_execCommit_decodeQuery_juc_le (m : ℕ) [NeZero m]
    (c : (jucExecWire m).Channel) (req : List Bool) :
    (encCRSCommitMsg (execCommit (dropExecSsid ((jucExecWire m).decodeQuery c req)))).length ≤
      req.length + 1 := by
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact (by decide : (encCRSCommitMsg ⟨[], []⟩).length ≤ 1).trans (Nat.le_add_left 1 _)
  · dsimp only [jucExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net, dropExecSsid]
    generalize hq : (jucCRSRealNetPort m).queryDecoder.decode req = nq
    rcases nq with _ | ⟨j, _ | _ | cm | _⟩ | _ | _
    case inr.inl.deliverCommit =>
      match req with
      | [] | false :: _ | true :: true :: _ | [true] => cases hq
      | true :: false :: w₁ =>
        have h1 := length_deliverCommit_le_of_decode_crsCommitRealNetPort
          (true :: false :: dropDelimited w₁) cm (congrArg dropSsid hq)
        have h2 := length_undelimit_add_dropDelimited_le w₁
        exact h1.trans (Nat.le_succ_of_le (Nat.add_le_add_right ((Nat.le_add_left _ _).trans h2) 2))
    all_goals simp [dropSsid, execCommit]

/-! ### Strict-PPT certificate for `jucFixedCRSRun` -/

private theorem computable_jucFlatStep (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (C : Finset (Fin 2)) :
    let eH := encHandlerCall (encProd F.encDDHInput encBits)
      (encFinite (jucExecWire m).Channel) (encPi encFixedCRSFlat)
    ComputableInPolyTime
      (fun z : ((F.DDHInput × List Bool) × ((jucExecWire m).Channel × List Bool) ×
          (Fin m → FixedCRSFlat)) × ℕ =>
        jucFlatStep F z.1.1.1.groupParameters (ddhCRS F z.1.1.1) C
          ((jucExecWire m).decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2
          (z.2 % F.order z.1.1.1.groupParameters))
      (encProd eH encNat) (encProd encBits (encPi encFixedCRSFlat)) := by
  intro eH
  let T := ((F.DDHInput × List Bool) × ((jucExecWire m).Channel × List Bool) ×
    (Fin m → FixedCRSFlat)) × ℕ
  let enc := encProd eH encNat
  have hx' : ComputableInPolyTime (fun z : T => z.1.1.1) enc F.encDDHInput := by
    polytime [enc, eH, encHandlerCall]
  have hdesc := F.encDDHInput_groupParameters_polyTime hx'
  have hcrs := computableInPolyTime_ddhCRS F hx'
  have hgs : ComputableInPolyTime (fun z : T => z.1.2.2) enc (encPi encFixedCRSFlat) := by
    polytime [enc, eH, encHandlerCall]
  have hreq : ComputableInPolyTime (fun z : T => z.1.2.1.2) enc encBits := by
    polytime [enc, eH, encHandlerCall]
  have _ := PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc
  have mkOut {idx : T → Fin m} {res : T → List Bool × FixedCRSFlat}
      (hi : ComputableInPolyTime idx enc (encFinEnum (Fin m)))
      (hr : ComputableInPolyTime res enc (encProd encBits encFixedCRSFlat)) :=
    ((ComputableInPolyTime.fst _ _).comp hr).prod
      (ComputableInPolyTime.pi_update' hgs hi ((ComputableInPolyTime.snd _ _).comp hr))
  refine ComputableInPolyTime.finite_cases (tag := fun z : T => z.1.2.1.1)
    (branch := fun c z => jucFlatStep F z.1.1.1.groupParameters (ddhCRS F z.1.1.1) C
      ((jucExecWire m).decodeQuery c z.1.2.1.2) z.1.2.2 (z.2 % F.order z.1.1.1.groupParameters))
    (by polytime [eH, encHandlerCall]) fun c => ?_
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  all_goals dsimp only [jucFlatStep, jucExecSsid, dropExecSsid, jucExecWire, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  · have hq := (fcomMultiPartyPort m).queryDecoder.computableInPolyTime.comp hreq
    have hssid := (computable_partySsid m).comp hq
    exact mkOut hssid (computable_flatStep_inl F C hdesc hcrs
      ((computable_dropPartySsid m).comp hq) (ComputableInPolyTime.pi_apply' hgs hssid)
      (r := fun z : T => z.2 % F.order z.1.1.1.groupParameters)
      (by polytime [enc, eH, encHandlerCall]))
  · have hnq := (jucCRSRealNetPort m).queryDecoder.computableInPolyTime.comp hreq
    have hssid := (computable_jucNetSsid m).comp hnq
    exact mkOut hssid (computable_flatStep_inr F C hdesc hcrs ((computable_dropSsid m).comp hnq)
      (ComputableInPolyTime.pi_apply' hgs hssid)
      (r := fun z : T => z.2 % F.order z.1.1.1.groupParameters))

/-- The multi-session DDH distinguisher `jucFixedCRSRun F m C Z draw` is uniform strict PPT
(#1212, #8377, #5293) for every `m ≥ 1` (`[NeZero m]`), every strict-PPT environment `Z` over
`fcomMultiPartyPort m` and `jucCRSRealNetPort m`, and every strict-PPT auxiliary-input sampler
`draw`. -/
theorem isPPT_jucFixedCRSRun (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR}
    {draw : Computational.Sampler}
    (hZ : Z.IsPPT (fcomMultiPartyPort m) (jucCRSRealNetPort m))
    (hdraw : IsPPTOn encUnary encBits draw) :
    (jucFixedCRSRun F m C Z draw).IsPPT := by
  have hres : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool => 2 * ddhResources F p.1.1 p.2)
      (encProd (encProd F.encDDHInput encBits) encBits) encUnary := by
    have _ := computable_ddhResources F
    fun_prop
  refine isPPT_ddhFixedMachineRun F (fcomMultiPartyPort m) (jucCRSRealNetPort m)
    (encPi encFixedCRSFlat)
    (fun x => jucFixedCRSMachine F x.groupParameters m (ddhCRS F x) x.secParam C)
    (fun _ => jucFlatOfState) (fun _ => JucCRSState.empty m) (jucFlatOfState (JucCRSState.empty m))
    (fun _ => rfl) (fun _ => rfl)
    (fun x q gs r => jucFlatStep F x.groupParameters (ddhCRS F x) C q gs r)
    (fun x req => 2 * ddhResources F x req) hZ hdraw hres (computable_jucFlatStep F m C) ?_
    (fun x q gs _ => length_jucFlatStep_fst_le F x.groupParameters (ddhCRS F x) C q gs _)
    (fun x req => by
      dsimp only [ddhReplyBound, ddhResources]
      omega)
    (fun x c req gs r => by
      have h2 := length_enc_jucFlatStep_snd_le F x.groupParameters (ddhCRS F x) C
        ((jucExecWire m).decodeQuery c req) gs r
        (fun b => length_encCRSCommitMsg_dualModeCommit_ddhCRS_le F x b _)
      have h3 := length_execCommit_decodeQuery_juc_le m c req
      dsimp only [jucExecWire, ddhResources] at h2 h3 ⊢
      omega)
  intro x q (st : JucCRSState m)
  change (Machine.closeEval (((jucFixedCRSMachine F x.groupParameters m (ddhCRS F x) x.secParam
    C).handle q).run st)).map (fun y : JucCRSExecSpec m q × JucCRSState m =>
      ((jucExecWire m).reply q y.1, jucFlatOfState y.2)) = _
  rw [closeEval_jucFixedCRSMachine_eq_stepWithPMFs, map_jucFixedCRSStep, PMF.map_comp]
  simp only [Function.comp_def, ZMod.val_natCast]

/-! ### Computational closeness and `Computational.EmulatesOn` witnesses -/

private theorem jucCRS_close_dummy (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    (hddh : F.DDH (fun n => PMF.pure (d n))) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (hD : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      (jucFixedCRSRun F m C Z draw).IsPPT) :
    Computational.Close (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z)
      (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z) := by
  intro draw hdraw
  have hle := advantage_jucCRS_dummy_le F d m C Z draw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le negligible_zero hle
    · simp only [h0, h1, ↓reduceIte] at hle
      have := hddh.negligible_inv_order
      negligible using hle
  · simp only [h0, ↓reduceIte] at hle
    exact negligible_of_le
      ((hddh _ (hD draw hdraw)).add (negligible_const_div_two_pow (2 * m + 5))) hle

/-- **Designated computational UC witness for the dummy adversary** (original to this library,
#1212, #8377, #5293): pairs the dummy adversary directly with `jucCRSSim F d m`, whose strict-PPT
certificate is `jucCRSSim_isPPT`. With `jucCRSSource_tests_dummy`, it covers every strict-PPT
environment over `fcomMultiPartyPort m` and `jucCRSRealNetPort m` and every corruption set
`C ⊆ Fin 2`. -/
theorem jucCRSDummyWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness (fcomMultiPartyPort m) (jucCRSRealNetPort m)
      (jucCRSSource m (jucCRSRealNetPort m))
      (jucCRSTarget m (JucCRSRoutedQ m) JucCRSRoutedR)
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) (jucCRSSim F d m) :=
  ⟨⟨jucCRSSim_isPPT F m hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C _ hZ =>
    jucCRS_close_dummy F d m hddh C _ fun _ hdraw => isPPT_jucFixedCRSRun F m C hZ.1 hdraw⟩

/-- **Designated computational UC witness for an arbitrary eligible adversary** (original to this
library, #1212, #8377, #5293): pairs any `jucCRSSource`-eligible adversary `A` (any strict-PPT
adversary over `jucCRSRealNetPort m` and `control`) with `compSim (jucCRSSim F d m) A`, whose
strict-PPT certificate is `compSim_jucCRSSim_isPPT`. -/
theorem jucCRSWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    (hA : (jucCRSSource m control).Eligible control A) :
    Computational.Witness (fcomMultiPartyPort m) control (jucCRSSource m control)
      (jucCRSTarget m AdvQ AdvR) (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol A
      (compSim (jucCRSSim F d m) A) :=
  (jucCRSDummyWitness_of_ddh F m hd hddh).of_dummy
    ⟨compSim_jucCRSSim_isPPT F m hd control hA.1, trivial⟩
    (fun C _ hZ =>
      jucCRSSource_tests_dummy m C (hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2))
    (fun _ _ hZ _ => ⟨hZ.1, trivial⟩)

/-- **Computational UC emulation of `fcom.multiSession (Fin m)` by the shared-CRS joint-state
dual-mode DDH commitment, for every `m ≥ 1` and every control port `control`** (original to this
library, #1212, #8377, #5293). Under DDH, `jucCRSProtocol F d m` realizes
`(fcom.multiSession (Fin m)).toProtocol` in the sense of `Computational.EmulatesOn` from
`jucCRSSource m control` to `jucCRSTarget m AdvQ AdvR`.

*Notion.* For every strict-PPT adversary `A` over `jucCRSRealNetPort m` and `control`, the
simulator is `compSim (jucCRSSim F d m) A`, certified strict PPT by `compSim_jucCRSSim_isPPT`. For
each of the four static corruption sets `C ⊆ Fin 2` and every admitted tester `Z` (strict PPT over
`fcomMultiPartyPort m` and `control` satisfying `Computational.AdversaryCap`; all strict-PPT
environments when `A` is `dummyAdversary`), the real and ideal executions are `Computational.Close`.

*Model.* Fixed `m ≥ 1`, single committer `0`, single receiver `1`, one static corruption set `C`
shared across all `m` sessions, one shared `fcrs` instance, selected-slot authenticated channels,
and approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`), in this library's pull-based
uniform strict-PPT word model. No equivalence with ITM UC [Canetti2020] is claimed.

*Hypotheses.* `hd`: `d` is computable in polynomial time from the unary security parameter.
`hddh`: DDH for `fun n => PMF.pure (d n)`, bounding both the honest-committer branch (`0 ∉ C`, via
`jucFixedCRSRun` certified by `isPPT_jucFixedCRSRun`) and the corrupt-committer branch (`C = {0}`,
via `advantage_jucCRS_corruptCommitter_le` and `PrimeOrderGroupFamily.DDH.negligible_inv_order`). -/
theorem jucCRS_emulatesOn_admissible_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn (fcomMultiPartyPort m) control (jucCRSSource m control)
      (jucCRSTarget m AdvQ AdvR) (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨compSim (jucCRSSim F d m) A, jucCRSWitness_of_ddh F m hd control hddh A hA⟩

end Cslib.Crypto.Protocols.UC.JointStateCRS
