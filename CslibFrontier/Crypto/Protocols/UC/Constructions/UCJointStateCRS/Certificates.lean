/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Ports
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates and Profiles for the Joint-State CRS Commitment Simulator

This module certifies the unified dummy-adversary simulator `jucCRSSim F d m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/SimCore.lean` in the uniform
strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#1212, #8377, #5293), and
declares the real and ideal `Computational.Profile`s setting up UC emulation.

On every activation entry and exit, `jucCRSSim` applies `sanitizeJucCRSSimState` (reducing stored
exponents modulo `F.order`, clamping the shared words and stored `simCommit` message words to
`F.elemLenBound`, and dropping any oversized `recState` `.committed (some c)` payload to
`.committed none`).
Combined with `encJucCRSSimState` (`encPi` over `Fin m`, no `Decoder.finite` truncation), every
exported reply and post-activation state fits a fixed polynomial bound in `PPTParam 2`, so
`jucCRSSim` composes with any strict-PPT adversary with no extra admissibility condition.

## Model boundary

All results hold in this library's static-corruption, fixed-`m` (`m ≥ 1`, `[NeZero m]`),
single-committer (`0 → 1`), pull-based, uniform strict-PPT word model; no equivalence with ITM UC
[Canetti2020] is claimed. The only assumption on the setup is that `d : ℕ → F.Desc` is computable
in polynomial time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSource`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSTarget`: real-world (`withAdversaryCap`) and
  ideal-world `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSim_isPPT`: `jucCRSSim F d m` is uniform strict
  PPT over `fcomMultiIdealNetPort m` and `jucCRSRealNetPort m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.compSim_jucCRSSim_isPPT`: composing `jucCRSSim F d m`
  with any strict-PPT real adversary `A` yields a strict-PPT ideal adversary `compSim`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSource_tests_dummy`: dummy-adversary eligibility
  and unrestricted strict-PPT tester admission under `jucCRSSource`.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal Cslib.Probability
  Turing.MultiTapeTM

/-! ### Sanitized state length and reply bounds -/

private theorem length_encJucCRSSimSlot_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (sl : JucCRSSimSlot) :
    (encJucCRSSimSlot (sanitizeJucCRSSimSlot B q sl)).length ≤
      18 * B + 2 * (encNat q).length + 18 := by
  have hsc :
      (encSilentOption encCRSSimCommit (sanitizeJucCRSSimSlot B q sl).simCommit).length ≤
        6 * B + (encNat q).length + 4 :=
    length_encOption_simCommit_sanitize_le hq B sl.simCommit
  have hrec : (encCRSSimRec (sanitizeJucCRSSimSlot B q sl).recState).length ≤ 3 * B + 3 :=
    length_encCRSSimRec_sanitize_le B sl.recState
  have hex : (encSilentOption encBool (sanitizeJucCRSSimSlot B q sl).extracted).length ≤ 2 := by
    change (encSilentOption encBool sl.extracted).length ≤ 2
    cases sl.extracted <;> simp
  rw [length_encJucCRSSimSlot]
  omega

private noncomputable abbrev stateBound (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    (p : PPTParam 2) : ℕ :=
  8 * F.elemLenBound (d p.secParam) + 4 * (encNat (F.order (d p.secParam))).length + 6 +
    m * (36 * F.elemLenBound (d p.secParam) + 4 * (encNat (F.order (d p.secParam))).length + 37)

private theorem polyBounded_stateBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (m : ℕ)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (stateBound F d m) :=
  (((PolyBounded.const 8).mul (polyBounded_elemLenBound F hd)).add
    ((PolyBounded.const 4).mul (polyBounded_length_order F hd)) |>.add
    (PolyBounded.const 6)).add
    ((PolyBounded.const m).mul
      (((PolyBounded.const 36).mul (polyBounded_elemLenBound F hd)).add
        ((PolyBounded.const 4).mul (polyBounded_length_order F hd)) |>.add
        (PolyBounded.const 37)))

private theorem length_encJucCRSSimState_sanitize_le {m q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : JucCRSSimState m) :
    (encJucCRSSimState m (sanitizeJucCRSSimState B q st)).length ≤
      8 * B + 4 * (encNat q).length + 6 + m * (36 * B + 4 * (encNat q).length + 37) := by
  have hx : (encNat (sanitizeJucCRSSimState B q st).x).length ≤ (encNat q).length :=
    length_encNat_mono (Nat.mod_lt st.x hq).le
  have hs : (encNat (sanitizeJucCRSSimState B q st).s).length ≤ (encNat q).length :=
    length_encNat_mono (Nat.mod_lt st.s hq).le
  have h₁ : (sanitizeJucCRSSimState B q st).wh.length ≤ B := length_clampWord_le B st.wh
  have h₂ : (sanitizeJucCRSSimState B q st).wu.length ≤ B := length_clampWord_le B st.wu
  have h₃ : (sanitizeJucCRSSimState B q st).wv.length ≤ B := length_clampWord_le B st.wv
  have h₄ : (sanitizeJucCRSSimState B q st).wDelta.length ≤ B := length_clampWord_le B st.wDelta
  have hslots := length_encPi_le encJucCRSSimSlot (sanitizeJucCRSSimState B q st).slots
    fun j => length_encJucCRSSimSlot_sanitize_le hq B (st.slots j)
  rw [Fintype.card_fin] at hslots
  set sBound := m * (2 * (18 * B + 2 * (encNat q).length + 18) + 1)
  have hsEq : sBound = m * (36 * B + 4 * (encNat q).length + 37) := by
    dsimp only [sBound]
    ring
  rw [hsEq] at hslots
  enc_len [encJucCRSSimState_apply, encJucCRSSimStateFields, encBits_apply]

private abbrev JucSimPost (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (y : JucCRSRoutedR × JucCRSSimState m) : Prop :=
  CRSCommitReplyFits (F.elemLenBound desc) (encNat (F.order desc)).length y.1 ∧
    ∃ st, y.2 = sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) st

private theorem jucCRSSimWith_handle_post (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (C : Finset (Fin 2)) (sI sR : ProbComp ℕ) (qIn : JucCRSRoutedQ m) (s : JucCRSSimState m) :
    AllOut (JucSimPost F desc m) (((jucCRSSimWith F desc m C sI sR).handle qIn).run s) := by
  have hq := (F.prime_order desc).pos
  rcases qIn with p | ⟨j, _ | _ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [jucCRSSimWith, StateT.run] <;>
    repeat' first
      | exact allOut_pure ⟨trivial, _, rfl⟩
      | exact allOut_pure
          ⟨⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩, _, rfl⟩
      | exact allOut_pure
          ⟨⟨F.length_smul_encode_le_elemLenBound desc _ _,
              F.length_smul_encode_le_elemLenBound desc _ _⟩, _, rfl⟩
      | exact allOut_pure ⟨(simCommit_sanitize_fits hq (by assumption)).1, _, rfl⟩
      | exact allOut_pure
          ⟨length_encNat_openRand_le _ (simCommit_sanitize_fits hq (by assumption)).2 _, _, rfl⟩
      | exact allOut_pure ⟨length_encNat_openRand_le _ (Nat.mod_lt _ hq) _, _, rfl⟩
      | refine allOut_bind fun _ => ?_
      | split

private theorem length_encJucCRSSimState_handle_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} [NeZero m] (p : PPTParam 2) (q : JucCRSRoutedQ m) (s : JucCRSSimState m)
    (y : JucCRSRoutedR × JucCRSSimState m)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (fcomMultiIdealNetPort m)) p.replyBound
        (((jucCRSSim F d m p.secParam p.corrupted).handle q).run s))) :
    (encJucCRSSimState m y.2).length ≤ stateBound F d m p := by
  obtain ⟨st, hst⟩ := (jucCRSSimWith_handle_post F (d p.secParam) m p.corrupted _ _ q s y
    (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2
  rw [hst]
  exact length_encJucCRSSimState_sanitize_le (F.prime_order _).pos _ _

private theorem jucCRSSim_isReplyBounded (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Machine.IsReplyBounded (jucCRSSim F d m)
      (WordInterface.net (fcomMultiIdealNetPort m)) (WordInterface.net (jucCRSRealNetPort m)) :=
  ⟨fun p => 5 * F.elemLenBound (d p.secParam) + (encNat (F.order (d p.secParam))).length + 8,
    (((PolyBounded.const 5).mul (polyBounded_elemLenBound F hd)).add
      (polyBounded_length_order F hd)).add (PolyBounded.const 8),
    fun p q s x hx => length_crsCommitRealNetPort_reply_le
      (jucCRSSimWith_handle_post F (d p.secParam) m p.corrupted _ _ q s x
        (ProbOracleComp.support_lowerWith_subset _ _ _ hx)).1⟩

/-! ### Sanitization computability and simulator `init` certificate -/

noncomputable section

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

private theorem sanitizeJucCRSSimSlot_eq (B q : ℕ) (sl : JucCRSSimSlot) :
    sanitizeJucCRSSimSlot B q sl =
      { simCommit := sl.simCommit.map fun sc =>
          { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
            rand := sc.rand % q }
        recState := sanitizeRec B sl.recState
        extracted := sl.extracted } := by
  rcases sl with ⟨_, _ | (_ | _) | _, _⟩ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_sanitizeJucCRSSimSlot {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {sl : α → JucCRSSimSlot}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hsl : ComputableInPolyTime sl enc encJucCRSSimSlot) :
    ComputableInPolyTime (fun a => sanitizeJucCRSSimSlot (B a) (q a) (sl a)) enc
      encJucCRSSimSlot := by
  simp only [sanitizeJucCRSSimSlot_eq]
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_sanitizeJucCRSSimState {m : ℕ} {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → JucCRSSimState m}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc (encJucCRSSimState m)) :
    ComputableInPolyTime (fun a => sanitizeJucCRSSimState (B a) (q a) (st a)) enc
      (encJucCRSSimState m) := by
  have hslots : ComputableInPolyTime
      (fun a (j : Fin m) => sanitizeJucCRSSimSlot (B a) (q a) ((st a).slots j)) enc
      (encPi encJucCRSSimSlot) :=
    ComputableInPolyTime.pi fun j =>
      computableInPolyTime_sanitizeJucCRSSimSlot hB hq
        ((ComputableInPolyTime.pi_apply encJucCRSSimSlot j).comp
          (encJucCRSSimState_slots_polyTime m hst))
  unfold sanitizeJucCRSSimState
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_slotAt {m : ℕ} {α : Type}
    {enc : α ↪ List Bool} {st : α → JucCRSSimState m} {j : α → Fin m}
    (hst : ComputableInPolyTime st enc (encJucCRSSimState m))
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m))) :
    ComputableInPolyTime (fun a => (st a).slots (j a)) enc encJucCRSSimSlot :=
  ComputableInPolyTime.pi_apply' (encJucCRSSimState_slots_polyTime m hst) hj

private theorem jucCRSSim_init_isPPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (m : ℕ)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => (jucCRSSimWordCodec m).enc <$> (jucCRSSim F d m p.secParam p.corrupted).init) := by
  realize_ppt [jucCRSSim, jucCRSSimWith, jucCRSSimWordCodec]

/-! ### Activation as a finite family of straight-line programs -/

private def qShape {m : ℕ} : JucCRSRoutedQ m → QShape :=
  Sum.elim (fun _ => .party) (Sum.elim (fun q => match q.query with
    | .readCommit => .readCommit
    | .readOpen => .readOpen
    | .deliverCommit _ => .deliverCommit
    | .deliverOpen _ => .deliverOpen)
    (Sum.elim (fun p => .crsParty p.1) (fun _ => .crsBack)))

private def querySsid (m : ℕ) [NeZero m] : JucCRSRoutedQ m → Fin m :=
  Sum.elim (fun _ => 0) (Sum.elim JucCRSNetQ.ssid (Sum.elim (fun _ => 0) (fun _ => 0)))

private def queryCommit {m : ℕ} : JucCRSRoutedQ m → CRSCommitMsg :=
  Sum.elim (fun _ => { c₁ := [], c₂ := [] }) (Sum.elim (fun q => match q.query with
    | .readCommit => { c₁ := [], c₂ := [] }
    | .readOpen => { c₁ := [], c₂ := [] }
    | .deliverCommit c => c
    | .deliverOpen _ => { c₁ := [], c₂ := [] })
    (Sum.elim (fun _ => { c₁ := [], c₂ := [] }) (fun _ => { c₁ := [], c₂ := [] })))

private def queryOpen {m : ℕ} : JucCRSRoutedQ m → CRSOpenMsg :=
  Sum.elim (fun _ => { bit := false, rand := 0 }) (Sum.elim (fun q => match q.query with
    | .readCommit => { bit := false, rand := 0 }
    | .readOpen => { bit := false, rand := 0 }
    | .deliverCommit _ => { bit := false, rand := 0 }
    | .deliverOpen o => o)
    (Sum.elim (fun _ => { bit := false, rand := 0 }) (fun _ => { bit := false, rand := 0 })))

private def mkQ {m : ℕ} (j : Fin m) : QShape → CRSCommitMsg → CRSOpenMsg → JucCRSRoutedQ m
  | .party, _, _ => .inl (0, ⟨j, .query⟩)
  | .readCommit, _, _ => .inr (.inl ⟨j, .readCommit⟩)
  | .readOpen, _, _ => .inr (.inl ⟨j, .readOpen⟩)
  | .deliverCommit, c, _ => .inr (.inl ⟨j, .deliverCommit c⟩)
  | .deliverOpen, _, o => .inr (.inl ⟨j, .deliverOpen o⟩)
  | .crsParty i, _, _ => .inr (.inr (.inl (i, ())))
  | .crsBack, _, _ => .inr (.inr (.inr ()))

private def simCommitOf (sl : JucCRSSimSlot) : CRSSimCommit :=
  sl.simCommit.getD { msg := { c₁ := [], c₂ := [] }, rand := 0 }

private def sanCommitOf (B q : ℕ) (sl : JucCRSSimSlot) : CRSSimCommit :=
  { msg := { c₁ := clampWord B (simCommitOf sl).msg.c₁, c₂ := clampWord B (simCommitOf sl).msg.c₂ }
    rand := (simCommitOf sl).rand % q }

private def recMsgOf (B : ℕ) (sl : JucCRSSimSlot) : CRSCommitMsg :=
  { c₁ := clampWord B (recMsg sl.recState).c₁, c₂ := clampWord B (recMsg sl.recState).c₂ }

private def fixCommit : Bool → JucCRSSimSlot → Option CRSSimCommit
  | true, sl => some (simCommitOf sl)
  | false, _ => none

private def fixRec (B : ℕ) : RecShape → JucCRSSimSlot → CRSSimRec
  | .waiting, _ => .waiting
  | .committedNone, _ => .committed none
  | .committedSome, sl => .committed (some (recMsgOf B sl))
  | .opened, _ => .opened

private theorem fixRec_waiting (B : ℕ) (sl : JucCRSSimSlot) :
    fixRec B .waiting sl = .waiting := rfl

private theorem fixRec_committedNone (B : ℕ) (sl : JucCRSSimSlot) :
    fixRec B .committedNone sl = .committed none := rfl

private theorem fixRec_committedSome (B : ℕ) (sl : JucCRSSimSlot) :
    fixRec B .committedSome sl = .committed (some (recMsgOf B sl)) := rfl

private theorem fixRec_opened (B : ℕ) (sl : JucCRSSimSlot) :
    fixRec B .opened sl = .opened := rfl

private def fixSlot (B : ℕ) (b : Bool) (k : RecShape) (sl : JucCRSSimSlot) : JucCRSSimSlot :=
  { sl with simCommit := fixCommit b sl, recState := fixRec B k sl }

private def fixSt {m : ℕ} (B : ℕ) (j : Fin m) (b : Bool) (k : RecShape)
    (st : JucCRSSimState m) : JucCRSSimState m :=
  { st with slots := Function.update st.slots j (fixSlot B b k (st.slots j)) }

private theorem simCommit_sanitize_fixSt_true {m : ℕ} (B q : ℕ) (j : Fin m) (k : RecShape)
    (st : JucCRSSimState m) :
    ((sanitizeJucCRSSimState B q (fixSt B j true k st)).slots j).simCommit =
      some (sanCommitOf B q (st.slots j)) := by
  simp [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot, fixSt, fixSlot, fixCommit, sanCommitOf,
    simCommitOf]

private theorem simCommit_sanitize_fixSt_false {m : ℕ} (B q : ℕ) (j : Fin m) (k : RecShape)
    (st : JucCRSSimState m) :
    ((sanitizeJucCRSSimState B q (fixSt B j false k st)).slots j).simCommit = none := by
  simp [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot, fixSt, fixSlot, fixCommit]

private theorem recState_sanitize_fixSt {m : ℕ} (B q : ℕ) (j : Fin m) (b : Bool) (k : RecShape)
    (st : JucCRSSimState m) :
    ((sanitizeJucCRSSimState B q (fixSt B j b k st)).slots j).recState =
      fixRec B k (st.slots j) := by
  cases k <;> simp only [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot, fixSt, fixSlot,
    Function.update_self, fixRec]
  exact ite_eq_left ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩

private theorem extracted_sanitize_fixSt {m : ℕ} (B q : ℕ) (j : Fin m) (b : Bool) (k : RecShape)
    (st : JucCRSSimState m) :
    ((sanitizeJucCRSSimState B q (fixSt B j b k st)).slots j).extracted =
      (st.slots j).extracted := by
  simp [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot, fixSt, fixSlot]

private theorem sanitize_upd_sanitized {m : ℕ} (B q : ℕ) (stRaw : JucCRSSimState m)
    (j : Fin m) (sl' : JucCRSSimSlot) :
    let st := sanitizeJucCRSSimState B q stRaw
    sanitizeJucCRSSimState B q { st with slots := Function.update st.slots j sl' } =
      { st with slots := Function.update st.slots j (sanitizeJucCRSSimSlot B q sl') } := by
  dsimp only [sanitizeJucCRSSimState]
  simp only [Nat.mod_mod, clampWord_clampWord]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · have h := congrFun (congrArg JucCRSSimState.slots (sanitizeJucCRSSimState_idem B q stRaw)) i
    simpa only [Function.update_of_ne hi, sanitizeJucCRSSimState] using h

@[local fun_prop] private theorem computableInPolyTime_sanCommitOf {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {sl : α → JucCRSSimSlot}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hsl : ComputableInPolyTime sl enc encJucCRSSimSlot) :
    ComputableInPolyTime (fun a => sanCommitOf (B a) (q a) (sl a)) enc encCRSSimCommit := by
  unfold sanCommitOf simCommitOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_recMsgOf {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {sl : α → JucCRSSimSlot}
    (hB : ComputableInPolyTime B enc encUnary)
    (hsl : ComputableInPolyTime sl enc encJucCRSSimSlot) :
    ComputableInPolyTime (fun a => recMsgOf (B a) (sl a)) enc encCRSCommitMsg := by
  unfold recMsgOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixSlot {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {sl : α → JucCRSSimSlot} (b : Bool) (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hsl : ComputableInPolyTime sl enc encJucCRSSimSlot) :
    ComputableInPolyTime (fun a => fixSlot (B a) b k (sl a)) enc encJucCRSSimSlot := by
  cases b <;> cases k <;> simp only [fixSlot, fixCommit, fixRec, simCommitOf] <;> fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixSt {m : ℕ} {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {j : α → Fin m} {st : α → JucCRSSimState m}
    (b : Bool) (k : RecShape) (hB : ComputableInPolyTime B enc encUnary)
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hst : ComputableInPolyTime st enc (encJucCRSSimState m)) :
    ComputableInPolyTime (fun a => fixSt (B a) (j a) b k (st a)) enc (encJucCRSSimState m) := by
  unfold fixSt
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixRec {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {sl : α → JucCRSSimSlot} (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hsl : ComputableInPolyTime sl enc encJucCRSSimSlot) :
    ComputableInPolyTime (fun a => fixRec (B a) k (sl a)) enc encCRSSimRec := by
  cases k <;> simp only [fixRec] <;> fun_prop

private structure SimFrame (F : PrimeOrderGroupFamily) (m : ℕ) : Type where
  secParam : ℕ
  lim : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  shape : QShape
  ssid : Fin m
  c : CRSCommitMsg
  o : CRSOpenMsg
  st : JucCRSSimState m

private enc_structure encSimFrame (F : PrimeOrderGroupFamily) (m : ℕ) : SimFrame F m where
  secParam : encUnary, lim : encUnary, desc : F.encDesc,
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite QShape),
  ssid : (encFinEnum (Fin m)), c : encCRSCommitMsg, o : encCRSOpenMsg, st : (encJucCRSSimState m)

private def simBranch (F : PrimeOrderGroupFamily) {m : ℕ} (C : Finset (Fin 2)) (kq : QShape)
    (b : Bool) (k : RecShape) (fr : SimFrame F m) :
    ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) (JucCRSRoutedR × JucCRSSimState m) :=
  ((jucCRSSimWith F fr.desc m C (F.sampleExp fr.secParam fr.desc)
    (F.sampleExp fr.secParam fr.desc)).handle (mkQ fr.ssid kq fr.c fr.o)).run
      (fixSt (F.elemLenBound fr.desc) fr.ssid b k fr.st)

private theorem computableInPolyTime_commitQuery {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {j : α → Fin m} {b : α → Bool}
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (0, ⟨j a, .commit (b a)⟩) : JucIdealNetQ m))
      enc (fcomMultiIdealNetPort m).query :=
  computableInPolyTime_fcomMultiIdealNetPort_party 0 hj
    ((ComputableInPolyTime.of_finite ValComInput.commit).comp hb)

private theorem computableInPolyTime_backdoorConst {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {j : α → Fin m} (bd : CommitmentBackdoor)
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m))) :
    ComputableInPolyTime (fun a => (Sum.inr ⟨j a, bd⟩ : JucIdealNetQ m))
      enc (fcomMultiIdealNetPort m).query :=
  computableInPolyTime_fcomMultiIdealNetPort_backdoor hj (.const bd)

private theorem computableInPolyTime_openCom {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {j : α → Fin m} (hj : ComputableInPolyTime j enc (encFinEnum (Fin m))) :
    ComputableInPolyTime (fun a => (Sum.inl (0, ⟨j a, .openCom⟩) : JucIdealNetQ m))
      enc (fcomMultiIdealNetPort m).query :=
  computableInPolyTime_fcomMultiIdealNetPort_party 0 hj
    (.const (ValComInput.openCom : CommitmentInput))

attribute [local fun_prop] computableInPolyTime_commitQuery computableInPolyTime_backdoorConst
  computableInPolyTime_openCom

local macro "low_steps" : tactic => `(tactic|
  repeat' first
    | (with_reducible refine (fcomMultiIdealNetPort _).lowerWith_pure ?_; fun_prop)
    | (with_reducible refine (fcomMultiIdealNetPort _).lowerWith_cond ?_ ?_ ?_; fun_prop)
    | (with_reducible refine (fcomMultiIdealNetPort _).lowerWith_ite ?_ ?_ ?_; fun_prop)
    | (with_reducible
         refine (fcomMultiIdealNetPort _).lowerWith_sampleBind
           (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_) ?_
       fun_prop; fun_prop)
    | (have := finite_commitmentOutput
       with_reducible refine (fcomMultiIdealNetPort _).lowerWith_queryThen ?_ ?_ ?_
       fun_prop; fun_prop)
    | (have := finite_commitmentOutput
       with_reducible refine (fcomMultiIdealNetPort _).lowerWith_queryBind ?_ ?_ fun r => ?_
       fun_prop; fun_prop
       rcases r with (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;> dsimp only))

private abbrev LowBranch (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (kq : QShape) (b : Bool) (k : RecShape) : Prop :=
  IsOraclePPTOn (Operation := Unit) (encSimFrame F m)
    (encProd realReplyEnc (encJucCRSSimState m))
    (fun fr => ProbOracleComp.lowerWith (WordInterface.net (fcomMultiIdealNetPort m)) fr.lim
      (simBranch F C kq b k fr))

local macro "sim_unfold" : tactic => `(tactic|
  simp only [LowBranch, simBranch, jucCRSSimWith, StateT.run, mkQ, fixRec_waiting,
    fixRec_committedNone, fixRec_committedSome, fixRec_opened, simCommit_sanitize_fixSt_true,
    simCommit_sanitize_fixSt_false, recState_sanitize_fixSt, extracted_sanitize_fixSt,
    sanitize_upd_sanitized, sanitizeJucCRSSimState_idem])

private theorem lowBranch (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (kq : QShape) (b : Bool) (k : RecShape) : LowBranch F m C kq b k := by
  cases kq
  · sim_unfold
    low_steps
  · cases b <;> sim_unfold <;> low_steps
  · cases b <;> sim_unfold <;> low_steps
  · cases b <;> cases k <;> sim_unfold <;> low_steps
  · cases b <;> cases k <;> sim_unfold <;> low_steps
  · sim_unfold
    low_steps
  · sim_unfold
    low_steps

private theorem computableInPolyTime_jucCRSRealNetPort_query_elim {m : ℕ} [NeZero m] {β : Type}
    {out : β ↪ List Bool}
    {onParty : Fin 2 × SubSessionInput (Fin m) CommitmentInput → β}
    {onRaw : JucCRSNetQ m → β} {onCrsParty : Fin 2 × Unit → β} {onCrsBack : Unit → β}
    (hparty : ComputableInPolyTime onParty (fcomMultiPartyPort m).query out)
    (hraw : ComputableInPolyTime onRaw (encJucCRSNetQ m) out)
    (hcrsParty : ComputableInPolyTime onCrsParty (encProd (encFinEnum (Fin 2)) encUnit) out)
    (hcrsBack : ComputableInPolyTime onCrsBack encUnit out) :
    ComputableInPolyTime (Sum.elim onParty (Sum.elim onRaw (Sum.elim onCrsParty onCrsBack)))
      (jucCRSRealNetPort m).query out :=
  ComputableInPolyTime.sumElim hparty
    (ComputableInPolyTime.sumElim hraw (ComputableInPolyTime.sumElim hcrsParty hcrsBack))

@[local fun_prop] private theorem computableInPolyTime_qShape {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {q : α → JucCRSRoutedQ m}
    (hq : ComputableInPolyTime q enc (jucCRSRealNetPort m).query) :
    ComputableInPolyTime (fun a => qShape (q a)) enc (encFinite QShape) :=
  (computableInPolyTime_jucCRSRealNetPort_query_elim (out := encFinite QShape)
    (.const QShape.party)
    ((computableInPolyTime_crsCommitRawNetPort_query_elim QShape.readCommit QShape.readOpen
      (.const QShape.deliverCommit) (.const QShape.deliverOpen)).comp
      (encJucCRSNetQ_query_polyTime m .id'))
    (.of_finite fun p : Fin 2 × Unit => QShape.crsParty p.1) (.const QShape.crsBack)).comp hq

@[local fun_prop] private theorem computableInPolyTime_querySsid {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {q : α → JucCRSRoutedQ m}
    (hq : ComputableInPolyTime q enc (jucCRSRealNetPort m).query) :
    ComputableInPolyTime (fun a => querySsid m (q a)) enc (encFinEnum (Fin m)) :=
  (computableInPolyTime_jucCRSRealNetPort_query_elim (out := encFinEnum (Fin m))
    (.const 0) (encJucCRSNetQ_ssid_polyTime m .id') (.const 0) (.const 0)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryCommit {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {q : α → JucCRSRoutedQ m}
    (hq : ComputableInPolyTime q enc (jucCRSRealNetPort m).query) :
    ComputableInPolyTime (fun a => queryCommit (q a)) enc encCRSCommitMsg :=
  let d : CRSCommitMsg := { c₁ := [], c₂ := [] }
  (computableInPolyTime_jucCRSRealNetPort_query_elim (.const d)
    ((computableInPolyTime_crsCommitRawNetPort_query_elim d d .id' (.const d)).comp
      (encJucCRSNetQ_query_polyTime m .id'))
    (.const d) (.const d)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryOpen {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {q : α → JucCRSRoutedQ m}
    (hq : ComputableInPolyTime q enc (jucCRSRealNetPort m).query) :
    ComputableInPolyTime (fun a => queryOpen (q a)) enc encCRSOpenMsg :=
  let d : CRSOpenMsg := { bit := false, rand := 0 }
  (computableInPolyTime_jucCRSRealNetPort_query_elim (.const d)
    ((computableInPolyTime_crsCommitRawNetPort_query_elim d d (.const d) .id').comp
      (encJucCRSNetQ_query_polyTime m .id'))
    (.const d) (.const d)).comp hq

private def simTag (F : PrimeOrderGroupFamily) {m : ℕ} (fr : SimFrame F m) : SimTag :=
  ⟨fr.corrupted, fr.shape, (fr.st.slots fr.ssid).simCommit.isSome,
    recShape (sanitizeJucCRSSimSlot (F.elemLenBound fr.desc) (F.order fr.desc)
      (fr.st.slots fr.ssid)).recState⟩

private def simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ} [NeZero m]
    (p : PPTParam 2) (q : JucCRSRoutedQ m) (st : JucCRSSimState m) : SimFrame F m :=
  { secParam := p.secParam, lim := p.replyBound, desc := d p.secParam, corrupted := p.corrupted,
    shape := qShape q, ssid := querySsid m q, c := queryCommit q, o := queryOpen q, st := st }

private theorem sanitizeJucCRSSimState_fixSt {m : ℕ} (B q : ℕ) (j : Fin m)
    (st : JucCRSSimState m) :
    sanitizeJucCRSSimState B q
        (fixSt B j (st.slots j).simCommit.isSome
          (recShape (sanitizeJucCRSSimSlot B q (st.slots j)).recState) st) =
      sanitizeJucCRSSimState B q st := by
  dsimp only [sanitizeJucCRSSimState]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [fixSt, Function.update_self, fixSlot]
    rcases st.slots i with ⟨_ | sc, _ | (_ | c) | _, ext⟩ <;> try rfl
    all_goals
      by_cases h : c.c₁.length ≤ B ∧ c.c₂.length ≤ B
      · simp [sanitizeJucCRSSimSlot, fixRec, fixCommit, recShape, recMsgOf, recMsg, simCommitOf,
          clampWord, h]
      · simp [sanitizeJucCRSSimSlot, fixRec, fixCommit, recShape, simCommitOf, h]
  · simp [fixSt, hi]

private theorem simBranch_simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ} [NeZero m]
    (p : PPTParam 2) (q : JucCRSRoutedQ m) (st : JucCRSSimState m) :
    simBranch F (simTag F (simFrame F d p q st)).corrupted
        (simTag F (simFrame F d p q st)).qShape (simTag F (simFrame F d p q st)).hasCommit
        (simTag F (simFrame F d p q st)).recShape (simFrame F d p q st) =
      ((jucCRSSim F d m p.secParam p.corrupted).handle q).run st := by
  have hq (C : Finset (Fin 2)) (sI sR : ProbComp ℕ) :
      (jucCRSSimWith F (d p.secParam) m C sI sR).handle
          (mkQ (querySsid m q) (qShape q) (queryCommit q) (queryOpen q)) =
        (jucCRSSimWith F (d p.secParam) m C sI sR).handle q := by
    rcases q with _ | ⟨_, _ | _ | _ | _⟩ | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl
  simp only [simBranch, simTag, simFrame, jucCRSSim, hq]
  simp only [jucCRSSimWith, StateT.run, sanitizeJucCRSSimState_fixSt]

private theorem jucCRSSim_handle_isOraclePPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (jucCRSRealNetPort m)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (jucCRSSim F d m) (WordInterface.net (fcomMultiIdealNetPort m))
        (WordInterface.net (jucCRSRealNetPort m)) (fun _ _ => jucCRSSimWordCodec m)
        x.1 x.2.1 x.2.2) := by
  have htag := IsOraclePPTOn.finite_cases
    (tagEncoding := encSimTag) (tag := simTag F (m := m))
    (branch := fun t fr => ProbOracleComp.lowerWith
      (WordInterface.net (fcomMultiIdealNetPort m)) fr.lim
      (simBranch F t.corrupted t.qShape t.hasCommit t.recShape fr))
    (by
      unfold simTag
      fun_prop)
    (fun t => lowBranch F m t.corrupted t.qShape t.hasCommit t.recShape)
  have hframe : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        simFrame F d x.1 ((jucCRSRealNetPort m).queryDecoder.decode x.2.1.2)
          ((jucCRSSimStateDecoder m).decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encSimFrame F m) := by
    realize_ppt [simFrame, encHandlerCall]
  refine ((htag.map (f := fun y : JucCRSRoutedR × JucCRSSimState m =>
      (realReplyEnc y.1, encJucCRSSimState m y.2))
    (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits) fun _ => rfl)).preprocess
    hframe).congr fun x _ _ _ => ?_
  simp only [simBranch_simFrame, wordHandle]
  rfl

end

/-! ### Strict-PPT certificate, composition, and `Computational.Profile`s -/

/-- Uniform strict-PPT `PPTCertificate` for the joint-state simulator `jucCRSSim F d m` over
`fcomMultiIdealNetPort m` and `jucCRSRealNetPort m` (#1212, #8377, #5293; static-corruption,
fixed-`m` pull-based word model, not ITM UC [Canetti2020]). Every activation ends in a sanitized
state (`sanitizeJucCRSSimState`) encoded via `encJucCRSSimState m` (`encPi`), so exported replies
and post-activation state sizes satisfy fixed polynomial bounds in `PPTParam 2`. -/
private noncomputable def jucCRSSimCertificate (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (jucCRSSim F d m)
      (WordInterface.net (fcomMultiIdealNetPort m))
      (WordInterface.net (jucCRSRealNetPort m)) where
  codec _ _ := jucCRSSimWordCodec m
  init := jucCRSSim_init_isPPTOn F m hd
  handle := jucCRSSim_handle_isOraclePPTOn F m hd
  normalize := WordCodec.computable_normalize_ofDecoder (jucCRSSimStateDecoder m)
  growth p _ := stateBound F d m p
  growth_poly := (polyBounded_stateBound F m hd).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  preserve p _ _ result hresult := by
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact (length_encJucCRSSimState_handle_le F d p _ _ y hy).trans (Nat.le_add_left _ _)

/-- For each fixed `m`, the joint-state simulator `jucCRSSim F d m` is uniform strict PPT over
`fcomMultiIdealNetPort m` and `jucCRSRealNetPort m` when `d` is computable in polynomial time
(#1212, #8377, #5293). -/
theorem jucCRSSim_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (m : ℕ) [NeZero m]
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (jucCRSSim F d m).IsPPT (fcomMultiIdealNetPort m) (jucCRSRealNetPort m) :=
  ⟨jucCRSSimCertificate F m hd⟩

/-- For each fixed `m`, composing `jucCRSSim F d m` with any strict-PPT real adversary `A` over
`jucCRSRealNetPort m` and `control` yields a uniform strict-PPT ideal adversary
`compSim (jucCRSSim F d m) A` over `fcomMultiIdealNetPort m` and `control` with no admissibility
condition on `A` (#1212, #8377, #5293). -/
theorem compSim_jucCRSSim_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (m : ℕ) [NeZero m]
    (hd : ComputableInPolyTime d encUnary F.encDesc) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR Q R}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) :
    (compSim (jucCRSSim F d m) A).IsPPT (fcomMultiIdealNetPort m) control := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState (jucCRSSimCertificate F m hd)
    (jucCRSSim_isReplyBounded F m hd) (stateBound F d m) (polyBounded_stateBound F m hd)
    fun p q s y hy => by
      dsimp only [jucCRSSimCertificate, jucCRSSimWordCodec, WordCodec.ofDecoder]
      exact (length_encJucCRSSimState_handle_le F d p q s y hy).trans (le_max_left _ _)

/-- Real-world `Computational.Profile` for `jucCRSProtocol F d m` with adversary cap
`Computational.AdversaryCap` relative to `fcomMultiPartyPort m` and `control` (#1212, #8377,
#5293). -/
@[expose] def jucCRSSource (m : ℕ) [NeZero m] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR :=
  (Computational.Profile.all (jucCRSRealNetPort m)).withAdversaryCap
    (fcomMultiPartyPort m) control

/-- Unrestricted ideal-world `Computational.Profile` for `(fcom.multiSession (Fin m)).toProtocol`
over `fcomMultiIdealNetPort m` (#1212, #8377, #5293). -/
@[expose] def jucCRSTarget (m : ℕ) [NeZero m] (AdvQ AdvR : Type) :
    Computational.Profile 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.all (fcomMultiIdealNetPort m)

/-- The dummy adversary is eligible under `jucCRSSource`. -/
theorem jucCRSSource_eligible_dummy (m : ℕ) [NeZero m] :
    (jucCRSSource m (jucCRSRealNetPort m)).Eligible (jucCRSRealNetPort m)
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (jucCRSRealNetPort m), trivial⟩

/-- Every strict-PPT environment over `fcomMultiPartyPort m` and `jucCRSRealNetPort m` is admitted
by `jucCRSSource` against the dummy adversary, for every corruption set. -/
theorem jucCRSSource_tests_dummy (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR}
    (hZ : Z.IsPPT (fcomMultiPartyPort m) (jucCRSRealNetPort m)) :
    (jucCRSSource m (jucCRSRealNetPort m)).Tests (fcomMultiPartyPort m) (jucCRSRealNetPort m)
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C Z := by
  refine ⟨hZ, trivial, ?_⟩
  dsimp only [jucCRSSource, Computational.Profile.withAdversaryCap,
    Computational.Profile.andTester, Computational.Profile.all]
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (fcomMultiPartyPort m) (jucCRSRealNetPort m))

end Cslib.Crypto.Protocols.UC.JointStateCRS
