/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.ScanLookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Epoch views, local checker, unpacked witness, and honest-witness runtime budget

Internal verifier definitions and `ComputableInOWithOutput` runtime certificates for the PPST
(1983) `Σ₄TIME` speedup:

* `Cslib.Complexity.PPST.EpochView`, `Cslib.Complexity.PPST.encEpochView`,
  `Cslib.Complexity.PPST.decoderEpochView`, `Cslib.Complexity.PPST.extractSlot`: structured leaving
  view of a single `b`-step epoch, its framed decoder, and `b`-cell slot extraction.
* `Cslib.Complexity.PPST.LocalEpochBundle`, `Cslib.Complexity.PPST.assembleWorkWindow`,
  `Cslib.Complexity.PPST.checkLocalEpoch`: bundled local arguments and polynomial-time
  single-epoch checker.
* `Cslib.Complexity.PPST.PPSTUnpacked`, `Cslib.Complexity.PPST.unpackPPST`,
  `Cslib.Complexity.PPST.PPSTUnpacked.Honest`: linear-time unpacked witness structure and its
  well-formedness predicate.
* `Cslib.Complexity.PPST.ppstCore`, `Cslib.Complexity.PPST.ppstVerifier`: layered `∃₁ ∀₂ ∃₃ ∀₄`
  verifier and its honest-witness runtime bound `Cslib.Complexity.PPST.ppstCore_inO`.
-/

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Part 1: Epoch views, local epoch bundle, and single-epoch checker -/

@[expose] public section

/-- Leaving view of a single HPV epoch: its control record and its `k` 3-block work-tape
windows (each a list of `3 * b` optional Boolean cells). -/
structure EpochView (k : ℕ) (State : Type) where
  /-- Control record (state, head offsets, output summary). -/
  ctrl : ControlData k State
  /-- Work-tape `3 * b`-cell window lists for each work tape `h : Fin k`. -/
  win : Fin k → List (Option Bool)

section
variable {k : ℕ} {State : Type} [Finite State]

noncomputable section

/-- Framed encoding of `EpochView k State`. -/
enc_structure encEpochView : EpochView k State where
  ctrl : (encControlData (k := k) (State := State)),
  win : (encPi (Index := Fin k) (encList (encOption encBool)))

end
end

/-- Extract block slot `d : Fin 3` (`b` cells) from a `3 * b`-cell window list. -/
def extractSlot (b : ℕ) (cells : List (Option Bool)) (d : Fin 3) : List (Option Bool) :=
  (cells.drop (d.val * b)).take b

/-- Polynomial-time total decoder for `encEpochView`. -/
noncomputable def decoderEpochView (k : ℕ) (State : Type) [Finite State] :
    Decoder (encEpochView (k := k) (State := State)) :=
  letI : Nonempty OutputSummary := ⟨.empty⟩
  let Dctrl : Decoder (encControlData (k := k) (State := State)) :=
    Decoder.map
      (Decoder.pair (Decoder.finite (Option State))
        (Decoder.pair (Decoder.pi Decoder.unary) (Decoder.finite OutputSummary)))
      (fun (s, o, t) => ⟨s, o, t⟩) (fun c => (c.state, (c.offsets, c.track)))
      (fun _ => rfl) (fun _ => rfl)
  Decoder.map (Decoder.pair Dctrl (Decoder.pi (Decoder.list (Decoder.option Decoder.bool))))
    (fun (c, w) => ⟨c, w⟩) (fun v => (v.ctrl, v.win)) (fun _ => rfl) (fun _ => rfl)

/-- Bundled local arguments for checking a single `b`-step epoch in polynomial time in
`(b + log q)` (independent of `|x|`, `q`, `|J|`, and `|A|`). -/
structure LocalEpochBundle (k : ℕ) where
  /-- Block width `b`. -/
  b : ℕ
  /-- Entering block coordinates `J`. -/
  J : Option (Fin k) → ℤ
  /-- Epoch move vector `δ`. -/
  δ : Option (Fin k) → SignType
  /-- Epoch index `u`. -/
  u : ℕ
  /-- Work-tape provider pointers `prev`. -/
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)
  /-- Shifted `3 * b`-bit input window `xWin`. -/
  xWin : List Bool
  /-- Raw encoded leaving view for epoch `u`. -/
  uRaw : List Bool
  /-- Optional raw encoded view of control predecessor `u - 1`. -/
  ctrlPredOpt : Option (List Bool)
  /-- Optional raw encoded views of the `3 * k` work-tape providers. -/
  workPredOpt : Fin k × Fin 3 → Option (List Bool)

noncomputable section

/-- Test whether a raw encoded `EpochView` records an accepting output summary. -/
def checkAcceptRaw (k : ℕ) (State : Type) [Finite State] (raw : List Bool) : Bool :=
  decide (((decoderEpochView k State).decode raw).ctrl.track = OutputSummary.accept)

/-- Assemble the `3 * b`-cell entering work-tape window for tape `h` from provider pointers
`prev` and raw provider views `workOpts`. -/
def assembleWorkWindow {k : ℕ} (State : Type) [Finite State] (b : ℕ)
    (prev : Fin k × Fin 3 → Option (ℕ × Fin 3)) (workOpts : Fin k × Fin 3 → Option (List Bool))
    (h : Fin k) : List (Option Bool) :=
  let slot (d : Fin 3) : List (Option Bool) :=
    match prev (h, d) with
    | none => List.replicate b none
    | some (_, d') =>
      extractSlot b (((decoderEpochView k State).decode ((workOpts (h, d)).getD [])).win h) d'
  slot 0 ++ slot 1 ++ slot 2

/-- Verify a single `b`-step local epoch bundle via `LocalIntervalStepData`. -/
def checkLocalEpoch {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (B : LocalEpochBundle k) : Bool :=
  if B.b = 0 then false
  else if !B.ctrlPredOpt.isSome then false
  else if !((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) then false
  else
    let D := decoderEpochView k State
    let uView := D.decode B.uRaw
    let cIn : ControlData k State :=
      if B.u = 0 then ⟨some M.q₀, fun _ => 0, .empty⟩
      else (D.decode (B.ctrlPredOpt.getD [])).ctrl
    let J_shift : Option (Fin k) → ℤ := Function.update B.J none (min (B.J none) 1)
    decide ((MultiTapePTM.ofDeterministic M).LocalIntervalStepData B.b B.xWin J_shift B.δ cIn
      (assembleWorkWindow State B.b B.prev B.workPredOpt) uView.ctrl uView.win
      (List.replicate B.b false))

end

/-- Unpacked top-level components of `(x, ⟨u₁, w₂, u₃, w₄⟩)` (extracted in strictly linear time). -/
structure PPSTUnpacked where
  /-- Input word `x`. -/
  x : List Bool
  /-- Block width `b`. -/
  b : ℕ
  /-- Encoded schedule move-vector frames `σ`. -/
  σFrames : List (List Bool)
  /-- Segregator epoch index list `J_idx`. -/
  JIdx : List (List Bool)
  /-- Segregator encoded epoch views `J_views`. -/
  JViews : List (List Bool)
  /-- Ancestor-cone epoch index list `A_idx`. -/
  AIdx : List (List Bool)
  /-- Ancestor-cone encoded epoch views `A_views`. -/
  AViews : List (List Bool)
  /-- First universal challenge index `idxJ`. -/
  idxJ : ℕ
  /-- Second universal challenge index `idxA`. -/
  idxA : ℕ

/-- Framed encoding of `PPSTUnpacked`. -/
enc_structure encPPSTUnpacked : PPSTUnpacked where
  x : encBits,
  b : encNat,
  σFrames : (encList encBits),
  JIdx : (encList encBits),
  JViews : (encList encBits),
  AIdx : (encList encBits),
  AViews : (encList encBits),
  idxJ : encNat,
  idxA : encNat

/-- Unpack `(x, ⟨u₁, w₂, u₃, w₄⟩)` into its `PPSTUnpacked` components. -/
def unpackPPST : List Bool × SigmaFourWitness → PPSTUnpacked
  | (x, w) =>
    let b := ofBits (undelimit w.u₁)
    let r₁ := dropDelimited w.u₁
    let σRaw := undelimit r₁
    let r₂ := dropDelimited r₁
    let JIdxRaw := undelimit r₂
    let JViewsRaw := dropDelimited r₂
    let AIdxRaw := undelimit w.u₃
    let AViewsRaw := dropDelimited w.u₃
    ⟨x, b, frames σRaw, frames JIdxRaw, frames JViewsRaw, frames AIdxRaw, frames AViewsRaw,
      ofBits w.w₂, ofBits w.w₄⟩

/-- Control predecessor raw view for the epoch selected by `U.idxA`. -/
def ppstCtrlOpt (U : PPSTUnpacked) : Option (List Bool) :=
  let u := ofBits (fetchAt U.AIdx U.idxA)
  if u = 0 then some [] else lookupProvider (u - 1) U.JIdx U.JViews U.AIdx U.AViews

noncomputable section

/-- Local epoch bundle extracted from a `PPSTUnpacked` input. -/
def ppstLocalBundle (k : ℕ) (U : PPSTUnpacked) : LocalEpochBundle k :=
  let u := ofBits (fetchAt U.AIdx U.idxA)
  let sp := scanPosAt k u U.σFrames
  let prev_u := scanPrevAt k u (fun h => sp.savedPos (some h)) U.σFrames
  ⟨U.b, sp.savedPos, sp.savedMove, u, prev_u, extractXWin U.x U.b (sp.savedPos none),
    fetchAt U.AViews U.idxA, ppstCtrlOpt U,
    fun hd => match prev_u hd with
      | none => some []
      | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews⟩

/-- Innermost `∀₄` check of `ppstCore`: bounds on `idxA` and `u ≤ v`, then `checkLocalEpoch`. -/
def ppstStep5 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxA < U.AIdx.length) then true
  else if !(ofBits (fetchAt U.AIdx U.idxA) ≤ ofBits (fetchAt U.JIdx U.idxJ)) then false
  else checkLocalEpoch M (ppstLocalBundle k U)

/-- `v`-consistency check between `J` and `A`, then `ppstStep5`. -/
def ppstStep4 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  (lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews).elim false fun vARaw =>
    if !(vARaw = fetchAt U.JViews U.idxJ) then false else ppstStep5 M U

/-- `∀₂` challenge check on `idxJ` and `v < q`, then `ppstStep4`. -/
def ppstChallenge {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxJ < U.JIdx.length) then true
  else if !(ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) then false
  else ppstStep4 M U

/-- Core PPST verifier on unpacked inputs. -/
def ppstCore {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if U.b = 0 then false
  else if U.σFrames.length = 0 then false
  else (lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews).elim false fun lastRaw =>
    if !checkAcceptRaw k State lastRaw then false else ppstChallenge M U

/-- Full PPST verifier on `(x, ⟨u₁, w₂, u₃, w₄⟩)`. -/
def ppstVerifier {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (q : List Bool × SigmaFourWitness) : Bool :=
  ppstCore M (unpackPPST q)

end

/-- Well-formedness conditions satisfied by honest unpacked PPST witnesses. -/
structure PPSTUnpacked.Honest (k Cv : ℕ) (U : PPSTUnpacked) : Prop where
  /-- `J_idx` has at most `q` entries. -/
  jIdx_len : U.JIdx.length ≤ U.σFrames.length
  /-- `A_idx` has at most `q` entries. -/
  aIdx_len : U.AIdx.length ≤ U.σFrames.length
  /-- Every `J_idx` frame fits in `q.size` bits. -/
  jIdx_max : listMax List.length U.JIdx ≤ U.σFrames.length.size
  /-- Every `A_idx` frame fits in `q.size` bits. -/
  aIdx_max : listMax List.length U.AIdx ≤ U.σFrames.length.size
  /-- Every schedule frame fits in `Nat.card (MoveVec k)` bits. -/
  σFrames_max : listMax List.length U.σFrames ≤ Nat.card (MoveVec k)
  /-- Every `J_views` entry has length at most `Cv * (b + 1)`. -/
  jViews_len : ∀ w ∈ U.JViews, w.length ≤ Cv * (U.b + 1)
  /-- Every `A_views` entry has length at most `Cv * (b + 1)`. -/
  aViews_len : ∀ w ∈ U.AViews, w.length ≤ Cv * (U.b + 1)
  /-- Every `J_idx` entry decodes to an epoch `< q`. -/
  jIdx_lt : ∀ w ∈ U.JIdx, ofBits w < U.σFrames.length
  /-- Every `A_idx` entry decodes to an epoch `< q`. -/
  aIdx_lt : ∀ w ∈ U.AIdx, ofBits w < U.σFrames.length

/-- Asymptotic runtime budget expression on an unpacked PPST witness. -/
abbrev ppstBudget (dScan dLoc : ℕ) (U : PPSTUnpacked) : ℕ :=
  (encPPSTUnpacked U).length +
    (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
    (U.b + U.σFrames.length.size + 1) ^ dLoc

end

public section

/-! ### Part 2: Polynomial-time local checker and linear unpacking -/

noncomputable section

private enc_structure encLocalEpochBundle (k : ℕ) : LocalEpochBundle k where
  b : encUnary,
  J : (encPi (Index := Option (Fin k)) encIntBin),
  δ : (encFinite (MoveVec k)),
  u : encNat,
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry),
  xWin : encBits,
  uRaw : encBits,
  ctrlPredOpt : (encOption encBits),
  workPredOpt : (encPi (Index := Fin k × Fin 3) (encOption encBits))

end

private lemma computableInPolyTime_checkAcceptRaw (k : ℕ) (State : Type) [Finite State] :
    ComputableInPolyTime (checkAcceptRaw k State) encBits encBool :=
  ComputableInPolyTime.decide_eq'
    (encControlData_track_polyTime
      (encEpochView_ctrl_polyTime (decoderEpochView k State).computableInPolyTime))
    (.const OutputSummary.accept)

private lemma computableInPolyTime_assembleWorkWindow {k : ℕ} (State : Type) [Finite State] :
    ComputableInPolyTime
      (fun B : LocalEpochBundle k => assembleWorkWindow State B.b B.prev B.workPredOpt)
      (encLocalEpochBundle k) (encPi (encList (encOption encBool))) := by
  let eB := encLocalEpochBundle k
  have hid : ComputableInPolyTime (fun B : LocalEpochBundle k => B) eB eB := .id'
  have hb := encLocalEpochBundle_b_polyTime k hid
  have _ := encLocalEpochBundle_prev_polyTime k hid
  have _ := encLocalEpochBundle_workPredOpt_polyTime k hid
  have hdec := (decoderEpochView k State).computableInPolyTime
  have hslot (h : Fin k) (d : Fin 3) : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        match B.prev (h, d) with
        | none => List.replicate B.b none
        | some (_, d') =>
          extractSlot B.b
            (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) d')
      eB (encList (encOption encBool)) := by
    have _ : ComputableInPolyTime (Fin.val : Fin 3 → ℕ) (encFinite (Fin 3)) encUnary :=
      .of_finite _
    have _ := encEpochView_win_polyTime
      (hdec.comp (by polytime : ComputableInPolyTime
        (fun p : LocalEpochBundle k × (ℕ × Fin 3) => (p.1.workPredOpt (h, d)).getD [])
        (encProd eB (encProd encNat (encFinite (Fin 3)))) encBits))
    exact ((by polytime : ComputableInPolyTime (fun B : LocalEpochBundle k => B.prev (h, d))
        eB encPrevEntry).optionElimWithInput
      (body := fun (B : LocalEpochBundle k) (p : ℕ × Fin 3) =>
        extractSlot B.b
          (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) p.2)
      (ComputableInPolyTime.replicate hb (.const none)) (by polytime [extractSlot])).of_enc_eq
      fun B => by cases B.prev (h, d) <;> rfl
  exact ComputableInPolyTime.pi fun h =>
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (hslot h 0) (hslot h 1)) (hslot h 2)

private lemma computableInPolyTime_checkLocalEpoch {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) :
    ComputableInPolyTime (checkLocalEpoch M) (encLocalEpochBundle k) encBool := by
  let eB := encLocalEpochBundle k
  have hid : ComputableInPolyTime (fun B : LocalEpochBundle k => B) eB eB := .id'
  have hb := encLocalEpochBundle_b_polyTime k hid
  have hJ := encLocalEpochBundle_J_polyTime k hid
  have hδ := encLocalEpochBundle_δ_polyTime k hid
  have _ := encLocalEpochBundle_u_polyTime k hid
  have hxWin := encLocalEpochBundle_xWin_polyTime k hid
  have huRaw := encLocalEpochBundle_uRaw_polyTime k hid
  have _ := encLocalEpochBundle_ctrlPredOpt_polyTime k hid
  have _ := encLocalEpochBundle_workPredOpt_polyTime k hid
  have hdec := (decoderEpochView k State).computableInPolyTime
  have hJshift : ComputableInPolyTime
      (fun B : LocalEpochBundle k => Function.update B.J none (min (B.J none) 1))
      eB (encPi encIntBin) :=
    ComputableInPolyTime.pi_update hJ
      ((by polytime : ComputableInPolyTime
        (fun B : LocalEpochBundle k => if B.J none ≤ 1 then B.J none else 1)
        eB encIntBin).of_enc_eq fun B => by simp [min_def]) none
  have hcIn : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        if B.u = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
        else ((decoderEpochView k State).decode (B.ctrlPredOpt.getD [])).ctrl)
      eB encControlData := by
    have _ := encEpochView_ctrl_polyTime (hdec.comp (by polytime : ComputableInPolyTime
      (fun B : LocalEpochBundle k => B.ctrlPredOpt.getD []) eB encBits))
    polytime
  have hstep := MultiTapePTM.computableInPolyTime_localIntervalStepData
    (MultiTapePTM.ofDeterministic M)
    (encIntervalData_mk_polyTime hxWin hb hJshift hδ hcIn
      (computableInPolyTime_assembleWorkWindow State)
      (encEpochView_ctrl_polyTime (hdec.comp huRaw))
      (encEpochView_win_polyTime (hdec.comp huRaw)))
    ((ComputableInPolyTime.bitsReplicate false).comp hb)
  have hallW : ComputableInPolyTime
      (fun B : LocalEpochBundle k => (List.finRange k).all fun h =>
        (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) eB encBool :=
    ComputableInPolyTime.allConst _ fun _ _ => ComputableInPolyTime.allConst _ fun _ _ => by
      polytime
  exact (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hb (.const 0)) (.const false)
    ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome
      (encLocalEpochBundle_ctrlPredOpt_polyTime k hid))).ite (.const false)
      ((ComputableInPolyTime.bool_not.comp hallW).ite (.const false) hstep))).of_enc_eq
    fun _ => rfl

/-- Linear-time `ComputableInOWithOutput` certificate for `unpackPPST`. -/
lemma unpackPPST_inO :
    ComputableInOWithOutput unpackPPST (encProd encBits encSigmaFourWitness) encPPSTUnpacked
      (fun q => (encProd encBits encSigmaFourWitness q).length)
      (fun q => (encProd encBits encSigmaFourWitness q).length) := by
  have hx := ComputableInOWithOutput.fst encBits encSigmaFourWitness
  have hw := ComputableInOWithOutput.snd encBits encSigmaFourWitness
  have hu₁ := encSigmaFourWitness_u₁_inO.comp_linear hw
  have hu₃ := encSigmaFourWitness_u₃_inO.comp_linear hw
  have hunf : ComputableInOWithOutput undelimit encBits encBits List.length List.length :=
    ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)
  have hdrp : ComputableInOWithOutput dropDelimited encBits encBits List.length List.length :=
    ComputableInOWithOutput.of_linear (.of_dropDelimited fun _ => rfl)
  have hfr : ComputableInOWithOutput frames encBits (encList encBits) List.length List.length :=
    computableInDegree_frames.inO_one
  have hr₁ := hdrp.comp_linear hu₁
  have hr₂ := hdrp.comp_linear hr₁
  exact inO_mono_len (encPPSTUnpacked_mk_inO hx
    (ComputableInOWithOutput.bitsToNat.comp_linear (hunf.comp_linear hu₁))
    (hfr.comp_linear (hunf.comp_linear hr₁))
    (hfr.comp_linear (hunf.comp_linear hr₂))
    (hfr.comp_linear (hdrp.comp_linear hr₂))
    (hfr.comp_linear (hunf.comp_linear hu₃))
    (hfr.comp_linear (hdrp.comp_linear hu₃))
    (ComputableInOWithOutput.bitsToNat.comp_linear (encSigmaFourWitness_w₂_inO.comp_linear hw))
    (ComputableInOWithOutput.bitsToNat.comp_linear (encSigmaFourWitness_w₄_inO.comp_linear hw)))
    16 fun _ => by omega

/-! ### Part 3: `ppstBudget` and `HasPPSTBudget` combinator algebra -/

private def HasPPSTBudget {α β : Type} (encIn : α ↪ List Bool) (toU : α → PPSTUnpacked)
    (P : α → Prop) (encOut : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ (T S : α → ℕ), ComputableInOWithOutput f encIn encOut T S ∧
    ∃ (C dScan dLoc : ℕ), ∀ a, P a → T a ≤ C * ppstBudget dScan dLoc (toU a)

private abbrev HasPPSTBudgetU {β : Type} (P : PPSTUnpacked → Prop)
    (encOut : β ↪ List Bool) (f : PPSTUnpacked → β) : Prop :=
  HasPPSTBudget encPPSTUnpacked (fun U => U) P encOut f

section HasPPSTBudget

variable {α β γ : Type} {encIn : α ↪ List Bool} {toU : α → PPSTUnpacked}
  {P Q : α → Prop} {PU : PPSTUnpacked → Prop} {encOut encB encMid : β ↪ List Bool}

private lemma one_le_ppstBudget (dS dL : ℕ) (U : PPSTUnpacked) : 1 ≤ ppstBudget dS dL U :=
  (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

private lemma encLen_le_ppstBudget (dS dL : ℕ) (U : PPSTUnpacked) :
    (encPPSTUnpacked U).length ≤ ppstBudget dS dL U :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private lemma le_mul_ppstBudget_mono {T C C' dS dS' dL dL' : ℕ} {U : PPSTUnpacked}
    (hT : T ≤ C * ppstBudget dS dL U) (hC : C ≤ C') (hS : dS ≤ dS') (hL : dL ≤ dL') :
    T ≤ C' * ppstBudget dS' dL' U :=
  hT.trans (Nat.mul_le_mul hC (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hS)) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hL)))

private lemma ppstBudget_add_le {T₁ T₂ C₁ C₂ dS₁ dS₂ dL₁ dL₂ : ℕ} {U : PPSTUnpacked}
    (h₁ : T₁ ≤ C₁ * ppstBudget dS₁ dL₁ U) (h₂ : T₂ ≤ C₂ * ppstBudget dS₂ dL₂ U) :
    T₁ + T₂ ≤ (C₁ + C₂) * ppstBudget (max dS₁ dS₂) (max dL₁ dL₂) U := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (le_mul_ppstBudget_mono h₁ le_rfl (le_max_left _ _) (le_max_left _ _))
    (le_mul_ppstBudget_mono h₂ le_rfl (le_max_right _ _) (le_max_right _ _))

private lemma PPSTUnpacked.q_le_encLen (U : PPSTUnpacked) :
    U.σFrames.length ≤ (encPPSTUnpacked U).length :=
  (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)

private lemma HasPPSTBudget.mono_pred {f : α → β}
    (hf : HasPPSTBudget encIn toU P encOut f) (hQP : ∀ a, Q a → P a) :
    HasPPSTBudget encIn toU Q encOut f :=
  let ⟨T, S, hfO, C, dS, dL, hT⟩ := hf
  ⟨T, S, hfO, C, dS, dL, fun a ha => hT a (hQP a ha)⟩

private lemma HasPPSTBudget.of_enc_eq {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : HasPPSTBudget encIn toU P encB f) (heq : ∀ a, encC (g a) = encB (f a)) :
    HasPPSTBudget encIn toU P encC g :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hfO.of_enc_eq heq, hB⟩

private lemma HasPPSTBudget.of_linear {f : α → β}
    (hf : ComputableInOWithOutput f encIn encOut (fun a => (encIn a).length)
      (fun a => (encIn a).length))
    {K : ℕ} (hK : ∀ a, P a → (encIn a).length ≤ K * (encPPSTUnpacked (toU a)).length + K) :
    HasPPSTBudget encIn toU P encOut f :=
  ⟨_, _, hf, 2 * K, 0, 0, fun a ha => by
    nlinarith [hK a ha, encLen_le_ppstBudget 0 0 (toU a), one_le_ppstBudget 0 0 (toU a)]⟩

private lemma HasPPSTBudget.of_linearU {f : PPSTUnpacked → β}
    (hf : ComputableInOWithOutput f encPPSTUnpacked encOut
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length)) :
    HasPPSTBudgetU PU encOut f :=
  .of_linear hf (K := 1) fun _ _ => by omega

private lemma HasPPSTBudget.constU (c : β) : HasPPSTBudgetU PU encOut (fun _ => c) :=
  .of_linearU (ComputableInOWithOutput.const c)

private lemma HasPPSTBudget.comp_linear {encOut : γ ↪ List Bool} {g : β → γ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f)
    (hg : ComputableInOWithOutput g encMid encOut (fun b => (encMid b).length)
      (fun b => (encMid b).length)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hg.comp_linear hfO, hB⟩

private lemma HasPPSTBudget.not' {f : α → Bool} (hf : HasPPSTBudget encIn toU P encBool f) :
    HasPPSTBudget encIn toU P encBool (fun a => !f a) :=
  let ⟨T, S, hfO, hB⟩ := hf
  ⟨T, S, hfO.not', hB⟩

private lemma HasPPSTBudget.prod {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : HasPPSTBudget encIn toU P encB f) (hg : HasPPSTBudget encIn toU P encC g) :
    HasPPSTBudget encIn toU P (encProd encB encC) (fun a => (f a, g a)) :=
  let ⟨_, _, hfO, _, _, _, h₁⟩ := hf
  let ⟨_, _, hgO, _, _, _, h₂⟩ := hg
  ⟨_, _, hfO.prod hgO, _, _, _, fun a ha => ppstBudget_add_le (h₁ a ha) (h₂ a ha)⟩

private lemma HasPPSTBudget.comp {encOut : γ ↪ List Bool} {g : β → γ} {Tg Sg : β → ℕ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f) (hg : ComputableInOWithOutput g encMid encOut Tg Sg)
    {Cg dSg dLg : ℕ} (hTg : ∀ a, P a → Tg (f a) ≤ Cg * ppstBudget dSg dLg (toU a)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) :=
  let ⟨_, _, hfO, _, _, _, hTf⟩ := hf
  ⟨_, _, hg.comp hfO, _, _, _, fun a ha => ppstBudget_add_le (hTf a ha) (hTg a ha)⟩

private lemma HasPPSTBudget.comp_poly {encOut : γ ↪ List Bool} {g : β → γ} {f : α → β}
    (hf : HasPPSTBudget encIn toU P encMid f) (hg : ComputableInPolyTime g encMid encOut)
    {M : ℕ} (hlen : ∀ a, P a →
      (encMid (f a)).length + 1 ≤ M * ((toU a).b + (toU a).σFrames.length.size + 1)) :
    HasPPSTBudget encIn toU P encOut (fun a => g (f a)) := by
  obtain ⟨Tg, _, hTg, -, hgO⟩ := hg.exists_computableInO
  obtain ⟨c, d, hc⟩ := hTg.exists_le
  refine hf.comp hgO (Cg := c * M ^ d) (dSg := 0) (dLg := d) fun a ha => ?_
  have hpow := (Nat.pow_le_pow_left (hlen a ha) d).trans_eq (mul_pow _ _ d)
  exact ((hc (f a)).trans (Nat.mul_le_mul_left c hpow)).trans_eq (Nat.mul_assoc _ _ _).symm |>.trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

private lemma HasPPSTBudget.comp_fst {encC : γ ↪ List Bool}
    {P : PPSTUnpacked × β → Prop} {f : PPSTUnpacked → γ}
    (hf : HasPPSTBudgetU PU encC f) (hQ : ∀ q, P q → PU q.1)
    {K : ℕ} (hK : ∀ q, P q →
      (encProd encPPSTUnpacked encB q).length ≤ K * (encPPSTUnpacked q.1).length + K) :
    HasPPSTBudget (encProd encPPSTUnpacked encB) Prod.fst P encC (fun q => f q.1) := by
  obtain ⟨_, _, hfO, Cf, dS, dL, hTf⟩ := hf
  exact (HasPPSTBudget.of_linear (ComputableInOWithOutput.fst encPPSTUnpacked encB) hK).comp hfO
    (Cg := Cf) (dSg := dS) (dLg := dL) fun q hq => hTf q.1 (hQ q hq)

private lemma HasPPSTBudget.ite {c : α → Bool} {t e : α → β}
    (hc : HasPPSTBudget encIn toU P encBool c)
    (ht : HasPPSTBudget encIn toU (fun a => P a ∧ c a = true) encOut t)
    (he : HasPPSTBudget encIn toU (fun a => P a ∧ c a = false) encOut e) :
    HasPPSTBudget encIn toU P encOut (fun a => if c a then t a else e a) := by
  obtain ⟨_, _, hcO, Cc, dSc, dLc, hTc⟩ := hc
  obtain ⟨_, _, htO, Ct, dSt, dLt, hTt⟩ := ht
  obtain ⟨_, _, heO, Ce, dSe, dLe, hTe⟩ := he
  refine ⟨_, _, hcO.ite htO heO, Cc + max Ct Ce, max dSc (max dSt dSe),
    max dLc (max dLt dLe), fun a ha => ?_⟩
  rw [Nat.add_mul]
  refine Nat.add_le_add
    (le_mul_ppstBudget_mono (hTc a ha) le_rfl (le_max_left _ _) (le_max_left _ _)) ?_
  cases hca : c a <;>
    exact le_mul_ppstBudget_mono (by first | exact hTe a ⟨ha, hca⟩ | exact hTt a ⟨ha, hca⟩)
      (by omega) (by omega) (by omega)

private lemma HasPPSTBudget.ite_not_decide {p : α → Prop} [DecidablePred p] {t e : α → β}
    (hc : HasPPSTBudget encIn toU P encBool (fun a => decide (p a)))
    (ht : HasPPSTBudget encIn toU (fun a => P a ∧ ¬ p a) encOut t)
    (he : HasPPSTBudget encIn toU (fun a => P a ∧ p a) encOut e) :
    HasPPSTBudget encIn toU P encOut (fun a => if !(p a) then t a else e a) :=
  (hc.not'.ite (ht.mono_pred fun _ h => ⟨h.1, of_decide_eq_false (by simpa using h.2)⟩)
    (he.mono_pred fun _ h => ⟨h.1, of_decide_eq_true (by simpa using h.2)⟩)).of_enc_eq fun a => by
      by_cases hp : p a <;> simp [hp]

private lemma HasPPSTBudget.optionElim {encC : γ ↪ List Bool}
    {value : PPSTUnpacked → Option β} {fallback : PPSTUnpacked → γ} {body : PPSTUnpacked → β → γ}
    (hval : HasPPSTBudgetU PU (encSilentOption encB) value)
    (hfb : HasPPSTBudgetU (fun U => PU U ∧ value U = none) encC fallback)
    (hbody : HasPPSTBudget (encProd encPPSTUnpacked encB) Prod.fst
      (fun q => PU q.1 ∧ value q.1 = some q.2) encC (fun q => body q.1 q.2)) :
    HasPPSTBudgetU PU encC (fun U => (value U).elim (fallback U) (body U)) := by
  obtain ⟨Tv, _, hvO, Cv, dSv, dLv, hTv⟩ := hval
  obtain ⟨Tf, _, hfO, Cf, dSf, dLf, hTf⟩ := hfb
  obtain ⟨Tb, _, hbO, Cb, dSb, dLb, hTb⟩ := hbody
  let dS := max dSv (max dSf dSb)
  let dL := max dLv (max dLf dLb)
  refine ⟨_, _, ComputableInOWithOutput.optionElimWithInput hvO hfO hbO,
    2 * Cv + 1 + max Cf Cb, dS, dL, fun U hU => ?_⟩
  have h1 : Tv U ≤ Cv * ppstBudget dS dL U :=
    le_mul_ppstBudget_mono (hTv U hU) le_rfl (le_max_left _ _) (le_max_left _ _)
  have hbr : (value U).elim (Tf U) (fun b => Tb (U, b)) ≤ max Cf Cb * ppstBudget dS dL U := by
    cases hvu : value U with
    | none => exact le_mul_ppstBudget_mono (hTf U ⟨hU, hvu⟩) (by omega) (by omega) (by omega)
    | some b => exact le_mul_ppstBudget_mono (hTb (U, b) ⟨hU, hvu⟩) (by omega) (by omega) (by omega)
  dsimp only
  nlinarith [encLen_le_ppstBudget dS dL U]

private lemma HasPPSTBudget.pi {ι : Type} [Fintype ι] {f : PPSTUnpacked → ι → β}
    (hf : ∀ i, HasPPSTBudgetU PU encB (fun U => f U i)) :
    HasPPSTBudgetU PU (encPi encB) f := by
  choose T S hO C dS dL hT using hf
  let dSmax := Finset.univ.sup dS
  let dLmax := Finset.univ.sup dL
  refine ⟨_, _, ComputableInOWithOutput.pi hO, 1 + ∑ i, C i, dSmax, dLmax, fun U hU => ?_⟩
  rw [Nat.add_mul, one_mul, Finset.sum_mul]
  exact Nat.add_le_add (encLen_le_ppstBudget dSmax dLmax U) (Finset.sum_le_sum fun i _ =>
    le_mul_ppstBudget_mono (hT i U hU) le_rfl (Finset.le_sup (Finset.mem_univ i))
      (Finset.le_sup (Finset.mem_univ i)))

private lemma HasPPSTBudget.listLength {f : PPSTUnpacked → List (List Bool)}
    (hf : HasPPSTBudgetU PU (encList encBits) f) :
    HasPPSTBudgetU PU encNat (fun U => (f U).length) :=
  hf.comp_linear (ComputableInOWithOutput.listLengthBin encBits)

private lemma HasPPSTBudget.natLt {f g : PPSTUnpacked → ℕ}
    (hf : HasPPSTBudgetU PU encNat f) (hg : HasPPSTBudgetU PU encNat g) :
    HasPPSTBudgetU PU encBool (fun U => decide (f U < g U)) :=
  (hf.prod hg).comp_linear (ComputableInOWithOutput.of_linear ComputableInDegree.natLt)

private lemma HasPPSTBudget.natLe {f g : PPSTUnpacked → ℕ}
    (hf : HasPPSTBudgetU PU encNat f) (hg : HasPPSTBudgetU PU encNat g) :
    HasPPSTBudgetU PU encBool (fun U => decide (f U ≤ g U)) :=
  (hf.prod hg).comp_linear (ComputableInOWithOutput.of_linear ComputableInDegree.natLe)

private lemma HasPPSTBudget.isZero {f : PPSTUnpacked → ℕ} (hf : HasPPSTBudgetU PU encNat f) :
    HasPPSTBudgetU PU encBool (fun U => decide (f U = 0)) :=
  hf.comp_linear (ComputableInOWithOutput.natIsZero'
    (ComputableInOWithOutput.of_eq (encIn := encNat) fun _ => rfl))

private lemma HasPPSTBudget.subOne {f : PPSTUnpacked → ℕ}
    (hf : HasPPSTBudgetU PU encNat f) (hbound : ∀ U, PU U → f U ≤ U.σFrames.length) :
    HasPPSTBudgetU PU encNat (fun U => f U - 1) :=
  hf.comp_poly (show ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat by polytime) (M := 1)
    fun U hU => by
      rw [length_encNat_eq_size, one_mul]
      have := Nat.size_le_size (hbound U hU)
      omega

end HasPPSTBudget

private lemma ppst_scan_step_le {U : PPSTUnpacked} {len m a B d M K : ℕ}
    (hlen : len ≤ K * (encPPSTUnpacked U).length + K)
    (hm : m ≤ M * (U.σFrames.length + 1))
    (ha : a ≤ B * (U.σFrames.length.size + 1)) :
    len + m * a ^ d ≤ (M * B ^ d + 2 * K) * ppstBudget d 0 U := by
  have hS : (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ d ≤ ppstBudget d 0 U :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hpow : m * a ^ d ≤ M * B ^ d * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ d) :=
    (Nat.mul_le_mul hm ((Nat.pow_le_pow_left ha d).trans_eq (mul_pow B _ d))).trans_eq
      (by ac_rfl)
  nlinarith [encLen_le_ppstBudget d 0 U, one_le_ppstBudget d 0 U,
    Nat.zero_le (M * B ^ d), Nat.zero_le K]

private lemma PPSTUnpacked.Honest.idxA_setup {k Cv : ℕ} {U : PPSTUnpacked}
    (hU : U.Honest k Cv) (hiA : U.idxA < U.AIdx.length) :
    U.idxA ≤ (encPPSTUnpacked U).length ∧
    ofBits (fetchAt U.AIdx U.idxA) < U.σFrames.length ∧
    ∀ head, ((scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos head).natAbs ≤
      U.σFrames.length :=
  ⟨hiA.le.trans (hU.aIdx_len.trans U.q_le_encLen),
    hU.aIdx_lt _ (fetchAt_eq_getElem hiA ▸ List.getElem_mem hiA),
    (scanPosAt_spec k U.σFrames (ofBits (fetchAt U.AIdx U.idxA))).1⟩

private lemma PPSTUnpacked.Honest.idxJ_setup {k Cv : ℕ} {U : PPSTUnpacked}
    (hU : U.Honest k Cv) (hiJ : U.idxJ < U.JIdx.length) :
    U.idxJ ≤ (encPPSTUnpacked U).length ∧
    ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length :=
  ⟨hiJ.le.trans (hU.jIdx_len.trans U.q_le_encLen),
    hU.jIdx_lt _ (fetchAt_eq_getElem hiJ ▸ List.getElem_mem hiJ)⟩

private lemma HasPPSTBudget.fetchAt {P : PPSTUnpacked → Prop}
    {xs : PPSTUnpacked → List (List Bool)} {idx : PPSTUnpacked → ℕ}
    (hxs : ComputableInOWithOutput xs encPPSTUnpacked (encList encBits)
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length))
    (hidx : ComputableInOWithOutput idx encPPSTUnpacked encNat
      (fun U => (encPPSTUnpacked U).length) (fun U => (encPPSTUnpacked U).length))
    (hxsN : ∀ U, P U → (encList encBits (xs U)).length ≤ (encPPSTUnpacked U).length)
    (hidxN : ∀ U, P U → idx U ≤ (encPPSTUnpacked U).length) :
    HasPPSTBudgetU P encBits (fun U => fetchAt (xs U) (idx U)) :=
  ((HasPPSTBudget.of_linearU hxs).prod (.of_linearU hidx)).comp fetchAt_inO (Cg := 6) (dSg := 0)
    (dLg := 0) fun U hU => by
      have h1 := (length_encNat_le_self (idx U)).trans (hidxN U hU)
      have hxsL := hxsN U hU
      have hidxL := hidxN U hU
      have hpair : (encProd (encList encBits) encNat (xs U, idx U)).length ≤
          4 * (encPPSTUnpacked U).length + 1 := by enc_len
      have h1b := one_le_ppstBudget 0 0 U
      dsimp only [ppstBudget] at h1b ⊢
      omega

private lemma ppstIdxA_u_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      encNat (fun U => ofBits (fetchAt U.AIdx U.idxA)) :=
  (HasPPSTBudget.fetchAt encPPSTUnpacked_AIdx_inO encPPSTUnpacked_idxA_inO
    (fun U _ => encPPSTUnpacked_AIdx_length_le U)
    fun _ ⟨hU, hiA⟩ => (hU.idxA_setup hiA).1).comp_linear ComputableInOWithOutput.bitsToNat

private lemma ppstIdxJ_v_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length)
      encNat (fun U => ofBits (fetchAt U.JIdx U.idxJ)) :=
  (HasPPSTBudget.fetchAt encPPSTUnpacked_JIdx_inO encPPSTUnpacked_idxJ_inO
    (fun U _ => encPPSTUnpacked_JIdx_length_le U)
    fun _ ⟨hU, hiJ⟩ => (hU.idxJ_setup hiJ).1).comp_linear ComputableInOWithOutput.bitsToNat

private lemma ppstScanPos_budget (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length) (encScanPosState k)
      (fun U => scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames) := by
  obtain ⟨dPos, hPos⟩ := scanPosAt_inO k
  let Cmv := Nat.card (MoveVec k) + 8
  refine ((ppstIdxA_u_budget k Cv).prod (.of_linearU encPPSTUnpacked_σFrames_inO)).comp hPos
    (Cg := 1 * (Cmv + 2) ^ dPos + 2 * 4) (dSg := dPos) (dLg := 0) fun U ⟨hU, hiA⟩ => ?_
  have hu_lt := (hU.idxA_setup hiA).2.1
  have hσ_len := encPPSTUnpacked_σFrames_length_le U
  have hqN := U.q_le_encLen
  have h1 := (length_encNat_le_self _).trans hu_lt.le
  have hlen : (encProd encNat (encList encBits)
      (ofBits (fetchAt U.AIdx U.idxA), U.σFrames)).length ≤
      4 * (encPPSTUnpacked U).length + 4 := by enc_len
  exact ppst_scan_step_le hlen (by rw [one_mul]) (by
    dsimp only [Cmv]
    nlinarith [Nat.size_le_size hu_lt.le, hU.σFrames_max, Nat.zero_le (Nat.card (MoveVec k))])

private lemma HasPPSTBudget.lookupInTableGuard {P : PPSTUnpacked → Prop}
    {key : PPSTUnpacked → ℕ} {idx views : PPSTUnpacked → List (List Bool)}
    {guard : PPSTUnpacked × List Bool → Bool} {next : PPSTUnpacked → Bool}
    (hkey : HasPPSTBudgetU P encNat key)
    (hidx : HasPPSTBudgetU P (encList encBits) idx)
    (hviews : HasPPSTBudgetU P (encList encBits) views)
    (hbound : ∀ U, P U →
      (idx U).length ≤ U.σFrames.length ∧ key U ≤ U.σFrames.length ∧
      listMax List.length (idx U) ≤ U.σFrames.length.size ∧
      (encList encBits (idx U)).length ≤ (encPPSTUnpacked U).length ∧
      (encList encBits (views U)).length ≤ (encPPSTUnpacked U).length)
    (hguard : (∀ q : PPSTUnpacked × List Bool,
        P q.1 ∧ lookupInTable (key q.1) (idx q.1) (views q.1) = some q.2 →
        (encProd encPPSTUnpacked encBits q).length ≤ 3 * (encPPSTUnpacked q.1).length + 3) →
      HasPPSTBudget (encProd encPPSTUnpacked encBits) Prod.fst
        (fun q => P q.1 ∧ lookupInTable (key q.1) (idx q.1) (views q.1) = some q.2)
        encBool guard)
    (hnext : HasPPSTBudgetU P encBool next) :
    HasPPSTBudgetU P encBool (fun U =>
      (lookupInTable (key U) (idx U) (views U)).elim false fun raw =>
        if !guard (U, raw) then false else next U) := by
  obtain ⟨dLk, hLk⟩ := lookupInTable_inO
  have hval : HasPPSTBudgetU P (encSilentOption encBits)
      (fun U => lookupInTable (key U) (idx U) (views U)) := by
    refine ((hkey.prod (hidx.prod hviews)).of_enc_eq
        (encC := encTableLookupIn) (g := fun U => ⟨key U, idx U, views U⟩) fun _ => rfl).comp
      hLk (Cg := 1 * 3 ^ dLk + 2 * 8) (dSg := dLk) (dLg := 0) fun U hU => ?_
    obtain ⟨hidx_len, hkey_le, hmax, hidxN, hviewsN⟩ := hbound U hU
    have hqN := U.q_le_encLen
    have h1 := (length_encNat_le_self (key U)).trans hkey_le
    have hlen : (encTableLookupIn ⟨key U, idx U, views U⟩).length ≤
        8 * (encPPSTUnpacked U).length + 8 := by
      enc_len [encTableLookupIn_apply, encTableLookupInFields]
    exact ppst_scan_step_le hlen (by nlinarith) (by
      dsimp only
      have := Nat.size_le_size hidx_len
      have := Nat.size_le_size hkey_le
      omega)
  have hpair (q : PPSTUnpacked × List Bool)
      (hq : P q.1 ∧ lookupInTable (key q.1) (idx q.1) (views q.1) = some q.2) :
      (encProd encPPSTUnpacked encBits q).length ≤ 3 * (encPPSTUnpacked q.1).length + 3 := by
    have hN : q.2.length ≤ (encPPSTUnpacked q.1).length :=
      (lookupInTable_mem_or_nil hq.2).elim (fun h => by simp [h]) fun hmem =>
        (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
          (views q.1) q.2 hmem).trans (hbound q.1 hq.1).2.2.2.2
    enc_len
  exact hval.optionElim (.constU false)
    ((hguard hpair).not'.ite
      (.of_linear (ComputableInOWithOutput.const false) fun q h => hpair q h.1)
      (hnext.comp_fst (fun _ h => h.1.1) fun q h => hpair q h.1))

private lemma HasPPSTBudget.lookupProvider {α : Type} {k Cv : ℕ} {encIn : α ↪ List Bool}
    {toU : α → PPSTUnpacked} {P : α → Prop} {key : α → ℕ}
    (hU_in : HasPPSTBudget encIn toU P encPPSTUnpacked toU)
    (hkey : HasPPSTBudget encIn toU P encNat key)
    (hbound : ∀ a, P a → (toU a).Honest k Cv ∧ key a ≤ (toU a).σFrames.length) :
    HasPPSTBudget encIn toU P (encOption encBits)
      (fun a => lookupProvider (key a) (toU a).JIdx (toU a).JViews
        (toU a).AIdx (toU a).AViews) := by
  obtain ⟨dPr, hPr⟩ := lookupProvider_inO
  have hargs := hkey.prod ((hU_in.comp_linear encPPSTUnpacked_JIdx_inO).prod
    ((hU_in.comp_linear encPPSTUnpacked_JViews_inO).prod
      ((hU_in.comp_linear encPPSTUnpacked_AIdx_inO).prod
        (hU_in.comp_linear encPPSTUnpacked_AViews_inO))))
  refine (hargs.of_enc_eq (encC := encProviderLookupIn)
      (g := fun a => ⟨key a, (toU a).JIdx, (toU a).JViews, (toU a).AIdx, (toU a).AViews⟩)
      fun _ => rfl).comp hPr
    (Cg := 2 * 5 ^ dPr + 2 * 16) (dSg := dPr) (dLg := 0) fun a ha => ?_
  obtain ⟨hU, ht⟩ := hbound a ha
  set U := toU a
  have hqN := U.q_le_encLen
  have h1 := (length_encNat_le_self (key a)).trans ht
  have hlen : (encProviderLookupIn ⟨key a, U.JIdx, U.JViews, U.AIdx, U.AViews⟩).length ≤
      16 * (encPPSTUnpacked U).length + 16 := by
    enc_len [encPPSTUnpacked_apply, encProviderLookupIn_apply, encProviderLookupInFields] at hqN ⊢
  exact ppst_scan_step_le hlen
    (by
      have := hU.jIdx_len
      have := hU.aIdx_len
      dsimp only [U] at *
      omega)
    (by
      have := Nat.size_le_size hU.jIdx_len
      have := Nat.size_le_size hU.aIdx_len
      have := Nat.size_le_size ht
      have := hU.jIdx_max
      have := hU.aIdx_max
      dsimp only [U] at *
      omega)

private lemma ppstScanPrev_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length) (encPi encPrevEntry)
      (fun U => scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
        (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
        U.σFrames) := by
  obtain ⟨dPrv, hPrv⟩ := scanPrevAt_inO k
  let Cmv := Nat.card (MoveVec k) + 8
  let B := Cmv + 3 * (k + 1) + 2
  have hJuWork :=
    ((ppstScanPos_budget k Cv).comp_linear (encScanPosState_savedPos_inO k)).comp_linear
      (ComputableInOWithOutput.pi_gather encIntBin (fun h : Fin k => some h))
  have hQuery := ((ppstIdxA_u_budget k Cv).prod
      (hJuWork.prod (.of_linearU encPPSTUnpacked_σFrames_inO))).of_enc_eq
      (encC := encScanPrevQuery k)
      (g := fun U => ⟨ofBits (fetchAt U.AIdx U.idxA),
        fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h),
        U.σFrames⟩) fun _ => by
        simp only [encScanPrevQuery_apply, encScanPrevQueryFields]
        rfl
  refine hQuery.comp hPrv
    (Cg := 1 * B ^ dPrv + 2 * (8 * (k + 1) + 8)) (dSg := dPrv) (dLg := 0) fun U ⟨hU, hiA⟩ => ?_
  obtain ⟨_, hu_lt, hsp_abs⟩ := hU.idxA_setup hiA
  set q := U.σFrames.length
  set u := ofBits (fetchAt U.AIdx U.idxA)
  set sp := scanPosAt k u U.σFrames
  have hσ_len := encPPSTUnpacked_σFrames_length_le U
  have hqN := U.q_le_encLen
  have hQS_le_N : q.size ≤ (encPPSTUnpacked U).length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hqN
  have hJuWork_len : (encPi encIntBin (fun h : Fin k => sp.savedPos (some h))).length ≤
      3 * ((k + 1) * (q.size + 1)) := by
    have h := length_encPi_intBin_le_of_size (f := fun h : Fin k => sp.savedPos (some h))
      (B := q.size) fun h => Nat.size_le_size (hsp_abs (some h))
    rw [Fintype.card_fin] at h
    nlinarith
  have h1 := (length_encNat_le_self u).trans hu_lt.le
  have hraw : (encScanPrevQuery k ⟨u, fun h => sp.savedPos (some h), U.σFrames⟩).length ≤
      8 * (encPPSTUnpacked U).length + 8 + 8 * ((k + 1) * (q.size + 1)) := by
    enc_len [encScanPrevQuery_apply, encScanPrevQueryFields]
  exact ppst_scan_step_le (by nlinarith) (by rw [one_mul]) (by
    dsimp only [B, Cmv]
    nlinarith [Nat.size_le_size hu_lt.le, hU.σFrames_max, Nat.zero_le (Nat.card (MoveVec k))])

/-! ### Part 4: Local bundle size bound and `ppstCore_inO` -/

private lemma PPSTUnpacked.Honest.lookupProvider_encLen_le {k Cv : ℕ} {U : PPSTUnpacked}
    (hU : U.Honest k Cv) (t : ℕ) :
    (encOption encBits (lookupProvider t U.JIdx U.JViews U.AIdx U.AViews)).length ≤
      Cv * (U.b + 1) + 2 := by
  cases hc : lookupProvider t U.JIdx U.JViews U.AIdx U.AViews with
  | none => simp
  | some r =>
    have hr : r.length ≤ Cv * (U.b + 1) :=
      (lookupProvider_mem_or_nil hc).elim (fun h => by simp [h])
        (fun h => h.elim (hU.jViews_len _) (hU.aViews_len _))
    enc_len [encOption_some]

private lemma length_encLocalEpochBundle_le {k Cv : ℕ} (U : PPSTUnpacked)
    (hU : U.Honest k Cv) (hiA_lt : U.idxA < U.AIdx.length) :
    (encLocalEpochBundle k (ppstLocalBundle k U)).length + 1 ≤
      (64 * (k + 1) * (Cv + 4) + 64 * (Nat.card (MoveVec k) + 8) + 64) *
        (U.b + U.σFrames.length.size + 1) := by
  obtain ⟨_, hu_lt_q, hsp_abs⟩ := hU.idxA_setup hiA_lt
  set QS := U.σFrames.length.size
  set S := U.b + QS + 1
  set P := (k + 1) * (Cv + 4) * S
  set B := ppstLocalBundle k U
  have hS_eq : S = U.b + QS + 1 := rfl
  have hKS_P : 4 * ((k + 1) * S) ≤ P := by
    have := Nat.mul_le_mul_right ((k + 1) * S) (by omega : 4 ≤ Cv + 4)
    dsimp only [P]
    linarith
  have hCvS_P : Cv * (U.b + 1) ≤ P :=
    (by nlinarith [Nat.zero_le Cv, Nat.zero_le S] : Cv * (U.b + 1) ≤ (Cv + 4) * S).trans <|
      (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 1)).trans_eq (by
        dsimp only [P]
        ring)
  have hJuPi_len : (encPi encIntBin B.J).length ≤ P := by
    have h : (encPi encIntBin B.J).length ≤ (k + 1) * (2 * (QS + 1) + 1) := by
      simpa only [Fintype.card_option, Fintype.card_fin] using
        length_encPi_intBin_le_of_size (f := B.J) (B := QS) fun head =>
          Nat.size_le_size (hsp_abs head)
    have : (k + 1) * (2 * (QS + 1) + 1) ≤ 3 * ((k + 1) * S) := by nlinarith [Nat.zero_le k]
    omega
  have hprev_len : (encPi encPrevEntry B.prev).length ≤ 13 * P := by
    have h := length_encPi_fin_prod3_le encPrevEntry B.prev (B := 2 * QS + 8) fun hd => by
      cases hpv : B.prev hd with
      | none => simp [encPrevEntry]
      | some p' =>
        have hsz := Nat.size_le_size (scanPrevAt_lt_length U.σFrames hu_lt_q hd hpv).le
        have hf3 : (encFinite (Fin 3) p'.2).length < 3 :=
          Nat.lt_of_lt_of_eq (length_encFinite_lt p'.2) (Nat.card_fin 3)
        enc_len [encPrevEntry, encOption_some, length_encNat_eq_size]
    have : 3 * k * (2 * (2 * QS + 8) + 1) ≤ 51 * ((k + 1) * S) := by
      nlinarith [Nat.zero_le k, Nat.zero_le QS, Nat.zero_le U.b]
    omega
  have hwork_len : (encPi (encOption encBits) B.workPredOpt).length ≤ 15 * P := by
    have h := length_encPi_fin_prod3_le (encOption encBits) B.workPredOpt
      (B := Cv * (U.b + 1) + 2) fun hd => by
        dsimp only [B, ppstLocalBundle]
        cases scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
          (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
          U.σFrames hd with
        | none => simp
        | some p' => exact hU.lookupProvider_encLen_le p'.1
    have h1 : 2 * (Cv * (U.b + 1) + 2) + 1 ≤ 5 * ((Cv + 4) * S) := by nlinarith [Nat.zero_le S]
    have := Nat.mul_le_mul (by omega : 3 * k ≤ 3 * (k + 1)) h1
    exact (h.trans this).trans_eq (by
      dsimp only [P]
      ring)
  have hδ_len : (encFinite (MoveVec k) B.δ).length < (Nat.card (MoveVec k) + 8) * S :=
    (length_encFinite_lt B.δ).trans_le (by nlinarith [Nat.zero_le (Nat.card (MoveVec k))])
  have hu_len : (encNat B.u).length ≤ QS :=
    (length_encNat_eq_size B.u).trans_le (Nat.size_le_size hu_lt_q.le)
  have hxW_len : B.xWin.length ≤ 3 * U.b := List.length_take_le _ _
  have huRaw_len : B.uRaw.length ≤ Cv * (U.b + 1) := fetchAt_length_le hU.aViews_len
  have hctrl_len : (encOption encBits B.ctrlPredOpt).length ≤ Cv * (U.b + 1) + 2 := by
    change (encOption encBits (ppstCtrlOpt U)).length ≤ _
    simp only [ppstCtrlOpt]
    split_ifs
    · simp
    · exact hU.lookupProvider_encLen_le _
  have htot : (encLocalEpochBundle k B).length ≤
      2 * U.b + 2 * (encPi encIntBin B.J).length + 2 * (encFinite (MoveVec k) B.δ).length +
      2 * (encNat B.u).length + 2 * (encPi encPrevEntry B.prev).length + 2 * B.xWin.length +
      2 * B.uRaw.length + 2 * (encOption encBits B.ctrlPredOpt).length +
      (encPi (encOption encBits) B.workPredOpt).length + 8 := by
    have hb_eq : B.b = U.b := rfl
    enc_len [encLocalEpochBundle_apply, encLocalEpochBundleFields, encUnary_apply,
      List.length_replicate, hb_eq]
  have hgoal_exp : (64 * (k + 1) * (Cv + 4) + 64 * (Nat.card (MoveVec k) + 8) + 64) * S =
      64 * P + 64 * ((Nat.card (MoveVec k) + 8) * S) + 64 * S := by
    dsimp only [P]
    ring
  change (encLocalEpochBundle k B).length + 1 ≤ _ * S
  linarith

private lemma ppstWorkOpts_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encPi (encOption encBits)) (fun U => (ppstLocalBundle k U).workPredOpt) := by
  refine HasPPSTBudget.pi fun hd => ?_
  have hpair_len (q : PPSTUnpacked × (ℕ × Fin 3))
      (hq : (q.1.Honest k Cv ∧ q.1.idxA < q.1.AIdx.length) ∧
        scanPrevAt k (ofBits (fetchAt q.1.AIdx q.1.idxA))
          (fun h => (scanPosAt k (ofBits (fetchAt q.1.AIdx q.1.idxA))
            q.1.σFrames).savedPos (some h))
          q.1.σFrames hd = some q.2) :
      (encProd encPPSTUnpacked (encProd encNat (encFinite (Fin 3))) q).length ≤
        16 * (encPPSTUnpacked q.1).length + 16 := by
    have hlt := scanPrevAt_lt_length q.1.σFrames (hq.1.1.idxA_setup hq.1.2).2.1 hd hq.2
    have hsz := (length_encNat_le_self q.2.1).trans (hlt.le.trans q.1.q_le_encLen)
    have hf3 : (encFinite (Fin 3) q.2.2).length < 3 :=
      Nat.lt_of_lt_of_eq (length_encFinite_lt q.2.2) (Nat.card_fin 3)
    enc_len
  have hbody := HasPPSTBudget.lookupProvider (k := k) (Cv := Cv)
    (.of_linear (ComputableInOWithOutput.fst encPPSTUnpacked (encProd encNat (encFinite (Fin 3))))
      hpair_len)
    ((HasPPSTBudget.of_linear
      (ComputableInOWithOutput.snd encPPSTUnpacked (encProd encNat (encFinite (Fin 3))))
      hpair_len).comp_linear (ComputableInOWithOutput.fst encNat (encFinite (Fin 3))))
    fun q hq => ⟨hq.1.1,
      (scanPrevAt_lt_length q.1.σFrames (hq.1.1.idxA_setup hq.1.2).2.1 hd hq.2).le⟩
  exact (((ppstScanPrev_inO k Cv).comp_linear
      (ComputableInOWithOutput.pi_apply encPrevEntry hd)).optionElim
    (body := fun U p' => lookupProvider p'.1 U.JIdx U.JViews U.AIdx U.AViews)
    (.constU (some [])) hbody).of_enc_eq fun U => by
      dsimp only [ppstLocalBundle]
      cases scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
        (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
        U.σFrames hd <;> rfl

private lemma ppstCtrlOpt_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encOption encBits) ppstCtrlOpt := by
  have hu := ppstIdxA_u_budget k Cv
  have hprov := HasPPSTBudget.lookupProvider (k := k) (Cv := Cv)
    (.of_linearU (ComputableInOWithOutput.id' (encMid := encPPSTUnpacked)))
    (hu.subOne fun _ ⟨hU, hiA⟩ => (hU.idxA_setup hiA).2.1.le)
    fun _ ⟨hU, hiA⟩ => ⟨hU, (Nat.sub_le _ 1).trans (hU.idxA_setup hiA).2.1.le⟩
  exact (hu.isZero.ite (.constU (some [])) (hprov.mono_pred fun _ h => h.1)).of_enc_eq fun U => by
    simp only [ppstCtrlOpt]
    by_cases h0 : ofBits (fetchAt U.AIdx U.idxA) = 0 <;> simp [h0]

private lemma ppstLocalBundle_inO (k Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      (encLocalEpochBundle k) (ppstLocalBundle k) := by
  obtain ⟨dXw, hXw⟩ := extractXWin_inO
  have hb_un : HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
      encUnary (fun U => U.b) :=
    (HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).comp ComputableInOWithOutput.natToUnary
      (Cg := 1) (dSg := 0) (dLg := 1) fun U _ => by
        dsimp only [ppstBudget]
        rw [one_mul, pow_one]
        omega
  have hsp := ppstScanPos_budget k Cv
  have hJu := hsp.comp_linear (encScanPosState_savedPos_inO k)
  have hδu := hsp.comp_linear (encScanPosState_savedMove_inO k)
  have hxWinIn := ((HasPPSTBudget.of_linearU encPPSTUnpacked_x_inO).prod
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).prod
      (hJu.comp_linear (ComputableInOWithOutput.pi_apply encIntBin none)))).of_enc_eq
      (encC := encExtractXWinIn)
      (g := fun U => ⟨U.x, U.b,
        (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos none⟩) fun _ => rfl
  have hxWin := hxWinIn.comp hXw (Cg := 18) (dSg := 0) (dLg := max dXw 1) fun U ⟨hU, hiA⟩ => by
    set p0 := (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos none
    have h1 : U.b.size ≤ U.b := Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : p0.natAbs.size ≤ U.σFrames.length.size :=
      Nat.size_le_size ((hU.idxA_setup hiA).2.2 none)
    have hlen : (encExtractXWinIn ⟨U.x, U.b, p0⟩).length ≤
        8 * (encPPSTUnpacked U).length + 8 * U.σFrames.length.size + 16 := by
      enc_len [encExtractXWinIn_apply, encExtractXWinInFields, length_encIntBin,
        encPPSTUnpacked_apply]
    have hpow : (U.b.size + p0.natAbs.size + 1) ^ dXw ≤
        (U.b + U.σFrames.length.size + 1) ^ max dXw 1 :=
      (Nat.pow_le_pow_left (by omega) dXw).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hlin : U.b + U.σFrames.length.size + 1 ≤
        (U.b + U.σFrames.length.size + 1) ^ max dXw 1 := Nat.le_self_pow (by omega) _
    dsimp only [ppstBudget]
    omega
  have huRaw := HasPPSTBudget.fetchAt (P := fun U => U.Honest k Cv ∧ U.idxA < U.AIdx.length)
    encPPSTUnpacked_AViews_inO encPPSTUnpacked_idxA_inO
    (fun U _ => encPPSTUnpacked_AViews_length_le U) fun _ ⟨hU, hiA⟩ => (hU.idxA_setup hiA).1
  exact (hb_un.prod (hJu.prod (hδu.prod ((ppstIdxA_u_budget k Cv).prod
    ((ppstScanPrev_inO k Cv).prod (hxWin.prod (huRaw.prod
      ((ppstCtrlOpt_inO k Cv).prod (ppstWorkOpts_inO k Cv))))))))).of_enc_eq
    (encC := encLocalEpochBundle k) (g := ppstLocalBundle k) fun _ => by
      simp only [encLocalEpochBundle_apply, encLocalEpochBundleFields, ppstLocalBundle]

private lemma ppstStep5_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length) encBool (ppstStep5 M) :=
  HasPPSTBudget.ite_not_decide
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_idxA_inO).natLt
      ((HasPPSTBudget.of_linearU encPPSTUnpacked_AIdx_inO).listLength))
    (.constU true)
    (HasPPSTBudget.ite_not_decide
      (((ppstIdxA_u_budget k Cv).mono_pred fun _ h => ⟨h.1.1, h.2⟩).natLe
        ((ppstIdxJ_v_budget k Cv).mono_pred fun _ h => h.1))
      (.constU false)
      (((ppstLocalBundle_inO k Cv).comp_poly (computableInPolyTime_checkLocalEpoch M)
        fun U ⟨hU, hiA⟩ => length_encLocalEpochBundle_le U hU hiA).mono_pred
          fun _ h => ⟨h.1.1.1, h.1.2⟩))

private lemma ppstStep4_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length) encBool (ppstStep4 M) :=
  (HasPPSTBudget.lookupInTableGuard (ppstIdxJ_v_budget k Cv)
    (.of_linearU encPPSTUnpacked_AIdx_inO) (.of_linearU encPPSTUnpacked_AViews_inO)
    (fun U ⟨hU, hiJ⟩ => ⟨hU.aIdx_len, (hU.idxJ_setup hiJ).2.le, hU.aIdx_max,
      encPPSTUnpacked_AIdx_length_le U, encPPSTUnpacked_AViews_length_le U⟩)
    (fun hpair =>
      ((HasPPSTBudget.of_linear (ComputableInOWithOutput.snd encPPSTUnpacked encBits) hpair).prod
        ((HasPPSTBudget.fetchAt (P := fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length)
          encPPSTUnpacked_JViews_inO encPPSTUnpacked_idxJ_inO
          (fun U _ => encPPSTUnpacked_JViews_length_le U)
          fun _ ⟨hU, hiJ⟩ => (hU.idxJ_setup hiJ).1).comp_fst (fun _ h => h.1) hpair)).comp_poly
        (show ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
          (encProd encBits encBits) encBool by polytime) (M := 3 * Cv + 2)
        fun q hq => by
          have hvA_len : q.2.length ≤ Cv * (q.1.b + 1) :=
            (lookupInTable_mem_or_nil hq.2).elim (fun h => by simp [h]) (hq.1.1.aViews_len q.2)
          have hvJ_len : (fetchAt q.1.JViews q.1.idxJ).length ≤ Cv * (q.1.b + 1) :=
            fetchAt_length_le hq.1.1.jViews_len
          have hlen : (encProd encBits encBits (q.2, fetchAt q.1.JViews q.1.idxJ)).length + 1 ≤
              3 * (Cv * (q.1.b + 1)) + 2 := by enc_len
          nlinarith [Nat.zero_le Cv, Nat.zero_le q.1.σFrames.length.size])
    (ppstStep5_inO M Cv)).of_enc_eq fun _ => rfl

private lemma ppstChallenge_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    HasPPSTBudgetU (fun U => U.Honest k Cv) encBool (ppstChallenge M) :=
  HasPPSTBudget.ite_not_decide
    ((HasPPSTBudget.of_linearU encPPSTUnpacked_idxJ_inO).natLt
      ((HasPPSTBudget.of_linearU encPPSTUnpacked_JIdx_inO).listLength))
    (.constU true)
    (HasPPSTBudget.ite_not_decide
      ((ppstIdxJ_v_budget k Cv).natLt
        ((HasPPSTBudget.of_linearU encPPSTUnpacked_σFrames_inO).listLength))
      (.constU false)
      ((ppstStep4_inO M Cv).mono_pred fun _ h => h.1))

/-- `ComputableInOWithOutput` certificate for `ppstCore M`, with an explicit honest-witness time
bound depending on `U.idxJ` and `U.idxA` only linearly through `(encPPSTUnpacked U).length`. -/
lemma ppstCore_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ), ComputableInOWithOutput (ppstCore M) encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U, U.Honest k Cv → T U ≤ C * ppstBudget dScan dLoc U := by
  have hq : HasPPSTBudgetU (fun U => U.Honest k Cv) encNat (fun U => U.σFrames.length) :=
    (HasPPSTBudget.of_linearU encPPSTUnpacked_σFrames_inO).listLength
  have hstep1 := HasPPSTBudget.lookupInTableGuard
    ((hq.mono_pred (Q := fun U => (U.Honest k Cv ∧ decide (U.b = 0) = false) ∧
        decide (U.σFrames.length = 0) = false) fun _ h => h.1.1).subOne fun _ _ => le_rfl)
    (.of_linearU encPPSTUnpacked_JIdx_inO) (.of_linearU encPPSTUnpacked_JViews_inO)
    (fun U h => ⟨h.1.1.jIdx_len, Nat.sub_le _ 1, h.1.1.jIdx_max,
      encPPSTUnpacked_JIdx_length_le U, encPPSTUnpacked_JViews_length_le U⟩)
    (fun hpair =>
      (HasPPSTBudget.of_linear
        (ComputableInOWithOutput.snd encPPSTUnpacked encBits) hpair).comp_poly
        (computableInPolyTime_checkAcceptRaw k State) (M := Cv + 1) fun q hq => by
          have hlen : q.2.length ≤ Cv * (q.1.b + 1) :=
            (lookupInTable_mem_or_nil hq.2).elim (fun h => by simp [h]) (hq.1.1.1.jViews_len q.2)
          dsimp only [encBits_apply]
          nlinarith)
    ((ppstChallenge_inO M Cv).mono_pred fun _ h => h.1.1)
  exact (((HasPPSTBudget.of_linearU encPPSTUnpacked_b_inO).isZero).ite (.constU false)
    (((hq.mono_pred fun _ h => h.1).isZero).ite (.constU false) hstep1)).of_enc_eq fun U => by
      simp only [ppstCore, decide_eq_true_eq]

end

end Cslib.Complexity.PPST
