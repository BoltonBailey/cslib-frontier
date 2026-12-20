/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Core Invariant, Exact Coupling Kernel, and Disintegration Lemmas for Honest Committer (`0 ∉ C`)

This module houses the simulator loop product evaluations (over `Probability.PMF.pi`), the exact
coupling kernel (`kernelHC`), the honest-committer invariant (`InvHC`) with its preservation lemmas
across simulator/protocol transitions, and the GF(2) affine-space disintegration and shift theorems
(`sendSetupResponse_m0_dis`, `sendOpen_m0_dis`, `deliver_j0_shift`, `mkSetupResp_eq_of_support`)
used by `HCom.HonestCommitter` to prove `eval_exec_honestCommitter`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.realStateHC`, `kernelHC`: real-world state reconstruction and
  exact sampling kernel given `(sS, sF)` when committer `0` is honest.
* `Cslib.Crypto.Protocols.UC.HCom.InvHC`: honest-committer simulation invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.sendSetupResponse_m0_dis`, `sendOpen_m0_dis`,
  `deliver_j0_shift`: affine-space disintegration and OT-delivery shift theorems.
* `Cslib.Crypto.Protocols.UC.HCom.mkSetupResp_eq_of_support`: honest-verifier setup response
  reconstruction from kernel support.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### Simulator loop evaluations via `Probability.PMF.pi` -/

private theorem pi_bind_prefix_step {m : ℕ} {α : Type} [Finite α]
    (p : Fin m → PMF α) (i : Fin m) (q : PMF α) :
    (Probability.PMF.pi p).bind (fun acc => q.map fun x => Function.update acc i x) =
      Probability.PMF.pi (Function.update p i q) := by
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  simpa only [PMF.bind_pure] using Probability.PMF.bind_pi_function_update p i q PMF.pure

private theorem pi_prefix_update {m : ℕ} {α : Type} (base : α) (f : Fin m → PMF α)
    {k : ℕ} (hk : k < m) :
    Function.update (fun j : Fin m => if j.val < k then f j else PMF.pure base)
      ⟨k, hk⟩ (f ⟨k, hk⟩) = fun j : Fin m => if j.val < k + 1 then f j else PMF.pure base :=
  funext fun j => by grind [Function.update_apply, Fin.ext_iff]

private theorem eval_simSetupTagsLoop_prefix {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      (simSetupTagsLoop es ys delQ k hk).eval =
        Probability.PMF.pi (fun j : Fin (4 * κ) =>
          if j.val < k then
            match delQ j with
            | some entry =>
              PMF.pure fun t : Fin κ =>
                entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
                  (entry.choice && ys.getD t.val false)
            | none => PMF.uniformOfFintype (BitString κ)
          else PMF.pure (0 : BitString κ))
  | 0, _ => by
    simpa only [simSetupTagsLoop, ProbComp.eval_pure, Nat.not_lt_zero, ↓reduceIte] using
      (Probability.PMF.pi_pure (fun _ : Fin (4 * κ) => (0 : BitString κ))).symm
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop]
    rw [ProbComp.eval_bind, eval_simSetupTagsLoop_prefix es ys delQ k (by omega),
      ← pi_prefix_update (0 : BitString κ) _ hk, ← pi_bind_prefix_step]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun acc _ => by
      cases delQ ⟨k, hk⟩ <;>
        simp [ProbComp.eval_pure, eval_uniformBits, uniformList, PMF.map, Function.comp_def,
          ofList_ofFn]

/-- Marginal column distribution sampled by `simSetupTagsLoop` for OT session `j`. -/
@[expose] noncomputable def setupColLaw {c κ : ℕ} (es : List (List Bool)) (ys : BitString κ)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) (j : Fin (4 * κ)) : PMF (BitString κ) :=
  match delQ j with
  | some entry =>
    PMF.pure fun t : Fin κ =>
      entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^ (entry.choice && ys t)
  | none => PMF.uniformOfFintype (BitString κ)

theorem eval_simSetupTagsLoop {c κ : ℕ} (es : List (List Bool)) (ys : BitString κ)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    (simSetupTagsLoop es (List.ofFn ys) delQ (4 * κ) le_rfl).eval =
      Probability.PMF.pi (setupColLaw es ys delQ) := by
  rw [eval_simSetupTagsLoop_prefix]
  refine congrArg Probability.PMF.pi (funext fun j => ?_)
  cases h : delQ j <;> simp [setupColLaw, h, j.isLt]

/-- Append linear opening equation `(a, v, tag j)` to every undelivered OT session `j`. -/
@[expose] def updateOpenEqs {c κ : ℕ} (a : BitString c) (v : Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) (tag : BitString (4 * κ)) :
    Fin (4 * κ) → List (OpenEq c) := fun j =>
  match delQ j with
  | some _ => openEqs j
  | none => { vec := a, idealVal := v, tagBit := tag j } :: openEqs j

/-- Marginal coordinate law sampled by `simOpenTagLoop` for OT session `j`. -/
@[expose] noncomputable def simOpenBitLaw {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) (j : Fin (4 * κ)) : PMF Bool :=
  let a := linVec c ids
  match delQ j with
  | some entry => PMF.pure ((a ⬝ᵥ entry.main) ^^ (entry.choice && (v ^^ xorBits sentD ids)))
  | none =>
    let eqs0 := (openEqs j).map fun e => (e.vec, e.tagBit)
    let h0 := (linSol c ((a, false) :: eqs0)).Nonempty
    let h1 := (linSol c ((a, true) :: eqs0)).Nonempty
    if h0 ∧ h1 then PMF.uniformOfFintype Bool else PMF.pure (if h0 then false else true)

private theorem eval_simOpenTagLoop_prefix {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      (simOpenTagLoop ids v sentD delQ openEqs k hk).eval =
        (Probability.PMF.pi (fun j : Fin (4 * κ) =>
            if j.val < k then simOpenBitLaw ids v sentD delQ openEqs j
            else PMF.pure false)).map fun tag =>
          (tag, fun j => if j.val < k then
              updateOpenEqs (linVec c ids) v delQ openEqs tag j
            else openEqs j)
  | 0, _ => by simp [simOpenTagLoop, Probability.PMF.pi_pure, Pi.zero_def, Bool.zero_eq_false]
  | k + 1, hk => by
    let a := linVec c ids
    dsimp only [simOpenTagLoop]
    rw [ProbComp.eval_bind, eval_simOpenTagLoop_prefix ids v sentD delQ openEqs k (by omega),
      ← pi_prefix_update false (simOpenBitLaw ids v sentD delQ openEqs) hk,
      ← pi_bind_prefix_step, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
    cases hdel : delQ ⟨k, hk⟩ with
    | some _ =>
      simp only [simOpenBitLaw, hdel, ProbComp.eval_pure, PMF.pure_map, Function.comp_def]
      exact congrArg PMF.pure (Prod.ext rfl (funext fun j => by
        grind [updateOpenEqs, Function.update_apply, Fin.ext_iff]))
    | none =>
      have hupd (b : Bool) : Function.update (fun j : Fin (4 * κ) =>
            if j.val < k then updateOpenEqs a v delQ openEqs tag j else openEqs j) ⟨k, hk⟩
            ({ vec := a, idealVal := v, tagBit := b } :: openEqs ⟨k, hk⟩) = fun j =>
          if j.val < k + 1 then updateOpenEqs a v delQ openEqs (Function.update tag ⟨k, hk⟩ b) j
          else openEqs j := funext fun j => by
        grind [updateOpenEqs, Function.update_apply, Fin.ext_iff]
      simp only [simOpenBitLaw, hdel, lt_self_iff_false, ↓reduceIte, Function.comp_def,
        gf2ConsistentBitString_eq_true_iff, Bool.and_eq_true]
      split_ifs <;> simp [eval_unifBool, ProbComp.eval_pure, PMF.map, Function.comp_def, hupd, a]

theorem eval_simOpenTagLoop {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    (simOpenTagLoop ids v sentD delQ openEqs (4 * κ) le_rfl).eval =
      (Probability.PMF.pi (simOpenBitLaw ids v sentD delQ openEqs)).map fun tag =>
        (tag, updateOpenEqs (linVec c ids) v delQ openEqs tag) := by
  simpa only [Fin.is_lt, ↓reduceIte] using
    eval_simOpenTagLoop_prefix ids v sentD delQ openEqs _ le_rfl

/-! ### Invariant and exact coupling kernel for `0 ∉ C` -/

/-- Set of slot indices in `Fin c` for which the simulator has already transmitted a commit bit. -/
@[expose] def sentDSet (c : ℕ) (sentD : ℕ → Option Bool) : Finset (Fin c) :=
  Finset.univ.filter fun i : Fin c => (sentD i.val).isSome

/-- Known coordinates of `rMain` determined by `d_id ^^ b_id` on `sentDSet`. -/
@[expose] def rMainKnown (c : ℕ) (sentD bits : ℕ → Option Bool) : BitString c :=
  fun i => (sentD i.val).getD false ^^ (bits i.val).getD false

/-- Conditional distribution of `rMask` given `setupResp` and `rMain`. -/
@[expose] noncomputable def rMaskLaw (c κ : ℕ) (setupResp : Option (List (List Bool) × SetupResp))
    (rMain : BitString c) : PMF (BitString κ) :=
  match setupResp with
  | none => PMF.uniformOfFintype (BitString κ)
  | some (es, resp) =>
    PMF.pure fun t : Fin κ => resp.ys.getD t.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ rMain)

/-- Conditional distribution of `m0Main` for OT session `j` given `sS` and `rMain`. -/
@[expose] noncomputable def m0MainLaw {c κ : ℕ} (sS : HComSimState c κ) (rMain : BitString c)
    (j : Fin (4 * κ)) : PMF (BitString c) :=
  match sS.delQ j with
  | some entry => PMF.pure (entry.main + if entry.choice then rMain else 0)
  | none =>
    let eqs0 := (sS.openEqs j).map fun e => (e.vec, e.tagBit)
    if hne : (linSol c eqs0).Nonempty then PMF.uniformOfFinset (linSol c eqs0) hne
    else PMF.pure 0

/-- Conditional distribution of `m0Mask` for OT session `j` given `sS`, `rMask`, and `m0M`. -/
@[expose] noncomputable def m0MaskLaw {c κ : ℕ} (sS : HComSimState c κ) (rMask : BitString κ)
    (j : Fin (4 * κ)) (m0M : BitString c) : PMF (BitString κ) :=
  match sS.delQ j with
  | some entry => PMF.pure (entry.mask + if entry.choice then rMask else 0)
  | none =>
    match sS.setupResp with
    | none => PMF.uniformOfFintype (BitString κ)
    | some (es, resp) =>
      PMF.pure fun t : Fin κ =>
        (resp.tags.getD t.val []).getD j.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ m0M)

/-- Joint conditional distribution of `(m0Main, m0Mask)` for OT session `j`. -/
@[expose] noncomputable def m0SessLaw {c κ : ℕ} (sS : HComSimState c κ) (rMain : BitString c)
    (rMask : BitString κ) (j : Fin (4 * κ)) : PMF (BitString c × BitString κ) :=
  (m0MainLaw sS rMain j).bind fun m0M => (m0MaskLaw sS rMask j m0M).map fun m0K => (m0M, m0K)

/-- Concatenate main `c`-bit and mask `κ`-bit strings into a `(c + κ)`-bit word. -/
@[expose] def mkWord {c κ : ℕ} (p : BitString c × BitString κ) : List Bool :=
  List.ofFn p.1 ++ List.ofFn p.2

/-- List of `4 * κ` OT outputs received by the honest verifier from sampled committer secrets
`optS` and choice bits `optΔ`, or `[]` when either side has not started setup. -/
@[expose] def realReadyQs (c κ : ℕ)
    (optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ)))
    (optΔ : Option (BitString (4 * κ))) : List (List Bool) :=
  match optS, optΔ with
  | some (rp, m0), some Δ =>
    List.ofFn fun j : Fin (4 * κ) =>
      if Δ j then listXor (c + κ) [mkWord (m0 j), mkWord rp] else mkWord (m0 j)
  | _, _ => []

/-- Reconstruct the coupled real hybrid state from ideal state `(sS, sF)` and sampled secrets
`(optS, optΔ)` when committer `0` is honest (`0 ∉ C`). -/
@[expose] def realStateHC {c κ : ℕ} (C : Finset (Fin 2)) (sS : HComSimState c κ) (sF : HComState)
    (optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ)))
    (optΔ : Option (BitString (4 * κ))) : HComHybridState × (ℕ → FixedLenOTState) :=
  ({ sender :=
       { bits := sF.bits
         opened := sF.opened
         setup := optS.map fun p => (mkWord p.1, List.ofFn fun j => mkWord (p.2 j))
         setupResp := sS.setupResp.map Prod.snd
         sentD := sS.sentD
         sentOpen := sS.sentOpen }
     receiver :=
       if (1 : Fin 2) ∈ C then {}
       else
         { delta := optΔ.map List.ofFn
           chal := sS.chalEs.map fun es => (realReadyQs c κ optS optΔ, es)
           setupPassed := sS.setupPassed
           recvD := sS.recvD
           recvOpen := sS.recvOpen
           aborted := sS.aborted } },
   fun sid =>
     if h : sid < 4 * κ then
       { sS.sub sid with
         ot :=
           { (sS.sub sid).ot with
             senderMsgs := optS.map fun p =>
               ⟨mkWord (p.2 ⟨sid, h⟩), listXor (c + κ) [mkWord (p.2 ⟨sid, h⟩), mkWord p.1]⟩
             receiverChoice :=
               if (1 : Fin 2) ∈ C then (sS.sub sid).ot.receiverChoice
               else optΔ.map fun Δ => Δ ⟨sid, h⟩ } }
     else sS.sub sid)

/-- Verifier choice-bit component of `kernelHC`: uniform `some Δ` for an active honest verifier
and `none` otherwise. -/
@[expose] noncomputable def deltaLawHC {c κ : ℕ} (C : Finset (Fin 2)) (sS : HComSimState c κ) :
    PMF (Option (BitString (4 * κ))) :=
  if (1 : Fin 2) ∉ C ∧ sS.verifierSetup then
    (PMF.uniformOfFintype (BitString (4 * κ))).map some
  else PMF.pure none

/-- Committer secret component of `kernelHC`: samples `((rMain, rMask), m0)` when committer setup
has run, and `none` otherwise. -/
@[expose] noncomputable def setupOptLawHC {c κ : ℕ} (sS : HComSimState c κ) (sF : HComState) :
    PMF (Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))) :=
  if sS.committerSetup then
    (PMF.uniformOfFinset (affSet (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits))
      (affSet_nonempty _ _)).bind fun rMain =>
    (rMaskLaw c κ sS.setupResp rMain).bind fun rMask =>
    (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 => some ((rMain, rMask), m0)
  else PMF.pure none

/-- Exact Markov coupling kernel lifting `(sS, sF)` to the real `hComRealEager` state distribution
whenever committer `0` is honest (`0 ∉ C`). -/
@[expose] noncomputable def kernelHC {c κ : ℕ} (C : Finset (Fin 2))
    (st : HComSimState c κ × HComState) : PMF (HComHybridState × (ℕ → FixedLenOTState)) :=
  let sS := st.1
  let sF := st.2
  let deltaLaw : PMF (Option (BitString (4 * κ))) :=
    if (1 : Fin 2) ∉ C ∧ sS.verifierSetup then
      (PMF.uniformOfFintype (BitString (4 * κ))).map some
    else PMF.pure none
  let setupLaw : PMF (Option ((BitString c × BitString κ) ×
      (Fin (4 * κ) → BitString c × BitString κ))) :=
    if sS.committerSetup then
      (PMF.uniformOfFinset (affSet (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits))
        (affSet_nonempty _ _)).bind fun rMain =>
      (rMaskLaw c κ sS.setupResp rMain).bind fun rMask =>
      (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 => some ((rMain, rMask), m0)
    else PMF.pure none
  deltaLaw.bind fun optΔ => setupLaw.map fun optS => realStateHC C sS sF optS optΔ

/-- Factor `kernelHC` into its independent verifier (`deltaLawHC`) and committer (`setupOptLawHC`)
components. -/
theorem kernelHC_eq {c κ : ℕ} (C : Finset (Fin 2)) (st : HComSimState c κ × HComState) :
    kernelHC C st = (deltaLawHC C st.1).bind fun optΔ =>
      (setupOptLawHC st.1 st.2).map fun optS => realStateHC C st.1 st.2 optS optΔ :=
  rfl

/-- Invariant relating `(sS, sF)` whenever committer `0` is honest (`0 ∉ C`). -/
structure InvHC (c κ : ℕ) (C : Finset (Fin 2)) (sS : HComSimState c κ) (sF : HComState) :
    Prop where
  /-- Ideal functionality capacity matches `c`. -/
  cap_eq : sF.cap = c
  /-- Every committed slot in `sF.bits` lies within `[0, c)`. -/
  bits_lt : ∀ id, (sF.bits id).isSome = true → id < c
  /-- Every recorded opening in `sF.opened` has all slots committed and equals their XOR. -/
  opened_eq : ∀ ids v, sF.opened ids = some v →
    (∀ id ∈ ids, (sF.bits id).isSome = true) ∧ v = xorBits sF.bits ids
  /-- Every fixed-length OT subsession has message width `c + κ`. -/
  msgLen_eq : ∀ sid, (sS.sub sid).msgLen = c + κ
  /-- OT subsessions at indices `≥ 4 * κ` remain unused and undelivered. -/
  sub_ge_none : ∀ sid, 4 * κ ≤ sid →
    (sS.sub sid).ot.senderMsgs = none ∧ (sS.sub sid).ot.delivered = false
  /-- OT sender messages are populated on `[0, 4 * κ)` iff committer setup has run. -/
  sub_sm : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = sS.committerSetup
  /-- No OT subsession is simultaneously delivered and aborted. -/
  sub_not_both : ∀ j : Fin (4 * κ),
    ¬((sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = true)
  /-- Delivery of OT subsession `j` requires committer setup and a receiver choice. -/
  sub_del_imp : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true →
    sS.committerSetup = true ∧ (sS.sub j.val).ot.receiverChoice.isSome = true
  /-- Before committer setup runs, no setup response, commit bits, openings, or `delQ` exist. -/
  not_cs : sS.committerSetup = false →
    sS.setupResp = none ∧ (∀ id, sS.sentD id = none) ∧ (∀ ids, sS.sentOpen ids = none) ∧
    (∀ j, sS.openEqs j = [] ∧ sS.delQ j = none)
  /-- Every transmitted masked commit bit corresponds to an in-bounds committed slot in `sF`. -/
  sentD_imp : ∀ id, (sS.sentD id).isSome = true → id < c ∧ (sF.bits id).isSome = true
  /-- Well-formedness and `delQ` consistency of any recorded setup response. -/
  setupResp_wf : ∀ es resp, sS.setupResp = some (es, resp) →
    es.length = κ ∧ resp.ys.length = κ ∧ resp.tags.length = κ ∧
    (∀ t : Fin κ, (resp.tags.getD t.val []).length = 4 * κ) ∧
    ((1 : Fin 2) ∉ C → sS.chalEs = some es) ∧
    ∀ j : Fin (4 * κ), ∀ entry, sS.delQ j = some entry → ∀ t : Fin κ,
      (resp.tags.getD t.val []).getD j.val false =
        (entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
          (entry.choice && resp.ys.getD t.val false))
  /-- Every undelivered OT session retains a nonempty affine GF(2) opening solution set. -/
  openEqs_ne : ∀ j : Fin (4 * κ),
    (linSol c ((sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
  /-- Every recorded opening equation is supported on `sentDSet` and matches `sF.bits`. -/
  openEqs_wf : ∀ j : Fin (4 * κ), ∀ e ∈ sS.openEqs j,
    (∀ i : Fin c, e.vec i = true → (sS.sentD i.val).isSome = true) ∧
    e.vec ⬝ᵥ (fun i : Fin c => (sF.bits i.val).getD false) = e.idealVal
  /-- Well-formedness and per-session consistency of every sent linear opening. -/
  sentOpen_wf : ∀ ids y tag, sS.sentOpen ids = some (y, tag) →
    sF.opened ids = some y ∧ (∀ id ∈ ids, (sS.sentD id).isSome = true) ∧
    tag.length = 4 * κ ∧
    ∀ j : Fin (4 * κ),
      match sS.delQ j with
      | none =>
        { vec := linVec c ids, idealVal := y, tagBit := tag.getD j.val false } ∈ sS.openEqs j
      | some entry =>
        tag.getD j.val false =
          ((linVec c ids ⬝ᵥ entry.main) ^^ (entry.choice && (y ^^ xorBits sS.sentD ids)))
  /-- Characterization of `delQ`: always `none` for honest verifier, synced with `delivered` for
  corrupt verifier. -/
  delQ_iff : ∀ j : Fin (4 * κ),
    ((1 : Fin 2) ∉ C → sS.delQ j = none) ∧
    ((1 : Fin 2) ∈ C →
      (sS.delQ j = none ↔ (sS.sub j.val).ot.delivered = false) ∧
      ∀ entry, sS.delQ j = some entry →
        (sS.sub j.val).ot.delivered = true ∧
        (sS.sub j.val).ot.receiverChoice = some entry.choice ∧
        (sS.sub j.val).ot.senderMsgs = some ⟨mkWord (entry.main, entry.mask),
          mkWord (entry.main, entry.mask)⟩)
  /-- Honest verifier OT receiver choice is `some false` once verifier setup runs. -/
  honVer_rc : (1 : Fin 2) ∉ C → ∀ j : Fin (4 * κ),
    (sS.sub j.val).ot.receiverChoice = if sS.verifierSetup then some false else none
  /-- Honest verifier abort status agrees with `sF.aborted`. -/
  honVer_ab : (1 : Fin 2) ∉ C → sF.aborted = sS.aborted
  /-- Honest verifier challenge implies setup completion and delivered non-aborted OT sessions. -/
  honVer_chal : (1 : Fin 2) ∉ C → ∀ es, sS.chalEs = some es →
    (0 < κ → sS.committerSetup = true) ∧ sS.verifierSetup = true ∧ es.length = κ ∧
    ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false
  /-- Honest verifier `setupPassed` implies verifier setup and an issued challenge. -/
  honVer_sp : (1 : Fin 2) ∉ C → sS.setupPassed = true →
    sS.verifierSetup = true ∧ sS.chalEs.isSome = true
  /-- Honest verifier received commit bits match `sF.comDelivered` and `sS.sentD`. -/
  honVer_recvD : (1 : Fin 2) ∉ C → ∀ id,
    ((sS.recvD id).isSome ↔ sF.comDelivered id = true) ∧
    ∀ d, sS.recvD id = some d → id < c ∧ sS.sentD id = some d
  /-- Honest verifier received openings match `sF.openDelivered` and `sF.opened`. -/
  honVer_recvOpen : (1 : Fin 2) ∉ C → ∀ ids,
    (∀ y, sS.recvOpen ids = some y ↔ sF.openDelivered ids = true ∧ sF.opened ids = some y) ∧
    (sS.recvOpen ids = none → sF.openDelivered ids = false)

/-- Uncurried predicate form of `InvHC` over `(sS, sF)` pairs. -/
@[expose] def InvHCState (c κ : ℕ) (C : Finset (Fin 2)) : HComSimState c κ × HComState → Prop
  | (sS, sF) => InvHC c κ C sS sF

/-! ### Reusable algebraic & kernel helpers for `0 ∉ C` -/

/-- A concatenated `(c + κ)`-bit word has length `c + κ`. -/
@[simp]
theorem length_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    (mkWord p).length = c + κ := by
  simp [mkWord]

/-- Reading a main-part coordinate `id < c` from `mkWord p` recovers `p.1 ⟨id, h⟩`. -/
theorem getD_mkWord_lt {c κ : ℕ} (p : BitString c × BitString κ) {id : ℕ} (h : id < c) :
    (mkWord p).getD id false = p.1 ⟨id, h⟩ := by
  simp [mkWord, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

private theorem getD_mkWord_add {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ) :
    (mkWord p).getD (c + t.val) false = p.2 t := by
  simp [mkWord, List.getD_eq_getElem?_getD, t.isLt]

private theorem ofList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    ofList c (mkWord p) = p.1 := funext fun i => getD_mkWord_lt p i.isLt

/-- Evaluating `checkVal` on `mkWord p` splits into the mask bit XOR the main dot product. -/
theorem checkVal_mkWord {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ)
    (e : List Bool) :
    checkVal c t.val e (mkWord p) = (p.2 t ^^ (ofList c e ⬝ᵥ p.1)) := by
  simp only [checkVal, dotMain, getD_mkWord_add, ofList_mkWord]

/-- Evaluating `xorList` on `mkWord p` over in-bounds indices equals the GF(2) dot product. -/
theorem xorList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    xorList (mkWord p) ids = linVec c ids ⬝ᵥ p.1 := by
  rw [← linVec_dotProduct_ofList (mkWord p) hids, ofList_mkWord]

/-- A list of length `n` equals `List.ofFn f` whenever `l.getD i.val default = f i` for all
`i : Fin n`. -/
private theorem list_eq_ofFn_of_getD {α : Type} [Inhabited α] {n : ℕ} {l : List α} {f : Fin n → α}
    (hlen : l.length = n) (h : ∀ i : Fin n, l.getD i.val default = f i) :
    l = List.ofFn f :=
  List.ext_getElem (by simpa using hlen) fun i hi _ => by
    simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hlen ▸ hi⟩

/-- Bitwise XOR of two `mkWord` words equals `mkWord` of their componentwise sums. -/
theorem listXor_mkWord_pair {c κ : ℕ} (p q : BitString c × BitString κ) :
    listXor (c + κ) [mkWord p, mkWord q] = mkWord (p.1 + q.1, p.2 + q.2) := by
  have hget {l : List Bool} {i : ℕ} (h : i < l.length) : l[i] = l.getD i false := by
    simp [List.getD_eq_getElem?_getD, h]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hiL : i < c + κ := by simpa using hi
  rw [hget hi, hget, getD_listXor_pair (c + κ) (mkWord p) (mkWord q) i hiL]
  by_cases hic : i < c
  · simp only [getD_mkWord_lt _ hic, Pi.add_apply, Bool.add_eq_xor]
  · have ht : i - c < κ := by omega
    rw [show i = c + (i - c) by omega]
    simp only [getD_mkWord_add _ ⟨i - c, ht⟩, Pi.add_apply, Bool.add_eq_xor]

theorem dotProduct_openEq_rMain {c : ℕ} {sentD bits : ℕ → Option Bool}
    {rMain : BitString c} {e : OpenEq c}
    (hr : rMain ∈ affSet (sentDSet c sentD) (rMainKnown c sentD bits))
    (hsupp : ∀ i : Fin c, e.vec i = true → (sentD i.val).isSome = true)
    (hval : e.vec ⬝ᵥ (fun i : Fin c => (bits i.val).getD false) = e.idealVal) :
    e.vec ⬝ᵥ rMain = ((e.vec ⬝ᵥ fun i : Fin c => (sentD i.val).getD false) ^^ e.idealVal) := by
  rw [← hval, ← Bool.add_eq_xor, ← dotProduct_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : e.vec i
  · simp [Bool.mul_eq_and]
  · have hri := (mem_affSet_iff.mp hr) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp i he⟩)
    simp [hri, rMainKnown, Bool.mul_eq_and, Bool.add_eq_xor]

/-! ### Key sampling / disintegration steps (`0 ∉ C`) -/

private theorem pi_disintegrate_obs {ι : Type} [Fintype ι]
    {α β : Type} [Finite α] [Finite β]
    (p : ι → PMF α) (obs : ι → α → β) (q : ι → PMF β)
    (r : (ι → β) → ι → PMF α) (r₀ : ι → β → PMF α)
    (hloc : ∀ y j, r y j = r₀ j (y j))
    (hcoord : ∀ j, (p j).map (fun x => (obs j x, x)) =
      (q j).bind fun yj => (r₀ j yj).map (yj, ·)) :
    (Probability.PMF.pi p).map (fun m => (fun j => obs j (m j), m)) =
      (Probability.PMF.pi q).bind fun y => (Probability.PMF.pi (r y)).map (y, ·) := by
  have h : (Probability.PMF.pi p).map (fun m => (fun j => obs j (m j), m)) =
      ((Probability.PMF.pi p).map fun m j => (obs j (m j), m j)).map
        (fun f => (fun j => (f j).1, fun j => (f j).2)) := by
    rw [PMF.map_comp]
    rfl
  rw [h, ← Probability.PMF.pi_map (f := fun j x => (obs j x, x)),
    congrArg Probability.PMF.pi (funext hcoord), Probability.PMF.pi_bind_pair]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
    congrArg (PMF.map (y, ·)) (congrArg Probability.PMF.pi (funext fun j => (hloc y j).symm))

private theorem linSol_cons_nonempty_of_not {c : ℕ} {eqs : List (BitString c × Bool)}
    {a : BitString c} (hne : (linSol c eqs).Nonempty)
    (h0 : ¬(linSol c ((a, false) :: eqs)).Nonempty) :
    (linSol c ((a, true) :: eqs)).Nonempty :=
  let ⟨x, hx⟩ := hne
  match hax : a ⬝ᵥ x with
  | false => absurd ⟨x, (linSol_cons ..).symm ▸ Finset.mem_filter.mpr ⟨hx, hax⟩⟩ h0
  | true => ⟨x, (linSol_cons ..).symm ▸ Finset.mem_filter.mpr ⟨hx, hax⟩⟩

private theorem uniform_linSol_cons_map_dot {c : ℕ} {eqs : List (BitString c × Bool)}
    {a : BitString c} {b : Bool} (hb : (linSol c ((a, b) :: eqs)).Nonempty) :
    (PMF.uniformOfFinset (linSol c ((a, b) :: eqs)) hb).map (fun x => (a ⬝ᵥ x, x)) =
      (PMF.uniformOfFinset (linSol c ((a, b) :: eqs)) hb).map (b, ·) :=
  Probability.PMF.map_congr_on_support _ _ _ fun _ hx =>
    Prod.ext ((mem_linSol_iff.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hx))
      (a, b) (List.mem_cons_self ..)) rfl

private theorem uniform_linSol_map_dot_eq_of_empty {c : ℕ} {eqs : List (BitString c × Bool)}
    {a : BitString c} {b : Bool} (hne : (linSol c eqs).Nonempty)
    (hb : (linSol c ((a, b) :: eqs)).Nonempty) (hemp : ¬(linSol c ((a, !b) :: eqs)).Nonempty) :
    (PMF.uniformOfFinset (linSol c eqs) hne).map (fun x => (a ⬝ᵥ x, x)) =
      (PMF.uniformOfFinset (linSol c ((a, b) :: eqs)) hb).map (b, ·) := by
  rw [show PMF.uniformOfFinset (linSol c eqs) hne =
      PMF.uniformOfFinset (linSol c ((a, b) :: eqs)) hb by
    congr 1
    exact (linSol_cons_eq_self_of_empty hemp).symm]
  exact uniform_linSol_cons_map_dot hb

private theorem m0SessLaw_map_lift {c κ : ℕ} {α β : Type} (sS : HComSimState c κ)
    (rMain : BitString c) (rMask : BitString κ) (j : Fin (4 * κ))
    (f : BitString c → α) (g : α → BitString c → BitString κ → β) :
    (m0SessLaw sS rMain rMask j).map (fun p => g (f p.1) p.1 p.2) =
      ((m0MainLaw sS rMain j).map fun m0M => (f m0M, m0M)).bind fun q =>
        (m0MaskLaw sS rMask j q.2).map fun m0K => g q.1 q.2 m0K := by
  simp [m0SessLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem sendSetupResponse_m0_dis {c κ : ℕ} (es : List (List Bool)) (ys : BitString κ)
    {sS : HComSimState c κ} (hsr : sS.setupResp = none)
    (rMain : BitString c) (rMask : BitString κ)
    (hys : ys = fun t : Fin κ => rMask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ rMain)) :
    let mkResp (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
      { ys := List.ofFn ys
        tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
    let sS' (cols : Fin (4 * κ) → BitString κ) : HComSimState c κ :=
      { sS with setupResp := some (es, mkResp cols) }
    (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map (fun m0 =>
        ((fun j t => (m0 j).2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0)) =
      (Probability.PMF.pi (setupColLaw es ys sS.delQ)).bind fun cols =>
        (Probability.PMF.pi (m0SessLaw (sS' cols) rMain rMask)).map (cols, ·) := by
  intro mkResp sS'
  refine pi_disintegrate_obs (m0SessLaw sS rMain rMask)
    (fun _ p t => p.2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ p.1)) (setupColLaw es ys sS.delQ)
    (fun cols => m0SessLaw (sS' cols) rMain rMask)
    (fun j col => m0SessLaw (sS' (fun _ => col)) rMain rMask j)
    (fun cols j => by
      cases hdel : sS.delQ j <;> simp [m0SessLaw, m0MainLaw, m0MaskLaw, hdel, sS', mkResp])
    fun j => ?_
  cases hdel : sS.delQ j with
  | some entry =>
    simp only [m0SessLaw, m0MainLaw, m0MaskLaw, setupColLaw, sS', hdel, pmf_norm]
    refine congrArg PMF.pure (Prod.ext (funext fun t => ?_) rfl)
    cases entry.choice
    · simp
    · simp only [hys, ↓reduceIte, Bool.true_and, Pi.add_apply, dotProduct_add, Bool.add_eq_xor,
        Bool.xor_assoc]
      rw [Bool.xor_left_comm (rMask t)]
  | none =>
    simp only [m0SessLaw, m0MaskLaw, setupColLaw, hdel, hsr, sS', pmf_norm]
    change ((m0MainLaw sS rMain j).bind _) = (PMF.uniformOfFintype _).bind fun _ =>
      (m0MainLaw sS rMain j).bind _
    pmf_hoist (m0MainLaw sS rMain j)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m0M _ => ?_
    rw [PMF.map]
    relabel_uniform (Equiv.addRight fun t : Fin κ => ofList c (es.getD t.val []) ⬝ᵥ m0M) with m0K
    exact congrArg PMF.pure (Prod.ext (funext fun t => by simp [Bool.add_eq_xor])
      (Prod.ext rfl (funext fun t => by simp [mkResp, Bool.add_eq_xor])))

theorem sendOpen_m0_dis {c κ : ℕ} (ids : List ℕ) (v : Bool)
    {sS : HComSimState c κ} (hneAll : ∀ j : Fin (4 * κ),
      (linSol c ((sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty)
    (rMain : BitString c) (rMask : BitString κ)
    (ha_rMain : linVec c ids ⬝ᵥ rMain = (xorBits sS.sentD ids ^^ v)) :
    let a := linVec c ids
    let sS' (tag : BitString (4 * κ)) : HComSimState c κ :=
      { sS with
        sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
        openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
    (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map (fun m0 => ((fun j => a ⬝ᵥ (m0 j).1), m0)) =
      (Probability.PMF.pi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).bind fun tag =>
        (Probability.PMF.pi (m0SessLaw (sS' tag) rMain rMask)).map (tag, ·) := by
  intro a sS'
  refine pi_disintegrate_obs (m0SessLaw sS rMain rMask)
    (fun _ p => a ⬝ᵥ p.1) (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)
    (fun tag => m0SessLaw (sS' tag) rMain rMask)
    (fun j bit => m0SessLaw (sS' (fun _ => bit)) rMain rMask j) (fun _ _ => rfl) fun j => ?_
  cases hdel : sS.delQ j with
  | some entry =>
    simp only [m0SessLaw, m0MainLaw, m0MaskLaw, simOpenBitLaw, hdel, sS', pmf_norm]
    cases entry.choice <;> simp [a, dotProduct_add, Bool.add_eq_xor, ha_rMain]
    grind
  | none =>
    let eqs0 := (sS.openEqs j).map fun e => (e.vec, e.tagBit)
    rw [m0SessLaw_map_lift sS rMain rMask j (a ⬝ᵥ ·) (fun bit m0M m0K => (bit, (m0M, m0K))),
      show (m0MainLaw sS rMain j).map (fun m0M => (a ⬝ᵥ m0M, m0M)) =
          (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
            (m0MainLaw (sS' (fun _ => bit)) rMain j).map (bit, ·) by
        simp only [m0MainLaw, simOpenBitLaw, hdel, sS', updateOpenEqs, hneAll j, ↓reduceDIte]
        by_cases h0ne : (linSol c ((a, false) :: eqs0)).Nonempty
        · by_cases h1ne : (linSol c ((a, true) :: eqs0)).Nonempty
          · simp only [a, eqs0, h0ne, h1ne, and_self, ↓reduceIte]
            rw [uniform_linSol_disintegrate (hneAll j) a h0ne h1ne, PMF.map_bind]
            exact Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => by
              have hneB : (linSol c ((a, bit) :: eqs0)).Nonempty := by cases bit <;> assumption
              simpa only [List.map_cons, a, eqs0, hneB, ↓reduceDIte] using
                uniform_linSol_cons_map_dot hneB
          · simpa only [a, eqs0, h0ne, h1ne, and_false, ↓reduceIte, PMF.pure_bind, List.map_cons,
              ↓reduceDIte] using uniform_linSol_map_dot_eq_of_empty (hneAll j) h0ne h1ne
        · have h1ne := linSol_cons_nonempty_of_not (hneAll j) h0ne
          simpa only [a, eqs0, h0ne, false_and, ↓reduceIte, PMF.pure_bind, List.map_cons,
            h1ne, ↓reduceDIte] using uniform_linSol_map_dot_eq_of_empty (hneAll j) h1ne h0ne,
      PMF.bind_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by
      simp [m0SessLaw, m0MaskLaw, sS', hdel, pmf_norm]

theorem deliver_j0_shift {c κ : ℕ} {sS : HComSimState c κ} {j₀ : Fin (4 * κ)}
    (hdelNone : sS.delQ j₀ = none) (δ : Bool) (rMain : BitString c) (rMask : BitString κ)
    (hrK : rMask ∈ (rMaskLaw c κ sS.setupResp rMain).support)
    {qEqs : List (BitString c × Bool)}
    (hne0 : (linSol c ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit))).Nonempty)
    (hneQ : (linSol c qEqs).Nonempty)
    (hqEqs : ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit)).map
        (fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ if δ then rMain else 0))) = qEqs) :
    let shiftMain : BitString c := if δ then rMain else 0
    let shiftMask : BitString κ := if δ then rMask else 0
    let qMaskLaw (qMain : BitString c) : PMF (BitString κ) :=
      match sS.setupResp with
      | some (es, resp) =>
        PMF.pure fun t : Fin κ =>
          (resp.tags.getD t.val []).getD j₀.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^
            (δ && resp.ys.getD t.val false)
      | none => PMF.uniformOfFintype (BitString κ)
    (m0SessLaw sS rMain rMask j₀).map (fun p => ((p.1 + shiftMain, p.2 + shiftMask), p)) =
      (PMF.uniformOfFinset (linSol c qEqs) hneQ).bind fun qMain =>
        (qMaskLaw qMain).map fun qMask =>
          ((qMain, qMask), (qMain + shiftMain, qMask + shiftMask)) := by
  intro shiftMain shiftMask qMaskLaw
  rw [m0SessLaw_map_lift sS rMain rMask j₀ (· + shiftMain)
      (fun qM m0M m0K => ((qM, m0K + shiftMask), (m0M, m0K))),
    show (m0MainLaw sS rMain j₀).map (fun m0M => (m0M + shiftMain, m0M)) =
        (PMF.uniformOfFinset (linSol c qEqs) hneQ).map fun qMain => (qMain, qMain + shiftMain) by
      rw [show PMF.uniformOfFinset (linSol c qEqs) hneQ =
          (m0MainLaw sS rMain j₀).map (· + shiftMain) by
        simp only [m0MainLaw, hdelNone, hne0, ↓reduceDIte, uniform_linSol_map_add hne0 shiftMain]
        congr 1
        exact congrArg (linSol c) hqEqs.symm, PMF.map_comp]
      exact Probability.PMF.map_congr_on_support _ _ _ fun _ _ => by
        simp [BitString.add_cancel_right],
    PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
  cases hsr : sS.setupResp with
  | none =>
    simp only [m0MaskLaw, hdelNone, hsr, qMaskLaw, PMF.map]
    relabel_uniform (Equiv.addRight shiftMask) with m0K
    simp [shiftMain, shiftMask, BitString.add_cancel_right]
  | some sr =>
    simp only [rMaskLaw, hsr, PMF.mem_support_pure_iff] at hrK
    simp only [m0MaskLaw, hdelNone, hsr, qMaskLaw, pmf_norm]
    have hqMask : (fun t : Fin κ => (sr.2.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (sr.1.getD t.val []) ⬝ᵥ (qMain + shiftMain))) + shiftMask =
        fun t : Fin κ => (sr.2.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (sr.1.getD t.val []) ⬝ᵥ qMain) ^^ (δ && sr.2.ys.getD t.val false) :=
      funext fun t => by
        cases δ <;> simp [shiftMain, shiftMask, dotProduct_add, Bool.add_eq_xor, hrK,
          Bool.zero_eq_false]
        grind
    exact congrArg PMF.pure (Prod.ext (Prod.ext rfl hqMask)
      (Prod.ext rfl (by rw [← hqMask, BitString.add_cancel_right])))

/-! ### `InvHC` preservation lemmas and honest-verifier algebraic consistency -/

theorem InvHC.init (c κ : ℕ) (C : Finset (Fin 2)) :
    InvHC c κ C ({} : HComSimState c κ) { cap := c } := by
  constructor <;> simp

theorem InvHC.of_startCommitterSetup {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hcsF : sS.committerSetup = false) :
    let dummy := List.replicate (c + κ) false
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.senderMsgs.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with senderMsgs := some ⟨dummy, dummy⟩ } }
      else sS.sub sid
    InvHC c κ C { sS with committerSetup := true, sub := sub' } sF := by
  intro dummy sub'
  obtain ⟨_, _, _, hoeNil⟩ := hI.not_cs hcsF
  have hsubJ (j : Fin (4 * κ)) : sub' j.val =
      { sS.sub j.val with ot := { (sS.sub j.val).ot with senderMsgs := some ⟨dummy, dummy⟩ } } := by
    have := hI.sub_sm j
    grind [Option.isNone_iff_eq_none, Option.isSome_eq_false_iff]
  exact
    { hI with
      msgLen_eq := fun sid => by grind [hI.msgLen_eq sid]
      sub_ge_none := fun sid hge => by grind [hI.sub_ge_none sid hge]
      sub_sm := fun j => by simp [hsubJ j], not_cs := fun h => by cases h
      sub_not_both := fun j => by grind [hsubJ j, hI.sub_not_both j]
      sub_del_imp := fun j hd => by grind [hsubJ j, hI.sub_del_imp]
      delQ_iff := fun j => ⟨(hI.delQ_iff j).1, fun h1 => by
        simp [hsubJ j, (hoeNil j).2, ((hI.delQ_iff j).2 h1).1.mp (hoeNil j).2]⟩
      honVer_rc := fun h1 j => by grind [hsubJ j, hI.honVer_rc h1 j]
      honVer_chal := fun h1 es hch =>
        let ⟨_, hvs, hlen, hd⟩ := hI.honVer_chal h1 es hch
        ⟨fun _ => rfl, hvs, hlen, fun j => by grind [hsubJ j, hd j]⟩ }

theorem InvHC.of_sendCommit {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hcsT : sS.committerSetup = true) {id : ℕ} (hsd : sS.sentD id = none)
    {b : Bool} (hb : sF.bits id = some b) (d : Bool) :
    InvHC c κ C { sS with sentD := Function.update sS.sentD id (some d) } sF :=
  { hI with
    not_cs := fun h => by grind
    sentD_imp := fun id' h' => by
      have := hI.bits_lt id
      have := hI.sentD_imp id'
      grind [Function.update_apply]
    openEqs_wf := fun j e he =>
      let ⟨hs, hv⟩ := hI.openEqs_wf j e he
      ⟨fun i hi => by grind [Function.update_apply, hs i hi], hv⟩
    sentOpen_wf := fun ids y tag ho =>
      let ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids y tag ho
      ⟨h1, fun id' hid' => by grind [Function.update_apply, h2 id' hid'], h3, fun j => by
        simpa [xorBits_update_of_allCommitted (id₀ := id) (v := d) (List.all_eq_true.mpr h2)
          (by simp [hsd])] using h4 j⟩
    honVer_recvD := fun h1 id' =>
      ⟨(hI.honVer_recvD h1 id').1, fun d' hd' => by
        grind [Function.update_apply, (hI.honVer_recvD h1 id').2 d' hd']⟩ }

theorem InvHC.of_sendOpen {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hcsT : sS.committerSetup = true) {ids : List ℕ} {v : Bool} (hop : sF.opened ids = some v)
    (hids_sd : ∀ id ∈ ids, (sS.sentD id).isSome = true)
    {tag : BitString (4 * κ)}
    (htag : tag ∈ (Probability.PMF.pi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).support) :
    InvHC c κ C
      { sS with
        sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
        openEqs := updateOpenEqs (linVec c ids) v sS.delQ sS.openEqs tag } sF := by
  have htagJ := (Probability.PMF.mem_support_pi_iff _ _).mp htag
  exact
    { hI with
      not_cs := fun h => by grind
      openEqs_ne := fun j => by
        cases hdel : sS.delQ j with
        | some _ => simpa [updateOpenEqs, hdel] using hI.openEqs_ne j
        | none =>
          have ht := htagJ j
          simp only [updateOpenEqs, simOpenBitLaw, hdel, List.map_cons] at ht ⊢
          split_ifs at ht with hboth h0
          · cases tag j <;> simp [hboth.1, hboth.2]
          · exact ((PMF.mem_support_pure_iff _ _).mp ht).symm ▸ h0
          · exact ((PMF.mem_support_pure_iff _ _).mp ht).symm ▸
              linSol_cons_nonempty_of_not (hI.openEqs_ne j) h0
      openEqs_wf := fun j e he => by
        cases hdel : sS.delQ j with
        | some _ => exact hI.openEqs_wf j e (by simpa [updateOpenEqs, hdel] using he)
        | none =>
          rcases (by simpa [updateOpenEqs, hdel] using he) with rfl | he'
          · exact ⟨fun i hi => Classical.byContradiction fun hnot => by
                simp [linVec_apply_of_notMem fun h => hnot (hids_sd i.val h)] at hi,
              (linVec_dotProduct_eq_xorBits sF.bits fun id hid =>
                (hI.sentD_imp id (hids_sd id hid)).1).trans (hI.opened_eq ids v hop).2.symm⟩
          · exact hI.openEqs_wf j e he'
      sentOpen_wf := fun ids' y' tag' ho' => by
        rcases eq_or_ne ids' ids with rfl | h
        · rcases Prod.mk.inj (Option.some.inj (by simpa using ho'.symm)) with ⟨rfl, rfl⟩
          exact ⟨hop, hids_sd, List.length_ofFn, fun j => by
            cases hdel : sS.delQ j with
            | none => simp [updateOpenEqs, hdel]
            | some _ => simpa [simOpenBitLaw, hdel, PMF.mem_support_pure_iff] using htagJ j⟩
        · obtain ⟨h1, h2, h3, h4⟩ :=
            hI.sentOpen_wf ids' y' tag' (by simpa [Function.update_of_ne h] using ho')
          exact ⟨h1, h2, h3, fun j => by
            have := h4 j
            cases hdel : sS.delQ j <;> simp_all [updateOpenEqs]⟩ }

theorem InvHC.of_deliver_corruptVerifier {c κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {sid : ℕ} (hsid : sid < 4 * κ) (hcsT : sS.committerSetup = true)
    (hnd : (sS.sub sid).ot.delivered = false) (hna : (sS.sub sid).ot.aborted = false)
    {δ : Bool} (hrc : (sS.sub sid).ot.receiverChoice = some δ)
    {qMain : BitString c} {qMask : BitString κ}
    (hqMem : qMain ∈ linSol c ((sS.openEqs ⟨sid, hsid⟩).map fun e =>
      (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i => (sS.sentD i.val).getD false) ^^ e.idealVal)))))
    (hqK : ∀ es resp, sS.setupResp = some (es, resp) →
      qMask = fun t : Fin κ =>
        (resp.tags.getD t.val []).getD sid false ^^
          (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false)) :
    let qWord := mkWord (qMain, qMask)
    let st' : FixedLenOTState :=
      { sS.sub sid with ot := { (sS.sub sid).ot with
        senderMsgs := some ⟨qWord, qWord⟩, delivered := true } }
    InvHC c κ C
      { sS with
        sub := Function.update sS.sub sid st'
        delQ := Function.update sS.delQ ⟨sid, hsid⟩
          (some { choice := δ, main := qMain, mask := qMask }) } sF := by
  intro qWord st'
  exact
    { hI with
      msgLen_eq := fun sid' => by grind [Function.update_apply, hI.msgLen_eq sid']
      sub_ge_none := fun sid' hge => by grind [Function.update_apply, hI.sub_ge_none sid' hge]
      sub_sm := fun j => by grind [Function.update_apply, hI.sub_sm j]
      sub_not_both := fun j => by grind [Function.update_apply, hI.sub_not_both j]
      sub_del_imp := fun j hd => by grind [Function.update_apply, hI.sub_del_imp]
      not_cs := fun h => by grind
      setupResp_wf := fun es resp hsr =>
        let ⟨h1', h2', h3', h4', h5', h6'⟩ := hI.setupResp_wf es resp hsr
        ⟨h1', h2', h3', h4', h5', fun j entry hed t => by
          grind [Function.update_apply, hqK es resp hsr, h6' j entry]⟩
      sentOpen_wf := fun ids y tag ho =>
        let ⟨h1', h2', h3', h4'⟩ := hI.sentOpen_wf ids y tag ho
        ⟨h1', h2', h3', fun j => by
          rcases eq_or_ne j ⟨sid, hsid⟩ with rfl | hj
          · have hsat := (mem_linSol_iff.mp hqMem) _ (List.mem_map.mpr
              ⟨_, ((hI.delQ_iff ⟨sid, hsid⟩).2 h1).1.mpr hnd ▸ h4' ⟨sid, hsid⟩, rfl⟩)
            simp only [Function.update_self, linVec_dotProduct_eq_xorBits sS.sentD fun id hid =>
              (hI.sentD_imp id (h2' id hid)).1] at hsat ⊢
            grind
          · simpa [Function.update_of_ne hj] using h4' j⟩
      delQ_iff := fun j => ⟨fun hn => absurd h1 hn, fun _ => by
        have := (hI.delQ_iff j).2 h1
        grind [Function.update_apply, Fin.ext_iff]⟩
      honVer_rc := fun hn => absurd h1 hn, honVer_chal := fun hn => absurd h1 hn }

theorem InvHC.of_commit {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {id : ℕ} (hid : id < c) (hbn : sF.bits id = none) (b : Bool) :
    InvHC c κ C sS { sF with bits := Function.update sF.bits id (some b) } := by
  have hsdNone : sS.sentD id = none := Option.eq_none_iff_forall_ne_some.mpr fun _ h => by
    simpa [hbn] using (hI.sentD_imp id (by simp [h])).2
  exact
    { hI with
      bits_lt := fun id' h' => by
        have := hI.bits_lt id'
        grind [Function.update_apply]
      opened_eq := fun ids v ho =>
        let ⟨hall, hv⟩ := hI.opened_eq ids v ho
        ⟨fun id' hid' => by grind [Function.update_apply, hall id' hid'],
          hv.trans (xorBits_update_of_allCommitted (v := b) (List.all_eq_true.mpr hall)
            (by simp [hbn])).symm⟩
      sentD_imp := fun id' h' => by
        have := hI.sentD_imp id' h'
        grind [Function.update_apply, Option.isSome_none]
      openEqs_wf := fun j e he =>
        let ⟨hs, hv⟩ := hI.openEqs_wf j e he
        ⟨hs, hv ▸ Finset.sum_congr rfl fun i _ => by
          grind [Function.update_apply, Bool.mul_eq_and, Option.isSome_none]⟩ }

theorem InvHC.of_openLin {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {ids : List ℕ} (hc : ids.all (fun id => (sF.bits id).isSome) = true) :
    InvHC c κ C sS
      { sF with opened := Function.update sF.opened ids (some (xorBits sF.bits ids)) } :=
  { hI with
    opened_eq := fun ids' v ho => by
      grind [Function.update_apply, hI.opened_eq, List.all_eq_true.mp hc]
    sentOpen_wf := fun ids' y' tag' ho =>
      let ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids' y' tag' ho
      ⟨by grind [Function.update_apply, (hI.opened_eq ids' y' h1).2], h2, h3, h4⟩
    honVer_recvOpen := fun h1 ids' =>
      ⟨fun y' => by
        have hro := hI.honVer_recvOpen h1 ids'
        cases hcur : sS.recvOpen ids'
        · grind [Function.update_apply, hro.1 y', hro.2 hcur]
        · have := (hI.opened_eq ids' _ ((hro.1 _).mp hcur).2).2
          grind [Function.update_apply, hro.1 y', hI.opened_eq], (hI.honVer_recvOpen h1 ids').2⟩ }

theorem InvHC.of_sub_step {c κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (hnot : ¬((1 : Fin 2) ∈ C ∧ rq = .inr .deliver))
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF) :
    let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
    InvHC c κ C { sS with sub := Function.update sS.sub sid p.2 } sF := by
  intro p
  obtain ⟨hmlP, hnbP, hdelP, hsmAll, hrcHonP, _, hfrzP, hndP, _, _⟩ :=
    routedPure_fixedLen_fields rq (sS.sub sid)
  have hsmP := hsmAll h0
  have hrcPres (hrc0 : (sS.sub sid).ot.receiverChoice.isSome = true) :
      p.2.ot.receiverChoice = (sS.sub sid).ot.receiverChoice :=
    if h1 : (1 : Fin 2) ∈ C then (hndP fun he => hnot ⟨h1, he⟩).2 hrc0 else hrcHonP h1
  exact
    { hI with
      msgLen_eq := fun sid' => by grind [Function.update_apply, hI.msgLen_eq sid']
      sub_ge_none := fun sid' hge => by grind [Function.update_apply, hI.sub_ge_none sid' hge]
      sub_sm := fun j => by grind [Function.update_apply, hI.sub_sm j]
      sub_not_both := fun j => by grind [Function.update_apply, hI.sub_not_both j]
      sub_del_imp := fun j hd => by grind [Function.update_apply, hI.sub_del_imp, hI.sub_sm]
      delQ_iff := fun j => ⟨(hI.delQ_iff j).1, fun h1 => by
        have := hndP fun he => hnot ⟨h1, he⟩
        have := (hI.delQ_iff j).2 h1
        grind [Function.update_apply]⟩
      honVer_rc := fun h1 j => by grind [Function.update_apply, hrcHonP h1, hI.honVer_rc h1 j]
      honVer_chal := fun h1 es hch =>
        let ⟨hcs', hvs', hlen, hd⟩ := hI.honVer_chal h1 es hch
        ⟨hcs', hvs', hlen, fun j => by grind [Function.update_apply, hd j]⟩ }

theorem mkSetupResp_eq_of_support {c κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {es : List (List Bool)} {resp : SetupResp} (hsr : sS.setupResp = some (es, resp))
    {rMain : BitString c} {rMask : BitString κ} {m0 : Fin (4 * κ) → BitString c × BitString κ}
    (hrK : rMask ∈ (rMaskLaw c κ sS.setupResp rMain).support)
    (hm0S : ∀ j : Fin (4 * κ), m0 j ∈ (m0SessLaw sS rMain rMask j).support) :
    resp = mkSetupResp c κ (mkWord (rMain, rMask))
      (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) es := by
  obtain ⟨_, hysLen, htagsLen, htagRowLen, _, _⟩ := hI.setupResp_wf es resp hsr
  simp only [rMaskLaw, hsr, PMF.mem_support_pure_iff] at hrK
  rcases resp with ⟨ys, tags⟩
  refine congrArg₂ SetupResp.mk
    (list_eq_ofFn_of_getD hysLen fun t => by
      simp only [checkVal_mkWord, hrK]
      grind)
    (list_eq_ofFn_of_getD htagsLen fun t =>
      list_eq_ofFn_of_getD (htagRowLen t) fun j => by
        have hm0j := hm0S j
        supp_cases hm0j [m0SessLaw, m0MaskLaw, (hI.delQ_iff j).1 h1, hsr] with ⟨m0M, _, hpairEq⟩
        obtain ⟨h1', h2'⟩ := Prod.mk.inj hpairEq
        simp only [List.getD_ofFn, checkVal_mkWord, ← h1', ← h2']
        grind)

theorem InvHC.of_sendSetupResponse {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hcsT : sS.committerSetup = true) {es : List (List Bool)} (hlen : es.length = κ)
    (hchalEq : (1 : Fin 2) ∉ C → sS.chalEs = some es)
    {ys : BitString κ} {cols : Fin (4 * κ) → BitString κ}
    (hcols : cols ∈ (Probability.PMF.pi (setupColLaw es ys sS.delQ)).support) :
    InvHC c κ C
      { sS with
        setupResp := some (es,
          { ys := List.ofFn ys
            tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }) }
      sF :=
  { hI with
    not_cs := fun h => by simp [hcsT] at h
    setupResp_wf := fun es' resp' heq => by
      rcases Prod.mk.inj (Option.some.inj heq.symm) with ⟨rfl, rfl⟩
      refine ⟨hlen, List.length_ofFn, List.length_ofFn, fun _ => by simp, hchalEq,
        fun j entry hd t => ?_⟩
      have hj := (Probability.PMF.mem_support_pi_iff _ _).mp hcols j
      dsimp only at hd
      simp only [setupColLaw, hd, PMF.mem_support_pure_iff] at hj
      simp [hj] }

theorem InvHC.of_honVer_sendSetupChallenge {c κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hchal : sS.chalEs = none) (hvsT : sS.verifierSetup = true)
    (hcsPos : 0 < κ → sS.committerSetup = true)
    (hdelAll : ∀ j : Fin (4 * κ),
      (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false)
    (esVec : Fin κ → BitString c) :
    InvHC c κ C
      { sS with chalEs := some (List.ofFn fun t => List.ofFn (esVec t)), extractedU := none }
      sF :=
  { hI with
    setupResp_wf := fun es' resp' hsr =>
      absurd ((hI.setupResp_wf es' resp' hsr).2.2.2.2.1 h1) (by simp [hchal])
    honVer_chal := fun _ es' h' => by
      rcases Option.some.inj h' with rfl
      exact ⟨hcsPos, hvsT, List.length_ofFn, hdelAll⟩
    honVer_sp := fun _ hsp => ⟨(hI.honVer_sp h1 hsp).1, rfl⟩ }

theorem kernelHC_bind_indep {c κ : ℕ} {α β : Type} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState}
    (h1 : (1 : Fin 2) ∉ C) (hvsT : sS.verifierSetup = true)
    (p : PMF α) (f : α → HComSimState c κ)
    (hf : ∀ a ∈ p.support, (f a).verifierSetup = true ∧ (f a).committerSetup = sS.committerSetup ∧
      (f a).sentD = sS.sentD ∧ (f a).setupResp = sS.setupResp ∧
      (f a).delQ = sS.delQ ∧ (f a).openEqs = sS.openEqs)
    (g : HComHybridState × (ℕ → FixedLenOTState) → PMF β)
    (h : α → HComHybridState × (ℕ → FixedLenOTState) → β)
    (hstep : ∀ Δ optS, (sS.committerSetup = true ↔ optS.isSome = true) →
      g (realStateHC C sS sF optS (some Δ)) =
        p.map fun a => h a (realStateHC C (f a) sF optS (some Δ))) :
    (kernelHC C (sS, sF)).bind g = p.bind fun a => (kernelHC C (f a, sF)).map (h a) := by
  have hsEq (a : α) (ha : a ∈ p.support) : setupOptLawHC (f a) sF = setupOptLawHC sS sF := by
    obtain ⟨_, hcs', hsd', hsr', hdq', hoe'⟩ := hf a ha
    simp only [setupOptLawHC, hcs', hsd', hsr', show m0SessLaw (f a) = m0SessLaw sS from
      funext fun _ => funext fun _ => funext fun _ => by simp [m0SessLaw, m0MainLaw, m0MaskLaw,
        hdq', hoe', hsr']]
  have hkEq (s : HComSimState c κ) (hvs : s.verifierSetup = true) : kernelHC C (s, sF) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun Δ =>
        (setupOptLawHC s sF).map fun optS => realStateHC C s sF optS (some Δ) := by
    simp [kernelHC_eq, deltaLawHC, h1, hvs, pmf_norm]
  rw [hkEq sS hvsT, Probability.PMF.bind_congr_on_support p _ _ fun a ha => by
    rw [hkEq (f a) (hf a ha).1, hsEq a ha]]
  simp only [pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (BitString (4 * κ)))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
  pmf_hoist (setupOptLawHC sS sF)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun optS hoptS => hstep Δ optS ?_
  cases hcs : sS.committerSetup <;> simp only [setupOptLawHC, hcs, Bool.false_eq_true, ↓reduceIte,
    PMF.mem_support_pure_iff] at hoptS
  · simp [hoptS]
  · supp_cases hoptS
    simp

theorem InvHC.openEqs_shift {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (j₀ : Fin (4 * κ)) (δ : Bool) {rMain : BitString c}
    (hr : rMain ∈ affSet (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits)) :
    ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit)).map
        (fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ if δ then rMain else 0))) =
      (sS.openEqs j₀).map fun e =>
        (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i => (sS.sentD i.val).getD false) ^^
          e.idealVal))) := by
  simp only [List.map_map]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨hs, hv⟩ := hI.openEqs_wf j₀ e he
  cases δ <;> simp [dotProduct_openEq_rMain hr hs hv, show (0 : Bool) = false from rfl]

theorem InvHC.linSol_qEqs_nonempty {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (j₀ : Fin (4 * κ)) (δ : Bool) :
    (linSol c ((sS.openEqs j₀).map fun e =>
      (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i => (sS.sentD i.val).getD false) ^^
        e.idealVal))))).Nonempty := by
  obtain ⟨r0, hr0⟩ := affSet_nonempty (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits)
  exact hI.openEqs_shift j₀ δ hr0 ▸ linSol_shift_nonempty (hI.openEqs_ne j₀) _

end Cslib.Crypto.Protocols.UC.HCom
