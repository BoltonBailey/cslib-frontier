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
import CslibFrontier.Tactic.UpdateSimp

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
      ⟨k, hk⟩ (f ⟨k, hk⟩) = fun j : Fin m => if j.val < k + 1 then f j else PMF.pure base := by
  funext j
  by_cases hjk : j = ⟨k, hk⟩
  · subst hjk
    simp
  · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
    update_simp
    by_cases hlt : j.val < k
    · simp [hlt, show j.val < k + 1 by omega]
    · simp [hlt, show ¬ (j.val < k + 1) by omega]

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
    simp only [simSetupTagsLoop, ProbComp.eval_pure, Nat.not_lt_zero, ↓reduceIte]
    exact (Probability.PMF.pi_pure (fun _ : Fin (4 * κ) => (0 : BitString κ))).symm
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop]
    rw [ProbComp.eval_bind, eval_simSetupTagsLoop_prefix es ys delQ k (by omega),
      ← pi_prefix_update (0 : BitString κ) _ hk, ← pi_bind_prefix_step]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun acc _ => ?_
    cases delQ ⟨k, hk⟩ with
    | some entry => simp [ProbComp.eval_pure]
    | none =>
      rw [ProbComp.eval_bind, eval_uniformBits, uniformList, PMF.bind_map, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun col _ => ?_
      simp [ofList_ofFn, ProbComp.eval_pure]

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
  | 0, _ => by
    simp only [simOpenTagLoop, ProbComp.eval_pure, Nat.not_lt_zero, ↓reduceIte]
    rw [Probability.PMF.pi_pure (fun _ : Fin (4 * κ) => false), PMF.pure_map]
    rfl
  | k + 1, hk => by
    dsimp only [simOpenTagLoop]
    rw [ProbComp.eval_bind, eval_simOpenTagLoop_prefix ids v sentD delQ openEqs k (by omega),
      ← pi_prefix_update false (simOpenBitLaw ids v sentD delQ openEqs) hk,
      ← pi_bind_prefix_step, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
    dsimp only [Function.comp_def]
    have heq_j : (fun j : Fin (4 * κ) => if j.val < k then
        updateOpenEqs (linVec c ids) v delQ openEqs tag j else openEqs j) ⟨k, hk⟩ =
        openEqs ⟨k, hk⟩ := by simp
    have hupd_eq (b : Bool) (hdel : delQ ⟨k, hk⟩ = none) :
        Function.update
          (fun j : Fin (4 * κ) => if j.val < k then
            updateOpenEqs (linVec c ids) v delQ openEqs tag j else openEqs j)
          ⟨k, hk⟩ ({ vec := linVec c ids, idealVal := v, tagBit := b } :: openEqs ⟨k, hk⟩) =
        fun j : Fin (4 * κ) => if j.val < k + 1 then
          updateOpenEqs (linVec c ids) v delQ openEqs (Function.update tag ⟨k, hk⟩ b) j
        else openEqs j := by
      funext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        simp [updateOpenEqs, hdel]
      · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
        by_cases hlt' : j.val < k
        · have hlt'' : j.val < k + 1 := by omega
          simp [Function.update_of_ne hjk, hlt', hlt'', updateOpenEqs]
        · have hlt'' : ¬ (j.val < k + 1) := by omega
          simp [Function.update_of_ne hjk, hlt', hlt'']
    cases hdel : delQ ⟨k, hk⟩ with
    | some entry =>
      simp only [simOpenBitLaw, hdel, ProbComp.eval_pure, PMF.pure_map]
      congr 1
      refine Prod.ext rfl ?_
      funext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        simp [updateOpenEqs, hdel]
      · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
        by_cases hlt' : j.val < k
        · have hlt'' : j.val < k + 1 := by omega
          simp [hlt', hlt'', updateOpenEqs, Function.update_of_ne hjk]
        · have hlt'' : ¬ (j.val < k + 1) := by omega
          simp [hlt', hlt'']
    | none =>
      simp only [simOpenBitLaw, hdel, heq_j, gf2ConsistentBitString_eq_true_iff, Bool.and_eq_true]
      by_cases hboth :
          (linSol c ((linVec c ids, false) ::
            (openEqs ⟨k, hk⟩).map fun e => (e.vec, e.tagBit))).Nonempty ∧
          (linSol c ((linVec c ids, true) ::
            (openEqs ⟨k, hk⟩).map fun e => (e.vec, e.tagBit))).Nonempty
      · simp only [hboth.1, hboth.2, and_self, ↓reduceIte, ProbComp.eval_bind, eval_unifBool]
        rw [PMF.map_comp, PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
        rw [ProbComp.eval_pure, hupd_eq b hdel]
        rfl
      · simp only [hboth, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_map, hupd_eq _ hdel]

theorem eval_simOpenTagLoop {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    (simOpenTagLoop ids v sentD delQ openEqs (4 * κ) le_rfl).eval =
      (Probability.PMF.pi (simOpenBitLaw ids v sentD delQ openEqs)).map fun tag =>
        (tag, updateOpenEqs (linVec c ids) v delQ openEqs tag) := by
  rw [eval_simOpenTagLoop_prefix]
  have hpi : (fun j : Fin (4 * κ) =>
      if j.val < 4 * κ then simOpenBitLaw ids v sentD delQ openEqs j else PMF.pure false) =
      simOpenBitLaw ids v sentD delQ openEqs := funext fun j => by simp [j.isLt]
  rw [hpi]
  congr 1
  funext tag
  exact Prod.ext rfl (funext fun j => by simp [j.isLt])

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

theorem length_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    (mkWord p).length = c + κ := by
  simp [mkWord]

theorem getD_mkWord_lt {c κ : ℕ} (p : BitString c × BitString κ) {id : ℕ} (h : id < c) :
    (mkWord p).getD id false = p.1 ⟨id, h⟩ := by
  simp [mkWord, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

private theorem getD_mkWord_add {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ) :
    (mkWord p).getD (c + t.val) false = p.2 t := by
  simp [mkWord, List.getD_eq_getElem?_getD, t.isLt]

private theorem ofList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    ofList c (mkWord p) = p.1 := funext fun i => getD_mkWord_lt p i.isLt

theorem checkVal_mkWord {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ)
    (e : List Bool) :
    checkVal c t.val e (mkWord p) = (p.2 t ^^ (ofList c e ⬝ᵥ p.1)) := by
  simp only [checkVal, dotMain, getD_mkWord_add, ofList_mkWord]

theorem xorList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    xorList (mkWord p) ids = linVec c ids ⬝ᵥ p.1 := by
  rw [← linVec_dotProduct_ofList (mkWord p) hids, ofList_mkWord]

theorem listXor_mkWord_pair {c κ : ℕ} (p q : BitString c × BitString κ) :
    listXor (c + κ) [mkWord p, mkWord q] = mkWord (p.1 + q.1, p.2 + q.2) := by
  refine List.ext_getElem (by simp [length_mkWord]) fun i hi _ => ?_
  have hiL : i < c + κ := by simpa [length_mkWord] using hi
  have hget := getD_listXor_pair (c + κ) (mkWord p) (mkWord q) i hiL
  have h1 : (listXor (c + κ) [mkWord p, mkWord q])[i] =
      (listXor (c + κ) [mkWord p, mkWord q]).getD i false := by
    simp [List.getD_eq_getElem?_getD, hiL]
  have h2 : (mkWord (p.1 + q.1, p.2 + q.2))[i] =
      (mkWord (p.1 + q.1, p.2 + q.2)).getD i false := by
    simp [List.getD_eq_getElem?_getD, length_mkWord, hiL]
  rw [h1, h2, hget]
  by_cases hic : i < c
  · simp only [getD_mkWord_lt _ hic, Pi.add_apply, Bool.add_eq_xor]
  · have ht : i - c < κ := by omega
    have hiEq : i = c + (i - c) := by omega
    conv_lhs => rw [hiEq]
    conv_rhs => rw [hiEq]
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
  · have hi : i ∈ sentDSet c sentD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp i he⟩
    have hri := (mem_affSet_iff.mp hr) i hi
    simp [hri, rMainKnown, Bool.mul_eq_and, Bool.add_eq_xor]

/-! ### Key sampling / disintegration steps (`0 ∉ C`) -/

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
  dsimp only
  let mkResp (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
    { ys := List.ofFn ys
      tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
  let sS' (cols : Fin (4 * κ) → BitString κ) : HComSimState c κ :=
    { sS with setupResp := some (es, mkResp cols) }
  have hm0_dis (j : Fin (4 * κ)) :
      (m0SessLaw sS rMain rMask j).map
        (fun p => ((fun t : Fin κ => p.2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ p.1)), p)) =
      (setupColLaw es ys sS.delQ j).bind fun col =>
        (m0SessLaw (sS' (fun _ => col)) rMain rMask j).map (col, ·) := by
    cases hdel : sS.delQ j with
    | some entry =>
      simp only [m0SessLaw, m0MainLaw, m0MaskLaw, setupColLaw, sS', hdel, PMF.pure_bind,
        PMF.pure_map]
      congr 1
      refine Prod.ext ?_ rfl
      funext t
      rw [hys]
      cases entry.choice
      · simp
      · simp only [↓reduceIte, Bool.true_and, Pi.add_apply, dotProduct_add, Bool.add_eq_xor]
        cases entry.mask t <;> cases rMask t <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ entry.main <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ rMain <;> rfl
    | none =>
      have hml (col : BitString κ) :
          m0MainLaw { sS with setupResp := some (es, mkResp (fun _ => col)) } rMain j =
            m0MainLaw sS rMain j := rfl
      simp only [m0SessLaw, m0MaskLaw, setupColLaw, hdel, hsr, sS', PMF.map_bind,
        PMF.map_comp, PMF.pure_map, Function.comp_def]
      simp_rw [hml]
      pmf_hoist (m0MainLaw sS rMain j)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0M _ => ?_
      let dotM : BitString κ := fun t => ofList c (es.getD t.val []) ⬝ᵥ m0M
      rw [PMF.map]
      relabel_uniform (Equiv.addRight dotM) with m0K
      dsimp only [Function.comp_def]
      congr 1
      refine Prod.ext ?_ ?_
      · funext t
        simp [dotM, Bool.add_eq_xor]
      · refine Prod.ext rfl ?_
        funext t
        simp only [mkResp, dotM, List.getD_ofFn, Equiv.coe_addRight, Pi.add_apply,
          Bool.add_eq_xor]
        cases m0K t <;> cases ofList c (es.getD t.val []) ⬝ᵥ m0M <;> rfl
  calc (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map (fun m0 =>
          ((fun j t => (m0 j).2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0))
      = ((Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 j =>
          ((fun t : Fin κ => (m0 j).2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0 j)).map
          (fun f => (fun j => (f j).1, fun j => (f j).2)) := by
        rw [PMF.map_comp]
        rfl
    _ = (Probability.PMF.pi fun j => (setupColLaw es ys sS.delQ j).bind fun col =>
          (m0SessLaw (sS' (fun _ => col)) rMain rMask j).map (col, ·)).map
          (fun f => (fun j => (f j).1, fun j => (f j).2)) := by
        rw [← Probability.PMF.pi_map (f := fun _ (p : BitString c × BitString κ) =>
            ((fun t : Fin κ => p.2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ p.1)), p)),
          congrArg Probability.PMF.pi (funext hm0_dis)]
    _ = (Probability.PMF.pi (setupColLaw es ys sS.delQ)).bind fun cols =>
          (Probability.PMF.pi (m0SessLaw (sS' cols) rMain rMask)).map (cols, ·) := by
        rw [Probability.PMF.pi_bind_pair]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun cols _ => ?_
        congr 1
        refine congrArg Probability.PMF.pi (funext fun j => ?_)
        cases hdel : sS.delQ j <;> simp [m0SessLaw, m0MainLaw, m0MaskLaw, hdel, sS', mkResp]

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
  dsimp only
  let a := linVec c ids
  let sS' (tag : BitString (4 * κ)) : HComSimState c κ :=
    { sS with
      sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
      openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
  have hm0_dis (j : Fin (4 * κ)) :
      (m0SessLaw sS rMain rMask j).map (fun p => (a ⬝ᵥ p.1, p)) =
      (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
        (m0SessLaw (sS' (fun _ => bit)) rMain rMask j).map (bit, ·) := by
    cases hdel : sS.delQ j with
    | some entry =>
      simp only [m0SessLaw, m0MainLaw, m0MaskLaw, simOpenBitLaw, hdel, sS',
        PMF.pure_bind, PMF.pure_map]
      congr 1
      refine Prod.ext ?_ rfl
      cases entry.choice
      · simp [a]
      · simp only [↓reduceIte, Bool.true_and, dotProduct_add, Bool.add_eq_xor, a, ha_rMain]
        cases linVec c ids ⬝ᵥ entry.main <;> cases xorBits sS.sentD ids <;> cases v <;> rfl
    | none =>
      let eqs0 := (sS.openEqs j).map fun e => (e.vec, e.tagBit)
      have hne := hneAll j
      have hmain : (m0MainLaw sS rMain j).map (fun m0M => (a ⬝ᵥ m0M, m0M)) =
          (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
            (m0MainLaw (sS' (fun _ => bit)) rMain j).map (bit, ·) := by
        have hdot (bit : Bool) (hbit : (linSol c ((a, bit) :: eqs0)).Nonempty) :
            (PMF.uniformOfFinset (linSol c ((a, bit) :: eqs0)) hbit).map
                (fun m0M => (a ⬝ᵥ m0M, m0M)) =
              (PMF.uniformOfFinset (linSol c ((a, bit) :: eqs0)) hbit).map (bit, ·) :=
          Probability.PMF.map_congr_on_support _ _ _ fun m0M hm0M =>
            Prod.ext
              ((mem_linSol_iff.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hm0M))
                (a, bit) (List.mem_cons_self ..))
              rfl
        simp only [m0MainLaw, simOpenBitLaw, hdel, sS', updateOpenEqs, hne, ↓reduceDIte]
        by_cases h0ne : (linSol c ((a, false) :: eqs0)).Nonempty
        · by_cases h1ne : (linSol c ((a, true) :: eqs0)).Nonempty
          · simp only [a, eqs0, h0ne, h1ne, and_self, ↓reduceIte]
            rw [uniform_linSol_disintegrate hne a h0ne h1ne, PMF.map_bind]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
            have hneB : (linSol c ((a, bit) :: eqs0)).Nonempty := by cases bit <;> assumption
            simpa only [List.map_cons, a, eqs0, hneB, ↓reduceDIte] using hdot bit hneB
          · simp only [a, eqs0, h0ne, h1ne, and_false, ↓reduceIte, PMF.pure_bind, List.map_cons,
              ↓reduceDIte]
            have hpmf : PMF.uniformOfFinset (linSol c eqs0) hne =
                PMF.uniformOfFinset (linSol c ((a, false) :: eqs0)) h0ne := by
              congr 1
              exact (linSol_cons_eq_self_of_empty (b := false) h1ne).symm
            simpa only [a, eqs0, hpmf] using hdot false h0ne
        · have h1ne : (linSol c ((a, true) :: eqs0)).Nonempty := by
            obtain ⟨x, hx⟩ := hne
            cases hax : a ⬝ᵥ x
            · exact absurd ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩ h0ne
            · exact ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩
          simp only [a, eqs0, h0ne, false_and, ↓reduceIte, PMF.pure_bind, List.map_cons,
            h1ne, ↓reduceDIte]
          have hpmf : PMF.uniformOfFinset (linSol c eqs0) hne =
              PMF.uniformOfFinset (linSol c ((a, true) :: eqs0)) h1ne := by
            congr 1
            exact (linSol_cons_eq_self_of_empty (b := true) h0ne).symm
          simpa only [a, eqs0, hpmf] using hdot true h1ne
      have hlift : (m0SessLaw sS rMain rMask j).map (fun p => (a ⬝ᵥ p.1, p)) =
          ((m0MainLaw sS rMain j).map (fun m0M => (a ⬝ᵥ m0M, m0M))).bind fun q =>
            (m0MaskLaw sS rMask j q.2).map fun m0K => (q.1, (q.2, m0K)) := by
        simp [m0SessLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [hlift, hmain, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
      simp [m0SessLaw, m0MaskLaw, sS', hdel, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
  calc (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map
          (fun m0 => ((fun j => a ⬝ᵥ (m0 j).1), m0))
      = ((Probability.PMF.pi (m0SessLaw sS rMain rMask)).map
          fun m0 j => (a ⬝ᵥ (m0 j).1, m0 j)).map
          (fun f => (fun j => (f j).1, fun j => (f j).2)) := by
        rw [PMF.map_comp]
        rfl
    _ = (Probability.PMF.pi fun j =>
          (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
            (m0SessLaw (sS' (fun _ => bit)) rMain rMask j).map (bit, ·)).map
          (fun f => (fun j => (f j).1, fun j => (f j).2)) := by
        rw [← Probability.PMF.pi_map (f := fun _ (p : BitString c × BitString κ) => (a ⬝ᵥ p.1, p)),
          congrArg Probability.PMF.pi (funext hm0_dis)]
    _ = (Probability.PMF.pi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).bind fun tag =>
          (Probability.PMF.pi (m0SessLaw (sS' tag) rMain rMask)).map (tag, ·) := by
        rw [Probability.PMF.pi_bind_pair]
        rfl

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
  dsimp only
  let shiftMain : BitString c := if δ then rMain else 0
  let shiftMask : BitString κ := if δ then rMask else 0
  have hmain_shift : (m0MainLaw sS rMain j₀).map (fun m0M => (m0M + shiftMain, m0M)) =
      (PMF.uniformOfFinset (linSol c qEqs) hneQ).map fun qMain => (qMain, qMain + shiftMain) := by
    have h1' : (m0MainLaw sS rMain j₀).map (· + shiftMain) =
        PMF.uniformOfFinset (linSol c qEqs) hneQ := by
      simp only [m0MainLaw, hdelNone, hne0, ↓reduceDIte]
      rw [uniform_linSol_map_add hne0 shiftMain]
      congr 1
      exact congrArg (linSol c) hqEqs
    rw [← h1', PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun m0M _ => ?_
    simp [BitString.add_cancel_right]
  have hstep1 : (m0SessLaw sS rMain rMask j₀).map
      (fun p => ((p.1 + shiftMain, p.2 + shiftMask), p)) =
      ((m0MainLaw sS rMain j₀).map (fun m0M => (m0M + shiftMain, m0M))).bind fun q =>
        (m0MaskLaw sS rMask j₀ q.2).map fun m0K => ((q.1, m0K + shiftMask), (q.2, m0K)) := by
    simp [m0SessLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hstep1, hmain_shift, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
  cases hsr : sS.setupResp with
  | none =>
    simp only [m0MaskLaw, hdelNone, hsr, PMF.map]
    relabel_uniform (Equiv.addRight shiftMask) with m0K
    simp [shiftMain, shiftMask, BitString.add_cancel_right]
  | some p =>
    rcases p with ⟨es, resp⟩
    simp only [rMaskLaw, hsr, PMF.mem_support_pure_iff] at hrK
    simp only [m0MaskLaw, hdelNone, hsr, PMF.pure_map, Function.comp_def]
    congr 1
    have hqMask : (fun t : Fin κ => (resp.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (es.getD t.val []) ⬝ᵥ (qMain + shiftMain))) + shiftMask =
        fun t : Fin κ => (resp.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false) := by
      funext t
      simp only [Pi.add_apply, Bool.add_eq_xor, shiftMain, shiftMask]
      cases δ
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Pi.zero_apply, Bool.false_and,
          Bool.xor_false, show (0 : Bool) = false from rfl]
      · simp only [↓reduceIte, Bool.true_and, dotProduct_add, Bool.add_eq_xor, hrK]
        cases (resp.tags.getD t.val []).getD j₀.val false <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ qMain <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ rMain <;>
          cases resp.ys.getD t.val false <;> rfl
    refine Prod.ext ?_ ?_
    · exact Prod.ext rfl hqMask
    · refine Prod.ext rfl ?_
      rw [← hqMask, BitString.add_cancel_right]

/-! ### `InvHC` preservation lemmas and honest-verifier algebraic consistency -/

theorem InvHC.init (c κ : ℕ) (C : Finset (Fin 2)) :
    InvHC c κ C ({} : HComSimState c κ) { cap := c } :=
  { cap_eq := rfl
    bits_lt := fun _ h => by simp at h
    opened_eq := fun _ _ h => by cases h
    msgLen_eq := fun _ => rfl
    sub_ge_none := fun _ _ => ⟨rfl, rfl⟩
    sub_sm := fun _ => rfl
    sub_not_both := fun _ h => by simp at h
    sub_del_imp := fun _ h => by simp at h
    not_cs := fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    sentD_imp := fun _ h => by simp at h
    setupResp_wf := fun _ _ h => by cases h
    openEqs_ne := fun _ => by simp
    openEqs_wf := fun _ _ h => by cases h
    sentOpen_wf := fun _ _ _ h => by cases h
    delQ_iff := fun _ => ⟨fun _ => rfl, fun _ => ⟨by simp, fun _ h => by cases h⟩⟩
    honVer_rc := fun _ _ => rfl
    honVer_ab := fun _ => rfl
    honVer_chal := fun _ _ h => by cases h
    honVer_sp := fun _ h => by cases h
    honVer_recvD := fun _ _ => ⟨by simp, fun _ h => by cases h⟩
    honVer_recvOpen := fun _ _ => ⟨fun _ => by simp, fun _ => rfl⟩ }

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
  have hsmNone (j : Fin (4 * κ)) : (sS.sub j.val).ot.senderMsgs = none :=
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (by simpa [hcsF] using hI.sub_sm j))
  exact
    { hI with
      msgLen_eq := fun sid => by dsimp only [sub']; split_ifs <;> exact hI.msgLen_eq sid
      sub_ge_none := fun sid hge => by
        simpa [sub', show ¬ (sid < 4 * κ) by omega] using hI.sub_ge_none sid hge
      sub_sm := fun j => by simp [sub', j.isLt, hsmNone j]
      sub_not_both := fun j => by
        simpa [sub', j.isLt, hsmNone j] using hI.sub_not_both j
      sub_del_imp := fun j hdel => by
        simp only [sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
          ↓reduceIte] at hdel ⊢
        exact ⟨trivial, (hI.sub_del_imp j hdel).2⟩
      not_cs := fun h => by cases h
      delQ_iff := fun j => by
        refine ⟨(hI.delQ_iff j).1, fun h1 => ?_⟩
        have hdel0 : (sS.sub j.val).ot.delivered = false :=
          ((hI.delQ_iff j).2 h1).1.mp (hoeNil j).2
        have hsubEq : (sub' j.val).ot.delivered = false := by
          simp [sub', j.isLt, hsmNone j, hdel0]
        exact ⟨by simp [(hoeNil j).2, hsubEq], fun entry he => by simp [(hoeNil j).2] at he⟩
      honVer_rc := fun h1 j => by simpa [sub', j.isLt, hsmNone j] using hI.honVer_rc h1 j
      honVer_chal := fun h1 es hch => by
        obtain ⟨_, hvs, hlen, hdelAll⟩ := hI.honVer_chal h1 es hch
        exact ⟨fun _ => rfl, hvs, hlen, fun j => by
          simpa [sub', j.isLt, hsmNone j] using hdelAll j⟩ }

theorem InvHC.of_sendCommit {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (hcsT : sS.committerSetup = true) {id : ℕ} (hsd : sS.sentD id = none)
    {b : Bool} (hb : sF.bits id = some b) (d : Bool) :
    InvHC c κ C { sS with sentD := Function.update sS.sentD id (some d) } sF :=
  { hI with
    not_cs := fun h => by simp [hcsT] at h
    sentD_imp := fun id' h' => by
      rcases eq_or_ne id' id with rfl | h
      · exact ⟨hI.bits_lt id' (by simp [hb]), by simp [hb]⟩
      · simpa [Function.update_of_ne h] using hI.sentD_imp id'
          (by simpa [Function.update_of_ne h] using h')
    openEqs_wf := fun j e he => by
      obtain ⟨hs, hv⟩ := hI.openEqs_wf j e he
      refine ⟨fun i hi => ?_, hv⟩
      by_cases h : i.val = id
      · simp [h]
      · simpa [Function.update_of_ne h] using hs i hi
    sentOpen_wf := fun ids y tag ho => by
      obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids y tag ho
      refine ⟨h1, fun id' hid' => ?_, h3, fun j => ?_⟩
      · by_cases h : id' = id
        · simp [h]
        · simpa [Function.update_of_ne h] using h2 id' hid'
      · have hne : id ∉ ids := fun hmem => by
          have := h2 id hmem
          simp [hsd] at this
        have hxor : xorBits (Function.update sS.sentD id (some d)) ids = xorBits sS.sentD ids := by
          have hids' : ∀ x ∈ ids, x < c := fun x hx => (hI.sentD_imp x (h2 x hx)).1
          rw [← linVec_dotProduct_eq_xorBits _ hids', ← linVec_dotProduct_eq_xorBits _ hids']
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : i.val = id
          · simp [linVec_apply_of_notMem (h ▸ hne), Bool.mul_eq_and]
          · simp [Function.update_of_ne h]
        simpa [hxor] using h4 j
    honVer_recvD := fun h1 id' => by
      refine ⟨(hI.honVer_recvD h1 id').1, fun d' hd' => ?_⟩
      obtain ⟨hlt, hsd'⟩ := (hI.honVer_recvD h1 id').2 d' hd'
      have hne : id' ≠ id := fun e => by simp [e, hsd] at hsd'
      exact ⟨hlt, by simp [Function.update_of_ne hne, hsd']⟩ }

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
  have hids_lt : ∀ id ∈ ids, id < c := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
  have hvEq : v = xorBits sF.bits ids := (hI.opened_eq ids v hop).2
  have htagJ : ∀ j : Fin (4 * κ),
      tag j ∈ (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).support :=
    (Probability.PMF.mem_support_pi_iff _ _).mp htag
  exact
    { hI with
      not_cs := fun h => by simp [hcsT] at h
      openEqs_ne := fun j => by
        dsimp only [updateOpenEqs]
        cases hdel : sS.delQ j with
        | some _ => exact hI.openEqs_ne j
        | none =>
          have ht := htagJ j
          simp only [simOpenBitLaw, hdel, List.map_cons] at ht ⊢
          by_cases h0ne : (linSol c ((linVec c ids, false) ::
              (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
          · by_cases h1ne : (linSol c ((linVec c ids, true) ::
                (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
            · cases tag j <;> assumption
            · simp only [h0ne, h1ne, and_false, ↓reduceIte, PMF.mem_support_pure_iff] at ht
              simpa [ht] using h0ne
          · have h1ne : (linSol c ((linVec c ids, true) ::
                (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty := by
              obtain ⟨x, hx⟩ := hI.openEqs_ne j
              cases hax : linVec c ids ⬝ᵥ x
              · exact absurd ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩ h0ne
              · exact ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩
            simp only [h0ne, false_and, ↓reduceIte, PMF.mem_support_pure_iff] at ht
            simpa [ht] using h1ne
      openEqs_wf := fun j e he => by
        dsimp only [updateOpenEqs] at he
        cases hdel : sS.delQ j with
        | some _ => rw [hdel] at he; exact hI.openEqs_wf j e he
        | none =>
          rw [hdel] at he
          rcases List.mem_cons.mp he with rfl | he'
          · refine ⟨fun i hi => ?_, by rw [linVec_dotProduct_eq_xorBits sF.bits hids_lt, hvEq]⟩
            by_contra hnot
            simp [linVec_apply_of_notMem (fun hmem => hnot (hids_sd i.val hmem))] at hi
          · exact hI.openEqs_wf j e he'
      sentOpen_wf := fun ids' y' tag' ho' => by
        rcases eq_or_ne ids' ids with rfl | h
        · simp only [Function.update_self, Option.some.injEq] at ho'
          rcases Prod.mk.inj ho'.symm with ⟨rfl, rfl⟩
          refine ⟨hop, hids_sd, List.length_ofFn, fun j => ?_⟩
          dsimp only [updateOpenEqs]
          cases hdel : sS.delQ j with
          | none => simp
          | some entry =>
            have ht := htagJ j
            simp only [simOpenBitLaw, hdel, PMF.mem_support_pure_iff] at ht
            simp [ht]
        · simp only [Function.update_of_ne h] at ho'
          obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids' y' tag' ho'
          refine ⟨h1, h2, h3, fun j => ?_⟩
          dsimp only [updateOpenEqs]
          have h4j := h4 j
          cases hdel : sS.delQ j with
          | some _ => rw [hdel] at h4j; exact h4j
          | none => rw [hdel] at h4j; exact List.mem_cons_of_mem _ h4j }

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
  let j₀ : Fin (4 * κ) := ⟨sid, hsid⟩
  have hdelNone : sS.delQ j₀ = none := ((hI.delQ_iff j₀).2 h1).1.mpr hnd
  let dVec : BitString c := fun i => (sS.sentD i.val).getD false
  exact
    { hI with
      msgLen_eq := fun sid' => by by_cases h : sid' = sid <;> simp [h, hI.msgLen_eq]
      sub_ge_none := fun sid' hge => by
        simpa [Function.update_of_ne (show sid' ≠ sid by omega)] using hI.sub_ge_none sid' hge
      sub_sm := fun j => by by_cases h : j.val = sid <;> simp [h, hcsT, hI.sub_sm]
      sub_not_both := fun j => by by_cases h : j.val = sid <;> simp [h, hna, hI.sub_not_both]
      sub_del_imp := fun j hdel => by
        rcases eq_or_ne j.val sid with h | h
        · exact ⟨hcsT, by simp [h, hrc]⟩
        · simpa [Function.update_of_ne h] using hI.sub_del_imp j
            (by simpa [Function.update_of_ne h] using hdel)
      not_cs := fun h => by simp [hcsT] at h
      setupResp_wf := fun es resp hsr => by
        obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hI.setupResp_wf es resp hsr
        refine ⟨h1', h2', h3', h4', h5', fun j entry hed t => ?_⟩
        rcases eq_or_ne j j₀ with rfl | hj
        · simp only [j₀, Function.update_self, Option.some.injEq] at hed
          subst hed
          rw [hqK es resp hsr]
          dsimp only
          cases (resp.tags.getD t.val []).getD sid false <;>
            cases ofList c (es.getD t.val []) ⬝ᵥ qMain <;>
            cases δ && resp.ys.getD t.val false <;> rfl
        · simp only [j₀, Function.update_of_ne hj] at hed
          exact h6' j entry hed t
      sentOpen_wf := fun ids y tag ho => by
        obtain ⟨h1', h2', h3', h4'⟩ := hI.sentOpen_wf ids y tag ho
        refine ⟨h1', h2', h3', fun j => ?_⟩
        rcases eq_or_ne j j₀ with rfl | hj
        · have hmem := h4' j₀
          rw [hdelNone] at hmem
          have hsat := (mem_linSol_iff.mp hqMem)
            (linVec c ids, tag.getD j₀.val false ^^ (δ && ((linVec c ids ⬝ᵥ dVec) ^^ y)))
            (List.mem_map.mpr ⟨_, hmem, rfl⟩)
          have hdEq : linVec c ids ⬝ᵥ dVec = xorBits sS.sentD ids :=
            linVec_dotProduct_eq_xorBits sS.sentD fun id hid => (hI.sentD_imp id (h2' id hid)).1
          simp only [j₀, Function.update_self]
          rw [hdEq] at hsat
          rw [hsat]
          cases tag.getD sid false <;> cases δ <;> cases xorBits sS.sentD ids <;> cases y <;> rfl
        · simpa [j₀, Function.update_of_ne hj] using h4' j
      delQ_iff := fun j => by
        refine ⟨fun hn => absurd h1 hn, fun _ => ?_⟩
        rcases eq_or_ne j j₀ with rfl | hj
        · simp [j₀, hrc]
        · have hne : j.val ≠ sid := fun e => hj (Fin.ext e)
          simpa [j₀, Function.update_of_ne hj, Function.update_of_ne hne] using
            (hI.delQ_iff j).2 h1
      honVer_rc := fun hn => absurd h1 hn
      honVer_ab := fun hn => absurd h1 hn
      honVer_chal := fun hn => absurd h1 hn
      honVer_sp := fun hn => absurd h1 hn
      honVer_recvD := fun hn => absurd h1 hn
      honVer_recvOpen := fun hn => absurd h1 hn }

theorem InvHC.of_commit {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {id : ℕ} (hid : id < c) (hbn : sF.bits id = none) (b : Bool) :
    InvHC c κ C sS { sF with bits := Function.update sF.bits id (some b) } := by
  have hsdNone : sS.sentD id = none := by
    cases h : sS.sentD id with
    | none => rfl
    | some _ =>
      have := (hI.sentD_imp id (by simp [h])).2
      simp [hbn] at this
  exact
    { hI with
      bits_lt := fun id' h' => by
        by_cases h : id' = id
        · exact h ▸ hid
        · exact hI.bits_lt id' (by simpa [Function.update_of_ne h] using h')
      opened_eq := fun ids v ho => by
        obtain ⟨hall, hv⟩ := hI.opened_eq ids v ho
        have hni : id ∉ ids := fun hm => by
          have := hall id hm
          simp [hbn] at this
        refine ⟨fun id' hid' => ?_, ?_⟩
        · have hne : id' ≠ id := fun e => hni (e ▸ hid')
          simpa [Function.update_of_ne hne] using hall id' hid'
        · have hlt : ∀ id' ∈ ids, id' < c := fun id' hid' => hI.bits_lt id' (hall id' hid')
          rw [hv, ← linVec_dotProduct_eq_xorBits _ hlt, ← linVec_dotProduct_eq_xorBits _ hlt]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : i.val = id
          · simp [linVec_apply_of_notMem (h ▸ hni), Bool.mul_eq_and]
          · simp [Function.update_of_ne h]
      sentD_imp := fun id' h' => by
        obtain ⟨hlt, hbs⟩ := hI.sentD_imp id' h'
        have hne : id' ≠ id := fun e => by simp [e, hsdNone] at h'
        exact ⟨hlt, by simpa [Function.update_of_ne hne] using hbs⟩
      openEqs_wf := fun j e he => by
        obtain ⟨hs, hv⟩ := hI.openEqs_wf j e he
        refine ⟨hs, ?_⟩
        rw [← hv]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hei : e.vec i
        · simp [Bool.mul_eq_and]
        · have hne : i.val ≠ id := fun h => by
            have := hs i hei
            simp [h, hsdNone] at this
          simp [Function.update_of_ne hne] }

theorem InvHC.of_openLin {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    {ids : List ℕ} (hc : ids.all (fun id => (sF.bits id).isSome) = true) :
    InvHC c κ C sS
      { sF with opened := Function.update sF.opened ids (some (xorBits sF.bits ids)) } :=
  { hI with
    opened_eq := fun ids' v ho => by
      rcases eq_or_ne ids' ids with rfl | h
      · simp only [Function.update_self, Option.some.injEq] at ho
        exact ⟨List.all_eq_true.mp hc, ho.symm⟩
      · exact hI.opened_eq ids' v (by simpa [Function.update_of_ne h] using ho)
    sentOpen_wf := fun ids' y' tag' ho => by
      obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids' y' tag' ho
      have hEq : Function.update sF.opened ids (some (xorBits sF.bits ids)) ids' = some y' := by
        rcases eq_or_ne ids' ids with rfl | h
        · simp [(hI.opened_eq ids' y' h1).2]
        · simpa [Function.update_of_ne h] using h1
      exact ⟨hEq, h2, h3, h4⟩
    honVer_recvOpen := fun h1 ids' => by
      refine ⟨fun y' => ?_, (hI.honVer_recvOpen h1 ids').2⟩
      rw [(hI.honVer_recvOpen h1 ids').1 y']
      rcases eq_or_ne ids' ids with rfl | h
      · constructor
        · rintro ⟨hd, ho⟩
          exact ⟨hd, by simp [(hI.opened_eq ids' y' ho).2]⟩
        · rintro ⟨hd, ho⟩
          cases hro : sS.recvOpen ids' with
          | none => exact absurd hd (by simp [(hI.honVer_recvOpen h1 ids').2 hro])
          | some y'' =>
            obtain ⟨_, ho''⟩ := ((hI.honVer_recvOpen h1 ids').1 y'').mp hro
            simp only [Function.update_self, Option.some.injEq] at ho
            exact ⟨hd, ((hI.opened_eq ids' y'' ho'').2.trans ho) ▸ ho''⟩
      · simp [Function.update_of_ne h] }

theorem InvHC.of_sub_step {c κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (hnot : ¬((1 : Fin 2) ∈ C ∧ rq = .inr .deliver))
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF) :
    let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
    InvHC c κ C { sS with sub := Function.update sS.sub sid p.2 } sF := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  obtain ⟨hmlP, hnbP, hdelP, hsmAll, hrcHonP, _, hfrzP, hndP, _, _⟩ :=
    routedPure_fixedLen_fields rq (sS.sub sid)
  have hsmP := hsmAll h0
  have hrcPres (hrc0 : (sS.sub sid).ot.receiverChoice.isSome = true) :
      p.2.ot.receiverChoice = (sS.sub sid).ot.receiverChoice := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · exact (hndP (fun he => hnot ⟨h1, he⟩)).2 hrc0
    · exact hrcHonP h1
  exact
    { hI with
      msgLen_eq := fun sid' => by
        rcases eq_or_ne sid' sid with rfl | h
        · simpa using hmlP.trans (hI.msgLen_eq sid')
        · simpa [Function.update_of_ne h] using hI.msgLen_eq sid'
      sub_ge_none := fun sid' hge => by
        rcases eq_or_ne sid' sid with rfl | h
        · obtain ⟨hsm, hnd⟩ := hI.sub_ge_none sid' hge
          simp only [Function.update_self]
          refine ⟨hsmP.trans hsm, ?_⟩
          by_contra hd
          rcases hdelP (Bool.eq_true_of_not_eq_false hd) with hd0 | ⟨hsm0, _⟩
          · simp [hnd] at hd0
          · simp [hsm] at hsm0
        · simpa [Function.update_of_ne h] using hI.sub_ge_none sid' hge
      sub_sm := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [h] using (congrArg Option.isSome hsmP).trans (h ▸ hI.sub_sm j)
        · simpa [Function.update_of_ne h] using hI.sub_sm j
      sub_not_both := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [h] using hnbP (h ▸ hI.sub_not_both j)
        · simpa [Function.update_of_ne h] using hI.sub_not_both j
      sub_del_imp := fun j hd => by
        rcases eq_or_ne j.val sid with h | h
        · simp only [h, Function.update_self] at hd ⊢
          rcases hdelP hd with hd0 | ⟨hsm0, hrc0⟩
          · obtain ⟨hcs0, hrc0⟩ := hI.sub_del_imp j (h ▸ hd0)
            exact ⟨hcs0, by rw [hrcPres (h ▸ hrc0)]; exact h ▸ hrc0⟩
          · exact ⟨hI.sub_sm j ▸ (h ▸ hsm0), by rw [hrcPres hrc0]; exact hrc0⟩
        · simpa [Function.update_of_ne h] using
            hI.sub_del_imp j (by simpa [Function.update_of_ne h] using hd)
      delQ_iff := fun j => by
        refine ⟨(hI.delQ_iff j).1, fun h1 => ?_⟩
        rcases eq_or_ne j.val sid with h | h
        · obtain ⟨hiff, hall⟩ := (hI.delQ_iff j).2 h1
          obtain ⟨hnd, hrcD⟩ := hndP (fun he => hnot ⟨h1, he⟩)
          simp only [h, Function.update_self]
          refine ⟨by rw [hnd]; exact h ▸ hiff, fun entry he => ?_⟩
          obtain ⟨hd, hrc, hsm⟩ := hall entry he
          rw [h] at hd hrc hsm
          exact ⟨hnd.trans hd, (hrcD (by simp [hrc])).trans hrc, hsmP.trans hsm⟩
        · simpa [Function.update_of_ne h] using (hI.delQ_iff j).2 h1
      honVer_rc := fun h1 j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [h] using (hrcHonP h1).trans (h ▸ hI.honVer_rc h1 j)
        · simpa [Function.update_of_ne h] using hI.honVer_rc h1 j
      honVer_chal := fun h1 es hch => by
        obtain ⟨hcs', hvs', hlen, hdelAll⟩ := hI.honVer_chal h1 es hch
        refine ⟨hcs', hvs', hlen, fun j => ?_⟩
        rcases eq_or_ne j.val sid with h | h
        · obtain ⟨hd, ha⟩ := hdelAll j
          simpa [h] using hfrzP (h ▸ hd) (h ▸ ha)
        · simpa [Function.update_of_ne h] using hdelAll j }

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
  have hysEq : ys = List.ofFn fun t : Fin κ =>
      checkVal c t.val (es.getD t.val []) (mkWord (rMain, rMask)) := by
    refine List.ext_getElem (by simpa using hysLen) fun i hi _ => ?_
    have hiκ : i < κ := by simpa [hysLen] using hi
    have hofFn : (List.ofFn fun t : Fin κ =>
        checkVal c t.val (es.getD t.val []) (mkWord (rMain, rMask)))[i]'(by simpa using hiκ) =
        checkVal c i (es.getD i []) (mkWord (rMain, rMask)) := by simp
    rw [hofFn, checkVal_mkWord (rMain, rMask) ⟨i, hiκ⟩]
    dsimp only [Prod.fst, Prod.snd]
    rw [hrK]
    dsimp only
    rw [show ys[i] = ys.getD i false by simp [List.getD_eq_getElem?_getD, hi]]
    cases ys.getD i false <;> cases ofList c (es.getD i []) ⬝ᵥ rMain <;> rfl
  have htagsEq : tags = List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) =>
      checkVal c t.val (es.getD t.val [])
        ((List.ofFn fun j' : Fin (4 * κ) => mkWord (m0 j')).getD j.val []) := by
    refine List.ext_getElem (by simpa using htagsLen) fun i hi _ => ?_
    have hiκ : i < κ := by simpa [htagsLen] using hi
    have hlenT : (tags.getD i []).length = 4 * κ := htagRowLen ⟨i, hiκ⟩
    rw [List.getElem_ofFn, show tags[i] = tags.getD i [] by simp [List.getD_eq_getElem?_getD, hi]]
    refine List.ext_getElem (by simpa using hlenT) fun j hj _ => ?_
    have hj4 : j < 4 * κ := hlenT ▸ hj
    have hdelN : sS.delQ ⟨j, hj4⟩ = none := (hI.delQ_iff ⟨j, hj4⟩).1 h1
    have hm0j := hm0S ⟨j, hj4⟩
    supp_cases hm0j [m0SessLaw, m0MaskLaw, hdelN, hsr] with ⟨m0M, _, hpairEq⟩
    have hm0K : (m0 ⟨j, hj4⟩).2 = fun t : Fin κ =>
        (tags.getD t.val []).getD j false ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 ⟨j, hj4⟩).1) := by
      rcases Prod.mk.inj hpairEq with ⟨h1', h2'⟩
      rw [← h1', ← h2']
    have hofFnT : (List.ofFn fun j' : Fin (4 * κ) =>
        checkVal c i (es.getD i [])
          ((List.ofFn fun j'' : Fin (4 * κ) => mkWord (m0 j'')).getD j'.val []))[j]'(by
            simpa using hj4) =
        checkVal c i (es.getD i []) (mkWord (m0 ⟨j, hj4⟩)) := by simp
    rw [hofFnT, checkVal_mkWord (m0 ⟨j, hj4⟩) ⟨i, hiκ⟩, hm0K]
    dsimp only
    rw [show (tags.getD i [])[j] = (tags.getD i []).getD j false by
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]]
    cases (tags.getD i []).getD j false <;> cases ofList c (es.getD i []) ⬝ᵥ (m0 ⟨j, hj4⟩).1 <;> rfl
  simp [mkSetupResp, hysEq, htagsEq]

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
      sF := by
  have hcolMem (j : Fin (4 * κ)) (entry : DelQEntry c κ) (hd : sS.delQ j = some entry) :
      cols j = fun t : Fin κ =>
        entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^ (entry.choice && ys t) := by
    have hj := (Probability.PMF.mem_support_pi_iff _ _).mp hcols j
    simpa only [setupColLaw, hd, PMF.mem_support_pure_iff] using hj
  exact
    { hI with
      not_cs := fun h => by simp [hcsT] at h
      setupResp_wf := fun es' resp' heq => by
        rcases Prod.mk.inj (Option.some.inj heq.symm) with ⟨rfl, rfl⟩
        exact ⟨hlen, List.length_ofFn, List.length_ofFn, fun _ => by simp, hchalEq,
          fun j entry hd t => by simp [hcolMem j entry hd]⟩ }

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
    setupResp_wf := fun es' resp' hsr => by
      obtain ⟨_, _, _, _, hch, _⟩ := hI.setupResp_wf es' resp' hsr
      have := hch h1
      simp [hchal] at this
    honVer_chal := fun _ es' h' => by
      have heq : es' = List.ofFn fun t => List.ofFn (esVec t) := Option.some.inj h'.symm
      subst heq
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
  let setupLaw (s : HComSimState c κ) :=
    if s.committerSetup = true then
      (PMF.uniformOfFinset (affSet (sentDSet c s.sentD) (rMainKnown c s.sentD sF.bits))
        (affSet_nonempty _ _)).bind fun rMain =>
      (rMaskLaw c κ s.setupResp rMain).bind fun rMask =>
      (Probability.PMF.pi (m0SessLaw s rMain rMask)).map fun m0 => some ((rMain, rMask), m0)
    else PMF.pure none
  have hsEq (a : α) (ha : a ∈ p.support) : setupLaw (f a) = setupLaw sS := by
    obtain ⟨_, hcs', hsd', hsr', hdq', hoe'⟩ := hf a ha
    have hm0 (rMain rMask) : m0SessLaw (f a) rMain rMask = m0SessLaw sS rMain rMask :=
      funext fun j => by simp only [m0SessLaw, m0MainLaw, m0MaskLaw, hdq', hoe', hsr']
    simp only [setupLaw, hcs', hsd', hsr', hm0]
  have hkEq (s : HComSimState c κ) (hvs : s.verifierSetup = true) :
      kernelHC C (s, sF) = (PMF.uniformOfFintype (BitString (4 * κ))).bind fun Δ =>
        (setupLaw s).map fun optS => realStateHC C s sF optS (some Δ) := by
    simp [kernelHC, setupLaw, h1, hvs, PMF.bind_map, Function.comp_def]
  rw [hkEq sS hvsT, Probability.PMF.bind_congr_on_support p _ _ fun a ha => by
    rw [hkEq (f a) (hf a ha).1, hsEq a ha]]
  simp only [pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (BitString (4 * κ)))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
  pmf_hoist (setupLaw sS)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun optS hoptS => ?_
  have hcsI : sS.committerSetup = true ↔ optS.isSome = true := by
    by_cases hcsT : sS.committerSetup = true
    · simp only [setupLaw, hcsT, ↓reduceIte] at hoptS
      supp_cases hoptS
      simp [hcsT]
    · simp only [setupLaw, Bool.eq_false_iff.mpr hcsT, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_pure_iff] at hoptS
      simp [hcsT, hoptS]
  exact hstep Δ optS hcsI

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
  have hd := dotProduct_openEq_rMain hr hs hv
  cases δ
  · simp [dotProduct_zero, show (0 : Bool) = false from rfl]
  · simp [hd]

theorem InvHC.linSol_qEqs_nonempty {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvHC c κ C sS sF)
    (j₀ : Fin (4 * κ)) (δ : Bool) :
    (linSol c ((sS.openEqs j₀).map fun e =>
      (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i => (sS.sentD i.val).getD false) ^^
        e.idealVal))))).Nonempty := by
  obtain ⟨r0, hr0⟩ := affSet_nonempty (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits)
  rw [← hI.openEqs_shift j₀ δ hr0]
  exact linSol_shift_nonempty (hI.openEqs_ne j₀) _

end Cslib.Crypto.Protocols.UC.HCom
