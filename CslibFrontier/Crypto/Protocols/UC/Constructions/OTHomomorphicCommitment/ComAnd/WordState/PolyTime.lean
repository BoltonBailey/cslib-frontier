/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `comAndSimWord`

Proves that one activation of the word-state straight-line simulator `comAndSimWord cap`
(`ComAnd.WordState.Core`, #1212), lowered over `comAndIdealNetPort` and decoding its queries and
state through `comAndRealNetPort` and `comAndSimWordStateDecoder`, is uniform strict oracle PPT
(`ComAndWordInternal.isOraclePPTOn_comAndSimWord_wordHandle`). The encoded-state growth bound and
the resulting `comAndSimWord_isPPT` certificate are in `ComAnd.WordState`.

## Main results

* `Cslib.Crypto.Protocols.UC.ComAndWordInternal.isOraclePPTOn_comAndSimWord_wordHandle`: the
  lowered `comAndSimWord cap` handler is uniform strict oracle PPT for every `cap` computable in
  polynomial time from unary `κ` to binary `encNat`.

## Scope and guarantees

All definitions operate inside the two-party static-corruption pull-based word-port UC model
(`WordInterface.lean` and `PPT.lean`); no equivalence with [Canetti2020] interactive Turing
machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability ComAndWordInternal

private abbrev idealIf := WordInterface.net comAndIdealNetPort
private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → FunctionOracleComp Unit β) := IsOraclePPTOn ea eb f
private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp FComAndRoutedSpecW α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith idealIf b p

private structure SimCtx where
  param : PPTParam 2
  state : ComAndSimWordState

noncomputable section

private abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private enc_structure encSimCtx : SimCtx where
  param : encP,
  state : encComAndSimWordState

end

attribute [local fun_prop] encSimCtx_param_polyTime encSimCtx_state_polyTime encSimCtx_mk_polyTime
attribute [local fun_prop] WordPort.lowerWith_pure

/-! ### Phase-codec eliminators and in-place association-list updates -/

private abbrev SimProverRep := Unit ⊕ ((ℕ × ℕ) × (Unit ⊕ (List Bool × List Bool)))
private abbrev encSimProverRep : SimProverRep ↪ List Bool :=
  encSum encUnit (encProd (encProd encNat encNat) (encSum encUnit (encProd encBits encBits)))

private abbrev VerifierProofRep := Unit ⊕ (Unit ⊕ ((ℕ × ℕ) × Option (List Bool)))
private abbrev encVerifierProofRep : VerifierProofRep ↪ List Bool :=
  encSum encUnit (encSum encUnit (encProd (encProd encNat encNat) (encSilentOption encBits)))

private port_equiv verifyStatusEquiv : VerifyStatus ≃ Unit ⊕ (Unit ⊕ Unit) where
  | .waiting <=> .inl ()
  | .accepted <=> .inr (.inl ())
  | .rejected <=> .inr (.inr ())

private abbrev encVerifyStatus : VerifyStatus ↪ List Bool :=
  verifyStatusEquiv.toEmbedding.trans (encSum encUnit (encSum encUnit encUnit))

private instance : Finite VerifyStatus := Finite.of_equiv _ verifyStatusEquiv.symm

@[local fun_prop] private theorem computable_simProverEquiv :
    ComputableInPolyTime simProverEquiv encSimProverState encSimProverRep :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem computable_simProverEquiv_symm :
    ComputableInPolyTime simProverEquiv.symm encSimProverRep encSimProverState :=
  ComputableInPolyTime.of_eq fun _ => by simp [encSimProverState]

@[local fun_prop] private theorem computable_verifierProofEquiv :
    ComputableInPolyTime verifierProofEquiv encVerifierProofState encVerifierProofRep :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem computable_verifierProofEquiv_symm :
    ComputableInPolyTime verifierProofEquiv.symm encVerifierProofRep encVerifierProofState :=
  ComputableInPolyTime.of_eq fun _ => by simp [encVerifierProofState]

@[local fun_prop] private theorem computable_fin2_eq0 :
    ComputableInPolyTime (fun i : Fin 2 => decide (i = 0)) (encFinEnum (Fin 2)) encBool :=
  .of_finite _

@[local fun_prop] private theorem computable_simProver_committed {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a eg encNat) (hb : ComputableInPolyTime b eg encNat) :
    ComputableInPolyTime (fun x => SimProverState.committed (a x) (b x)) eg encSimProverState :=
  (computable_simProverEquiv_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun x => ((.inr ((a x, b x), .inl ()) : SimProverRep))) eg encSimProverRep)).of_enc_eq
    fun x => by simp [simProverEquiv]

@[local fun_prop] private theorem computable_simProver_responded {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} {es tb : γ → List Bool} (ha : ComputableInPolyTime a eg encNat)
    (hb : ComputableInPolyTime b eg encNat)
    (hes : ComputableInPolyTime es eg encBits) (htb : ComputableInPolyTime tb eg encBits) :
    ComputableInPolyTime (fun x => SimProverState.responded (a x) (b x) (es x) (tb x))
      eg encSimProverState :=
  (computable_simProverEquiv_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun x => ((.inr ((a x, b x), .inr (es x, tb x)) : SimProverRep))) eg
    encSimProverRep)).of_enc_eq fun x => by simp [simProverEquiv]

@[local fun_prop] private theorem computable_verifier_challenged {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} {es : γ → List Bool} (ha : ComputableInPolyTime a eg encNat)
    (hb : ComputableInPolyTime b eg encNat) (hes : ComputableInPolyTime es eg encBits) :
    ComputableInPolyTime (fun x => VerifierProofState.challenged (a x) (b x) (es x))
      eg encVerifierProofState :=
  (computable_verifierProofEquiv_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun x => ((.inr (.inr ((a x, b x), some (es x))) : VerifierProofRep))) eg
    encVerifierProofRep)).of_enc_eq fun x => by simp [verifierProofEquiv]

@[local fun_prop] private theorem computable_verifier_verified {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a eg encNat) (hb : ComputableInPolyTime b eg encNat) :
    ComputableInPolyTime (fun x => VerifierProofState.verified (a x) (b x))
      eg encVerifierProofState :=
  (computable_verifierProofEquiv_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun x => ((.inr (.inr ((a x, b x), none)) : VerifierProofRep))) eg
    encVerifierProofRep)).of_enc_eq fun x => by simp [verifierProofEquiv]

private theorem simProver_elim_polyTime {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f0 : γ → δ} {f1 : γ → ℕ × ℕ → δ} {f2 : γ → (ℕ × ℕ) × (List Bool × List Bool) → δ}
    (h0 : ComputableInPolyTime f0 eg ed)
    (h1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => f1 p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed)
    (h2 : ComputableInPolyTime (fun p : γ × ((ℕ × ℕ) × (List Bool × List Bool)) => f2 p.1 p.2)
      (encProd eg (encProd (encProd encNat encNat) (encProd encBits encBits))) ed) :
    ComputableInPolyTime (fun p : γ × SimProverState => match p.2 with
      | .idle => f0 p.1
      | .committed a b => f1 p.1 (a, b)
      | .responded a b es tb => f2 p.1 ((a, b), (es, tb)))
      (encProd eg encSimProverState) ed := by
  have hperm2 : ComputableInPolyTime
      (fun p : (γ × (ℕ × ℕ)) × (List Bool × List Bool) => (p.1.1, (p.1.2, p.2)))
      (encProd (encProd eg (encProd encNat encNat)) (encProd encBits encBits))
      (encProd eg (encProd (encProd encNat encNat) (encProd encBits encBits))) := by realize_ppt
  have hIn : ComputableInPolyTime (fun p : (γ × (ℕ × ℕ)) × (Unit ⊕ (List Bool × List Bool)) =>
      Sum.elim (fun _ => f1 p.1.1 p.1.2) (fun et => f2 p.1.1 (p.1.2, et)) p.2)
      (encProd (encProd eg (encProd encNat encNat)) (encSum encUnit (encProd encBits encBits)))
      ed :=
    ComputableInPolyTime.sumElimSnd (left := fun (g : γ × (ℕ × ℕ)) _ => f1 g.1 g.2)
      (right := fun (g : γ × (ℕ × ℕ)) et => f2 g.1 (g.2, et))
      (h1.comp (ComputableInPolyTime.fst _ _)) (h2.comp hperm2)
  have hpermR : ComputableInPolyTime
      (fun p : γ × ((ℕ × ℕ) × (Unit ⊕ (List Bool × List Bool))) => ((p.1, p.2.1), p.2.2))
      (encProd eg (encProd (encProd encNat encNat) (encSum encUnit (encProd encBits encBits))))
      (encProd (encProd eg (encProd encNat encNat))
        (encSum encUnit (encProd encBits encBits))) := by
    realize_ppt
  have hR := hIn.comp hpermR
  have hAll := ComputableInPolyTime.sumElimSnd (ea := encUnit)
    (left := fun (g : γ) (_ : Unit) => f0 g)
    (right := fun (g : γ) (r : (ℕ × ℕ) × (Unit ⊕ (List Bool × List Bool))) =>
      Sum.elim (fun _ => f1 g r.1) (fun et => f2 g (r.1, et)) r.2)
    (h0.comp (ComputableInPolyTime.fst eg encUnit)) hR
  exact (hAll.comp (by realize_ppt : ComputableInPolyTime
    (fun p : γ × SimProverState => (p.1, simProverEquiv p.2))
    (encProd eg encSimProverState) (encProd eg encSimProverRep))).of_enc_eq fun ⟨_, st⟩ => by
      cases st <;> rfl

private theorem verifierProof_elim_polyTime {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f0 : γ → δ} {fA : γ → δ} {fV : γ → ℕ × ℕ → δ} {fC : γ → (ℕ × ℕ) × List Bool → δ}
    (h0 : ComputableInPolyTime f0 eg ed) (hA : ComputableInPolyTime fA eg ed)
    (hV : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => fV p.1 p.2)
      (encProd eg (encProd encNat encNat)) ed)
    (hC : ComputableInPolyTime (fun p : γ × ((ℕ × ℕ) × List Bool) => fC p.1 p.2)
      (encProd eg (encProd (encProd encNat encNat) encBits)) ed) :
    ComputableInPolyTime (fun p : γ × VerifierProofState => match p.2 with
      | .idle => f0 p.1
      | .aborted => fA p.1
      | .verified a b => fV p.1 (a, b)
      | .challenged a b es => fC p.1 ((a, b), es))
      (encProd eg encVerifierProofState) ed := by
  have hpermC : ComputableInPolyTime
      (fun p : ((γ × (ℕ × ℕ)) × Option (List Bool)) × List Bool => (p.1.1.1, (p.1.1.2, p.2)))
      (encProd (encProd (encProd eg (encProd encNat encNat)) (encSilentOption encBits)) encBits)
      (encProd eg (encProd (encProd encNat encNat) encBits)) := by realize_ppt
  have hOpt : ComputableInPolyTime (fun p : (γ × (ℕ × ℕ)) × Option (List Bool) =>
      Option.elim p.2 (fV p.1.1 p.1.2) (fun es => fC p.1.1 (p.1.2, es)))
      (encProd (encProd eg (encProd encNat encNat)) (encSilentOption encBits)) ed :=
    ComputableInPolyTime.optionElimWithInput (ComputableInPolyTime.snd _ _)
      (hV.comp (ComputableInPolyTime.fst _ _)) (hC.comp hpermC)
  have hpermVC : ComputableInPolyTime
      (fun p : γ × ((ℕ × ℕ) × Option (List Bool)) => ((p.1, p.2.1), p.2.2))
      (encProd eg (encProd (encProd encNat encNat) (encSilentOption encBits)))
      (encProd (encProd eg (encProd encNat encNat)) (encSilentOption encBits)) := by realize_ppt
  have hVC := hOpt.comp hpermVC
  have hR := ComputableInPolyTime.sumElimSnd (ea := encUnit)
    (left := fun (g : γ) (_ : Unit) => fA g)
    (right := fun (g : γ) (r : (ℕ × ℕ) × Option (List Bool)) =>
      Option.elim r.2 (fV g r.1) (fun es => fC g (r.1, es)))
    (hA.comp (ComputableInPolyTime.fst eg encUnit)) hVC
  have hAll := ComputableInPolyTime.sumElimSnd (ea := encUnit)
    (left := fun (g : γ) (_ : Unit) => f0 g)
    (right := fun (g : γ) (r : Unit ⊕ ((ℕ × ℕ) × Option (List Bool))) =>
      Sum.elim (fun _ => fA g)
        (fun r' => Option.elim r'.2 (fV g r'.1) (fun es => fC g (r'.1, es))) r)
    (h0.comp (ComputableInPolyTime.fst eg encUnit)) hR
  exact (hAll.comp (by realize_ppt : ComputableInPolyTime
    (fun p : γ × VerifierProofState => (p.1, verifierProofEquiv p.2))
    (encProd eg encVerifierProofState) (encProd eg encVerifierProofRep))).of_enc_eq
      fun ⟨_, st⟩ => by cases st <;> rfl

@[local fun_prop] private theorem computable_simProver_ann? :
    ComputableInPolyTime SimProverState.ann? encSimProverState
      (encSilentOption (encProd encNat encNat)) :=
  ((simProver_elim_polyTime (γ := Unit) (eg := encUnit)
    (ed := encSilentOption (encProd encNat encNat))
    (f0 := fun _ => none) (f1 := fun _ ab => some ab) (f2 := fun _ p => some p.1)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_simProver_isIdle :
    ComputableInPolyTime (fun st : SimProverState => decide (st = .idle))
      encSimProverState encBool :=
  ((simProver_elim_polyTime (γ := Unit) (eg := encUnit) (ed := encBool)
    (f0 := fun _ => true) (f1 := fun _ _ => false) (f2 := fun _ _ => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by cases st <;> simp

@[local fun_prop] private theorem computable_simProver_isCommitted :
    ComputableInPolyTime (fun st : SimProverState =>
        match st with | .committed _ _ => true | _ => false)
      encSimProverState encBool :=
  ((simProver_elim_polyTime (γ := Unit) (eg := encUnit) (ed := encBool)
    (f0 := fun _ => false) (f1 := fun _ _ => true) (f2 := fun _ _ => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_respondEntry :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × SimProverState =>
        respondEntry p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encSimProverState) encSimProverState :=
  (simProver_elim_polyTime (γ := List Bool × List Bool) (eg := encProd encBits encBits)
    (ed := encSimProverState)
    (f0 := fun _ => SimProverState.idle) (f1 := fun g ab => .responded ab.1 ab.2 g.1 g.2)
    (f2 := fun _ p => .responded p.1.1 p.1.2 p.2.1 p.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨_, st⟩ => by
      cases st <;> rfl

@[local fun_prop] private theorem computable_verifyEntry :
    ComputableInPolyTime verifyEntry encVerifierProofState encVerifierProofState :=
  ((verifierProof_elim_polyTime (γ := Unit) (eg := encUnit) (ed := encVerifierProofState)
    (f0 := fun _ => VerifierProofState.idle) (fA := fun _ => .aborted)
    (fV := fun _ ab => .verified ab.1 ab.2) (fC := fun _ p => .verified p.1.1 p.1.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_abortEntry :
    ComputableInPolyTime abortEntry encVerifierProofState encVerifierProofState :=
  ((verifierProof_elim_polyTime (γ := Unit) (eg := encUnit) (ed := encVerifierProofState)
    (f0 := fun _ => VerifierProofState.idle) (fA := fun _ => .aborted)
    (fV := fun _ ab => .verified ab.1 ab.2) (fC := fun _ _ => .aborted)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by cases st <;> rfl

private theorem updateFirst_eq_set {α : Type} (k : ℕ) (f : α → α) (l : List (ℕ × α)) :
    updateFirst k f l =
      match (l.zipIdx.find? fun p => p.1.1 == k).map Prod.snd with
      | none => l
      | some j => match l[j]? with
        | none => l
        | some e => l.set j (e.1, f e.2) := by
  have hgen : ∀ (n : ℕ) (xs : List (ℕ × α)),
      updateFirst k f xs =
        match ((xs.zipIdx n).find? fun p => p.1.1 == k).map Prod.snd with
        | none => xs
        | some j => match xs[j - n]? with
          | none => xs
          | some e => xs.set (j - n) (e.1, f e.2) := by
    intro n xs
    induction xs generalizing n with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [updateFirst, List.zipIdx_cons, List.find?_cons]
      by_cases hk : k' = k
      · subst hk
        simp
      · have hne : (k' == k) = false := beq_false_of_ne hk
        simp only [hk, ↓reduceIte, hne, ih (n + 1)]
        cases hfind : (tl.zipIdx (n + 1)).find? fun p => p.1.1 == k with
        | none => rfl
        | some entry =>
          have hge : n + 1 ≤ entry.2 :=
            List.le_snd_of_mem_zipIdx (List.mem_of_find?_eq_some hfind)
          have hsub : entry.2 - n = (entry.2 - (n + 1)) + 1 := by omega
          simp only [Option.map_some, hsub, List.getElem?_cons_succ]
          cases tl[entry.2 - (n + 1)]? <;> rfl
  simpa only [Nat.sub_zero] using hgen 0 l

private theorem computable_updateFirst {γ α : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {f : γ → α → α} (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encProd eg ea) ea) :
    ComputableInPolyTime (fun p : γ × ℕ × List (ℕ × α) => updateFirst p.2.1 (f p.1) p.2.2)
      (encProd eg (encProd encNat (encList (encProd encNat ea))))
      (encList (encProd encNat ea)) := by
  let encIn := encProd eg (encProd encNat (encList (encProd encNat ea)))
  have hfind : ComputableInPolyTime (fun p : γ × ℕ × List (ℕ × α) =>
      (p.2.2.zipIdx.find? fun q => q.1.1 == p.2.1).map Prod.snd)
      encIn (encSilentOption encUnary) := by
    have hzip : ComputableInPolyTime (fun p : γ × ℕ × List (ℕ × α) => p.2.2.zipIdx)
        encIn (encList (encProd (encProd encNat ea) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encProd encNat ea)).comp (by realize_ppt)
    have hraw := ComputableInPolyTime.findWithInput (test := fun p (q : (ℕ × α) × ℕ) =>
      q.1.1 == p.2.1) hzip (by realize_ppt)
    exact ComputableInPolyTime.optionMapWithInput hraw (by realize_ppt)
  have hsome : ComputableInPolyTime (fun z : (γ × ℕ × List (ℕ × α)) × ℕ =>
      Option.elim z.1.2.2[z.2]? z.1.2.2 (fun e => z.1.2.2.set z.2 (e.1, f z.1.1 e.2)))
      (encProd encIn encUnary) (encList (encProd encNat ea)) := by
    have hget : ComputableInPolyTime (fun z : (γ × ℕ × List (ℕ × α)) × ℕ => z.1.2.2[z.2]?)
        (encProd encIn encUnary) (encSilentOption (encProd encNat ea)) :=
      ComputableInPolyTime.getElem? (by realize_ppt) (ComputableInPolyTime.snd _ _)
    have hpermF : ComputableInPolyTime
        (fun w : ((γ × ℕ × List (ℕ × α)) × ℕ) × (ℕ × α) => (w.1.1.1, w.2.2))
        (encProd (encProd encIn encUnary) (encProd encNat ea)) (encProd eg ea) := by realize_ppt
    have hval : ComputableInPolyTime (fun w : ((γ × ℕ × List (ℕ × α)) × ℕ) × (ℕ × α) =>
        (w.2.1, f w.1.1.1 w.2.2))
        (encProd (encProd encIn encUnary) (encProd encNat ea)) (encProd encNat ea) :=
      ((ComputableInPolyTime.fst encNat ea).comp (ComputableInPolyTime.snd _ _)).prod
        (hf.comp hpermF)
    exact ComputableInPolyTime.optionElimWithInput hget
      (by realize_ppt : ComputableInPolyTime (fun z : (γ × ℕ × List (ℕ × α)) × ℕ => z.1.2.2)
        (encProd encIn encUnary) (encList (encProd encNat ea)))
      (ComputableInPolyTime.listSetWithInput (encProd encNat ea) (by realize_ppt) (by realize_ppt)
        hval)
  exact (ComputableInPolyTime.optionElimWithInput hfind
    (by realize_ppt : ComputableInPolyTime (fun p : γ × ℕ × List (ℕ × α) => p.2.2)
      encIn (encList (encProd encNat ea)))
    (body := fun p j =>
      Option.elim p.2.2[j]? p.2.2 (fun e => p.2.2.set j (e.1, f p.1 e.2))) hsome).of_enc_eq
    fun ⟨g, k, l⟩ =>
      congrArg (encList (encProd encNat ea)) (by
        rw [updateFirst_eq_set]
        cases (l.zipIdx.find? fun p => p.1.1 == k).map Prod.snd with
        | none => rfl
        | some j => cases hlj : l[j]? <;> simp [hlj])

/-! ### State accessors, virtual bank overlay, and pure step computability -/

@[local fun_prop] private theorem computable_proverList :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 => p.1.proverList p.2)
      (encProd encComAndSimWordState (encFinEnum (Fin 2)))
      (encList (encProd encNat encSimProverState)) := by
  realize_ppt [ComAndSimWordState.proverList]

@[local fun_prop] private theorem computable_setProverList :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × List (ℕ × SimProverState) =>
        p.1.setProverList p.2.1 p.2.2)
      (encProd encComAndSimWordState
        (encProd (encFinEnum (Fin 2)) (encList (encProd encNat encSimProverState))))
      encComAndSimWordState := by realize_ppt [ComAndSimWordState.setProverList]

@[local fun_prop] private theorem computable_prover :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × ℕ => p.1.prover p.2.1 p.2.2)
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat)) encSimProverState := by
  realize_ppt [ComAndSimWordState.prover]

@[local fun_prop] private theorem computable_setProver :
    ComputableInPolyTime (fun p : (ComAndSimWordState × Fin 2 × ℕ) × SimProverState =>
        p.1.1.setProver p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
        encSimProverState) encComAndSimWordState := by realize_ppt [ComAndSimWordState.setProver]

@[local fun_prop] private theorem computable_respondProver :
    ComputableInPolyTime (fun p : (ComAndSimWordState × Fin 2 × ℕ) × (List Bool × List Bool) =>
        p.1.1.respondProver p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd encBits encBits)) encComAndSimWordState := by
  have hup := computable_updateFirst (γ := List Bool × List Bool) (eg := encProd encBits encBits)
    (ea := encSimProverState) (f := fun et st => respondEntry et.1 et.2 st) computable_respondEntry
  have harg : ComputableInPolyTime
      (fun p : (ComAndSimWordState × Fin 2 × ℕ) × (List Bool × List Bool) =>
        (p.2, (p.1.2.2, p.1.1.proverList p.1.2.1)))
      (encProd (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encProd encBits encBits))
      (encProd (encProd encBits encBits)
        (encProd encNat (encList (encProd encNat encSimProverState)))) := by realize_ppt
  have hlist := hup.comp harg
  realize_ppt [ComAndSimWordState.respondProver]

@[local fun_prop] private theorem computable_verifierList :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 => p.1.verifierList p.2)
      (encProd encComAndSimWordState (encFinEnum (Fin 2)))
      (encList (encProd encNat encVerifierProofState)) := by
  realize_ppt [ComAndSimWordState.verifierList]

@[local fun_prop] private theorem computable_setVerifierList :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × List (ℕ × VerifierProofState) =>
        p.1.setVerifierList p.2.1 p.2.2)
      (encProd encComAndSimWordState
        (encProd (encFinEnum (Fin 2)) (encList (encProd encNat encVerifierProofState))))
      encComAndSimWordState := by realize_ppt [ComAndSimWordState.setVerifierList]

@[local fun_prop] private theorem computable_verifier :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × ℕ => p.1.verifier p.2.1 p.2.2)
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
      encVerifierProofState := by realize_ppt [ComAndSimWordState.verifier]

@[local fun_prop] private theorem computable_setVerifier :
    ComputableInPolyTime (fun p : (ComAndSimWordState × Fin 2 × ℕ) × VerifierProofState =>
        p.1.1.setVerifier p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
        encVerifierProofState) encComAndSimWordState := by
  realize_ppt [ComAndSimWordState.setVerifier]

private theorem computable_updateVerifierList {f : VerifierProofState → VerifierProofState}
    (hf : ComputableInPolyTime f encVerifierProofState encVerifierProofState) :
    ComputableInPolyTime
      (fun p : ComAndSimWordState × Fin 2 × ℕ => updateFirst p.2.2 f (p.1.verifierList p.2.1))
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
      (encList (encProd encNat encVerifierProofState)) := by
  have harg : ComputableInPolyTime
      (fun p : ComAndSimWordState × Fin 2 × ℕ => ((), (p.2.2, p.1.verifierList p.2.1)))
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
      (encProd encUnit (encProd encNat (encList (encProd encNat encVerifierProofState)))) := by
    realize_ppt
  exact (computable_updateFirst (γ := Unit) (eg := encUnit) (ea := encVerifierProofState)
    (f := fun _ st => f st)
    (hf.comp (ComputableInPolyTime.snd encUnit encVerifierProofState))).comp harg

@[local fun_prop] private theorem computable_verifyVerifier :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × ℕ => p.1.verifyVerifier p.2.1 p.2.2)
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
      encComAndSimWordState := by
  have hlist := computable_updateVerifierList computable_verifyEntry
  realize_ppt [ComAndSimWordState.verifyVerifier]

@[local fun_prop] private theorem computable_abortVerifier :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × ℕ => p.1.abortVerifier p.2.1 p.2.2)
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat))
      encComAndSimWordState := by
  have hlist := computable_updateVerifierList computable_abortEntry
  realize_ppt [ComAndSimWordState.abortVerifier]

@[local fun_prop] private theorem computable_bank :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 => p.1.simHCom.bank p.2)
      (encProd encComAndSimWordState (encFinEnum (Fin 2))) encHComWordState := by
  realize_ppt [HCom2WordState.bank]

@[local fun_prop] private theorem computable_setBank :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × HComWordState =>
        p.1.setBank p.2.1 p.2.2)
      (encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encHComWordState))
      encComAndSimWordState := by
  realize_ppt [ComAndSimWordState.setBank, HCom2WordState.setBank]

@[local fun_prop] private theorem computable_andRSlot :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => andRSlot p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  realize_ppt [andRSlot]

@[local fun_prop] private theorem computable_andUSlot :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => andUSlot p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  realize_ppt [andUSlot]

@[local fun_prop] private theorem computable_andLin1 :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) × Bool =>
        andLin1 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)) encBool)
      (encList encNat) := by
  realize_ppt [andLin1]

@[local fun_prop] private theorem computable_andLin2 :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) × (Bool × Bool) =>
        andLin2 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat))
        (encProd encBool encBool)) (encList encNat) := by
  realize_ppt [andLin2]

@[local fun_prop] private theorem computable_auxBit? :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × SimProverState)) × ℕ =>
        auxBit? p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat
        encNat) (encList (encProd encNat encSimProverState))) encNat)
      (encSilentOption encBool) := by
  let encIn := encProd (encProd (encProd encNat encNat)
    (encList (encProd encNat encSimProverState))) encNat
  have hst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × SimProverState)) × ℕ =>
      (p.1.2.lookup (((p.2 - p.1.1.1) / 2) / p.1.1.2)).getD .idle) encIn encSimProverState := by
    realize_ppt
  have hval : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × SimProverState)) × ℕ =>
      if ((p.1.2.lookup (((p.2 - p.1.1.1) / 2) / p.1.1.2)).getD .idle) = .idle then none
      else some false) encIn (encSilentOption encBool) := by realize_ppt
  have hcond : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × SimProverState)) × ℕ =>
      decide (0 < p.1.1.2) && decide (p.1.1.1 ≤ p.2) &&
        decide (p.2 < p.1.1.1 + 2 * p.1.1.2 * p.1.1.1)) encIn encBool := by realize_ppt
  exact (hcond.ite hval (ComputableInPolyTime.const none)).of_enc_eq fun ⟨⟨⟨c, κ⟩, p⟩, id⟩ =>
    congrArg (encSilentOption encBool) (by
      dsimp only [auxBit?]
      by_cases hr : (0 < κ && c ≤ id && id < c + 2 * κ * c) = true
      · simp only [hr, ↓reduceIte]
        cases (p.lookup (((id - c) / 2) / κ)).getD .idle <;> simp
      · simp [hr])

/-- Input `((c, κ), prover list), ids` of `auxOpened?`. -/
private abbrev AOIn := ((ℕ × ℕ) × List (ℕ × SimProverState)) × List ℕ

/-- Encoding of `(AOIn, head id)` reading `κ` in unary. -/
private abbrev encAOHd : (AOIn × ℕ) ↪ List Bool :=
  encProd (encProd (encProd (encProd encNat encUnary)
    (encList (encProd encNat encSimProverState))) (encList encNat)) encNat

private theorem computable_auxOpened_responded :
    ComputableInPolyTime
      (fun w : (AOIn × ℕ) × SimProverState =>
      match w.2 with
      | .idle | .committed _ _ => (none : Option Bool)
      | .responded idA idB es tBits =>
        let c := w.1.1.1.1.1
        let κ := w.1.1.1.1.2
        let hd := w.1.2
        let ids := w.1.1.2
        let idD := ((hd - c) / 2) / κ
        let r := ((hd - c) / 2) % κ
        let rU := min κ r
        let e := es.getD rU false
        let t := tBits.getD rU false
        if (hd - c) % 2 = 0 then if ids == andLin1 c κ idD idA r e then some t else none
        else if ids == andLin2 c κ idD idB r e t then some false else none)
      (encProd encAOHd encSimProverState) (encSilentOption encBool) := by
  have hκb : ComputableInPolyTime
      (fun p : (AOIn × ℕ) × ((ℕ × ℕ) × (List Bool × List Bool)) => p.1.1.1.1.2)
      (encProd encAOHd (encProd (encProd encNat encNat) (encProd encBits encBits))) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  exact simProver_elim_polyTime (γ := AOIn × ℕ) (eg := encAOHd) (ed := encSilentOption encBool)
    (f0 := fun _ => none) (f1 := fun _ _ => none)
    (f2 := fun z abet =>
      let c := z.1.1.1.1
      let κ := z.1.1.1.2
      let hd := z.2
      let ids := z.1.2
      let idD := ((hd - c) / 2) / κ
      let r := ((hd - c) / 2) % κ
      let rU := min κ r
      let e := abet.2.1.getD rU false
      let t := abet.2.2.getD rU false
      if (hd - c) % 2 = 0 then if ids == andLin1 c κ idD abet.1.1 r e then some t else none
      else if ids == andLin2 c κ idD abet.1.2 r e t then some false else none)
    (ComputableInPolyTime.const none) (ComputableInPolyTime.const none) (by realize_ppt)

@[local fun_prop] private theorem computable_auxOpened? :
    ComputableInPolyTime (fun p : AOIn => auxOpened? p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encUnary) (encList (encProd encNat encSimProverState)))
        (encList encNat)) (encSilentOption encBool) := by
  have hst : ComputableInPolyTime (fun z : AOIn × ℕ =>
      (z.1.1.2.lookup (((z.2 - z.1.1.1.1) / 2) / z.1.1.1.2)).getD .idle)
      encAOHd encSimProverState := by realize_ppt
  have hcond : ComputableInPolyTime (fun z : AOIn × ℕ =>
      decide (0 < z.1.1.1.2) && decide (z.1.1.1.1 ≤ z.2) &&
        decide (z.2 < z.1.1.1.1 + 2 * z.1.1.1.2 * z.1.1.1.1)) encAOHd encBool := by realize_ppt
  let bodyFn : AOIn → ℕ → Option Bool := fun p hd =>
    if decide (0 < p.1.1.2) && decide (p.1.1.1 ≤ hd) &&
        decide (hd < p.1.1.1 + 2 * p.1.1.2 * p.1.1.1) then
      match (p.1.2.lookup (((hd - p.1.1.1) / 2) / p.1.1.2)).getD .idle with
      | .idle | .committed _ _ => none
      | .responded idA idB es tBits =>
        let idD := ((hd - p.1.1.1) / 2) / p.1.1.2
        let r := ((hd - p.1.1.1) / 2) % p.1.1.2
        let rU := min p.1.1.2 r
        let e := es.getD rU false
        let t := tBits.getD rU false
        if (hd - p.1.1.1) % 2 = 0 then
          if p.2 == andLin1 p.1.1.1 p.1.1.2 idD idA r e then some t else none
        else if p.2 == andLin2 p.1.1.1 p.1.1.2 idD idB r e t then some false else none
    else none
  have hbranch : ComputableInPolyTime (fun z : AOIn × ℕ => bodyFn z.1 z.2) encAOHd
      (encSilentOption encBool) :=
    (hcond.ite (computable_auxOpened_responded.comp (ComputableInPolyTime.id'.prod hst))
      (ComputableInPolyTime.const none)).of_enc_eq fun _ => rfl
  have hopt := ComputableInPolyTime.optionElimWithInput
    ((ComputableInPolyTime.head? encNat).comp (by realize_ppt : ComputableInPolyTime
      (fun p : AOIn => p.2) (encProd (encProd (encProd encNat encUnary)
        (encList (encProd encNat encSimProverState))) (encList encNat)) (encList encNat)))
    (ComputableInPolyTime.const none) hbranch
  refine hopt.of_enc_eq fun ⟨⟨⟨c, κ⟩, p⟩, ids⟩ => congrArg (encSilentOption encBool) ?_
  cases ids with
  | nil => rfl
  | cons hd tl =>
    dsimp only [auxOpened?, bodyFn, Function.comp_apply, List.head?_cons, Option.elim_some]
    by_cases hr : (0 < κ && c ≤ hd && hd < c + 2 * κ * c) = true
    · simp only [hr, ↓reduceIte]
      cases (p.lookup (((hd - c) / 2) / κ)).getD .idle with
      | idle | committed _ _ => rfl
      | responded _ _ _ _ => simp only [Nat.min_comm]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]

@[local fun_prop] private theorem computable_virtualBit (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) × Fin 2 × ℕ =>
        p.1.2.virtualBit C p.1.1.1 p.1.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encNat encNat) encComAndSimWordState)
        (encProd (encFinEnum (Fin 2)) encNat)) (encSilentOption encBool) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hOr : ComputableInPolyTime (fun p : Option Bool × Option Bool => p.1.or p.2)
      (encProd (encSilentOption encBool) (encSilentOption encBool)) (encSilentOption encBool) :=
    .of_finite _
  realize_ppt [ComAndSimWordState.virtualBit]

@[local fun_prop] private theorem computable_virtualOpened (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) × Fin 2 × List ℕ =>
        p.1.2.virtualOpened C p.1.1.1 p.1.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encNat encUnary) encComAndSimWordState)
        (encProd (encFinEnum (Fin 2)) (encList encNat))) (encSilentOption encBool) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hOr : ComputableInPolyTime (fun p : Option Bool × Option Bool => p.1.or p.2)
      (encProd (encSilentOption encBool) (encSilentOption encBool)) (encSilentOption encBool) :=
    .of_finite _
  realize_ppt [ComAndSimWordState.virtualOpened]

@[local fun_prop] private theorem computable_evalCheckAuxComWord :
    ComputableInPolyTime (fun p : (HComWordState × ℕ × ℕ) × ℕ =>
        evalCheckAuxComWord p.1.1 p.1.2.1 p.1.2.2 p.2 p.1.2.2)
      (encProd (encProd encHComWordState (encProd encNat encUnary)) encNat) encBool := by
  let encP := encProd (encProd encHComWordState (encProd encNat encUnary)) encNat
  have hstep : ComputableInPolyTime (fun q : (((HComWordState × ℕ × ℕ) × ℕ) × Bool) × ℕ =>
      q.1.2 && q.1.1.1.1.comDelivered.contains (andRSlot q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.2) &&
        q.1.1.1.1.comDelivered.contains (andUSlot q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.2))
      (encProd (encProd encP encBool) encUnary) encBool := by
    have hκb : ComputableInPolyTime
        (fun q : (((HComWordState × ℕ × ℕ) × ℕ) × Bool) × ℕ => q.1.1.1.2.2)
        (encProd (encProd encP encBool) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
    have hrb : ComputableInPolyTime (fun q : (((HComWordState × ℕ × ℕ) × ℕ) × Bool) × ℕ => q.2)
        (encProd (encProd encP encBool) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    realize_ppt
  exact ComputableInPolyTime.foldlWith_inv (encA := encUnary) (encB := encBool) (par := id)
    (list := fun p : (HComWordState × ℕ × ℕ) × ℕ => List.range p.1.2.2) (init := fun _ => true)
    (step := fun (p : (HComWordState × ℕ × ℕ) × ℕ) acc r =>
      acc && p.1.1.comDelivered.contains (andRSlot p.1.2.1 p.1.2.2 p.2 r) &&
        p.1.1.comDelivered.contains (andUSlot p.1.2.1 p.1.2.2 p.2 r))
    .id' (ComputableInPolyTime.range.comp (by realize_ppt)) (ComputableInPolyTime.const true) hstep
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => 1) (.const 1) fun _ b _ => by cases b <;> rfl

/-- Parameter tuple `((s, c, κ), (sender, idD, idA, idB)), es` of `evalVerifyAuxWord`. -/
private abbrev VArgs :=
  ((ComAndSimWordState × ℕ × ℕ) × (Fin 2 × ℕ × ℕ × ℕ)) × List Bool

/-- Encoding of `VArgs` reading `κ` in unary. -/
private abbrev encVArgs : VArgs ↪ List Bool :=
  encProd (encProd (encProd encComAndSimWordState (encProd encNat encUnary))
    (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))) encBits

/-- Encoding of a `verifyAuxStepWord` fold step `((args, status), r)`. -/
private abbrev encVStep : (VArgs × VerifyStatus) × ℕ ↪ List Bool :=
  encProd (encProd encVArgs encVerifyStatus) encUnary

private theorem computable_verifyAuxStep_second (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun z : ((VArgs × VerifyStatus) × ℕ) × Bool =>
        let l2 := andLin2 z.1.1.1.1.1.2.1 z.1.1.1.1.1.2.2 z.1.1.1.1.2.2.1 z.1.1.1.1.2.2.2.2
          z.1.2 (z.1.1.1.2.getD z.1.2 false) z.2
        if (z.1.1.1.1.1.1.simHCom.bank z.1.1.1.1.2.1).openDelivered.contains l2 then
          match z.1.1.1.1.1.1.virtualOpened C z.1.1.1.1.1.2.1 z.1.1.1.1.1.2.2
              z.1.1.1.1.2.1 l2 with
          | some false => z.1.1.2 | some true => .rejected | none => .waiting
        else .waiting)
      (encProd encVStep encBool) encVerifyStatus := by
  have hStepB : ComputableInPolyTime (fun q : (VerifyStatus × Option Bool) => match q.2 with
      | some false => q.1 | some true => .rejected | none => .waiting)
      (encProd encVerifyStatus (encSilentOption encBool)) encVerifyStatus := .of_finite _
  have hκb : ComputableInPolyTime (fun z : ((VArgs × VerifyStatus) × ℕ) × Bool =>
      z.1.1.1.1.1.2.2) (encProd encVStep encBool) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hrb : ComputableInPolyTime (fun z : ((VArgs × VerifyStatus) × ℕ) × Bool => z.1.2)
      (encProd encVStep encBool) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  realize_ppt

private theorem computable_verifyAuxStepWord (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ =>
        verifyAuxStepWord C q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1
          q.1.1.1.2.2.2.1 q.1.1.1.2.2.2.2 q.1.1.2 q.1.2 q.2)
      encVStep encVerifyStatus := by
  have hEqRej : ComputableInPolyTime (fun st : VerifyStatus => st == .rejected)
      encVerifyStatus encBool := .of_finite _
  have hκb : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ => q.1.1.1.1.2.2)
      encVStep encNat := ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hrb : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ => q.2) encVStep encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hl1 : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ =>
      andLin1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.2
        (q.1.1.2.getD q.2 false)) encVStep (encList encNat) := by realize_ppt
  have ho1 : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ =>
      q.1.1.1.1.1.virtualOpened C q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.1
        (andLin1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.2
          (q.1.1.2.getD q.2 false))) encVStep (encSilentOption encBool) := by realize_ppt
  have hopt := ComputableInPolyTime.optionElimWithInput ho1
    (ComputableInPolyTime.const VerifyStatus.waiting)
    (body := fun q t =>
      let l2 := andLin2 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.2
        q.2 (q.1.1.2.getD q.2 false) t
      if (q.1.1.1.1.1.simHCom.bank q.1.1.1.2.1).openDelivered.contains l2 then
        match q.1.1.1.1.1.virtualOpened C q.1.1.1.1.2.1 q.1.1.1.1.2.2
            q.1.1.1.2.1 l2 with
        | some false => q.1.2 | some true => .rejected | none => .waiting
      else .waiting) (computable_verifyAuxStep_second C)
  have hd1 : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ =>
      (q.1.1.1.1.1.simHCom.bank q.1.1.1.2.1).openDelivered.contains
        (andLin1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.2
          (q.1.1.2.getD q.2 false))) encVStep encBool := by realize_ppt
  have hRej : ComputableInPolyTime (fun q : (VArgs × VerifyStatus) × ℕ =>
      q.1.2 == VerifyStatus.rejected) encVStep encBool :=
    hEqRej.comp (by realize_ppt : ComputableInPolyTime
      (fun q : (VArgs × VerifyStatus) × ℕ => q.1.2) encVStep encVerifyStatus)
  refine (hRej.ite (ComputableInPolyTime.const VerifyStatus.rejected)
    (hd1.ite hopt (ComputableInPolyTime.const VerifyStatus.waiting))).of_enc_eq fun q =>
      congrArg encVerifyStatus ?_
  dsimp only [verifyAuxStepWord]
  by_cases h1 : (q.1.2 == VerifyStatus.rejected) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (q.1.1.1.1.1.simHCom.bank q.1.1.1.2.1).openDelivered.contains
        (andLin1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.2
          (q.1.1.2.getD q.2 false)) = true
    · simp only [h2, ↓reduceIte]
      cases q.1.1.1.1.1.virtualOpened C q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.1
          (andLin1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.2
            (q.1.1.2.getD q.2 false)) <;> rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]

@[local fun_prop] private theorem computable_evalVerifyAuxWord (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun p : VArgs =>
        evalVerifyAuxWord C p.1.1.2.1 p.1.1.2.2 p.1.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
          p.1.2.2.2.2 p.2 p.1.1.2.2)
      encVArgs encVerifyStatus :=
  ComputableInPolyTime.foldlWith_inv (encA := encUnary) (encB := encVerifyStatus) (par := id)
    (list := fun p : VArgs => List.range p.1.1.2.2) (init := fun _ => VerifyStatus.accepted)
    (step := fun (p : VArgs) st r =>
      verifyAuxStepWord C p.1.1.2.1 p.1.1.2.2 p.1.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2 st r)
    .id' (ComputableInPolyTime.range.comp (by realize_ppt))
    (ComputableInPolyTime.const VerifyStatus.accepted) (computable_verifyAuxStepWord C)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => 2) (.const 2) fun _ st _ => by cases st <;> decide

@[local fun_prop] private theorem computable_stepReceiverWord (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) × Fin 2 × HComInput =>
        p.1.2.stepReceiverWord C p.1.1.1 p.1.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encNat encUnary) encComAndSimWordState) hcomPartyPort.query)
      hcomPartyPort.reply := by
  let encG := encProd (encProd (encProd encNat encUnary) encComAndSimWordState) (encFinEnum (Fin 2))
  have helim := encHComInput_elim_polyTime
    (g0 := fun _ : (((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × (ℕ × Bool) =>
      (none : Option HComOutput))
    (g1 := fun _ : (((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × List ℕ =>
      (none : Option HComOutput))
    (g2 := fun p : (((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × ℕ =>
      p.1.1.2.stepReceiverWord C p.1.1.1.1 p.1.1.1.2 p.1.2 (.queryCommit p.2))
    (g3 := fun p : (((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × List ℕ =>
      p.1.1.2.stepReceiverWord C p.1.1.1.1 p.1.1.1.2 p.1.2 (.queryOpen p.2))
    (ComputableInPolyTime.const (encIn := encProd encG (encProd encNat encBool))
      (encOut := hcomPartyPort.reply) none)
    (ComputableInPolyTime.const (encIn := encProd encG (encList encNat))
      (encOut := hcomPartyPort.reply) none)
    (by realize_ppt [ComAndSimWordState.stepReceiverWord] :
      ComputableInPolyTime _ (encProd encG encNat) hcomPartyPort.reply)
    (by realize_ppt [ComAndSimWordState.stepReceiverWord] :
      ComputableInPolyTime _ (encProd encG (encList encNat)) hcomPartyPort.reply)
  exact (helim.comp (by realize_ppt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) ×
      Fin 2 × HComInput => ((p.1, p.2.1), p.2.2)) _ (encProd encG encHComInput))).of_enc_eq
    fun ⟨_, _, x⟩ => by cases x <;> rfl

@[local fun_prop] private theorem computable_stepBackdoorWord (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) × HCom2Backdoor =>
        p.1.2.stepBackdoorWord C p.1.1.1 p.1.1.2 p.2.sender p.2.cmd)
      (encProd (encProd (encProd encNat encUnary) encComAndSimWordState) hcom2BackPort.query)
      (encProd hcom2BackPort.reply encComAndSimWordState) := by
  let encG := encProd (encProd (encProd encNat encUnary) encComAndSimWordState) (encFinEnum (Fin 2))
  let encR := encProd hcom2BackPort.reply encComAndSimWordState
  have hκb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ComAndSimWordState) × Fin 2 => p.1.1.2)
      encG encNat := ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hStepN : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × ℕ) × Bool =>
        if p.2 then p.1.1.1.2.stepBackdoorWord C p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2
          (.queryCommit p.1.2)
        else p.1.1.1.2.stepBackdoorWord C p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2
          (.deliverCommit p.1.2))
      (encProd (encProd encG encNat) encBool) encR := by
    have _ := hκb.comp ((ComputableInPolyTime.fst encG encNat).comp
      (ComputableInPolyTime.fst (encProd encG encNat) encBool))
    realize_ppt [ComAndSimWordState.stepBackdoorWord]
  have hStepL : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × List ℕ) × Bool =>
        if p.2 then p.1.1.1.2.stepBackdoorWord C p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2
          (.queryOpen p.1.2)
        else p.1.1.1.2.stepBackdoorWord C p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2
          (.deliverOpen p.1.2))
      (encProd (encProd encG (encList encNat)) encBool) encR := by
    realize_ppt [ComAndSimWordState.stepBackdoorWord]
  have hg4 : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ComAndSimWordState) × Fin 2) × Unit =>
      p.1.1.2.stepBackdoorWord C p.1.1.1.1 p.1.1.1.2 p.1.2 .abort)
      (encProd encG encUnit) encR := by
    realize_ppt [ComAndSimWordState.stepBackdoorWord]
  have helim := encHComBackdoor_elim_polyTime
    (hStepN.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const true)))
    (hStepL.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const true)))
    (hStepN.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false)))
    (hStepL.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false))) hg4
  exact (helim.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × ComAndSimWordState) × HCom2Backdoor => ((p.1, p.2.sender), p.2.cmd))
    _ (encProd encG encHComBackdoor))).of_enc_eq fun ⟨_, ⟨_, cmd⟩⟩ => by cases cmd <;> rfl

/-! ### Uniform strict oracle-PPT certificates for lowered simulator branches -/

private theorem isPPTOn_sampleBits {α : Type} {ea : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary) : IsPPTOn ea encBits (fun a => sampleBits (k a)) :=
  ((isPPTOn_uniform_bool ea).replicate_bool hk).congr fun a => by
    rw [ProbComp.eval_replicate, ProbComp.eval_uniform, Probability.PMF.pi_uniformOfFintype,
      eval_sampleBits]

private theorem oppt_maybeQueryNet {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {cond : α → Bool} {q : α → RoutedNetQ 2 HComAndInput HComAndBackdoor}
    (hlim : ComputableInPolyTime lim ea encUnary) (hc : ComputableInPolyTime cond ea encBool)
    (hq : ComputableInPolyTime q ea comAndIdealNetPort.query) :
    OPPT ea encUnit fun a => low (lim a) (maybeQueryNetWord (cond a) (q a)) :=
  comAndIdealNetPort.lowerWith_cond hc
    (comAndIdealNetPort.lowerWith_queryPure hlim hq (ComputableInPolyTime.const ()))
    (comAndIdealNetPort.lowerWith_pure (ComputableInPolyTime.const ()))

private theorem oppt_syncIf {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {skip : α → Bool} {q : α → HComAndBackdoor}
    {f : α → Option HComAndOutput → ComAndSimWordState} {s : α → ComAndSimWordState}
    (hlim : ComputableInPolyTime lim ea encUnary) (hskip : ComputableInPolyTime skip ea encBool)
    (hq : ComputableInPolyTime q ea hcomAndBackPort.query)
    (hs : ComputableInPolyTime s ea encComAndSimWordState)
    (hf : ComputableInPolyTime (fun p : α × Option HComAndOutput => f p.1 p.2)
      (encProd ea hcomAndBackPort.reply) encComAndSimWordState) :
    OPPT ea encComAndSimWordState fun a =>
      low (lim a) (syncIfWord (skip a) (q a) (f a) (s a)) := by
  have hq' : ComputableInPolyTime
      (fun a => (Sum.inr (q a) : RoutedNetQ 2 HComAndInput HComAndBackdoor))
      ea comAndIdealNetPort.query := by realize_ppt
  have hpost : ComputableInPolyTime (fun p : α × RoutedNetR HComAndOutput (Option HComAndOutput) =>
      match p.2 with | .inr o => f p.1 o | .inl _ => s p.1)
      (encProd ea comAndIdealNetPort.reply) encComAndSimWordState :=
    (computable_comAndIdealNetPort_reply_elim (fParty := fun a _ => s a) (fBack := f)
      (hs.comp (ComputableInPolyTime.fst _ _)) hf).of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl
  exact comAndIdealNetPort.lowerWith_cond hskip (comAndIdealNetPort.lowerWith_pure hs)
    (comAndIdealNetPort.lowerWith_bind (comAndIdealNetPort.isOraclePPTOn_netCall hq' hlim)
      (comAndIdealNetPort.lowerWith_pure (lim := fun p => lim p.1) hpost))

private theorem oppt_syncProofWord {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)) encComAndSimWordState fun x =>
      low x.1.param.replyBound
        (simSyncProofWord C (cap x.1.param.secParam) x.2.1 x.2.2 x.1.state) := by
  let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hAndIds : ComputableInPolyTime (fun o : HComAndOutput => match o with
      | .andVerified _ idA idB _ => some (idA, idB) | _ => none)
      encHComAndOutput (encSilentOption (encProd encNat encNat)) := by
    have h0 : ComputableInPolyTime (fun _ : Unit × ℕ => (none : Option (ℕ × ℕ)))
        (encProd encUnit encNat) (encSilentOption (encProd encNat encNat)) := by realize_ppt
    have h1 : ComputableInPolyTime (fun _ : Unit × List ℕ × Bool => (none : Option (ℕ × ℕ)))
        (encProd encUnit (encProd (encList encNat) encBool))
        (encSilentOption (encProd encNat encNat)) := by realize_ppt
    have h2 : ComputableInPolyTime (fun p : Unit × Fin 2 × ℕ × ℕ × ℕ => some (p.2.2.1, p.2.2.2.1))
        (encProd encUnit (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
        (encSilentOption (encProd encNat encNat)) := by realize_ppt
    have h3 : ComputableInPolyTime (fun _ : Unit × Unit => (none : Option (ℕ × ℕ)))
        (encProd encUnit encUnit) (encSilentOption (encProd encNat encNat)) := by realize_ppt
    exact ((encHComAndOutput_elim_polyTime h0 h1 h2 h3).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o =>
        congrArg (encSilentOption (encProd encNat encNat)) (by cases o <;> rfl)
  have hf : ComputableInPolyTime (fun p : (SimCtx × Fin 2 × ℕ) × Option HComAndOutput =>
      match p.2 with
      | some (.andVerified _ idA idB _) =>
        p.1.1.state.setProver p.1.2.1 p.1.2.2 (.committed idA idB)
      | _ => p.1.1.state) (encProd encIn hcomAndBackPort.reply) encComAndSimWordState :=
    (by realize_ppt : ComputableInPolyTime (fun p : (SimCtx × Fin 2 × ℕ) × Option HComAndOutput =>
      match p.2.bind (fun o => match o with
        | .andVerified _ idA idB _ => some (idA, idB) | _ => none) with
      | some (idA, idB) => p.1.1.state.setProver p.1.2.1 p.1.2.2 (.committed idA idB)
      | none => p.1.1.state) (encProd encIn hcomAndBackPort.reply)
      encComAndSimWordState).of_enc_eq fun ⟨_, o⟩ =>
        congrArg encComAndSimWordState (by rcases o with _ | (_ | _ | _ | _) <;> rfl)
  exact oppt_syncIf (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hf

private theorem oppt_syncUserOpenWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encList encNat)))
      encComAndSimWordState fun x =>
      low x.1.param.replyBound
        (simSyncUserOpenWord C (cap x.1.param.secParam) x.2.1 x.2.2 x.1.state) := by
  let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encList encNat))
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hOpenVal : ComputableInPolyTime (fun o : HComAndOutput => match o with
      | .openedLin _ v => some v | _ => none) encHComAndOutput (encSilentOption encBool) := by
    have h0 : ComputableInPolyTime (fun _ : Unit × ℕ => (none : Option Bool))
        (encProd encUnit encNat) (encSilentOption encBool) := by realize_ppt
    have h1 : ComputableInPolyTime (fun p : Unit × List ℕ × Bool => some p.2.2)
        (encProd encUnit (encProd (encList encNat) encBool)) (encSilentOption encBool) := by
      realize_ppt
    have h2 : ComputableInPolyTime (fun _ : Unit × Fin 2 × ℕ × ℕ × ℕ => (none : Option Bool))
        (encProd encUnit (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
        (encSilentOption encBool) := by realize_ppt
    have h3 : ComputableInPolyTime (fun _ : Unit × Unit => (none : Option Bool))
        (encProd encUnit encUnit) (encSilentOption encBool) := by realize_ppt
    exact ((encHComAndOutput_elim_polyTime h0 h1 h2 h3).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o =>
        congrArg (encSilentOption encBool) (by cases o <;> rfl)
  have hf : ComputableInPolyTime (fun p : (SimCtx × Fin 2 × List ℕ) × Option HComAndOutput =>
      let b := p.1.1.state.simHCom.bank p.1.2.1
      match p.2 with
      | some (.openedLin _ v) =>
        p.1.1.state.setBank p.1.2.1 { b with opened := (p.1.2.2, v) :: b.opened }
      | _ => p.1.1.state) (encProd encIn hcomAndBackPort.reply) encComAndSimWordState :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : (SimCtx × Fin 2 × List ℕ) × Option HComAndOutput =>
      let b := p.1.1.state.simHCom.bank p.1.2.1
      match p.2.bind (fun o => match o with | .openedLin _ v => some v | _ => none) with
      | some v => p.1.1.state.setBank p.1.2.1 { b with opened := (p.1.2.2, v) :: b.opened }
      | none => p.1.1.state) (encProd encIn hcomAndBackPort.reply)
      encComAndSimWordState).of_enc_eq fun ⟨_, o⟩ =>
        congrArg encComAndSimWordState (by rcases o with _ | (_ | _ | _ | _) <;> rfl)
  exact oppt_syncIf (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hf

private theorem oppt_syncSlotWord {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)) encComAndSimWordState fun x =>
      low x.1.param.replyBound
        (simSyncSlotWord C (cap x.1.param.secParam) x.1.param.secParam x.2.1 x.2.2 x.1.state) := by
  let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hκb : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ => x.1.param.secParam) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by
      realize_ppt : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ => x.1.param.secParam)
        encIn encUnary)
  have hIsCom : ComputableInPolyTime (fun o : HComAndOutput => match o with
      | .committed _ => true | _ => false) encHComAndOutput encBool := by
    have h0 : ComputableInPolyTime (fun _ : Unit × ℕ => true) (encProd encUnit encNat) encBool := by
      realize_ppt
    have h1 : ComputableInPolyTime (fun _ : Unit × List ℕ × Bool => false)
        (encProd encUnit (encProd (encList encNat) encBool)) encBool := by realize_ppt
    have h2 : ComputableInPolyTime (fun _ : Unit × Fin 2 × ℕ × ℕ × ℕ => false)
        (encProd encUnit (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
        encBool := by realize_ppt
    have h3 : ComputableInPolyTime (fun _ : Unit × Unit => false)
        (encProd encUnit encUnit) encBool := by realize_ppt
    exact ((encHComAndOutput_elim_polyTime h0 h1 h2 h3).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o =>
        congrArg encBool (by cases o <;> rfl)
  let fCom : (SimCtx × Fin 2 × ℕ) → Option HComAndOutput → ComAndSimWordState := fun x o =>
    let b := x.1.state.simHCom.bank x.2.1
    match o with
    | some (.committed _) => x.1.state.setBank x.2.1 { b with bits := (x.2.2, false) :: b.bits }
    | _ => x.1.state
  have hfCom : ComputableInPolyTime (fun p : (SimCtx × Fin 2 × ℕ) × Option HComAndOutput =>
      fCom p.1 p.2) (encProd encIn hcomAndBackPort.reply) encComAndSimWordState :=
    (by realize_ppt : ComputableInPolyTime (fun p : (SimCtx × Fin 2 × ℕ) × Option HComAndOutput =>
      let b := p.1.1.state.simHCom.bank p.1.2.1
      if (p.2.map fun o => match o with | .committed _ => true | _ => false).getD false then
        p.1.1.state.setBank p.1.2.1 { b with bits := (p.1.2.2, false) :: b.bits }
      else p.1.1.state) (encProd encIn hcomAndBackPort.reply)
      encComAndSimWordState).of_enc_eq fun ⟨_, o⟩ =>
        congrArg encComAndSimWordState (by rcases o with _ | (_ | _ | _ | _) <;> rfl)
  have hUlim : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ => x.1.param.replyBound)
      encIn encUnary := by realize_ppt
  have hUskip : ComputableInPolyTime
      (fun x : SimCtx × Fin 2 × ℕ => ((x.1.state.simHCom.bank x.2.1).bits.lookup x.2.2).isSome)
      encIn encBool := by realize_ppt
  have hUq : ComputableInPolyTime
      (fun x : SimCtx × Fin 2 × ℕ => HComAndBackdoor.hcom ⟨x.2.1, .queryCommit x.2.2⟩)
      encIn hcomAndBackPort.query := by realize_ppt
  have hUs : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ => x.1.state)
      encIn encComAndSimWordState := by realize_ppt
  have hUser := oppt_syncIf hUlim hUskip hUq hUs hfCom
  have hAuxArg : ComputableInPolyTime
      (fun x : SimCtx × Fin 2 × ℕ =>
        (x.1, (x.2.1, ((x.2.2 - cap x.1.param.secParam) / 2) / x.1.param.secParam)))
      encIn encIn := by
    realize_ppt
  have hAux := (oppt_syncProofWord hcap C).preprocess hAuxArg
  have hElse := comAndIdealNetPort.lowerWith_cond
    (by realize_ppt : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ =>
      decide (0 < x.1.param.secParam) &&
        decide (x.2.2 < cap x.1.param.secParam + 2 * x.1.param.secParam * cap x.1.param.secParam))
      encIn encBool) hAux (comAndIdealNetPort.lowerWith_pure hUs)
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure hUs)
    (comAndIdealNetPort.lowerWith_ite (by realize_ppt) hUser hElse)

private abbrev encOut := encProd comAndRealNetPort.reply encComAndSimWordState

private abbrev wStep (cap : ℕ → ℕ) (C : Finset (Fin 2)) (x : SimCtx)
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) :
    FunctionOracleComp Unit (RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState) :=
  low x.param.replyBound (comAndSimWordHandle cap x.param.secParam C q x.state)

private theorem oppt_readProof {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)) encOut fun x =>
      wStep cap C x.1 (.inr (.inl (.readProof x.2.1 x.2.2))) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  dsimp only [wStep, comAndSimWordHandle]
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
    (comAndIdealNetPort.lowerWith_bind (oppt_syncProofWord hcap C)
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt)))

/-- Encoding of `sendChallenge` handler inputs `(ctx, (sender, idA, idB, idD))`. -/
private noncomputable abbrev encSendIn :
    (SimCtx × Fin 2 × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))

private theorem oppt_sendChallenge_idle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSendIn encComAndSimWordState) encOut fun z =>
      let sender := z.1.2.1
      let idA := z.1.2.2.1
      let idB := z.1.2.2.2.1
      let idD := z.1.2.2.2.2
      let c := cap z.1.1.param.secParam
      let κ := z.1.1.param.secParam
      let s1 := z.2
      let authOk := if sender ∈ C then true else (s1.prover sender idD).ann? == some (idA, idB)
      let b := s1.simHCom.bank sender
      low z.1.1.param.replyBound
        (if idA < c && idB < c && idD < c && authOk && !b.aborted &&
            b.comDelivered.contains idA && b.comDelivered.contains idB &&
            b.comDelivered.contains idD && evalCheckAuxComWord b c κ idD κ then
          ProbOracleComp.sample (sampleBits κ) >>= fun es =>
            pure (.inr (.inl (.challenge (some es))),
              s1.setVerifier sender idD (.challenged idA idB es))
        else pure (.inr (.inl (.challenge none)), s1)) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  exact comAndIdealNetPort.lowerWith_cond (by realize_ppt)
    (comAndIdealNetPort.lowerWith_sampleBind (isPPTOn_sampleBits (by realize_ppt))
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt)))
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_sendChallenge_cont {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSendIn encComAndSimWordState) encOut fun z =>
      let sender := z.1.2.1
      let idA := z.1.2.2.1
      let idB := z.1.2.2.2.1
      let idD := z.1.2.2.2.2
      let c := cap z.1.1.param.secParam
      let κ := z.1.1.param.secParam
      let s1 := z.2
      low z.1.1.param.replyBound (match s1.verifier sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then pure (.inr (.inl (.challenge (some es))), s1)
          else pure (.inr (.inl (.challenge none)), s1)
        | .idle =>
          let authOk := if sender ∈ C then true else (s1.prover sender idD).ann? == some (idA, idB)
          let b := s1.simHCom.bank sender
          if idA < c && idB < c && idD < c && authOk && !b.aborted &&
              b.comDelivered.contains idA && b.comDelivered.contains idB &&
              b.comDelivered.contains idD && evalCheckAuxComWord b c κ idD κ then
            ProbOracleComp.sample (sampleBits κ) >>= fun es =>
              pure (.inr (.inl (.challenge (some es))),
                s1.setVerifier sender idD (.challenged idA idB es))
          else pure (.inr (.inl (.challenge none)), s1)
        | .verified _ _ | .aborted => pure (.inr (.inl (.challenge none)), s1)) := by
  let encS1 := encProd encSendIn encComAndSimWordState
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hChal : OPPT (encProd encS1 (encProd (encProd encNat encNat) encBits)) encOut fun w =>
      low w.1.1.1.param.replyBound
        (if w.2.1.1 = w.1.1.2.2.1 && w.2.1.2 = w.1.1.2.2.2.1 then
          pure (.inr (.inl (.challenge (some w.2.2))), w.1.2)
        else pure (.inr (.inl (.challenge none)), w.1.2)) :=
    comAndIdealNetPort.lowerWith_cond (by realize_ppt)
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
  have hPermChal : ComputableInPolyTime
      (fun p : (((SimCtx × Fin 2 × ℕ × ℕ × ℕ) × ComAndSimWordState) ×
          ((ℕ × ℕ) × Option (List Bool))) × List Bool => (p.1.1, (p.1.2.1, p.2)))
      (encProd (encProd encS1 (encProd (encProd encNat encNat) (encSilentOption
        encBits))) encBits)
      (encProd encS1 (encProd (encProd encNat encNat) encBits)) := by realize_ppt
  have hVC : OPPT (encProd encS1 (encProd (encProd encNat encNat) (encSilentOption encBits)))
      encOut
      fun w => Option.elim w.2.2
        (low w.1.1.1.param.replyBound (pure (.inr (.inl (.challenge none)), w.1.2)))
        (fun es => low w.1.1.1.param.replyBound
          (if w.2.1.1 = w.1.1.2.2.1 && w.2.1.2 = w.1.1.2.2.2.1 then
            pure (.inr (.inl (.challenge (some es))), w.1.2)
          else pure (.inr (.inl (.challenge none)), w.1.2))) :=
    IsOraclePPTOn.optionElim (by realize_ppt)
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt)) (hChal.preprocess hPermChal)
  have hAb : OPPT (encProd encS1 encUnit) encOut fun w =>
      low w.1.1.1.param.replyBound (pure (.inr (.inl (.challenge none)), w.1.2)) :=
    comAndIdealNetPort.lowerWith_pure (by realize_ppt)
  have hR := IsOraclePPTOn.sumElimSnd hAb hVC
  have hAll := IsOraclePPTOn.sumElimSnd
    ((oppt_sendChallenge_idle hcap C).preprocess (ComputableInPolyTime.fst encS1 encUnit))
    hR
  exact (hAll.preprocess (by realize_ppt : ComputableInPolyTime (fun z : _ =>
    (z, verifierProofEquiv (z.2.verifier z.1.2.1 z.1.2.2.2.2)))
    encS1 (encProd encS1 encVerifierProofRep))).of_eq fun z => by
      dsimp only
      cases z.2.verifier z.1.2.1 z.1.2.2.2.2 <;> rfl

private theorem oppt_sendChallenge {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encSendIn encOut fun x =>
      wStep cap C x.1 (.inr (.inl (.sendChallenge x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hsync := (oppt_syncProofWord hcap C).preprocess (by realize_ppt : ComputableInPolyTime
    (fun x : SimCtx × Fin 2 × ℕ × ℕ × ℕ => (x.1, (x.2.1, x.2.2.2.2)))
    encSendIn (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)))
  dsimp only [wStep, comAndSimWordHandle]
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
    (comAndIdealNetPort.lowerWith_bind hsync (oppt_sendChallenge_cont hcap C))

private theorem oppt_deliverChallenge {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encProd encNat encBits))) encOut fun x =>
      wStep cap C x.1 (.inr (.inl (.deliverChallenge x.2.1 x.2.2.1 x.2.2.2))) := by
  let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encProd encNat encBits))
  let encS1 := encProd encIn encComAndSimWordState
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hsync := (oppt_syncProofWord hcap C).preprocess (by realize_ppt : ComputableInPolyTime
    (fun x : SimCtx × Fin 2 × ℕ × List Bool => (x.1, (x.2.1, x.2.2.1)))
    encIn (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)))
  have hCont : OPPT encS1 encOut fun z =>
      low z.1.1.param.replyBound
        (if (match z.2.prover z.1.2.1 z.1.2.2.1 with | .committed _ _ => true | _ => false) &&
            decide (z.1.2.2.2.length = z.1.1.param.secParam) then
          ProbOracleComp.sample (sampleBits z.1.1.param.secParam) >>= fun tBits =>
            pure (.inr (.inl .ack), z.2.respondProver z.1.2.1 z.1.2.2.1 z.1.2.2.2 tBits)
        else pure (.inr (.inl .ack), z.2)) :=
    comAndIdealNetPort.lowerWith_cond (by realize_ppt)
      (comAndIdealNetPort.lowerWith_sampleBind (isPPTOn_sampleBits (by realize_ppt))
        (comAndIdealNetPort.lowerWith_pure (by realize_ppt)))
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
  dsimp only [wStep, comAndSimWordHandle]
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
    (comAndIdealNetPort.lowerWith_bind hsync (hCont.of_eq fun z => by
      cases z.2.prover z.1.2.1 z.1.2.2.1 with
      | idle | responded _ _ _ _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | committed _ _ =>
        by_cases h : z.1.2.2.2.length = z.1.1.param.secParam <;>
          simp only [Bool.true_and, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]))

private theorem oppt_finishVerify_accept (C : Finset (Fin 2)) :
    OPPT (encProd (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat))
      (encProd (encProd encNat encNat) encBits)) encOut fun w => low w.1.1.param.replyBound (do
        maybeQueryNetWord (decide (w.1.2.1 ∈ C))
          (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))
        let _ ← queryNet (.inr (.deliverAnd w.1.2.1 w.1.2.2))
        return (.inr (.inl .ack), w.1.1.state.verifyVerifier w.1.2.1 w.1.2.2)) := by
  let encCh := encProd (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat))
    (encProd (encProd encNat encNat) encBits)
  let encChU := encProd encCh encUnit
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hAcc1 : OPPT encCh encUnit fun w => low w.1.1.param.replyBound
      (maybeQueryNetWord (decide (w.1.2.1 ∈ C))
        (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))) :=
    oppt_maybeQueryNet (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hAcc2 : OPPT encChU encOut fun z => low z.1.1.1.param.replyBound
      (queryNet (.inr (.deliverAnd z.1.1.2.1 z.1.1.2.2)) >>= fun _ =>
        pure (.inr (.inl .ack), z.1.1.1.state.verifyVerifier z.1.1.2.1 z.1.1.2.2)) :=
    comAndIdealNetPort.lowerWith_queryPure
      (by realize_ppt : ComputableInPolyTime (fun z : _ × Unit => z.1.1.1.param.replyBound)
        encChU encUnary)
      (by realize_ppt : ComputableInPolyTime (fun z : _ × Unit =>
        (Sum.inr (.deliverAnd z.1.1.2.1 z.1.1.2.2) : RoutedNetQ 2 HComAndInput HComAndBackdoor))
        encChU comAndIdealNetPort.query)
      (by realize_ppt : ComputableInPolyTime (fun z : _ × Unit =>
        ((.inr (.inl .ack) : RoutedNetR HComAndOutput ComAndFullNetR),
          z.1.1.1.state.verifyVerifier z.1.1.2.1 z.1.1.2.2)) encChU encOut)
  exact comAndIdealNetPort.lowerWith_bind hAcc1 hAcc2

private theorem oppt_finishVerify_challenged {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)
    let encCh := encProd encIn (encProd (encProd encNat encNat) encBits)
    OPPT encCh encOut fun w =>
      low w.1.1.param.replyBound
        (if (w.1.1.state.simHCom.bank w.1.2.1).aborted then pure (.inr (.inl .ack), w.1.1.state)
         else match evalVerifyAuxWord C (cap w.1.1.param.secParam) w.1.1.param.secParam
             w.1.1.state w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2 w.2.2 w.1.1.param.secParam with
           | .accepted => do
             maybeQueryNetWord (decide (w.1.2.1 ∈ C))
               (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))
             let _ ← queryNet (.inr (.deliverAnd w.1.2.1 w.1.2.2))
             return (.inr (.inl .ack), w.1.1.state.verifyVerifier w.1.2.1 w.1.2.2)
           | .rejected => do
             let _ ← queryNet (.inr (.abortAnd w.1.2.1 w.1.2.2))
             return (.inr (.inl .ack), w.1.1.state.abortVerifier w.1.2.1 w.1.2.2)
           | .waiting => pure (.inr (.inl .ack), w.1.1.state)) := by
  intro encIn encCh
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hRej : OPPT encCh encOut fun w =>
      low w.1.1.param.replyBound (do
        let _ ← queryNet (.inr (.abortAnd w.1.2.1 w.1.2.2))
        return (.inr (.inl .ack), w.1.1.state.abortVerifier w.1.2.1 w.1.2.2)) :=
    comAndIdealNetPort.lowerWith_queryPure (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hWait : OPPT encCh encOut fun w =>
      low w.1.1.param.replyBound (pure (.inr (.inl .ack), w.1.1.state)) :=
    comAndIdealNetPort.lowerWith_pure (by realize_ppt)
  have hEv : ComputableInPolyTime (fun w : (SimCtx × Fin 2 × ℕ) × ((ℕ × ℕ) × List Bool) =>
      evalVerifyAuxWord C (cap w.1.1.param.secParam) w.1.1.param.secParam w.1.1.state
        w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2 w.2.2 w.1.1.param.secParam) encCh encVerifyStatus := by
    realize_ppt
  have hStatus : OPPT encCh encOut fun w =>
      low w.1.1.param.replyBound (match evalVerifyAuxWord C (cap w.1.1.param.secParam)
          w.1.1.param.secParam w.1.1.state w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2 w.2.2
          w.1.1.param.secParam with
        | .accepted => do
          maybeQueryNetWord (decide (w.1.2.1 ∈ C))
            (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))
          let _ ← queryNet (.inr (.deliverAnd w.1.2.1 w.1.2.2))
          return (.inr (.inl .ack), w.1.1.state.verifyVerifier w.1.2.1 w.1.2.2)
        | .rejected => do
          let _ ← queryNet (.inr (.abortAnd w.1.2.1 w.1.2.2))
          return (.inr (.inl .ack), w.1.1.state.abortVerifier w.1.2.1 w.1.2.2)
        | .waiting => pure (.inr (.inl .ack), w.1.1.state)) :=
    (IsOraclePPTOn.finite_cases (tagEncoding := encVerifyStatus)
      (branch := fun st w => match st with
        | .waiting => low w.1.1.param.replyBound (pure (.inr (.inl .ack), w.1.1.state))
        | .accepted => low w.1.1.param.replyBound (do
            maybeQueryNetWord (decide (w.1.2.1 ∈ C))
              (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))
            let _ ← queryNet (.inr (.deliverAnd w.1.2.1 w.1.2.2))
            return (.inr (.inl .ack), w.1.1.state.verifyVerifier w.1.2.1 w.1.2.2))
        | .rejected => low w.1.1.param.replyBound (do
            let _ ← queryNet (.inr (.abortAnd w.1.2.1 w.1.2.2))
            return (.inr (.inl .ack), w.1.1.state.abortVerifier w.1.2.1 w.1.2.2)))
      hEv fun
        | .waiting => hWait
        | .accepted => oppt_finishVerify_accept C
        | .rejected => hRej).of_eq fun w => by
        cases evalVerifyAuxWord C (cap w.1.1.param.secParam) w.1.1.param.secParam w.1.1.state
          w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2 w.2.2 w.1.1.param.secParam <;> rfl
  exact comAndIdealNetPort.lowerWith_cond (by realize_ppt : ComputableInPolyTime
    (fun w : (SimCtx × Fin 2 × ℕ) × ((ℕ × ℕ) × List Bool) =>
      (w.1.1.state.simHCom.bank w.1.2.1).aborted) encCh encBool) hWait hStatus

private theorem oppt_finishVerify {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)) encOut fun x =>
      wStep cap C x.1 (.inr (.inl (.finishVerify x.2.1 x.2.2))) := by
  let encIn := encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)
  let encCh := encProd encIn (encProd (encProd encNat encNat) encBits)
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hChal := oppt_finishVerify_challenged hcap C
  have hPermCh : ComputableInPolyTime
      (fun w : ((SimCtx × Fin 2 × ℕ) × ((ℕ × ℕ) × Option (List Bool))) × List Bool =>
        (w.1.1, (w.1.2.1, w.2)))
      (encProd (encProd encIn (encProd (encProd encNat encNat) (encSilentOption encBits))) encBits)
      encCh := by realize_ppt
  have hVC : OPPT (encProd encIn (encProd (encProd encNat encNat) (encSilentOption encBits)))
      encOut fun w => Option.elim w.2.2
        (low w.1.1.param.replyBound (pure (.inr (.inl .ack), w.1.1.state)))
        (fun es => low w.1.1.param.replyBound
          (if (w.1.1.state.simHCom.bank w.1.2.1).aborted then pure (.inr (.inl .ack), w.1.1.state)
           else match evalVerifyAuxWord C (cap w.1.1.param.secParam) w.1.1.param.secParam
               w.1.1.state w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2 es w.1.1.param.secParam with
             | .accepted => do
               maybeQueryNetWord (decide (w.1.2.1 ∈ C))
                 (.inl (w.1.2.1, .proveAnd w.2.1.1 w.2.1.2 w.1.2.2))
               let _ ← queryNet (.inr (.deliverAnd w.1.2.1 w.1.2.2))
               return (.inr (.inl .ack), w.1.1.state.verifyVerifier w.1.2.1 w.1.2.2)
             | .rejected => do
               let _ ← queryNet (.inr (.abortAnd w.1.2.1 w.1.2.2))
               return (.inr (.inl .ack), w.1.1.state.abortVerifier w.1.2.1 w.1.2.2)
             | .waiting => pure (.inr (.inl .ack), w.1.1.state))) :=
    IsOraclePPTOn.optionElim (by realize_ppt)
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt)) (hChal.preprocess hPermCh)
  have hBody : OPPT encIn encOut fun x =>
      low x.1.param.replyBound (match x.1.state.verifier x.2.1 x.2.2 with
        | .challenged idA idB es =>
          if (x.1.state.simHCom.bank x.2.1).aborted then pure (.inr (.inl .ack), x.1.state)
          else match evalVerifyAuxWord C (cap x.1.param.secParam) x.1.param.secParam x.1.state
              x.2.1 x.2.2 idA idB es x.1.param.secParam with
            | .accepted => do
              maybeQueryNetWord (decide (x.2.1 ∈ C)) (.inl (x.2.1, .proveAnd idA idB x.2.2))
              let _ ← queryNet (.inr (.deliverAnd x.2.1 x.2.2))
              return (.inr (.inl .ack), x.1.state.verifyVerifier x.2.1 x.2.2)
            | .rejected => do
              let _ ← queryNet (.inr (.abortAnd x.2.1 x.2.2))
              return (.inr (.inl .ack), x.1.state.abortVerifier x.2.1 x.2.2)
            | .waiting => pure (.inr (.inl .ack), x.1.state)
        | .idle | .verified _ _ | .aborted => pure (.inr (.inl .ack), x.1.state)) := by
    have hAck : OPPT (encProd encIn encUnit) encOut fun w =>
        low w.1.1.param.replyBound (pure (.inr (.inl .ack), w.1.1.state)) :=
      comAndIdealNetPort.lowerWith_pure (by realize_ppt)
    have hAll := IsOraclePPTOn.sumElimSnd hAck (IsOraclePPTOn.sumElimSnd hAck hVC)
    exact (hAll.preprocess (by realize_ppt : ComputableInPolyTime (fun x : SimCtx × Fin 2 × ℕ =>
      (x, verifierProofEquiv (x.1.state.verifier x.2.1 x.2.2)))
      encIn (encProd encIn encVerifierProofRep))).of_eq fun x => by
        cases x.1.state.verifier x.2.1 x.2.2 <;>
          simp only [verifierProofEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
            Option.elim_none, Option.elim_some]
  dsimp only [wStep, comAndSimWordHandle]
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt)) hBody

private theorem oppt_corruptHCom {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomPartyPort.query) encOut fun x =>
      wStep cap C x.1 (.inr (.inr (.inl x.2))) := by
  let encG := encProd encSimCtx (encFinEnum (Fin 2))
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := .of_finite _
  have hOpp : ComputableInPolyTime (fun i : Fin 2 => 1 - i) (encFinEnum (Fin 2))
      (encFinEnum (Fin 2)) := .of_finite _
  have hStepIn := computable_hcom2Word_stepInput
  have hCom : OPPT (encProd encG (encProd encNat encBool)) encOut fun z =>
      low z.1.1.param.replyBound (do
        let res := z.1.1.state.simHCom.stepInput z.1.2 (.commit z.2.1 z.2.2)
        maybeQueryNetWord (decide (z.2.1 < cap z.1.1.param.secParam))
          (.inl (z.1.2, .commit z.2.1 z.2.2))
        return (.inr (.inr (.inl res.1)), { z.1.1.state with simHCom := res.2 })) :=
    comAndIdealNetPort.lowerWith_bind
      (oppt_maybeQueryNet (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
  have hOpen : OPPT (encProd encG (encList encNat)) encOut fun z =>
      low z.1.1.param.replyBound (do
        let res := z.1.1.state.simHCom.stepInput z.1.2 (.openLin z.2)
        maybeQueryNetWord (z.2.all (· < cap z.1.1.param.secParam)) (.inl (z.1.2, .openLin z.2))
        return (.inr (.inr (.inl res.1)), { z.1.1.state with simHCom := res.2 })) :=
    comAndIdealNetPort.lowerWith_bind
      (oppt_maybeQueryNet (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
  have hQC : OPPT (encProd encG encNat) encOut fun z =>
      low z.1.1.param.replyBound (pure (.inr (.inr (.inl (z.1.1.state.stepReceiverWord C
        (cap z.1.1.param.secParam) z.1.1.param.secParam (1 - z.1.2) (.queryCommit z.2)))),
        z.1.1.state)) := comAndIdealNetPort.lowerWith_pure (by realize_ppt)
  have hQO : OPPT (encProd encG (encList encNat)) encOut fun z =>
      low z.1.1.param.replyBound (pure (.inr (.inr (.inl (z.1.1.state.stepReceiverWord C
        (cap z.1.1.param.secParam) z.1.1.param.secParam (1 - z.1.2) (.queryOpen z.2)))),
        z.1.1.state)) := comAndIdealNetPort.lowerWith_pure (by realize_ppt)
  have hAll := IsOraclePPTOn.sumElimSnd hCom
    (IsOraclePPTOn.sumElimSnd hOpen (IsOraclePPTOn.sumElimSnd hQC hQO))
  have hMap : ComputableInPolyTime (fun z : (SimCtx × Fin 2) × HComInput =>
      (z.1, hcomInputEquiv z.2)) (encProd encG encHComInput)
      (encProd encG (encSum (encProd encNat encBool)
        (encSum (encList encNat) (encSum encNat (encList encNat))))) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.of_eq fun x => by
          cases x <;> rfl : ComputableInPolyTime hcomInputEquiv encHComInput
            (encSum (encProd encNat encBool)
              (encSum (encList encNat) (encSum encNat (encList encNat))))).comp
        (ComputableInPolyTime.snd _ _))
  have hPerm : ComputableInPolyTime (fun x : SimCtx × Fin 2 × HComInput => ((x.1, x.2.1), x.2.2))
      (encProd encSimCtx hcomPartyPort.query) (encProd encG encHComInput) := by realize_ppt
  dsimp only [wStep, comAndSimWordHandle]
  exact comAndIdealNetPort.lowerWith_ite (by realize_ppt)
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))
    (((hAll.preprocess hMap).preprocess hPerm).of_eq fun ⟨_, _, x⟩ => by cases x <;> rfl)

private theorem oppt_simBackdoorStepWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd (encProd encSimCtx hcom2BackPort.query) encBool) encOut fun z =>
      low z.1.1.param.replyBound
        (simBackdoorStepWord C (cap z.1.1.param.secParam) z.1.1.param.secParam
          z.1.1.state z.1.2.sender z.1.2.cmd z.2) := by
  dsimp only [simBackdoorStepWord]
  exact comAndIdealNetPort.lowerWith_bind
    (oppt_maybeQueryNet (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (comAndIdealNetPort.lowerWith_pure (by realize_ppt))

/-- Encoding of a child backdoor slot query `((ctx, sender), id)`. -/
private noncomputable abbrev encBackN :
    (SimCtx × Fin 2) × ℕ ↪ List Bool :=
  encProd (encProd encSimCtx (encFinEnum (Fin 2))) encNat

/-- Encoding of a child backdoor opening query `((ctx, sender), ids)`. -/
private noncomputable abbrev encBackL :
    (SimCtx × Fin 2) × List ℕ ↪ List Bool :=
  encProd (encProd encSimCtx (encFinEnum (Fin 2))) (encList encNat)

/-- Encoding of a `simBackdoorStepWord` call `((ctx, query), forward)`. -/
private noncomputable abbrev encBackIn :
    (SimCtx × HCom2Backdoor) × Bool ↪ List Bool :=
  encProd (encProd encSimCtx hcom2BackPort.query) encBool

private theorem oppt_hcomBackdoor_slot {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) (bq : ℕ → HComBackdoor)
    (fwd : SimCtx × Fin 2 × ℕ → Bool)
    (hbq : ComputableInPolyTime (fun w : ((SimCtx × Fin 2) × ℕ) × ComAndSimWordState =>
      ((SimCtx.mk w.1.1.1.param w.2, HCom2Backdoor.mk w.1.1.2 (bq w.1.2)),
        fwd (w.1.1.1, w.1.1.2, w.1.2))) (encProd encBackN encComAndSimWordState) encBackIn) :
    OPPT encBackN encOut fun z =>
      low z.1.1.param.replyBound (simSyncSlotWord C (cap z.1.1.param.secParam)
        z.1.1.param.secParam z.1.2 z.2 z.1.1.state >>=
          (simBackdoorStepWord C (cap z.1.1.param.secParam) z.1.1.param.secParam ·
            z.1.2 (bq z.2) (fwd (z.1.1, z.1.2, z.2)))) :=
  comAndIdealNetPort.lowerWith_bind ((oppt_syncSlotWord hcap C).preprocess (by realize_ppt :
    ComputableInPolyTime (fun z : (SimCtx × Fin 2) × ℕ => (z.1.1, (z.1.2, z.2))) encBackN
      (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat))))
    ((oppt_simBackdoorStepWord hcap C).preprocess hbq)

private theorem oppt_hcomBackdoor_open {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2))
    (bq : List ℕ → HComBackdoor) (fwd : SimCtx × Fin 2 × List ℕ → Bool)
    (hbq : ComputableInPolyTime (fun w : ((SimCtx × Fin 2) × List ℕ) × ComAndSimWordState =>
      ((SimCtx.mk w.1.1.1.param w.2, HCom2Backdoor.mk w.1.1.2 (bq w.1.2)),
        fwd (w.1.1.1, w.1.1.2, w.1.2))) (encProd encBackL encComAndSimWordState) encBackIn) :
    OPPT encBackL encOut fun z =>
      low z.1.1.param.replyBound (simSyncUserOpenWord C (cap z.1.1.param.secParam)
        z.1.2 z.2 z.1.1.state >>=
          (simBackdoorStepWord C (cap z.1.1.param.secParam) z.1.1.param.secParam ·
            z.1.2 (bq z.2) (fwd (z.1.1, z.1.2, z.2)))) :=
  comAndIdealNetPort.lowerWith_bind ((oppt_syncUserOpenWord hcap C).preprocess (by realize_ppt :
    ComputableInPolyTime (fun z : (SimCtx × Fin 2) × List ℕ => (z.1.1, (z.1.2, z.2))) encBackL
      (encProd encSimCtx (encProd (encFinEnum (Fin 2)) (encList encNat)))))
    ((oppt_simBackdoorStepWord hcap C).preprocess hbq)

private theorem oppt_hcomBackdoor {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcom2BackPort.query) encOut fun x =>
      wStep cap C x.1 (.inr (.inr (.inr x.2))) := by
  have hQC := oppt_hcomBackdoor_slot hcap C .queryCommit (fun _ => false) (by realize_ppt)
  have hDC := oppt_hcomBackdoor_slot hcap C .deliverCommit
    (fun x => decide (x.2.2 < cap x.1.param.secParam)) (by realize_ppt)
  have hQO := oppt_hcomBackdoor_open hcap C .queryOpen (fun _ => false) (by realize_ppt)
  have hDO := oppt_hcomBackdoor_open hcap C .deliverOpen
    (fun x => x.2.2.all (· < cap x.1.param.secParam)) (by realize_ppt)
  have hAb : OPPT (encProd (encProd encSimCtx (encFinEnum (Fin 2))) encUnit) encOut fun z =>
      low z.1.1.param.replyBound (simBackdoorStepWord C (cap z.1.1.param.secParam)
        z.1.1.param.secParam z.1.1.state z.1.2 .abort true) :=
    (oppt_simBackdoorStepWord hcap C).preprocess (by realize_ppt : ComputableInPolyTime
      (fun z : (SimCtx × Fin 2) × Unit => ((z.1.1, HCom2Backdoor.mk z.1.2 .abort), true))
      (encProd (encProd encSimCtx (encFinEnum (Fin 2))) encUnit) encBackIn)
  have hAll := IsOraclePPTOn.sumElimSnd hQC (IsOraclePPTOn.sumElimSnd hQO
    (IsOraclePPTOn.sumElimSnd hDC (IsOraclePPTOn.sumElimSnd hDO hAb)))
  have hMap : ComputableInPolyTime
      (fun x : SimCtx × HCom2Backdoor => ((x.1, x.2.sender), hcomBackdoorEquiv x.2.cmd))
      (encProd encSimCtx hcom2BackPort.query)
      (encProd (encProd encSimCtx (encFinEnum (Fin 2))) (encSum encNat (encSum (encList encNat)
        (encSum encNat (encSum (encList encNat) encUnit))))) :=
    (by realize_ppt : ComputableInPolyTime (fun x : SimCtx × HCom2Backdoor => (x.1, x.2.sender))
      _ (encProd encSimCtx (encFinEnum (Fin 2)))).prod
      ((ComputableInPolyTime.of_eq fun c => by
          cases c <;> rfl : ComputableInPolyTime hcomBackdoorEquiv encHComBackdoor
            (encSum encNat (encSum (encList encNat)
              (encSum encNat (encSum (encList encNat) encUnit))))).comp (by realize_ppt))
  exact (hAll.preprocess hMap).of_eq fun ⟨_, bq⟩ => by
    dsimp only [wStep, comAndSimWordHandle]
    cases bq.cmd <;> rfl

private theorem oppt_comAndSimWord_step {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx comAndRealNetPort.query) encOut fun z => wStep cap C z.1 z.2 := by
  have hNet : OPPT (encProd encSimCtx comAndNetPort.query) encOut fun z =>
      wStep cap C z.1 (.inr (.inl z.2)) := by
    have hAll := IsOraclePPTOn.sumElimSnd (oppt_readProof hcap C)
      (IsOraclePPTOn.sumElimSnd (oppt_sendChallenge hcap C)
        (IsOraclePPTOn.sumElimSnd (oppt_deliverChallenge hcap C) (oppt_finishVerify hcap C)))
    have hMap : ComputableInPolyTime (fun z : SimCtx × ComAndNetQ => (z.1, comAndNetQEquiv z.2))
        (encProd encSimCtx comAndNetPort.query)
        (encProd encSimCtx (encSum (encProd (encFinEnum (Fin 2)) encNat)
          (encSum (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))
            (encSum (encProd (encFinEnum (Fin 2)) (encProd encNat encBits))
              (encProd (encFinEnum (Fin 2)) encNat))))) :=
      (ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.of_eq fun q => by
            cases q <;> rfl : ComputableInPolyTime comAndNetQEquiv encComAndNetQ _).comp
          (ComputableInPolyTime.snd _ _))
    exact (hAll.preprocess hMap).of_eq fun ⟨_, q⟩ => by cases q <;> rfl
  have hSub : OPPT (encProd encSimCtx (WordPort.sum hcomPartyPort hcom2BackPort).query) encOut
      fun z => wStep cap C z.1 (.inr (.inr z.2)) :=
    (IsOraclePPTOn.sumElimSnd (oppt_corruptHCom hcap C) (oppt_hcomBackdoor hcap C)).of_eq
      fun ⟨_, q⟩ => by cases q <;> rfl
  have hFull : OPPT (encProd encSimCtx comAndFullNetPort.query) encOut fun z =>
      wStep cap C z.1 (.inr z.2) :=
    (IsOraclePPTOn.sumElimSnd hNet hSub).of_eq fun ⟨_, q⟩ => by cases q <;> rfl
  have hInl : OPPT (encProd encSimCtx hcomAndPartyPort.query) encOut fun z =>
      wStep cap C z.1 (.inl z.2) := comAndIdealNetPort.lowerWith_pure (by realize_ppt)
  exact (IsOraclePPTOn.sumElimSnd hInl hFull).of_eq fun ⟨_, q⟩ => by cases q <;> rfl

/-- One activation of `comAndSimWord cap`, lowered over `comAndIdealNetPort` and decoding its
query and state through `comAndRealNetPort` and `comAndSimWordStateDecoder`, is uniform strict
oracle PPT. -/
theorem ComAndWordInternal.isOraclePPTOn_comAndSimWord_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) fun x =>
      wordHandle (comAndSimWord cap) (WordInterface.net comAndIdealNetPort)
        (WordInterface.net comAndRealNetPort)
        (fun _ _ => WordCodec.ofDecoder comAndSimWordStateDecoder) x.1 x.2.1 x.2.2 := by
  let eX := encHandlerCall encP (encFinite Unit) encBits
  have hC : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.corrupted)
      eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall encP
    realize_ppt
  have harg : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      (SimCtx.mk x.1 (comAndSimWordStateDecoder.decode x.2.2),
        comAndRealNetPort.queryDecoder.decode x.2.1.2))
      eX (encProd encSimCtx comAndRealNetPort.query) := by
    unfold eX encHandlerCall encP
    realize_ppt
  exact ((IsOraclePPTOn.finite_cases hC fun C => (oppt_comAndSimWord_step hcap C).preprocess
    harg).map ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).congr
      fun _ _ _ _ => rfl

end Cslib.Crypto.Protocols.UC

end
