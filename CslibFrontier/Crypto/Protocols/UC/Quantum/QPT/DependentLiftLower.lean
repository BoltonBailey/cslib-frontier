/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Combinators
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Relocation
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering right-hand imports in a dependent machine

## Main definitions

* `DepLift.importWord` forwards device requests and relabels imported requests, retaining
  the caller's reply caps.

## Main results

* `DepLift.lower_liftImports` commutes typed import lifting with word substitution.
* `DepLift.importWord_ppt` certifies the word substitution.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.DepLift

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

section Word

variable {CT CR : Type}

/-- Forward device requests to the unchanged register and map each imported
channel to its new tag. Retain the caller's reply cap. -/
@[expose] def importWord (inj : CR → CT) (cap : ℕ) :
    (DeviceOperation ⊕ CR) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ CT) (List Bool)
  | (.inl d, w) => List.take 1 <$> remapQuery id (.inl d, w)
  | (.inr r, w) => List.take cap <$> ProbOracleComp.query (.inr (inj r), w)

/-- Forwarding and reply truncation take uniform strict oracle polynomial time. -/
theorem importWord_ppt [Finite CT] [Finite CR] [DecidableEq CT]
    (inj : CR → CT) {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ CT)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ CR)) encBits)) encBits
      (fun x => importWord inj (cap x.1) x.2) := by
  classical
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ CR)) encBits)
  let Input := α × ((DeviceOperation ⊕ CR) × List Bool)
  have hw : ComputableInPolyTime (fun x : Input => x.2.2) enc encBits := by
    unfold enc Input
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ CR)) (tag := fun x : Input => x.2.1)
    (branch := fun ch (x : Input) => importWord inj (cap x.1) (ch, x.2.2))
    (by unfold enc Input; realize_ppt) ?_
  rintro (d | r)
  · have hreq : ComputableInPolyTime (fun x : Input => remapWord (Ch := CT) id (.inl d, x.2.2))
        enc encBits :=
      (computable_remapWord (α := Input) (Ch := CT) (φ := fun _ => id)
        (ComputableInPolyTime.snd enc encUnary)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ CT)).prod hw))
    simpa only [importWord, remapQuery] using
      IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ CT)
        hreq (ComputableInPolyTime.const 1)
  · exact IsOraclePPTOn.query_take (Sum.inr (inj r) : DeviceOperation ⊕ CT) hw
      (hcap.comp (ComputableInPolyTime.fst _ _))

end Word

section Typed

open scoped Cslib.OracleSpec

variable {ιL ιR V α : Type} {L LL : ιL → Type} {R LR : ιR → Type}
  {iL : WordInterface L} {iR : WordInterface R}
  {cardL : ιL → ℕ} {cardR : ιR → ℕ}
  (lendL : ∀ q, LL q ≃ Fin (cardL q)) (lendR : ∀ q, LR q ≃ Fin (cardR q))

/-- Lowering the typed right injection agrees with relabelling the lowered word requests. -/
theorem lower_liftImports (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V LR R) α) :
    qLowerWith (iL.sum iR) (lendSum (fun _ => lendL) (fun _ => lendR) 0) pos cap
        (ProbOracleComp.simulate (liftImports LL L) prog) =
      ProbOracleComp.simulate (importWord Sum.inr cap)
        (qLowerWith iR lendR pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r, e⟩
  · simp only [liftImports, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap
      (importWord (Sum.inr : iR.Channel → iL.Channel ⊕ iR.Channel) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftImports, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, importWord, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change iR.decodeReply r (w.take cap) = iR.decodeReply r ((w.take cap).take cap)
    rw [List.take_take, min_self]

/-- Lowering the pass-through branch of `QMachine.liftRight` sends one word query on the left
channel carrying the lent wire positions and leaves the private state unchanged. -/
theorem qLowerWith_liftRight_handle_inl {O ιE : Type} {LE E : ιE → Type}
    (M : QMachine O LR R LE E) (l : ιL)
    (pos : WirePos (O ⊕ Sum.elim LL LE (.inl l))) (cap : ℕ) (s : (M.liftRight LL L).State) :
    qLowerWith (iL.sum iR) (fun q => Sum.rec
          (motive := fun q => Sum.elim LL LR q ≃ Fin (Sum.elim cardL cardR q)) lendL lendR q)
        pos cap (((M.liftRight LL L).handle (.inl l)).run s) =
      (fun a : L l => (a, s)) <$> (iL.decodeReply l <$> (List.take cap <$>
        ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel)) × List Bool => List Bool)
          (.inr (.inl (iL.channel l)),
            encProd encBits (encList encUnary)
              (iL.request l, lentPositions (L := LL l) pos (lendL l) Function.Embedding.inr)))) :=
  (congrArg (qLowerWith (iL.sum iR) (lendSum (fun _ => lendL) (fun _ => lendR) 0) pos cap)
    (QMachine.liftRight_handle_inl LL L M l s)).trans
    ((qLowerWith_map (iL.sum iR) (lendSum (fun _ => lendL) (fun _ => lendR) 0) pos cap _ _).trans
      (congrArg ((fun a => (a, s)) <$> ·)
        (qLowerWith_query_inr (iL.sum iR) (lendSum (fun _ => lendL) (fun _ => lendR) 0) pos cap
          (.inl l) Function.Embedding.inr)))

/-- Lowering the original branch of `QMachine.liftRight` relabels the original lowered activation
through `importWord Sum.inr`. -/
theorem qLowerWith_liftRight_handle_inr {O ιE : Type} {LE E : ιE → Type}
    (M : QMachine O LR R LE E) (e : ιE)
    (pos : WirePos (O ⊕ Sum.elim LL LE (.inr e))) (cap : ℕ) (s : (M.liftRight LL L).State) :
    qLowerWith (iL.sum iR) (fun q => Sum.rec
          (motive := fun q => Sum.elim LL LR q ≃ Fin (Sum.elim cardL cardR q)) lendL lendR q)
        pos cap (((M.liftRight LL L).handle (.inr e)).run s) =
      ProbOracleComp.simulate (importWord Sum.inr cap)
        (qLowerWith iR lendR pos cap ((M.handle e).run s)) :=
  lower_liftImports lendL lendR pos cap ((M.handle e).run s)

end Typed
end Cslib.Crypto.Protocols.UC.Quantum.DepLift
end
