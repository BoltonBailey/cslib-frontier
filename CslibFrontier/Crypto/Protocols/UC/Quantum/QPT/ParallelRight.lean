/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelBase
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Strict quantum PPT for dependent port forwarding

A closed backend has no import channels. Consequently the extra empty summand in
`DepQPTCertificate.liftRight` can be removed by renaming, with exactly the same request
normalization, reply bound, lending order, state codec and growth allowance.

## Main definitions

`DepQPTCertificate.keepRight` certifies a closed backend serving a security-dependent right port
while forwarding the left port. The forwarded port needs uniform polynomial-time request and
reply normalization and a polynomial-time unary count of the lent wires for each request.

## Main results

`QMachine.IsDepQPTFamily.keepRight` preserves strict QPT on growing ports. The forwarding
branch charges the reply prefix to the activation's unary reply limit.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open FullParallel DepLift
open Cslib.Quantum Cslib.Probability
open QMachine.Parallel (Closed keepRight)

variable {n : ℕ} {OB : ℕ → Type} {ιA ιB : ℕ → Type} {LA : ∀ κ, ιA κ → Type} {LB : ∀ κ, ιB κ → Type}
  {EA : ∀ κ, ιA κ → Type} {EB : ∀ κ, ιB κ → Type}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)}
  {iA : DepWordInterface EA} {iB : DepWordInterface EB}
  {ca : ∀ κ, ιA κ → ℕ} {cb : ∀ κ, ιB κ → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

private abbrev rightMachine (B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)) :=
  fun κ C => keepRight (B κ C) (LA κ) (EA κ)

private def dropEmpty {Ch : Type} :
    DeviceOperation ⊕ (Ch ⊕ WordInterface.empty.Channel) → DeviceOperation ⊕ Ch :=
  Sum.map id (Sum.elim id Empty.elim)

private theorem rename_closed {Ch α : Type}
    (p : FunctionOracleComp (DeviceOperation ⊕ WordInterface.empty.Channel) α) :
    ProbOracleComp.simulate (renameQuery (addChannels (Ch := Ch))) p =
      ProbOracleComp.simulate (renameQuery dropEmpty)
        (ProbOracleComp.simulate (renameQuery addChannels) p) := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) ?_
  funext q
  rcases q with ⟨d | e, w⟩
  · rw [renameQuery, renameQuery, ProbOracleComp.simulate_query]
    rfl
  · exact e.elim

private theorem keptStep_eq
    (b : DepQPTCertificate B (.const WordInterface.empty) iB
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lb)
    (p : PPTParam n) (req : (iA.sum iB).Channel × List Bool) (st : List Bool) :
    qWordHandleDep (rightMachine (LA := LA) (EA := EA) B) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb) b.own b.codec p req st =
      ProbOracleComp.simulate (renameQuery dropEmpty) (liftedStep b iA la p req st) := by
  let k := p.secParam
  let codec := b.codec k p.corrupted
  let port := iA.atParam k
  let more := port.sum WordInterface.empty
  let lends := DepWordInterface.lendSum la (fun _ (e : Empty) => (e.elim : Empty ≃ Fin 0)) k
  rcases req with ⟨ch | ch, w⟩
  · rfl
  · let q := iB.decodeQuery k ch w
    let pos := WirePos.frame (b.own k) (cb k q) (lb k q)
    let prog := ((B k p.corrupted).handle q).run (codec.decode st)
    let out (r : EB k q × (B k p.corrupted).State) := (iB.reply k q r.1, codec.enc r.2)
    let f := Function.Embedding.refl (OB k ⊕ LB k q)
    have hl : liftImports (LR := fun _ : Empty => Empty) (R := OracleSpec.empty)
        (V := OB k ⊕ LB k q) (LA k) (EA k) =
        deviceAt (L := Sum.elim (LA k) (fun _ : Empty => Empty))
          (E := EA k ⊕ₒ OracleSpec.empty) f := by
      funext r
      rcases r with ⟨_, _, _⟩ | ⟨i, _⟩
      · rfl
      · exact i.elim
    change out <$> qLowerWith port (la k) pos p.replyBound
      (ProbOracleComp.simulate (deviceAt f) prog) = ProbOracleComp.simulate (renameQuery dropEmpty)
        (out <$> qLowerWith more lends pos p.replyBound
          (ProbOracleComp.simulate (liftImports (LA k) (EA k)) prog))
    rw [hl, qLowerWith_deviceAt, qLowerWith_deviceAt]
    exact (congrArg (out <$> ·) (rename_closed _)).trans
      (ProbOracleComp.simulate_map (renameQuery dropEmpty) out _).symm

/-- A closed strict QPT backend can serve the right summand while forwarding the left summand.
The lifted certificate accounts for normalized requests and bounded replies. -/
def DepQPTCertificate.keepRight
    (b : DepQPTCertificate B (.const WordInterface.empty) iB
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lb)
    (hn : iA.UniformNormalization) (hcardA : HasLendCard n iA ca) :
    DepQPTCertificate (fun κ C => keepRight (B κ C) (LA κ) (EA κ)) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb) where
  codec := b.codec
  own := b.own
  init := b.init
  normalize := b.normalize
  lendCard := hcardA.sum b.lendCard
  growth := b.growth
  growth_poly := b.growth_poly
  handle :=
    (renameQuery_ppt (b.liftRight iA la hn hcardA).handle dropEmpty).of_eq fun x =>
      (keptStep_eq b x.1 x.2.1 x.2.2).symm
  preserve p req s out hout := by
    rw [keptStep_eq] at hout
    exact (b.liftRight iA la hn hcardA).preserve p req s out
      (ProbOracleComp.support_simulate_subset _ _ hout)
  elementary κ C q s := by
    rcases q with q | q
    · change OracleComp.QueriesSatisfy IsElementaryReq
        ((StateT.lift (ProbOracleComp.query _)).run s)
      rw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    · exact elementary_deviceAt _ _ (b.elementary κ C q s)

/-- Forwarding the left port in its lending order preserves strict QPT on growing ports. -/
theorem QMachine.IsDepQPTFamily.keepRight
    (hb : QMachine.IsDepQPTFamily B (.const WordInterface.empty) iB
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lb)
    (hn : iA.UniformNormalization) (hcardA : HasLendCard n iA ca) :
    QMachine.IsDepQPTFamily (fun κ C => keepRight (B κ C) (LA κ) (EA κ)) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb) :=
  let ⟨b⟩ := hb
  ⟨b.keepRight hn hcardA⟩

end Cslib.Crypto.Protocols.UC.Quantum
