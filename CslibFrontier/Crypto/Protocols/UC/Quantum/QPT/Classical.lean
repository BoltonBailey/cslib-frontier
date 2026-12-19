/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Lifting strict-PPT certificates to quantum machines

The classical lift `QMachine.ofMachine` preserves strict polynomial time when imports lend
no wires and the number of wires lent to each exported call is uniformly computable in
polynomial time, in unary, from the parameter and the request. The lift keeps the word
interfaces, state encoding and additive growth bound.
The lifted machine has no register and ignores the wires it is lent. Its lowered activation is the
classical lowered activation with every word call `(c, w)` sent on the channel `.inr c` with the
request word paired with the empty list of lent positions (`qLiftQuery`).

## Main definitions

* `qLiftQuery`: a classical word call as a call over the device channels, lending nothing.

## Main results

* `qLowerWith_simulate_liftC`, `qWordHandle_ofMachine`: the lowered lift is the classical
  lowering, relabelled by `qLiftQuery`.
* `PPTCertificate.toQ`, `Machine.IsPPTFamily.toQ`: a strict-PPT certificate lifts to a strict-QPT
  certificate with the same state codec.
* `Protocol.IsPPT.toQ`, `Adversary.IsPPT.toQ`, `Environment.IsPPT.toQ`,
  `IdealFunctionality.IsPPT.toQ`: the same for the lifts `Protocol.toQ`, `ExecAdversary.toQ`,
  `Environment.toQ`, `IdealFunctionality.toQ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- A classical word call `(c, w)` as a call over the device channels: the channel `.inr c`, the
request word paired with the empty list of lent positions, and the reply truncated to `limit` bits
(the truncation of `qLowerQuery`). -/
@[expose]
noncomputable def qLiftQuery {Ch : Type} (limit : ℕ) (call : Ch × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  List.take limit <$>
    ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
      (.inr call.1, encProd encBits (encList encUnary) (call.2, []))

/-- Lending from an empty type lends no positions. -/
private theorem lentPositions_of_isEmpty {V L : Type} [IsEmpty L] (pos : WirePos V) {k : ℕ}
    (lend : L ≃ Fin k) (e : L ↪ V) : lentPositions pos lend e = [] :=
  List.eq_nil_of_length_eq_zero <| by
    rw [length_lentPositions]
    exact Nat.eq_zero_of_not_pos fun h => isEmptyElim (lend.symm ⟨0, h⟩)

/-- **Lowering a lifted classical program** is lowering the classical program and sending each word
call through `qLiftQuery`. -/
theorem qLowerWith_simulate_liftC {ιI V α : Type} {LI I : ιI → Type} [∀ i, IsEmpty (LI i)]
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos : WirePos V) (limit : ℕ) (program : ProbOracleComp I α) :
    qLowerWith iI lend pos limit (ProbOracleComp.simulate (liftC (V := V) (L := LI)) program) =
      ProbOracleComp.simulate (qLiftQuery limit) (ProbOracleComp.lowerWith iI limit program) := by
  simp only [qLowerWith, ProbOracleComp.lowerWith, ProbOracleComp.simulate_simulate]
  congr 1
  funext i
  simp only [liftC, ProbOracleComp.simulate_query, qLowerQuery, WordInterface.lowerQuery,
    ProbOracleComp.simulate_map, qLiftQuery, lentPositions_of_isEmpty, Functor.map_map,
    List.take_take, min_self]

/-- A lifted classical program applies no unitary. -/
private theorem queriesSatisfy_simulate_liftC {ιI V α : Type} {LI I : ιI → Type}
    [∀ i, IsEmpty (LI i)]
    (program : ProbOracleComp I α) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (liftC (V := V) (L := LI)) program) :=
  ProbOracleComp.queriesSatisfy_simulate
    (handler := liftC (V := V) (L := LI) (Q := I))
    (fun _ => ProbOracleComp.QueriesSatisfy.query trivial) program

/-- One relabelled word call is strict oracle PPT, for a polynomial-time reply limit. -/
private theorem isOraclePPTOn_qLiftQuery {α Ch : Type} [DecidableEq Ch] [Finite Ch]
    {input : α ↪ List Bool} {limit : α → ℕ} (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn (encStatelessHandlerCall input (encFinite Ch)) encBits
      (fun pair => qLiftQuery (limit pair.1) pair.2) := by
  unfold encStatelessHandlerCall
  exact IsOraclePPTOn.query_take_with
    ((ComputableInPolyTime.of_finite (fun c : Ch => (Sum.inr c : DeviceOperation ⊕ Ch))
      (encIn := encFinite Ch) (encOut := encFinite _)).comp (by realize_ppt))
    ((ComputableInPolyTime.of_eq (encIn := encProd encBits (encList encUnary))
      (encOut := encBits) fun _ => rfl).comp
      (g := fun pair : α × (Ch × List Bool) => (pair.2.2, ([] : List ℕ))) (by realize_ppt))
    (hlimit.comp (by realize_ppt))

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

/-- **The lifted word activation is the classical one, relabelled**: lowering the lift of a
classical machine sends each classical word call through `qLiftQuery`. -/
theorem qWordHandle_ofMachine (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) {LI : ℕ → ιI → Type}
    [∀ κ i, IsEmpty (LI κ i)] {cardI : ℕ → ιI → ℕ} (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    {LE : ℕ → ιE → Type} {cardE : ℕ → ιE → ℕ} (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q))
    (codec : StateCodec M) (p : PPTParam n) (request : iE.Channel × List Bool)
    (state : List Bool) :
    qWordHandle (O := fun _ => Empty) (fun κ C => QMachine.ofMachine (LI κ) (LE κ) (M κ C)) iI iE
        lendI lendE (fun _ => Function.Embedding.ofIsEmpty) codec p request state =
      ProbOracleComp.simulate (qLiftQuery p.replyBound)
        (wordHandle M iI iE codec p request state) := by
  simp only [qWordHandle, wordHandle, ProbOracleComp.simulate_map]
  congr 1
  exact qLowerWith_simulate_liftC _ _ _ _ _

/-- Lift a strict-PPT machine certificate while preserving its state codec. The lifted machine
has no register, imports classical ports, and ignores any wires lent to it. -/
noncomputable def _root_.Cslib.Crypto.Protocols.UC.PPTCertificate.toQ
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) {LI : ℕ → ιI → Type} [∀ κ i, IsEmpty (LI κ i)]
    {cardI : ℕ → ιI → ℕ} (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    {LE : ℕ → ιE → Type} {cardE : ℕ → ιE → ℕ} (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q))
    (hcard : HasLendCard n (.const iE) cardE) :
    QPTCertificate (O := fun _ => Empty)
      (fun κ C => QMachine.ofMachine (LI κ) (LE κ) (M κ C)) iI iE lendI lendE where
  codec := cert.codec
  own := fun _ => Function.Embedding.ofIsEmpty
  init := cert.init
  handle :=
    (IsOraclePPTOn.isOraclePPTOn_simulate (operationEncoding := encFinite iI.Channel)
      (handler := fun a call => qLiftQuery a.1.replyBound call)
      cert.handle (prepare := id) (by realize_ppt)
      (isOraclePPTOn_qLiftQuery
        (limit := fun a : PPTParam n × (iE.Channel × List Bool) × List Bool => a.1.replyBound)
        (by realize_ppt))).of_eq fun x =>
      (qWordHandle_ofMachine M iI iE lendI lendE cert.codec x.1 x.2.1 x.2.2).symm
  normalize := cert.normalize
  lendCard := hcard
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p request s result hresult := by
    rw [qWordHandleDep, qWordHandle_ofMachine] at hresult
    exact cert.preserve p request s result (ProbOracleComp.support_simulate_subset _ _ hresult)
  elementary := fun κ C q s => queriesSatisfy_simulate_liftC _

/-- The classical lift preserves the original state encoding. -/
theorem _root_.Cslib.Crypto.Protocols.UC.PPTCertificate.toQ_codec
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) {LI : ℕ → ιI → Type} [∀ κ i, IsEmpty (LI κ i)]
    {cardI : ℕ → ιI → ℕ} (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    {LE : ℕ → ιE → Type} {cardE : ℕ → ιE → ℕ} (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q))
    (hcard : HasLendCard n (.const iE) cardE) :
    (cert.toQ lendI lendE hcard).codec = cert.codec := by
  simp only [PPTCertificate.toQ]

/-- A uniform strict-PPT family lifts to a strict-QPT family when the exported lending
cardinalities have a uniform polynomial-time calculation. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.toQ
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (h : Machine.IsPPTFamily M iI iE) {LI : ℕ → ιI → Type} [∀ κ i, IsEmpty (LI κ i)]
    {cardI : ℕ → ιI → ℕ} (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    {LE : ℕ → ιE → Type} {cardE : ℕ → ιE → ℕ} (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q))
    (hcard : HasLendCard n (.const iE) cardE) :
    QMachine.IsQPTFamily (O := fun _ => Empty)
      (fun κ C => QMachine.ofMachine (LI κ) (LE κ) (M κ C)) iI iE lendI lendE :=
  let ⟨cert⟩ := h
  ⟨cert.toQ lendI lendE hcard⟩

/-! ### Protocols, adversaries, environments and ideal functionalities -/

section Participants

variable {In Out NetQ NetR AdvQ AdvR : Type}

/-- Library infrastructure (no cited result): a strict-PPT protocol lifted by `Protocol.toQ` is
strict QPT, for every lending order whose cardinality is polynomial-time computable. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Protocol.IsPPT.toQ {π : Protocol n In Out NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (h : π.IsPPT party netPort) {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardN : ℕ → NetQ → ℕ} (lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q))
    (hcard : HasLendCard n (.const (WordInterface.protocol party netPort))
      (fun κ => Sum.elim (cardP κ) (cardN κ))) :
    (π.toQ (LP := LP) (LN := LN)).IsQPT party netPort lendP lendN :=
  Machine.IsPPTFamily.toQ h (LI := fun _ (_ : Empty) => Empty) (cardI := fun _ _ => 0)
    (fun _ e => e.elim) (LE := fun κ => Sum.elim (LP κ) (LN κ))
    (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
    (DepWordInterface.lendSum (ιL := fun _ => Fin n × In) (ιR := fun _ => NetQ) lendP lendN) hcard

/-- Library infrastructure (no cited result): a strict-PPT execution adversary lifted by
`ExecAdversary.toQ` is strict QPT, for every lending order on its port whose cardinality is
polynomial-time computable. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Adversary.IsPPT.toQ
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {netPort : WordPort (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)} {adv : WordPort AdvQ AdvR}
    (h : Adversary.IsPPT A netPort adv) {LAdv : ℕ → AdvQ → Type}
    {cardI : ℕ → RoutedNetQ n In NetQ → ℕ}
    (lendI : ∀ κ i, Sum.elim (fun _ : Fin n × In => Empty) (fun _ : NetQ => Empty) i ≃
      Fin (cardI κ i))
    {cardA : ℕ → AdvQ → ℕ} (lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a))
    (hcard : HasLendCard n (.const (WordInterface.net adv)) cardA) :
    (A.toQ (LAdv := LAdv)).IsQPT (WordInterface.net netPort) adv lendI lendA :=
  Machine.IsPPTFamily.toQ h
    (LI := fun _ => Sum.elim (fun _ : Fin n × In => Empty) (fun _ : NetQ => Empty)) lendI
    lendA hcard

/-- Library infrastructure (no cited result): a strict-PPT environment lifted by
`Environment.toQ` is strict QPT over the execution interface, for every lending order (its
lending types are empty). -/
theorem _root_.Cslib.Crypto.Protocols.UC.Environment.IsPPT.toQ
    {Z : Environment n In Out AdvQ AdvR} {party : WordPort (Fin n × In) (Option Out)}
    {adv : WordPort AdvQ AdvR} (h : Z.IsPPT party adv)
    {cardS : ℕ → (Fin n × In) ⊕ AdvQ → ℕ}
    (lendS : ∀ κ s, Sum.elim (fun _ : Fin n × In => Empty) (fun _ : AdvQ => Empty) s ≃
      Fin (cardS κ s)) :
    Z.toQ.IsQPT (WordInterface.exec party adv) lendS := by
  exact ⟨fun _ => (Function.Embedding.ofIsEmpty : WirePos Empty),
    (IsOraclePPTOn.isOraclePPTOn_simulate
      (operationEncoding := encFinite (WordInterface.exec party adv).Channel)
      (handler := fun (e : EnvParam) call => qLiftQuery e.replyBound call)
      h (prepare := id) (by realize_ppt)
      (isOraclePPTOn_qLiftQuery (limit := fun e : EnvParam => e.replyBound)
        (by realize_ppt))).of_eq fun _ => (qLowerWith_simulate_liftC _ _ _ _ _).symm,
    fun κ z => queriesSatisfy_simulate_liftC (V := Empty)
      (LI := fun s => Sum.elim (fun _ : Fin n × In => Empty) (fun _ : AdvQ => Empty) s) (Z κ z),
    fun _ _ => rfl⟩

/-- `qWordStep` of a classical step run as a private sample is the classical `wordStep`,
sampled. -/
theorem QIdealFunctionality.qWordStep_sample {Q R S : Type} (port : WordPort Q R)
    (codec : WordCodec S) {L : Q → Type} {card : Q → ℕ} (lend : ∀ q, L q ≃ Fin (card q))
    (step : Q → StateT S ProbComp R) (p : List Bool × List Bool) :
    QIdealFunctionality.qWordStep port codec lend
        (fun q s => ProbOracleComp.sample ((step q).run s)) p =
      ProbOracleComp.sample (IdealFunctionality.wordStep port codec step p) := by
  simp only [QIdealFunctionality.qWordStep, IdealFunctionality.wordStep, StateT.run,
    ProbOracleComp.simulate_sample, qLowerWith_sample, ProbOracleComp.sample_map]

private theorem isOraclePPTOn_qWordStep_sample {Q R S : Type} (port : WordPort Q R)
    (codec : WordCodec S) {L : ℕ → Q → Type} {card : ℕ → Q → ℕ}
    (lend : ∀ κ q, L κ q ≃ Fin (card κ q)) (step : Q → StateT S ProbComp R)
    (h : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port codec step)) :
    IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits)
      (fun x : ℕ × List Bool × List Bool =>
        QIdealFunctionality.qWordStep port codec (lend x.1)
          (fun q s => ProbOracleComp.sample ((step q).run s)) x.2) := by
  simp only [QIdealFunctionality.qWordStep_sample]
  exact (h.preprocess (ComputableInPolyTime.snd encUnary (encProd encBits encBits))).isOraclePPTOn

/-- Library infrastructure (no cited result): a strict-PPT ideal functionality lifted by
`IdealFunctionality.toQ` is strict QPT, for every lending order whose cardinality is
polynomial-time computable. -/
theorem _root_.Cslib.Crypto.Protocols.UC.IdealFunctionality.IsPPT.toQ {BackQ BackR : Type}
    {F : IdealFunctionality n In Out BackQ BackR} {party : WordPort (Fin n × In) (Option Out)}
    {back : WordPort BackQ BackR} (h : F.IsPPT party back) {LP : ℕ → Fin n × In → Type}
    {LB : ℕ → BackQ → Type} {cardP : ℕ → Fin n × In → ℕ}
    (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)) {cardB : ℕ → BackQ → ℕ}
    (lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q))
    (hcardP : ComputableInPolyTime
      (fun x : ℕ × List Bool => cardP x.1 (party.queryDecoder.decode x.2))
      (encProd encUnary encBits) encUnary)
    (hcardB : ComputableInPolyTime
      (fun x : ℕ × List Bool => cardB x.1 (back.queryDecoder.decode x.2))
      (encProd encUnary encBits) encUnary) :
    (F.toQ (LP := LP) (LB := LB)).IsQPT party back lendP lendB :=
  let ⟨cert⟩ := h
  ⟨{
    stateCodec := cert.stateCodec
    init := cert.init
    onInput := isOraclePPTOn_qWordStep_sample party cert.stateCodec lendP
      (fun q => F.onInput q.1 q.2) cert.onInput
    onBackdoor := isOraclePPTOn_qWordStep_sample back cert.stateCodec lendB
      F.onBackdoor cert.onBackdoor
    normalize := cert.normalize
    lendCard_onInput := hcardP
    lendCard_onBackdoor := hcardB
    growth := fun _ w => cert.growth w
    growth_poly :=
      cert.growth_poly.comp (ComputableInPolyTime.snd encUnary encBits).polyBounded_length
    preserve_onInput := fun _ req s result hr => by
      simp only [IdealFunctionality.toQ, StateT.run, ProbOracleComp.support_sample] at hr
      exact cert.preserve_onInput req s result hr
    preserve_onBackdoor := fun _ req s result hr => by
      simp only [IdealFunctionality.toQ, StateT.run, ProbOracleComp.support_sample] at hr
      exact cert.preserve_onBackdoor req s result hr
    elementary_onInput := fun _ _ _ _ => by
      simp only [IdealFunctionality.toQ, StateT.run, ProbOracleComp.simulate_sample]
      exact ProbOracleComp.QueriesSatisfy.sample _
    elementary_onBackdoor := fun _ _ _ => by
      simp only [IdealFunctionality.toQ, StateT.run, ProbOracleComp.simulate_sample]
      exact ProbOracleComp.QueriesSatisfy.sample _ }⟩

end Participants

end Cslib.Crypto.Protocols.UC.Quantum
