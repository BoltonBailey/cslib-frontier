/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Relocation
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Semantics of linking lowered quantum machines

A caller lends wires to a machine one call at a time. The word interpreter has to translate
each activation's local wire addresses to the linked layout. It must also return enough bits
for the caller to decode the machine's reply.

`runWith_qLinkHandleWith_of_repliesFit` gives the joint law of the output, encoded machine
state and external oracle state for this interpreter. It agrees with hosting the machine in
the typed program and lowering the result, provided that every reachable exported reply
fits the caller's cap. The separate cap on imported replies is the same on both sides.
Both sides use `qLowerWith`, which treats non-elementary unitaries as no-ops.

`Computational.QReplyCap.of_global` derives a polynomial-time cap for every environment
from a uniform bound on all activations. This file does not certify the cost of the link.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Reply bounds -/

section Growing

variable {n : ℕ} {O ιI ιS : ℕ → Type} {LI I : (κ : ℕ) → ιI κ → Type}
  {L S : (κ : ℕ) → ιS κ → Type} {cardI : (κ : ℕ) → ιI κ → ℕ}

/-- Every supported reply at the given parameters fits the caller's cap, uniformly
over its request, state and wire placement. -/
abbrev QMachine.SupportedRepliesFit
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S)
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    (p : PPTParam n) (cap : ℕ) : Prop :=
  ∀ (q : ιS p.secParam) (pos : WirePos (O p.secParam ⊕ L p.secParam q))
      (s : (M p.secParam p.corrupted).State),
      ∀ x ∈ OracleComp.support
          (qLowerWith (iI.atParam p.secParam) (lendI p.secParam) pos p.replyBound
            (((M p.secParam p.corrupted).handle q).run s)),
        (iS.reply p.secParam q x.1).length ≤ cap

/-- A single polynomial in the encoded parameter bounds the length of every exported reply
across the family. It is independent of the request, wire placement and starting state. -/
@[expose]
def QMachine.IsDepReplyBounded
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S)
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) : Prop :=
  ∃ bound : PPTParam n → ℕ,
    PolyBounded (fun p => (encPPTParam n p).length) bound ∧
    ∀ p, QMachine.SupportedRepliesFit M iI iS lendI p (bound p)

/-- A uniform polynomial reply bound yields a polynomial-time cap in unary. -/
theorem QMachine.IsDepReplyBounded.exists_computable_cap
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
    {iI : DepWordInterface I} {iS : DepWordInterface S}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} (h : QMachine.IsDepReplyBounded M iI iS lendI) :
    ∃ cap : PPTParam n → ℕ, ComputableInPolyTime cap (encPPTParam n) encUnary ∧
      ∀ p, QMachine.SupportedRepliesFit M iI iS lendI p (cap p) := by
  obtain ⟨bound, hpoly, fits⟩ := h
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  refine ⟨fun p => c * ((encPPTParam n p).length + 1) ^ d, by realize_ppt, ?_⟩
  exact fun p q pos s x hx => (fits p q pos s x hx).trans (hcd p)

end Growing

section ReplyBounds

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- As `Machine.IsReplyBounded`: every encoded reply that `M` exports, in any activation from any
state, lowered at any word positions of its wires, with imported replies read up to
`p.replyBound` bits, has length at most a polynomial in `(encPPTParam n p).length` alone. -/
abbrev QMachine.IsReplyBounded
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) : Prop :=
  QMachine.IsDepReplyBounded (I := fun _ => I) (S := fun _ => E) M
    (.const iI) (.const iE) lendI

end ReplyBounds

/-! ### Replies along an execution -/

section Fit

variable {O WZ : Type} {ιI ιE α : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- As `RepliesFitOn`: every exported word that the machine `m` actually returns fits the cap `L`
along the typed caller program, run in the linked layout `pos` (the caller's wires `WZ` and the
machine's register `O`). The caller's device calls run, lowered at `pos`, against the word oracle
of the device and imported channels; a call of `q` lending `e` runs `m`'s activation lowered at
`(resolve e).trans pos`, the positions of its wires in the linked register. The oracle and its state
are shared by the caller, the handler and the continuation. -/
inductive QRepliesFitOn (m : QMachine O LI I LE E) (iI : WordInterface I) (iE : WordInterface E)
    {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i)) (pos : WirePos (WZ ⊕ O)) (b L : ℕ)
    {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool)) :
    ProbOracleComp (QPorts WZ LE E) α → m.State → State → Prop where
  | pure (a : α) (s0 : m.State) (s : State) :
      QRepliesFitOn m iI iE lendI pos b L oracle (PFunctor.FreeM.pure a) s0 s
  | coin {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp (QPorts WZ LE E) α} {s0 : m.State}
      {s : State} (next : ∀ a, QRepliesFitOn m iI iE lendI pos b L oracle (cont a) s0 s) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s0 s
  | device {op : QOp WZ} {cont : QDevice WZ op → ProbOracleComp (QPorts WZ LE E) α}
      {s0 : m.State} {s : State}
      (next : ∀ x ∈ (ProbOracleComp.runWith oracle
          (lowerOp (Ch := iI.Channel) pos (op.map Function.Embedding.inl)) s).support,
        QRepliesFitOn m iI iE lendI pos b L oracle (cont x.1) s0 x.2) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)))
          cont) s0 s
  | query {q : ιE} {e : LE q ↪ WZ} {cont : E q → ProbOracleComp (QPorts WZ LE E) α}
      {s0 : m.State} {s : State}
      (fits : ∀ x ∈ (ProbOracleComp.runWith oracle
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) s).support,
        let (reply, _) := x.1
        (iE.reply q reply).length ≤ L)
      (next : ∀ x ∈ (ProbOracleComp.runWith oracle
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) s).support,
        let ((reply, state), world) := x
        QRepliesFitOn m iI iE lendI pos b L oracle (cont reply) state world) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s0 s

/-- Increasing the caller's cap leaves the same typed executions covered. -/
theorem QRepliesFitOn.mono_cap {m : QMachine O LI I LE E} {iI : WordInterface I}
    {iE : WordInterface E} {cardI : ιI → ℕ} {lendI : ∀ i, LI i ≃ Fin (cardI i)}
    {pos : WirePos (WZ ⊕ O)} {b L L' : ℕ} {State : Type}
    {oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp (QPorts WZ LE E) α} {s0 : m.State} {s : State}
    (h : QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s) (larger : L ≤ L') :
    QRepliesFitOn m iI iE lendI pos b L' oracle prog s0 s := by
  induction h with
  | pure a st t => exact .pure a st t
  | coin _ ih => exact .coin ih
  | device _ ih => exact .device ih
  | query fits _ ih => exact .query (fun x hx => (fits x hx).trans larger) ih

/-- As `RepliesFitOn.of_inv`: a single-step reply-length and invariant-preservation bound, for
every call lending `e`, at the activation's linked positions. -/
theorem QRepliesFitOn.of_inv (m : QMachine O LI I LE E) (iI : WordInterface I)
    (iE : WordInterface E) {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
    (pos : WirePos (WZ ⊕ O)) (b L : ℕ) (inv : m.State → Prop)
    (step : ∀ q (e : LE q ↪ WZ) s0 (x : E q × m.State), inv s0 →
        x ∈ OracleComp.support
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L ∧ inv x.2)
    {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (QPorts WZ LE E) α) (s0 : m.State) (h0 : inv s0) (s : State) :
    QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind q cont ih =>
    rcases q with k | op | ⟨q, e⟩
    · exact .coin fun a => ih a s0 h0 s
    · exact .device fun x _ => ih x.1 s0 h0 x.2
    · exact .query
        (fun x hx => (step q e s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 x.1.2
          (step q e s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

/-- A bound on every activation covers all reachable replies of every program. -/
theorem QRepliesFitOn.of_global (m : QMachine O LI I LE E) (iI : WordInterface I)
    (iE : WordInterface E) {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
    (pos : WirePos (WZ ⊕ O)) (b L : ℕ) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (bound : ∀ q (e : LE q ↪ WZ) s0 (x : E q × m.State),
        x ∈ OracleComp.support
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L)
    (prog : ProbOracleComp (QPorts WZ LE E) α) (s0 : m.State) (s : State) :
    QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s :=
  QRepliesFitOn.of_inv m iI iE lendI pos b L (fun _ => True)
    (fun q e st x _ hx => ⟨bound q e st x hx, trivial⟩) oracle prog s0 trivial s

end Fit

/-! ### Lowering laws used by the link -/

section LowerLaws

/-- Lowering an operation on renamed wires is lowering it at the composite positions. -/
@[qpt_simps]
theorem lowerOp_map {V V' Ch : Type} (pos : WirePos V') (f : V ↪ V') (op : QOp V) :
    lowerOp (Ch := Ch) pos (op.map f) = lowerOp (f.trans pos) op := by
  obtain ⟨k, w, U | _⟩ := op <;> rfl

/-- **Lowering a renamed program** is lowering it at the composite positions. -/
@[qpt_simps]
theorem qLowerWith_simulate_wireMap {ιI V V' α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos : WirePos V') (f : V ↪ V') (limit : ℕ) (program : ProbOracleComp (QPorts V LI I) α) :
    qLowerWith iI lend pos limit (ProbOracleComp.simulate (wireMap f) program) =
      qLowerWith iI lend (f.trans pos) limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · rw [wireMap_inl, ProbOracleComp.simulate_query]
    exact lowerOp_map pos f op
  · rw [wireMap_inr, ProbOracleComp.simulate_query]
    rfl

/-- Measure requests are device requests. -/
private theorem queriesSatisfy_measureBits {Ch : Type} :
    ∀ (k : ℕ) (p : Fin k → ℕ), OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w))
      (measureBits (Ch := Ch) k p)
  | 0, _ => OracleComp.QueriesSatisfy.pure _
  | k + 1, p => by
    simp only [measureBits]
    refine OracleComp.QueriesSatisfy.bind ?_ fun b => ?_
    · simp only [DeviceProgram.requestBit, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query fun c w' h => by cases h
    · exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_measureBits k _) fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- A lowered device operation makes device requests only. -/
theorem queriesSatisfy_lowerOp {V Ch : Type} (pos : WirePos V) (op : QOp V) :
    OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w))
      (lowerOp (Ch := Ch) pos op) := by
  obtain ⟨k, w, U | _⟩ := op
  · simp only [lowerOp]
    split_ifs
    · simp only [DeviceProgram.gate, DeviceProgram.command, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query fun c w' h => by cases h
    · exact OracleComp.QueriesSatisfy.pure _
  · exact queriesSatisfy_measureBits _ _

/-- **A stateful word handler on a program of device requests**: when the handler answers each
device request through `g`, leaving its state untouched, it runs the program through `g`. -/
theorem run_interpret_of_deviceOnly {Ch Ch' St β : Type}
    (h : (DeviceOperation ⊕ Ch) × List Bool →
      StateT St (FunctionOracleComp (DeviceOperation ⊕ Ch')) (List Bool))
    (g : (DeviceOperation ⊕ Ch) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
    (hg : ∀ d w st, (h (.inl d, w)).run st = (fun r => (r, st)) <$> g (.inl d, w))
    (P : FunctionOracleComp (DeviceOperation ⊕ Ch) β)
    (hP : OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w)) P) (st : St) :
    (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h) P).run st =
      (fun b => (b, st)) <$> ProbOracleComp.simulate g P := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ← OracleComp.run_interpret_lift]
  congr 1
  apply OracleComp.QueriesSatisfy.interpret_congr hP
  rintro (k | ⟨d | c, w⟩) hp
  · rfl
  · funext s
    simpa only [StateT.run, OracleComp.sumHandler, StateT.lift, bind_pure_comp] using hg d w s
  · exact absurd rfl (hp c w)

end LowerLaws

/-! ### The translation layer and the link bridge -/

section Translation

/-- Position translation of a linked activation. The activation is certified in its own frame:
its `lent.length` lent wires at `0, …, lent.length - 1`, its own wire at `lent.length + p`. In the
linked register the caller's wires are at even positions (`WirePos.interleave`, left) and the
machine's at odd ones: lent position `j` goes to `2 * lent[j]`, where `lent` is the list of the
caller's positions sent with the call, and own position `lent.length + p` goes to `2 * p + 1`. -/
@[expose, scoped grind =]
def linkShift (lent : List ℕ) (p : ℕ) : ℕ :=
  if p < lent.length then 2 * lent.getD p 0 else 2 * (p - lent.length) + 1

/-- `linkShift` is computed in polynomial time, in unary. -/
theorem computable_linkShift :
    ComputableInPolyTime (fun x : List ℕ × ℕ => linkShift x.1 x.2)
      (encProd (encList encUnary) encUnary) encUnary := by
  realize_ppt [linkShift]

/-- **The translation is the position map of the link**: a wire of an activation lending `e`,
placed by its frame and translated by `linkShift` of the lent positions, is at its position in the
linked register. -/
theorem linkShift_frame {O W L : Type} {k : ℕ} (ownZ : WirePos W) (own : WirePos O)
    (lend : L ≃ Fin k) (e : L ↪ W) (v : O ⊕ L) :
    linkShift (lentPositions ownZ lend e) (WirePos.frame own k lend v) =
      WirePos.interleave ownZ own (resolve e v) := by
  rcases v with o | l <;> grind [resolve_inl, resolve_inr, Equiv.symm_apply_apply]

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- The word handler of a caller linked to `M`, as `wordHandle` serves the classical link. A device
request of the caller is sent on with its positions doubled (the caller's wires are at the even
positions of the linked register). A port call `(c, w)` is decoded into its request word and its
lent positions `lent`; `M`'s word activation (`qWordHandle`) runs, and each of its requests is sent
on with its positions translated by `linkShift lent` (the translation layer). The lent list is the
parameter of the stateless translating handler. The function `read` selects the portion of a
device reply to return. The joint-law lemma applies when `read` preserves its first bit.
Malformed payloads use the total decoders of `callDecoder`, `iE` and `codec`.
The interpretation law starts from encoded states and canonical port calls. -/
@[expose]
noncomputable def qLinkHandleWith (read : List Bool → List Bool)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) :
    (DeviceOperation ⊕ iE.Channel) × List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool)
  | (.inl d, w), state =>
      (·, state) <$> (read <$> remapQuery (Ch := iI.Channel) (2 * ·) (.inl d, w))
  | (.inr c, w), state =>
      let call := callDecoder.decode w
      ProbOracleComp.simulate (remapQuery (linkShift call.2))
        (qWordHandle M iI iE lendI lendE own codec p (c, call.1) state)

/-- One port call of a linked caller, lending `e`: `M`'s activation lowered at the positions of its
wires in the linked register. -/
theorem qLinkHandleWith_call (read : List Bool → List Bool)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) {WZ : Type} (ownZ : WirePos WZ) (q : ιE)
    (e : LE p.secParam q ↪ WZ) (s0 : (M p.secParam p.corrupted).State) :
    StateT.run (σ := List Bool) (m := FunctionOracleComp (DeviceOperation ⊕ iI.Channel))
        (qLinkHandleWith read M iI iE lendI lendE own codec p
          (.inr (iE.channel q),
            encProd encBits (encList encUnary) (iE.request q, lentPositions ownZ (lendE _ q) e)))
        ((codec p.secParam p.corrupted).enc s0) =
      (fun result => (iE.reply q result.1, (codec p.secParam p.corrupted).enc result.2)) <$>
        qLowerWith iI (lendI p.secParam) ((resolve e).trans (WirePos.interleave ownZ (own _)))
          p.replyBound (((M p.secParam p.corrupted).handle q).run s0) := by
  change ProbOracleComp.simulate _ (qWordHandle M iI iE lendI lendE own codec p
    (iE.channel q, (callDecoder.decode (encProd encBits (encList encUnary)
      (iE.request q, lentPositions ownZ (lendE _ q) e))).1) _) = _
  simp only [callDecoder.decode_enc]
  unfold qWordHandle
  generalize hq : iE.decodeQuery (iE.channel q) (iE.request q) = q'
  obtain rfl := hq.symm.trans (iE.decodeQuery_request q)
  simp only [(codec p.secParam p.corrupted).decode_enc, ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith iI (lendI p.secParam) _
    ((resolve e).trans (WirePos.interleave ownZ (own p.secParam))) _
    (fun v => (linkShift_frame ownZ (own p.secParam) (lendE p.secParam _) e v).symm)]

/-- **The link bridge**, as
`runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit`:
the caller's program lowered at `ownZ` with replies truncated to `L`, interpreted by
`qLinkHandleWith read` where `read` preserves the first bit of device replies,
has the joint law (result, encoded machine state, oracle state) of the linked program lowered at the
interleaved positions `WirePos.interleave ownZ (own κ)`, for every word oracle of the device and
imported channels, along an execution on which every reply fits `L`. -/
theorem runWith_qLinkHandleWith_of_repliesFit (read : List Bool → List Bool)
    (hread : ∀ w, (read w).take 1 = w.take 1)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (L : ℕ) {WZ α : Type} (ownZ : WirePos WZ)
    (prog : ProbOracleComp (QPorts WZ (LE p.secParam) E) α) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (s0 : (M p.secParam p.corrupted).State) (s : State)
    (hfit : QRepliesFitOn (M p.secParam p.corrupted) iI iE (lendI p.secParam)
      (WirePos.interleave ownZ (own p.secParam)) p.replyBound L oracle prog s0 s) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (qLinkHandleWith read M iI iE lendI lendE own codec p))
          (qLowerWith iE (lendE p.secParam) ownZ L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) s =
      (ProbOracleComp.runWith oracle
        (qLowerWith iI (lendI p.secParam) (WirePos.interleave ownZ (own p.secParam)) p.replyBound
          (((M p.secParam p.corrupted).host WZ).runFrom prog s0)) s).map
        (fun ((out, next), world) => ((out, (codec p.secParam p.corrupted).enc next), world)) := by
  induction hfit with
  | pure a s0 s =>
    simp [Machine.runFrom, OracleComp.interpret_pure]
  | @coin k cont s0 s _ ih =>
    have hk : PFunctor.FreeM.liftBind
        (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    rw [hk, qLowerWith_bind, qLowerWith_sample, OracleComp.run_interpret_bind,
      ProbOracleComp.run_interpret_lift_sample, Machine.runFrom_bind, Machine.runFrom_sample]
    simp only [bind_map_left, qLowerWith_bind, qLowerWith_sample, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact congrArg _ (funext fun a => ih a)
  | @device op cont s0 s _ ih =>
    have hq : PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.query (spec := QPorts WZ (LE p.secParam) E) (.inl op) >>= cont) := rfl
    have hdev : (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (qLinkHandleWith read M iI iE lendI lendE own codec p)) (lowerOp ownZ op)).run
          ((codec p.secParam p.corrupted).enc s0) =
        (fun b => (b, (codec p.secParam p.corrupted).enc s0)) <$>
          lowerOp (Ch := iI.Channel) (WirePos.interleave ownZ (own p.secParam))
            (op.map Function.Embedding.inl) := by
      let g : (DeviceOperation ⊕ iE.Channel) × List Bool →
          FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
        Sum.elim (fun d => read <$> remapQuery (Ch := iI.Channel) (2 * ·) (.inl d, r.2))
          (fun _ => pure []) r.1
      rw [run_interpret_of_deviceOnly _ g (fun _ _ _ => rfl) _ (queriesSatisfy_lowerOp ownZ op),
        simulate_lowerOp_of_remap g (2 * ·) read (fun _ _ => rfl) hread ownZ
          ((Function.Embedding.inl).trans (WirePos.interleave ownZ (own p.secParam)))
          (fun _ => rfl), lowerOp_map]
    rw [hq, Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
    simp only [qLowerWith_bind, qpt_simps, OracleComp.run_interpret_bind, hdev,
      bind_map_left, ProbOracleComp.runWith_bind, PMF.map_bind]
    exact PMF.bind_congr_on_support _ _ _ fun x hx => ih x (by simpa only [qpt_simps] using hx)
  | @query q e cont s0 s fits _ ih =>
    have hq : PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.query (spec := QPorts WZ (LE p.secParam) E) (.inr ⟨q, e⟩) >>= cont) := rfl
    rw [hq, Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inr]
    simp only [qLowerWith_bind, qpt_simps, OracleComp.run_interpret_bind,
      ProbOracleComp.interpret_query, qLinkHandleWith_call,
      bind_map_left, ProbOracleComp.runWith_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    rw [List.take_of_length_le (fits x hx), iE.decodeReply_reply]
    exact ih x hx

end Translation

/-! ### Reply caps for environments -/

section GrowingCap

variable {n : ℕ} {O : ℕ → Type} {ι ιI : ℕ → Type}
  {L S : (κ : ℕ) → ι κ → Type} {LI I : (κ : ℕ) → ιI κ → Type}

/-- As `Computational.ReplyCap`: one polynomial-time cap covers the replies of `M` reachable from
`Z`, for every linked layout, every word oracle of the device and imported channels, and every
supported initial machine state. -/
@[expose]
def Computational.DepReplyCap
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S) {cardI : ∀ κ, ιI κ → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) (C : Finset (Fin n)) (Z : DepQEnvironmentOn L S) :
    Prop :=
  ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
    ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      QRepliesFitOn (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
        (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO

/-- A polynomial bound on all activations gives a computable cap for each caller. -/
theorem Computational.DepReplyCap.of_global
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
    {iI : DepWordInterface I} {iS : DepWordInterface S} {cardI : ∀ κ, ιI κ → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} (Z : DepQEnvironmentOn L S) (C : Finset (Fin n))
    (hMR : QMachine.IsDepReplyBounded M iI iS lendI) :
    Computational.DepReplyCap M iI iS lendI C Z := by
  obtain ⟨cap, hcap, hle⟩ := hMR.exists_computable_cap
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  refine ⟨cap ∘ param, hcap.comp (by realize_ppt [param]), fun e pos _ oracle sO s0 _ => ?_⟩
  exact QRepliesFitOn.of_global (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
    (lendI e.secParam) pos e.replyBound (cap (param e)) oracle
    (fun q e' s x hx => hle (param e) q _ s x hx) _ _ _

end GrowingCap

section Link

variable {n : ℕ} {O : ℕ → Type} {ι ιI : Type} {L : ℕ → ι → Type} {S : ι → Type}
  {LI : ℕ → ιI → Type} {I : ιI → Type}

/-- Reachable reply cap for fixed interfaces. -/
@[expose]
def Computational.QReplyCap
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S)
    (iI : WordInterface I) (iS : WordInterface S) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) (C : Finset (Fin n)) (Z : QEnvironmentOn L S) :
    Prop :=
  Computational.DepReplyCap (I := fun _ => I) (S := fun _ => S)
    M (.const iI) (.const iS) lendI C (.ofFixed Z)

/-- A polynomial bound on all activations gives a computable cap for each caller. -/
theorem Computational.QReplyCap.of_global
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S}
    {iI : WordInterface I} {iS : WordInterface S} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} (Z : QEnvironmentOn L S) (C : Finset (Fin n))
    (hMR : QMachine.IsReplyBounded M iI iS lendI) :
    Computational.QReplyCap M iI iS lendI C Z :=
  Computational.DepReplyCap.of_global (I := fun _ => I) (S := fun _ => S)
    (iI := .const iI) (iS := .const iS) (lendI := lendI) (.ofFixed Z) C hMR

end Link

end Cslib.Crypto.Protocols.UC.Quantum
