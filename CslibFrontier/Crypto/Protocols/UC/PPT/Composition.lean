/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Strict polynomial time for UC machine composition

In `A.comp D`, the caller `A` uses `D` for every imported query. The two machines retain
their states between activations. Each time the composite receives an external request, the
caller's PPT certificate can run at an internal prefix bound large enough for every reply it
receives from `D`. The callee retains the external prefix bound for its own imported queries.

`PPTCertificate.compOfReachable` constructs the joint certificate given an efficiently
computable cap on the internal replies reachable from each decoded pre-state and an
additive bound on the growth of the joint encoded state.

`PPTCertificate.compOfBoundedState` derives the joint-state bound from a public polynomial
capacity for the callee. A callee at or below capacity may allocate up to that capacity.
An already larger state may persist or shrink. Arbitrarily many internal calls then cost
at most one capacity allowance in persistent state growth per external activation.
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` applies this rule with a
machine-wide reply bound. A non-growing callee has capacity zero in this rule, including
the stateless relay in `Machine.IsPPTFamily.comp_of_replyBounded_subsingleton`.
`PPTCertificate.isPPT_comp_of_steady` (and its budget-local generalization
`PPTCertificate.isPPT_comp_of_steady_budget`) handles a callee whose state grows with requests and
whose replies are bounded relative to its encoded state, when the caller's growth bound does
not depend on the reply bound and its per-activation request cost (`WordInterface.requestCost`)
is polynomially bounded; `PPTCertificate.exists_steady_of_subsingleton` supplies that steady
growth bound for any caller with subsingleton state. `SteadyAdversaryAdmissible` packages those
caller premises for a UC adversary over `WordPort`s, and `steadyAdversaryAdmissible_dummy`
discharges them unconditionally for `dummyAdversary`.
`Machine.IsReplyBounded.comp` transports global bounds on both machines' replies to
the exported replies of the composite.
These are original library constructions for strict PPT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

open WordCodec

variable {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

private abbrev joined (A : ℕ → Finset (Fin n) → Machine J E)
    (D : ℕ → Finset (Fin n) → Machine I J) :=
  fun κ C => (A κ C).comp (D κ C)

/-- Frame the caller's state followed by the callee's state. Each decoder is total. -/
@[expose] def StateCodec.comp {A : ℕ → Finset (Fin n) → Machine J E}
    {D : ℕ → Finset (Fin n) → Machine I J} (ca : StateCodec A) (cd : StateCodec D) :
    StateCodec (fun κ C => (A κ C).comp (D κ C)) :=
  fun κ C => (ca κ C).prod (cd κ C)

variable {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}

/-- All supported internal replies fit when running this caller from the two decoded
states, with the original imported prefix bound and an arbitrary external oracle. -/
private def Fits (iI : WordInterface I) (iJ : WordInterface J) (iE : WordInterface E)
    (ca : StateCodec A) (cd : StateCodec D) (cap : Call n iE.Channel → ℕ) : Prop :=
  ∀ (x : Call n iE.Channel) (σ : Type)
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ),
    let p := x.param
    let s := (StateCodec.comp ca cd p.secParam p.corrupted).decode x.stateWord
    let q := iE.decodeQuery x.request.channel x.request.payload
    RepliesFitOn (D p.secParam p.corrupted) iI iJ p.replyBound (cap x) o
      (((A p.secParam p.corrupted).handle q).run s.1) s.2 t

open PPTParam (withCap)

variable {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

private def initialWord (cd : StateCodec D) (x : Call n iE.Channel) : List Bool :=
  let c := cd x.param.secParam x.param.corrupted
  c.enc (c.decode (dropDelimited x.stateWord))

private theorem initialWord_poly (d : PPTCertificate D iI iJ) :
    ComputableInPolyTime (initialWord (iE := iE) d.codec)
      (callEnc (ch := iE.Channel) n) encBits := by
  have hd := d.normalize
  unfold initialWord
  realize_ppt

/-- The caller uses the internal cap. The callee keeps the original prefix bound for
its own imported oracle. Its initializer here recovers the supplied encoded state. -/
private def wordSimulation (iI : WordInterface I) (iJ : WordInterface J) (iE : WordInterface E)
    (ca : StateCodec A) (cd : StateCodec D) (cap : Call n iE.Channel → ℕ)
    (x : Call n iE.Channel) : FunctionOracleComp iI.Channel ((List Bool × List Bool) × List Bool) :=
  (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (wordHandle D iI iJ cd x.param))
    (wordHandle A iJ iE ca (withCap x.param (cap x)) (x.request.channel, x.request.payload)
      (undelimit x.stateWord))).run
      (initialWord (iE := iE) cd x)

private theorem simulation_poly (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    (cap : Call n iE.Channel → ℕ)
    (hc : ComputableInPolyTime cap (callEnc (ch := iE.Channel) n) encUnary) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd (encProd encBits encBits) encBits)
      (wordSimulation iI iJ iE a.codec d.codec cap) := by
  let W := callEnc (ch := iE.Channel) n
  let prepare := fun x : Call n iE.Channel =>
    (withCap x.param (cap x), (x.request.channel, x.request.payload), undelimit x.stateWord)
  have hprep : ComputableInPolyTime prepare W
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
    unfold prepare withCap W encHandlerCall at *
    realize_ppt
  have hhandler : IsOraclePPTOn (Operation := iI.Channel)
      (encProd W (encProd (encProd (encFinite iJ.Channel) encBits) encBits))
      (encProd encBits encBits)
      (fun x => wordHandle D iI iJ d.codec x.1.param x.2.1 x.2.2) := by
    have hd := d.handle
    unfold W
    realize_ppt
  have hg := d.growth_poly.comp (by
    unfold W; realize_ppt :
    ComputableInPolyTime (fun x : Call n iE.Channel × List Bool => (x.1.param, x.2))
      (encProd W encBits) (encProd (encPPTParam n) encBits)).polyBounded_length
  exact IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (Operation := iJ.Channel) (External := iI.Channel) (operationEncoding := encFinite iJ.Channel)
    (program := fun y : PPTParam n × (iE.Channel × List Bool) × List Bool =>
      wordHandle A iJ iE a.codec y.1 y.2.1 y.2.2)
    (handler := fun x => wordHandle D iI iJ d.codec x.param)
    a.handle hprep hhandler (initialWord_poly (iE := iE) d)
    (fun x s => s ∈ Set.range (d.codec x.param.secParam x.param.corrupted).enc)
    (fun x => ⟨_, rfl⟩) hg
    (fun x req s hinv r hr => d.preserve_wordHandle x.param req s hinv r hr)

/-- Exact one-activation time bound. The coupling carries both successor states,
the reply and the external oracle's successor state. -/
private theorem link_handle (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    (cap : Call n iE.Channel → ℕ)
    (hc : ComputableInPolyTime cap (callEnc (ch := iE.Channel) n) encUnary)
    (fits : Fits iI iJ iE a.codec d.codec cap) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd encBits encBits)
      (fun x : Call n iE.Channel =>
      wordHandle (joined A D) iI iE (StateCodec.comp a.codec d.codec)
        x.param (x.request.channel, x.request.payload) x.stateWord) := by
  refine ((simulation_poly a d cap hc).map finish_poly).congr fun x σ o t => ?_
  let p := x.param
  let q := iE.decodeQuery x.request.channel x.request.payload
  let sa := (a.codec p.secParam p.corrupted).decode (undelimit x.stateWord)
  let sd := (d.codec p.secParam p.corrupted).decode (dropDelimited x.stateWord)
  let prog := ((A p.secParam p.corrupted).handle q).run sa
  have hstep := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    D iI iJ d.codec p (cap x) prog o sd t (fits x σ o t)
  simp only [wordSimulation, wordHandle, OracleComp.interpret_map, ProbOracleComp.runWith_map,
    withCap, initialWord]
  erw [StateT.run_map, ProbOracleComp.runWith_map, hstep]
  have ht : ((joined A D p.secParam p.corrupted).handle q).run
      ((StateCodec.comp a.codec d.codec p.secParam p.corrupted).decode x.stateWord) =
      Equiv.prodAssoc _ _ _ <$> (D p.secParam p.corrupted).runFrom prog sd := rfl
  erw [ht]
  simp only [ProbOracleComp.lowerWith]
  erw [ProbOracleComp.simulate_map, ProbOracleComp.runWith_map]
  simp only [PMF.map_comp]
  rfl

/-- A strict PPT certificate for the pointwise composite. For each external request and
encoded pre-state, `cap` bounds the replies supported along the caller's interaction with
the callee. The joint state must grow additively in the parameter and external request. -/
def PPTCertificate.compOfReachable (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ)
    (cap : PPTParam n × (iE.Channel × List Bool) × List Bool → ℕ)
    (hc : ComputableInPolyTime cap (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      encUnary)
    (fits : ∀ (x : PPTParam n × (iE.Channel × List Bool) × List Bool) (σ : Type)
      (o : iI.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ),
      let (p, (channel, request), stateWord) := x
      let s := (a.codec.comp d.codec p.secParam p.corrupted).decode stateWord
      let q := iE.decodeQuery channel request
      RepliesFitOn (D p.secParam p.corrupted) iI iJ p.replyBound (cap x) o
        (((A p.secParam p.corrupted).handle q).run s.1) s.2 t)
    (growth : PPTParam n → List Bool → ℕ)
    (hg : PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => growth x.1 x.2))
    (preserves : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State),
      let codec := a.codec.comp d.codec
      let w := (codec p.secParam p.corrupted).enc s
      ∀ r ∈ OracleComp.support
          (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE codec p req w),
        r.2.length ≤ w.length + growth p req.2) :
    PPTCertificate (fun κ C => (A κ C).comp (D κ C)) iI iE where
  codec := StateCodec.comp a.codec d.codec
  init := WordCodec.init_prod
    (fun p : PPTParam n => a.codec p.secParam p.corrupted)
    (fun p : PPTParam n => d.codec p.secParam p.corrupted) a.init d.init
  normalize := WordCodec.normalize_prod
    (fun p : PPTParam n => a.codec p.secParam p.corrupted)
    (fun p : PPTParam n => d.codec p.secParam p.corrupted) a.normalize d.normalize
  handle :=
    (link_handle a d (fun x => cap (x.param, (x.request.channel, x.request.payload), x.stateWord))
      (hc.comp (ComputableInPolyTime.of_eq fun _ => rfl))
      (fun x => fits (x.param, (x.request.channel, x.request.payload), x.stateWord))).preprocess
      (callEnc_of_handler n)
  growth := growth
  growth_poly := hg
  preserve := preserves

/-- A received reply that fits the prefix is among the outcomes of the isolated
caller's lowered query. The function oracle can supply that very encoding. -/
theorem WordInterface.mem_support_lowerWith_query (iJ : WordInterface J) (q : ιJ) (r : J q)
    (L : ℕ) (hr : (iJ.reply q r).length ≤ L) :
    r ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q)) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  exact iJ.mem_support_decodeReply_query q r hr _

private theorem runFrom_support_bounds {α β : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L : ℕ}
    (Bud : β → ProbOracleComp J α → Prop) (Inv : β → m.State → Prop)
    (Post : β → m.State → m.State → Prop)
    (hpure : ∀ B s, Inv B s → Post B s s)
    (hsample : ∀ B k (cont : probOracleSpec J (.inl k) → ProbOracleComp J α) u,
      Bud B (.liftBind (.inl k) cont) → Bud B (cont u))
    (hquery : ∀ B q (cont : probOracleSpec J (.inr q) → ProbOracleComp J α) s (y : J q × m.State),
      Bud B (.liftBind (.inr q) cont) → Inv B s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      ∃ B', (iJ.reply q y.1).length ≤ L ∧ Bud B' (cont y.1) ∧ Inv B' y.2 ∧
        ∀ s', Post B' y.2 s' → Post B s s')
    (prog : ProbOracleComp J α) (B : β) (hB : Bud B prog) (s : m.State) (hs : Inv B s)
    (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧ Post B s x.2 := by
  induction prog generalizing B s x with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], hpure B s hs⟩
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hx
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hu', bound⟩ := ih u B (hsample B k cont u hB) s hs x hu
      exact ⟨by
        change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample]
        exact OracleComp.mem_supportWith_bind_iff.mpr
          ⟨u, by simp [PMF.uniformOfFintype_apply], hu'⟩,
        bound⟩
    | inr q =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx
      obtain ⟨y, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨B', hq, hB', hs', hpost⟩ := hquery B q cont s y hB hs hy
      obtain ⟨hout, hend⟩ := ih y.1 B' hB' y.2 hs' x hx'
      exact ⟨by
        change x.1 ∈ OracleComp.support
          (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q >>= cont))
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
        exact OracleComp.mem_supportWith_bind_iff.mpr
          ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L hq, hout⟩,
        hpost x.2 hend⟩

/-- The projected caller result is supported at the internal prefix. Any measure of
callee state that is nonincreasing on a single step is nonincreasing across the run. -/
private theorem runFrom_bounds {α : Type} (m : Machine I J)
    (iI : WordInterface I) (iJ : WordInterface J) (b L : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s)
    (prog : ProbOracleComp J α) (s : m.State) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧ size x.2 ≤ size s :=
  runFrom_support_bounds (fun _ _ => True) (fun _ _ => True) (fun _ s s' => size s' ≤ size s)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => trivial)
    (fun _ q _ s y _ _ hy =>
      let ⟨hq, hs⟩ := step q s y hy; ⟨(), hq, trivial, trivial, fun _ h => h.trans hs⟩)
    prog () trivial s trivial x hx

section BoundedState

variable (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ) (L : PPTParam n → ℕ)
    (hL : ComputableInPolyTime L (encPPTParam n) encUnary)
    (B : PPTParam n → ℕ) (hB : PolyBounded (fun p => (encPPTParam n p).length) B)
    (returned : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) → (iJ.reply q y.1).length ≤ L p)
    (boundedState : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((d.codec p.secParam p.corrupted).enc s).length)

/-- Construct a certificate with the paired state codec. The caller runs at reply cap `L p`
and the callee runs at the external prefix. At fixed parameters `p`, the callee's encoded
state after any number of internal calls has length at most the larger of `B p` and its
initial length for this activation. Only the reply cap must be computed by the interpreter. -/
def PPTCertificate.compOfBoundedState :
    PPTCertificate (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  let inner := fun p : PPTParam n => (⟨p.secParam, L p, p.corrupted⟩ : PPTParam n)
  let growth := fun p w => 2 * a.growth (inner p) w + B p
  PPTCertificate.compOfReachable a d (fun x => L x.1)
    (by unfold encHandlerCall; realize_ppt)
    (fun x _ _ _ => RepliesFitOn.of_global _ _ _ _ _ _ (returned x.1) _ _ _)
    growth
    (by
      have hinner : ComputableInPolyTime (fun x : PPTParam n × List Bool => (inner x.1, x.2))
          (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
        unfold inner
        realize_ppt
      growth_poly [a.growth_poly])
    (fun p req st r hr => by
      let q := iE.decodeQuery req.1 req.2
      simp only [wordHandle, Machine.comp, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      erw [WordCodec.decode_enc] at hv
      have leaf := runFrom_bounds (D p.secParam p.corrupted) iI iJ p.replyBound (L p)
        (fun s => max (B p) ((d.codec p.secParam p.corrupted).enc s).length)
        (fun j s y hy => ⟨returned p j s y hy, max_le (le_max_left _ _) (boundedState p j s y hy)⟩)
        (((A p.secParam p.corrupted).handle q).run st.1) st.2 v hv
      have caller := a.preserve (inner p) req st.1
          (iE.reply q v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
        unfold wordHandle
        rw [WordCodec.decode_enc]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, leaf.1, rfl⟩)
      change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
        ((a.codec p.secParam p.corrupted).enc st.1).length + a.growth (inner p) req.2 at caller
      have callee : max (B p) ((d.codec p.secParam p.corrupted).enc v.2).length ≤
          max (B p) ((d.codec p.secParam p.corrupted).enc st.2).length := leaf.2
      change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
        (v.1.2, v.2)).length ≤ (encProd (a.codec p.secParam p.corrupted).enc
        (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + growth p req.2
      enc_len [growth])

/-- The composed certificate uses the paired encodings of the supplied certificates. -/
@[simp] theorem PPTCertificate.compOfBoundedState_codec :
    (a.compOfBoundedState d L hL B hB returned boundedState).codec = a.codec.comp d.codec := (rfl)

end BoundedState

private theorem exists_computable_replyCap (bounded : Machine.IsReplyBounded D iI iJ) :
    ∃ L : PPTParam n → ℕ, ComputableInPolyTime L (encPPTParam n) encUnary ∧
      ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (((D p.secParam p.corrupted).handle q).run s)) → (iJ.reply q y.1).length ≤ L p := by
  obtain ⟨bound, poly, returned⟩ := bounded
  obtain ⟨c, k, majorizes⟩ := poly.exists_le
  refine ⟨fun p => c * ((encPPTParam n p).length + 1) ^ k, by polytime,
    fun p q s y hy => (returned p q s y hy).trans (majorizes p)⟩

/-- A global polynomial bound on each side of a link bounds the caller's exported replies
when the two machines run together. The caller uses a prefix that fits every internal reply. -/
theorem Machine.IsReplyBounded.comp (ha : Machine.IsReplyBounded A iJ iE)
    (hd : Machine.IsReplyBounded D iI iJ) :
    Machine.IsReplyBounded (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  obtain ⟨bound, hbound, caller⟩ := ha
  obtain ⟨L, hL, callee⟩ := exists_computable_replyCap hd
  let inner := fun p : PPTParam n => (⟨p.secParam, L p, p.corrupted⟩ : PPTParam n)
  have inner_poly : ComputableInPolyTime inner (encPPTParam n) (encPPTParam n) := by
    unfold inner; fun_prop
  refine ⟨fun p => bound (inner p), hbound.comp inner_poly.polyBounded_length, ?_⟩
  intro p q s x hx
  simp only [Machine.comp, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map] at hx
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact caller (inner p) q s.1 v.1 (runFrom_bounds (D p.secParam p.corrupted) iI iJ
    p.replyBound (L p) (fun _ => 0) (fun j t y hy => ⟨callee p j t y hy, le_rfl⟩)
    (((A p.secParam p.corrupted).handle q).run s.1) s.2 v hv).1

/-- A machine-wide reply bound and polynomial state capacity suffice for every certified caller.
A computable unary polynomial majorizes the reply bound supplied by `Machine.IsReplyBounded`. -/
theorem PPTCertificate.isPPT_comp_of_replyBounded_boundedState (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ) (bounded : Machine.IsReplyBounded D iI iJ)
    (B : PPTParam n → ℕ) (hB : PolyBounded (fun p => (encPPTParam n p).length) B)
    (boundedState : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((d.codec p.secParam p.corrupted).enc s).length) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  obtain ⟨L, hL, returned⟩ := exists_computable_replyCap bounded
  exact ⟨a.compOfBoundedState d L hL B hB returned boundedState⟩

/-- A non-growing callee needs no state allowance. The caller may adapt its internal
requests to its old state and the replies it receives. -/
theorem PPTCertificate.isPPT_comp_of_computableCap_nongrowing (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ) (L : PPTParam n → ℕ)
    (hL : ComputableInPolyTime L (encPPTParam n) encUnary)
    (returned : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) → (iJ.reply q y.1).length ≤ L p)
    (nongrowing : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  ⟨a.compOfBoundedState d L hL (fun _ => 0) (PolyBounded.const 0) returned
    (fun p q s y hy => (nongrowing p q s y hy).trans (le_max_right _ _))⟩

/-- With a global reply bound, a non-growing state satisfies the capacity rule at zero. -/
theorem PPTCertificate.isPPT_comp_of_replyBounded_nongrowing (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ) (bounded : Machine.IsReplyBounded D iI iJ)
    (nongrowing : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  a.isPPT_comp_of_replyBounded_boundedState d bounded (fun _ => 0) (PolyBounded.const 0)
    (fun p q s y hy => (nongrowing p q s y hy).trans (le_max_right _ _))

/-- A relay with subsingleton state satisfies the size condition for every codec,
even when its codec depends on the security parameter or corruption set. -/
theorem Machine.IsPPTFamily.comp_of_replyBounded_subsingleton (ha : Machine.IsPPTFamily A iJ iE)
    (hd : Machine.IsPPTFamily D iI iJ) (bounded : Machine.IsReplyBounded D iI iJ)
    (one : ∀ κ C, Subsingleton (D κ C).State) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  obtain ⟨a⟩ := ha
  obtain ⟨d⟩ := hd
  apply a.isPPT_comp_of_replyBounded_nongrowing d bounded
  intro p q s y _
  rw [(one p.secParam p.corrupted).elim y.2 s]

/-! ### Composition with a callee whose state grows with the requests -/

/-- The cost of a step of a caller of the interface `iJ`: a private sample costs nothing, and a
call costs the length of its request word plus one. -/
abbrev WordInterface.requestCost (iJ : WordInterface J) : ℕ ⊕ ιJ → ℕ :=
  Sum.elim (fun _ => 0) fun q => (iJ.request q).length + 1

/-- Lifting a right-port program past an arbitrary left `WordInterface` preserves its
`WordInterface.requestCost` bound. -/
theorem isCostBounded_liftRightProgram {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) {prog : ProbOracleComp R α} {B : ℕ}
    (hp : OracleComp.IsCostBounded iR.requestCost prog B) :
    OracleComp.IsCostBounded (iL.sum iR).requestCost (Machine.liftRightProgram L prog) B := by
  induction hp with
  | pure a m => exact .pure a m
  | liftBind q cont m _ ih =>
    cases q with
    | inl k => exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ m ih
    | inr r => exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr r)) _ m ih

/-- Spending `cost ≤ B` units of budget at rate `K` keeps the current step within the total
budget `M` and pays for callee state growth plus the remaining budget. -/
private theorem cost_step_bounds {s0 s1 cost B K M : ℕ} (hle : cost ≤ B)
    (hs : s0 + K * B ≤ M) (hgrow : s1 ≤ s0 + K * cost) :
    s0 + K * cost ≤ M ∧ s1 + K * (B - cost) ≤ s0 + K * B := by
  have hsplit : K * cost + K * (B - cost) = K * B := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left K hle) _).trans hs,
    (Nat.add_le_add_right hgrow _).trans (le_of_eq (by rw [Nat.add_assoc, hsplit]))⟩

/-- A machine whose replies and whose state exceed the size of its state by at most `K` per unit
of request cost (for requests of cost at most `B₀`) answers a caller of budget `B ≤ B₀` from a
state `s0` with replies of length at most `size s0 + K * B`. -/
private theorem repliesFitOn_of_cost (m : Machine I J) (iI : WordInterface I)
    (iJ : WordInterface J) (b K B₀ M : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    {State α : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp J α) (B : ℕ) (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B)
    (s0 : m.State) (hs : size s0 + K * B ≤ M) (s : State) :
    RepliesFitOn m iI iJ b M oracle prog s0 s := by
  induction prog generalizing B s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl _ =>
      exact .coin fun a => ih a (B - 0) (by omega) (hcont a) s0 (by rwa [Nat.sub_zero]) s
    | inr q =>
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨⟨reply, nextMachine⟩, nextOracle⟩ := x
        have hstep := step q s0 _ (hle.trans hB₀) (ProbOracleComp.mem_support_of_mem oracle hx)
        exact hstep.1.trans (cost_step_bounds hle hs hstep.2).1
      · obtain ⟨⟨reply, nextMachine⟩, nextOracle⟩ := x
        have hstep := step q s0 _ (hle.trans hB₀) (ProbOracleComp.mem_support_of_mem oracle hx)
        exact ih reply (B - ((iJ.request q).length + 1)) ((Nat.sub_le _ _).trans hB₀)
          (hcont reply) nextMachine ((cost_step_bounds hle hs hstep.2).2.trans hs) nextOracle

/-- The cost-budgeted form of the run invariant: the projected result of the caller is supported
at the prefix `M`, and the state of the machine has grown by at most `K * B`. -/
private theorem runFrom_cost_bounds {α : Type} (m : Machine I J) (iI : WordInterface I)
    (iJ : WordInterface J) (b K B₀ M : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    (prog : ProbOracleComp J α) (B : ℕ) (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B)
    (s : m.State) (hs : size s + K * B ≤ M) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ M prog) ∧
      size x.2 ≤ size s + K * B :=
  runFrom_support_bounds
    (fun B p => B ≤ B₀ ∧ OracleComp.IsCostBounded iJ.requestCost p B)
    (fun B s => size s + K * B ≤ M) (fun B s s' => size s' ≤ size s + K * B)
    (fun _ _ _ => Nat.le_add_right _ _)
    (fun _ _ _ u h => ⟨h.1, (OracleComp.IsCostBounded.liftBind_iff.mp h.2).2 u⟩)
    (fun B q _ s y h hs hy => by
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h.2
      obtain ⟨hq, hsz⟩ := step q s y (hle.trans h.1) hy
      obtain ⟨hrep, hgrow⟩ := cost_step_bounds hle hs hsz
      exact ⟨B - ((iJ.request q).length + 1), hq.trans hrep,
        ⟨(Nat.sub_le _ _).trans h.1, hcont y.1⟩, hgrow.trans hs,
        fun _ hend => hend.trans hgrow⟩)
    prog B ⟨hB₀, hB⟩ s hs x hx

/-- Unpack a supported outcome of `wordHandle (A.comp D)` into a supported run of `D.runFrom` on
the decoded pre-state. -/
private theorem comp_wordHandle_support (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (st : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State)
    {r : List Bool × List Bool}
    (hr : r ∈ OracleComp.support (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE
      (a.codec.comp d.codec) p req ((a.codec.comp d.codec p.secParam p.corrupted).enc st))) :
    ∃ v ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        ((D p.secParam p.corrupted).runFrom
          (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run st.1) st.2)),
      r = (iE.reply (iE.decodeQuery req.1 req.2) v.1.1,
        (a.codec.comp d.codec p.secParam p.corrupted).enc (v.1.2, v.2)) := by
  let st' : ((A p.secParam p.corrupted).comp (D p.secParam p.corrupted)).State := st
  have hdec : (a.codec.comp d.codec p.secParam p.corrupted).decode
      ((a.codec.comp d.codec p.secParam p.corrupted).enc st') = st' :=
    (a.codec.comp d.codec p.secParam p.corrupted).decode_enc st'
  dsimp only [wordHandle] at hr; rw [hdec] at hr
  simp only [Machine.comp, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map] at hr
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  exact ⟨v, hv, rfl⟩

/-- Polytime witness for a per-activation reply cap `(initialWord d.codec x).length + extra p req`
on the tuple call interface. -/
private theorem initialCap_poly (d : PPTCertificate D iI iJ)
    (extra : PPTParam n → List Bool → ℕ)
    (hextra : ComputableInPolyTime (fun x : PPTParam n × List Bool => extra x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary) :
    ComputableInPolyTime
      (fun ((p, (ch, req), sw) : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
        (initialWord (iE := iE) d.codec ⟨p, ⟨ch, req⟩, sw⟩).length + extra p req)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) encUnary := by
  have hstruct : ComputableInPolyTime
      (fun x : Call n iE.Channel =>
        (initialWord (iE := iE) d.codec x).length + extra x.param x.request.payload)
      (callEnc (ch := iE.Channel) n) encUnary := by
    have := initialWord_poly (iE := iE) d
    realize_ppt
  exact hstruct.comp (callEnc_of_handler n)

/-- Budget-local generalization of `PPTCertificate.isPPT_comp_of_steady`: the callee's per-unit
growth rate `K p w` may depend on the outer request word `w` (e.g., via `budget p w`), and the
step bound is required only for inner requests whose cost fits within `budget p w`. -/
theorem PPTCertificate.isPPT_comp_of_steady_budget (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget K : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (hK : ComputableInPolyTime (fun x : PPTParam n × List Bool => K x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (step : ∀ (p : PPTParam n) (w : List Bool) q s (y : J q × (D p.secParam p.corrupted).State),
      (iJ.request q).length + 1 ≤ budget p w →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ ((d.codec p.secParam p.corrupted).enc s).length +
          K p w * ((iJ.request q).length + 1) ∧
        ((d.codec p.secParam p.corrupted).enc y.2).length ≤
          ((d.codec p.secParam p.corrupted).enc s).length +
            K p w * ((iJ.request q).length + 1)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  let extra (p : PPTParam n) (w : List Bool) : ℕ := K p w * budget p w
  have hcap := initialCap_poly (iE := iE) d extra (by unfold extra; realize_ppt)
  let growth : PPTParam n → List Bool → ℕ := fun p w => 2 * a.growth p w + K p w * budget p w
  refine ⟨PPTCertificate.compOfReachable a d _ hcap ?_ growth (by growth_poly [a.growth_poly]) ?_⟩
  · rintro ⟨p, ⟨channel, request⟩, stateWord⟩ σ o t
    exact repliesFitOn_of_cost (D p.secParam p.corrupted) iI iJ p.replyBound (K p request)
      (budget p request) _ (fun s => ((d.codec p.secParam p.corrupted).enc s).length)
      (step p request) o _ (budget p request) le_rfl (sends p (channel, request) _) _ le_rfl t
  · intro p req st codec w r hr
    let q := iE.decodeQuery req.1 req.2
    obtain ⟨v, hv, rfl⟩ := comp_wordHandle_support a d p req st hr
    let M := ((d.codec p.secParam p.corrupted).enc st.2).length + K p req.2 * budget p req.2
    have leaf := runFrom_cost_bounds (D p.secParam p.corrupted) iI iJ p.replyBound (K p req.2)
      (budget p req.2) M (fun s => ((d.codec p.secParam p.corrupted).enc s).length) (step p req.2)
      (((A p.secParam p.corrupted).handle q).run st.1) (budget p req.2) le_rfl (sends p req st.1)
      st.2 le_rfl v hv
    have caller := a.preserve ⟨p.secParam, M, p.corrupted⟩ req st.1
        (iE.reply q v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
      unfold wordHandle; rw [WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, leaf.1, rfl⟩)
    change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, M, p.corrupted⟩ req.2 at caller
    have hsteady := steady p M req.2
    have callee := leaf.2
    change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
      (v.1.2, v.2)).length ≤ (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + growth p req.2
    generalize K p req.2 * budget p req.2 = kb at callee ⊢
    enc_len [growth]

/-- A strict polynomial-time certificate for a composite whose callee has no bound on its state.
The callee `D`, with certificate `d`, answers a request with a reply that exceeds its encoded
state by at most `K p` per unit of request cost, and lengthens its encoded state by at most as
much. The caller `A`, with certificate `a`, has a growth bound that does not depend on the reply
bound (`steady`), and the cost of its calls in one activation is at most `budget`, a
polynomial-time function of the parameter and the request word (`sends`). The reply cap of the
composite is the length of the callee's state plus `K p * budget`, and the joint state grows by
`2 * a.growth + K p * budget`. -/
theorem PPTCertificate.isPPT_comp_of_steady (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (K : PPTParam n → ℕ) (hK : ComputableInPolyTime K (encPPTParam n) encUnary)
    (step : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ ((d.codec p.secParam p.corrupted).enc s).length +
          K p * ((iJ.request q).length + 1) ∧
        ((d.codec p.secParam p.corrupted).enc y.2).length ≤
          ((d.codec p.secParam p.corrupted).enc s).length +
            K p * ((iJ.request q).length + 1)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE :=
  a.isPPT_comp_of_steady_budget d steady budget (fun p _ => K p) hbudget (by realize_ppt) sends
    (fun p _ q s y _ hy => step p q s y hy)

/-- A certificate of a family with at most one state can be given the growth bound zero, which
does not depend on the reply bound. -/
theorem PPTCertificate.exists_steady_of_subsingleton {M : ℕ → Finset (Fin n) → Machine I E}
    (a : PPTCertificate M iI iE) (hM : ∀ κ C, Subsingleton (M κ C).State) :
    ∃ a' : PPTCertificate M iI iE, ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a'.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a'.growth p w := by
  refine ⟨{ a with
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p request s result hresult => ?_ }, fun _ _ _ => le_rfl⟩
  obtain ⟨⟨s', hs'⟩, -⟩ := a.preserve_wordHandle p request _ ⟨s, rfl⟩ result hresult
  have := hM p.secParam p.corrupted
  rw [← hs', Subsingleton.elim s' s]
  exact Nat.le_add_right _ _

/-- Structural admissibility predicate for a UC adversary `A` relative to imported network port
`net` and exported control port `control`, packaging the caller premises of
`PPTCertificate.isPPT_comp_of_steady` (#8377, #5293; migrating sibling construction-specific
admissibility predicates is tracked in #5293).

* `steady` (per-activation additive state growth independent of `PPTParam.replyBound`) excludes
  stateful adversaries that retain replies across activations.
* `sends` (`IsCostBounded requestCost` on the unlowered handler quantified over all states and
  untruncated replies) excludes adversaries whose request lengths depend on untruncated replies.

`dummyAdversary` satisfies both fields unconditionally (`steadyAdversaryAdmissible_dummy`).
Removing this admissibility restriction for general strict-PPT adversaries is tracked in #5293. -/
structure SteadyAdversaryAdmissible {n : ℕ} {NetQ NetR AdvQ AdvR : Type}
    (net : WordPort NetQ NetR) (control : WordPort AdvQ AdvR)
    (A : Adversary n AdvQ AdvR NetQ NetR) : Prop where
  /-- `A` admits a strict-PPT certificate whose additive growth ignores `PPTParam.replyBound`. -/
  steady : ∃ cert : PPTCertificate A (WordInterface.net net) (WordInterface.net control),
    ∀ (p : PPTParam n) (b : ℕ) (req : List Bool),
      cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req
  /-- Per-activation `WordInterface.requestCost` of `A` is bounded by a uniform polytime unary
  function of `(p, req)`. -/
  sends : ∃ budget : PPTParam n → List Bool → ℕ,
    ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary ∧
    ∀ (p : PPTParam n) (req : List Bool) (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded (WordInterface.net net).requestCost
        (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)

/-- `dummyAdversary` satisfies `SteadyAdversaryAdmissible` unconditionally for any network port
`net` (#8377, #5293). -/
theorem steadyAdversaryAdmissible_dummy (n : ℕ) {NetQ NetR : Type} (net : WordPort NetQ NetR) :
    SteadyAdversaryAdmissible net net (dummyAdversary n NetQ NetR) where
  steady := by
    obtain ⟨c⟩ := Adversary.isPPT_dummyAdversary n net
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ req => (net.query (net.queryDecoder.decode req)).length + 1, by realize_ppt,
    fun _ req _ => ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.net net).requestCost)
      (Sum.inr (net.queryDecoder.decode req))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp [WordInterface.net])⟩

/-! ### Composition via a reflexive-transitive callee step relation -/

section StepRel

variable {m : Machine I J} {iI : WordInterface I} {iJ : WordInterface J} {b L : ℕ}
  {qPred : ιJ → Prop} {rel : m.State → m.State → Prop} {s₀ : m.State}
  (rel_trans : ∀ {s₁ s₂ s₃}, rel s₁ s₂ → rel s₂ s₃ → rel s₁ s₃)
  (step : ∀ q s (y : J q × m.State), qPred q → rel s₀ s →
    y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
    rel s y.2 ∧ (iJ.reply q y.1).length ≤ L)

include rel_trans step in
/-- Induction proving `RepliesFitOn` for any caller program whose queries satisfy `qPred`,
provided every callee step from a `rel`-reachable state preserves `rel` and replies in at most `L`
bits. -/
private theorem repliesFitOn_of_stepRel {α σ : Type}
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool)) (s : m.State)
    (hrel : rel s₀ s) (t : σ) (prog : ProbOracleComp J α) (hqs : prog.QueriesSatisfy qPred) :
    RepliesFitOn m iI iJ b L o prog s t := by
  induction prog generalizing s t with
  | pure a => exact .pure a s t
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl _ => exact .coin fun a => ih a s hrel t (hqs.2 a)
    | inr q =>
      have hst (x : (J q × m.State) × σ) (hx : x ∈ (ProbOracleComp.runWith o
          (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) t).support) :=
        step q s x.1 hqs.1 hrel (ProbOracleComp.mem_support_of_mem o hx)
      exact .query (fun x hx => (hst x hx).2)
        (fun x hx => ih x.1.1 x.1.2 (rel_trans hrel (hst x hx).1) x.2 (hqs.2 x.1.1))

include rel_trans step in
/-- Support-preservation induction for `Machine.runFrom` along a reflexive-transitive step relation
`rel`: every lowered output-state pair `(a, s')` has `a` in the `L`-truncated support of `prog` and
`rel s₀ s'`. -/
private theorem runFrom_support_of_stepRel {α : Type} (s : m.State) (hrel : rel s₀ s)
    (prog : ProbOracleComp J α) (hqs : prog.QueriesSatisfy qPred) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧ rel s₀ x.2 := by
  induction prog generalizing s x with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure
      (show x ∈ OracleComp.support (pure (a, s) : FunctionOracleComp iI.Channel _) from hx)
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], hrel⟩
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl k =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hx
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hu', hrel'⟩ := ih u s hrel (hqs.2 u) x hu
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simp [PMF.uniformOfFintype_apply], hu'⟩, hrel'⟩
    | inr q =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx
      obtain ⟨y, hy, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hsRel, hfit⟩ := step q s y hqs.1 hrel hy
      obtain ⟨hout, hend⟩ := ih y.1 y.2 (rel_trans hrel hsRel) (hqs.2 y.1) x hrest
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L hfit, hout⟩, hend⟩

end StepRel

/-- Strict-PPT composition via a reflexive-transitive callee step relation `rel`: if caller `A` is
steady (`steady`) and its unlowered queries satisfy `qPred p req` (`sends`), every callee step along
`rel` returns at most `|enc s₀| + replyExtra p req.2` bits (`step`), and `rel` implies additive
callee state growth `stateGrowth p req.2` (`state_le`), then `(A κ C).comp (D κ C)` is strict PPT
via `PPTCertificate.compOfReachable` with reply cap `|enc s₀| + replyExtra p req.2` and joint state
growth `2 * a.growth p w + stateGrowth p w`. -/
theorem PPTCertificate.isPPT_comp_of_stepRel (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (qPred : PPTParam n → iE.Channel × List Bool → ιJ → Prop)
    (sends : ∀ p req s,
      (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s).QueriesSatisfy
        (qPred p req))
    (rel : ∀ p, iE.Channel × List Bool →
      (D p.secParam p.corrupted).State → (D p.secParam p.corrupted).State → Prop)
    (rel_refl : ∀ p req s, rel p req s s)
    (rel_trans : ∀ p req {s₁ s₂ s₃}, rel p req s₁ s₂ → rel p req s₂ s₃ → rel p req s₁ s₃)
    (replyExtra : PPTParam n → List Bool → ℕ)
    (hreplyExtra : ComputableInPolyTime (fun x : PPTParam n × List Bool => replyExtra x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (step : ∀ p req q s₀ s (y : J q × (D p.secParam p.corrupted).State),
      qPred p req q → rel p req s₀ s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      rel p req s y.2 ∧
        (iJ.reply q y.1).length ≤
          ((d.codec p.secParam p.corrupted).enc s₀).length + replyExtra p req.2)
    (stateGrowth : PPTParam n → List Bool → ℕ)
    (hstateGrowth : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => stateGrowth x.1 x.2))
    (state_le : ∀ p req {s₀ s : (D p.secParam p.corrupted).State}, rel p req s₀ s →
      ((d.codec p.secParam p.corrupted).enc s).length ≤
        ((d.codec p.secParam p.corrupted).enc s₀).length + stateGrowth p req.2) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  have hcap := initialCap_poly (iE := iE) d replyExtra hreplyExtra
  refine ⟨PPTCertificate.compOfReachable a d _ hcap ?_
    (fun p w => 2 * a.growth p w + stateGrowth p w) (by growth_poly [a.growth_poly]) ?_⟩
  · rintro ⟨p, req, sw⟩ _ o t
    exact repliesFitOn_of_stepRel (rel := rel p req)
      (s₀ := (d.codec p.secParam p.corrupted).decode (dropDelimited sw))
      (rel_trans p req) (fun q s y => step p req q _ s y) o _ (rel_refl p req _) t _ (sends p req _)
  · intro p req st codec w r hr
    let q := iE.decodeQuery req.1 req.2
    obtain ⟨v, hv, rfl⟩ := comp_wordHandle_support a d p req st hr
    let L := ((d.codec p.secParam p.corrupted).enc st.2).length + replyExtra p req.2
    have hleaf := runFrom_support_of_stepRel (iI := iI) (iJ := iJ) (b := p.replyBound) (L := L)
      (rel := rel p req) (s₀ := st.2) (rel_trans p req) (fun q s y => step p req q st.2 s y)
      st.2 (rel_refl p req st.2) (((A p.secParam p.corrupted).handle q).run st.1)
      (sends p req st.1) v hv
    have hcaller := a.preserve ⟨p.secParam, L, p.corrupted⟩ req st.1
      (iE.reply q v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
        unfold wordHandle; rw [WordCodec.decode_enc]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, hleaf.1, rfl⟩)
    have hst := steady p L req.2
    have hrel_le := state_le p req hleaf.2
    change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 at hcaller
    change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
      (v.1.2, v.2)).length ≤ (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + _
    enc_len

end Cslib.Crypto.Protocols.UC
