/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimStep
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT Certificates for UC Sigma Zero-Knowledge

Certifies the straight-line simulator `sigmaZKSim` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Core.lean` in this library's uniform
strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, #8377 / #5293; static
corruptions, two parties, single session, pull-based local ports; no equivalence with
polynomial-time ITM UC [Canetti2020] is claimed).

Internal state-codec, invariant, pure-helper, and branch-computability lemmas live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/SimBounds.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/SimCodec.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/SimStep.lean` under `SigmaZKInternal`
(parallel to the `DHKeyExchange` internal helper split).

## Scope notes

* **Protocol / functionality PPT.** `fzkMembership R` checks `∃ w, R w x` classically on
  `corruptProve x`, so certifying `fzkMembership.IsPPT` is impossible in general without a
  polynomial-time language decider; `Computational.EmulatesOn` requires PPT certificates only for
  the simulator, composed adversary, tester, and auxiliary-input sampler, so `fzkMembership_isPPT`
  and `sigmaZKProtocol_isPPT` are omitted here.
* **Adversary restriction.** Over infinite carrier types (such as `List` carriers in parallel
  repetition), global `Machine.IsReplyBounded` fails because arbitrary pre-states may hold
  unbounded values echoed on `readCommit`, `readResp`, or `fcomVal.query`.
  `isPPT_compSim_sigmaZKSim` therefore certifies `compSim (sigmaZKSim cfg simComp) A` under
  `SigmaZKAdversaryAdmissible` (constraining only `A`, satisfied unconditionally by
  `dummyAdversary`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigmaZKEncoding`, `Cslib.Crypto.Protocols.UC.SigmaZKParams.IsPPT`:
  constant `SigmaProtocol.Encoding` and minimal uniform strict-PPT efficiency bundle for the
  three components consumed by `sigmaZKSim` (`verify`, `sampleChallenge`, `sim`).
* `Cslib.Crypto.Protocols.UC.SigmaZKAdversaryAdmissible`: structural admissibility predicate on a
  real-world adversary `A`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigmaZKSim_isPPT`: `(sigmaZKSim cfg simComp).IsPPT` unconditionally
  for any total decoders and `cfg.IsPPT`.
* `Cslib.Crypto.Protocols.UC.sigmaZKAdversaryAdmissible_dummy`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_sigmaZKSim`: dummy admissibility and composed simulator
  strict-PPT certificate for arbitrary unbounded carriers via
  `PPTCertificate.isPPT_comp_of_stepRel`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM SigmaZKInternal

/-! ### Minimal uniform strict-PPT efficiency bundle for `SigmaZKParams` -/

/-- Constant `SigmaProtocol.Encoding` with unary security parameter for `SigmaZKParams`. -/
abbrev sigmaZKEncoding {X T E Z : Type} (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) :
    SigmaProtocol.Encoding ℕ (fun _ => X) (fun _ => T) (fun _ => E) (fun _ => Z) :=
  ⟨encUnary, fun _ => encX, fun _ => encT, fun _ => encE, fun _ => encZ⟩

/-- Minimal uniform strict-PPT efficiency bundle for the components of
`cfg : SigmaZKParams W X T E Z` and its straight-line HVZK simulator `simComp` consumed by
`sigmaZKSim` (`verify`, `sampleChallenge`, and `sim`), relative to fixed binary embeddings `encX`,
`encT`, `encE`, `encZ` packaged as `sigmaZKEncoding encX encT encE encZ`. -/
structure SigmaZKParams.IsPPT {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) : Prop where
  /-- Verifying `(x, t, e, z)` at unary `κ` is deterministic polynomial time. -/
  verify : SigmaProtocol.EfficientVerifier cfg.proto (sigmaZKEncoding encX encT encE encZ)
  /-- Sampling a verifier challenge at unary `κ` is uniform strict PPT. -/
  sampleChallenge : IsPPTOn encUnary encE cfg.sampleChallenge
  /-- Running the challenge-conditioned HVZK simulator `simComp` is uniform strict PPT. -/
  sim : SigmaProtocol.Simulator.IsPPT (sigmaZKEncoding encX encT encE encZ) simComp

/-! ### Simulator `PPTCertificate` and composed simulator certificate -/

section Certs

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

private theorem computable_verify {cfg : SigmaZKParams W X T E Z}
    (hver : SigmaProtocol.EfficientVerifier cfg.proto (sigmaZKEncoding encX encT encE encZ)) :
    ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z => (cfg.proto p.1).verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encX (encProd encT (encProd encE encZ)))) encBool := by
  obtain ⟨f, hf, hreal⟩ := hver
  have hprep : ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z =>
        (p.1, encX p.2.1, encT p.2.2.1, encE p.2.2.2.1, encZ p.2.2.2.2))
      (encProd encUnary (encProd encX (encProd encT (encProd encE encZ))))
      (encProd (sigmaZKEncoding encX encT encE encZ).index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hf.comp hprep).of_enc_eq fun p =>
    congrArg encBool (hreal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).symm

private theorem isPPTOn_simComp {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hsim : SigmaProtocol.Simulator.IsPPT (sigmaZKEncoding encX encT encE encZ) simComp) :
    IsPPTOn (encProd encUnary (encProd encX encE)) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2) :=
  hsim.congr_enc (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun _ => rfl) fun p => by
    rw [ProbComp.eval_map, PMF.map_comp]
    rfl

private noncomputable def mkSimBounds {cfg : SigmaZKParams W X T E Z}
    {simComp : ℕ → X → E → ProbComp (T × Z)} (decX : Decoder encX) (decW : Decoder encW)
    (h : cfg.IsPPT simComp encX encT encE encZ) :
    SimBounds cfg simComp decX decW encT encE encZ :=
  have hc := h.sampleChallenge.length_le
  have hs := (isPPTOn_simComp h.sim).length_le
  have hx :=
    (zkIdealNetPort decX decW).replyDecoder.computableInPolyTime.polyBounded_length.exists_le
  { cc := hc.choose
    dc := hc.choose_spec.choose
    hc := fun κ e he => by simpa using hc.choose_spec.choose_spec κ e he
    cs := hs.choose
    ds := hs.choose_spec.choose
    hs := fun κ x e tz htz => hs.choose_spec.choose_spec (κ, x, e) tz htz
    cx := hx.choose
    dx := hx.choose_spec.choose
    hx := hx.choose_spec.choose_spec }

private theorem queryPayloadPred_decode (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (cq dq : ℕ)
    (hq : ∀ w : List Bool,
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        ((sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.decode w)).length ≤
        cq * (w.length + 1) ^ dq)
    (req : List Bool) :
    queryPayloadPred encX encT encE (cq * (req.length + 1) ^ dq)
      ((sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.decode req) := by
  have hb := hq req
  cases h : (sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.decode req with
  | inl _ => trivial
  | inr r =>
    rw [h] at hb
    rcases r with (_ | _ | ⟨x, t⟩ | _ | _) | (⟨i, e | _ | _⟩ | _) <;> try trivial
    · exact
        ⟨(length_encX_le_sigmaZKRealNetPort_deliverCommit decX decW decT decE decZ x t).trans hb,
         (length_encT_le_sigmaZKRealNetPort_deliverCommit decX decW decT decE decZ x t).trans hb⟩
    · exact (length_encE_le_sigmaZKRealNetPort_commit decX decW decT decE decZ i e).trans hb

private theorem sigmaZKSimCertificate_handle (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (h : cfg.IsPPT simComp encX encT encE encZ) (padK ds : ℕ) :
    let realP := sigmaZKRealNetPort decX decW decT decE decZ
    let wc := simStateWordCodec padK ds decX decT decE decZ
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net realP).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (sigmaZKSim cfg simComp) (WordInterface.net (zkIdealNetPort decX decW))
        (WordInterface.net realP) (fun _ _ => wc) x.1 x.2.1 x.2.2) := by
  let realP := sigmaZKRealNetPort decX decW decT decE decZ
  let wc := simStateWordCodec padK ds decX decT decE decZ
  have _ := realP.queryDecoder.computableInPolyTime
  have _ := computable_decodeToRaw padK ds decX decT decE decZ
  have _ := computable_rawToPadded (encX := encX) (encT := encT) (encE := encE) (encZ := encZ)
    padK ds
  exact (((isOraclePPTOn_sigmaZKSim_step decX decW decT decE decZ cfg
      (computable_verify h.verify) h.sampleChallenge (isPPTOn_simComp h.sim)).preprocess
      (input := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (prepare := fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        ⟨x.1, realP.queryDecoder.decode x.2.1.2, wc.decode x.2.2⟩)
      (by open scoped SigmaZKInternal in polytime [wc, encHandlerCall])).map
    (f := fun y : SigmaZKRealR X T E Z × SigmaZKSimState X T E Z =>
      (realP.reply y.1, wc.enc y.2))
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (by polytime [wc]))).congr fun _ _ _ _ => rfl

private theorem sigmaZKSimCertificate_preserve (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (B : SimBounds cfg simComp decX decW encT encE encZ) (cq dq : ℕ)
    (hq : ∀ w : List Bool,
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        ((sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.decode w)).length ≤
        cq * (w.length + 1) ^ dq)
    (p : PPTParam 2)
    (req : (WordInterface.net (sigmaZKRealNetPort decX decW decT decE decZ)).Channel × List Bool)
    (s : (sigmaZKSim cfg simComp p.secParam p.corrupted).State)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (sigmaZKSim cfg simComp) (WordInterface.net (zkIdealNetPort decX decW))
        (WordInterface.net (sigmaZKRealNetPort decX decW decT decE decZ))
        (fun _ _ => simStateWordCodec B.padK B.ds decX decT decE decZ) p req
        ((simStateWordCodec B.padK B.ds decX decT decE decZ).enc s))) :
    res.2.length ≤ ((simStateWordCodec B.padK B.ds decX decT decE decZ).enc s).length +
      B.growth p (cq * (req.2.length + 1) ^ dq) := by
  let realP := sigmaZKRealNetPort decX decW decT decE decZ
  let wc := simStateWordCodec B.padK B.ds decX decT decE decZ
  unfold wordHandle at hres
  dsimp only at hres
  obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle
          (realP.queryDecoder.decode req.2)).run s)) := by
    let s' : SigmaZKSimState X T E Z := s
    have hy0' : y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
          (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle
            (realP.queryDecoder.decode req.2)).run (wc.decode (wc.enc s')))) := hy0
    rwa [wc.decode_enc s'] at hy0'
  exact length_encSimState_of_rel (simStep_bounds decT decE decZ B p _ _
    (queryPayloadPred_decode decX decW decT decE decZ cq dq hq req.2) s y hy).1

/-- Uniform strict-PPT `PPTCertificate` for the straight-line simulator `sigmaZKSim cfg simComp`
over `zkIdealNetPort` and `sigmaZKRealNetPort` in this library's static-corruption, two-party,
pull-based word model (#8377, #5293; not Definition 6 of [Canetti2020]). Uses the pre-padded
state codec so additive state growth holds over arbitrary unbounded carrier types. -/
private noncomputable def sigmaZKSimCertificate (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (h : cfg.IsPPT simComp encX encT encE encZ) :
    PPTCertificate (sigmaZKSim cfg simComp)
      (WordInterface.net (zkIdealNetPort decX decW))
      (WordInterface.net (sigmaZKRealNetPort decX decW decT decE decZ)) :=
  let B := mkSimBounds decX decW h
  let realP := sigmaZKRealNetPort decX decW decT decE decZ
  let hqb := realP.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  let cq := hqb.choose
  let dq := hqb.choose_spec.choose
  let wc := simStateWordCodec B.padK B.ds decX decT decE decZ
  { codec _ _ := wc
    init := (ComputableInPolyTime.const (wc.enc {})).isPPTOn.congr fun _ => by
      simp only [sigmaZKSim]
      rfl
    normalize := (computable_rawToPadded B.padK B.ds).comp
      ((computable_decodeToRaw B.padK B.ds decX decT decE decZ).comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))
    handle := sigmaZKSimCertificate_handle cfg simComp decX decW decT decE decZ h B.padK B.ds
    growth p req := B.growth p (cq * (req.length + 1) ^ dq)
    growth_poly := by
      have hg := computable_simBounds_growth B (enc := encProd (encPPTParam 2) encBits)
        (fp := Prod.fst) (fmw := fun x : PPTParam 2 × List Bool => cq * (x.2.length + 1) ^ dq)
        (by polytime) (by polytime)
      simpa only [encUnary_apply, List.length_replicate] using hg.polyBounded_length
    preserve := sigmaZKSimCertificate_preserve cfg simComp decX decW decT decE decZ B cq dq
      hqb.choose_spec.choose_spec }

/-- `sigmaZKSim cfg simComp` is uniform strict PPT over `zkIdealNetPort` and `sigmaZKRealNetPort`
for arbitrary total decoders and any `cfg.IsPPT` (static-corruption, pull-based word model,
#8377 / #5293; not Definition 6 of [Canetti2020]). -/
theorem sigmaZKSim_isPPT (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (h : cfg.IsPPT simComp encX encT encE encZ) :
    (sigmaZKSim cfg simComp).IsPPT (zkIdealNetPort decX decW)
      (sigmaZKRealNetPort decX decW decT decE decZ) :=
  ⟨sigmaZKSimCertificate cfg simComp decX decW decT decE decZ h⟩

/-! ### General unbounded-carrier adversary admissibility and composed simulator certificate -/

/-- Structural admissibility predicate for a real-world `sigmaZKProtocol` adversary `A` over
arbitrary (possibly unbounded, e.g. `List`) carrier types (#8377, #5293). Constrains only `A`
itself (without mentioning `sigmaZKSim` or `compSim`).

**Excluded adversaries:**
* `steady` (reply-bound-independent additive state growth) excludes stateful adversaries that store
  received transcripts or opened challenges across activations.
* `sends` (uniform polynomial-time cap `sendCap κ req` on `deliverCommit` and `commit` payloads
  emitted by `A`'s unlowered handler across all states and untruncated oracle replies) excludes
  active adversaries whose injected `deliverCommit` or `commit` payload lengths depend on
  untruncated prior replies or stored state (even a stateless relay reading `(x, t)` via
  `readCommit` and immediately forwarding `deliverCommit x t` in the same activation). Queries
  `.deliverResp z` and `.inl (i, inp)` are unconstrained.

Unlike `SteadyAdversaryAdmissible` (#5293), which caps the total `WordInterface.requestCost` of
all outgoing queries, `SigmaZKAdversaryAdmissible` caps only `deliverCommit`/`commit` payloads, so
stateless relays forwarding `readResp` as `deliverResp` are admitted here.

Against `dummyAdversary`, `sigmaZKAdversaryAdmissible_dummy` holds unconditionally, so
`sigmaZKDummyWitness` in `Realize.lean` covers every strict-PPT environment `Z` and strict-PPT
sampler `draw` unconditionally. Removing this restriction for general adversaries is tracked in
#5293. -/
structure SigmaZKAdversaryAdmissible {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR) : Prop where
  /-- `A` has a strict-PPT certificate whose additive state-growth bound does not increase with
  `PPTParam.replyBound` (matching `PPTCertificate.exists_steady_of_subsingleton`). -/
  steady : ∃ cert : PPTCertificate A
      (WordInterface.net (sigmaZKRealNetPort decX decW decT decE decZ))
      (WordInterface.net control),
    ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
      cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req
  /-- Every `deliverCommit x t` and `commit e` query emitted by `A`'s unlowered handler on decoded
  control request `req` has encoded payload length at most `sendCap κ req` for a uniform
  polynomial-time computable `sendCap : ℕ → List Bool → ℕ`. -/
  sends : ∃ sendCap : ℕ → List Bool → ℕ,
    ComputableInPolyTime (fun x : ℕ × List Bool => sendCap x.1 x.2)
      (encProd encUnary encBits) encUnary ∧
    ∀ κ C (req : List Bool) (s : (A κ C).State),
      (((A κ C).handle (control.queryDecoder.decode req)).run s).QueriesSatisfy fun nq =>
        match nq with
        | .inr (.inl (.deliverCommit x t)) =>
            (encX x).length ≤ sendCap κ req ∧ (encT t).length ≤ sendCap κ req
        | .inr (.inr (.inl (_, .commit e))) => (encE e).length ≤ sendCap κ req
        | _ => True

/-- `dummyAdversary` satisfies `SigmaZKAdversaryAdmissible` unconditionally (#8377, #5293). -/
theorem sigmaZKAdversaryAdmissible_dummy (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    SigmaZKAdversaryAdmissible decX decW decT decE decZ
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))) where
  steady := by
    obtain ⟨c⟩ := Adversary.isPPT_dummyAdversary 2 (sigmaZKRealNetPort decX decW decT decE decZ)
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := by
    obtain ⟨cq, dq, hq⟩ :=
      (sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.computableInPolyTime
        |>.polyBounded_length.exists_le
    refine ⟨fun _ req => cq * (req.length + 1) ^ dq, by polytime, fun _ _ req _ => ?_⟩
    exact OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query
        (queryPayloadPred_decode decX decW decT decE decZ cq dq hq req))
      fun _ => OracleComp.QueriesSatisfy.pure _

/-- Composing `sigmaZKSim cfg simComp` with any `SigmaZKAdversaryAdmissible` adversary `A` yields a
uniform strict-PPT ideal adversary `compSim (sigmaZKSim cfg simComp) A` over arbitrary unbounded
carrier types (#8377, #5293; static-corruption, pull-based word model, not Definition 6 of
[Canetti2020]). -/
theorem isPPT_compSim_sigmaZKSim {AdvQ AdvR : Type}
    (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (h : cfg.IsPPT simComp encX encT encE encZ)
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : SigmaZKAdversaryAdmissible decX decW decT decE decZ control A) :
    (compSim (sigmaZKSim cfg simComp) A).IsPPT (zkIdealNetPort decX decW) control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨sendCap, hsendPoly, hsend⟩ := hA.sends
  let d := sigmaZKSimCertificate cfg simComp decX decW decT decE decZ h
  let B := mkSimBounds decX decW h
  have hbg := computable_simBounds_growth B (enc := encProd (encPPTParam 2) encBits)
    (fp := Prod.fst) (fmw := fun x : PPTParam 2 × List Bool => sendCap x.1.secParam x.2)
    (by polytime) (by polytime)
  have hbgPoly : PolyBounded
      (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => B.growth x.1 (sendCap x.1.secParam x.2)) := by
    simpa only [encUnary_apply, List.length_replicate] using hbg.polyBounded_length
  refine a.isPPT_comp_of_stepRel d hsteady
    (fun p req => queryPayloadPred encX encT encE (sendCap p.secParam req.2))
    (fun p req s => hsend p.secParam p.corrupted req.2 s)
    (fun p req => SimRel B p (sendCap p.secParam req.2))
    (fun p req s => SimRel.refl B p _ s)
    (fun _ _ => SimRel.trans)
    (fun p w => B.growth p (sendCap p.secParam w)) hbg ?_
    (fun p w => B.growth p (sendCap p.secParam w)) hbgPoly ?_
  · intro p req q s₀ s y hq hrel hy
    obtain ⟨hsRel, hsLen⟩ :=
      simStep_bounds decT decE decZ B p (sendCap p.secParam req.2) q hq s y hy
    exact ⟨hsRel, hsLen.trans (length_encSimState_of_rel (hrel.trans hsRel))⟩
  · intro _ _ _ _ hrel
    exact length_encSimState_of_rel hrel

end Certs

end Cslib.Crypto.Protocols.UC

end
