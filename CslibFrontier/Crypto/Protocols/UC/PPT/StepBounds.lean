/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates with Per-Step Growth Bounds

Library infrastructure (no cited result) for certifying composed word-state UC protocols:

* `PPTCertificate.ofDecoder` certifies a protocol machine whose state has a total `Decoder`, whose
  party step is deterministic and silent on corrupted parties, and whose network step is certified
  separately, with additive state growth `a * |request| + b`.
* `StepPolyBounded cert c d` bounds every reply and next encoded state of one activation by
  `c * (|request| + 1) ^ d` bits above the current encoded state. It holds for reply-bounded ideal
  functionalities, is preserved by `PPTCertificate.embedPair`, `PPTCertificate.routeCorrupt` and
  `parFinDepCert`, and suffices for steady composition.

The embedding `Protocol.embedPair` places a two-party protocol on two distinct parties of a fixed
party count `n ≥ 1`. All statements concern this library's static-corruption, pull-based word-port
model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofDecoder`: certificate for a decoder-backed protocol
  machine.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded`: polynomial-in-request reply and state-growth bound.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.embedPair`: certificate for `Protocol.embedPair`.

## Main results

* `Cslib.Crypto.Protocols.UC.StepPolyBounded.exists_ideal`: a reply-bounded strict-PPT ideal
  functionality has a step-bounded certificate.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded.embedPair`,
  `Cslib.Crypto.Protocols.UC.StepPolyBounded.routeCorrupt`,
  `Cslib.Crypto.Protocols.UC.StepPolyBounded.parFinDep`: closure under pair embedding, static
  corruption routing and finite parallel families.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded.isPPT_comp`: steady composition with a caller of
  polynomially bounded request cost.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private theorem mem_wordHandle_enc_iff {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {codec : StateCodec M} {p : PPTParam n} {req : iE.Channel × List Bool}
    {s : (M p.secParam p.corrupted).State} {res : List Bool × List Bool} :
    res ∈ OracleComp.support (wordHandle M iI iE codec p req
        ((codec p.secParam p.corrupted).enc s)) ↔
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)),
        (iE.reply (iE.decodeQuery req.1 req.2) y.1,
          (codec p.secParam p.corrupted).enc y.2) = res := by
  dsimp only [wordHandle]
  rw [(codec p.secParam p.corrupted).decode_enc, OracleComp.mem_supportWith_map_iff]

/-! ### Decoder-backed protocol machines -/

section OfDecoder

variable {n : ℕ} {ιI S In Out NetQ NetR : Type} {I : ιI → Type} {iI : WordInterface I}
  {encS : S ↪ List Bool} (dS : Decoder encS)
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR) (s₀ : S)
  (handle : ℕ → Finset (Fin n) → (q : (Fin n × In) ⊕ NetQ) →
    StateT S (ProbOracleComp I) (protocolSpec n In Out NetQ NetR q))
  (step : ℕ → Fin n × In → S → Option Out × S)

private theorem ofDecoder_branch {Q R ch : Type} [Finite ch] (port : WordPort Q R)
    {f : (PPTParam n × S) × Q → FunctionOracleComp iI.Channel (R × S)}
    (hf : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) port.query)
      (encProd port.reply encS) f) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (port.reply r.1, encS r.2)) <$>
          f ((x.1, dS.decode x.2.2), port.queryDecoder.decode x.2.1.2) := by
  have hsd := dS.computableInPolyTime
  have hqd := port.queryDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime (fun x : PPTParam n × (ch × List Bool) × List Bool =>
      ((x.1, dS.decode x.2.2), port.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd (encProd (encPPTParam n) encS) port.query) := by
    unfold encHandlerCall; realize_ppt
  have hR : ComputableInPolyTime port.reply port.reply encBits := .of_eq fun _ => rfl
  have hS : ComputableInPolyTime encS encS encBits := .of_eq fun _ => rfl
  exact (hf.preprocess hprep).map ((hR.comp (.fst _ _)).prod (hS.comp (.snd _ _)))

private theorem ofDecoder_handle
    (hparty : ∀ κ C q s, (handle κ C (.inl q)).run s =
      if q.1 ∈ C then pure (none, s) else pure (step κ q s))
    (hstep : ComputableInPolyTime
      (fun x : (PPTParam n × S) × (Fin n × In) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2) else step x.1.1.secParam x.2 x.1.2)
      (encProd (encProd (encPPTParam n) encS) party.query) (encProd party.reply encS))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) net.query)
      (encProd net.reply encS) fun x : (PPTParam n × S) × NetQ =>
        ProbOracleComp.lowerWith iI x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2)) :
    let iE := WordInterface.protocol party net
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI iE
          (fun _ _ => WordCodec.ofDecoder dS) x.1 x.2.1 x.2.2 := by
  intro iE
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI iE
      (fun _ _ => WordCodec.ofDecoder dS) x.1 (c, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine (ofDecoder_branch dS party hstep.isOraclePPTOn).congr
      fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    change _ = _ <$> ProbOracleComp.lowerWith iI p.replyBound
      ((handle p.secParam p.corrupted (.inl (party.queryDecoder.decode w))).run (dS.decode sw))
    rw [hparty]
    split_ifs <;> simp only [ProbOracleComp.lowerWith_pure, map_pure] <;> rfl
  · exact (ofDecoder_branch dS net hnet).congr fun _ _ _ _ => rfl

/-- Certificate for a protocol machine with a decoder-backed state `S`, a deterministic party step
that is silent on corrupted parties, and a network step certified by `hnet`. Every activation grows
the encoded state by at most `a * |request| + b` bits. -/
@[expose] noncomputable def PPTCertificate.ofDecoder (a b : ℕ)
    (hparty : ∀ κ C q s, (handle κ C (.inl q)).run s =
      if q.1 ∈ C then pure (none, s) else pure (step κ q s))
    (hstep : ComputableInPolyTime
      (fun x : (PPTParam n × S) × (Fin n × In) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2) else step x.1.1.secParam x.2 x.1.2)
      (encProd (encProd (encPPTParam n) encS) party.query) (encProd party.reply encS))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) net.query)
      (encProd net.reply encS) fun x : (PPTParam n × S) × NetQ =>
        ProbOracleComp.lowerWith iI x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2))
    (hstepLen : ∀ κ q s, (encS (step κ q s).2).length ≤
      (encS s).length + (a * (party.query q).length + b))
    (hnetLen : ∀ (p : PPTParam n) q s, ∀ y ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI p.replyBound
        ((handle p.secParam p.corrupted (.inr q)).run s)),
      (encS y.2).length ≤ (encS s).length + (a * (net.query q).length + b)) :
    PPTCertificate (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI (WordInterface.protocol party net) where
  codec _ _ := WordCodec.ofDecoder dS
  init := (isPPTOn_iff_encoded.mp (ComputableInPolyTime.const (encIn := encPPTParam n)
    (encOut := encS) s₀).isPPTOn).congr fun _ => rfl
  normalize := WordCodec.computable_normalize_ofDecoder dS
  growth _ w := a * ((party.query (party.queryDecoder.decode w)).length +
    (net.query (net.queryDecoder.decode w)).length) + b
  growth_poly := ((PolyBounded.const a).mul
    ((party.queryDecoder.computableInPolyTime.polyBounded_length.add
      net.queryDecoder.computableInPolyTime.polyBounded_length).comp (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add (.const b)
  handle := by exact ofDecoder_handle dS party net s₀ handle step hparty hstep hnet
  preserve p req s res hres := by
    obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        ((handle p.secParam p.corrupted (.inl (party.queryDecoder.decode w))).run s)) at hy
      rw [hparty] at hy
      split_ifs at hy <;> obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      · exact Nat.le_add_right _ _
      · exact (hstepLen p.secParam _ s).trans (by rw [Nat.mul_add]; dsimp only; omega)
    · refine (hnetLen p (net.queryDecoder.decode w) s y hy).trans ?_
      rw [Nat.mul_add]; dsimp only; omega

end OfDecoder

/-! ### Per-step polynomial bounds -/

/-- Every activation certified by `cert` produces a reply and a next encoded state of at most
`c * (|request| + 1) ^ d` bits above the current encoded state. -/
abbrev StepPolyBounded {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d : ℕ) : Prop :=
  ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State)
    (y : E q × (M p.secParam p.corrupted).State),
    y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (((M p.secParam p.corrupted).handle q).run s)) →
    (iE.reply q y.1).length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
        c * ((iE.request q).length + 1) ^ d ∧
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        ((cert.codec p.secParam p.corrupted).enc s).length + c * ((iE.request q).length + 1) ^ d

/-- `StepPolyBounded` is monotone in its coefficient and degree. -/
theorem StepPolyBounded.mono {n c₁ d₁ c₂ d₂ : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {cert : PPTCertificate M iI iE}
    (h : StepPolyBounded cert c₁ d₁) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    StepPolyBounded cert c₂ d₂ := fun p q s y hy => by
  obtain ⟨hr, hs⟩ := h p q s y hy
  have hle : c₁ * ((iE.request q).length + 1) ^ d₁ ≤ c₂ * ((iE.request q).length + 1) ^ d₂ :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  exact ⟨hr.trans (Nat.add_le_add_left hle _), hs.trans (Nat.add_le_add_left hle _)⟩

private theorem mem_support_of_lower_sample {α : Type} {lim : ℕ} {m : ProbComp α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (ProbOracleComp.sample m))) : y ∈ OracleComp.support m := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
    ProbOracleComp.support_sample] at h
  exact (ProbComp.support_eval m) ▸ h

/-- A strict-PPT ideal functionality whose supported replies have length at most
`cR * (|request| + 1)` has a `StepPolyBounded` certificate. -/
theorem StepPolyBounded.exists_ideal {n cR : ℕ} {In Out BackQ BackR : Type}
    {F : IdealFunctionality n In Out BackQ BackR}
    {party : WordPort (Fin n × In) (Option Out)} {backPort : WordPort BackQ BackR}
    (hF : F.IsPPT party backPort)
    (hin : ∀ i x s y, y ∈ OracleComp.support (F.onInput i x s) →
      (party.reply y.1).length ≤ cR * ((party.query (i, x)).length + 1))
    (hbk : ∀ bq s y, y ∈ OracleComp.support (F.onBackdoor bq s) →
      (backPort.reply y.1).length ≤ cR * ((backPort.query bq).length + 1)) :
    ∃ (c d : ℕ) (cert : PPTCertificate F.toProtocol WordInterface.empty
      (WordInterface.protocol party backPort)), StepPolyBounded cert c d := by
  obtain ⟨fc⟩ := hF
  obtain ⟨a, d, ha⟩ := fc.growth_poly.exists_le
  let iE := WordInterface.protocol party backPort
  refine ⟨a + cR, d + 1, fc.toProtocol, fun p q s y hy => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ ((Nat.mul_le_mul (Nat.le_add_left cR a)
      (Nat.le_self_pow d.succ_ne_zero _)).trans (Nat.le_add_left _ _))
    rcases q with ⟨i, x⟩ | bq
    exacts [hin i x s y (mem_support_of_lower_sample hy),
      hbk bq s y (mem_support_of_lower_sample hy)]
  · refine (fc.toProtocol.preserve p (iE.channel q, iE.request q) s
      (iE.reply q y.1, _) (mem_wordHandle_enc_iff.mpr
        (by rw [iE.decodeQuery_request q]; exact ⟨y, hy, rfl⟩))).trans (Nat.add_le_add_left ?_ _)
    exact (ha _).trans (Nat.mul_le_mul (Nat.le_add_right a cR)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)))

/-- Static corruption routing preserves `StepPolyBounded`, raising the coefficient and degree by
one to absorb the `WordPort.sum` tag bit. -/
theorem StepPolyBounded.routeCorrupt {n c d : ℕ} [NeZero n] {ιI In Out NetQ NetR : Type}
    {I : ιI → Type} {iI : WordInterface I}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {inPort : WordPort In Out} {netPort : WordPort NetQ NetR}
    {cert : PPTCertificate M iI (WordInterface.protocol (WordPort.party inPort) netPort)}
    (h : StepPolyBounded cert c d) :
    StepPolyBounded (cert.routeCorrupt (WordPort.computable_partyIndex inPort)) (c + 1) (d + 1) :=
  fun p _ s _ hy =>
    have h' := h.mono (Nat.le_succ c) (Nat.le_succ d) p
    routeCorrupt_step_bounds (M p.secParam p.corrupted) p.corrupted iI p.replyBound
      (WordPort.party inPort) netPort
      (fun s => ((cert.codec p.secParam p.corrupted).enc s).length)
      (fun L => (c + 1) * (L + 1) ^ (d + 1))
      (fun _ => Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d.succ_ne_zero) c.succ_pos)
      (Nat.zero_le _) hy
      (fun i x _ r s' hr => h' (.inl (i, x)) s (r, s') hr)
      (fun bq _ r s' hr => h' (.inr bq) s (r, s') hr)

/-- Lift uniform `StepPolyBounded` bounds across `parFinDepCert` at twice the coefficient. -/
theorem StepPolyBounded.parFinDep {n m c d : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    {certs : (j : Fin m) → PPTCertificate (M j) WordInterface.empty (iE j)}
    (h : ∀ j, StepPolyBounded (certs j) c d) :
    StepPolyBounded (parFinDepCert certs) (2 * c) d := fun p ⟨j, qj⟩ s y hy => by
  rw [show ((SSP.parFinDep fun k => M k p.secParam p.corrupted).handle ⟨j, qj⟩).run s = _ from
      SSP.parFinDep_handle (fun k => M k p.secParam p.corrupted) j qj s,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
  obtain ⟨yj, hyj, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨hr, hs⟩ := h j p qj (s j) yj hyj
  rw [parFinDepCert_codec]
  let cs := fun k => (certs k).codec p.secParam p.corrupted
  have hent : ((cs j).enc (s j)).length ≤ ((finPiCodec cs).enc s).length := by
    change ((cs j).enc (s j)).length ≤ (encFinFn m encBits fun k => (cs k).enc (s k)).length
    rw [length_encFinFn]
    simp only [encBits_apply]
    have hsj : 2 * ((cs j).enc (s j)).length + 1 ≤
        ∑ k : Fin m, (2 * ((cs k).enc (s k)).length + 1) :=
      Finset.single_le_sum (f := fun k => 2 * ((cs k).enc (s k)).length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have h2 : c * (((iE j).request qj).length + 1) ^ d ≤
      2 * c * (((iE j).request qj).length + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hr.trans (Nat.add_le_add hent h2),
    (length_finPiCodec_update_le cs s j yj.2 hs).trans (by rw [Nat.mul_assoc]; exact le_rfl)⟩

/-- Steady composition of a caller of polynomial request cost with a `StepPolyBounded` callee. -/
theorem StepPolyBounded.isPPT_comp {n c d : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    {callee : PPTCertificate D iI iJ} (h : StepPolyBounded callee c d)
    (caller : PPTCertificate A iJ iE)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      caller.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ caller.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  have hpow := (ComputableInPolyTime.unary_pow d).comp hbudget
  refine caller.isPPT_comp_of_steady_budget callee steady budget
    (fun p w => c * budget p w ^ d) hbudget (by realize_ppt) sends fun p w q s y hfit hy => ?_
  have hrate : c * ((iJ.request q).length + 1) ^ d ≤
      c * budget p w ^ d * ((iJ.request q).length + 1) :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hfit d)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨hr, hs⟩ := h p q s y hy
  exact ⟨hr.trans (Nat.add_le_add_left hrate _), hs.trans (Nat.add_le_add_left hrate _)⟩

/-! ### Embedding two-party protocols on a pair of parties -/

private def pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (p : PPTParam n) : PPTParam 2 :=
  ⟨p.secParam, p.replyBound, pairCorrupt p0 p1 hne p.corrupted⟩

private theorem computable_pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (pairParam p0 p1 hne) (encPPTParam n) (encPPTParam 2) := by
  have hc : ComputableInPolyTime (pairCorrupt p0 p1 hne)
      (encFinite (Finset (Fin n))) (encFinite (Finset (Fin 2))) := .of_finite _
  realize_ppt [pairParam]

private def remapPartyWord {n : ℕ} [NeZero n] {In Out : Type} (inPort : WordPort In Out)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (w : List Bool) : List Bool :=
  let q := (WordPort.party (n := n) inPort).queryDecoder.decode w
  match pairIndex p0 p1 hne q.1 with
  | some role => (WordPort.party (n := 2) inPort).query (role, q.2)
  | none => []

private theorem computable_remapPartyWord {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (remapPartyWord inPort p0 p1 hne) encBits encBits := by
  have hdec := (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime
  refine ((ComputableInPolyTime.fst _ _).comp hdec).finite_cases (branch := fun i w =>
      match pairIndex p0 p1 hne i with
      | some role => (WordPort.party (n := 2) inPort).query
          (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2)
      | none => []) fun i => ?_
  cases pairIndex p0 p1 hne i with
  | none => exact .const []
  | some role =>
    exact ((ComputableInPolyTime.const (encIn := encBits) (encOut := encFinEnum (Fin 2)) role).prod
      ((ComputableInPolyTime.snd _ _).comp hdec)).encoding_comp

private theorem length_partyQuery_two_le {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (role : Fin 2) (i : Fin n) (x : In) :
    ((WordPort.party (n := 2) inPort).query (role, x)).length ≤
      ((WordPort.party (n := n) inPort).query (i, x)).length + 2 := by
  have hr : role.val ≤ 1 := by omega
  change (encProd (encFinEnum (Fin 2)) inPort.query (role, x)).length ≤
    (encProd (encFinEnum (Fin n)) inPort.query (i, x)).length + 2
  enc_len [encFinEnum_fin_apply]

private theorem polyBounded_comp_prod {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {g : β → List Bool → ℕ}
    (hg : PolyBounded (fun x : β × List Bool => (encProd eB encBits x).length)
      (fun x => g x.1 x.2))
    {p : α → β} (hp : ComputableInPolyTime p eA eB)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    PolyBounded (fun x : α × List Bool => (encProd eA encBits x).length)
      (fun x => g (p x.1) (f x.2)) :=
  hg.comp (g := fun x : α × List Bool => (p x.1, f x.2))
    ((hp.comp (.fst eA encBits)).prod (hf.comp (.snd eA encBits))).polyBounded_length

private theorem decode_remap_party {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) {p0 p1 : Fin n} {hne : p0 ≠ p1} {w : List Bool} {role : Fin 2}
    (hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 =
      some role) :
    (WordPort.party (n := 2) inPort).queryDecoder.decode (remapPartyWord inPort p0 p1 hne w) =
      (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2) := by
  dsimp only [remapPartyWord]
  rw [hr]
  exact (WordPort.party (n := 2) inPort).queryDecoder.decode_enc _

private theorem handle_inl_congr {n : ℕ} {In Out NQ NR : Type}
    (M : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    {q₁ q₂ : Fin n × In} (h : q₁ = q₂) (s : M.State) :
    (M.handle (.inl q₁)).run s = (M.handle (.inl q₂)).run s := h ▸ rfl

private theorem embedPair_handle_ppt {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)) :
    let iN := WordInterface.protocol (WordPort.party (n := n) inPort) backPort
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (π.embedPair p0 p1 hne) WordInterface.empty iN
        (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 x.2.1 x.2.2) := by
  intro iN
  let E := encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits
  let pN := WordPort.party (n := n) inPort
  let pp := pairParam p0 p1 hne
  let ch2 := (WordInterface.protocol (WordPort.party (n := 2) inPort) backPort).Channel
  have hw : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      x.2.1.2) E encBits := by unfold E encHandlerCall; realize_ppt
  have hp : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      pp x.1) E (encPPTParam 2) := (computable_pairParam p0 p1 hne).comp (.fst _ _)
  have hs : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      x.2.2) E encBits := by unfold E encHandlerCall; realize_ppt
  have hrun (c : ch2) {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :=
    cert.handle.preprocess (hp.prod
      (((ComputableInPolyTime.const (encOut := encFinite ch2) c).prod (hf.comp hw)).prod hs))
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iN.Channel)
    (tag := fun x : PPTParam n × (iN.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (π.embedPair p0 p1 hne) WordInterface.empty iN
      (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 (ch, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin n))
      (tag := fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
        (pN.queryDecoder.decode x.2.1.2).1)
      ((ComputableInPolyTime.fst _ _).comp (pN.queryDecoder.computableInPolyTime.comp hw))
      (branch := fun i x => match pairIndex p0 p1 hne i with
        | some _ => wordHandle π WordInterface.empty
            (WordInterface.protocol (WordPort.party inPort) backPort) cert.codec (pp x.1)
            (.inl (), remapPartyWord inPort p0 p1 hne x.2.1.2) x.2.2
        | none => pure (pN.reply none, (cert.codec (pp x.1).secParam (pp x.1).corrupted).enc
            ((cert.codec (pp x.1).secParam (pp x.1).corrupted).decode x.2.2))) fun i => ?_).congr
      fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    · cases pairIndex p0 p1 hne i with
      | none =>
        exact ((ComputableInPolyTime.const (pN.reply none)).prod
          (cert.normalize.comp (hp.prod hs))).isOraclePPTOn
      | some _ => exact hrun (.inl ()) (computable_remapPartyWord inPort p0 p1 hne)
    · dsimp only [wordHandle, iN, pN, pp, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, Protocol.embedPair, pairParam, StateT.run]
      cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1
      · rfl
      · dsimp only
        rw [decode_remap_party inPort hr]
        rfl
  · exact (hrun (.inr ()) .id').congr fun _ _ _ _ => rfl

private theorem embedPair_preserve {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort))
    (p : PPTParam n)
    (req : (WordInterface.protocol (WordPort.party (n := n) inPort) backPort).Channel × List Bool)
    (s : (π.embedPair p0 p1 hne p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (π.embedPair p0 p1 hne) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)
      (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) p req
      ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s))) :
    res.2.length ≤ ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s).length +
      (cert.growth (pairParam p0 p1 hne p) req.2 +
        cert.growth (pairParam p0 p1 hne p) (remapPartyWord inPort p0 p1 hne req.2)) := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      Protocol.embedPair, StateT.run] at hy
    cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 with
    | none =>
      simp only [hr] at hy
      exact (WordInterface.eq_of_mem_lowerWith_pure hy) ▸ Nat.le_add_right _ _
    | some role =>
      simp only [hr] at hy
      refine (cert.preserve (pairParam p0 p1 hne p)
        (.inl (), remapPartyWord inPort p0 p1 hne w) s _ (mem_wordHandle_enc_iff.mpr ?_)).trans
        (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      exact ⟨y, handle_inl_congr (π p.secParam (pairCorrupt p0 p1 hne p.corrupted))
        (decode_remap_party inPort hr).symm s ▸ hy, rfl⟩
  · exact (cert.preserve (pairParam p0 p1 hne p) (.inr (), w) s res hres).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)

/-- Certificate for a two-party protocol embedded on distinct parties `p0`, `p1` of `n ≥ 1`, with
the two-party state codec at the restricted corruption set. -/
noncomputable def PPTCertificate.embedPair {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    {inPort : WordPort In Out} {backPort : WordPort NQ NR} {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort))
    (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    PPTCertificate (π.embedPair p0 p1 hne) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort) :=
  have hpp := computable_pairParam p0 p1 hne
  { codec := fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)
    init := cert.init.preprocess hpp
    handle := embedPair_handle_ppt inPort backPort p0 p1 hne cert
    normalize := cert.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert.growth (pairParam p0 p1 hne p) w +
      cert.growth (pairParam p0 p1 hne p) (remapPartyWord inPort p0 p1 hne w)
    growth_poly := (polyBounded_comp_prod cert.growth_poly hpp .id').add
      (polyBounded_comp_prod cert.growth_poly hpp (computable_remapPartyWord inPort p0 p1 hne))
    preserve := embedPair_preserve inPort backPort p0 p1 hne cert }

/-- Pair embedding preserves `StepPolyBounded`; the factor `3 ^ d` absorbs the longer encoding of
the two-party role index. -/
theorem StepPolyBounded.embedPair {n c d : ℕ} [NeZero n] {In Out NQ NR : Type}
    {inPort : WordPort In Out} {backPort : WordPort NQ NR} {π : Protocol 2 In Out NQ NR}
    {cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)}
    (h : StepPolyBounded cert c d) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    StepPolyBounded (cert.embedPair p0 p1 hne) (c * 3 ^ d) d := fun p q s y hy => by
  have hscale {k l : ℕ} (hkl : k ≤ l + 2) : c * (k + 1) ^ d ≤ c * 3 ^ d * (l + 1) ^ d := by
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [Protocol.embedPair] at hy
    cases hr : pairIndex p0 p1 hne i with
    | none =>
      simp only [hr] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    | some role =>
      simp only [hr] at hy
      obtain ⟨h1, h2⟩ := h (pairParam p0 p1 hne p) (.inl (role, x)) s y hy
      have hle := hscale (length_partyQuery_two_le inPort role i x)
      exact ⟨h1.trans (Nat.add_le_add_left hle _), h2.trans (Nat.add_le_add_left hle _)⟩
  · obtain ⟨h1, h2⟩ := h (pairParam p0 p1 hne p) (.inr bq) s y hy
    have hle := hscale (Nat.le_add_right (backPort.query bq).length 2)
    exact ⟨h1.trans (Nat.add_le_add_left hle _), h2.trans (Nat.add_le_add_left hle _)⟩

end Cslib.Crypto.Protocols.UC
