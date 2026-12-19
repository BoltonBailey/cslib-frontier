/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Per-activation length and state-growth bounds for `dhSim`

Internal building blocks for
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Certificates.lean`: extracts uniform
polynomial reply/order/share bounds from `descDecoder`, `F.computableInPolyTime_order`, and
`F.toPrimeOrderGroupFamily.exists_length_encode_le`, defines the transitive step invariant
`DhSimRel`, and proves the single-step bound `dhSim_step_bounds` shared by `isPPT_dhSim` and
`isPPT_compSim_dhSim` (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhSimBounds`, `Cslib.Crypto.Protocols.UC.mkDhSimBounds`: polynomial
  parameters bounding decoded `KeGroupStatus` descriptors, `F.order`, and encoded group elements.
* `Cslib.Crypto.Protocols.UC.DhSimRel`: transitive state-relation structure across arbitrarily many
  lowered calls to `dhSim F`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encDhSimState_of_rel`: additive encoded-state growth implied by
  `DhSimRel`.
* `Cslib.Crypto.Protocols.UC.slotLen_le_of_rel`: upper bound on encoded optional slot payloads
  under `DhSimRel`.
* `Cslib.Crypto.Protocols.UC.dhSim_step_bounds`: single-step state relation and reply-length bound
  for any lowered activation of `dhSim F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Polynomial constants bounding decoded backdoor replies, group-order bit-lengths, and encoded
group-element lengths for `F` and `descDecoder`. -/
structure DhSimBounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Type where
  /-- Leading coefficient of the backdoor reply-decoder output-length bound. -/
  cd : ℕ
  /-- Degree of the backdoor reply-decoder output-length bound. -/
  kd : ℕ
  /-- Decoded and re-encoded `dhIdealNetPort` reply length bound. -/
  hd : ∀ w : List Bool,
    ((dhIdealNetPort F descDecoder).reply
      ((dhIdealNetPort F descDecoder).replyDecoder.decode w)).length ≤ cd * (w.length + 1) ^ kd
  /-- Leading coefficient of the `F.order` bit-length bound. -/
  co : ℕ
  /-- Degree of the `F.order` bit-length bound. -/
  ko : ℕ
  /-- Binary length bound on `F.order d` in terms of `(F.encDesc d).length`. -/
  ho : ∀ d : F.Desc, (encNat (F.order d)).length ≤ co * ((F.encDesc d).length + 1) ^ ko
  /-- Leading coefficient of the group-element encoding-length bound. -/
  ce : ℕ
  /-- Degree of the group-element encoding-length bound. -/
  ke : ℕ
  /-- Length bound on `F.encode d x` in terms of `(F.encDesc d).length`. -/
  he : ∀ (d : F.Desc) (x : F.Carrier d),
    (F.encode d x).length ≤ ce * ((F.encDesc d).length + 1) ^ ke

/-- Extract a `DhSimBounds` record from the polynomial-time certificates of `descDecoder` and
`F`. -/
noncomputable def mkDhSimBounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : DhSimBounds F descDecoder :=
  have hd := (dhIdealNetPort F descDecoder).replyDecoder.computableInPolyTime
    |>.polyBounded_length.exists_le
  have ho := F.computableInPolyTime_order.polyBounded_length.exists_le
  have he := F.toPrimeOrderGroupFamily.exists_length_encode_le
  { cd := hd.choose
    kd := hd.choose_spec.choose
    hd := hd.choose_spec.choose_spec
    co := ho.choose
    ko := ho.choose_spec.choose
    ho := ho.choose_spec.choose_spec
    ce := he.choose
    ke := he.choose_spec.choose
    he := he.choose_spec.choose_spec }

/-- Upper bound on `(F.encDesc st.desc).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.descCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.cd * (b + 1) ^ B.kd

/-- Upper bound on `(encNat (F.order st.desc)).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.orderCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.co * (B.descCap b + 1) ^ B.ko

/-- Upper bound on `(shareWord F st.desc e).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.shareCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.ce * (B.descCap b + 1) ^ B.ke

private theorem slotMsg_length_le_encDhSimState (s : DhSimState) (i : Fin 2) :
    (encSilentOption encBits (s.auth.get i).msg).length ≤ (encDhSimState s).length := by
  have hslot : (encAuthSlot (s.auth.get i)).length ≤ (encDuplexState s.auth).length := by
    fin_cases i
    · exact encDuplexState_slot0_length_le s.auth
    · exact encDuplexState_slot1_length_le s.auth
  exact (encAuthSlot_msg_length_le (s.auth.get i)).trans
    (hslot.trans (encDhSimState_auth_length_le s))

/-- Transitive relation preserved across arbitrarily many lowered `dhSim` activations with send
payload bound `mw`: every field either stays equal to the starting state `s0` or fits inside the
uniform cap determined by `p` and `mw`. -/
structure DhSimRel {F : DecodablePrimeOrderGroupFamily} {descDecoder : Decoder F.encDesc}
    (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s0 s : DhSimState) : Prop where
  /-- Sampled exponents either match `s0.exps` or are stored within `B.orderCap p.replyBound`. -/
  exps : s.exps = s0.exps ∨
    ∃ e, s.exps = some e ∧
      (encNat e.exp0).length ≤ B.orderCap p.replyBound ∧
      (encNat e.exp1).length ≤ B.orderCap p.replyBound
  /-- Stored security parameter either matches `s0.auth.secParam` or equals `p.secParam`. -/
  secParam : s.auth.secParam = s0.auth.secParam ∨ s.auth.secParam = p.secParam
  /-- Each slot's message either matches `s0` or has length at most
  `max (B.shareCap p.replyBound) mw`. -/
  slotMsg : ∀ i : Fin 2, (s.auth.get i).msg = (s0.auth.get i).msg ∨
    ∃ m, (s.auth.get i).msg = some m ∧ m.length ≤ max (B.shareCap p.replyBound) mw

/-- Reflexivity of `DhSimRel`. -/
theorem DhSimRel.refl {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s : DhSimState) : DhSimRel B p mw s s :=
  { exps := .inl rfl, secParam := .inl rfl, slotMsg := fun _ => .inl rfl }

/-- Transitivity of `DhSimRel`. -/
theorem DhSimRel.trans {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s1 s2 : DhSimState} (h01 : DhSimRel B p mw s0 s1) (h12 : DhSimRel B p mw s1 s2) :
    DhSimRel B p mw s0 s2 where
  exps := h12.exps.elim (fun h => h ▸ h01.exps) .inr
  secParam := h12.secParam.elim (fun h => h ▸ h01.secParam) .inr
  slotMsg i := (h12.slotMsg i).elim (fun h => h ▸ h01.slotMsg i) .inr

/-- Additive encoded-state length bound deduced from `DhSimRel`. -/
theorem length_encDhSimState_of_rel {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s : DhSimState} (h : DhSimRel B p mw s0 s) :
    (encDhSimState s).length ≤ (encDhSimState s0).length +
      (6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
        6 * (max (B.shareCap p.replyBound) mw + 1)) := by
  have hexps : (encSilentOption encDhExps s.exps).length ≤
      (encSilentOption encDhExps s0.exps).length + (3 * B.orderCap p.replyBound + 2) := by
    rcases h.exps with heq | ⟨e, heq, h0, h1⟩
    · rw [heq]; omega
    · enc_len [heq, encDhExps_apply, encDhExpsFields]
  have hsp : (encNat s.auth.secParam).length ≤ (encNat s0.auth.secParam).length + p.secParam := by
    rcases h.secParam with heq | heq
    · rw [heq]; omega
    · rw [heq]; have := length_encNat_le_self p.secParam; omega
  have hslot (i : Fin 2) : (encAuthSlot (s.auth.get i)).length ≤
      (encAuthSlot (s0.auth.get i)).length + 2 * (max (B.shareCap p.replyBound) mw + 1) := by
    rw [length_encAuthSlot, length_encAuthSlot]
    rcases h.slotMsg i with heq | ⟨m, heq, hm⟩
    · rw [heq]; omega
    · enc_len [heq]
  have hs0 : (encAuthSlot s.auth.slot0).length ≤
      (encAuthSlot s0.auth.slot0).length + 2 * (max (B.shareCap p.replyBound) mw + 1) := hslot 0
  have hs1 : (encAuthSlot s.auth.slot1).length ≤
      (encAuthSlot s0.auth.slot1).length + 2 * (max (B.shareCap p.replyBound) mw + 1) := hslot 1
  enc_len [encDhSimState_apply, encDhSimStateFields, encDuplexState_apply, encDuplexStateFields]

/-- Upper bound on the encoded optional slot message lengths of `s` under `DhSimRel`. -/
theorem slotLen_le_of_rel {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s : DhSimState} (hrel : DhSimRel B p mw s0 s) :
    max (encSilentOption encBits s.auth.slot0.msg).length (encSilentOption encBits
      s.auth.slot1.msg).length ≤
      max (B.shareCap p.replyBound) mw + 1 + (encDhSimState s0).length := by
  have hslot (i : Fin 2) : (encSilentOption encBits (s.auth.get i).msg).length ≤
      max (B.shareCap p.replyBound) mw + 1 + (encDhSimState s0).length := by
    rcases hrel.slotMsg i with heq | ⟨m, heq, hm⟩
    · rw [heq]; have := slotMsg_length_le_encDhSimState s0 i; omega
    · enc_len [heq]
  exact max_le (hslot 0) (hslot 1)

private theorem decode_status_desc_le {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) (w : List Bool)
    {st : KeGroupStatus F}
    (h : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take b w) = .inr st) :
    (F.encDesc st.desc).length ≤ B.descCap b := by
  have h1 := length_encDesc_le_dhIdealNetPort_reply F descDecoder st
  rw [← h] at h1
  have h2 := B.hd (List.take b w)
  have h3 : ((List.take b w).length + 1) ^ B.kd ≤ (b + 1) ^ B.kd :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) B.kd
  exact h1.trans (h2.trans (Nat.mul_le_mul_left B.cd h3))

private theorem mem_support_status_bind {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {α : Type} (replyBound : ℕ)
    (k : KeGroupNetR F → ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) α) {y : α}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) replyBound
        (queryNet (.inr KeBackdoor.status) >>= k))) :
    ∃ w : List Bool,
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) replyBound
          (k ((dhIdealNetPort F descDecoder).replyDecoder.decode (List.take replyBound w)))) := by
  supp_cases hy [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] with
    ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, hy'⟩
  exact ⟨w, hy'⟩

private theorem dhSim_step_bounds_pure_small {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s : DhSimState) (r : DhRealR F) {y : DhRealR F × DhSimState}
    (hy : y ∈ OracleComp.support (pure (r, s) : FunctionOracleComp Unit _))
    (hr : ((dhRealNetPort F descDecoder).reply r).length ≤ 4) :
    DhSimRel B p mw s y.2 ∧
      ((dhRealNetPort F descDecoder).reply y.1).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (encSilentOption encBits s.auth.slot0.msg).length
            (encSilentOption encBits s.auth.slot1.msg).length + 4 := by
  supp_cases hy
  exact ⟨DhSimRel.refl B p mw s, by dsimp only; omega⟩

/-- Single-step invariant and reply-length bound for `DuplexState.routed`: preserves `secParam`,
adds only messages of length at most `mw`, and bounds the encoded duplex reply by the maximum slot
message encoding length plus `1`. -/
theorem duplexRouted_step_bounds (C : Finset (Fin 2)) (mw : ℕ)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (ha : ∀ k w, a = .inl (k, .send w) → w.length ≤ mw) (d : DuplexState) :
    let step := DuplexState.routed (fun _ _ => true) C a d
    step.2.secParam = d.secParam ∧
      (∀ i : Fin 2, (step.2.get i).msg = (d.get i).msg ∨
        ∃ m, (step.2.get i).msg = some m ∧ m.length ≤ mw) ∧
      (duplexNetPort.reply step.1).length ≤
        max (encSilentOption encBits d.slot0.msg).length (encSilentOption encBits
          d.slot1.msg).length + 1 := by
  have hslotMax (k : Fin 2) : (encSilentOption encBits (d.get k).msg).length ≤
      max (encSilentOption encBits d.slot0.msg).length (encSilentOption encBits
        d.slot1.msg).length := by
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  have htriv : d.secParam = d.secParam ∧
      (∀ i : Fin 2, (d.get i).msg = (d.get i).msg ∨
        ∃ m, (d.get i).msg = some m ∧ m.length ≤ mw) :=
    ⟨rfl, fun _ => .inl rfl⟩
  rcases a with ⟨k, x⟩ | ⟨k | k⟩
  · by_cases hk : k ∈ C
    · cases x with
      | send m =>
        have hsd : DuplexState.routed (fun _ _ => true) C (.inl (k, .send m)) d =
            (.inl none, d.set k ((d.get k).submit (fun _ => true) m)) := by
          simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
        dsimp only; rw [hsd]
        refine ⟨DuplexState.secParam_set _ _ _, fun i => ?_, ?_⟩
        · by_cases hik : i = k
          · subst hik; rw [DuplexState.get_set_self]
            cases hm : (d.get i).msg with
            | none => exact .inr ⟨m, by simp [AuthSlot.submit, hm], ha i m rfl⟩
            | some prev => exact .inl (by simp [AuthSlot.submit, hm])
          · exact .inl (by rw [DuplexState.get_set_of_ne _ hik])
        · enc_len [WordPort.sum, duplexPartyPort_reply]
      | recv =>
        have hsd : DuplexState.routed (fun _ _ => true) C (.inl (k, .recv)) d =
            (.inl (d.get (1 - k)).read, d) := by
          simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
        dsimp only; rw [hsd]
        refine ⟨htriv.1, htriv.2, ?_⟩
        have hrl : (encSilentOption encBits (d.get (1 - k)).read).length ≤
            (encSilentOption encBits (d.get (1 - k)).msg).length := by
          simp only [AuthSlot.read]
          split_ifs
          · exact le_rfl
          · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
        have hm := hslotMax (1 - k)
        enc_len [WordPort.sum, duplexPartyPort_reply]
    · have hsd : DuplexState.routed (fun _ _ => true) C (.inl (k, x)) d = (.inl none, d) := by
        simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
      dsimp only; rw [hsd]
      refine ⟨htriv.1, htriv.2, ?_⟩
      enc_len [WordPort.sum, duplexPartyPort_reply]
  · refine ⟨htriv.1, htriv.2, ?_⟩
    have hm := hslotMax k
    change (duplexNetPort.reply (.inr (d.get k).msg)).length ≤ _
    enc_len [WordPort.sum, duplexBackdoorPort_reply]
  · refine ⟨DuplexState.secParam_set _ _ _, fun i => ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik
        change ((d.set i (d.get i).release).get i).msg = _ ∨ _
        rw [DuplexState.get_set_self]
        exact .inl (by simp only [AuthSlot.release]; split_ifs <;> rfl)
      · exact .inl (by
          change ((d.set k (d.get k).release).get i).msg = _
          rw [DuplexState.get_set_of_ne _ hik])
    · change (duplexNetPort.reply (.inr none)).length ≤ _
      enc_len [WordPort.sum, duplexBackdoorPort_reply]

/-- Single-step invariant and reply-length bound for any supported outcome of a lowered `dhSim F`
activation whose `send` payload (if any) has length at most `mw`. -/
theorem dhSim_step_bounds {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (q : DhRealQ)
    (hq : match q with | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw | _ => True)
    (s : DhSimState) (y : DhRealR F × DhSimState)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
        (((dhSim F p.secParam p.corrupted).handle q).run s))) :
    DhSimRel B p mw s y.2 ∧
      ((dhRealNetPort F descDecoder).reply y.1).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (encSilentOption encBits s.auth.slot0.msg).length
            (encSilentOption encBits s.auth.slot1.msg).length + 4 := by
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · exact dhSim_step_bounds_pure_small B p mw s _ hy (by simp [WordPort.sum])
  · obtain ⟨w, hy'⟩ := mem_support_status_bind (descDecoder := descDecoder) p.replyBound _ hy
    cases hdec : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w)
    case inl =>
      exact dhSim_step_bounds_pure_small B p mw s _ (hdec ▸ hy') (by simp [WordPort.sum])
    case inr st =>
      supp_cases hy' [hdec, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      have hdl := decode_status_desc_le B p.replyBound w hdec
      refine ⟨DhSimRel.refl B p mw s, ?_⟩
      enc_len [WordPort.sum, dhRawNetPort_reply]
  · obtain ⟨w, hy'⟩ := mem_support_status_bind (descDecoder := descDecoder) p.replyBound _ hy
    rcases hdec : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w) with
      _ | st
    · exact dhSim_step_bounds_pure_small B p mw s _ (hdec ▸ hy') (by simp [WordPort.sum])
    · supp_cases hy' [hdec, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] with ⟨e, he', -, -, rfl⟩
      rw [← OracleComp.support, ProbOracleComp.support_sample] at he'
      have hdl := decode_status_desc_le B p.replyBound w hdec
      have hord : (encNat (F.order st.desc)).length ≤ B.orderCap p.replyBound :=
        (B.ho st.desc).trans (Nat.mul_le_mul_left B.co
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) B.ko))
      obtain ⟨hlt0, hlt1⟩ := mem_support_dhResolveExps he'
      have he0 : (encNat e.exp0).length ≤ B.orderCap p.replyBound :=
        (length_encNat_mono (Nat.le_of_lt hlt0)).trans hord
      have he1 : (encNat e.exp1).length ≤ B.orderCap p.replyBound :=
        (length_encNat_mono (Nat.le_of_lt hlt1)).trans hord
      have hshare (i : Fin 2) :
          (shareWord F st.desc (e.get i)).length ≤ B.shareCap p.replyBound := by
        rw [shareWord_eq_encode]
        exact (B.he st.desc _).trans (Nat.mul_le_mul_left B.ce
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) B.ke))
      set auth₁ := dhSyncAuth F p.corrupted st e { s.auth with secParam := p.secParam }
      have hauth1_msg (i : Fin 2) : (auth₁.get i).msg = (s.auth.get i).msg ∨
          ∃ m, (auth₁.get i).msg = some m ∧ m.length ≤ B.shareCap p.replyBound := by
        dsimp only [auth₁]
        rw [dhSyncAuth_get]
        have hbase :
            ({ s.auth with secParam := p.secParam } : DuplexState).get i = s.auth.get i := by
          fin_cases i <;> rfl
        rw [hbase]
        split_ifs
        · cases hm : (s.auth.get i).msg with
          | none =>
            exact .inr ⟨shareWord F st.desc (e.get i), by simp [AuthSlot.submit, hm], hshare i⟩
          | some prev => exact .inl (by simp [AuthSlot.submit, hm])
        · exact .inl rfl
      have hauth1_len (i : Fin 2) : (encSilentOption encBits (auth₁.get i).msg).length ≤
          B.shareCap p.replyBound + 1 +
            max (encSilentOption encBits s.auth.slot0.msg).length
              (encSilentOption encBits s.auth.slot1.msg).length := by
        rcases hauth1_msg i with heq | ⟨m, heq, hm⟩
        · rw [heq]
          fin_cases i
          · change (encSilentOption encBits s.auth.slot0.msg).length ≤ _; omega
          · change (encSilentOption encBits s.auth.slot1.msg).length ≤ _; omega
        · enc_len [heq]
      have hauth1_sp : auth₁.secParam = p.secParam := dhSyncAuth_secParam ..
      have ha : ∀ k m, a = .inl (k, .send m) → m.length ≤ mw := fun k m h => by
        subst h; exact hq
      obtain ⟨hsp, hmsg, hrep⟩ := duplexRouted_step_bounds p.corrupted mw a ha auth₁
      refine ⟨{
        exps := .inr ⟨e, rfl, he0, he1⟩
        secParam := .inr (hsp.trans hauth1_sp)
        slotMsg := fun i => (hmsg i).elim
          (fun h => (hauth1_msg i).elim (fun h' => .inl (h.trans h'))
            (fun ⟨m, h', hm⟩ => .inr ⟨m, h.trans h', hm.trans (le_max_left _ _)⟩))
          (fun ⟨m, h, hm⟩ => .inr ⟨m, h, hm.trans (le_max_right _ _)⟩) }, ?_⟩
      have h0 : (encSilentOption encBits auth₁.slot0.msg).length ≤ _ := hauth1_len 0
      have h1 : (encSilentOption encBits auth₁.slot1.msg).length ≤ _ := hauth1_len 1
      change ((dhRealNetPort F descDecoder).reply (.inr (.inr _))).length ≤ _
      enc_len [WordPort.sum, dhRawNetPort_reply] at hrep ⊢

end Cslib.Crypto.Protocols.UC
