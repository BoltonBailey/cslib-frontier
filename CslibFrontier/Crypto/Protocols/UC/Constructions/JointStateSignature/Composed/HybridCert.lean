/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Ports and hybrid-parent certificates for plain-model JUC signatures

Defines the composed plain-model protocol `jucSigPlainProtocol m S` and its routed network word
port `jucSigPlainNetPort m`, the strict-PPT certificate `jucSigHybrid_isPPT`, and the unconditional
reachable parent reply cap `jucSigHybrid_parentCap` (via `RepliesFitOn.of_inv`). Reuses exported
`encSigSlots` / `sigSlotsDecoder` from `UCSignature.Ports` and `WordPort.isOraclePPTOn_netCall`
from `UC.PortCodec`. No simulator proof dependencies enter this module.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Protocol and word-port abbreviations -/

/-- Routed network queries of `jucSigPlainProtocol m S`. -/
abbrev JucPlainRoutedQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ)

/-- Routed network replies of `jucSigPlainProtocol m S`. -/
abbrev JucPlainRoutedR : Type :=
  RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput Unit)

/-- Plain-model joint-state multi-session signature protocol obtained by composing
`jucSigHybrid m` with `sigProtocol S` (zero ideal subroutines). -/
abbrev jucSigPlainProtocol (m : ℕ) (S : WordSignatureScheme) :
    Protocol 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) :=
  compose (jucSigHybrid m) (sigProtocol S)

/-- Routed network word port of `jucSigPlainProtocol m S`, built via
`Computational.outerNetPort` to match `jucRealNetPort m` on outer queries and `sigRealNetPort`
on child queries. -/
abbrev jucSigPlainNetPort (m : ℕ) [NeZero m] : WordPort (JucPlainRoutedQ m) JucPlainRoutedR :=
  Computational.outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort sigTickPort

/-- Party replies on `jucSigPlainNetPort` add a 1-bit routing tag. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucSigPlainNetPort_reply_inl (m : ℕ) [NeZero m] (o : Option SigOutput) :
    ((jucSigPlainNetPort m).reply (.inl o)).length = (sigPartyPort.reply o).length + 1 := rfl

/-- Outer scheduling tick replies on `jucSigPlainNetPort` have length `2`. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucSigPlainNetPort_reply_inr_inl (m : ℕ) [NeZero m] (u : Unit) :
    ((jucSigPlainNetPort m).reply (.inr (.inl u))).length = 2 := rfl

/-- Child-protocol replies on `jucSigPlainNetPort` add a 2-bit routing tag. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucSigPlainNetPort_reply_inr_inr (m : ℕ) [NeZero m]
    (r : RoutedNetR SigOutput Unit) :
    ((jucSigPlainNetPort m).reply (.inr (.inr r))).length = (sigRealNetPort.reply r).length + 2 :=
  rfl

/-! ### State encoding and strict-PPT certificate for `jucSigHybrid m` -/

section JucHybridPPT

private enc_structure encJucSide (m : ℕ) : JucSide m where
  slots : (encFinFn m encSigSlots),
  active : (encOption (encFinEnum (Fin m)))

private enc_structure encJucState (m : ℕ) : JucState m where
  side : (encFinFn 2 (encJucSide m)),
  keys : (encFinFn m (encOption encBits))

private def decFinEnum (m : ℕ) [NeZero m] (w : List Bool) : Fin m :=
  ⟨w.length % m, Nat.mod_lt _ (NeZero.pos m)⟩

private theorem decFinEnum_enc (m : ℕ) [NeZero m] (i : Fin m) :
    decFinEnum m (encFinEnum (Fin m) i) = i := by
  ext; simp [decFinEnum, encFinEnum_fin_apply, Nat.mod_eq_of_lt i.isLt]

private def decFinFn (m : ℕ) {α : Type} (dec : List Bool → α) (dflt : α)
    (w : List Bool) : Fin m → α :=
  fun i => ((frames w).map dec).getD i.val dflt

private theorem decFinFn_enc (m : ℕ) {α : Type} {enc : α ↪ List Bool}
    {dec : List Bool → α} (hdec : ∀ a, dec (enc a) = a) (dflt : α) (f : Fin m → α) :
    decFinFn m dec dflt (encFinFn m enc f) = f := by
  funext i
  simp only [decFinFn, encFinFn_apply, frames_encList, List.map_map, Function.comp_def, hdec,
    List.map_id', List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some]

@[local fun_prop]
private theorem computable_decFinFn (m : ℕ) {α : Type} {enc : α ↪ List Bool}
    {dec : List Bool → α} (hc : ComputableInPolyTime dec encBits enc) (dflt : α) :
    ComputableInPolyTime (decFinFn m dec dflt) encBits (encFinFn m enc) :=
  ComputableInPolyTime.finFn fun i => by
    have hf := computableInPolyTime_frames
    realize_ppt [decFinFn]

private def decOptFin (m : ℕ) [NeZero m] (w : List Bool) : Option (Fin m) :=
  if w.isEmpty then none else some (decFinEnum m w.tail)

private theorem decOptFin_enc (m : ℕ) [NeZero m] (o : Option (Fin m)) :
    decOptFin m (encOption (encFinEnum (Fin m)) o) = o := by
  cases o with
  | none => rfl
  | some i =>
    simp only [decOptFin, encOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons, decFinEnum_enc]

private def decJucSide (m : ℕ) [NeZero m] (w : List Bool) : JucSide m :=
  ⟨decFinFn m sigSlotsDecoder.decode {} (undelimit w), decOptFin m (dropDelimited w)⟩

private theorem decJucSide_enc (m : ℕ) [NeZero m] (d : JucSide m) :
    decJucSide m (encJucSide m d) = d := by
  cases d
  simp only [decJucSide, encJucSide_apply, encJucSideFields, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append,
    decFinFn_enc m sigSlotsDecoder.decode_enc, decOptFin_enc]

private def jucStateCodec (m : ℕ) [NeZero m] : WordCodec (JucState m) where
  enc := encJucState m
  decode w :=
    ⟨decFinFn 2 (decJucSide m) {} (undelimit w),
      decFinFn m (Decoder.option Decoder.bits).decode none (dropDelimited w)⟩
  decode_enc s := by
    cases s
    simp only [encJucState_apply, encJucStateFields, encProd_apply,
      undelimit_delimit_append, dropDelimited_delimit_append,
      decFinFn_enc 2 (decJucSide_enc m), decFinFn_enc m (Decoder.option Decoder.bits).decode_enc]

@[local fun_prop]
private theorem computable_decFinEnum (m : ℕ) [NeZero m] :
    ComputableInPolyTime (decFinEnum m) encBits (encFinEnum (Fin m)) :=
  (ComputableInPolyTime.unary_finMod (NeZero.pos m) (encFinEnum (Fin m))).comp
    ComputableInPolyTime.length_bits

@[local fun_prop]
private theorem computable_decOptFin (m : ℕ) [NeZero m] :
    ComputableInPolyTime (decOptFin m) encBits (encOption (encFinEnum (Fin m))) := by
  realize_ppt [decOptFin]

@[local fun_prop]
private theorem computable_decJucSide (m : ℕ) [NeZero m] :
    ComputableInPolyTime (decJucSide m) encBits (encJucSide m) := by
  realize_ppt [decJucSide]

@[local fun_prop]
private theorem computable_jucStateCodec_decode (m : ℕ) [NeZero m] {γ : Type}
    {encIn : γ ↪ List Bool} {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => (jucStateCodec m).decode (w a)) encIn (encJucState m) := by
  realize_ppt [jucStateCodec]

@[local fun_prop]
private theorem computable_finFn_update {k : ℕ} {α γ : Type}
    {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {f : γ → Fin k → α} {j : γ → Fin k} {v : γ → α}
    (hf : ComputableInPolyTime f encIn (encFinFn k enc))
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin k)))
    (hv : ComputableInPolyTime v encIn enc) :
    ComputableInPolyTime (fun a => Function.update (f a) (j a) (v a)) encIn (encFinFn k enc) :=
  hj.finite_cases (branch := fun j₀ a => Function.update (f a) j₀ (v a)) fun j₀ =>
    ComputableInPolyTime.finFn fun i => by
      by_cases h : i = j₀
      · subst h; exact hv.of_enc_eq fun a => by simp
      · exact ((ComputableInPolyTime.finFn_apply enc i).comp hf).of_enc_eq fun a => by
          simp [Function.update_of_ne h]

@[local fun_prop]
private theorem computable_jucSide_slots_apply {m : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → JucSide m} {j : γ → Fin m}
    (hd : ComputableInPolyTime d encIn (encJucSide m))
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin m))) :
    ComputableInPolyTime (fun a => (d a).slots (j a)) encIn encSigSlots :=
  ComputableInPolyTime.finFn_apply' (encJucSide_slots_polyTime m hd) hj

@[local fun_prop]
private theorem computable_jucState_side_apply {m : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → JucState m} {i : γ → Fin 2}
    (hs : ComputableInPolyTime s encIn (encJucState m))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun a => (s a).side (i a)) encIn (encJucSide m) :=
  ComputableInPolyTime.finFn_apply' (encJucState_side_polyTime m hs) hi

@[local fun_prop]
private theorem computable_jucState_keys_apply {m : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → JucState m} {j : γ → Fin m}
    (hs : ComputableInPolyTime s encIn (encJucState m))
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin m))) :
    ComputableInPolyTime (fun a => (s a).keys (j a)) encIn (encOption encBits) :=
  ComputableInPolyTime.finFn_apply' (encJucState_keys_polyTime m hs) hj

@[local fun_prop]
private theorem computable_subSessionInput_ssid (m : ℕ) [NeZero m] {γ : Type}
    {encIn : γ ↪ List Bool} {r : γ → SubSessionInput (Fin m) SigInput}
    (hr : ComputableInPolyTime r encIn (jucIOPort m).query) :
    ComputableInPolyTime (fun a => (r a).ssid) encIn (encFinEnum (Fin m)) :=
  (ComputableInPolyTime.fst (encFinEnum (Fin m)) sigIOPort.query).comp
    (hr.of_enc_eq fun _ => rfl)

@[local fun_prop]
private theorem computable_subSessionInput_input (m : ℕ) [NeZero m] {γ : Type}
    {encIn : γ ↪ List Bool} {r : γ → SubSessionInput (Fin m) SigInput}
    (hr : ComputableInPolyTime r encIn (jucIOPort m).query) :
    ComputableInPolyTime (fun a => (r a).input) encIn sigIOPort.query :=
  (ComputableInPolyTime.snd (encFinEnum (Fin m)) sigIOPort.query).comp
    (hr.of_enc_eq fun _ => rfl)

@[local fun_prop]
private theorem computable_sigSlots_onSigner_comp {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → SigSlots} {vk : γ → Option (List Bool)} {x : γ → SigInput}
    (hp : ComputableInPolyTime p encIn encSigSlots)
    (hvk : ComputableInPolyTime vk encIn (encOption encBits))
    (hx : ComputableInPolyTime x encIn sigIOPort.query) :
    ComputableInPolyTime (fun a => (p a).onSigner (vk a) (x a)) encIn
      (encProd sigPartyPort.reply encSigSlots) :=
  computable_sigSlots_onSigner.comp ((hp.prod hvk).prod hx)

@[local fun_prop]
private theorem computable_sigSlots_onVerifier_comp {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → SigSlots} {x : γ → SigInput}
    (hp : ComputableInPolyTime p encIn encSigSlots)
    (hx : ComputableInPolyTime x encIn sigIOPort.query) :
    ComputableInPolyTime (fun a => (p a).onVerifier (x a)) encIn
      (encProd sigPartyPort.reply encSigSlots) :=
  computable_sigSlots_onVerifier.comp (hp.prod hx)

@[local fun_prop]
private theorem computable_sigKeyOf {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Option SigOutput} (hr : ComputableInPolyTime r encIn sigPartyPort.reply) :
    ComputableInPolyTime (fun a => sigKeyOf (r a)) encIn (encOption encBits) := by
  have _ := encSigOutput_key_payload?_polyTime
  exact (by realize_ppt : ComputableInPolyTime
    (fun a => (r a).elim none encSigOutput_key_payload?) encIn (encOption encBits)).of_enc_eq
    fun a => by rcases r a with _ | (_ | _ | _) <;> rfl

@[local fun_prop]
private theorem computable_sigSlots_deliver :
    ComputableInPolyTime (fun p : SigSlots × SigOutput => p.1.deliver p.2)
      (encProd encSigSlots sigIOPort.reply) encSigSlots := by
  change ComputableInPolyTime _ (encProd encSigSlots encSigOutput) encSigSlots
  refine (encSigOutput_elim_polyTime
    (g0 := fun p : SigSlots × List Bool => p.1.deliver (.key p.2))
    (g1 := fun p : SigSlots × List Bool => p.1.deliver (.signature p.2))
    (g2 := fun p : SigSlots × Bool => p.1.deliver (.verified p.2))
    ?_ ?_ ?_).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl
  · realize_ppt [SigSlots.deliver]
  · realize_ppt [SigSlots.deliver]
  · realize_ppt [SigSlots.deliver]

@[local fun_prop]
private theorem computable_jucSide_collect (m : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → JucSide m} {r : γ → Option SigOutput}
    (hd : ComputableInPolyTime d encIn (encJucSide m))
    (hr : ComputableInPolyTime r encIn sigPartyPort.reply) :
    ComputableInPolyTime (fun a => (d a).collect (r a)) encIn (encJucSide m) := by
  realize_ppt [JucSide.collect]

@[local fun_prop]
private theorem computable_jucSide_next (m : ℕ) (i : Fin 2) (j : Fin m) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → JucSide m}
    (hd : ComputableInPolyTime d encIn (encJucSide m)) :
    ComputableInPolyTime (fun a => (d a).next i j) encIn (encOption sigIOPort.query) := by
  change ComputableInPolyTime _ encIn (encOption encSigInput)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · refine (show ComputableInPolyTime (fun a =>
        if !(d a).active.isSome then ((d a).slots j).pendingSign.map fun w => .sign (tagSession j w)
        else none) encIn (encOption encSigInput) by
      realize_ppt [tagSession]).of_enc_eq fun a => by
      cases h : ((d a).slots j).pendingSign <;> cases ha : (d a).active <;>
        simp [JucSide.next, SigSlots.unanswered, tagInput, h, ha]
  · refine (show ComputableInPolyTime (fun a =>
        if !(d a).active.isSome then
          ((d a).slots j).pendingVerify.map fun t => .verify t.1 (tagSession j t.2.1) t.2.2
        else none) encIn (encOption encSigInput) by
      realize_ppt [tagSession]).of_enc_eq fun a => by
      cases h : ((d a).slots j).pendingVerify <;> cases ha : (d a).active <;>
        simp [JucSide.next, SigSlots.unanswered, tagInput, h, ha]

@[local fun_prop]
private theorem computable_jucState_onParty (m : ℕ) [NeZero m] (i : Fin 2) {γ : Type}
    {encIn : γ ↪ List Bool} {s : γ → JucState m} {r : γ → Option SigOutput}
    {req : γ → SubSessionInput (Fin m) SigInput}
    (hs : ComputableInPolyTime s encIn (encJucState m))
    (hr : ComputableInPolyTime r encIn sigPartyPort.reply)
    (hreq : ComputableInPolyTime req encIn (jucIOPort m).query) :
    ComputableInPolyTime (fun a => (s a).onParty (r a) i (req a))
      encIn (encProd sigPartyPort.reply (encJucState m)) := by
  fin_cases i <;> realize_ppt [JucState.onParty, SigSlots.onInput]

@[local fun_prop]
private theorem computable_jucState_fetchKey (m : ℕ) (j : Fin m) {γ : Type}
    {encIn : γ ↪ List Bool} {s : γ → JucState m} {r : γ → Option SigOutput}
    {k : γ → Option (List Bool)}
    (hs : ComputableInPolyTime s encIn (encJucState m))
    (hr : ComputableInPolyTime r encIn sigPartyPort.reply)
    (hk : ComputableInPolyTime k encIn (encOption encBits)) :
    ComputableInPolyTime (fun a => (s a).fetchKey (r a) j (k a)) encIn (encJucState m) := by
  refine (show ComputableInPolyTime (fun a =>
      let d := ((s a).side 0).collect (r a)
      (k a).elim { s a with side := Function.update (s a).side 0 d } fun pk =>
        let sl := d.slots j
        { side := Function.update (s a).side 0
            { d with slots := Function.update d.slots j { sl with keyGenPending := false } }
          keys := Function.update (s a).keys j (some pk) }) encIn (encJucState m) by
    realize_ppt).of_enc_eq fun a => by cases k a <;> rfl

/-! ### Length growth of `jucStateCodec m` -/

private theorem length_encFinFn_update_add_le {k : ℕ} {α : Type} (enc : α ↪ List Bool)
    (f : Fin k → α) (j : Fin k) (v : α) (δ : ℕ)
    (h : (enc v).length ≤ (enc (f j)).length + δ) :
    (encFinFn k enc (Function.update f j v)).length ≤ (encFinFn k enc f).length + 2 * δ := by
  classical
  rw [length_encFinFn, length_encFinFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have heq : ∑ i ∈ Finset.univ.erase j, (2 * (enc (Function.update f j v i)).length + 1) =
      ∑ i ∈ Finset.univ.erase j, (2 * (enc (f i)).length + 1) :=
    Finset.sum_congr rfl fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq, Function.update_self]; omega

private theorem length_encSigSlots (p : SigSlots) :
    (encSigSlots p).length =
      6 + 2 * (encOption encBits p.pendingSign).length +
        2 * (encOption encBits p.sigOut).length +
        2 * (encOption encSigVerifyTriple p.pendingVerify).length +
        (encOption encBool p.verifyOut).length := by
  enc_len [encSigSlots_apply, encSigSlotsFields, encSigVerifyTriple]

private theorem length_encSigSlots_deliver_le (p : SigSlots) (out : SigOutput) :
    (encSigSlots (p.deliver out)).length ≤
      (encSigSlots p).length + 2 * (sigIOPort.reply out).length + 4 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  rcases out with pk | sig | ok <;>
    simp only [SigSlots.deliver, length_encSigSlots, encOption_some, encOption_none,
      List.length_cons, List.length_nil, hbits, hb, juc_simps] <;> omega

private theorem length_encJucSide_collect_le {m : ℕ} (d : JucSide m) (r : Option SigOutput) :
    (encJucSide m (d.collect r)).length ≤
      (encJucSide m d).length + 8 * (sigPartyPort.reply r).length + 16 := by
  rcases r with _ | out
  · simp; omega
  · cases ha : d.active with
    | none => simp [ha]; omega
    | some a =>
      have h1 := length_encFinFn_update_add_le encSigSlots d.slots a ((d.slots a).deliver out)
        (2 * (sigIOPort.reply out).length + 4) (length_encSigSlots_deliver_le (d.slots a) out)
      enc_len [JucSide.collect_some ha, ha, juc_simps, encJucSide_apply, encJucSideFields,
        encOption_none]

private theorem length_encSigSlots_onInput_le (p : SigSlots) (vk : Option (List Bool))
    (i : Fin 2) (x : SigInput) :
    (encSigSlots (p.onInput vk i x).2).length ≤
      (encSigSlots p).length + 2 * (sigIOPort.query x).length + 4 := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner, length_encSigSlots] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil, hbits])
    all_goals try omega
    have : (sigIOPort.query (.sign msg)).length = msg.length + 3 := rfl; omega
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SigSlots.onVerifier, length_encSigSlots] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil])
    all_goals try omega
    have : (sigIOPort.query (.verify pk msg sig)).length =
        (encSigVerifyTriple (pk, msg, sig)).length + 5 := rfl; omega

private theorem length_encJucState_updateSide_le {m : ℕ} (s : JucState m) (i : Fin 2)
    (d : JucSide m) (δ : ℕ) (hd : (encJucSide m d).length ≤ (encJucSide m (s.side i)).length + δ) :
    (encJucState m { s with side := Function.update s.side i d }).length ≤
      (encJucState m s).length + 4 * δ := by
  have h := length_encFinFn_update_add_le (encJucSide m) s.side i d δ hd
  enc_len [encJucState_apply, encJucStateFields]

private theorem length_encJucSide_updateSlots_le {m : ℕ} (d : JucSide m)
    (slots' : Fin m → SigSlots) (δ : ℕ)
    (h : (encFinFn m encSigSlots slots').length ≤ (encFinFn m encSigSlots d.slots).length + δ) :
    (encJucSide m { d with slots := slots' }).length ≤ (encJucSide m d).length + 2 * δ := by
  enc_len [encJucSide_apply, encJucSideFields]

private theorem length_encJucState_onParty_le {m : ℕ} [NeZero m] (s : JucState m)
    (r : Option SigOutput) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) :
    (encJucState m (s.onParty r i req).2).length ≤
      (encJucState m s).length + 32 * (sigPartyPort.reply r).length +
        32 * ((jucPartyPort m).query (i, req)).length + 128 := by
  let d := (s.side i).collect r
  let res := (d.slots req.ssid).onInput (s.keys req.ssid) i req.input
  have h1 := length_encJucSide_collect_le (s.side i) r
  have h2 := length_encFinFn_update_add_le encSigSlots d.slots req.ssid res.2
    (2 * (sigIOPort.query req.input).length + 4)
    (length_encSigSlots_onInput_le (d.slots req.ssid) (s.keys req.ssid) i req.input)
  have hq : (sigIOPort.query req.input).length ≤ ((jucPartyPort m).query (i, req)).length := by
    enc_len [jucPartyPort, WordPort.party, jucIOPort, WordPort.ofDecoder, Decoder.mapEquiv,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  have h1' : (encJucSide m d).length ≤
      (encJucSide m (s.side i)).length + 8 * (sigPartyPort.reply r).length + 16 := h1
  have hd : (encJucSide m { d with slots := Function.update d.slots req.ssid res.2 }).length ≤
      (encJucSide m (s.side i)).length +
        (8 * (sigPartyPort.reply r).length +
          8 * ((jucPartyPort m).query (i, req)).length + 32) :=
    (length_encJucSide_updateSlots_le d _ _ h2).trans (by omega)
  exact (length_encJucState_updateSide_le s i _ _ hd).trans (by omega)

private theorem length_sigKeyOf_le {k : Option SigOutput} {pk : List Bool}
    (hk : sigKeyOf k = some pk) : pk.length + 2 ≤ (sigPartyPort.reply k).length := by
  rcases k with _ | (pk' | _ | _) <;>
    simp only [sigKeyOf, reduceCtorEq, Option.some.injEq] at hk
  subst hk; simp only [juc_simps]; omega

private theorem length_encJucState_fetchKey_le {m : ℕ} (s : JucState m)
    (r k : Option SigOutput) (j : Fin m) :
    (encJucState m (s.fetchKey r j (sigKeyOf k))).length ≤
      (encJucState m s).length + 32 * (sigPartyPort.reply r).length +
        2 * (sigPartyPort.reply k).length + 70 := by
  let d := (s.side 0).collect r
  have h1 := length_encJucSide_collect_le (s.side 0) r
  have h1' : (encJucSide m d).length ≤
      (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) := by
    change (encJucSide m ((s.side 0).collect r)).length ≤ _; omega
  cases hk : sigKeyOf k with
  | none =>
    simp only [JucState.fetchKey]
    exact (length_encJucState_updateSide_le s 0 d _ h1').trans (by omega)
  | some pk =>
    have hpk := length_sigKeyOf_le hk
    let slot' : SigSlots := { d.slots j with keyGenPending := false }
    have hupd := length_encFinFn_update_add_le encSigSlots d.slots j slot' 0
      (by simp [slot'])
    have hd : (encJucSide m { d with slots := Function.update d.slots j slot' }).length ≤
        (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) :=
      (length_encJucSide_updateSlots_le d _ _ hupd).trans (by omega)
    have hside := length_encFinFn_update_add_le (encJucSide m) s.side 0
      { d with slots := Function.update d.slots j slot' } _ hd
    have hkeys := length_encFinFn_update_add_le (encOption encBits) s.keys j (some pk)
      (pk.length + 1) (by enc_len [encOption_some])
    enc_len [JucState.fetchKey, encJucState_apply, encJucStateFields, d, slot'] at hside ⊢

private abbrev JucHybI (m : ℕ) [NeZero m] :=
  WordInterface.protocol (jucPartyPort m) (jucTickPort m)

/-- Private input bundle for one word-level activation of `jucSigHybrid m`: PPT parameters,
incoming protocol channel, request word, and encoded state word. -/
private structure JucHybArg where
  /-- Uniform strict-PPT parameter tuple `(secParam, replyBound, corrupted)`. -/
  param : PPTParam 2
  /-- Incoming protocol channel (`Unit ⊕ Unit`: party or tick). -/
  channel : Unit ⊕ Unit
  /-- Incoming query word on `channel`. -/
  word : List Bool
  /-- Encoded `JucState m` word. -/
  state : List Bool

noncomputable section

/-- Private flat encoding of `JucHybArg`: framed `encPPTParam 2` `param`, framed
`encFinite (Unit ⊕ Unit)` `channel`, framed `encBits` `word`, then `encBits` `state`. -/
private enc_structure encJucHybArg : JucHybArg where
  param : (encPPTParam 2),
  channel : (encFinite (Unit ⊕ Unit)),
  word : encBits,
  state : encBits

end

attribute [local fun_prop] encJucHybArg_param_polyTime encJucHybArg_channel_polyTime
  encJucHybArg_word_polyTime encJucHybArg_state_polyTime encJucHybArg_mk_polyTime

private theorem isOraclePPTOn_jucHyb_party (m : ℕ) [NeZero m] (i : Fin 2) :
    IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      let req := ((jucPartyPort m).queryDecoder.decode x.word).2
      let s := (jucStateCodec m).decode x.state
      (fun r => ((jucPartyPort m).reply (s.onParty r i req).1,
        (jucStateCodec m).enc (s.onParty r i req).2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
          (queryNet (i, sigPoll i))) := by
  realize_ppt

private theorem isOraclePPTOn_jucHyb_key (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      let s := (jucStateCodec m).decode x.state
      do
        let r ← ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
          (queryNet ((0 : Fin 2), sigPoll 0))
        let d := (s.side 0).collect r
        if (d.slots j).keyGenPending then do
          let _ ← ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
            (queryNet ((0 : Fin 2), SigInput.keyGen))
          let k ← ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
            (queryNet ((0 : Fin 2), SigInput.pollKey))
          pure ((jucTickPort m).reply (), (jucStateCodec m).enc (s.fetchKey r j (sigKeyOf k)))
        else
          pure ((jucTickPort m).reply (),
            (jucStateCodec m).enc { s with side := Function.update s.side 0 d })) := by
  realize_ppt

private theorem isOraclePPTOn_jucHyb_submit (m : ℕ) [NeZero m] (i : Fin 2) (j : Fin m) :
    IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      let s := (jucStateCodec m).decode x.state
      do
        let r ← ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
          (queryNet (i, sigPoll i))
        let d := (s.side i).collect r
        if (d.next i j).isSome then do
          let _ ← ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
            (queryNet (i, (d.next i j).getD .keyGen))
          pure ((jucTickPort m).reply (), (jucStateCodec m).enc
            { s with side := Function.update s.side i { d with active := some j } })
        else
          pure ((jucTickPort m).reply (),
            (jucStateCodec m).enc { s with side := Function.update s.side i d })) := by
  realize_ppt

private theorem isOraclePPTOn_jucHyb_handle (m : ℕ) [NeZero m] :
    IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.param (x.channel, x.word) x.state) := by
  have : Finite (JucNetQ m) :=
    Finite.of_surjective (Sum.elim JucNetQ.key fun p : Fin 2 × Fin m => JucNetQ.submit p.1 p.2)
      fun | .key j => ⟨.inl j, rfl⟩ | .submit i j => ⟨.inr (i, j), rfl⟩
  have hparty : IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.param (.inl (), x.word) x.state) := by
    have hidx := WordPort.computable_partyIndex (n := 2) (jucIOPort m)
    have hi : ComputableInPolyTime
        (fun x : JucHybArg => ((jucPartyPort m).queryDecoder.decode x.word).1)
        encJucHybArg (encFinEnum (Fin 2)) := by
      realize_ppt
    refine (IsOraclePPTOn.finite_cases hi (isOraclePPTOn_jucHyb_party m)).congr fun x _ o t' => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t')
    simp only [wordHandle, JucHybI, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure]
    rfl
  have htick : IsOraclePPTOn encJucHybArg (encProd encBits encBits) (fun x : JucHybArg =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.param (.inr (), x.word) x.state) := by
    have ht : ComputableInPolyTime
        (fun x : JucHybArg => (jucTickPort m).queryDecoder.decode x.word)
        encJucHybArg (jucTickPort m).query := by
      realize_ppt
    refine (IsOraclePPTOn.finite_cases (branch := fun (t : JucNetQ m) (x : JucHybArg) =>
      (fun y => ((jucTickPort m).reply y.1, (jucStateCodec m).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
          (((jucSigHybrid m x.param.secParam x.param.corrupted).handle (.inr t)).run
            ((jucStateCodec m).decode x.state))) ht fun t => ?_).congr fun x _ o t' => by
      dsimp only [wordHandle, JucHybI, WordInterface.protocol, WordInterface.sum, WordInterface.net]
      rfl
    cases t with
    | key j =>
      refine (isOraclePPTOn_jucHyb_key m j).congr fun x _ o t' =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t') ?_
      simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        map_bind]
      refine bind_congr fun r => ?_
      split_ifs <;> simp [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
        map_bind, map_pure]
    | submit i j =>
      refine (isOraclePPTOn_jucHyb_submit m i j).congr fun x _ o t' =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t') ?_
      simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        map_bind]
      refine bind_congr fun r => ?_
      cases (((jucStateCodec m).decode x.state).side i).collect r |>.next i j <;>
        simp [ProbOracleComp.simulate_pure, map_pure]
  exact IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (branch := fun ch (x : JucHybArg) => wordHandle (jucSigHybrid m)
      (WordInterface.net sigPartyPort) (JucHybI m) (fun _ _ => jucStateCodec m)
      x.param (ch, x.word) x.state) (by realize_ppt)
    fun | .inl () => hparty | .inr () => htick

private theorem jucSigHybrid_preserve_tick (m : ℕ) {sb : PPTParam 2 → ℕ}
    (hsub : ∀ p q r, r ∈ OracleComp.support
      ((WordInterface.net sigPartyPort).lowerQuery p.replyBound q) →
      (sigPartyPort.reply r).length ≤ sb p)
    (p : PPTParam 2) (t : JucNetQ m) (s : JucState m) (y : Unit × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort)
      p.replyBound (((jucSigHybrid m p.secParam p.corrupted).handle (.inr t)).run s))) :
    (encJucState m y.2).length ≤ (encJucState m s).length + (34 * sb p + 4 * m + 136) := by
  rcases t with j | ⟨i, j⟩
  · supp_cases hy [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] with ⟨r, hr, hy'⟩
    have hsr := hsub p _ r hr
    split_ifs at hy'
    · supp_cases hy' [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] with ⟨-, -, k, hk, rfl⟩
      have hfk := length_encJucState_fetchKey_le s r k j
      have hsk := hsub p _ k hk; exact hfk.trans (by omega)
    · supp_cases hy' [ProbOracleComp.simulate_pure]
      have hc0 : (encJucSide m ((s.side 0).collect r)).length ≤
          (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) := by
        have := length_encJucSide_collect_le (s.side 0) r; omega
      exact (length_encJucState_updateSide_le s 0 _ _ hc0).trans (by omega)
  · supp_cases hy [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] with ⟨r, hr, hy'⟩
    have hsr := hsub p _ r hr
    have hc : (encJucSide m ((s.side i).collect r)).length ≤
        (encJucSide m (s.side i)).length + (8 * (sigPartyPort.reply r).length + 16) := by
      have := length_encJucSide_collect_le (s.side i) r; omega
    cases hnx : ((s.side i).collect r).next i j <;> rw [hnx] at hy'
    · supp_cases hy' [ProbOracleComp.simulate_pure]
      exact (length_encJucState_updateSide_le s i _ _ hc).trans (by omega)
    · supp_cases hy' [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      have hact : (encJucSide m { (s.side i).collect r with active := some j }).length ≤
          (encJucSide m (s.side i)).length + (8 * (sigPartyPort.reply r).length + m + 18) := by
        have := j.isLt
        enc_len [encJucSide_apply, encJucSideFields, encOption_some, encFinEnum_fin_apply] at hc ⊢
      exact (length_encJucState_updateSide_le s i _ _ hact).trans (by omega)

/-- Library infrastructure (no cited result): `jucSigHybrid m` is strict PPT in this library's
word model for every fixed `m ≥ 1`. -/
theorem jucSigHybrid_isPPT (m : ℕ) [NeZero m] :
    (jucSigHybrid m).IsPPT (jucPartyPort m) (jucTickPort m) sigPartyPort := by
  obtain ⟨sb, hsb_poly, hsb⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net sigPartyPort)
  have hsub : ∀ p q r, r ∈ OracleComp.support
      ((WordInterface.net sigPartyPort).lowerQuery p.replyBound q) →
      (sigPartyPort.reply r).length ≤ sb p := fun p q _ hr => by
    supp_cases hr [WordInterface.lowerQuery]
    exact hsb p q _
  have _ : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        ((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
  refine ⟨{
    codec := fun _ _ => jucStateCodec m
    init := by
      change IsPPTOn (encPPTParam 2) encBits
        (fun _ => pure ((jucStateCodec m).enc ({} : JucState m)))
      realize_ppt
    handle := (isOraclePPTOn_jucHyb_handle m).preprocess
      (prepare := fun (p, (ch, w), st) => (⟨p, ch, w, st⟩ : JucHybArg))
      (by realize_ppt [encHandlerCall])
    normalize := by realize_ppt
    growth := fun p w =>
      34 * sb p + 32 * ((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode w)).length +
        4 * m + 136
    growth_poly := by growth_poly
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle] with ⟨y, hy, rfl⟩
      replace hy := congrArg (fun st : JucState m =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort)
          p.replyBound (((jucSigHybrid m p.secParam p.corrupted).handle
            ((WordInterface.protocol (jucPartyPort m) (jucTickPort m)).decodeQuery
              req.1 req.2)).run st))) ((jucStateCodec m).decode_enc s) |>.mp hy
      change (encJucState m y.2).length ≤ (encJucState m s).length + _
      rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
      · supp_cases hy [WordInterface.protocol, WordInterface.sum, WordInterface.net,
          jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] with ⟨r, hr, rfl⟩
        have h1 := length_encJucState_onParty_le s r
          ((jucPartyPort m).queryDecoder.decode w).1 ((jucPartyPort m).queryDecoder.decode w).2
        rw [Prod.mk.eta] at h1
        have h2 := hsub p _ r hr
        dsimp only at h1 ⊢
        exact h1.trans (by omega)
      · have h1 := jucSigHybrid_preserve_tick m hsub p ((jucTickPort m).queryDecoder.decode w)
          s y hy
        exact h1.trans (by omega) }⟩

end JucHybridPPT

/-! ### Unconditional `ParentCap` for `jucSigHybrid m` -/

section JucParentCap

private def JucOutBounded {m : ℕ} (B : ℕ) (s : JucState m) : Prop :=
  ∀ j : Fin m,
    (∀ pk, s.keys j = some pk → pk.length ≤ B) ∧
    ∀ i : Fin 2, ∀ sig, ((s.side i).slots j).sigOut = some sig → sig.length ≤ B

private theorem jucSide_collect_sigOut_le {m : ℕ} {B : ℕ} {d : JucSide m} {r : Option SigOutput}
    (hd : ∀ j sig, (d.slots j).sigOut = some sig → sig.length ≤ B)
    (hr : (sigPartyPort.reply r).length ≤ B) (j : Fin m) (sig : List Bool)
    (hsig : ((d.collect r).slots j).sigOut = some sig) : sig.length ≤ B := by
  rcases r with _ | (pk | sig' | ok)
  · exact hd j sig hsig
  all_goals
    cases ha : d.active with
    | none => simp only [JucSide.collect_of_idle ha] at hsig; exact hd j sig hsig
    | some a =>
      simp only [JucSide.collect_some ha] at hsig
      by_cases hja : j = a
      · subst hja
        simp only [Function.update_self, SigSlots.deliver_key, SigSlots.deliver_signature,
          SigSlots.deliver_verified, Option.some.injEq] at hsig
        first | exact hd j sig hsig | (subst hsig; simp only [juc_simps] at hr; omega)
      · simp only [Function.update_of_ne hja] at hsig; exact hd j sig hsig

private theorem sigSlots_onInput_out_le {B : ℕ} {p : SigSlots} {vk : Option (List Bool)}
    (hvk : ∀ pk, vk = some pk → pk.length ≤ B)
    (hsig : ∀ sig, p.sigOut = some sig → sig.length ≤ B) (i : Fin 2) (x : SigInput) :
    (sigPartyPort.reply (p.onInput vk i x).1).length ≤ B + 4 ∧
      ∀ sig, (p.onInput vk i x).2.sigOut = some sig → sig.length ≤ B := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]
    · exact ⟨by simp only [juc_simps]; omega, fun s h => by split_ifs at h <;> exact hsig s h⟩
    · refine ⟨?_, hsig⟩
      cases h : vk with
      | none => simp only [Option.map_none, juc_simps]; omega
      | some pk => have := hvk pk h; simp only [Option.map_some, juc_simps]; omega
    · exact ⟨by simp only [juc_simps]; omega, fun s h => by split_ifs at h; exact hsig s h⟩
    · refine ⟨?_, fun s h => by cases h' : p.sigOut <;> simp_all⟩
      cases h : p.sigOut with
      | none => simp only [Option.map_none, juc_simps]; omega
      | some sig => have := hsig sig h; simp only [Option.map_some, juc_simps]; omega
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SigSlots.onVerifier]
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
    · exact ⟨by simp only [juc_simps]; omega, hsig⟩
    · exact ⟨by simp only [juc_simps]; omega, fun s h => by split_ifs at h <;> exact hsig s h⟩
    · refine ⟨?_, hsig⟩
      cases p.verifyOut <;> simp only [Option.map_none, Option.map_some, juc_simps] <;> omega

private theorem jucOutBounded_updateSide {m : ℕ} {B : ℕ} {s : JucState m} (hs : JucOutBounded B s)
    {i : Fin 2} {d : JucSide m} (hd : ∀ j sig, (d.slots j).sigOut = some sig → sig.length ≤ B) :
    JucOutBounded B { s with side := Function.update s.side i d } := fun j' =>
  ⟨(hs j').1, fun i' sig h => by
    by_cases hi : i' = i
    · subst hi; simp only [Function.update_self] at h; exact hd j' sig h
    · simp only [Function.update_of_ne hi] at h; exact (hs j').2 i' sig h⟩

private theorem jucOutBounded_fetchKey {m B : ℕ} {s : JucState m} (hs : JucOutBounded B s)
    {r k : Option SigOutput} (hr : (sigPartyPort.reply r).length ≤ B)
    (hk : (sigPartyPort.reply k).length ≤ B) (j : Fin m) :
    JucOutBounded B (s.fetchKey r j (sigKeyOf k)) := by
  have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 0) hr
  cases hsk : sigKeyOf k with
  | none => exact jucOutBounded_updateSide hs hcol
  | some pk =>
    have hpk : pk.length ≤ B := by have := length_sigKeyOf_le hsk; omega
    intro j'; refine ⟨fun pk' h => ?_, fun i' sig h => ?_⟩
    · by_cases hj : j' = j
      · subst hj; simp only [JucState.fetchKey, Function.update_self, Option.some.injEq] at h
        exact h ▸ hpk
      · simp only [JucState.fetchKey, Function.update_of_ne hj] at h; exact (hs j').1 pk' h
    · by_cases hi : i' = 0
      · subst hi; simp only [JucState.fetchKey, Function.update_self] at h
        by_cases hj : j' = j
        · subst hj; simp only [Function.update_self] at h; exact hcol j' sig h
        · simp only [Function.update_of_ne hj] at h; exact hcol j' sig h
      · simp only [JucState.fetchKey, Function.update_of_ne hi] at h; exact (hs j').2 i' sig h

private theorem jucHybrid_step_outBounded {m : ℕ} [NeZero m] (κ b B : ℕ) (C : Finset (Fin 2))
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucNetQ m) (s : JucState m)
    (hs : JucOutBounded B s) (y : protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m) Unit q × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) b
      (((jucSigHybrid m κ C).handle q).run s))) :
    ((JucHybI m).reply q y.1).length ≤ B + 4 ∧ JucOutBounded B y.2 := by
  have hrB : ∀ q' r, r ∈ OracleComp.support ((WordInterface.net sigPartyPort).lowerQuery b q') →
      (sigPartyPort.reply r).length ≤ B := fun _ _ hr => by
    supp_cases hr [WordInterface.lowerQuery]
    exact hsub _
  have hunit : ((jucTickPort m).reply ()).length ≤ B + 4 := Nat.zero_le _
  rcases q with ⟨i, req⟩ | j | ⟨i, j⟩
  · supp_cases hy [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] with ⟨r, hr, rfl⟩
    have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 i) (hrB _ r hr)
    obtain ⟨hout, hsig'⟩ := sigSlots_onInput_out_le (hs req.ssid).1 (hcol req.ssid) i req.input
    exact ⟨hout, jucOutBounded_updateSide hs fun j' sig h => by
      by_cases hj : j' = req.ssid
      · subst hj; simpa [JucState.onParty] using hsig' sig (by simpa [JucState.onParty] using h)
      · exact hcol j' sig (by simpa [Function.update_of_ne hj] using h)⟩
  · supp_cases hy [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] with ⟨r, hr, hy'⟩
    split_ifs at hy'
    · supp_cases hy' [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] with ⟨-, -, k, hk, rfl⟩
      exact ⟨hunit, jucOutBounded_fetchKey hs (hrB _ r hr) (hrB _ k hk) j⟩
    · supp_cases hy' [ProbOracleComp.simulate_pure]
      exact ⟨hunit, jucOutBounded_updateSide hs
        (jucSide_collect_sigOut_le (fun j' => (hs j').2 0) (hrB _ r hr))⟩
  · supp_cases hy [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] with ⟨r, hr, hy'⟩
    have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 i) (hrB _ r hr)
    cases hnx : ((s.side i).collect r).next i j <;> rw [hnx] at hy'
    · supp_cases hy' [ProbOracleComp.simulate_pure]
      exact ⟨hunit, jucOutBounded_updateSide hs hcol⟩
    · supp_cases hy' [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      exact ⟨hunit, jucOutBounded_updateSide hs hcol⟩

private theorem routedHybridWrap_party_step {m : ℕ} [NeZero m] {κ b B : ℕ}
    {C : Finset (Fin 2)}
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (s : JucState m)
    (hs : JucOutBounded B s) (y : Option SigOutput × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.protocol sigPartyPort sigRealNetPort) b
      (liftParty (((jucSigHybrid m κ C).handle (.inl (i, req))).run s)))) :
    ((jucPartyPort m).reply y.1).length ≤ B + 4 ∧ JucOutBounded B y.2 := by
  rw [support_lowerWith_liftParty sigPartyPort sigRealNetPort] at hy
  exact jucHybrid_step_outBounded (m := m) κ b B C hsub (.inl (i, req)) s hs y hy

private theorem routedHybridWrap_step_outBounded {m : ℕ} [NeZero m] (κ b B : ℕ)
    (C : Finset (Fin 2))
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (hnet : ∀ w,
      (sigRealNetPort.reply (sigRealNetPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m) (s : JucState m)
    (hs : JucOutBounded B s)
    (x : execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m)
      JucPlainRoutedR q × JucState m)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.exec sigPartyPort sigRealNetPort) b
      (((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle q).run s))) :
    ((WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).reply q x.1).length ≤ B + 8 ∧
      JucOutBounded B x.2 := by
  have hbase := jucHybrid_step_outBounded (m := m) κ b B C hsub
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | t | nq
  · dsimp only [routeCorrupt] at hx
    split_ifs at hx
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps], hs⟩
    · have ⟨h1, h2⟩ := routedHybridWrap_party_step hsub i req s hs x hx
      refine ⟨?_, h2⟩
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps] at h1 ⊢
      omega
  · dsimp only [routeCorrupt, routeNet] at hx
    split_ifs at hx
    · supp_cases hx [hybridWrap, StateT.run, Functor.map, StateT.map, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨y, hy, rfl⟩
      have ⟨h1, h2⟩ := routedHybridWrap_party_step hsub i req s hs y hy
      refine ⟨?_, h2⟩
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps] at h1 ⊢
      omega
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps], hs⟩
  · supp_cases hx [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      liftParty_bind, liftParty_pure] with ⟨-, ⟨z, hz, rfl⟩, rfl⟩
    change z ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.protocol sigPartyPort sigRealNetPort) b
      (liftParty (((jucSigHybrid m κ C).handle (.inr t)).run s))) at hz
    rw [support_lowerWith_liftParty sigPartyPort sigRealNetPort] at hz
    refine ⟨?_, (hbase (.inr t) s hs z hz).2⟩
    simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps]
    omega
  · supp_cases hx [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map,
      liftM, monadLift, MonadLift.monadLift, StateT.lift, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨_, ⟨_, hr, rfl⟩, rfl⟩
    change _ ∈ OracleComp.support (ProbOracleComp.simulate _ (Sum.inr <$> queryAdv nq)) at hr
    supp_cases hr [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery] with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
    have h1 := hnet w
    refine ⟨?_, hs⟩
    simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps]
    omega

/-- Library infrastructure (no cited result): `jucSigHybrid m` satisfies `Computational.ParentCap`
unconditionally for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem jucSigHybrid_parentCap (m : ℕ) [NeZero m] {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) :
    Computational.ParentCap (jucSigHybrid m) (jucPartyPort m) (jucTickPort m)
      sigPartyPort sigTickPort A C Z := by
  obtain ⟨bound, hpoly, hle⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.exec sigPartyPort sigRealNetPort)
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, e.replyBound, C⟩
  let B : EnvParam → ℕ := fun e => c * ((encPPTParam 2 (param e)).length + 1) ^ d
  have hB : ComputableInPolyTime B encEnvParam encUnary := by
    realize_ppt [B, param]
  refine ⟨fun e => B e + 8, by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [routeCorrupt, hybridWrap, jucSigHybrid]
  refine RepliesFitOn.of_inv (routeCorrupt C (hybridWrap (jucSigHybrid m e.secParam C)))
    _ _ e.replyBound (B e + 8) (JucOutBounded (B e))
    (fun q s x hs hx => routedHybridWrap_step_outBounded e.secParam e.replyBound (B e) C
      (fun w => (hle (param e) (.inl (0, .keyGen)) w).trans (hcd (param e)))
      (fun w => (hle (param e) (.inr (.inr .tickKeyGen)) w).trans (hcd (param e)))
      q s hs x hx)
    oracle _ ({} : JucState m)
    (fun _ => ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩) sO

end JucParentCap

end Cslib.Crypto.Protocols.UC
