/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Word encodings for pairs of UC states

The composed state delimits the caller's word and appends the callee's. Normalizing
a malformed input re-encodes both decoded components. The activation keeps its outer
reply and uses this same encoding for the two successor states. Also provides
polynomial-time field projections for `WordCodec.Call`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Replace the imported reply bound for the caller's internal activations. -/
abbrev PPTParam.withCap {n : ℕ} (p : PPTParam n) (cap : ℕ) : PPTParam n :=
  ⟨p.secParam, cap, p.corrupted⟩

namespace WordCodec

/-- The external request `(channel, payload)` in one activation call of a composed UC machine. -/
structure CallRequest (ch : Type) where
  /-- External channel tag. -/
  channel : ch
  /-- Encoded request payload word. -/
  payload : List Bool

/-- The external parameter, request and packed pre-activation state of a composed UC machine. -/
structure Call (n : ℕ) (ch : Type) where
  /-- Security parameter, reply bound and corruption set. -/
  param : PPTParam n
  /-- External channel and request word. -/
  request : CallRequest ch
  /-- Packed joint pre-activation state word. -/
  stateWord : List Bool

noncomputable section
variable {ch : Type} [Finite ch]

/-- Encoding of a channel tag and request word, as in a handler call. -/
enc_structure callRequestEnc : CallRequest ch where
  channel : (encFinite ch), payload : encBits

/-- Encode a composition call in the same format as the handler input. -/
enc_structure callEnc (n : ℕ) : Call n ch where
  param : (encPPTParam n), request : (callRequestEnc (ch := ch)), stateWord : encBits

/-- The uncurried handler input and the record representation have identical encoded words.
The conversion preserves even malformed payload and state words. -/
theorem callEnc_of_handler (n : ℕ) :
    ComputableInPolyTime
      (fun ((p, (c, req), sw) : PPTParam n × (ch × List Bool) × List Bool) =>
        (⟨p, ⟨c, req⟩, sw⟩ : Call n ch))
      (encHandlerCall (encPPTParam n) (encFinite ch) encBits) (callEnc n) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Converting a `WordCodec.Call n ch` record back to an uncurried handler call tuple is
polynomial-time. -/
theorem call_to_handler {n : ℕ} :
    ComputableInPolyTime
      (fun c : Call n ch =>
        (c.param, (c.request.channel, c.request.payload), c.stateWord))
      (callEnc n) (encHandlerCall (encPPTParam n) (encFinite ch) encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting `Call.param` from `callEnc n` is polynomial-time. -/
theorem call_param_pt {n : ℕ} :
    ComputableInPolyTime (Call.param (n := n) (ch := ch)) (callEnc n) (encPPTParam n) :=
  (ComputableInPolyTime.fst _ _).comp call_to_handler

/-- Projecting `CallRequest.channel` from `callEnc n` is polynomial-time. -/
theorem call_ch_pt {n : ℕ} :
    ComputableInPolyTime (fun c : Call n ch => c.request.channel)
      (callEnc n) (encFinite ch) := by
  have := call_to_handler (n := n) (ch := ch)
  realize_ppt

/-- Projecting `CallRequest.payload` from `callEnc n` is polynomial-time. -/
theorem call_pay_pt {n : ℕ} :
    ComputableInPolyTime (fun c : Call n ch => c.request.payload) (callEnc n) encBits := by
  have := call_to_handler (n := n) (ch := ch)
  realize_ppt

/-- Projecting `Call.stateWord` from `callEnc n` is polynomial-time. -/
theorem call_sw_pt {n : ℕ} :
    ComputableInPolyTime (Call.stateWord (n := n) (ch := ch)) (callEnc n) encBits := by
  have := call_to_handler (n := n) (ch := ch)
  realize_ppt

end

/-- Encode a pair by delimiting the first word, then appending the second. -/
@[expose] def prod {α β : Type} (a : WordCodec α) (b : WordCodec β) : WordCodec (α × β) where
  enc := encProd a.enc b.enc
  decode w := (a.decode (undelimit w), b.decode (dropDelimited w))
  decode_enc x := by
    rcases x with ⟨u, v⟩
    simp [undelimit_delimit_append, dropDelimited_delimit_append, a.decode_enc, b.decode_enc]

/-- Initialize the right component first, then the left, and encode their joint state. -/
theorem init_prod {P : Type} {α β : P → Type} {e : P ↪ List Bool}
    (a : ∀ p, WordCodec (α p)) (b : ∀ p, WordCodec (β p))
    {initA : ∀ p, ProbComp (α p)} {initB : ∀ p, ProbComp (β p)}
    (ha : IsPPTOn e encBits (fun p => (a p).enc <$> initA p))
    (hb : IsPPTOn e encBits (fun p => (b p).enc <$> initB p)) :
    IsPPTOn e encBits (fun p => ((a p).prod (b p)).enc <$> do
      let sb ← initB p
      let sa ← initA p
      return (sa, sb)) := by
  refine (by realize_ppt : IsPPTOn e encBits (fun p => do
    let wb ← (b p).enc <$> initB p
    let wa ← (a p).enc <$> initA p
    return encProd encBits encBits (wa, wb))).congr fun p => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    PMF.map_bind, PMF.pure_map, Function.comp_def]
  rfl

/-- The product codec inherits polynomial-time normalization of arbitrary input words. -/
theorem normalize_prod {P : Type} {α β : P → Type} {e : P ↪ List Bool}
    (a : ∀ p, WordCodec (α p)) (b : ∀ p, WordCodec (β p))
    (ha : ComputableInPolyTime (fun x : P × List Bool => (a x.1).enc ((a x.1).decode x.2))
      (encProd e encBits) encBits)
    (hb : ComputableInPolyTime (fun x : P × List Bool => (b x.1).enc ((b x.1).decode x.2))
      (encProd e encBits) encBits) :
    ComputableInPolyTime (fun x : P × List Bool =>
      let c := (a x.1).prod (b x.1)
      c.enc (c.decode x.2)) (encProd e encBits) encBits := by
  exact (by realize_ppt : ComputableInPolyTime (fun x : P × List Bool =>
    encProd encBits encBits ((a x.1).enc ((a x.1).decode (undelimit x.2)),
      (b x.1).enc ((b x.1).decode (dropDelimited x.2))))
    (encProd e encBits) encBits).of_enc_eq fun _ => rfl

/-- Keep the caller's reply and pack the two successor states. -/
@[expose] def finish (v : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
  let ((reply, caller), callee) := v
  (reply, encProd encBits encBits (caller, callee))

/-- The final response and state pair are computable in polynomial time. -/
theorem finish_poly :
    ComputableInPolyTime finish (encProd (encProd encBits encBits) encBits)
      (encProd encBits encBits) := by
  unfold finish
  realize_ppt

end WordCodec
end Cslib.Crypto.Protocols.UC
