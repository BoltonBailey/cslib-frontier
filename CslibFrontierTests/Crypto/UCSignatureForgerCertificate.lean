/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate

/-! # Tests for the strict polynomial-time forger of the signature protocol -/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureForgerTests

open Turing.MultiTapeTM Cslib.Probability

/-! ### Activations of the machine under the forger -/

/-- A signing input of the signer, once the key is registered, waits in the slots; it calls
neither the signing oracle nor the forger's bookkeeping. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inl (0, SigInput.sign msg))).run
        (({} : SigSlots), (pk, ({ reg := true } : ForgeState))) =
      pure (none, (({ pendingSign := some msg } : SigSlots), (pk, { reg := true }))) :=
  rfl

/-- The signer polls the challenge key from the state, not from the oracle. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inl (0, SigInput.pollKey))).run
        (({} : SigSlots), (pk, ({ reg := true } : ForgeState))) =
      pure (some (SigOutput.key pk), (({} : SigSlots), (pk, { reg := true }))) :=
  rfl

/-- Scheduling a waiting signature at reply bound `L` asks the signing oracle for a signature of
the waiting message, keeps the first `L` bits of the reply, and records the message as signed. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (L : ℕ) (pk msg : List Bool) :
    ProbOracleComp.lowerWith sigOracleInterface L
        (((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickSign)).run
          (({ pendingSign := some msg } : SigSlots), (pk, ({ reg := true } : ForgeState)))) =
      (List.take L <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), msg)) >>= fun sig =>
        pure ((), (({ sigOut := some sig } : SigSlots),
          (pk, ({ reg := true, signed := [msg] } : ForgeState)))) :=
  rfl

/-- A scheduled verification stores the verdict of the scheme. It records the pair as the forgery
exactly when the key is the challenge key, the signature verifies and the message was never
signed. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg sig : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickVerify)).run
        (({ pendingVerify := some (pk, msg, sig) } : SigSlots),
          (pk, ({ reg := true } : ForgeState))) =
      pure ((), (({ verifyOut := some (S.verify pk msg sig) } : SigSlots),
        (pk, if (pk == pk && S.verify pk msg sig && !([] : List (List Bool)).contains msg) = true
          then ({ reg := true, latch := some (msg, sig) } : ForgeState) else { reg := true }))) :=
  rfl

/-- Once a forgery is recorded, a scheduled verification stores the verdict `false` and the
forger's bookkeeping does not change. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg sig : List Bool)
    (forgery : List Bool × List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickVerify)).run
        (({ pendingVerify := some (pk, msg, sig) } : SigSlots),
          (pk, ({ reg := true, latch := some forgery } : ForgeState))) =
      pure ((), (({ verifyOut := some false } : SigSlots),
        (pk, ({ reg := true, latch := some forgery } : ForgeState)))) :=
  rfl

/-! ### The state codec -/

/-- The `enc_structure` forger state codec keeps the framed slots-and-bookkeeping tuple layout on
every state. -/
example (slots : SigSlots) (pk : List Bool) (forge : ForgeState) :
    sigForgeCodec.enc (slots, (pk, forge)) =
      encPair
        (encPair encBool (encPair (encOption encBits) (encPair (encOption encBits)
          (encPair (encOption (encPair encBits (encPair encBits encBits))) (encOption encBool)))))
        (encPair encBits (encPair encBool (encPair (encList encBits)
          (encOption (encPair encBits encBits)))))
        ((slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
          slots.verifyOut), (pk, forge.reg, forge.signed, forge.latch)) :=
  sigForgeCodec_enc slots pk forge

/-! ### The forger -/

/-- An environment that stops at once gives the forger nothing: it outputs the empty pair. -/
example (S : WordSignatureScheme) (C : Finset (Fin 2)) (draw : Computational.Sampler)
    (cut cap : EnvParam → ℕ) (κ : ℕ) (pk : List Bool) :
    sigCutForger S C (fun _ _ => pure true) draw cut cap κ pk =
      (fun _ => (([] : List Bool), ([] : List Bool))) <$> ProbOracleComp.sample (draw κ) := by
  calc sigCutForger S C (fun _ _ => pure true) draw cut cap κ pk
      = (fun out : Bool × List Bool =>
            match sigForgeCodec.decode out.2 with
            | (_, _, forge) => forge.latch.getD ([], [])) <$>
          (ProbOracleComp.sample (draw κ) >>= fun _ =>
            (pure (true, sigForgeCodec.enc
              (({}, (pk, {})) : SigSlots × (List Bool × ForgeState))) :
              WordOracleComp Unit (Bool × List Bool))) := rfl
    _ = _ := by simp [sigForgeCodec.decode_enc]

/-- The forger for the environment that stops at once is strict oracle polynomial time, with the
reply bound of the parameter as both bounds. -/
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    IsOraclePPT (encPair encBits encBits)
      (sigCutForger S C (fun _ _ => pure true) (fun _ => pure [])
        (fun e => e.replyBound) (fun e => e.replyBound)) :=
  isOraclePPT_sigCutForger S C (Z := fun _ _ => pure true)
    ((ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      true).isOraclePPTOn.congr fun _ _ _ _ => rfl)
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn)
    (by fun_prop) (by fun_prop)

end Cslib.Crypto.Protocols.UC.SignatureForgerTests
