/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature

/-! # Tests for the signature functionality `fsig` and its comparison with `sigProtocol` -/

public section

open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-- The key generation exchange registers the delivered key and returns it to the signer. -/
example : (fsigOnInput 0 .pollKey (fsigOnBackdoor (.deliverKeyGen [true])
    (fsigOnInput 0 .keyGen { signerCorrupt := false }).2).2).1 = some (.key [true]) := by decide

/-- A key under which a verification was accepted is registered only for a corrupted signer. -/
example : ∀ c, (fsigOnBackdoor (.deliverKeyGen [true])
    { signerCorrupt := c, keyGenPending := true, verifyTable := [(true, [true], [], [])] }).2.vk =
      if c then some [true] else none := by decide

/-- `SigState.acceptsSig` refuses to deliver a signature whose triple was rejected earlier, and
delivers it otherwise. -/
example : ∀ rejected : Bool, (fsigOnBackdoor (.deliverSign [false])
    { signerCorrupt := false, vk := some [true], pendingSign := some [],
      verifyTable := if rejected then [(false, [true], [], [false])] else [] }).2.sigOut =
      if rejected then none else some [false] := by decide

/-- The ledger overrides the proposed verdict: completeness accepts, unforgeability rejects. -/
example : ∀ b, (fsigOnBackdoor (.deliverVerify (!b))
    { signerCorrupt := false, vk := some [true], pendingVerify := some ([true], [false], []),
      signedPairs := if b then [([], [false])] else [] }).2.verifyOut = some b := by decide

/-- Rule 2 -> Rule 3 consistency: rejecting `(pk, msg, sig)` before `msg` is signed records `false`
in `verifyTable`, so after `msg` is later signed with a distinct `sig'`, re-verifying
`(pk, msg, sig)` still returns `false` even if the simulator proposes `true`. -/
example :
    let s₀ : SigState := { signerCorrupt := false, vk := some [true] }
    let s₁ := (fsigOnBackdoor (.deliverVerify true)
      (fsigOnInput 1 (.verify [true] [false] [false]) s₀).2).2
    let s₂ := (fsigOnBackdoor (.deliverSign [true])
      (fsigOnInput 0 (.sign [false]) s₁).2).2
    let s₃ := (fsigOnBackdoor (.deliverVerify true)
      (fsigOnInput 1 (.verify [true] [false] [false]) s₂).2).2
    s₁.verifyOut = some false ∧ s₂.sigOut = some [true] ∧ s₃.verifyOut = some false := by decide

/-- `sigForgeMachine` latches the first accepted unqueried `(msg, sig)` under `pk` and freezes
subsequent `.sign` calls so they return `none` without querying the signing oracle. -/
example (S : WordSignatureScheme) (pk msg sig msg' : List Bool) (hv : S.verify pk msg sig = true) :
    ((sigForgeMachine S pk).handle (.verify pk msg sig)).run { reg := true } =
      pure (true, { reg := true, signed := [], latch := some (msg, sig) }) ∧
    ((sigForgeMachine S pk).handle (.sign msg')).run
      { reg := true, signed := [], latch := some (msg, sig) } =
      pure (none, { reg := true, signed := [], latch := some (msg, sig) }) := by
  simp only [sigForgeMachine, ForgeState.verify, hv, StateT.run, Option.isSome_none,
    Option.isSome_some, beq_self_eq_true, List.contains_nil, Bool.not_false, Bool.not_true,
    Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self]

/-- The comparison theorems apply at the corruption sets `{0}` (corrupted signer) and `∅`. -/
example (S : WordSignatureScheme) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit AdvQ AdvR)
    (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (draw : Computational.Sampler) (κ : ℕ)
    (z : List Bool) :=
  And.intro (eval_exec_sigProtocol_of_mem S A (Finset.mem_singleton_self (0 : Fin 2)) Z κ z)
    (advantage_sigProtocol_le_eufCma S A (Finset.notMem_empty (0 : Fin 2)) Z draw κ)
