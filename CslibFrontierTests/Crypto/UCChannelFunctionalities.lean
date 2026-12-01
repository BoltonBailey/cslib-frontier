/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-! # Tests for the channel and key exchange functionalities and the kernel lemma -/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests

variable (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) (κ : ℕ)
  (w w' m m' k k' : List Bool)

/-! ### The authenticated channel -/

/-- The first valid word is recorded. -/
example : ((fauth fun _ _ => true).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A word outside the domain is ignored. -/
example : ((fauth fun _ _ => false).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- A second submission is ignored, whatever the domain. -/
example : ((fauth dom).onInput 0 (.send w')).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A release before a submission does nothing. -/
example : ((fauth dom).onBackdoor .release).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- The receiver reads nothing before the release. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- After the release the receiver reads the recorded word. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState) =
    pure (some w,
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState)) := rfl

/-! ### Secure message transmission -/

/-- A second submission is ignored, whatever the domain. -/
example : ((fsmt dom).onInput 0 (.send m')).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- A delivery before a submission does nothing. -/
example : ((fsmt dom).onBackdoor .deliver).run ({ secParam := κ } : SmtState) =
    pure (({ submitted := false, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ } : SmtState)) := rfl

/-- Before the transmission is armed, an activation of the sender does not make the message
live. -/
example : ((fsmt dom).onInput 0 .recv).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- Arming alone does not make the message live. -/
example : ((fsmt dom).onBackdoor .arm).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The message becomes live at the next activation of the sender after arming. -/
example : ((fsmt dom).onInput 0 .recv).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m, armed := true, live := true } : SmtState)) :=
  rfl

/-- A message that is not live is not delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The receiver reads nothing before the delivery. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (none,
      ({ secParam := κ, msg := some m, live := true, receiverActive := true } : SmtState)) :=
  rfl

/-- A live message is delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (({ submitted := true, live := true, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, live := true, delivered := true } : SmtState)) := rfl

/-- After the delivery the receiver reads the message. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, delivered := true } : SmtState) =
    pure (some m,
      ({ secParam := κ, msg := some m, receiverActive := true, delivered := true } :
        SmtState)) := rfl

/-! ### Key exchange -/

/-- With no corrupted party the key is drawn from `keyGen κ` when the functionality starts. -/
example : (fke keyGen dom).init κ ∅ =
    (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$>
      keyGen κ := by
  simp [fke]

/-- With a corrupted party no key is drawn. -/
example : (fke keyGen dom).init κ {0} =
    pure ({ secParam := κ, external := true, key := none } : KeState) := by
  simp [fke]

/-- With no corrupted party, `setKey` is ignored. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := false, key := some k } : KeState)) :=
  rfl

/-- With a corrupted party, `deliver` has no effect before the key is chosen. -/
example (i : Fin 2) : ((fke keyGen dom).onBackdoor (.deliver i)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := none } : KeState)) := rfl

/-- With a corrupted party, the first `setKey` in the key domain fixes the key. -/
example : ((fke keyGen fun _ _ => true).onBackdoor (.setKey k)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A second `setKey` is ignored, whatever the domain. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := true, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A party activated before its `deliver` gets no key, and its request is recorded. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure (none,
      ({ secParam := κ, external := false, key := some k, req0 := true } : KeState)) := rfl

/-- The query `deliver 0` lets party `0` obtain the key. -/
example : ((fke keyGen dom).onBackdoor (.deliver 0)).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false),
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState)) := rfl

/-- After `deliver 0`, party `0` obtains the key at its next activation. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState) =
    pure (some k,
      ({ secParam := κ, external := false, key := some k, req0 := true, out0 := true } :
        KeState)) := rfl

/-! ### The kernel lemma on a coin drawn early and a coin drawn late -/

noncomputable section

/-- A machine that draws its coin when it starts and returns it at every call. -/
def eagerCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := coin
  handle _ b := pure (b, b)

/-- A machine that draws its coin at the first call and returns it at every call. -/
def lazyCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Option Bool
  init := pure none
  handle _ s :=
    match s with
    | some b => pure (b, some b)
    | none => do
      let b ← ProbOracleComp.sample coin
      pure (b, some b)

/-- The kernel from the late coin to the early one: a drawn coin is kept, and a coin not yet
drawn has the law of a fresh draw. -/
def coinKernel (coin : ProbComp Bool) : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => coin.eval

end

/-- Reading the kernel at a state in which the coin `c` is drawn returns `c`. -/
theorem pure_bind_coinKernel (coin : ProbComp Bool) (c : Bool) :
    ((PMF.pure (c, some c)).bind fun y : Bool × Option Bool =>
        (coinKernel coin y.2).map fun b => (y.1, b)) = PMF.pure (c, c) :=
  (PMF.pure_bind _ _).trans (PMF.pure_map _ _)

/-- The kernel commutes with the activation of the two machines. -/
theorem coinKernel_step (coin : ProbComp Bool) (q : Unit) (s : Option Bool) :
    (coinKernel coin s).bind
        (fun b => Machine.closeEval (((eagerCoin coin).handle q).run b)) =
      (Machine.closeEval (((lazyCoin coin).handle q).run s)).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b) := by
  cases s with
  | none =>
    change coin.eval.bind (fun b => PMF.pure (b, b)) =
      (Machine.closeEval (ProbOracleComp.sample coin >>= fun b => pure (b, some b))).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    rw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.bind_bind]
    exact congrArg (PMF.bind coin.eval) (funext fun c => (pure_bind_coinKernel coin c).symm)
  | some c =>
    change (PMF.pure c).bind (fun b => PMF.pure (b, b)) =
      (PMF.pure (c, some c)).bind fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    exact (PMF.pure_bind _ _).trans (pure_bind_coinKernel coin c).symm

/-- The two machines give every program the same outcome distribution, by the kernel
criterion. No relation between single states shows this: before its first call the late
machine holds no coin. -/
example (coin : ProbComp Bool) {α : Type} (program : ProbOracleComp (fun _ : Unit => Bool) α) :
    ((eagerCoin coin).run program).eval = ((lazyCoin coin).run program).eval := by
  refine Machine.eval_run_eq_of_kernel (eagerCoin coin) (lazyCoin coin) (fun _ => True)
    (coinKernel coin) (fun q s _ => coinKernel_step coin q s) (fun _ _ _ _ _ => trivial) ?_
    (fun _ _ => trivial) program
  change coin.eval = (PMF.pure none).bind (coinKernel coin)
  exact (PMF.pure_bind none (coinKernel coin)).symm

end Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests
