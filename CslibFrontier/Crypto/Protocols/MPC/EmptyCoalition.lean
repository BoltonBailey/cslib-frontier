/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Subsingleton

/-!
# The empty coalition of a protocol family

When no party is corrupted, an environment against a `ProtocolFamily` sees the outputs of all
parties and nothing else: there is exactly one tuple of views of the parties in `∅`. This module
gives the generic API of that coalition.

`SimulatorFamily.empty P` is the simulator family of the empty coalition, which returns the empty
tuple of views; it is PPT for every encoding (`SimulatorFamily.isPPT_empty`).
`Environment.forgetViews` turns an environment against the empty coalition into an environment
against a coalition `I` that chooses the same inputs and ignores the views of `I`. This does not
change the real game (`ProtocolFamily.realGame_forgetViews`), and the ideal game of every simulator
family for `I` becomes the ideal game of `SimulatorFamily.empty P`
(`ProtocolFamily.idealGame_forgetViews`).

`ProtocolFamily.SemiHonestSecure.empty_of_forall_negligible` is the first property: if for some
coalition `I` and some simulator family for `I`, efficient or not, every environment has negligible
advantage between the real and the ideal game, then `P` is semi-honest secure against the empty
coalition for every encoding. The hypothesis is about all environments, not only the PPT ones: no
PPT certificate for `Environment.forgetViews` is proved here, so this does not derive security
against the empty coalition from `ProtocolFamily.SemiHonestSecure` against `I`.

This is original infrastructure, not a cited result. `ProtocolFamily.SemiHonestSecure` is compared
with its sources in `CslibFrontier/Crypto/Protocols/MPC/Asymptotic.lean`; against the empty
coalition it compares the outputs of the protocol with the outputs of the functionality, which is
correctness of the outputs up to a negligible error.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SimulatorFamily.empty`: the simulator family of the empty coalition.
* `Cslib.Crypto.Protocols.MPC.Environment.forgetViews`: an environment against the empty coalition
  as an environment against any coalition.

## Main results

* `Cslib.Crypto.Protocols.MPC.SimulatorFamily.isPPT_empty`: the simulator family of the empty
  coalition is PPT for every encoding.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.realGame_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.idealGame_forgetViews`: the games of a forgetful
  environment against a coalition are the games of the empty coalition.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.empty_of_forall_negligible`:
  statistical closeness of the real and ideal games at any coalition gives security against the
  empty coalition.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.idealJoint_empty_eq_map_outputs`: at `∅`, `idealJoint`
  is determined solely by the output distribution `ProbComp.eval (f x)`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Turing.MultiTapeTM

variable {m : ℕ} {P : ProtocolFamily m}

/-- The simulator family of the empty coalition of `P`: at every security parameter and public
parameters it returns the empty tuple of views, the only tuple of views of the parties in `∅`. -/
@[expose] def SimulatorFamily.empty (P : ProtocolFamily m) : SimulatorFamily P ∅ :=
  fun _ _ _ _ => pure fun i => isEmptyElim i

/-- The simulator family of the empty coalition is PPT for every encoding: its machine writes the
empty table of views. -/
theorem SimulatorFamily.isPPT_empty (E : P.Encoding) : (SimulatorFamily.empty P).IsPPT E :=
  (ComputableInPolyTime.dpi fun i : (∅ : Finset (Fin m)) => isEmptyElim i).isPPTOn.congr
    fun _ => rfl

/-- An environment against the empty coalition, as an environment against the coalition `I`: it
chooses the same inputs and state, and guesses from the state and the outputs of all parties,
ignoring the views of the parties in `I`. -/
@[expose] def Environment.forgetViews {setup : ℕ → PMF P.Desc} (Z : Environment P setup ∅)
    (I : Finset (Fin m)) : Environment P setup I where
  choose := Z.choose
  guess n d st r := Z.guess n d st (fun i => isEmptyElim i, r.2)

namespace ProtocolFamily

/-- At `∅`, `idealJoint f ∅ S x` is determined solely by `ProbComp.eval (f x)`. -/
theorem idealJoint_empty_eq_map_outputs {spec : MultiOracleSpec} {sc : Schedule m spec}
    {X In Coins Out : Fin m → Type} (f : Functionality m X Out)
    (S : SetupSimulator sc X In Coins Out ∅) (x : (i : Fin m) → X i) :
    ProbComp.eval (idealJoint f ∅ S x) =
      (ProbComp.eval (f x)).map
        (fun out =>
          (fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i), out)) := by
  simp only [eval_idealJoint, ← PMF.bind_pure_comp, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  rw [PMF.eq_of_subsingleton (ProbComp.eval (S _ _))
    (PMF.pure fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i)),
    PMF.pure_bind]

/-- The real game of a forgetful environment against the coalition `I` is the real game of the
empty coalition: the protocol runs on the same inputs, and the environment guesses from the same
outputs. -/
@[simp] theorem realGame_forgetViews (W : WorldFamily P) (setup : ℕ → PMF P.Desc)
    (I : Finset (Fin m)) (Z : Environment P setup ∅) (n : ℕ) :
    P.realGame W setup I (Z.forgetViews I) n = P.realGame W setup ∅ Z n := by
  simp only [realGame, Environment.forgetViews, Protocol.realJoint, pmf_norm]
  refine congrArg _ (funext fun d => ?_)
  split_ifs with hd
  · refine congrArg _ (funext fun c => congrArg _ (funext fun r => ?_))
    exact congrArg (fun v => ProbComp.eval (Z.guess n d c.state v))
      (Prod.ext (Subsingleton.elim _ _) rfl)
  · rfl

/-- The ideal game of a forgetful environment against the coalition `I`, with any simulator family
`S` for `I`, is the ideal game of the empty coalition with `SimulatorFamily.empty P`: the
environment ignores the views that `S` produces. -/
@[simp] theorem idealGame_forgetViews (f : FunctionalityFamily P) (setup : ℕ → PMF P.Desc)
    {I : Finset (Fin m)} (S : SimulatorFamily P I) (Z : Environment P setup ∅) (n : ℕ) :
    P.idealGame f setup I S (Z.forgetViews I) n =
      P.idealGame f setup ∅ (SimulatorFamily.empty P) Z n := by
  simp only [idealGame, Environment.forgetViews, SimulatorFamily.empty, eval_idealJoint,
    pmf_norm, PMF.bind_const]

/-- **Statistical closeness at any coalition gives security against the empty coalition.** If for
some coalition `I` and some simulator family `S` for `I`, which need not be PPT, every environment
against `I`, efficient or not, has negligible advantage between the real game and the ideal game
with `S`, then `P` in `W` is semi-honest secure for `f` against the empty coalition for every
encoding `E`, with the simulator family `SimulatorFamily.empty P`.

An environment against the empty coalition sees only the outputs of all parties, so the conclusion
says that the outputs of the protocol are indistinguishable from the outputs of the functionality:
correctness of the outputs up to a negligible error. The hypothesis is about all environments,
while `SemiHonestSecure W f setup I E` bounds only the PPT ones, so this theorem does not turn
security against `I` into security against the empty coalition. This is original infrastructure,
not a cited result. -/
theorem SemiHonestSecure.empty_of_forall_negligible {W : WorldFamily P}
    {f : FunctionalityFamily P} {setup : ℕ → PMF P.Desc}
    {I : Finset (Fin m)} {S : SimulatorFamily P I}
    (h : ∀ Z : Environment P setup I, Negligible fun n =>
      Game.advantage (P.realGame W setup I Z n) (P.idealGame f setup I S Z n))
    (E : P.Encoding) : P.SemiHonestSecure W f setup ∅ E :=
  ⟨SimulatorFamily.empty P, SimulatorFamily.isPPT_empty E, fun Z _ => by
    simpa only [realGame_forgetViews, idealGame_forgetViews] using h (Z.forgetViews I)⟩

end ProtocolFamily

end Cslib.Crypto.Protocols.MPC
