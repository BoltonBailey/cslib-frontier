/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Emulation

/-!
# Quantum UC emulation

Concrete security notions for protocols against quantum environments and adversaries, with the
definitions of `CslibFrontier.Crypto.Protocols.UC.Emulation`.

* `QEmulatesWithin π φ g ε` is `EmulatesWithin` with the quantum execution `qExec`: for every
  adversary `A` with per-activation budget `pA` there is a simulator `S` with budget
  `pS ≤ g (κ + pA κ)` such that every environment with budget `pZ`, whatever the corrupted parties,
  its input and the initial state of its wires, distinguishes `(π, A)` from `(φ, S)` with advantage
  at most `ε pA pZ κ`. The registers are part of the adversary and the simulator, and the initial
  state is part of the environment, so the quantifiers are those of `EmulatesWithin`.
* `QRealizesWithin π F g ε` is emulation of the ideal protocol of a quantum ideal functionality
  `F` (`QIdealFunctionality.toQProtocol`), which may act on the wires its callers lend. A classical
  functionality enters through its lift `IdealFunctionality.toQ`, whose ideal protocol is the lift
  of the classical one (`IdealFunctionality.toQ_toQProtocol`).

**Finite lending.** Both notions require finite lending types: those of the protocols' party and
network ports, of the ideal functionality's backdoor, and of the adversary's port, which is
quantified with the adversary. A call lends an embedding of its lending type into the caller's
register, and every register of an execution is finite (`Wires`); so a port with an infinite
lending type, such as `ℕ`, cannot be called, and two protocols that differ only behind such a port
could not be told apart. The execution (`qExec`) and the advantage (`qAdvantage`) are defined for
every lending type.

Reflexivity and transitivity are proved as for `EmulatesWithin`: the adversary is its own
simulator, and the simulator of a simulator is a simulator.

**Classical participants.** With classical participants the quantum execution and advantage are
exactly the classical ones (`qExec_ofMachine`, `qAdvantage_classical`). So the quantum condition
restricted to classical adversaries, simulators and environments is `EmulatesWithin`
(`emulatesWithin_iff_qAdvantage_toQ`); the budgets count the same calls, so a lifted participant
has its classical budgets (`ExecAdversary.toQ_polyBounded`, `Environment.toQ_polyBounded`). No
implication between `QEmulatesWithin π.toQ φ.toQ` and
`EmulatesWithin π φ` is proved here, in either direction: `QEmulatesWithin` quantifies over quantum
adversaries and environments and may answer a classical adversary with a quantum simulator.

**Cost model.** Budgets count calls, and one arbitrary unitary is one call, so `QEmulatesWithin`
is a query- and call-bounded notion, not a time-bounded one. The asymptotic computational notion
(quantum polynomial time, negligible advantage) needs quantum efficiency and is future work.

## Main definitions

* `qAdvantage`, `QEmulatesWithin`, `QRealizesWithin`.

## Main results

* `QEmulatesWithin.mono`: a larger error bound is still an error bound.
* `QEmulatesWithin.refl`, `QEmulatesWithin.trans`: reflexivity and transitivity.
* `qAdvantage_classical`: for classical participants, the quantum advantage is the classical one.
* `emulatesWithin_iff_qAdvantage_toQ`: `EmulatesWithin` is the emulation condition on the quantum
  advantage of the classical participants.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

variable {n : ℕ} {In Out AdvQ AdvR NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
  {O O₁ O₂ O₃ : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)]
  [∀ κ, Wires (O₃ κ)] {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type} {LN₃ : ℕ → NetQ₃ → Type}
  {LAdv : ℕ → AdvQ → Type}

/-! ### The advantage -/

/-- The advantage of the environment `Z` in distinguishing protocol `π` with adversary `A` from
protocol `φ` with adversary `S`, as `advantage`. -/
@[expose] noncomputable def qAdvantage (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.advantage (qExec π A C Z κ z) (qExec φ S C Z κ z)

/-- An execution cannot be distinguished from itself. -/
@[simp] theorem qAdvantage_self (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qAdvantage π π A A C Z κ z = 0 :=
  Game.advantage_self _

/-- The advantage is symmetric. -/
theorem qAdvantage_comm (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qAdvantage π φ A S C Z κ z = qAdvantage φ π S A C Z κ z :=
  Game.advantage_comm _ _

/-- The triangle inequality through an intermediate protocol and adversary. -/
theorem qAdvantage_triangle (π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃)
    (A₁ : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (A₂ : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv)
    (A₃ : QExecAdversary n In Out NetQ₃ NetR₃ AdvQ AdvR LP LN₃ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qAdvantage π₁ π₃ A₁ A₃ C Z κ z ≤
      qAdvantage π₁ π₂ A₁ A₂ C Z κ z + qAdvantage π₂ π₃ A₂ A₃ C Z κ z :=
  Game.advantage_triangle _ _ _

/-! ### Emulation -/

/-- Concrete quantum UC emulation: protocol `π` emulates protocol `φ` with simulator overhead `g`
and error `ε`. Every quantum adversary `A` with per-activation budget `pA` has a quantum simulator
`S` with per-activation budget `pS ≤ g (κ + pA κ)` such that every quantum environment with budget
`pZ`, whatever the corrupted parties and its input, distinguishes `(π, A)` from `(φ, S)` with
advantage at most `ε pA pZ κ`. The quantifiers are those of `EmulatesWithin`: the simulator's
register is part of the simulator, and the environment's initial state part of the environment.

Every lending type is finite: the protocols' party and network ports (`LP`, `LN₁`, `LN₂`) and the
adversary's port (`LAdv`, over which the quantifier ranges). A call lends an embedding of its
lending type into the caller's register, which is finite (`Wires`), so a port with an infinite
lending type cannot be called, and protocols that differ only behind such a port would emulate each
other trivially.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `EmulatesWithin` (UC emulation of [Canetti2020], Definition 15, with the
differences listed there), with these further differences.
* The environment, the adversary, the simulator and the protocols are quantum machines: each acts
  on its own register of wires by unitaries and computational-basis measurements, and every port
  may lend wires of the caller for the duration of a call (`QMachine`).
* The environment's wires start in an arbitrary state, chosen with the environment; this models
  quantum advice. Every machine's register starts in `|0⟩`.
* The protocol machine holds one register for all parties. Static corruption reroutes party calls
  and gives the adversary no separate per-party wires. Ideal functionalities keep classical state.
* An arbitrary unitary is one call: budgets bound interaction, not quantum running time.

*Status.* This notion is novel to this library. Its execution and advantage reduce exactly to the
classical ones for classical participants (`qExec_ofMachine`, `qAdvantage_classical`), so the
notion restricted to classical participants is `EmulatesWithin`
(`emulatesWithin_iff_qAdvantage_toQ`); no implication between `QEmulatesWithin` itself and
`EmulatesWithin` is proved. It is reflexive and transitive (`QEmulatesWithin.refl`,
`QEmulatesWithin.trans`). For call-bounded replacement of one child in a local execution,
see `CslibFrontier/Crypto/Protocols/UC/Quantum/Composition/Replacement.lean`. -/
-- The `Finite` instances are guards: they restrict the notion to callable ports.
@[expose, nolint unusedArguments]
def QEmulatesWithin [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN₁ κ q)]
    [∀ κ q, Finite (LN₂ κ q)] (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool), qAdvantage π φ A S C Z κ z ≤ ε pA pZ κ

/-- Concrete quantum UC realization: protocol `π` emulates the ideal protocol of the quantum ideal
functionality `F` (`QIdealFunctionality.toQProtocol`), which may act on the wires the parties and
the backdoor queries lend. A classical functionality `F` is realized as `F.toQ`, whose ideal
protocol is the lift of the classical one (`IdealFunctionality.toQ_toQProtocol`). The backdoor
lending `LB` is finite, as the lending of every port in `QEmulatesWithin`.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `RealizesWithin` (UC realization of [Canetti2020], Definition 20), with
`QEmulatesWithin` in place of `EmulatesWithin` and an ideal functionality that may act on lent
wires.

*Status.* This notion is novel to this library. Its relation to `RealizesWithin` is that of
`QEmulatesWithin` to `EmulatesWithin`: the executions agree for classical participants, and no
implication between the two notions is proved. -/
abbrev QRealizesWithin {BackQ BackR : Type} {LB : ℕ → BackQ → Type} [∀ κ x, Finite (LP κ x)]
    [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LB κ q)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QEmulatesWithin π F.toQProtocol g ε

namespace QEmulatesWithin

variable [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LN₁ κ q)]
  [∀ κ q, Finite (LN₂ κ q)] [∀ κ q, Finite (LN₃ κ q)]

/-- A larger error bound is still an error bound. -/
theorem mono {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : QEmulatesWithin π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    QEmulatesWithin π φ g ε' := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR LAdv A pA hA
  exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans (hε pA pZ κ)⟩

/-- Every protocol emulates itself with zero error: the adversary is its own simulator. -/
theorem refl (π : QProtocol n In Out NetQ NetR O LP LN) :
    QEmulatesWithin π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ _ _ A pA hA => ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z =>
    le_of_eq (qAdvantage_self π A C Z κ z)⟩

/-- Transitivity of concrete quantum UC emulation, as `EmulatesWithin.trans`: the simulator for
`π₂`'s simulator is a simulator for the original adversary, and the errors add, the second at the
intermediate simulator's budget bound. -/
theorem trans {π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
    {π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QEmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : QEmulatesWithin π₂ π₃ g₂₃ ε₂₃) :
    QEmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  let pMid := g₁₂.comp (Polynomial.X + pA)
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    h₂₃ AdvQ AdvR LAdv S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA pS₃ :=
    SimPolyBound.trans (fun κ => by
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      hS₃g
  refine ⟨S₃, pS₃, hS₃, hbound, fun C Z pZ hZ κ z => ?_⟩
  calc qAdvantage π₁ π₃ A S₃ C Z κ z
      ≤ qAdvantage π₁ π₂ A S₂ C Z κ z + qAdvantage π₂ π₃ S₂ S₃ C Z κ z :=
        qAdvantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z
    _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ :=
        add_le_add (hadv₁₂ C Z pZ hZ κ z)
          (hadv₂₃ C Z pZ hZ κ z)

end QEmulatesWithin

/-! ### Classical participants -/

/-- For classical participants the quantum advantage is the classical one. -/
theorem qAdvantage_classical (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    qAdvantage (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
        (φ.toQ (LN := fun _ _ => Empty)) (A.toQ (LAdv := fun _ _ => Empty)) S.toQ C Z.toQ κ z =
      advantage π φ A S C Z κ z := by
  unfold qAdvantage advantage
  rw [qExec_ofMachine, qExec_ofMachine]

/-- `EmulatesWithin`, with the advantage computed by the quantum execution of the classical
participants: a corollary of `qAdvantage_classical`. The budgets are the classical ones, which are
the quantum budgets of the lifted participants (`ExecAdversary.toQ_polyBounded`,
`Environment.toQ_polyBounded`). It says nothing about `QEmulatesWithin`, whose adversaries,
simulators and environments range over quantum ones. -/
theorem emulatesWithin_iff_qAdvantage_toQ (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    (∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (pA : Polynomial ℕ),
      A.PolyBounded pA →
      ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            qAdvantage (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
              (φ.toQ (LN := fun _ _ => Empty)) (A.toQ (LAdv := fun _ _ => Empty)) S.toQ C
              Z.toQ κ z ≤ ε pA pZ κ) ↔
      EmulatesWithin π φ g ε := by
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qAdvantage_classical π φ A S C Z κ z).symm.trans_le (hadv C Z pZ hZ κ z)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qAdvantage_classical π φ A S C Z κ z).trans_le (hadv C Z pZ hZ κ z)⟩

/-- A routed port lends the wires of its selected branch, which form a finite type. -/
theorem finiteLendSum {A B : Type} {L : A → Type} {R : B → Type}
    [∀ a, Finite (L a)] [∀ b, Finite (R b)] (q : A ⊕ B) : Finite (Sum.elim L R q) := by
  cases q with
  | inl a => exact inferInstanceAs (Finite (L a))
  | inr b => exact inferInstanceAs (Finite (R b))

end Cslib.Crypto.Protocols.UC.Quantum
