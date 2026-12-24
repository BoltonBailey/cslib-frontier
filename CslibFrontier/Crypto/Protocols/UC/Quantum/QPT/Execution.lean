/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution

/-!
# Strict QPT for fixed-interface quantum UC execution

Each fixed port has one type of messages at every security parameter. The number of
wires lent on a call can grow. A tester first talks to the lifted adversary, then the
linked tester talks to the protocol after static corruption routing.

## Main definitions

* `qAbsorbAdversary` runs the adversary inside the tester and leaves the party port exposed.

## Main results

* `qExec_eq_run_qAbsorbAdversary` identifies the native output law after this reassociation.
* `QMachine.IsDepReplyBounded.routeCorrupt` and `QMachine.IsReplyBounded.routeCorrupt` transport
  a reply bound through static routing.
* `isQPT_exec` certifies the native law from strict QPT participants, efficient party-index
  decoding and global reply bounds on the original protocol and adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- Run the adversary inside the environment for a fixed corruption set. The lifted adversary
passes party calls through to the protocol and retains its register beside the environment's. -/
@[expose] noncomputable def qAbsorbAdversary (C : Finset (Fin n))
    (A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv)
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) : QEnvironment n In Out NetQ NetR LP LN :=
  Z.link (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out)) C

/-- Reassociating the execution preserves its output law, including the effect of wire loans. -/
theorem qExec_eq_run_qAbsorbAdversary [∀ κ, Wires (O κ)]
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qExec π A C Z κ z =
      ((π κ C).routeCorrupt C).run ((qAbsorbAdversary C A Z) κ z)
        ((qAbsorbAdversary C A Z).init κ z) :=
  QMachine.run_comp _ _ _ _

/-- Static corruption routing preserves a dependent-import reply bound on a fixed protocol export,
adding at most one tag bit and optionally answering a party call with `none`. -/
theorem QMachine.IsDepReplyBounded.routeCorrupt {ιI : ℕ → Type} {LI I : (κ : ℕ) → ιI κ → Type}
    {iI : DepWordInterface I} {cardI : ∀ κ, ιI κ → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) (I κ) (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    (h : QMachine.IsDepReplyBounded M iI (.const (WordInterface.protocol party netPort)) lendI) :
    QMachine.IsDepReplyBounded (fun κ C => (M κ C).routeCorrupt C)
      iI (.const (WordInterface.protocol party (WordPort.sum party netPort))) lendI := by
  obtain ⟨bound, hpoly, hle⟩ := h
  refine ⟨fun p => bound p + (party.reply none).length + 1, (hpoly.add (.const _)).add (.const _),
    fun p q => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq <;> intro pos s x hx
  · by_cases hi : i ∈ p.corrupted
    · simp only [hi, qpt_simps, qLowerWith_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · simp only [hi, not_false_eq_true, qpt_simps] at hx
      exact (hle p (.inl (i, inp)) pos s x hx).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · by_cases hi : i ∈ p.corrupted
    · simp only [hi, qpt_simps] at hx
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact Nat.succ_le_succ ((hle p (.inl (i, inp)) pos s y hy).trans (Nat.le_add_right _ _))
    · simp only [hi, not_false_eq_true, qpt_simps, qLowerWith_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact Nat.succ_le_succ (Nat.le_add_left _ _)
  · simp only [qpt_simps] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact Nat.succ_le_succ ((hle p (.inr nq) pos s y hy).trans (Nat.le_add_right _ _))

/-- Routing adds at most one tag bit and can also answer a party call with `none`. -/
theorem QMachine.IsReplyBounded.routeCorrupt {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {iI : WordInterface I} {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    (h : QMachine.IsReplyBounded M iI (WordInterface.protocol party netPort) lendI) :
    QMachine.IsReplyBounded (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI :=
  QMachine.IsDepReplyBounded.routeCorrupt h

variable {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {adv : WordPort AdvQ AdvR} {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
  {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
  {cardA : ℕ → AdvQ → ℕ} {lendA : ∀ κ q, LAdv κ q ≃ Fin (cardA κ q)}
  [∀ κ, Wires (O κ)]
  {π : QProtocol n In Out NetQ NetR O LP LN}
  {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
  {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}

/-- For a fixed corruption set, the native execution of three strict QPT participants
is a strict QPT law given polynomial-time party-index decoding and global polynomial
reply bounds on the original protocol and adversary. The proof derives both reachable
reply caps after routing and lifting. -/
theorem isQPT_exec
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsQPT party net lendP lendN)
    (hπR : QMachine.IsReplyBounded π WordInterface.empty (WordInterface.protocol party net)
      (cardI := fun _ _ => 0) (fun _ e => e.elim))
    (hA : A.IsQPT (WordInterface.net (WordPort.sum party net)) adv (lendSum lendP lendN) lendA)
    (hAR : QMachine.IsReplyBounded A.machine (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv) (lendSum lendP lendN))
    (hZ : Z.IsQPT (WordInterface.exec party adv) (lendSum lendP lendA))
    (C : Finset (Fin n)) :
    Quantum.IsQPT encBool (fun κ z => qExec π A C Z κ z) :=
  Computational.isQPT_run_of_reachable
    (w := Computational.RoutedPort.const party adv lendP lendA net lendN)
    (F := Computational.Family.const π party adv lendP lendA)
    (A := fun _ => A) (Z := fun _ => Z) (C := C)
    (.const _) (Computational.Family.isRoutedQPT_const hπ hparty) hA hZ
    (Computational.ExecCap.of_global C _ (.const _) hAR hπR.routeCorrupt)

end Cslib.Crypto.Protocols.UC.Quantum
