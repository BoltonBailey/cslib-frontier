/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Placement

/-!
# Linking a quantum environment with advice

The linked controller places the caller on even wires and the hosted machine on odd
wires. `QuantumAdvice.interleave` moves one copy of the caller's advice to the even
positions. All odd positions start at zero. The advice width doubles, independently
of the size of the hosted machine's private register.

* `QuantumAdvice.Placed.interleave` proves the initial-state equality on every device
  large enough for the new layout, including devices of odd width.
* `DepQEnvironmentOn.IsQPTWithAdvice.link_of_reachable` transports the controller
  and advice when a polynomial-time cap covers the replies that the caller can reach.
* `DepQEnvironmentOn.IsQPTWithPolyAdvice.link_of_reachable` extends the same link
  to advice that can depend arbitrarily on the classical auxiliary word.
* `DepQEnvironmentOn.IsQPTWithAdvice.absorbAdversary_of_reachable` applies the result
  to an adversary lifted past a party port.
* `DepQEnvironmentOn.IsQPTWithAdvice.isQPT_run_of_reachable` gives the output law
  on the relocated advice when the link closes all ports.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

namespace QuantumAdvice

private def evenPos (t : ℕ) : WirePos (Fin t) :=
  WirePos.comap (WirePos.interleave Fin.valEmbedding (Fin.valEmbedding (n := t)))
    Function.Embedding.inl

/-- Move each advice qubit to its even position. All odd positions are fresh zeros.
The relocated register depends only on the original advice. -/
def interleave (a : QuantumAdvice) : QuantumAdvice where
  width κ := 2 * a.width κ
  poly := (PolynomiallyBounded.const 2).mul a.poly
  state κ := padState (evenPos (a.width κ)) (2 * a.width κ)
    (fun i => Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0 < 2)) (a.state κ)

/-- Interleaving reserves one fresh wire for each advice wire. -/
@[simp] theorem interleave_width (a : QuantumAdvice) (κ : ℕ) :
    a.interleave.width κ = 2 * a.width κ := by simp [interleave]

variable {V O : Type} [Wires V] [Wires O] {a : QuantumAdvice} {κ : ℕ}
    {pos : WirePos V} {s : DeviceState (Wires.card V) Unit Unit}

/-- If the caller occupied its advice positions before a link, the joint register
after the link carries precisely the same advice at even positions. -/
theorem Placed.interleave (h : a.Placed κ pos s) (q : WirePos O) :
    a.interleave.Placed κ (WirePos.interleave pos q) (zeroExtend s (Wires.card O)) := by
  intro m hm hw
  let t := (m + 1) / 2
  have ht (v : V) : pos v < t := by
    have hv := hm (.inl v)
    rw [WirePos.interleave_inl] at hv
    unfold t
    omega
  have hq (i : Fin t) : evenPos t i < m := by
    change 2 * i.val < m
    unfold t at i
    omega
  have hw' : a.width κ ≤ t := by
    change 2 * a.width κ ≤ m at hw
    unfold t
    omega
  rw [padState_zeroExtend]
  refine (padState_comp (posFin pos t ht) (evenPos t) m hq s).symm.trans ?_
  refine (congrArg (padState (evenPos t) m hq) (h t ht hw')).trans ?_
  refine (padState_comp (posFin Fin.valEmbedding t (fun i : Fin (a.width κ) => i.isLt.trans_le hw'))
    (evenPos t) m hq (a.state κ)).trans ?_
  exact (padState_comp (posFin (evenPos (a.width κ)) (2 * a.width κ)
    (fun i => Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0 < 2))) Fin.valEmbedding m
    (fun i => i.isLt.trans_le hw) (a.state κ)).symm

end QuantumAdvice

section Link

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {L S : (κ : ℕ) → ιS κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (κ : ℕ) → ιI κ → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {cardS : (κ : ℕ) → ιS κ → ℕ} {lendS : ∀ κ q, L κ q ≃ Fin (cardS κ q)}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S} {a : QuantumAdvice}

/-- Linking a certified machine preserves one copy of the advice, uniformly in the
classical auxiliary input. Only reachable replies need fit the polynomial-time cap. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.link_of_reachable
    (hZ : Z.IsQPTWithAdvice iS lendS a) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hcap : Computational.DepReplyCap M iI iS lendI C Z) :
    (Z.link M C).IsQPTWithAdvice iI lendI a.interleave := by
  refine DepQEnvironmentOn.HasQPTController.link_of_reachable hZ hM C hcap ?_
  exact fun _ q hi κ z => (hi κ z).interleave (q κ)

/-- A global reply bound supplies the cap for the advised link. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.link
    (hZ : Z.IsQPTWithAdvice iS lendS a) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsDepReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    (Z.link M C).IsQPTWithAdvice iI lendI a.interleave :=
  hZ.link_of_reachable hM C (.of_global Z C hMR)

/-- Linking also preserves polynomial-width advice chosen separately for each auxiliary
word. One controller, placement and doubled width schedule work for all word families. -/
theorem DepQEnvironmentOn.IsQPTWithPolyAdvice.link_of_reachable
    (hZ : Z.IsQPTWithPolyAdvice iS lendS) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hcap : Computational.DepReplyCap M iI iS lendI C Z) :
    (Z.link M C).IsQPTWithPolyAdvice iI lendI := by
  refine DepQEnvironmentOn.HasQPTController.link_of_reachable hZ hM C hcap ?_
  rintro _ q ⟨width, hpoly, hi⟩
  refine ⟨fun κ => 2 * width κ, (PolynomiallyBounded.const 2).mul hpoly, fun z => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hi z
  exact ⟨a.interleave, funext a.interleave_width, fun κ => (ha κ).interleave (q κ)⟩

end Link

section Absorb

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type} [∀ κ, Wires (O κ)]
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
  {Z : DepQEnvironmentOn (fun κ => Sum.elim (LL κ) (LE κ)) (fun κ => L κ ⊕ₒ E κ)}
  {a : QuantumAdvice}

/-- Absorbing the lifted adversary preserves the caller's advice and uniform program
under the same reachable reply cap used for zero-initialized environments. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.absorbAdversary_of_reachable
    (hZ : Z.IsQPTWithAdvice (iL.sum iE) (lendSum lendL lendE) a)
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap (DepLift.machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) C Z) :
    (Z.link (DepLift.machine M L LL) C).IsQPTWithAdvice
      (iL.sum iR) (lendSum lendL lendR) a.interleave := by
  obtain ⟨cert⟩ := hA
  exact hZ.link_of_reachable ⟨cert.liftRight iL lendL hnorm hcard⟩ C hcap

end Absorb

section Run

variable {n : ℕ} {O ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {cardS : ∀ κ, ι κ → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {M : (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) (S κ)}
  {a : QuantumAdvice}

/-- The native closed execution has the output law of a uniform word program on the
relocated advice. Its polynomial device budget includes both the advice and fresh work. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.isQPT_run_of_reachable
    (hZ : Z.IsQPTWithAdvice iS lendS a)
    (hM : QMachine.IsDepQPTFamily M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lendS)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) C Z) :
    Quantum.IsQPTWithAdvice a.interleave encBool
      (fun κ z => (M κ C).run (Z κ z) (Z.init κ z)) :=
  (hZ.link_of_reachable hM C hcap).closed

end Run

end Cslib.Crypto.Protocols.UC.Quantum
