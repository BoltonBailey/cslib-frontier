/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Wrapper
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.PassRight
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Execution
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Routing

/-!
# Routing the outer protocol inside a quantum tester

To test a child protocol, the tester runs the outer protocol and accesses the same
global setup. The caller supplies the outer machine with its setup view already in place.
The tester can also send requests directly to that setup.

## Main definitions

* `LiveQPT.testerLayer` exposes the child's network, routes corruptions and passes
  the setup port through to the tester.

## Main results

* `LiveQPT.testerLayer_isQPT` certifies a single controller across all parameters and
  corruption sets.
* `LiveQPT.testerLayer_replyBounded` transports a runtime-support reply bound on the outer
  protocol through wrapping, static corruption routing, and setup pass-through, bounding
  forwarded child-network and setup replies by normalization after truncation to
  `PPTParam.replyBound`.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
  {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LNQ : ℕ → RoutedNetQ n SubIn NQ → Type}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
    (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
  {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
  {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
  {cardNQ : ℕ → RoutedNetQ n SubIn NQ → ℕ}
  {nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)}
  {lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q)}

/-- The outer machine used by the tester in a child execution. The setup request map
is the identity. Static corruption routing acts on the protocol before the setup port
is exposed, so direct setup calls bypass that routing. -/
abbrev testerLayer (LNQ : ℕ → RoutedNetQ n SubIn NQ → Type) (NR : Type)
    (ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
      (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
      (protocolSpec n In Out NetQ NetR)) :=
  fun k (C : Finset (Fin n)) =>
    ((Live.wrap (LNQ k) NR (LG k) (GS k) id (ρ k C)).routeCorrupt C).passRight

/-- The routed layer is strict QPT if the outer protocol is strict QPT, the party
index and the additional wire counts are efficient, and the setup admits uniform
normalization. -/
theorem testerLayer_isQPT
    (h : QMachine.IsDepQPTFamily (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
      (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN))
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hn : iG.UniformNormalization) (hc : HasLendCard n iG cG)
    (hw : HasLendCard n (.const (WordInterface.net nq)) cardNQ) :
    QMachine.IsDepQPTFamily (testerLayer LNQ NR ρ)
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      ((DepWordInterface.const (WordInterface.protocol party (party.sum (net.sum nq)))).sum iG)
      (lendSum (lendSum lendS lendNQ) lG)
      (lendSum (lendSum lendP (lendSum lendP (lendSum lendN lendNQ))) lG) := by
  obtain ⟨cert⟩ := h
  exact ⟨DepQPTCertificate.passRight (DepQPTCertificate.routeCorrupt _
    (wrapCert cert nq lendNQ hw) (DepRoute.Encoding.fixed party (net.sum nq) hp)) hn hc⟩

/-- A polynomial bound on the outer protocol's supported exported replies transports through
the routed tester layer. Forwarded child-network replies and direct setup replies are
normalized after truncation to `p.replyBound`, so variable-length classical reply types
such as `List Bool` need no type-wide constant bound. -/
theorem testerLayer_replyBounded
    (hρ : QMachine.IsDepReplyBounded (L := fun k => Sum.elim (LP k) (LN k)) ρ
      ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
      (.const (WordInterface.protocol party net)) (lendSum lendS lG))
    (hn : iG.UniformNormalization) :
    QMachine.IsDepReplyBounded (testerLayer LNQ NR ρ)
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      ((DepWordInterface.const (WordInterface.protocol party (party.sum (net.sum nq)))).sum iG)
      (lendSum (lendSum lendS lendNQ) lG) :=
  QMachine.IsDepReplyBounded.passRight
    (QMachine.IsDepReplyBounded.routeCorrupt (wrap_replyBounded nq lendNQ hρ)) hn

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
