/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Pair
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Routing
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink

/-!
# Testing a child of an authenticated quantum protocol

The tester for a composite protocol talks to the dummy on the routed network. Moving
the outer protocol into this tester gives a tester for the child. The two protocols
reserve disjoint positions in one setup. Installing the outer protocol in the tester
preserves its authenticated origins and those of the original tester.

* `FixedPort` fixes the message types and codecs but lets the loan depend on the
  security parameter and request.
* `CallerFamily.absorb` runs the caller with fresh zero wires alongside the original advice.
* `CallerFamily.tests_absorb` proves admission under `Computational.Global.Profile.all`.
  It requires a runtime-support polynomial reply bound (`QMachine.IsDepReplyBounded`) on
  the caller's stamped machine; forwarded child-network and setup replies are normalized
  after truncation at the caller's cap, so variable-length reply types can grow with `k`.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {In Out SubIn SubOut NQ NR Q R : Type}

/-- A fixed word codec together with the wire order at each security parameter. -/
structure FixedPort (A B : Type) where
  /-- Request and reply encodings. -/
  word : WordPort A B
  /-- Wires lent by the requester. -/
  wires : ℕ → A → Type
  /-- Number of lent wires. -/
  count : ℕ → A → ℕ
  /-- Order of the lent wires in a request. -/
  lend : ∀ k q, wires k q ≃ Fin (count k q)

/-- Tag requests and replies by port, keeping the wire order of the selected port. -/
abbrev FixedPort.sum {A B : Type} (p : FixedPort A B) (q : FixedPort Q R) :
    FixedPort (A ⊕ Q) (B ⊕ R) :=
  ⟨p.word.sum q.word, fun k => Sum.elim (p.wires k) (q.wires k),
    fun k => Sum.elim (p.count k) (q.count k), lendSum p.lend q.lend⟩

/-- The dummy exposes the routed network as the tester's control port. -/
abbrev FixedPort.boundary (x : FixedPort (Fin n × In) (Option Out)) (a : FixedPort Q R) :=
  Boundary.const x.word (x.sum a).word x.lend (x.sum a).lend

/-- Present network `b` while keeping the control port of `a`. The dummy uses
`a` for both. A simulator can face a different network on the same boundary. -/
abbrev FixedPort.routed {Q' R' : Type} (x : FixedPort (Fin n × In) (Option Out))
    (a : FixedPort Q R) (b : FixedPort Q' R') :
    RoutedPort (x.boundary a) (Network.const b.wires R') :=
  RoutedPort.const x.word (x.sum a).word x.lend (x.sum a).lend b.word b.lend

variable (d : Global.Deployment n) (E : ∀ k, Set (d.position k))

/-- Reserve the caller's positions alongside the child's in the same setup. -/
abbrev reserve : Global.Deployment n :=
  { d with held := fun k => d.held k ∪ E k }

variable (x : FixedPort (Fin n × In) (Option Out))
  (y : FixedPort (Fin n × SubIn) (Option SubOut)) (m : FixedPort NQ NR)

/-- The outer protocol has its own network, the child's party port and the setup
positions in `E`. The two register indices are the family and execution parameters. -/
structure CallerFamily where
  /-- Private quantum register. -/
  reg : ℕ → ℕ → Type
  /-- Wire layout of the private register. -/
  [wires : ∀ k j, Wires (reg k j)]
  /-- The protocol at each family index. -/
  prog : ∀ k, Live.Hybrid (E k) (d.lend k) (d.reply k) x.wires m.wires
    y.wires (reg k) Out NR SubOut

attribute [instance] CallerFamily.wires

namespace CallerFamily

variable {d E x y m} (ρ : CallerFamily d E x y m) {a : FixedPort Q R}

/-- Stamp the caller's setup requests on the diagonal used by its QPT certificate. -/
abbrev stamped := fun k C =>
  Quantum.GlobalPort.bindRight (Stamped (d.position k) (d.lend k k))
    (Stamped (d.position k) (d.reply k)) (inside (E k)) (ρ.prog k k C)

/-- Run the caller in the child tester with the original auxiliary input and advice. -/
abbrev absorb (hd : ∀ k, Disjoint (d.held k) (E k)) (C : Corruptions n)
    (Z : Global.Tester (reserve d E) (x.boundary (m.sum (y.sum a))) C) :
    Global.Tester d (y.boundary a) C :=
  fun k => Live.absorbHybrid (hd k) (ρ.prog k) C (Z k)

private theorem stamped_absorb (hd : ∀ k, Disjoint (d.held k) (E k)) (C : Corruptions n)
    (Z : Global.Tester (reserve d E) (x.boundary (m.sum (y.sum a))) C) :
    Global.Tester.stamped (ρ.absorb hd C Z) =
      (Global.Tester.stamped Z).link (testerLayer (y.sum a).wires R ρ.stamped) C := by
  refine congrArg (DepQEnvironmentOn.mk (fun k => (Z k).Reg k ⊕ ρ.reg k k)
    (fun k z => zeroExtend ((Z k).init k z) (Wires.card (ρ.reg k k)))) ?_
  funext k z
  refine (Live.bindEnv_absorbHybrid (hd k) (ρ.prog k) C (Z k) k z).trans ?_
  have h := Live.wrap_bindRight ((y.sum a).wires k) R
    (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
    id (inside (E k)) (ρ.prog k k C)
  exact congrArg
    (fun M => ((QMachine.routeCorrupt C M).passRight.host ((Z k).Reg k)).link _) h.symm

/-- Every admitted composite dummy test gives an admitted child dummy test.
The caller has one strict-QPT controller for all parameters and corruption sets, and its
supported replies are polynomially bounded in the encoded activation parameter (`hρR`).
Forwarded child-network and setup replies are normalized after truncation at `p.replyBound`. -/
theorem tests_absorb
    (hρ : QMachine.IsDepQPTFamily
      (LE := fun k => Sum.elim (x.wires k) (m.wires k)) ρ.stamped
      ((DepWordInterface.const (WordInterface.net y.word)).sum d.port.words)
      (.const (WordInterface.protocol x.word m.word))
      (lendSum y.lend d.port.lend) (lendSum x.lend m.lend))
    (hρR : QMachine.IsDepReplyBounded
      (L := fun k => Sum.elim (x.wires k) (m.wires k)) ρ.stamped
      ((DepWordInterface.const (WordInterface.net y.word)).sum d.port.words)
      (.const (WordInterface.protocol x.word m.word))
      (lendSum y.lend d.port.lend))
    (hd : ∀ k, Disjoint (d.held k) (E k))
    (hp : ComputableInPolyTime (fun w => (x.word.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hn : d.port.words.UniformNormalization) (hc : HasLendCard n d.port.words d.port.card)
    (hw : HasLendCard n (.const (WordInterface.net (y.sum a).word)) (y.sum a).count)
    {C : Corruptions n} {Z : Global.Tester (reserve d E) (x.boundary (m.sum (y.sum a))) C}
    (hz : let outer := m.sum (y.sum a)
      let w := x.routed outer outer
      (Global.Profile.all w).Tests (Global.dummyAdversary w) C Z) :
    (Global.Profile.all (y.routed a a)).Tests (Global.dummyAdversary (y.routed a a)) C
      (ρ.absorb hd C Z) := by
  refine ⟨?_, trivial⟩
  rw [Global.Tester.IsQPTWithAdvice, stamped_absorb]
  have h := testerLayer_isQPT (lendNQ := (y.sum a).lend) hρ hp hn hc hw
  exact hz.1.link_of_reachable h C
    (DepReplyCap.of_global _ _ (testerLayer_replyBounded (lendNQ := (y.sum a).lend) hρR hn))

end CallerFamily
end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
