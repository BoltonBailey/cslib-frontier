/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWrap
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Replacement
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalTester
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Routing
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational replacement of a local quantum subprotocol

`compose_party` replaces one child of a strict-QPT parent using standard party encodings.
The party and network message types are fixed. The external control interface, private
registers and wire loans may vary with the security parameter. The comparison uses
classical inputs from uniform PPT samplers and zero-initialized tester wires.

## Main results

* `compose_dummy` absorbs the parent into the tester and lifts the child simulator.
  The two execution identities transport the child's dummy witness. The computational
  dummy theorem then attaches each outer adversary to the lifted simulator.
* `compose` obtains that witness from child emulation for arbitrary party encodings
  with efficient party routing and a rejecting default child reply.

The child and composite have different resource conditions. The child must handle
every strict-QPT tester, including the absorbed parent. Its simulator must have a
uniform bound on state growth per call. At the composite boundary `Profile.importBounded`
restricts tester calls and imposes no additional simulator growth condition.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface Computational

section Child

variable {n : ℕ} {B : Boundary n} {N N' : Network} {w : RoutedPort B N} {v : RoutedPort B N'}

/-- Require the imported-call and control-reply bounds and a certificate with
uniform state growth over typed requests. Testers need only be strict QPT. -/
@[expose] def childProfile (w : RoutedPort B N) : Profile B N where
  network := w
  tester _ _ _ := True
  adversary A := (Profile.importBounded w).adversary A ∧
    ∃ m : DepQPTCertificate (fun κ C => A κ κ C) w.words B.control.words w.lend B.control.lend,
      m.BoundedGrowth

/-- The source dummy meets every resource condition of the inner profile. -/
private theorem eligible_dummy
    (hn : w.words.UniformNormalization) (hc : HasLendCard n w.words w.card) :
    (childProfile (B := dummyBoundary w) w).Eligible (Computational.dummyAdversary w) := by
  obtain ⟨cert, hg, _⟩ := exists_forwardCertificate (lend := w.lend) hn hc
  have he := Profile.Eligible.importBounded (Profile.eligible_bounded_dummy w hn hc)
  exact ⟨he.1, he.2, cert, hg⟩

/-- Discharge tester absorption and simulator attachment using the native dummy theorem. -/
private theorem promote {X : Family B N} {F : Family B N'}
    {D : Computational.Adversary (dummyBoundary w) N'}
    (h : Witness (childProfile (B := dummyBoundary w) w) (childProfile (B := dummyBoundary w) v)
      (X.onDummy w) (F.onDummy w) (Computational.dummyAdversary w) D)
    (hn : B.party.words.UniformNormalization)
    (hc : HasLendCard n B.party.words B.party.card) :
    EmulatesOn (Profile.importBounded w) (Profile.importBounded v) X F := by
  obtain ⟨ht, ⟨hr, p, hb⟩, hg⟩ := h.eligible
  exact EmulatesOn.of_dummy (D := D) ⟨⟨ht, trivial⟩, fun _ _ hz => hz, h.close⟩ hr hg hn hc p hb

end Child

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type}
  {O O₁ O₂ : ℕ → Type} [∀ κ, Wires (O κ)]
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {cs : ℕ → Fin n × SubIn → ℕ}
  {c₁ : ℕ → NQ₁ → ℕ} {c₂ : ℕ → NQ₂ → ℕ}
  {lp : ∀ κ x, LP κ x ≃ Fin (cp κ x)} {ln : ∀ κ x, LN κ x ≃ Fin (cn κ x)}
  {ls : ∀ κ x, LS κ x ≃ Fin (cs κ x)}
  {l₁ : ∀ κ x, L₁ κ x ≃ Fin (c₁ κ x)} {l₂ : ∀ κ x, L₂ κ x ≃ Fin (c₂ κ x)}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {a : WordPort NQ₁ NR₁} {b : WordPort NQ₂ NR₂}
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
  {π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁}
  {φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂}

/-- Absorb the outer wrapper into a security-dependent family of testers. -/
private theorem qAbsorbHybrid_isQPT
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun κ => Sum.elim (cs κ) (c₁ κ)))
    (C : Corruptions n)
    (Z : Tester (Boundary.const party (party.sum (net.sum (sub.sum a))) lp
      (lendSum lp (lendSum ln (lendSum ls l₁)))))
    (hz : (DepQEnvironmentOn.diagonal Z).IsQPT
      (.const (WordInterface.protocol party (party.sum (net.sum (sub.sum a)))))
      (lendSum lp (lendSum lp (lendSum ln (lendSum ls l₁))))) :
    (DepQEnvironmentOn.diagonal (fun κ => qAbsorbHybrid C ρ (Z κ))).IsQPT
      (.const (WordInterface.protocol sub (sub.sum a))) (lendSum ls (lendSum ls l₁)) := by
  have hh := QHybridProtocol.IsQPT.hybridWrap (nq := sub.sum a)
    (lendSum ls l₁) (hc.comp (g := fun x : PPTParam n × List Bool =>
      (x.1, (), x.2)) (by realize_ppt)) hq
  have hm := QMachine.IsQPTFamily.routeCorrupt hp hh
  have hb := (hr.hybridWrap (sub.sum a) (lendSum ls l₁)).routeCorrupt
  exact DepQEnvironmentOn.IsQPT.link (Z := DepQEnvironmentOn.diagonal Z)
    (I := fun _ => protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))
    (iI := .const (WordInterface.protocol sub (sub.sum a)))
    (iS := .const (WordInterface.protocol party (party.sum (net.sum (sub.sum a)))))
    (lendI := lendSum ls (lendSum ls l₁))
    (lendS := lendSum lp (lendSum lp (lendSum ln (lendSum ls l₁))))
    (M := fun κ D => ((ρ κ D).hybridWrap (LNQ := Sum.elim (LS κ) (L₁ κ))
      (NQ := RoutedNetQ n SubIn NQ₁) (NR := RoutedNetR SubOut NR₁)).routeCorrupt D)
    hz hm hb C

variable {U V : ℕ → Type} {L : (κ : ℕ) → ℕ → U κ → Type}
  (ctl : Presentation (fun κ => L κ κ) (fun κ => netSpec (U κ) (V κ)))

/-- The composed protocol has a fixed party port and a possibly growing control port. -/
abbrev routed (party : WordPort (Fin n × In) (Option Out))
    (lp : ∀ κ x, LP κ x ≃ Fin (cp κ x))
    (ctl : Presentation (fun κ => L κ κ) (fun κ => netSpec (U κ) (V κ)))
    (net : WordPort NetQ NetR) (ln : ∀ κ x, LN κ x ≃ Fin (cn κ x))
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (ls : ∀ κ x, LS κ x ≃ Fin (cs κ x))
    (a : WordPort NQ₁ NR₁) (l₁ : ∀ κ x, L₁ κ x ≃ Fin (c₁ κ x)) :
    RoutedPort (Boundary.withControl (L := L) party lp ctl)
      (Network.const (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (L₁ κ)))
        (NetR ⊕ RoutedNetR SubOut NR₁)) :=
  RoutedPort.withControl (L := L) party lp ctl (net.sum (sub.sum a))
    (lendSum ln (lendSum ls l₁))

variable {D : Computational.Adversary (Boundary.const sub (sub.sum a) ls (lendSum ls l₁))
  (Network.const L₂ NR₂)}

omit [∀ κ, Wires (O κ)] in
/-- The lifted controller preserves polynomial growth and reply bounds. Allow one
additional imported call for a request that bypasses the child. -/
private theorem lift_eligible
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (h : (childProfile (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂)).Eligible D)
    (hq : ρ.IsQPT party net sub lp ln ls) :
    (childProfile (B := dummyBoundary (routed (L := L) party lp ctl net ln sub ls a l₁))
      (routed (L := L) party lp ctl net ln sub ls b l₂)).Eligible
        (fun κ => qHybridSim LP LN Out NetR (D κ)) := by
  obtain ⟨_, ⟨hr, p, hb⟩, cert, hg⟩ := h
  obtain ⟨hρ⟩ := hq
  have hL : HasLendCard n
      ((DepWordInterface.const (WordInterface.net party)).sum (.const (WordInterface.net net)))
      (fun κ => Sum.elim (cp κ) (cn κ)) := hρ.lendCard
  have hc := hL.of_sum_left.netSum (hL.of_sum_right.netSum (show HasLendCard n
    (.const (WordInterface.net (sub.sum a))) (fun κ => Sum.elim (cs κ) (c₁ κ))
    from cert.lendCard))
  let m : QPTCertificate (LI := fun κ => Sum.elim (LS κ) (L₂ κ))
      (LE := fun κ => Sum.elim (LS κ) (L₁ κ))
      (fun κ C => D κ κ C) (WordInterface.net (sub.sum b)) (WordInterface.net (sub.sum a))
      (lendSum ls l₂) (lendSum ls l₁) := cert
  let t := liftCert party net lp ln m hz hc
  refine ⟨⟨t⟩, ⟨?_, p + 1, ?_⟩, t, lift_growth party net lp ln m hz hc hg⟩
  · exact lift_reply party net lp ln (S := fun κ C => D κ κ C)
      (a := sub.sum a) (b := sub.sum b) (l₂ := lendSum ls l₂) hz hr
  · intro κ C
    rw [Polynomial.eval_add, Polynomial.eval_one]
    exact (hb κ C).qHybridSimMachine.mono (max_le (Nat.le_succ _) (Nat.le_add_left _ _))

variable [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)]

/-- Lift a child dummy witness to emulation against every outer adversary admitted
by `Profile.importBounded`. The parent must bound its replies even on arbitrary
child responses. The ideal child port must decode a truncated empty reply as rejection. -/
theorem compose_dummy
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (child : Witness (childProfile (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
      (childProfile (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂))
      (Family.const π sub (sub.sum a) ls (lendSum ls l₁))
      (Family.const φ sub (sub.sum a) ls (lendSum ls l₁))
      (Computational.dummyAdversary (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁)) D) :
    EmulatesOn (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls a l₁))
      (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) party lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) party lp ctl) := by
  have he := lift_eligible (L := L) ctl hz child.eligible hq
  apply promote (D := fun κ => qHybridSim LP LN Out NetR (D κ)) _
    (UniformNormalization.const (WordInterface.net party)) (by
      obtain ⟨hρ⟩ := hq
      exact HasLendCard.of_sum_left (iE := .const (WordInterface.net net)) (cardE := cn)
        hρ.lendCard)
  refine child.transport he (fun _ _ h => h) ?_
  intro C Z hZ
  have hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun κ => Sum.elim (cs κ) (c₁ κ)) := by
    obtain ⟨m⟩ := child.eligible.1
    exact m.lendCard
  have ht := qAbsorbHybrid_isQPT (l₁ := l₁) hp hq hr hc C Z hZ.1
  refine ⟨C, fun κ => qAbsorbHybrid C ρ (Z κ), ⟨ht, trivial⟩, ?_, ?_⟩
  · funext κ z
    exact qExec_compose_dummy ρ π C (Z κ) κ z
  · funext κ z
    exact qExec_compose_hybridSim ρ φ (D κ) C (Z κ) κ z

/-- Replace a single child at fixed party and network message types. The external
control family, private registers and wire loans may grow with security. Computational
testers start with zero-initialized wires. -/
theorem compose
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun κ => Sum.elim (cs κ) (c₁ κ)))
    (child : EmulatesOn (childProfile (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
      (childProfile (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂))
      (Family.const π sub (sub.sum a) ls (lendSum ls l₁))
      (Family.const φ sub (sub.sum a) ls (lendSum ls l₁))) :
    EmulatesOn (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls a l₁))
      (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) party lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) party lp ctl) := by
  have hd := eligible_dummy (w := (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
    (UniformNormalization.const (WordInterface.net (sub.sum a))) hc
  obtain ⟨D, hD⟩ := child _ hd
  exact compose_dummy (L := L) ctl hp hq hr hz hD

omit [∀ κ, Wires (O₁ κ)] in
private theorem routed_card (hπ : π.IsQPT sub a ls l₁) :
    HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun κ => Sum.elim (cs κ) (c₁ κ)) := by
  obtain ⟨cert⟩ := hπ
  have hL : HasLendCard n
      ((DepWordInterface.const (WordInterface.net sub)).sum (.const (WordInterface.net a)))
      (fun κ => Sum.elim (cs κ) (c₁ κ)) := cert.lendCard
  exact hL.of_sum_left.netSum hL.of_sum_right

variable [NeZero n] {i : WordPort In Out} {j : WordPort SubIn SubOut}

/-- For standard party presentations the child protocol's own certificate suffices
for all lending counts. Routing and malformed-reply handling are automatic. -/
theorem compose_party
    (hq : ρ.IsQPT (WordPort.party i) net (WordPort.party j) lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net (WordPort.party j))
      (WordInterface.protocol (WordPort.party i) net) ls)
    (hπ : π.IsQPT (WordPort.party j) a ls l₁)
    (child : EmulatesOn
      (childProfile (RoutedPort.const (WordPort.party j) ((WordPort.party j).sum a) ls
        (lendSum ls l₁) a l₁))
      (childProfile (RoutedPort.const (WordPort.party j) ((WordPort.party j).sum a) ls
        (lendSum ls l₁) b l₂))
      (Family.const π (WordPort.party j) ((WordPort.party j).sum a) ls (lendSum ls l₁))
      (Family.const φ (WordPort.party j) ((WordPort.party j).sum a) ls (lendSum ls l₁))) :
    EmulatesOn (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls a l₁))
      (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) (WordPort.party i) lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) (WordPort.party i) lp ctl) := by
  exact compose (L := L) ctl (WordPort.computable_partyIndex i) hq hr rfl
    (routed_card hπ) child

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
