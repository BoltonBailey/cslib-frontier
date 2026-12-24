/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.Execution

/-!
# Computational replacement of one fixed UC child

A tester supplies party inputs, controls an adversary and observes one bit. A sampler draws its
auxiliary input on the unary security parameter. The sampler and tester are uniform strict-PPT
programs. A resource profile specifies the network encoding and any further admission conditions
for adversaries and testers. The ideal profile receives the same tester under the same static
corruption set, which lets a second replacement use the simulator chosen by the first.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`: execution-capped computational
  emulation; the first concrete realization consumer is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` chooses one eligible simulator for each
  eligible adversary before the corruption set, tester and auxiliary-input distribution are chosen.
* `Cslib.Crypto.Protocols.UC.Computational.Witness` records that simulator's eligibility,
  transport of admitted testers, and negligible distinguishing advantage.
* `Cslib.Crypto.Protocols.UC.Computational.Profile.all`, `.andTester`, `.withAdversaryCap`,
  `.execCut`: composable profile cut combinators for building and refining source and target
  profiles.
* `Cslib.Crypto.Protocols.UC.Computational.ProtocolCap` and
  `Cslib.Crypto.Protocols.UC.Computational.ExecCap`: reachable reply caps on the routed protocol
  and combined adversary/protocol execution boundaries (both source-side and ideal-side).

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation.exists_efficient_exec`:
  one simulator with strict-PPT real and ideal execution laws; consumption is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn.trans` and `.mono`:
  transitivity and profile monotonicity of `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.Witness.of_dummy`: lift a designated dummy-adversary
  witness to any control port via black-box `compSim` composition; eligibility of `compSim D A`
  and the two tester transports are caller-supplied premises.
* `Cslib.Crypto.Protocols.UC.Computational.oneChildWitness` lifts a witness for the child under the
  dummy adversary. Its premises certify the full simulator and the admission of testers across the
  two interfaces. `Cslib.Crypto.Protocols.UC.Computational.oneChild_of_emulates` selects the witness
  from child emulation when these premises hold for every simulator witnessing the dummy case.
* `Cslib.Crypto.Protocols.UC.Computational.innerTester_ppt_of_cuts` proves strict PPT of the
  child tester from reachable reply bounds at the adversary and parent.
* `Cslib.Crypto.Protocols.UC.Computational.adversaryCap_compSim`: composing any adversary with a
  globally reply-bounded simulator preserves `AdversaryCap`.
* `Cslib.Crypto.Protocols.UC.Computational.Witness.isPPT_ideal_exec`: under `ExecCap`, the output
  law of untruncated `UC.exec` is realized by one strict-PPT machine (given polynomial-time
  party-index extraction). A target profile built with `Profile.execCut` admits a simulator only on
  tests where the replies of the routed functionality stay under a polynomial-time computable cap,
  excluding simulators that grow replies exponentially by self-echo. This hardening is opt-in:
  `Witness` and `EmulatesOn` are unchanged, existing realization theorems whose target profiles
  carry no cap do not yet exclude such simulators (tracked in
  [#10521](https://github.com/cslib-community/cslib-frontier/issues/10521#issuecomment-7416774574)),
  and adopting a capped target on an echoing functionality typically also needs a source-side cap
  and a cap-carry lemma for the simulator.

These are original rules for Frontier's typed, fixed-party, static-corruption execution (#6043).
`Close` quantifies over *uniform* strict-PPT auxiliary-input samplers (`IsPPTOn encUnary encBits`),
not non-uniform polynomial advice sequences. The PPT conditions in `Profile.Eligible` and
`Profile.Tests` govern the adversary, simulator, tester, and auxiliary-input sampler under
unary-`replyBound` lowered execution; because `Close` runs untruncated `exec`, certifying that an
ideal (or real) execution has an output law realized by a strict-PPT machine is obtained here by
bounding both interaction links via `ExecCap` (`Profile.execCut`) together with `Protocol.IsPPT`
and polynomial-time party-index extraction.
Running-time certificates for protocol code are separate. The endpoint identities use the existing
single-child routing equations.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Probability Turing.MultiTapeTM

/-- Auxiliary-input sampler indexed by the security parameter. -/
abbrev Sampler := ℕ → ProbComp (List Bool)

/-- A Boolean execution given the security parameter and auxiliary input. -/
abbrev Run := ℕ → List Bool → ProbComp Bool

/-- Sample the auxiliary word once, then run the typed execution at that input. -/
@[expose] noncomputable def sampled (run : Run) (draw : Sampler) (k : ℕ) : Game :=
  (draw k).eval.bind fun z => (run k z).eval

/-- Negligible distinguishing advantage for each uniform strict-PPT auxiliary-input sampler. -/
abbrev Close (x y : Run) : Prop :=
  Game.Indistinguishable (sampled x) (sampled y) (IsPPTOn encUnary encBits)

/-- Identical output laws at every auxiliary word suffice for sampled indistinguishability. -/
theorem Close.of_eval_eq {x y : Run} (h : ∀ k z, (x k z).eval = (y k z).eval) :
    Close x y := by
  intro draw _
  simp [sampled, h]

/-- The encoding of the routed network port and the resource conditions on its participants. -/
structure Profile (n : ℕ) (I O NQ NR Q R : Type) where
  /-- Encoding used to certify adversaries at this endpoint. -/
  network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)
  /-- Additional admission condition on the entire adversary family. -/
  adversary : ExecAdversary n I O NQ NR Q R → Prop
  /-- Additional admission condition on a tester for this adversary and corruption set. -/
  tester : ExecAdversary n I O NQ NR Q R → Finset (Fin n) → Environment n I O Q R → Prop

namespace Profile
variable {n : ℕ} {I O NQ NR Q R : Type}

/-- The adversary has a strict-PPT certificate and meets the endpoint admission condition. -/
@[expose] def Eligible (p : Profile n I O NQ NR Q R) (control : WordPort Q R)
    (A : ExecAdversary n I O NQ NR Q R) : Prop :=
  A.IsPPT p.network control ∧ p.adversary A

/-- The environment has a strict-PPT certificate and meets the condition for this interaction. -/
@[expose] def Tests (p : Profile n I O NQ NR Q R) (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (A : ExecAdversary n I O NQ NR Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) : Prop :=
  Z.IsPPT party control ∧ p.tester A C Z

/-- Unconstrained baseline profile imposing only strict PPT on adversaries and testers. -/
@[expose] def all (network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)) :
    Profile n I O NQ NR Q R where
  network := network
  adversary _ := True
  tester _ _ _ := True

/-- Strengthen a profile by conjoining an additional admission predicate on testers. -/
@[expose] def andTester (p : Profile n I O NQ NR Q R)
    (T : ExecAdversary n I O NQ NR Q R → Finset (Fin n) → Environment n I O Q R → Prop) :
    Profile n I O NQ NR Q R :=
  { p with tester := fun A C Z => p.tester A C Z ∧ T A C Z }

/-- Eligibility under `Profile.all` is plain strict PPT of the adversary. -/
@[simp] theorem eligible_all_iff (network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR))
    (control : WordPort Q R) (A : ExecAdversary n I O NQ NR Q R) :
    (all (Q := Q) (R := R) network).Eligible control A ↔ A.IsPPT network control := by
  simp [all, Eligible]

/-- Test admission under `Profile.all` is plain strict PPT of the environment. -/
@[simp] theorem tests_all_iff (network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR))
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n)) (Z : Environment n I O Q R) :
    (all (Q := Q) (R := R) network).Tests party control A C Z ↔ Z.IsPPT party control := by
  simp [all, Tests]

/-- `andTester` leaves adversary eligibility unchanged. -/
@[simp] theorem eligible_andTester_iff (p : Profile n I O NQ NR Q R)
    (T : ExecAdversary n I O NQ NR Q R → Finset (Fin n) → Environment n I O Q R → Prop)
    (control : WordPort Q R) (A : ExecAdversary n I O NQ NR Q R) :
    (p.andTester T).Eligible control A ↔ p.Eligible control A := Iff.rfl

/-- Test admission under `p.andTester T` decomposes into `p.Tests` and `T`. -/
@[simp] theorem tests_andTester_iff (p : Profile n I O NQ NR Q R)
    (T : ExecAdversary n I O NQ NR Q R → Finset (Fin n) → Environment n I O Q R → Prop)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n)) (Z : Environment n I O Q R) :
    (p.andTester T).Tests party control A C Z ↔ p.Tests party control A C Z ∧ T A C Z := by
  simp [andTester, Tests, and_assoc]
end Profile

section Security
variable {n : ℕ} {I O N₁ R₁ N₂ R₂ N₃ R₃ Q R : Type}

/-- Security of a designated simulator. Both executions use the same environment-facing word
ports, corruption set, environment and auxiliary-input sampler. -/
structure Witness (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O N₁ R₁ Q R) (t : Profile n I O N₂ R₂ Q R)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (S : ExecAdversary n I O N₂ R₂ Q R) : Prop where
  /-- The simulator qualifies as an adversary for the ideal endpoint. -/
  eligible : t.Eligible control S
  /-- Every admitted real test remains admitted with the simulator. -/
  carry : ∀ C Z, p.Tests party control A C Z → t.Tests party control S C Z
  /-- Every admitted real test has negligible distinguishing advantage. -/
  close : ∀ C Z, p.Tests party control A C Z → Close (exec X A C Z) (exec F S C Z)

/-- For each eligible adversary, one simulator works for every admitted test and sampler. -/
@[expose] def EmulatesOn (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O N₁ R₁ Q R) (t : Profile n I O N₂ R₂ Q R)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂) : Prop :=
  ∀ A, p.Eligible control A → ∃ S, Witness party control p t X F A S

section Transitivity
variable {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {u : Profile n I O N₃ R₃ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}

/-- Chain two designated simulations through the same middle adversary and profile. -/
theorem Witness.trans {A : ExecAdversary n I O N₁ R₁ Q R}
    {S : ExecAdversary n I O N₂ R₂ Q R} {T : ExecAdversary n I O N₃ R₃ Q R}
    (first : Witness party control p t X F A S) (second : Witness party control t u F G S T) :
    Witness party control p u X G A T :=
  ⟨second.eligible, fun C Z hz => second.carry C Z (first.carry C Z hz),
    fun C Z hz => Game.Indistinguishable.trans (first.close C Z hz)
      (second.close C Z (first.carry C Z hz))⟩

/-- Reuse the first simulator as an eligible adversary at the middle endpoint. -/
theorem EmulatesOn.trans
    (first : EmulatesOn party control p t X F) (second : EmulatesOn party control t u F G) :
    EmulatesOn party control p u X G := by
  intro A ha
  obtain ⟨S, lower⟩ := first A ha
  obtain ⟨T, upper⟩ := second S lower.eligible
  exact ⟨T, lower.trans upper⟩

/-- Monotonicity of a designated witness: strengthening source test admission and weakening
target eligibility/test transport preserves `Witness`. -/
theorem Witness.mono
    {p' : Profile n I O N₁ R₁ Q R} {t' : Profile n I O N₂ R₂ Q R}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    (w : Witness party control p t X F A S)
    (htE : t.Eligible control S → t'.Eligible control S)
    (hpT : ∀ C Z, p'.Tests party control A C Z → p.Tests party control A C Z)
    (htT : ∀ C Z, p'.Tests party control A C Z →
      t.Tests party control S C Z → t'.Tests party control S C Z) :
    Witness party control p' t' X F A S :=
  ⟨htE w.eligible, fun C Z hz => htT C Z hz (w.carry C Z (hpT C Z hz)),
    fun C Z hz => w.close C Z (hpT C Z hz)⟩

/-- Monotonicity of `EmulatesOn`: contravariant on source eligibility/tests and covariant on
target eligibility/tests. Enables chaining asymmetric source and target profiles through
`EmulatesOn.trans`. -/
theorem EmulatesOn.mono
    {p' : Profile n I O N₁ R₁ Q R} {t' : Profile n I O N₂ R₂ Q R}
    (h : EmulatesOn party control p t X F)
    (hpE : ∀ A, p'.Eligible control A → p.Eligible control A)
    (htE : ∀ S, t.Eligible control S → t'.Eligible control S)
    (hpT : ∀ A, p'.Eligible control A → ∀ C Z,
      p'.Tests party control A C Z → p.Tests party control A C Z)
    (htT : ∀ A S, p'.Eligible control A → t.Eligible control S → ∀ C Z,
      p'.Tests party control A C Z →
      t.Tests party control S C Z → t'.Tests party control S C Z) :
    EmulatesOn party control p' t' X F := by
  intro A ha
  obtain ⟨S, w⟩ := h A (hpE A ha)
  exact ⟨S, w.mono (htE S) (hpT A ha) (htT A S ha w.eligible)⟩

/-- Lift a designated dummy-adversary witness to any control port and profile pair `(p, t)` via
black-box simulator composition `compSim D A`. The three premises (`hsim`, `habsorb`, `hcarry`)
are caller-supplied certificates for eligibility of `compSim D A` and both tester transports
(mirroring `oneChildWitness`). -/
theorem Witness.of_dummy
    {net₁ : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : Profile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    (child : Witness party net₁ pDum tDum X F (dummyAdversary n _ _) D)
    (hsim : t.Eligible control (compSim D A))
    (habsorb : ∀ C Z, p.Tests party control A C Z →
      pDum.Tests party net₁ (dummyAdversary n _ _) C (absorbAdversary C A Z))
    (hcarry : ∀ C Z, p.Tests party control A C Z →
      tDum.Tests party net₁ D C (absorbAdversary C A Z) →
      t.Tests party control (compSim D A) C Z) :
    Witness party control p t X F A (compSim D A) := by
  refine ⟨hsim, fun C Z hz => hcarry C Z hz (child.carry C _ (habsorb C Z hz)),
    fun C Z hz draw hdraw => ?_⟩
  have h := child.close C _ (habsorb C Z hz) draw hdraw
  have hL : sampled (exec X A C Z) draw =
      sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw := by
    funext κ; unfold sampled; congr 1; funext z; rw [exec_eq_exec_dummy]
  have hR : sampled (exec F (compSim D A) C Z) draw =
      sampled (exec F D C (absorbAdversary C A Z)) draw := by
    funext κ; unfold sampled; congr 1; funext z; rw [exec_compSim]
  simpa only [hL, hR] using h
end Transitivity
end Security

section OneChild
variable {n : ℕ} {I O N B J K XQ XR FQ FR Q R : Type}
  (P : HybridProtocol n I O N B J K) (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)

variable (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))

/-- The child-only tester runs the outer tester, adversary and statically routed parent. -/
abbrev innerTester (C : Finset (Fin n))
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (Z : Environment n I O Q R) := absorbHybrid C P (absorbAdversary C A Z)

/-- The full routed real network interface. Successive sum tags choose the parent
party, parent raw network, child party, or child raw network. -/
abbrev outerNetPort (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin n × J) (Option K)) (subNet : WordPort XQ XR) :=
  WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet))

/-- Reachable replies when the tester runs the outer adversary internally. -/
abbrev AdversaryCap {U V : Type}
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort U V) (control : WordPort Q R)
    (A : Adversary n Q R U V) (C : Finset (Fin n)) (Z : Environment n I O Q R) :=
  ReplyCap (fun k set => liftAdversary (A k set)) (WordInterface.exec party net) party control C Z

/-- Reachable parent replies after the tester has absorbed the adversary. -/
abbrev ParentCap (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin n × J) (Option K)) (subNet : WordPort XQ XR)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) :=
  ReplyCap (fun k set => routeCorrupt set (hybridWrap (P k set)))
    (WordInterface.exec sub (WordPort.sum sub subNet)) party (outerNetPort party raw sub subNet)
    C (absorbAdversary C A Z)

section Resource
variable {P} {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
    {sub : WordPort (Fin n × J) (Option K)} {subNet : WordPort XQ XR} {control : WordPort Q R}
    {A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R}
    {C : Finset (Fin n)} {Z : Environment n I O Q R}

/-- Absorbing the adversary and parent preserves strict PPT when both links have reachable caps. -/
theorem innerTester_ppt_of_cuts (hP : P.IsPPT party raw sub)
    (hidx : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hA : A.IsPPT (outerNetPort party raw sub subNet) control) (hZ : Z.IsPPT party control)
    (capA : AdversaryCap party (outerNetPort party raw sub subNet) control A C Z)
    (capP : ParentCap P party raw sub subNet A C Z) :
    (innerTester P C A Z).IsPPT sub (WordPort.sum sub subNet) := by
  have hAZ := hZ.absorbAdversary_of_reachable hA C capA
  obtain ⟨L, hc, fit⟩ := capP
  exact hAZ.absorbHybrid_of_reachable hidx hP C L hc fit
end Resource

/-- Moving the adversary and parent into the tester preserves the real sampled output law. -/
theorem real_endpoint
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) (draw : Sampler) (κ : ℕ) :
    sampled (exec (compose P X) A C Z) draw κ =
    sampled (exec X (dummyAdversary n _ _) C (innerTester P C A Z)) draw κ := by
  unfold sampled
  congr 1
  funext z
  rw [exec_eq_exec_dummy (compose P X) A, exec_compose_dummy]

/-- Moving the parent and outer adversary into the tester leaves the child simulator in its
network position and preserves the ideal sampled output law. -/
theorem ideal_endpoint
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) (draw : Sampler) (κ : ℕ) :
    sampled (exec (compose P F) (compSim (hybridSim D) A) C Z) draw κ =
    sampled (exec F D C (innerTester P C A Z)) draw κ := by
  unfold sampled
  congr 1
  funext z
  rw [exec_compSim, eval_exec_compose_hybridSim]

section Designated
variable
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (childParty : WordPort (Fin n × J) (Option K))
    (childControl : WordPort (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (p : Profile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (t : Profile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R)
    (px : Profile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (pf : Profile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (child : Witness childParty childControl px pf X F (dummyAdversary n _ _) D)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)

include child

/-- Lift a designated child witness through this parent and outer adversary. The three resource
premises certify the composed simulator, admit the absorbed tester for the real child, and return
its ideal admission to the outer interface. -/
theorem oneChildWitness
    (sim : t.Eligible control (compSim (hybridSim D) A))
    (absorb : ∀ C Z, p.Tests party control A C Z →
      px.Tests childParty childControl (dummyAdversary n _ _) C (innerTester P C A Z))
    (carry : ∀ C Z, p.Tests party control A C Z →
      pf.Tests childParty childControl D C (innerTester P C A Z) →
      t.Tests party control (compSim (hybridSim D) A) C Z) :
    Witness party control p t (compose P X) (compose P F) A (compSim (hybridSim D) A) := by
  refine ⟨sim, ?_, ?_⟩
  · intro C Z hz
    exact carry C Z hz (child.carry C _ (absorb C Z hz))
  · intro C Z hz draw hdraw
    have h := child.close C _ (absorb C Z hz) draw hdraw
    simpa only [ideal_endpoint P F D A, real_endpoint P X A] using h

end Designated

/-- Child emulation supplies a witness for the dummy adversary. The resource premises may
use all properties of that witness to lift it through an eligible outer adversary. For a
specific simulator with its own cost proof, use `oneChildWitness` directly. -/
theorem oneChild_of_emulates
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (childParty : WordPort (Fin n × J) (Option K))
    (childControl : WordPort (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (p : Profile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (t : Profile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R)
    (px : Profile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (pf : Profile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (child : EmulatesOn childParty childControl px pf X F)
    (hdummy : px.Eligible childControl (dummyAdversary n _ _))
    (sim : ∀ S, Witness childParty childControl px pf X F (dummyAdversary n _ _) S →
      ∀ A, p.Eligible control A →
      t.Eligible control (compSim (hybridSim S) A))
    (absorb : ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      px.Tests childParty childControl (dummyAdversary n _ _) C (innerTester P C A Z))
    (carry : ∀ S, Witness childParty childControl px pf X F (dummyAdversary n _ _) S →
      ∀ A, p.Eligible control A →
      ∀ C Z, p.Tests party control A C Z →
        pf.Tests childParty childControl S C (innerTester P C A Z) →
      t.Tests party control (compSim (hybridSim S) A) C Z) :
    EmulatesOn party control p t (compose P X) (compose P F) := by
  obtain ⟨S, witness⟩ := child _ hdummy
  intro A ha
  exact ⟨compSim (hybridSim S) A,
    oneChildWitness P X F S party control childParty childControl p t px pf witness A
      (sim S witness A ha) (absorb A ha) (carry S witness A ha)⟩
end OneChild

/-- Composing any adversary `A` with a globally reply-bounded simulator `D` preserves
`AdversaryCap`: every exported reply of `liftAdversary D` fits in a polynomial-time computable
bound, so instantiating `A`'s `AdversaryCap` at that reply bound bounds `compSim D A`. -/
theorem adversaryCap_compSim {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂} {control : WordPort AdvQ AdvR}
    {D : Adversary n NetQ₁ NetR₁ NetQ₂ NetR₂} {A : Adversary n AdvQ AdvR NetQ₁ NetR₁}
    (hDR : Machine.IsReplyBounded D (WordInterface.net net₂) (WordInterface.net net₁))
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hcapA : AdversaryCap party net₁ control A C Z) :
    AdversaryCap party net₂ control (compSim D A) C Z :=
  ReplyCap.compSim hDR hcapA

section ExecHardening

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ NQ NR Q R : Type}

/-- Reachable replies of the statically routed protocol `F` when interacting with the tester
after absorbing adversary `A` (at either a source real protocol or an ideal functionality). Together
with `AdversaryCap`, this closes the untruncated protocol–adversary–tester feedback loop
(`isPPT_exec_of_reachable`). -/
abbrev ProtocolCap (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (F : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) : Prop :=
  ReplyCap (fun k set => corruptRouter set (F k set)) WordInterface.empty party
    (WordPort.sum party net) C (absorbAdversary C A Z)

/-- Combined reachable reply caps on both interaction boundaries of `exec F A C Z` (source-side
or ideal-side): the adversary–tester link (`AdversaryCap`) and the routed
protocol–absorbed-tester link (`ProtocolCap`). -/
abbrev ExecCap (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (control : WordPort Q R) (F : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) : Prop :=
  AdversaryCap party (WordPort.sum party net) control A C Z ∧
    ProtocolCap party net F A C Z

namespace Profile

/-- Strengthen a profile by requiring `AdversaryCap` on every admitted `(A, C, Z)`. The caller
must pass the same `party` and `control` ports used by the enclosing `Witness` or `EmulatesOn`. -/
@[expose] def withAdversaryCap (p : Profile n I O NQ NR Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R) :
    Profile n I O NQ NR Q R :=
  p.andTester (fun A C Z => AdversaryCap party p.network control A C Z)

/-- Canonical execution-capped profile for `F` on routed network port `WordPort.sum party net`
(used on either source protocols such as `sigSource` or opt-in hardened ideal targets, tracked in
[#10521](https://github.com/cslib-community/cslib-frontier/issues/10521#issuecomment-7416774574)):
adversaries satisfy strict PPT and every admitted interaction carries `ExecCap`. When `F`
is strict PPT and `party` exposes the party index in polynomial time, `Witness.isPPT_ideal_exec`
certifies that the output law of untruncated `exec F S C Z` is realized by one strict-PPT machine;
`party`, `net`, `control`, and `F` must match the enclosing `Witness` or `EmulatesOn` statement. -/
@[expose] def execCut (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (control : WordPort Q R) (F : Protocol n I O NQ NR) : Profile n I O NQ NR Q R where
  network := WordPort.sum party net
  adversary _ := True
  tester A C Z := ExecCap party net control F A C Z

/-- Test admission under `p.withAdversaryCap` decomposes into `p.Tests` and `AdversaryCap`. -/
@[simp] theorem tests_withAdversaryCap_iff (p : Profile n I O NQ NR Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n)) (Z : Environment n I O Q R) :
    (p.withAdversaryCap party control).Tests party control A C Z ↔
      p.Tests party control A C Z ∧ AdversaryCap party p.network control A C Z :=
  tests_andTester_iff p _ party control A C Z

/-- Eligibility under `Profile.execCut` is plain strict PPT of the adversary/simulator. -/
@[simp] theorem eligible_execCut_iff (party : WordPort (Fin n × I) (Option O))
    (net : WordPort NQ NR) (control : WordPort Q R) (F : Protocol n I O NQ NR)
    (A : ExecAdversary n I O NQ NR Q R) :
    (execCut party net control F).Eligible control A ↔
      A.IsPPT (WordPort.sum party net) control := by
  simp [execCut, Eligible]

/-- Test admission under `Profile.execCut` is strict PPT of `Z` together with `ExecCap`. -/
@[simp] theorem tests_execCut_iff (party : WordPort (Fin n × I) (Option O))
    (net : WordPort NQ NR) (control : WordPort Q R) (F : Protocol n I O NQ NR)
    (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n)) (Z : Environment n I O Q R) :
    (execCut party net control F).Tests party control A C Z ↔
      Z.IsPPT party control ∧ ExecCap party net control F A C Z := by
  simp [execCut, Tests]

end Profile

/-- A witness whose target profile enforces `ExecCap` at `(C, Z)` guarantees that the output law
of untruncated ideal execution `exec F S C Z` is realized by one strict-PPT machine in `(1^κ, z)`
(given `F.IsPPT` and polynomial-time party-index extraction). -/
theorem Witness.isPPT_ideal_exec {party : WordPort (Fin n × I) (Option O)}
    {net₂ : WordPort N₂ R₂} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    (w : Witness party control p t X F A S)
    (htnet : t.network = WordPort.sum party net₂)
    {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (htcap : t.Tests party control S C Z → ExecCap party net₂ control F S C Z)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (hz : p.Tests party control A C Z) :
    IsPPT encBool (fun κ z => exec F S C Z κ z) := by
  have hS : S.IsPPT (WordPort.sum party net₂) control := htnet ▸ w.eligible.1
  have hT := w.carry C Z hz
  exact isPPT_exec_of_reachable hparty hF hS hT.1 C (htcap hT).1 (htcap hT).2

/-- Execution-bounded emulation. Both protocols are efficient, both profiles enforce reachable
reply caps on both links, and the simulator must preserve those caps for admitted tests. -/
structure BoundedEmulation (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (realNet : WordPort N₁ R₁) (idealNet : WordPort N₂ R₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂) : Prop where
  /-- Routing the party interface is efficient. -/
  routing : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n))
  /-- Efficiency of the real protocol. -/
  real : X.IsPPT party realNet
  /-- Efficiency of the ideal protocol. -/
  ideal : F.IsPPT party idealNet
  /-- Emulation at the matched execution-capped profiles. -/
  emulates : EmulatesOn party control (Profile.execCut party realNet control X)
    (Profile.execCut party idealNet control F) X F

/-- One simulator works for all admitted tests, and both untruncated executions have strict-PPT
output laws. A merely local simulator certificate would not give this conclusion. -/
theorem BoundedEmulation.exists_efficient_exec
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {realNet : WordPort N₁ R₁} {idealNet : WordPort N₂ R₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    (h : BoundedEmulation party control realNet idealNet X F)
    (A : ExecAdversary n I O N₁ R₁ Q R) (hA : A.IsPPT (WordPort.sum party realNet) control) :
    ∃ S : ExecAdversary n I O N₂ R₂ Q R,
      Witness party control (Profile.execCut party realNet control X)
        (Profile.execCut party idealNet control F) X F A S ∧
      ∀ C Z, (Profile.execCut party realNet control X).Tests party control A C Z →
        IsPPT encBool (fun κ z => exec X A C Z κ z) ∧
        IsPPT encBool (fun κ z => exec F S C Z κ z) := by
  obtain ⟨S, w⟩ := h.emulates A ⟨hA, trivial⟩
  refine ⟨S, w, fun C Z hz => ?_⟩
  exact ⟨isPPT_exec_of_reachable h.routing h.real hA hz.1 C hz.2.1 hz.2.2,
    w.isPPT_ideal_exec rfl (fun ht => ht.2) h.routing h.ideal hz⟩

end ExecHardening
end Cslib.Crypto.Protocols.UC.Computational
