/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Concrete
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Computational UC Emulation for Random-Oracle Bit Commitment

Upgrades `roCommitProtocol` against `fcom` to uniform strict-PPT `UC.Computational.EmulatesOn`
over admissible adversaries (`SteadyAdversaryAdmissible`), excluding adversaries that retain
replies across activations (`steady`) or whose request lengths depend on untruncated replies
(`sends`); removing this restriction is tracked in #5293.

The emulation holds across all `C : Finset (Fin 2)` whenever `saltBits`, `outBits` are unary
polytime and eventually `≥ κ` (#8377, #5293). It is scoped to this library's static-corruption,
single-session, two-party, pull-based local port word model (not ITM UC [Canetti2020]), local
programmable `froDyadic` (not global setup [CanettiDPW2007]), built-in authenticated `0 → 1`
channel, and `SteadyAdversaryAdmissible` / `AdversaryCap` restrictions (`dummyAdversary` is
admitted unconditionally alongside every strict-PPT environment via `roCommit_dummy_witness` and
`roCommitSource_tests_dummy`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitReplyCap`: concrete reply-prefix truncation cap
  `max (saltBits κ) (outBits κ) + 10` covering all reachable real and simulated replies.
* `Cslib.Crypto.Protocols.UC.roCommitSource`: real-world `Computational.Profile` for
  `roCommitProtocol` over `control` requiring `SteadyAdversaryAdmissible` and `AdversaryCap`.
* `Cslib.Crypto.Protocols.UC.roCommitTarget`: unrestricted ideal-world `Computational.Profile` for
  `fcom` at `fcomIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.roCommitRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.roCommitRuntimeTarget`: `RuntimeBudget`-indexed concrete profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitSource_eligible_dummy`: `dummyAdversary` is unconditionally
  eligible under `roCommitSource roCommitRealNetPort`.
* `Cslib.Crypto.Protocols.UC.roCommitSource_tests_dummy`: every strict-PPT environment is
  unconditionally admitted when paired with `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.roCommit_dummy_concreteWitness`: concrete runtime-aware
  `Computational.ConcreteWitness` for `dummyAdversary` with explicit error
  `roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps)` (requiring no asymptotic growth
  bound on `saltBits` or `outBits`).
* `Cslib.Crypto.Protocols.UC.roCommit_admissible_witness`: explicit uniform strict-PPT
  `Computational.Witness` certifying `compSim (roCommitSim saltBits outBits) A` for eligible `A`.
* `Cslib.Crypto.Protocols.UC.roCommit_dummy_witness`: unconditional dummy-adversary
  `Computational.Witness` pairing `dummyAdversary` with `roCommitSim`, derived directly from
  `roCommit_dummy_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`.
* `Cslib.Crypto.Protocols.UC.roCommit_emulatesOn_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` of `fcom.toProtocol` by `roCommitProtocol saltBits outBits` over
  admissible adversaries (`SteadyAdversaryAdmissible`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [R. Canetti, Y. Dodis, R. Pass, and S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Polynomial Turing Turing.MultiTapeTM
open ROCommitmentInternal (lt_two_pow_dyadic roCommitSim_step_cases)
open scoped NNReal ENNReal

private abbrev execIface : WordInterface ROExecSpec :=
  WordInterface.exec fcomPartyPort roCommitRealNetPort

private abbrev RODummy := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR

private abbrev RealSt :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

private abbrev rlen (r : ROCommitRoutedR) := (roCommitRealNetPort.reply r).length

/-- Concrete reply-prefix truncation cap covering every reachable encoded reply of both
`roCommitProtocol saltBits outBits` and `execMachine fcom.toProtocol (roCommitSim saltBits
outBits)` at security parameter `κ`. -/
@[expose, scoped grind =] def roCommitReplyCap (sb ob : ℕ → ℕ) (κ : ℕ) : ℕ :=
  max (sb κ) (ob κ) + 10

private theorem memoize_dyadic_inv {ob : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {ca ca' : List (ROCommitQuery × ℕ)} {v : ℕ} (hca : ∀ e ∈ ca, e.2 < 2 ^ ob κ)
    (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample ob κ).eval) q ca).support) :
    v < 2 ^ ob κ ∧ ∀ e ∈ ca', e.2 < 2 ^ ob κ :=
  RandomOracle.memoize_invariant (fun _ => (dyadicSample ob κ).eval)
    (fun _ y => y < 2 ^ ob κ) q ca hca (fun _ hv => lt_two_pow_dyadic hv) (v, ca') hm

private theorem reply_len_commit {sb ob : ℕ → ℕ} {κ h : ℕ} (hh : h < 2 ^ ob κ) :
    rlen (.inr (.inl (.commitMsg (some h)))) ≤ roCommitReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow hh
  grind

private theorem reply_len_open {sb ob : ℕ → ℕ} {κ : ℕ} {o : ROCommitQuery} (ho : o.2 < 2 ^ sb κ) :
    rlen (.inr (.inl (.openMsg (some o)))) ≤ roCommitReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow ho
  grind

private theorem reply_len_ro {sb ob : ℕ → ℕ} {κ v : ℕ} (hv : v < 2 ^ ob κ) :
    rlen (.inr (.inr (.inl (some v)))) ≤ roCommitReplyCap sb ob κ ∧
      rlen (.inr (.inr (.inr v))) ≤ roCommitReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow hv
  simp only [rlen, ro_commit_simps]
  grind

private def RealInv (sb ob : ℕ → ℕ) (κ : ℕ) (st : RealSt) : Prop :=
  st.2.secParam = κ ∧ (∀ e ∈ st.2.cache, e.2 < 2 ^ ob κ) ∧ match st.1.1 with
    | .idle => True
    | .committed h (_, r) | .opened h (_, r) => h < 2 ^ ob κ ∧ r < 2 ^ sb κ

private theorem realStep_plain_pure_inv {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : ROCommitNetQ} {st st' : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ} {r : ROCommitNetR} {x : ROCommitRoutedR × RealSt}
    (hp : ((roCommitHybrid sb κ C).handle (.inr nq)).run st = pure (r, st'))
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl nq)))).run (st, ro))).support)
    (hr : rlen (.inr (.inl r)) ≤ roCommitReplyCap sb ob κ) (hi : RealInv sb ob κ (st', ro)) :
    rlen x.1 ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  have hmem := (closeEval_real_plainNet_pure sb ob κ C nq st st' ro r hp) ▸ hx
  supp_cases hmem
  exact ⟨hr, hi⟩

private theorem realStep_deliverCommit_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (c : ℕ)
    (comm : CommitterState ℕ ROCommitQuery) (recS : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hinv : RealInv sb ob κ ((comm, recS), ro))
    {x : ROCommitRoutedR × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl (.deliverCommit c))))).run ((comm, recS), ro))).support) :
    rlen x.1 ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  have ofAck {recS'} (hp : ((roCommitHybrid sb κ C).handle (.inr (.deliverCommit c))).run
      (comm, recS) = pure (.ack, (comm, recS'))) :=
    realStep_plain_pure_inv hp hx (by simp only [rlen, ro_commit_simps]; grind) ⟨hsec, hca, hcomm⟩
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact ofAck (by simp [roCommitHybrid, StateT.run, h1]; rfl)
  cases recS with
  | committed _ | opened => exact ofAck (by simp [roCommitHybrid, StateT.run, h1]; rfl)
  | waiting =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact ofAck (by simp [roCommitHybrid, StateT.run, h1, h0]; rfl)
    cases comm <;> exact ofAck (by simp [roCommitHybrid, StateT.run, h1, h0]; rfl)

private theorem realStep_plain_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : ROCommitNetQ)
    (comm : CommitterState ℕ ROCommitQuery) (recS : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hinv : RealInv sb ob κ ((comm, recS), ro))
    {x : ROCommitRoutedR × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl nq)))).run ((comm, recS), ro))).support) :
    rlen x.1 ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  cases nq with
  | readCommit =>
    cases comm with
    | idle =>
      exact realStep_plain_pure_inv (r := .commitMsg none) rfl hx
        (by simp only [rlen, ro_commit_simps]; grind) ⟨hsec, hca, hcomm⟩
    | committed _ _ | opened _ _ =>
      exact realStep_plain_pure_inv rfl hx (reply_len_commit hcomm.1) ⟨hsec, hca, hcomm⟩
  | readOpen =>
    cases comm with
    | idle | committed _ _ =>
      exact realStep_plain_pure_inv (r := .openMsg none) rfl hx
        (by simp only [rlen, ro_commit_simps]; grind) ⟨hsec, hca, hcomm⟩
    | opened _ _ =>
      exact realStep_plain_pure_inv rfl hx (reply_len_open hcomm.2) ⟨hsec, hca, hcomm⟩
  | deliverCommit c =>
    exact realStep_deliverCommit_inv sb ob κ C c comm recS ro ⟨hsec, hca, hcomm⟩ hx
  | deliverOpen o =>
    by_cases hcond : (1 : Fin 2) ∉ C ∧ (∃ h, recS = .committed h) ∧
        ((0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o)
    · obtain ⟨h1, ⟨h, rfl⟩, hc⟩ := hcond
      have hmem := (closeEval_real_deliverOpen_query sb ob κ C h1 comm h o ro hsec hc) ▸ hx
      supp_cases hmem with ⟨_, hm, rfl⟩
      exact ⟨by simp only [rlen, ro_commit_simps]; grind, hsec,
        (memoize_dyadic_inv hca hm).2, hcomm⟩
    · refine realStep_plain_pure_inv (r := .ack) ?_ hx
        (by simp only [rlen, ro_commit_simps]; grind) ⟨hsec, hca, hcomm⟩
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp [roCommitHybrid, StateT.run, h1]
      cases recS with
      | waiting | opened => simp [roCommitHybrid, StateT.run, h1]
      | committed h =>
        have h0 : (0 : Fin 2) ∉ C := fun h0 => hcond ⟨h1, ⟨h, rfl⟩, .inl h0⟩
        cases comm with
        | idle | committed _ _ => simp [roCommitHybrid, StateT.run, h1, h0]
        | opened h' o' =>
          have hne : o ≠ o' := fun e => hcond ⟨h1, ⟨h, rfl⟩, .inr ⟨h', e ▸ rfl⟩⟩
          simp [roCommitHybrid, StateT.run, h1, h0, hne]

private theorem realStep_inl_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : CommitmentInput) (comm : CommitterState ℕ ROCommitQuery)
    (recS : ROReceiverState) (ro : RandomOracleState ROCommitQuery ℕ)
    (hinv : RealInv sb ob κ ((comm, recS), ro)) {x : Option CommitmentOutput × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inl (i, inp))).run ((comm, recS), ro))).support) :
    (fcomPartyPort.reply x.1).length ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  have hrep : ∀ r, (fcomPartyPort.reply r).length ≤ roCommitReplyCap sb ob κ := fun r =>
    (length_fcomPartyPort_reply_le r).trans (by grind)
  by_cases hi : i ∈ C
  · uc_norm [corruptRouter_handle_inl_of_mem _ _ hi] at hx
    supp_cases hx
    exact ⟨hrep _, hsec, hca, hcomm⟩
  have ofInl {st' r} (hp : ((roCommitHybrid sb κ C).handle (.inl (i, inp))).run (comm, recS) =
      pure (r, st')) (hc : RealInv sb ob κ (st', ro)) :
      (fcomPartyPort.reply x.1).length ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
    have hmem := (closeEval_real_inl_pure sb ob κ C hi inp (comm, recS) st' ro r hp) ▸ hx
    supp_cases hmem
    exact ⟨hrep _, hc⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases inp <;> cases comm
    · have hmem := (closeEval_real_inl_commit sb ob κ C hi _ recS ro hsec) ▸ hx
      supp_cases hmem with ⟨r, hr, ⟨h, _⟩, hmem', rfl⟩
      obtain ⟨hh, hca'⟩ := memoize_dyadic_inv hca hmem'
      exact ⟨hrep _, hsec, hca', hh, lt_two_pow_dyadic hr⟩
    case openCom.committed =>
      exact ofInl (r := none) (st' := (.opened _ _, recS))
        (by simp [roCommitHybrid, StateT.run, hi]) ⟨hsec, hca, hcomm⟩
    all_goals
      exact ofInl (r := none) (by simp [roCommitHybrid, StateT.run, hi]) ⟨hsec, hca, hcomm⟩
  · cases inp <;> cases recS <;>
      exact ofInl (st' := (comm, _))
        (by simp only [roCommitHybrid, StateT.run, hi, ↓reduceIte]; rfl)
        ⟨hsec, hca, hcomm⟩

private theorem realStep_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitRoutedQ) (st : RealSt) (hinv : RealInv sb ob κ st)
    (x : ROExecSpec q × RealSt) (hx : x ∈ (Machine.closeEval
      (((corruptRouter C (roCommitProtocol sb ob κ C)).handle q).run st)).support) :
    (execIface.reply q x.1).length ≤ roCommitReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  rcases st with ⟨⟨comm, recS⟩, ro⟩
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (nq | (⟨_, _⟩ | _)))
  · exact realStep_inl_inv sb ob κ C i inp comm recS ro ⟨hsec, hca, hcomm⟩ hx
  · have hmem := (closeEval_real_inr_inl sb ob κ C _ _ (comm, recS) ro) ▸ hx
    supp_cases hmem
    exact ⟨by change rlen (.inl none) ≤ _; simp only [rlen, ro_commit_simps]; grind,
      hsec, hca, hcomm⟩
  · exact realStep_plain_inv sb ob κ C nq comm recS ro ⟨hsec, hca, hcomm⟩ hx
  · have hmem := (closeEval_real_roParty sb ob κ C _ _ (comm, recS) ro) ▸ hx
    rw [hsec] at hmem
    supp_cases hmem with ⟨-, ⟨v, _⟩, hm, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hm
      exact ⟨(reply_len_ro (sb := sb) hv).1, rfl, hca', hcomm⟩
    · exact ⟨by change rlen (.inr (.inr (.inl none))) ≤ _; simp only [rlen, ro_commit_simps]; grind,
        hsec, hca, hcomm⟩
  · have hmem := (closeEval_real_roBackdoor sb ob κ C _ (comm, recS) ro) ▸ hx
    rw [hsec] at hmem
    supp_cases hmem with ⟨⟨v, _⟩, hm, rfl⟩
    obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hm
    exact ⟨(reply_len_ro (sb := sb) hv).2, rfl, hca', hcomm⟩

private def IdealInv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ROCommitSimState × CommitmentState) : Prop :=
  (∀ e ∈ st.1.cache, e.2 < 2 ^ ob κ) ∧ (∀ h, st.1.simCommit = some h → h < 2 ^ ob κ) ∧
    (∀ o, st.1.simOpen = some o → o.2 < 2 ^ sb κ) ∧
    ((0 : Fin 2) ∉ C → ∀ h, st.1.recState = .committed h → h < 2 ^ ob κ)

private theorem mem_support_of_runFrom_lift {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (prog : ProbOracleComp R α) (s : M.State)
    {a : α} {s' : M.State}
    (h : (a, s') ∈ (Machine.closeEval (M.runFrom (Machine.liftRightProgram L prog) s)).support) :
    a ∈ OracleComp.support prog := by
  induction prog generalizing s with
  | pure b =>
    change (a, s') ∈ (Machine.closeEval (M.runFrom (Machine.liftRightProgram L (pure b)) s)).support
      at h
    supp_cases h [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    exact Set.mem_singleton _
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change (a, s') ∈ (Machine.closeEval (M.runFrom (Machine.liftRightProgram L
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) s)).support at h
      supp_cases h [Machine.closeEval_runFrom_liftRightProgram_sample_bind] with ⟨u, h2⟩
      change a ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simp only [ProbOracleComp.support_sample, supp_norm], ih u s h2⟩
    | inr q =>
      change (a, s') ∈ (Machine.closeEval (M.runFrom (Machine.liftRightProgram L
        (ProbOracleComp.query q >>= cont)) s)).support at h
      supp_cases h [Machine.closeEval_runFrom_liftRightProgram_bind] with ⟨⟨r, s₁⟩, -, h2⟩
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨r, by rw [ProbOracleComp.supportWith_query]; exact Set.mem_univ _, ih r s₁ h2⟩

private theorem idealStep_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitRoutedQ) (st : ROCommitSimState × CommitmentState)
    (hinv : IdealInv sb ob κ C st) (x : ROExecSpec q × (ROCommitSimState × CommitmentState))
    (hx : x ∈ (Machine.closeEval
      (((execMachine fcom.toProtocol (roCommitSim sb ob) κ C).handle q).run st)).support) :
    (execIface.reply q x.1).length ≤ roCommitReplyCap sb ob κ ∧ IdealInv sb ob κ C x.2 := by
  rcases st with ⟨s, sF⟩
  obtain ⟨hca, hsc, hso, hrec⟩ := hinv
  rcases q with ⟨i, inp⟩ | nq
  · have hrep : ∀ r, (fcomPartyPort.reply r).length ≤ roCommitReplyCap sb ob κ := fun r =>
      (length_fcomPartyPort_reply_le r).trans (by grind)
    by_cases hi : i ∈ C
    · uc_norm [execMachine_handle_inl_of_mem _ _ _ _ hi] at hx
      supp_cases hx
      exact ⟨hrep _, hca, hsc, hso, hrec⟩
    · have hmem := (closeEval_ideal_handle_inl_of_notMem sb ob κ C hi inp s sF) ▸ hx
      supp_cases hmem
      exact ⟨hrep _, hca, hsc, hso, hrec⟩
  · have hmem := (closeEval_ideal_handle_inr sb ob κ C nq s sF) ▸ hx
    supp_cases hmem with ⟨⟨⟨r, s'⟩, _⟩, hm, rfl⟩
    have hack : 2 ≤ roCommitReplyCap sb ob κ := by grind
    rcases roCommitSim_step_cases sb ob κ C nq s (mem_support_of_runFrom_lift _ _ _ hm) with
      ⟨hr, rfl⟩ | ⟨h, hc, rfl, rfl⟩ | ⟨h, _, hh, rfl, rfl⟩ | ⟨o, ho, rfl, rfl⟩ |
      ⟨_, rv, h, _, hrv, hh, rfl, rfl⟩ | ⟨c, _, _, sc', rs', _, hsc', hrs', rfl, rfl⟩ |
      ⟨_, rv, hRec, h0, hrc, _, hrv, rs', hrs', rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
      ⟨_, v, _, rs', _, hmo, hrs', hr, rfl⟩
    · exact ⟨hr.trans (by grind), hca, hsc, hso, hrec⟩
    · exact ⟨reply_len_commit (hsc h hc), hca, hsc, hso, hrec⟩
    · exact ⟨reply_len_commit hh, hca, by grind, hso, hrec⟩
    · exact ⟨reply_len_open (hso o ho), hca, hsc, hso, hrec⟩
    · have hhL := hh.elim (hsc h) And.right
      exact ⟨reply_len_open hrv, fun e he => (List.mem_cons.mp he).elim (· ▸ hhL) (hca e),
        by grind, by grind, hrec⟩
    · have hscB : ∀ h, sc' = some h → h < 2 ^ ob κ := by grind
      exact ⟨hack, hca, hscB, hso, by grind⟩
    · exact ⟨hack, fun e he => (List.mem_cons.mp he).elim (· ▸ hrec h0 hRec hrc) (hca e),
        hsc, by grind, by grind⟩
    · exact ⟨hack, hca, hsc, hso, by grind⟩
    · obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hmo
      refine ⟨hr.elim (· ▸ hack) (fun e => e.elim (· ▸ (reply_len_ro hv).1)
          (· ▸ (reply_len_ro hv).2)), hca', hsc, hso, by grind⟩

/-! ### Source and target profiles, concrete runtime witnesses, and headline `EmulatesOn` -/

/-- Real-world `Computational.Profile` for `roCommitProtocol` over `control` (#8377, #5293). -/
@[expose] def roCommitSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR := ⟨roCommitRealNetPort, SteadyAdversaryAdmissible roCommitRealNetPort control,
    Computational.AdversaryCap fcomPartyPort roCommitRealNetPort control⟩

/-- Ideal-world `Computational.Profile` for `fcom` at `fcomIdealNetPort` (#8377, #5293). -/
@[expose] def roCommitTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.all fcomIdealNetPort

/-- Concrete `RuntimeBudget`-indexed real-world profile for `roCommitProtocol saltBits outBits`
over `control`, requiring `roCommitReplyCap saltBits outBits κ ≤ b.replyCap`. -/
@[expose] def roCommitRuntimeSource (saltBits outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput
      ROCommitFullNetQ ROCommitFullNetR AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitSource control)
    (roCommitReplyCap saltBits outBits)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `fcom` over `control`. -/
@[expose] def roCommitRuntimeTarget {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput
      CommitmentBackdoor (Option CommitmentOutput) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitTarget AdvQ AdvR)
    (fun _ => 0)

/-- The dummy adversary is unconditionally eligible under `roCommitSource`. -/
theorem roCommitSource_eligible_dummy :
    (roCommitSource roCommitRealNetPort).Eligible roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort,
    steadyAdversaryAdmissible_dummy 2 roCommitRealNetPort⟩

/-- Every strict-PPT environment is unconditionally admitted when paired with `dummyAdversary`. -/
theorem roCommitSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
    (hZ : Z.IsPPT fcomPartyPort roCommitRealNetPort) :
    (roCommitSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) C Z := by
  refine ⟨hZ, ?_⟩
  change Computational.AdversaryCap fcomPartyPort roCommitRealNetPort roCommitRealNetPort
    RODummy C Z
  apply Computational.ReplyCap.of_global
  simpa only [RODummy, dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) execIface

/-- Original library result (no cited source theorem): concrete runtime-aware dummy-adversary
`Computational.ConcreteWitness` for `roCommitProtocol saltBits outBits` realizing `fcom.toProtocol`
with `roCommitSim saltBits outBits`, identity cost transformer, and explicit concrete error
`roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps)` across all static corruption sets
`C ⊆ Fin 2` and all `WithinRuntime` tests whose reply cap covers `roCommitReplyCap` (#11047,
#8377; pull-based local ports, local programmable `froDyadic`, authenticated `0 → 1` channel;
not ITM UC [Canetti2020]). Requires no asymptotic growth assumption on `saltBits` or `outBits`. -/
theorem roCommit_dummy_concreteWitness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    Computational.ConcreteWitness
      (roCommitRuntimeSource saltBits outBits roCommitRealNetPort)
      (roCommitRuntimeTarget roCommitRealNetPort)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits)
      (fun _ b => b)
      (fun κ b => roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps)) := by
  refine ⟨⟨isPPT_roCommitSim hp, trivial⟩,
    fun _ _ _ _ _ h => ⟨trivial, Nat.zero_le _, h.2.2⟩,
    fun κ b C Z draw h => ?_⟩
  obtain ⟨_, hcap, hEnv, _, hAux⟩ := h
  obtain ⟨Z', hCalls, _, hEq⟩ :=
    Computational.exists_queryBounded_equiv_of_withinEnvControlTime hEnv hcap
  have hZ'bd : Z'.PolyBounded (Polynomial.C (2 * b.env.steps)) := fun κ' z' => by
    rw [Polynomial.eval_C]
    exact hCalls κ' z'
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzL : z.length ≤ b.auxLen := hAux z hz
  have hR : (exec (roCommitProtocol saltBits outBits) RODummy C Z κ z).eval =
      (exec (roCommitProtocol saltBits outBits) RODummy C Z' κ z).eval := by
    rw [exec_dummyAdversary, exec_dummyAdversary,
      SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C),
      SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C)]
    exact hEq z hzL _ (RealInv saltBits outBits κ) (realStep_inv saltBits outBits κ C)
      ((.idle, .waiting), { secParam := κ, cache := [] }) ⟨rfl, by simp, trivial⟩
  have hI : (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z' κ z).eval := by
    rw [exec, exec,
      SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ C),
      SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ C)]
    exact hEq z hzL _ (IdealInv saltBits outBits κ C) (idealStep_inv saltBits outBits κ C)
      ({}, .idle) ⟨by simp, by simp, by simp, by simp⟩
  have hAdv := advantage_roCommitSim_le saltBits outBits C hZ'bd κ z
  simpa only [advantage, Game.advantage, roCommitDummyError, roCommitConcreteDummyError,
    Polynomial.eval_C, hR, hI] using hAdv

private theorem polynomiallyBounded_roCommitReplyCap {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) : PolynomiallyBounded (roCommitReplyCap sb ob) := by
  have ofUnary {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
      PolynomiallyBounded f := by
    obtain ⟨c, d, h⟩ := hf.polyBounded_length.exists_le
    exact PolynomiallyBounded.of_forall_le c d fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using h κ
  exact (((ofUnary hp.saltBits_poly).add (ofUnary hp.outBits_poly)).add (.const 10)).mono
    (Filter.Eventually.of_forall fun κ => by grind)

/-- Original library result (no cited source theorem): unrestricted dummy-adversary
`Computational.Witness` pairing `dummyAdversary` with `roCommitSim` across all `C : Finset (Fin 2)`
and all strict-PPT environments (`roCommitSource_tests_dummy`), derived directly from
`roCommit_dummy_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime` (#11047,
#8377, #5293; pull-based local ports, local programmable `froDyadic` rather than global setup
[CanettiDPW2007], authenticated `0 → 1` channel; not ITM UC [Canetti2020]). -/
theorem roCommit_dummy_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Computational.Witness fcomPartyPort roCommitRealNetPort
      (roCommitSource roCommitRealNetPort)
      (roCommitTarget ROCommitRoutedQ ROCommitRoutedR)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits) := by
  refine (roCommit_dummy_concreteWitness hp).toWitness_runtime
    (polynomiallyBounded_roCommitReplyCap hp) fun budget hpoly => ?_
  obtain ⟨d, hle⟩ := (PolynomiallyBounded.const 2).mul hpoly.env_poly.steps_poly
  let pZ : Polynomial ℕ := X ^ d
  refine negligible_of_eventually_le (negligible_roCommitDummyError hSalt hOut pZ) ?_
  filter_upwards [hle] with κ hκ
  have hq : 2 * (budget κ).env.steps ≤ pZ.eval κ := by
    simpa only [pZ, eval_pow, eval_X] using hκ
  exact max_le_max
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hq 1)) zero_le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hq)) zero_le)

/-- Original library result (no cited source theorem): explicit uniform strict-PPT
`Computational.Witness` certifying `compSim (roCommitSim saltBits outBits) A` for admissible
adversaries `A` (`SteadyAdversaryAdmissible`, excluding adversaries that retain replies across
activations via `steady` or whose request lengths depend on untruncated replies via `sends`;
removing this restriction is tracked in #5293), when `saltBits`, `outBits` are unary polytime and
eventually `≥ κ` (#8377, #5293; static-corruption pull-based local ports, not ITM UC [Canetti2020];
local programmable `froDyadic`, not global setup [CanettiDPW2007]; authenticated `0 → 1` channel;
`AdversaryCap` on environments). -/
theorem roCommit_admissible_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR} (hA : (roCommitSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits) fcom.toProtocol A
      (compSim (roCommitSim saltBits outBits) A) :=
  (roCommit_dummy_witness hp hSalt hOut).of_dummy
    ⟨isPPT_compSim_roCommitSim hp hA.2, trivial⟩
    (fun C _ hZ =>
      roCommitSource_tests_dummy C (hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2))
    (fun _ _ hZ _ => ⟨hZ.1, trivial⟩)

/-- Original library result (no cited source theorem): uniform strict-PPT
`Computational.EmulatesOn` of `fcom.toProtocol` by `roCommitProtocol saltBits outBits` over
admissible adversaries (`SteadyAdversaryAdmissible`), excluding adversaries that retain replies
across activations (`steady`) or whose request lengths depend on untruncated replies (`sends`);
removing this restriction is tracked in #5293.

Holds over arbitrary `control` and across all `C : Finset (Fin 2)` whenever `saltBits`, `outBits`
are unary polytime and eventually `≥ κ` (#8377, #5293; zero hardness assumption in the local
programmable random-oracle hybrid model; pull-based local ports, not ITM UC [Canetti2020]; local
programmable `froDyadic`, not global setup [CanettiDPW2007]; authenticated `0 → 1` channel;
`AdversaryCap` on environments, with `dummyAdversary` and all strict-PPT environments admitted
unconditionally via `roCommit_dummy_witness` and `roCommitSource_tests_dummy`). -/
theorem roCommit_emulatesOn_admissible {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits) fcom.toProtocol :=
  fun _ hA =>
    ⟨compSim (roCommitSim saltBits outBits) _, roCommit_admissible_witness hp hSalt hOut control hA⟩

end Cslib.Crypto.Protocols.UC

end
