/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize

/-! # Tests for the realization of the signature functionality

The statements of `UCSignature/Realize.lean` quantify over the tests that the profile `sigSource`
accepts. The test below exhibits an accepted test in which the signature protocol runs: both
parties are honest, the adversary is the dummy adversary, and the environment has the verifier
check a signature and outputs the verdict that the protocol returns. The conditions of an
accepted test hold for every signature scheme. For an unforgeable scheme the test then applies
`sig_dummy_witness`, `sig_witness` and the simulator that `sig_emulatesOn` gives for the dummy
adversary. The environment and the adversary are concrete; the scheme is arbitrary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureRealizeTests

open Turing.MultiTapeTM Cslib.Probability

/-- An accepted test in which the protocol runs, and the witnesses on it. Both parties are honest.
The environment sends `verify [] [] []` to the verifier `1`, has the adversary schedule the
verification (`tickVerify`), polls the verifier (`pollVerify`), and outputs `true` exactly when
the reply is the verdict `true`. Its output is thus the verdict that the protocol returns.

The conditions of an accepted test of `sigSource S` hold for every scheme `S`. The environment is
strict polynomial time: it makes three calls, reads each reply up to the reply bound, and
compares the last one. The replies of the dummy adversary are capped because it only forwards.
The replies of the protocol fit the constant cap `4` (`SigReplyFit`), whatever its state: the
encoded reply to the input has `0` bits, the one to the scheduling query has `1` bit, and the
one to the poll has `0` bits (no verdict) or `4` bits (a verdict).

For an unforgeable scheme, the execution of the signature protocol is therefore close to the
execution of `fsig` with the simulator `sigSim S` (`sig_dummy_witness`), with that simulator
composed with the dummy adversary (`sig_witness`), and with the simulator that `sig_emulatesOn`
gives for the dummy adversary, which is eligible for the profile of `fsig`. -/
example (S : WordSignatureScheme)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hZ : Z = fun _ _ => do
      let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify [] [] []))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify))
      let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
      return decide (r = some (SigOutput.verified true))) :
    (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort (dummyAdversary 2 _ _) ∅ Z ∧
      (S.EUFCMA →
        Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (sigSim S) ∅ Z) ∧
          Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) ∅ Z) ∧
          ∃ Sim, (sigTarget _ _).Eligible sigRealNetPort Sim ∧
            Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
              (exec fsig.toProtocol Sim ∅ Z)) := by
  have htest : (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ Z := by
    subst hZ
    refine ⟨?_, ?_, ?_⟩
    · -- The environment is strict polynomial time: three lowered calls and one comparison.
      let get (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) (e : EnvParam) :=
        ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound
          (ProbOracleComp.query q)
      have hget (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) :
          IsOraclePPTOn (Operation := (WordInterface.exec sigPartyPort sigRealNetPort).Channel)
            encEnvParam ((WordInterface.exec sigPartyPort sigRealNetPort).reply q) (get q) := by
        exact (WordInterface.exec sigPartyPort sigRealNetPort).isOraclePPTOn_lowerWith_query
          (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
          (by fun_prop)
      have hthen (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          {rest : EnvParam →
            WordOracleComp (WordInterface.exec sigPartyPort sigRealNetPort).Channel Bool}
          (hrest : IsOraclePPTOn encEnvParam encBool rest) :
          IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
        (hget q).bind_with (second := fun e _ => rest e)
          (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
      have hpoll := (hget (Sum.inl (1, SigInput.pollVerify))).map
        (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
          sigPartyPort.reply encBool from
          ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
      refine (hthen (Sum.inl (1, SigInput.verify [] [] []))
        (hthen (Sum.inr (Sum.inr SigNetQ.tickVerify)) hpoll)).congr
          fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
      simp [get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
    · -- The replies of the dummy adversary to the environment are capped.
      apply Computational.ReplyCap.of_global
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
        (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
    · -- The replies of the routed protocol to the environment fit the cap `4`.
      rw [absorbAdversary_dummy]
      refine ⟨fun _ => 4, ComputableInPolyTime.const 4, fun e State oracle sO s0 _ => ?_⟩
      -- An activation that returns `r` without sampling replies with the encoding of `r`.
      have hdet (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          (s : (corruptRouter ∅ (sigProtocol S e.secParam ∅)).State) (t : State)
          (h : ∃ r s', ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s =
              pure (r, s') ∧
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ 4) :
          ∀ x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
              e.replyBound (((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s))
              t).support,
            let (reply, _) := x.1
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q reply).length ≤ 4 := by
        obtain ⟨r, s', hrun, hlen⟩ := h
        intro x hx
        have hpure : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
            e.replyBound (pure (r, s'))) t = PMF.pure ((r, s'), t) :=
          ProbOracleComp.runWith_pure _ _ _
        rw [hrun, hpure] at hx
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
        exact hlen
      refine RepliesFitOn.query (hdet _ _ _ ?_) fun x _ =>
        RepliesFitOn.query (hdet _ _ _ ?_) fun y _ =>
          RepliesFitOn.query (hdet _ _ _ ?_) fun _ _ => .pure _ _ _
      · -- The input `verify [] [] []` to the honest verifier is stored; the reply is `none`.
        obtain ⟨_, ⟨_, _⟩, _⟩ := s0
        exact ⟨none, _, by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
          (Nat.zero_le 4 : 0 ≤ 4)⟩
      · -- The scheduling query runs the verification, if one is requested; the reply is `()`.
        obtain ⟨⟨_, ⟨_, _, _, pv, _⟩, _⟩, _⟩ := x
        rcases pv with _ | ⟨_, _, _⟩ <;> exact ⟨Sum.inr (), _, rfl, (by decide : 1 ≤ 4)⟩
      · -- The poll returns the stored verdict, if there is one.
        obtain ⟨⟨_, ⟨_, _, _, _, vo⟩, ⟨_, _⟩, _⟩, _⟩ := y
        rcases vo with _ | b
        · exact ⟨none, _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.zero_le 4 : 0 ≤ 4)⟩
        · exact ⟨some (.verified b), _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.le_refl 4 : 4 ≤ 4)⟩
  refine ⟨htest, fun hS => ⟨(sig_dummy_witness S hS).close ∅ Z htest,
    (sig_witness S hS sigRealNetPort _
      ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩).close ∅ Z htest, ?_⟩⟩
  obtain ⟨Sim, w⟩ := sig_emulatesOn S hS sigRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩
  exact ⟨Sim, w.eligible, w.close ∅ Z htest⟩

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests
