/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
public import CslibFrontier.Crypto.Protocols.AKE.BR93.DDH
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3Couple
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 3 no-forgery DDH reduction bound

Internal module proving `advantage_simBR93Game_noForge_le_ddh`: after excluding forgeries on both
long-term signing keys, the real-vs-ideal BR93 advantage is bounded by
`(dyadicSize (qBound n)) ^ 2` times the DDH distinguishing advantage of the guessed-pair simulator,
plus `(4 * (dyadicSize (qBound n)) ^ 2) / 2 ^ n` for replacing `F.sampleExp` by uniform exponents.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem simPreChallenger_eq_simBR93 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool) :
    let dSample : PMF (ZMod (F.order d)) :=
      (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
    let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
    simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then some ((signedDH F S).idealKey d) else none) =
      simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dSample dSample dUnif := by
  intro dSample dUnif
  have hSV : dSample.map ZMod.val = ProbComp.eval (F.sampleExp n d) := by
    ext x
    simp only [dSample, PMF.map_comp, PMF.map_apply, Function.comp_def]
    refine (tsum_congr fun a => ?_).trans (tsum_ite_eq' x _)
    by_cases h0 : ProbComp.eval (F.sampleExp n d) a = 0
    · simp [h0]
    · simp only [ZMod.val_natCast, Nat.mod_eq_of_lt
        (F.lt_order_of_mem_support_sampleExp ((PMF.mem_support_iff _ _).mpr h0))]
  funext ⟨op, req⟩ s
  cases op with
  | sendInit =>
    simp only [simPreChallenger, hSV, ite_self, simBR93Challenger, signedDH, pmf_norm,
      decSignedShareMsg.decode_enc]
    simp only [PMF.map, pmf_norm]
  | sendRespond =>
    simp only [simPreChallenger, hSV, ite_self, simBR93Challenger, Bool.true_and]
  | getParams | sendFinish | reveal | corrupt | test =>
    cases ideal <;> rfl

private theorem simPreChallenger_support_target (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (hQ : (adversary n []).IsQueryBounded (qBound n)) (ideal : Bool) :
    ∀ b s, (b, s) ∈ (ProbOracleComp.runWith
      (simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then some ((signedDH F S).idealKey d) else none))
      (adversary n []) {}).support →
      s.tested = true →
      ∃ i : Fin (dyadicSize (qBound n)), ∃ j : Fin (dyadicSize (qBound n)),
        targetPair s = some (i.val, j.val) := by
  let M := dyadicSize (qBound n)
  have hQltM : qBound n < M := lt_dyadicSize (qBound n)
  let hC := simBR93Challenger F S n d pkA skA pkB skB false true true
    (if ideal then some ((signedDH F S).idealKey d) else none)
  let invS (st : BR93State ×
      OracleComp.Transcript (fun _ : BR93Op × List Bool => List Bool)) : Prop :=
    st.1.alice.length ≤ st.2.length ∧ st.1.bob.length ≤ st.2.length ∧ ddhAuthInv st.1
  have hInvPres : ∀ q st, invS st → ∀ a st',
      (a, st') ∈ (OracleComp.withTranscript hC q st).support → invS st' := by
    rintro q ⟨s, tr⟩ ⟨hAl, hBl, hinv⟩ a ⟨s', tr'⟩ hm
    supp_cases hm [OracleComp.withTranscript] with ⟨⟨a', s₁⟩, hm', h1, rfl, rfl⟩
    dsimp only [hC] at hm'
    rw [simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB 0 0 ideal] at hm'
    have hSt := simPreChallenger_step F S n d pkA skA pkB skB 0 0 ideal _ _ _ none none
      (fun _ h => by cases h) (fun _ h => by cases h) q s _ _ hm'
    have ⟨hL1, hL2⟩ := hSt.length_le_add_one
    exact ⟨hL1.trans (Nat.add_le_add_right hAl 1), hL2.trans (Nat.add_le_add_right hBl 1),
      hSt.ddhAuthInv hinv⟩
  intro b s hmem ht
  rw [← ProbOracleComp.run_interpret_withTranscript hC (adversary n []) {} []] at hmem
  supp_cases hmem with ⟨⟨b', s', tr⟩, hmemT, rfl, rfl⟩
  dsimp only at ht
  obtain ⟨hAl, hBl, hBobA, hAliA, hTest⟩ := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript hC) invS hInvPres (adversary n []) ({}, [])
    ⟨by simp, by simp, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩ _ _ hmemT
  dsimp only at hAl hBl
  have hTrLe : tr.length ≤ qBound n := hQ.length_transcript_le hC hmemT
  obtain ⟨tsl, htget, htfin⟩ := hTest ht
  cases hr : s'.testRole with
  | left =>
    simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at htget
    have hiLt : s'.testIdx < s'.alice.length := (List.getElem?_eq_some_iff.mp htget).1
    obtain ⟨bSl, j, hf, hjLt, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s'.bob _
      ((hAliA tsl (List.mem_of_getElem? htget)).2 htfin)
    refine ⟨⟨s'.testIdx, by omega⟩, ⟨j, by omega⟩, ?_⟩
    simp [targetPair, ht, hr, htget, hf]
  | right =>
    simp only [BR93State.getSlot, BR93State.slots, hr, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at htget
    have hjLt : s'.testIdx < s'.bob.length := (List.getElem?_eq_some_iff.mp htget).1
    obtain ⟨aSl, i, hf, hiLt, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s'.alice _
      (hBobA tsl (List.mem_of_getElem? htget))
    refine ⟨⟨i, by omega⟩, ⟨s'.testIdx, by omega⟩, ?_⟩
    simp [targetPair, ht, hr, htget, hf]

private theorem br93_partition_targetPair (M : ℕ) (μ : PMF (Bool × BR93State))
    (hSup : ∀ b s, (b, s) ∈ μ.support → s.tested = true →
      ∃ i : Fin M, ∃ j : Fin M, targetPair s = some (i.val, j.val)) :
    (Game.succProbability (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) : ℝ) =
      (Game.succProbability (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) : ℝ) +
      ∑ ij : Fin M × Fin M, (Game.succProbability (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair ij.1.val ij.2.val p.2) : ℝ) := by
  have hEqENN :
      (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) true =
      (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) true +
      ∑ ij : Fin M × Fin M, (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair ij.1.val ij.2.val p.2) true := by
    simp only [PMF.map_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
    refine tsum_congr fun ⟨b, s⟩ => ?_
    by_cases hμ0 : μ (b, s) = 0
    · simp [hμ0]
    · cases ht : s.tested with
      | false =>
        simp [isTargetPair, ht]
      | true =>
        obtain ⟨i₀, j₀, htp⟩ := hSup b s ((PMF.mem_support_iff _ _).mpr hμ0) ht
        simp only [Bool.not_true, Bool.and_false, Bool.true_eq_false, ↓reduceIte, zero_add,
          isTargetPair_eq_decide, htp, Option.some.injEq, Prod.mk.injEq, ← Fin.ext_iff]
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp
        · intro ij _ hne
          have hne' : ¬ (i₀ = ij.1 ∧ j₀ = ij.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
          simp [hne']
        · intro h
          exact (h (Finset.mem_univ _)).elim
  ennreal_to_real at hEqENN
  simpa only [Game.coe_succProbability] using hEqENN

private theorem ddh_unif_pair_avg_bind {α : Type*} {M : ℕ} (hMpos : 0 < M) [NeZero M] (μ : PMF α)
    (f : α → Fin M → Fin M → Game) :
    (M : ℝ) ^ 2 * (Game.succProbability
      (μ.bind fun a => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin M)).bind fun j => f a i j) : ℝ) =
    ∑ ij : Fin M × Fin M, (Game.succProbability (μ.bind fun a => f a ij.1 ij.2) : ℝ) := by
  rw [show (μ.bind fun a => (PMF.uniformOfFintype (Fin M)).bind fun i =>
      (PMF.uniformOfFintype (Fin M)).bind fun j => f a i j) =
      (PMF.uniformOfFintype (Fin M)).bind fun i => (PMF.uniformOfFintype (Fin M)).bind fun j =>
        μ.bind fun a => f a i j by pmf_swap]
  have hENN :
      ((PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin M)).bind fun j => μ.bind fun a => f a i j) true =
      ((M : ENNReal) ^ 2)⁻¹ * ∑ ij : Fin M × Fin M, (μ.bind fun a => f a ij.1 ij.2) true := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
      Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc, sq,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hMpos.ne')) (Or.inl (ENNReal.natCast_ne_top M))]
  ennreal_to_real at hENN
  simp only [Game.coe_succProbability]
  rw [hENN, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hMpos.ne')), one_mul]

private theorem simPreChallenger_presample_exp_alice (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (adversary : BR93Adversary)
    (dA dB dC : PMF (ZMod (F.order d))) :
    ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC) (adversary n []) {} =
    dA.bind fun e => ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure e) dB dC)
      (adversary n []) {} :=
  ProbOracleComp.runWith_presample_once
    (fun d' => simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal d' dB dC)
    dA (fun s => iStar < s.alice.length)
    (fun _ _ ⟨op, _⟩ s hd => by
      cases op <;> try rfl
      simp [simPreChallenger, beq_false_of_ne (by omega : s.alice.length ≠ iStar)])
    (fun d' q s hd a s' hm => lt_of_lt_of_le hd
      (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal d' dB dC q s a s'
        hm).1.1)
    (fun ⟨op, req⟩ s hnd => by
      cases op with
      | sendInit =>
        by_cases heq : s.alice.length = iStar
        · refine Or.inr ⟨by simp [simPreChallenger, heq, pmf_norm], fun α a s' hm => ?_⟩
          supp_cases hm [simPreChallenger, heq, beq_self_eq_true]
          simp
          omega
        · refine Or.inl ⟨fun _ _ => by simp [simPreChallenger, beq_false_of_ne heq],
            fun a s' hm => ?_⟩
          have hLe := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal dA dB dC
            none none (fun _ h => by cases h) (fun _ h => by cases h) (.sendInit, req)
            s a s' hm).length_le_add_one.1
          omega
      | getParams | sendRespond | sendFinish | reveal | corrupt | test =>
        left
        refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
        have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          dA dB dC (_, req) s a s' hm).1.2 (by rintro ⟨⟩)
        omega)
    (adversary n []) {} (by simp)

private theorem simPreChallenger_presample_exp_bob (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (adversary : BR93Adversary)
    (dA dB dC : PMF (ZMod (F.order d))) :
    ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC) (adversary n []) {} =
    dB.bind fun e => ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA (PMF.pure e) dC)
      (adversary n []) {} :=
  ProbOracleComp.runWith_presample_once
    (fun d' => simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA d' dC)
    dB (fun s => jStar < s.bob.length)
    (fun _ _ ⟨op, _⟩ s hd => by
      cases op <;> try rfl
      simp [simPreChallenger, beq_false_of_ne (by omega : s.bob.length ≠ jStar)])
    (fun d' q s hd a s' hm => lt_of_lt_of_le hd
      (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal dA d' dC q s a s'
        hm).2.1.1)
    (fun ⟨op, req⟩ s hnd => by
      cases op with
      | sendRespond =>
        by_cases heq : s.bob.length = jStar
        · simp only [simPreChallenger]
          set w := decSignedShareMsg.decode req
          by_cases hok : (encSignedShareMsg w == req &&
              S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
              (s.alice.any fun a => a.share1 == w.share)) = true
          · simp only [Bool.and_eq_true] at hok
            refine Or.inr ⟨by simp only [hok.1.1, hok.1.2, Bool.and_self, ↓reduceIte, hok.2,
                Bool.not_true, Bool.false_eq_true, heq, beq_self_eq_true, pmf_norm],
              fun β a s' hm => ?_⟩
            supp_cases hm [hok.1.1, hok.1.2, hok.2, heq, Bool.and_self, beq_self_eq_true]
            simp
            omega
          · refine Or.inl ⟨fun _ _ => by split_ifs <;> grind, fun a s' hm => ?_⟩
            split_ifs at hm <;> try grind
            all_goals
              supp_cases hm
              exact hnd
        · refine Or.inl ⟨fun _ _ => by simp [simPreChallenger, beq_false_of_ne heq],
            fun a s' hm => ?_⟩
          have hLe := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal dA dB dC
            none none (fun _ h => by cases h) (fun _ h => by cases h) (.sendRespond, req)
            s a s' hm).length_le_add_one.2
          omega
      | getParams | sendInit | sendFinish | reveal | corrupt | test =>
        left
        refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
        have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          dA dB dC (_, req) s a s' hm).2.1.2 (by rintro ⟨⟩)
        omega)
    (adversary n []) {} (by simp)

private theorem simPreChallenger_tested_cases (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (dA dB : PMF (ZMod (F.order d)))
    (q : BR93Op × List Bool) (s : BR93State) (hnt : s.tested = false) :
    ((∀ ideal₁ ideal₂ d₁ d₂,
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal₁ dA dB d₁ q s =
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal₂ dA dB d₂ q s) ∧
      ∀ ideal dC a s', (a, s') ∈
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support →
        s'.tested = false) ∨
    ((∀ ideal dC,
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s =
        dC.bind fun γ =>
          simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB (PMF.pure γ) q s) ∧
      ∀ ideal dC a s', (a, s') ∈
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support →
        s'.tested = true) := by
  rcases q with ⟨op, req⟩
  by_cases hop : op = .test
  · subst hop
    cases htc : s.testCheck req with
    | none =>
      refine Or.inl ⟨fun _ _ _ _ => by simp [simPreChallenger, simBR93Challenger, htc],
        fun ideal dC a s' hm => ?_⟩
      supp_cases hm [simPreChallenger, simBR93Challenger, htc]
      exact hnt
    | some p =>
      have htp := congrArg (·.tested) (BR93State.spec_of_testCheck_eq_some htc).2.2.2.2.2.2.2
      refine Or.inr ⟨fun ideal dC => ?_, fun ideal dC a s' hm => ?_⟩
      · cases ideal
        · simp [simPreChallenger, simBR93Challenger, htc]
        · simp only [simPreChallenger, simBR93Challenger, htc, ↓reduceIte]
          split_ifs <;> simp only [PMF.map, pmf_norm, PMF.bind_const]
      · simp only [simPreChallenger, simBR93Challenger, htc] at hm
        cases ideal
        · supp_cases hm [Bool.false_eq_true]
          exact htp
        · supp_cases hm <;> exact htp
  · refine Or.inl ⟨fun _ _ _ _ => by cases op <;> first | exact (hop rfl).elim | rfl,
      fun ideal dC a s' hm => ?_⟩
    have hEq := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal
      dA dB dC none none (fun _ h => by cases h) (fun _ h => by cases h)
      (op, req) s a s' hm).tested_eq_of_ne_test hop
    exact hEq.trans hnt

private theorem simPreChallenger_perPair_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (adversary : BR93Adversary)
    (iStar jStar : ℕ) (ideal : Bool) :
    let ddhOf (u v w : F.Carrier d) : Game :=
      (ProbOracleComp.runWith
        (fun q ds => ProbComp.eval (ddhSimHandler F S
          ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
            pkA, skA, pkB, skB, iStar, jStar⟩ q ds))
        (adversary n []) {}).map fun out =>
          out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
            !out.2.aborted && isTargetPair iStar jStar out.2.st
    Game.advantage
      ((ProbOracleComp.runWith
        (simBR93Challenger F S n d pkA skA pkB skB false true true
          (if ideal then some ((signedDH F S).idealKey d) else none))
        (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          if ideal then
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
          else
            ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)) ≤
      2 / (2 : ℝ≥0) ^ n := by
  intro ddhOf
  let dSample : PMF (ZMod (F.order d)) :=
    (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
  let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
  have hPresC (α β : ZMod (F.order d)) :
      ProbOracleComp.runWith
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure α) (PMF.pure β) dUnif)
        (adversary n []) {} =
      dUnif.bind fun γ => ProbOracleComp.runWith
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
          (PMF.pure α) (PMF.pure β) (PMF.pure γ))
        (adversary n []) {} :=
    ProbOracleComp.runWith_presample_once _ dUnif (fun s => s.tested = true)
      (fun _ _ ⟨op, _⟩ s ht => by
        cases op <;> try rfl
        simp [simPreChallenger, simBR93Challenger, BR93State.testCheck, ht])
      (fun d' q s ht a s' hm =>
        ((simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          (PMF.pure α) (PMF.pure β) d' q s a s' hm).2.2.1 ht).1)
      (fun q s hnt =>
        (simPreChallenger_tested_cases F S n d pkA skA pkB skB iStar jStar
          (PMF.pure α) (PMF.pure β) q s (Bool.eq_false_iff.mpr hnt)).elim
          (fun ⟨heq, hns⟩ => Or.inl ⟨fun d₁ d₂ => heq ideal ideal d₁ d₂,
            fun a s' hm => by simp [hns ideal dUnif a s' hm]⟩)
          (fun ⟨hbind, hts⟩ => Or.inr ⟨hbind ideal dUnif,
            fun γ a s' hm => hts ideal (PMF.pure γ) a s' hm⟩))
      (adversary n []) {} (by simp)
  have hRHS (α β : ZMod (F.order d)) :
      ((ProbOracleComp.runWith
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
          (PMF.pure α) (PMF.pure β) dUnif)
        (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2) =
      if ideal then
        dUnif.bind fun γ => ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
      else
        ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d) := by
    rw [hPresC, PMF.map_bind]
    cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte, simPreChallenger_couple_ddh,
      PMF.bind_const, ddhOf]
  rw [simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB iStar jStar ideal,
    simPreChallenger_presample_exp_alice F S n d pkA skA pkB skB iStar jStar ideal adversary
      dSample dSample dUnif,
    congrArg (PMF.bind dSample) (funext fun α =>
      simPreChallenger_presample_exp_bob F S n d pkA skA pkB skB iStar jStar ideal adversary
        (PMF.pure α) dSample dUnif)]
  simp only [dSample, PMF.map_bind, PMF.bind_map, Function.comp_def]
  simpa only [hRHS] using F.advantage_bind_sampleExp_pair_le n d fun α β =>
    (ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure α) (PMF.pure β) dUnif)
      (adversary n []) {}).map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2

private theorem ddh_eval_game_eq (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (dist : F.DDHDistinguisher)
    (hdist : dist = fun n d u v w => do
      let (pkA, skA) ← S.keyGen n
      let (pkB, skB) ← S.keyGen n
      let iStar ← ProbComp.sampleDyadicIndex (qBound n)
      let jStar ← ProbComp.sampleDyadicIndex (qBound n)
      let ctx : DDHSimCtx F := ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
        pkA, skA, pkB, skB, iStar, jStar⟩
      let (b, ds) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary n [])).run {}
      return (b && !(ds.st.corruptedAlice || ds.st.corruptedBob) &&
        !ds.aborted && isTargetPair iStar jStar ds.st))
    (n : ℕ) (isRand : Bool) :
    let M := dyadicSize (qBound n)
    let runIJ (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool))
        (α β γ : ZMod (F.order t.1)) : Game :=
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin M)).bind fun j =>
          (ProbOracleComp.runWith (fun q ds => ProbComp.eval (ddhSimHandler F S
            ⟨n, t.1, F.encode t.1 (α • F.generator t.1), F.encode t.1 (β • F.generator t.1),
              F.encode t.1 (γ • F.generator t.1),
              t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2, i.val, j.val⟩ q ds))
            (adversary n []) {}).map fun out =>
              out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
                !out.2.aborted && isTargetPair i.val j.val out.2.st
    (if isRand then F.ddhRandomGame setup dist n else F.ddhRealGame setup dist n) =
    ((setup n).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun keysA =>
      (ProbComp.eval (S.keyGen n)).map fun keysB => (d, keysA, keysB)).bind fun t =>
        (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun β =>
            if isRand then (PMF.uniformOfFintype (ZMod (F.order t.1))).bind (runIJ t α β)
            else runIJ t α β (α * β) := by
  subst hdist
  cases isRand <;>
    simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq,
      PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRealExperiment,
      eval_ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_sampleDyadicIndex, ProbOracleComp.eval_run_interpret_eq_runWith,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] <;>
    refine congrArg (PMF.bind (setup n)) (funext fun d => ?_) <;>
    pmf_swap

/-- No-forgery real-vs-ideal BR93 advantage is bounded by `(dyadicSize (qBound n)) ^ 2` times the
DDH distinguishing advantage of the guessed-pair simulator plus the exponent-sampling error
`(4 * (dyadicSize (qBound n)) ^ 2) / 2 ^ n`. -/
theorem advantage_simBR93Game_noForge_le_ddh (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (dist : F.DDHDistinguisher)
    (hdist : dist = fun n d u v w => do
      let (pkA, skA) ← S.keyGen n
      let (pkB, skB) ← S.keyGen n
      let iStar ← ProbComp.sampleDyadicIndex (qBound n)
      let jStar ← ProbComp.sampleDyadicIndex (qBound n)
      let ctx : DDHSimCtx F := ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
        pkA, skA, pkB, skB, iStar, jStar⟩
      let (b, ds) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary n [])).run {}
      return (b && !(ds.st.corruptedAlice || ds.st.corruptedBob) &&
        !ds.aborted && isTargetPair iStar jStar ds.st))
    (n : ℕ) (hQ : (adversary n []).IsQueryBounded (qBound n)) :
    Game.advantage
      (simBR93Game F S setup true true (fun _ => none) adversary n)
      (simBR93Game F S setup true true (fun d => some ((signedDH F S).idealKey d)) adversary n) ≤
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage (F.ddhRealGame setup dist n) (F.ddhRandomGame setup dist n) +
        (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2) / 2 ^ n := by
  let M := dyadicSize (qBound n)
  have hMpos : 0 < M := dyadicSize_pos (qBound n)
  let μ : PMF (F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) :=
    (setup n).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun keysA =>
      (ProbComp.eval (S.keyGen n)).map fun keysB => (d, keysA, keysB)
  have hg (opt : F.Desc → Option (PMF (List Bool))) :
      simBR93Game F S setup true true opt adversary n = μ.bind fun t =>
        (ProbOracleComp.runWith
          (simBR93Challenger F S n t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 false true true (opt t.1))
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) := by
    simp only [simBR93Game, μ, pmf_norm]
  have hh0 := ddh_eval_game_eq F S setup qBound adversary dist hdist n false
  have hh1 := ddh_eval_game_eq F S setup qBound adversary dist hdist n true
  simp only [Bool.false_eq_true, ↓reduceIte] at hh0 hh1
  rw [hg _, hg _, hh0, hh1]
  refine Game.advantage_bind_le_mul_add_of_gap μ _ _ _ _ ((M : ℝ≥0) ^ 2)
    ((4 * (M : ℝ≥0) ^ 2) / 2 ^ n) fun ⟨d, ⟨pkA, skA⟩, ⟨pkB, skB⟩⟩ _ => ?_
  let hC (id : Bool) := simBR93Challenger F S n d pkA skA pkB skB false true true
    (if id then some ((signedDH F S).idealKey d) else none)
  let ddhOf (u v w : F.Carrier d) (iStar jStar : ℕ) : Game :=
    (ProbOracleComp.runWith (fun q ds => ProbComp.eval (ddhSimHandler F S
      ⟨n, d, F.encode d u, F.encode d v, F.encode d w, pkA, skA, pkB, skB, iStar, jStar⟩ q ds))
      (adversary n []) {}).map fun out =>
        out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
          !out.2.aborted && isTargetPair iStar jStar out.2.st
  have hUntested :
      (Game.succProbability ((ProbOracleComp.runWith (hC false) (adversary n []) {}).map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) : ℝ) =
      Game.succProbability ((ProbOracleComp.runWith (hC true) (adversary n []) {}).map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) := by
    simp only [hC, simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB 0 0]
    refine congrArg (fun g => (Game.succProbability g : ℝ))
      (ProbOracleComp.runWith_map_eq_of_inv_dead _ _ (·.tested = false) (·.tested = true)
        _ (fun _ _ ht => by simp only [ht, Bool.not_true, Bool.and_false])
        (fun q s ht a s' hm =>
          ((simPreChallenger_step_mono F S n d pkA skA pkB skB 0 0 false _ _ _ q s a s' hm).2.2.1
            ht).1)
        (fun q s ht a s' hm =>
          ((simPreChallenger_step_mono F S n d pkA skA pkB skB 0 0 true _ _ _ q s a s' hm).2.2.1
            ht).1)
        (fun q s hnt =>
          (simPreChallenger_tested_cases F S n d pkA skA pkB skB 0 0 _ _ q s hnt).elim
            (fun ⟨heq, hns⟩ => Or.inl ⟨heq false true _ _,
              fun a (s' : BR93State) hm => Or.inl (hns false _ a s' hm)⟩)
            (fun ⟨_, hts⟩ => Or.inr ⟨hts false _, hts true _⟩))
        (adversary n []) {} rfl)
  let μ2 : PMF (ZMod (F.order d) × ZMod (F.order d)) :=
    (PMF.uniformOfFintype _).bind fun α => (PMF.uniformOfFintype _).map fun β => (α, β)
  let μ3 : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
    (PMF.uniformOfFintype _).bind fun α => (PMF.uniformOfFintype _).bind fun β =>
      (PMF.uniformOfFintype _).map fun γ => (α, β, γ)
  have hDdhRealEq := ddh_unif_pair_avg_bind hMpos μ2 fun p i j =>
    ddhOf (p.1 • F.generator d) (p.2 • F.generator d) ((p.1 * p.2) • F.generator d) i.val j.val
  have hDdhRandEq := ddh_unif_pair_avg_bind hMpos μ3 fun p i j =>
    ddhOf (p.1 • F.generator d) (p.2.1 • F.generator d) (p.2.2 • F.generator d) i.val j.val
  simp only [μ2, μ3, pmf_norm] at hDdhRealEq hDdhRandEq
  have hPart (id : Bool) := br93_partition_targetPair M
    (ProbOracleComp.runWith (hC id) (adversary n []) {})
    (simPreChallenger_support_target F S n d pkA skA pkB skB qBound adversary hQ id)
  have hPartR := hPart false
  have hPartI := hPart true
  simp only [hC, Bool.false_eq_true, ↓reduceIte] at hPartR hPartI hUntested ⊢
  simp only [NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [mul_sub, hDdhRealEq, hDdhRandEq, hPartR, hPartI, hUntested,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  calc |∑ ij : Fin M × Fin M, _|
    _ ≤ ∑ ij : Fin M × Fin M, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij : Fin M × Fin M, ((2 : ℝ) / 2 ^ n + 2 / 2 ^ n) :=
      Finset.sum_le_sum fun ij _ => by
        have hBnd (id : Bool) := by
          simpa only [Bool.false_eq_true, ↓reduceIte, Game.coe_advantage, NNReal.coe_div,
            NNReal.coe_pow, NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr
            (simPreChallenger_perPair_le F S n d pkA skA pkB skB adversary ij.1.val ij.2.val id)
        rw [sub_sub_sub_comm]
        exact (abs_sub _ _).trans (add_le_add (hBnd false) (hBnd true))
    _ = (4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end Cslib.Crypto.Protocols.AKE
