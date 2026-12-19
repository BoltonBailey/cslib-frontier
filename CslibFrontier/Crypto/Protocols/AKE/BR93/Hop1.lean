/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 hybrid scaffolding and Hop 1 (`Corrupt`-before-`Test` elimination)

Internal hybrid module defining the parameterized BR93 challenger `simBR93Challenger`, proving
Hop 1 (`br93Advantage_signedDH_eq_sim`), and proving the exact-vs-`sampleExp` ideal-key bound
(`advantage_simBR93Game_idealExact_idealSampleExp_le`) used by the EUF-CMA and DDH hops of
`CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Parameterized hybrid BR93 challenger -/

/-- Unified BR93 challenger for `signedDH F S`, parameterized by whether `.corrupt` returns secret
keys (`leakSK`), whether forged Alice/Bob shares are rejected (`rejectForgeA`, `rejectForgeB`),
and the `.test` ideal key distribution (`none` for real session key). -/
@[expose] noncomputable def simBR93Challenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (leakSK rejectForgeA rejectForgeB : Bool) (idealDraw : Option (PMF (List Bool))) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      (ProbComp.eval ((signedDH F S).initFlow n d skA pkA pkB)).map fun res =>
        let slot : BR93Slot :=
          ⟨res.1, res.2, [], (signedDH F S).flowShare res.2, [], .running, [], false⟩
        (res.2, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      let w := decSignedShareMsg.decode req
      if encSignedShareMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if rejectForgeA && !(s.alice.any fun a => a.share1 == w.share) then
          PMF.pure (encRespondReply ⟨[], false⟩, s)
        else
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            let shareY := F.smul (d, b, F.encode d (F.generator d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
              let key := F.smul (d, b, w.share)
              let slot : BR93Slot := ⟨[], req, msg2, w.share, shareY, .finished, key, false⟩
              (encRespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] })
      else
        PMF.pure (encRespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      let f := decBR93FinishReq.decode req
      match s.alice[f.sessionIdx]? with
      | none => PMF.pure (encBool false, s)
      | some slot =>
        if slot.phase == .running then
          let w1 := decSignedShareMsg.decode slot.msg1
          let w2 := decSignedShareMsg.decode f.message
          if encSignedShareMsg w2 == f.message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
            if rejectForgeB &&
                !(s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
              PMF.pure (encBool false, s)
            else
              let key := F.smul (d, ofBits slot.ephState, w2.share)
              PMF.pure (encBool true, s.finishSlot f.sessionIdx slot f.message w2.share key)
          else
            PMF.pure (encBool false, s)
        else
          PMF.pure (encBool false, s)
    | .reveal => PMF.pure (s.revealStep req)
    | .corrupt => PMF.pure (s.corruptStep leakSK skA skB req)
    | .test =>
      match s.testCheck req with
      | none => PMF.pure ([], s)
      | some (slot, s') =>
        match idealDraw with
        | none => PMF.pure (encSilentOption encBits (some slot.sessionKey), s')
        | some dK =>
          if s.isAuthenticated s'.testRole slot then
            dK.map fun k => (encSilentOption encBits (some k), s')
          else
            PMF.pure (encSilentOption encBits none, s')

/-- Distribution of `c • g` when `c` is drawn from `F.sampleExp n d`. -/
@[expose] noncomputable def sampleExpKeyLaw (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n d)).map fun c => F.smul (d, c, F.encode d (F.generator d))

/-- Parameterized BR93 hybrid game for `signedDH F S` with configurable forgery rejection flags
and ideal test-key distribution. -/
@[expose] noncomputable def simBR93Game (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (idealDraw : F.Desc → Option (PMF (List Bool)))
    (adversary : BR93Adversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun keysA =>
      (ProbComp.eval (S.keyGen n)).bind fun keysB =>
        (ProbOracleComp.runWith
          (simBR93Challenger F S n d keysA.1 keysA.2 keysB.1 keysB.2
            false rejectForgeA rejectForgeB (idealDraw d))
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)

/-! ### Flag evolution and Hop 1 (`Corrupt`-before-`Test` elimination) -/

private theorem br93Challenger_signedDH_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool)
    (q : BR93Op × List Bool) (s : BR93State) :
    br93Challenger (signedDH F S) n d pkA skA pkB skB ideal q s =
      simBR93Challenger F S n d pkA skA pkB skB true false false
        (if ideal then some ((signedDH F S).idealKey d) else none) q s := by
  rcases q with ⟨op, req⟩
  cases op with
  | getParams | sendInit | reveal | corrupt => rfl
  | sendRespond =>
    simp only [br93Challenger, simBR93Challenger, signedDH, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, decSignedShareMsg.decode_enc]
  | sendFinish =>
    simp only [br93Challenger, simBR93Challenger, signedDH, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    cases s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none => rfl
    | some _ =>
      dsimp only
      split_ifs <;> rfl
  | test =>
    cases ideal <;> simp only [br93Challenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true] <;> cases s.testCheck req <;> rfl

/-- Single structural flag lemma for `simBR93Challenger`: only `.corrupt` (when `!s.tested`)
modifies corruption flags and only `.test` (when `!s.tested && !corrupted`) sets `tested`. -/
private theorem mem_support_simBR93Challenger_flags (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (leakSK rejA rejB : Bool) (idealDraw : Option (PMF (List Bool)))
    {op : BR93Op} {req : List Bool} {s : BR93State} {a : List Bool} {s' : BR93State}
    (hm : (a, s') ∈ (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw
      (op, req) s).support) :
    (s'.corruptedAlice = s.corruptedAlice ∧ s'.corruptedBob = s.corruptedBob ∧
      s'.tested = s.tested) ∨
    (op = .corrupt ∧ s.tested = false ∧ s'.tested = false ∧
      (s'.corruptedAlice || s'.corruptedBob) = true) ∨
    (op = .test ∧ s.tested = false ∧ (s.corruptedAlice || s.corruptedBob) = false ∧
      s'.tested = true ∧ s'.corruptedAlice = false ∧ s'.corruptedBob = false) := by
  cases op with
  | getParams | sendInit =>
    supp_cases hm [simBR93Challenger]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | sendRespond =>
    simp only [simBR93Challenger] at hm
    split_ifs at hm <;> supp_cases hm <;> exact Or.inl ⟨rfl, rfl, rfl⟩
  | sendFinish =>
    simp only [simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      simp only [hget] at hm
      supp_cases hm
      exact Or.inl ⟨rfl, rfl, rfl⟩
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm <;> supp_cases hm <;> exact Or.inl ⟨rfl, rfl, rfl⟩
  | reveal =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' : s' = (s.revealStep req).2 := congrArg Prod.snd hm
    simp only [BR93State.revealStep] at hs'
    cases hget : s.getSlot (decBR93SessionRef.decode req).role
        (decBR93SessionRef.decode req).sessionIdx with
    | none =>
      simp only [hget] at hs'
      subst hs'
      exact Or.inl ⟨rfl, rfl, rfl⟩
    | some slot =>
      simp only [hget] at hs'
      split_ifs at hs'
      · subst hs'
        cases (decBR93SessionRef.decode req).role <;> exact Or.inl ⟨rfl, rfl, rfl⟩
      · subst hs'
        exact Or.inl ⟨rfl, rfl, rfl⟩
  | corrupt =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' := congrArg Prod.snd hm
    simp only [BR93State.corruptStep] at hs'
    cases ht : s.tested with
    | true =>
      simp only [ht, ↓reduceIte] at hs'
      subst hs'
      exact Or.inl ⟨rfl, rfl, ht⟩
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs'
      split_ifs at hs' <;> subst hs' <;> exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp⟩)
  | test =>
    simp only [simBR93Challenger] at hm
    cases htc : s.testCheck req with
    | none =>
      simp only [htc] at hm
      supp_cases hm
      exact Or.inl ⟨rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨slot, s''⟩
      simp only [htc] at hm
      have hts' : s' = s'' := by
        cases idealDraw with
        | none =>
          supp_cases hm
          rfl
        | some dK =>
          dsimp only at hm
          split_ifs at hm <;> supp_cases hm <;> rfl
      subst hts'
      obtain ⟨htf, hca, hcb, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
      exact Or.inr (Or.inr ⟨rfl, htf, by simp [hca, hcb], rfl, hca, hcb⟩)

/-- **Hop 1 (`Corrupt`-before-`Test` elimination):** `br93Advantage` of `signedDH F S` equals
the advantage of `simBR93Game` (which suppresses `skA`/`skB` on `.corrupt` and masks corrupted
runs to `false`). -/
theorem br93Advantage_signedDH_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) :
    br93Advantage (signedDH F S) setup adversary n =
      Game.advantage
        (simBR93Game F S setup false false (fun _ => none) adversary n)
        (simBR93Game F S setup false false
          (fun d => some ((signedDH F S).idealKey d)) adversary n) := by
  let bad : BR93State → Bool := fun s => s.corruptedAlice || s.corruptedBob
  let ch (d : F.Desc) (pkA skA pkB skB : List Bool) (leak : Bool) (dK : Option (PMF (List Bool))) :=
    simBR93Challenger F S n d pkA skA pkB skB leak false false dK
  have hfixed (d : F.Desc) (pkA skA pkB skB : List Bool) :
      ((ProbOracleComp.runWith (ch d pkA skA pkB skB true none) (adversary n []) {}).map
          fun p => p.1 && bad p.2) true =
        ((ProbOracleComp.runWith (ch d pkA skA pkB skB true (some ((signedDH F S).idealKey d)))
          (adversary n []) {}).map fun p => p.1 && bad p.2) true ∧
      (∀ dK, (ProbOracleComp.runWith (ch d pkA skA pkB skB true dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2) =
        (ProbOracleComp.runWith (ch d pkA skA pkB skB false dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2)) := by
    have hpresC (leak : Bool) dK q s (hc : bad s = true) a s'
        (hm : (a, s') ∈ (ch d pkA skA pkB skB leak dK q s).support) : bad s' = true := by
      rcases mem_support_simBR93Challenger_flags F S n d pkA skA pkB skB leak false false dK hm with
        ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> simp_all [bad]
    have hpresT dK q s (ht : s.tested = true ∧ bad s = false) a s'
        (hm : (a, s') ∈ (ch d pkA skA pkB skB true dK q s).support) :
        s'.tested = true ∧ bad s' = false := by
      rcases mem_support_simBR93Challenger_flags F S n d pkA skA pkB skB true false false dK hm with
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp_all [bad]
    refine ⟨congrArg (fun p : PMF Bool => p true) ?_, fun dK => ?_⟩
    · refine ProbOracleComp.runWith_map_eq_of_inv_dead (ch d pkA skA pkB skB true none)
        (ch d pkA skA pkB skB true (some ((signedDH F S).idealKey d)))
        (fun s => s.tested = false ∨ bad s = true) (fun s => s.tested = true ∧ bad s = false)
        (fun p => p.1 && bad p.2) (fun _ _ ⟨_, hb⟩ => by simp [hb]) (hpresT none) (hpresT _)
        (fun ⟨op, req⟩ s _ => ?_) (adversary n []) {} (Or.inl rfl)
      cases op with
      | test =>
        cases htc : s.testCheck req with
        | none => exact Or.inl ⟨by simp [ch, simBR93Challenger, htc],
            fun _ s' _ => by cases s'.tested <;> cases bad s' <;> simp⟩
        | some p =>
          obtain ⟨_, hca, hcb, _, _, _, _, hs'⟩ := BR93State.spec_of_testCheck_eq_some htc
          refine Or.inr ⟨fun a s' hm => ?_, fun a s' hm => ?_⟩
          · supp_cases hm [ch, simBR93Challenger, htc]
            exact ⟨by simp [hs'], by simp [bad, hs', hca, hcb]⟩
          · simp only [ch, simBR93Challenger, htc] at hm
            split_ifs at hm <;> supp_cases hm <;>
              exact ⟨by simp [hs'], by simp [bad, hs', hca, hcb]⟩
      | _ => exact Or.inl ⟨rfl, fun _ s' _ => by cases s'.tested <;> cases bad s' <;> simp⟩
    · refine ProbOracleComp.runWith_map_eq_of_inv_dead (ch d pkA skA pkB skB true dK)
        (ch d pkA skA pkB skB false dK) (fun s => bad s = false) (fun s => bad s = true)
        (fun p => p.1 && !bad p.2) (fun _ _ hb => by simp [hb]) (hpresC true dK) (hpresC false dK)
        (fun ⟨op, req⟩ s _ => ?_) (adversary n []) {} rfl
      cases op with
      | corrupt =>
        cases ht : s.tested with
        | true => exact Or.inl ⟨by simp [ch, simBR93Challenger, BR93State.corruptStep, ht],
            fun _ s' _ => by cases bad s' <;> simp⟩
        | false =>
          refine Or.inr ⟨fun a s' hm => ?_, fun a s' hm => ?_⟩ <;>
            simp only [ch, simBR93Challenger, BR93State.corruptStep, ht, Bool.false_eq_true,
              ↓reduceIte, PMF.mem_support_pure_iff] at hm <;>
            (have hs' := congrArg Prod.snd hm
             split_ifs at hs' <;> subst hs' <;> simp [bad])
      | _ => exact Or.inl ⟨rfl, fun _ s' _ => by cases bad s' <;> simp⟩
  let μ (ideal : Bool) : PMF (Bool × BR93State) := (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun kA => (ProbComp.eval (S.keyGen n)).bind fun kB =>
      ProbOracleComp.runWith (ch d kA.1 kA.2 kB.1 kB.2 true
        (if ideal then some ((signedDH F S).idealKey d) else none)) (adversary n []) {}
  have hgame (ideal : Bool) : br93Game (signedDH F S) setup ideal adversary n =
      (μ ideal).map Prod.fst := by
    have hch (d pkA skA pkB skB) : br93Challenger (signedDH F S) n d pkA skA pkB skB ideal =
        ch d pkA skA pkB skB true (if ideal then some ((signedDH F S).idealKey d) else none) :=
      funext fun q => funext fun s =>
        br93Challenger_signedDH_eq_sim F S n d pkA skA pkB skB ideal q s
    simp only [br93Game, μ, PMF.map_bind, hch]
    rfl
  rw [br93Advantage, br93RealGame, br93IdealGame, hgame false, hgame true,
    Game.advantage_map_fst_eq_mask_bad (μ false) (μ true) bad (by
      simp only [μ, PMF.map_bind, PMF.bind_apply, Bool.false_eq_true, ↓reduceIte]
      exact tsum_congr fun d => congrArg _ (tsum_congr fun kA => congrArg _
        (tsum_congr fun kB => congrArg _ (hfixed d kA.1 kA.2 kB.1 kB.2).1)))]
  simp only [μ, simBR93Game, PMF.map_bind, Bool.false_eq_true, ↓reduceIte]
  exact congrArg₂ Game.advantage
    (congrArg _ (funext fun d => congrArg _ (funext fun kA => congrArg _ (funext fun kB =>
      (hfixed d kA.1 kA.2 kB.1 kB.2).2 none))))
    (congrArg _ (funext fun d => congrArg _ (funext fun kA => congrArg _ (funext fun kB =>
      (hfixed d kA.1 kA.2 kB.1 kB.2).2 _))))

/-- Replacing the exact uniform `idealKey d` draw on `.test` by `sampleExpKeyLaw F n d` changes
`simBR93Game` by at most `1 / 2 ^ n`. -/
theorem advantage_simBR93Game_idealExact_idealSampleExp_le
    (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc)
    (rejA rejB : Bool) (adversary : BR93Adversary) (n : ℕ) :
    Game.advantage
      (simBR93Game F S setup rejA rejB (fun d => some ((signedDH F S).idealKey d)) adversary n)
      (simBR93Game F S setup rejA rejB (fun d => some (sampleExpKeyLaw F n d)) adversary n) ≤
      1 / 2 ^ n := by
  simp only [simBR93Game]
  peel_binds d keysA keysB
  let hParam (dC : PMF (ZMod (F.order d))) :
      BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
    simBR93Challenger F S n d keysA.1 keysA.2 keysB.1 keysB.2 false rejA rejB
      (some (dC.map fun c => F.encode d (c • F.generator d)))
  have hdone_eq (d₁ d₂ : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : s.tested = true) : hParam d₁ q s = hParam d₂ q s := by
    rcases q with ⟨op, req⟩
    cases op with
    | test => simp [hParam, simBR93Challenger, BR93State.testCheck, ht]
    | _ => rfl
  have hpres (dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : s.tested = true) (a : List Bool) (s' : BR93State)
      (hm : (a, s') ∈ (hParam dC q s).support) : s'.tested = true := by
    rcases mem_support_simBR93Challenger_flags F S n d keysA.1 keysA.2 keysB.1 keysB.2 false
        rejA rejB _ hm with ⟨_, _, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact h3.trans ht
    · exact absurd (ht.symm.trans h1) (by decide)
    · exact absurd (ht.symm.trans h1) (by decide)
  have hstep (dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : ¬ s.tested = true) :
      ((∀ d₁ d₂, hParam d₁ q s = hParam d₂ q s) ∧
        ∀ a s', (a, s') ∈ (hParam dC q s).support → ¬ s'.tested = true) ∨
      (hParam dC q s = dC.bind (fun c => hParam (PMF.pure c) q s) ∧
        ∀ c a s', (a, s') ∈ (hParam (PMF.pure c) q s).support → s'.tested = true) := by
    rcases q with ⟨op, req⟩
    cases op with
    | test =>
      cases htc : s.testCheck req with
      | none =>
        refine Or.inl ⟨fun _ _ => by simp [hParam, simBR93Challenger, htc], fun a s' hm => ?_⟩
        supp_cases hm [hParam, simBR93Challenger, htc]
        exact ht
      | some p =>
        rcases p with ⟨slot, s''⟩
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
        refine Or.inr ⟨?_, fun c a s' hm => ?_⟩
        · simp only [hParam, simBR93Challenger, htc, PMF.pure_map]
          split_ifs
          · rw [PMF.map_comp]
            rfl
          · exact (PMF.bind_const dC _).symm
        · simp only [hParam, simBR93Challenger, htc, PMF.pure_map] at hm
          split_ifs at hm <;> supp_cases hm <;> rfl
    | _ =>
      refine Or.inl ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
      rcases mem_support_simBR93Challenger_flags F S n d keysA.1 keysA.2 keysB.1 keysB.2 false
          rejA rejB _ hm with ⟨_, _, h3⟩ | ⟨_, _, h3, _⟩ | ⟨h1, _⟩
      · exact h3.symm ▸ ht
      · exact h3.symm ▸ (by decide)
      · cases h1
  have hSampleEq : sampleExpKeyLaw F n d =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun c => F.encode d (c • F.generator d) := by
    simp only [sampleExpKeyLaw, PMF.map_comp, Function.comp_def, F.smul_encode]
  have hL := ProbOracleComp.runWith_presample_once hParam (PMF.uniformOfFintype (ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)
  have hR := (ProbOracleComp.runWith_presample_once hParam
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)).trans
    (PMF.bind_map _ _ _)
  simp only [Function.comp_def] at hR
  have hAdv := F.advantage_bind_sampleExp_le n d fun c =>
    (ProbOracleComp.runWith (hParam (PMF.pure c)) (adversary n []) {}).map
      fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  rw [Game.advantage_comm, ← PMF.map_bind, ← PMF.map_bind, ← hL, ← hR] at hAdv
  simpa only [hParam, signedDH, ← hSampleEq] using hAdv

/-! ### Shared `BR93State` slot-preservation lemmas -/

/-- `BR93State.finishSlot` preserves `alice.length`, `bob`, all state flags, and every initiator
slot's `msg1`, `share1`, and `revealed` fields. -/
theorem BR93State.finishSlot_preserves {s : BR93State} {idx : ℕ} {slot : BR93Slot}
    (hget : s.alice[idx]? = some slot) (msg2 share2 key : List Bool) :
    let s' := s.finishSlot idx slot msg2 share2 key
    s'.alice.length = s.alice.length ∧ s'.bob = s.bob ∧
    s'.tested = s.tested ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx ∧
    ∀ k (hk : k < s.alice.length),
      let hk' : k < s'.alice.length := by simpa [s', BR93State.finishSlot] using hk
      s'.alice[k].msg1 = s.alice[k].msg1 ∧ s'.alice[k].share1 = s.alice[k].share1 ∧
      s'.alice[k].revealed = s.alice[k].revealed ∧
      (k ≠ idx → s'.alice[k] = s.alice[k]) ∧
      (k = idx → s'.alice[k] = { slot with
        msg2 := msg2, share2 := share2, phase := .finished, sessionKey := key }) := by
  intro s'
  refine ⟨by simp [s', BR93State.finishSlot], rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  by_cases hki : k = idx
  · subst hki
    have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
    simp [s', BR93State.finishSlot, hEq]
  · simp [s', BR93State.finishSlot, List.getElem_set_ne (Ne.symm hki), hki]

/-- `BR93State.revealStep` either leaves `s` unchanged or sets `revealed := true` on a finished
non-tested, non-partner slot. -/
theorem BR93State.revealStep_eq_or_set (s : BR93State) (req : List Bool) :
    (s.revealStep req).2 = s ∨
      let r := decBR93SessionRef.decode req
      ∃ slot, s.getSlot r.role r.sessionIdx = some slot ∧ slot.phase = .finished ∧
        s.isTestedOrPartner r.role r.sessionIdx slot = false ∧
        (s.revealStep req).2 = s.setSlot r.role r.sessionIdx { slot with revealed := true } := by
  simp only [BR93State.revealStep]
  cases hget : s.getSlot (decBR93SessionRef.decode req).role
      (decBR93SessionRef.decode req).sessionIdx with
  | none => exact Or.inl rfl
  | some slot =>
    dsimp only
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      exact Or.inr ⟨slot, rfl, hcond.1, hcond.2, rfl⟩
    · exact Or.inl rfl

/-- Updating `revealed := true` on an existing slot preserves table lengths, flags, all
non-`revealed` fields of every slot, and monotonicity of `revealed`. -/
theorem BR93State.setSlot_revealed_preserves {s : BR93State} {role : Role} {idx : ℕ}
    {slot : BR93Slot} (hget : s.getSlot role idx = some slot) :
    let s' := s.setSlot role idx { slot with revealed := true }
    s'.alice.length = s.alice.length ∧ s'.bob.length = s.bob.length ∧
    s'.tested = s.tested ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx ∧
    (∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
      s'.alice[k].msg1 = s.alice[k].msg1 ∧ s'.alice[k].share1 = s.alice[k].share1 ∧
      s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = s.alice[k].phase ∧
      (s.alice[k].revealed = true → s'.alice[k].revealed = true)) ∧
    (∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
      s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2 ∧
      s'.bob[k].phase = s.bob[k].phase ∧
      (s.bob[k].revealed = true → s'.bob[k].revealed = true)) := by
  intro s'
  have hList (l : List BR93Slot) (h : l[idx]? = some slot) (k : ℕ) (hk : k < l.length) :
      ∃ hk' : k < (l.set idx { slot with revealed := true }).length,
        (l.set idx { slot with revealed := true })[k].msg1 = l[k].msg1 ∧
        (l.set idx { slot with revealed := true })[k].share1 = l[k].share1 ∧
        (l.set idx { slot with revealed := true })[k].share2 = l[k].share2 ∧
        (l.set idx { slot with revealed := true })[k].phase = l[k].phase ∧
        (l[k].revealed = true → (l.set idx { slot with revealed := true })[k].revealed = true) := by
    refine ⟨by simpa using hk, ?_⟩
    by_cases hki : k = idx
    · subst hki
      have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
      simp [hEq]
    · simp [List.getElem_set_ne (Ne.symm hki)]
  cases role with
  | left =>
    simp only [BR93State.getSlot, BR93State.slots, beq_self_eq_true, ↓reduceIte] at hget
    change (s.alice.set idx { slot with revealed := true }).length = s.alice.length ∧ _
    exact ⟨by simp, rfl, rfl, rfl, rfl, hList s.alice hget, fun k hk => ⟨hk, rfl, rfl, rfl, id⟩⟩
  | right =>
    simp only [BR93State.getSlot, BR93State.slots, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hget
    change s.alice.length = s.alice.length ∧
      (s.bob.set idx { slot with revealed := true }).length = s.bob.length ∧ _
    refine ⟨rfl, by simp, rfl, rfl, rfl, fun k hk => ⟨hk, rfl, rfl, rfl, rfl, id⟩, fun k hk => ?_⟩
    obtain ⟨hk', _, hs1, hs2, hph, hrev⟩ := hList s.bob hget k hk
    exact ⟨hk', hs1, hs2, hph, hrev⟩

/-- Every supported step of `simBR93Challenger` preserves existing initiator `share1` values,
existing responder `(share1, share2)` pairs, and the initiator `msg1.share = share1` invariant. -/
theorem simBR93Challenger_shares_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (leakSK rejA rejB : Bool)
    (idealDraw : Option (PMF (List Bool))) {q : BR93Op × List Bool} {s : BR93State}
    {a : List Bool} {s' : BR93State}
    (hm : (a, s') ∈
      (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw q s).support) :
    (∀ x ∈ s.alice, ∃ y ∈ s'.alice, y.share1 = x.share1) ∧
    (∀ x ∈ s.bob, ∃ y ∈ s'.bob, y.share1 = x.share1 ∧ y.share2 = x.share2) ∧
    ((∀ x ∈ s.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) →
      ∀ x ∈ s'.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) := by
  have hRefl (h : s' = s) : (∀ x ∈ s.alice, ∃ y ∈ s'.alice, y.share1 = x.share1) ∧
      (∀ x ∈ s.bob, ∃ y ∈ s'.bob, y.share1 = x.share1 ∧ y.share2 = x.share2) ∧
      ((∀ x ∈ s.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) →
        ∀ x ∈ s'.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) :=
    h ▸ ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl, rfl⟩, id⟩
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    supp_cases hm [simBR93Challenger]
    exact hRefl rfl
  | sendInit =>
    supp_cases hm [simBR93Challenger, signedDH]
    refine ⟨fun x hx => ⟨x, List.mem_append_left _ hx, rfl⟩, fun x hx => ⟨x, hx, rfl, rfl⟩,
      fun h x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.mp hx]
  | sendRespond =>
    simp only [simBR93Challenger] at hm
    split_ifs at hm <;> supp_cases hm
    · exact hRefl rfl
    · exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, List.mem_append_left _ hx, rfl, rfl⟩, id⟩
    · exact hRefl rfl
  | sendFinish =>
    simp only [simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      simp only [hget] at hm
      supp_cases hm
      exact hRefl rfl
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm <;> supp_cases hm
      · exact hRefl rfl
      · obtain ⟨hlen, hbob, _, _, _, hAt⟩ := BR93State.finishSlot_preserves hget _ _ _
        refine ⟨fun x hx => ?_, fun x hx => ⟨x, hbob.symm ▸ hx, rfl, rfl⟩, fun h x hx => ?_⟩
        · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          exact ⟨_, List.getElem_mem (hlen.symm ▸ hk), (hAt k hk).2.1⟩
        · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          rw [(hAt k (hlen ▸ hk)).1, (hAt k (hlen ▸ hk)).2.1]
          exact h _ (List.getElem_mem (hlen ▸ hk))
      · exact hRefl rfl
      · exact hRefl rfl
  | reveal =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' : s' = (s.revealStep req).2 := congrArg Prod.snd hm
    rcases s.revealStep_eq_or_set req with heq | ⟨slot, hget, _, _, heq⟩
    · exact hRefl (hs'.trans heq)
    · rw [hs'.trans heq]
      obtain ⟨hAl, hBl, _, _, _, hA, hB⟩ := BR93State.setSlot_revealed_preserves hget
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun h x hx => ?_⟩
      · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        obtain ⟨hk', _, hs1, _, _, _⟩ := hA k hk
        exact ⟨_, List.getElem_mem hk', hs1⟩
      · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        obtain ⟨hk', hs1, hs2, _, _⟩ := hB k hk
        exact ⟨_, List.getElem_mem hk', hs1, hs2⟩
      · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        obtain ⟨_, hm1, hs1, _, _, _⟩ := hA k (hAl ▸ hk)
        rw [hm1, hs1]
        exact h _ (List.getElem_mem (hAl ▸ hk))
  | corrupt =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' := congrArg Prod.snd hm
    simp only [BR93State.corruptStep] at hs'
    split_ifs at hs' <;> subst hs' <;> exact ⟨fun x hx => ⟨x, hx, rfl⟩,
      fun x hx => ⟨x, hx, rfl, rfl⟩, id⟩
  | test =>
    simp only [simBR93Challenger] at hm
    cases htc : s.testCheck req with
    | none =>
      simp only [htc] at hm
      supp_cases hm
      exact hRefl rfl
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [htc] at hm
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
      cases idealDraw with
      | none =>
        supp_cases hm
        exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl, rfl⟩, id⟩
      | some dK =>
        dsimp only at hm
        split_ifs at hm <;> supp_cases hm <;> exact ⟨fun x hx => ⟨x, hx, rfl⟩,
          fun x hx => ⟨x, hx, rfl, rfl⟩, id⟩

end Cslib.Crypto.Protocols.AKE
