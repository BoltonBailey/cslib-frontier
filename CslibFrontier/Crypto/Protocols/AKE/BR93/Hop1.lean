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
    simp [s', BR93State.finishSlot,
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)]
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
      simp [Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)]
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
    obtain ⟨hk', _, h⟩ := hList s.bob hget k hk
    exact ⟨hk', h⟩

/-! ### `simBR93Challenger` step invariants, Hop 1, and `sampleExp` bound -/

private theorem mem_support_simBR93Challenger_test_eq {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool}
    {leakSK rejA rejB : Bool} {idealDraw : Option (PMF (List Bool))} {req : List Bool}
    {s s'' : BR93State} {slot : BR93Slot} {a : List Bool} {s' : BR93State}
    (htc : s.testCheck req = some (slot, s''))
    (hm : (a, s') ∈ (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw
      (.test, req) s).support) :
    s' = s'' := by
  simp only [simBR93Challenger, htc] at hm
  cases idealDraw with
  | none =>
    supp_cases hm
    rfl
  | some _ =>
    dsimp only at hm
    split_ifs at hm <;> supp_cases hm <;> rfl

/-- Elementary state transitions of `simBR93Challenger`. -/
private inductive SimBR93Step (s : BR93State) : BR93Op → List Bool → BR93State → Prop
  | noop {op req} (hc : op = .corrupt → s.tested = true) : SimBR93Step s op req s
  | sendInit {req} (slot : BR93Slot)
      (hmsg : (decSignedShareMsg.decode slot.msg1).share = slot.share1) :
      SimBR93Step s .sendInit req { s with alice := s.alice ++ [slot] }
  | sendRespond {req} (slot : BR93Slot) :
      SimBR93Step s .sendRespond req { s with bob := s.bob ++ [slot] }
  | sendFinish {req} (idx : ℕ) (slot : BR93Slot) (msg2 share2 key : List Bool)
      (hget : s.alice[idx]? = some slot) :
      SimBR93Step s .sendFinish req (s.finishSlot idx slot msg2 share2 key)
  | reveal {req} (role : Role) (idx : ℕ) (slot : BR93Slot)
      (hget : s.getSlot role idx = some slot) :
      SimBR93Step s .reveal req (s.setSlot role idx { slot with revealed := true })
  | corruptAlice {req} (ht : s.tested = false) :
      SimBR93Step s .corrupt req { s with corruptedAlice := true }
  | corruptBob {req} (ht : s.tested = false) :
      SimBR93Step s .corrupt req { s with corruptedBob := true }
  | test {req} (slot : BR93Slot) (s' : BR93State)
      (htc : s.testCheck req = some (slot, s')) :
      SimBR93Step s .test req s'

private theorem mem_support_simBR93Challenger_step {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool}
    {leakSK rejA rejB : Bool} {idealDraw : Option (PMF (List Bool))}
    {op : BR93Op} {req : List Bool} {s : BR93State} {a : List Bool} {s' : BR93State}
    (hm : (a, s') ∈ (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw
      (op, req) s).support) :
    SimBR93Step s op req s' := by
  cases op with
  | getParams =>
    supp_cases hm [simBR93Challenger]
    exact .noop (by simp)
  | sendInit =>
    supp_cases hm [simBR93Challenger, signedDH]
    exact .sendInit _ rfl
  | sendRespond =>
    simp only [simBR93Challenger] at hm
    split_ifs at hm <;> supp_cases hm
    · exact .noop (by simp)
    · exact .sendRespond _
    · exact .noop (by simp)
  | sendFinish =>
    simp only [simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      simp only [hget] at hm
      supp_cases hm
      exact .noop (by simp)
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm <;> supp_cases hm
      · exact .noop (by simp)
      · exact .sendFinish _ _ _ _ _ hget
      · exact .noop (by simp)
      · exact .noop (by simp)
  | reveal =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff] at hm
    rcases s.revealStep_eq_or_set req with heq | ⟨slot, hget, _, _, heq⟩ <;>
      rw [show s' = _ from (congrArg Prod.snd hm).trans heq]
    · exact .noop (by simp)
    · exact .reveal _ _ _ hget
  | corrupt =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff, BR93State.corruptStep] at hm
    rw [show s' = _ from congrArg Prod.snd hm]
    by_cases ht : s.tested = true
    · rw [ite_eq_left ht]
      exact .noop (fun _ => ht)
    · rw [ite_eq_right ht]
      by_cases hr : (decRole.decode req == .left) = true
      · rw [ite_eq_left hr]
        exact .corruptAlice (Bool.eq_false_of_ne_true ht)
      · rw [ite_eq_right hr]
        exact .corruptBob (Bool.eq_false_of_ne_true ht)
  | test =>
    cases htc : s.testCheck req with
    | none =>
      supp_cases hm [simBR93Challenger, htc]
      exact .noop (by simp)
    | some p =>
      rcases p with ⟨slot, s''⟩
      exact .test _ _ ((mem_support_simBR93Challenger_test_eq htc hm) ▸ htc)

private theorem mem_support_simBR93Challenger_flags {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool}
    {leakSK rejA rejB : Bool} {idealDraw : Option (PMF (List Bool))}
    {op : BR93Op} {req : List Bool} {s : BR93State} {a : List Bool} {s' : BR93State}
    (hm : (a, s') ∈ (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw
      (op, req) s).support) :
    (s.tested = true →
      s'.tested = true ∧ (s'.corruptedAlice || s'.corruptedBob) =
        (s.corruptedAlice || s.corruptedBob)) ∧
    ((s.corruptedAlice || s.corruptedBob) = true →
      (s'.corruptedAlice || s'.corruptedBob) = true) ∧
    (op ≠ .test → s'.tested = s.tested) ∧
    (op = .corrupt → s.tested = false → (s'.corruptedAlice || s'.corruptedBob) = true) := by
  cases mem_support_simBR93Challenger_step hm with
  | noop hc =>
    exact ⟨fun ht => ⟨ht, rfl⟩, id, fun _ => rfl, fun h ht => absurd (hc h) (by simp [ht])⟩
  | sendInit | sendRespond | sendFinish =>
    exact ⟨fun ht => ⟨ht, rfl⟩, id, fun _ => rfl, fun h => by cases h⟩
  | reveal role =>
    cases role <;> exact ⟨fun ht => ⟨ht, rfl⟩, id, fun _ => rfl, fun h => by cases h⟩
  | corruptAlice ht | corruptBob ht =>
    exact ⟨fun h => absurd (ht.symm.trans h) (by decide), fun _ => by simp, fun _ => rfl,
      fun _ _ => by simp⟩
  | test slot s' htc =>
    obtain ⟨htf, hca, hcb, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
    exact ⟨fun h => absurd (htf.symm.trans h) (by decide),
      fun h => by simp [hca, hcb] at h, fun h => absurd rfl h, fun h => by cases h⟩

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
  have hRefl (hA : s'.alice = s.alice) (hB : s'.bob = s.bob) :
      (∀ x ∈ s.alice, ∃ y ∈ s'.alice, y.share1 = x.share1) ∧
      (∀ x ∈ s.bob, ∃ y ∈ s'.bob, y.share1 = x.share1 ∧ y.share2 = x.share2) ∧
      ((∀ x ∈ s.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) →
        ∀ x ∈ s'.alice, (decSignedShareMsg.decode x.msg1).share = x.share1) :=
    ⟨fun x hx => ⟨x, hA ▸ hx, rfl⟩, fun x hx => ⟨x, hB ▸ hx, rfl, rfl⟩, fun h x hx => h x (hA ▸ hx)⟩
  rcases q with ⟨op, req⟩
  cases mem_support_simBR93Challenger_step hm with
  | noop | corruptAlice | corruptBob => exact hRefl rfl rfl
  | test slot s' htc =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
    exact hRefl rfl rfl
  | sendInit slot hmsg =>
    refine ⟨fun x hx => ⟨x, List.mem_append_left _ hx, rfl⟩,
      fun x hx => ⟨x, hx, rfl, rfl⟩, fun h x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · exact (List.mem_singleton.mp hx) ▸ hmsg
  | sendRespond =>
    exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, List.mem_append_left _ hx, rfl, rfl⟩, id⟩
  | sendFinish idx slot msg2 share2 key hget =>
    obtain ⟨hlen, hbob, _, _, _, hAt⟩ := BR93State.finishSlot_preserves hget msg2 share2 key
    refine ⟨fun x hx => ?_, fun x hx => ⟨x, hbob.symm ▸ hx, rfl, rfl⟩, fun h x hx => ?_⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
      exact ⟨_, List.getElem_mem (hlen.symm ▸ hk), (hAt k hk).2.1⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
      rw [(hAt k (hlen ▸ hk)).1, (hAt k (hlen ▸ hk)).2.1]
      exact h _ (List.getElem_mem (hlen ▸ hk))
  | reveal role idx slot hget =>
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

private theorem br93Challenger_signedDH_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    br93Challenger (signedDH F S) n d pkA skA pkB skB ideal =
      simBR93Challenger F S n d pkA skA pkB skB true false false
        (if ideal then some ((signedDH F S).idealKey d) else none) := by
  funext ⟨op, req⟩ s
  cases op <;> simp only [br93Challenger, simBR93Challenger, signedDH, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, decSignedShareMsg.decode_enc]
  · cases s.alice[(decBR93FinishReq.decode req).sessionIdx]?
    · rfl
    · dsimp only
      split_ifs <;> rfl
  · cases ideal <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      cases s.testCheck req <;> rfl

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
  have h2 {d pkA skA pkB skB dK} :
      (ProbOracleComp.runWith (ch d pkA skA pkB skB true dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2) =
        (ProbOracleComp.runWith (ch d pkA skA pkB skB false dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2) := by
    refine ProbOracleComp.runWith_map_eq_of_inv_dead _ _ (fun s => bad s = false)
      (fun s => bad s = true) (fun p => p.1 && !bad p.2) (fun _ _ hb => by simp [hb])
      (fun _ _ hc _ _ hm => (mem_support_simBR93Challenger_flags hm).2.1 hc)
      (fun _ _ hc _ _ hm => (mem_support_simBR93Challenger_flags hm).2.1 hc)
      (fun ⟨op, req⟩ s _ => ?_) (adversary n []) {} rfl
    cases op with
    | corrupt =>
      cases ht : s.tested with
      | true => exact Or.inl ⟨by simp [simBR93Challenger, BR93State.corruptStep, ht],
          fun _ s' _ => by cases bad s' <;> simp⟩
      | false => refine Or.inr ⟨?_, ?_⟩ <;>
          exact fun _ _ hm => (mem_support_simBR93Challenger_flags hm).2.2.2 rfl ht
    | _ => exact Or.inl ⟨rfl, fun _ s' _ => by cases bad s' <;> simp⟩
  let μ (ideal : Bool) : PMF (Bool × BR93State) := (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun kA => (ProbComp.eval (S.keyGen n)).bind fun kB =>
      ProbOracleComp.runWith (ch d kA.1 kA.2 kB.1 kB.2 true
        (if ideal then some ((signedDH F S).idealKey d) else none)) (adversary n []) {}
  have hgame b : br93Game (signedDH F S) setup b adversary n = (μ b).map Prod.fst := by
    simp only [br93Game, μ, PMF.map_bind, br93Challenger_signedDH_eq_sim]
    rfl
  rw [br93Advantage, br93RealGame, br93IdealGame, hgame false, hgame true,
    Game.advantage_map_fst_eq_mask_bad (μ false) (μ true) bad
      (congrArg (fun p : PMF Bool => p true) (by
        simp only [μ, PMF.map_bind, Bool.false_eq_true, ↓reduceIte]
        peel_binds d kA kB
        have hT dK q s (ht : s.tested = true ∧ bad s = false) a s'
            (hm : (a, s') ∈ (ch d kA.1 kA.2 kB.1 kB.2 true dK q s).support) :=
          And.imp_right (·.trans ht.2) ((mem_support_simBR93Challenger_flags hm).1 ht.1)
        refine ProbOracleComp.runWith_map_eq_of_inv_dead _ _
          (fun s => s.tested = false ∨ bad s = true) (fun s => s.tested = true ∧ bad s = false)
          (fun p => p.1 && bad p.2) (fun _ _ ⟨_, hb⟩ => by simp [hb]) (hT none) (hT _)
          (fun ⟨op, req⟩ s _ => ?_) (adversary n []) {} (Or.inl rfl)
        cases op with
        | test =>
          cases htc : s.testCheck req with
          | none => exact Or.inl ⟨by simp [ch, simBR93Challenger, htc],
              fun _ s' _ => by cases s'.tested <;> cases bad s' <;> simp⟩
          | some p =>
            obtain ⟨_, hca, hcb, _, _, _, _, hs'⟩ := BR93State.spec_of_testCheck_eq_some htc
            refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩ <;>
              simp [mem_support_simBR93Challenger_test_eq htc hm, hs', bad, hca, hcb]
        | _ => exact Or.inl ⟨rfl, fun _ s' _ => by cases s'.tested <;> cases bad s' <;> simp⟩))]
  simp only [μ, simBR93Game, PMF.map_bind, Bool.false_eq_true, ↓reduceIte]
  refine congrArg₂ Game.advantage ?_ ?_ <;>
    · peel_binds d kA kB
      exact h2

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
  have hstep (dC) (q) (s) (ht : ¬ s.tested = true) :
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
        refine Or.inr ⟨?_, fun c a s' hm => (mem_support_simBR93Challenger_test_eq htc hm) ▸ rfl⟩
        simp only [hParam, simBR93Challenger, htc, PMF.pure_map]
        split_ifs
        · rw [PMF.map_comp]
          rfl
        · exact (PMF.bind_const dC _).symm
    | _ =>
      exact Or.inl ⟨fun _ _ => rfl, fun a s' hm =>
        ((mem_support_simBR93Challenger_flags hm).2.2.1 (by decide)) ▸ ht⟩
  have hSampleEq : sampleExpKeyLaw F n d =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun c => F.encode d (c • F.generator d) := by
    simp only [sampleExpKeyLaw, PMF.map_comp, Function.comp_def, F.smul_encode]
  have hPre (dC : PMF (ZMod (F.order d))) := ProbOracleComp.runWith_presample_once hParam dC
    (fun s => s.tested = true) hdone_eq
    (fun _ _ _ ht _ _ hm => ((mem_support_simBR93Challenger_flags hm).1 ht).1)
    (hstep _) (adversary n []) {} (by decide)
  have hR := (hPre ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)).trans (PMF.bind_map _ _ _)
  simp only [Function.comp_def] at hR
  have hAdv := F.advantage_bind_sampleExp_le n d fun c =>
    (ProbOracleComp.runWith (hParam (PMF.pure c)) (adversary n []) {}).map
      fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  rw [Game.advantage_comm, ← PMF.map_bind, ← PMF.map_bind, ← hPre _, ← hR] at hAdv
  simpa only [hParam, signedDH, ← hSampleEq] using hAdv

end Cslib.Crypto.Protocols.AKE
